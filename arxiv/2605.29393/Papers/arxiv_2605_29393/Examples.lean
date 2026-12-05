module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teppei Saito, Nao Hirokawa, "Unifying
   Semantic Path Order and Weighted Path Order", arXiv:2605.29393,
   https://arxiv.org/abs/2605.29393. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29393.DependencyPairs
public import Papers.arxiv_2605_29393.ReductionOrders
public import Papers.arxiv_2605_29393.ReductionPairs

import Mathlib.Algebra.BigOperators.Fin

/-!
# Concrete Examples and Non-Vacuity Witnesses (Sections 2 and 3)

This module formalizes all three concrete examples from Saito and Hirokawa, *Unifying Semantic
Path Order and Weighted Path Order* (`arXiv:2605.29393`), together with non-degenerate
joint-hypothesis witnesses for the main theorems:

- **Example 1 (Section 2, lines 283–302)**: Termination of
  `R = { p(s(x)) → x, f(s(x)) → f(p(s(x))) }` proved via an MGWPO induced by two natural-number
  algebras `A` and `B`.
- **Example 2 (`ex:spo`, Section 3, lines 547–583)**: Termination of Zantema's `z08` TRS
  `R = { f(a, f(b, f(a, x))) → f(a, f(b, f(b, f(a, x)))), f(b, f(b, f(b, x))) → f(b, f(b, x)) }`
  proved via the dependency pair method and the MSPO reduction pair induced by the fresh-root
  algebra `(≥_A, ⊒_A, ⊐_A)`.
- **Example 3 (`ex:non-simulation`, Section 3, lines 602–616)**: Strict separation between
  partial-status GWPO and SPO when `π` is non-total (`π(f) = []`, `f_A(x) = x + 1`), showing that
  totality of `π` in Theorem `thm:mgwpo-mspo2` is essential.
- **Additional witnesses**: Concrete non-degenerate applications of Proposition `prop:kbo-like-gwpo`
  and Theorem `thm:mgwpo-mspo2` (total status).

## Main results

- `ex1_terminating`: termination of Example 1's TRS via `isReductionOrder_mgwpo`.
- `ex2_dependencyPairs_eq`: exact characterization of `DP(R)` for Example 2 (`ex:spo`).
- `ex2_terminating`: termination of Example 2's TRS via `isReductionPair_mspoPair` and
  `terminating_of_dependencyPairs`.
- `ex3_gwpo_gt`, `ex3_spo_not_ge`, `ex3_spo_not_gt`, `ex3_strict_inclusion`: non-simulation result
  of Example 3 (`ex:non-simulation`).
-/

public section

namespace Papers.arxiv_2605_29393

open FirstOrder Language Relation

/-! ### Example 1 (Section 2): Termination via MGWPO -/

section Example1

/-- Unary function symbols `{p, s, f}` for Example 1. -/
inductive Ex1Sym : Type
  /-- Predecessor-like symbol `p`. -/
  | p
  /-- Successor-like symbol `s`. -/
  | s
  /-- Outer function symbol `f`. -/
  | f
  deriving DecidableEq

/-- Signature of Example 1 containing unary function symbols `p`, `s`, `f`. -/
@[expose]
def ex1Lang : Language.{0, 0} where
  Functions
    | 1 => Ex1Sym
    | _ => PEmpty
  Relations _ := PEmpty

/-- `ex1Lang` has bounded arity `1`. -/
theorem hasBoundedArity_ex1Lang : HasBoundedArity ex1Lang := by
  refine hasBoundedArity_iff.mpr ⟨1, fun {n} sym ↦ ?_⟩
  cases n with
  | zero => exact PEmpty.elim sym
  | succ k =>
    cases k with
    | zero => exact le_refl 1
    | succ _ => exact PEmpty.elim sym

/-- Applies a unary symbol of `ex1Lang` to a term. -/
def ex1App (sym : Ex1Sym) (t : ex1Lang.Term ℕ) : ex1Lang.Term ℕ :=
  Term.func (L := ex1Lang) (l := 1) sym ![t]

/-- The TRS `R = { p(s(x)) → x, f(s(x)) → f(p(s(x))) }` from Example 1. -/
def ex1TRS : TRS ex1Lang ℕ :=
  { (ex1App .p (ex1App .s (.var 0)), .var 0),
    (ex1App .f (ex1App .s (.var 0)), ex1App .f (ex1App .p (ex1App .s (.var 0)))) }

/-- First algebra `A` on `ℕ` for Example 1: `p_A(x) = x`, `f_A(x) = x`, `s_A(x) = x + 1`. -/
@[instance_reducible]
def ex1StructA : ex1Lang.Structure ℕ where
  funMap {n} sym xs :=
    match n, sym with
    | 1, .p => xs 0
    | 1, .s => xs 0 + 1
    | 1, .f => xs 0
  RelMap r _ := PEmpty.elim r

/-- Second algebra `B` on `ℕ` for Example 1: `p_B(x) = max 0 (x - 1)`, `f_B(x) = s_B(x) = x + 1`. -/
@[instance_reducible]
def ex1StructB : ex1Lang.Structure ℕ where
  funMap {n} sym xs :=
    match n, sym with
    | 1, .p => xs 0 - 1
    | 1, .s => xs 0 + 1
    | 1, .f => xs 0 + 1
  RelMap r _ := PEmpty.elim r

/-- Weak order induced by algebra `A` in Example 1. -/
def ex1GeA : ex1Lang.Term ℕ → ex1Lang.Term ℕ → Prop :=
  @algebraGe ex1Lang ℕ ℕ ex1StructA _

/-- Strict order induced by algebra `A` in Example 1. -/
def ex1GtA : ex1Lang.Term ℕ → ex1Lang.Term ℕ → Prop :=
  @algebraGt ex1Lang ℕ ℕ ex1StructA _

/-- Weak order induced by algebra `B` in Example 1. -/
def ex1GeB : ex1Lang.Term ℕ → ex1Lang.Term ℕ → Prop :=
  @algebraGe ex1Lang ℕ ℕ ex1StructB _

/-- Strict order induced by algebra `B` in Example 1. -/
def ex1GtB : ex1Lang.Term ℕ → ex1Lang.Term ℕ → Prop :=
  @algebraGt ex1Lang ℕ ℕ ex1StructB _

/-- `(≥_A, ≥_A, >_A)` is a reduction triple in Example 1. -/
theorem ex1_tripleA : IsReductionTriple ex1GeA ex1GeA ex1GtA := by
  refine @isReductionTriple_algebra ex1Lang ℕ ℕ ex1StructA _ _ ?_ Nat.lt_wfRel.wf
  refine (@isWeaklyMonotoneAlgebra_iff ex1Lang ℕ ex1StructA _).mpr fun {n} sym xs ys hxy ↦ ?_
  cases n with
  | zero => exact PEmpty.elim sym
  | succ k =>
    cases k with
    | zero =>
      cases sym with
      | p => exact hxy 0
      | s => exact Nat.add_le_add_right (hxy 0) 1
      | f => exact hxy 0
    | succ _ => exact PEmpty.elim sym

/-- `(≥_B, ≥_B, >_B)` is a reduction triple in Example 1. -/
theorem ex1_tripleB : IsReductionTriple ex1GeB ex1GeB ex1GtB := by
  refine @isReductionTriple_algebra ex1Lang ℕ ℕ ex1StructB _ _ ?_ Nat.lt_wfRel.wf
  refine (@isWeaklyMonotoneAlgebra_iff ex1Lang ℕ ex1StructB _).mpr fun {n} sym xs ys hxy ↦ ?_
  cases n with
  | zero => exact PEmpty.elim sym
  | succ k =>
    cases k with
    | zero =>
      cases sym with
      | p => exact Nat.sub_le_sub_right (hxy 0) 1
      | s => exact Nat.add_le_add_right (hxy 0) 1
      | f => exact Nat.add_le_add_right (hxy 0) 1
    | succ _ => exact PEmpty.elim sym

/-- `≥_A` has the subterm property in Example 1. -/
theorem ex1_subtermA : HasSubtermProperty ex1GeA := by
  refine hasSubtermProperty_of_trans_arg ex1_tripleA.orderPair.ge_trans fun {n} sym ts i ↦ ?_
  cases n with
  | zero => exact PEmpty.elim sym
  | succ k =>
    cases k with
    | zero =>
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      refine (@algebraGe_iff ex1Lang ℕ ℕ ex1StructA _ _ _).mpr fun v ↦ ?_
      cases sym with
      | p => exact le_refl _
      | s => exact Nat.le_succ _
      | f => exact le_refl _
    | succ _ => exact PEmpty.elim sym

/-- Both rules of Example 1 are oriented by the induced MGWPO `>_\mgwpo`. -/
theorem ex1_oriented :
    ∀ ⦃l r : ex1Lang.Term ℕ⦄, (l, r) ∈ ex1TRS →
      mgwpo ex1GeA ex1GeA ex1GtA ex1GeB ex1GeB ex1GtB l r := by
  intro l r hmem
  rcases hmem with h1 | h2
  · cases h1
    refine mgwpo_iff.mpr ⟨?_, ?_, ?_⟩
    · refine (@algebraGe_iff ex1Lang ℕ ℕ ex1StructA _ _ _).mpr fun v ↦ ?_
      change v 0 ≤ v 0 + 1
      omega
    · refine (@algebraGe_iff ex1Lang ℕ ℕ ex1StructB _ _ _).mpr fun v ↦ ?_
      change v 0 ≤ (v 0 + 1) - 1
      omega
    · refine gwpo_iff.mpr (Or.inl ?_)
      refine (@algebraGt_iff ex1Lang ℕ ℕ ex1StructA _ _ _).mpr fun v ↦ ?_
      change v 0 < v 0 + 1
      omega
  · cases h2
    have hgeA : ex1GeA (ex1App .f (ex1App .s (.var 0)))
        (ex1App .f (ex1App .p (ex1App .s (.var 0)))) :=
      (@algebraGe_iff ex1Lang ℕ ℕ ex1StructA _ _ _).mpr fun v ↦ by
        change v 0 + 1 ≤ v 0 + 1
        omega
    have hgeB : ex1GeB (ex1App .f (ex1App .s (.var 0)))
        (ex1App .f (ex1App .p (ex1App .s (.var 0)))) :=
      (@algebraGe_iff ex1Lang ℕ ℕ ex1StructB _ _ _).mpr fun v ↦ by
        change ((v 0 + 1) - 1) + 1 ≤ (v 0 + 1) + 1
        omega
    have hgtB_main : ex1GtB (ex1App .f (ex1App .s (.var 0)))
        (ex1App .f (ex1App .p (ex1App .s (.var 0)))) :=
      (@algebraGt_iff ex1Lang ℕ ℕ ex1StructB _ _ _).mpr fun v ↦ by
        change ((v 0 + 1) - 1) + 1 < (v 0 + 1) + 1
        omega
    have hgw_s : gwpo ex1GeA ex1GtA ex1GeB ex1GtB
        (ex1App .f (ex1App .s (.var 0))) (ex1App .s (.var 0)) := by
      refine gwpo_iff.mpr (Or.inr ⟨?_, 1, Ex1Sym.f, ![ex1App .s (.var 0)], rfl,
        Or.inl ⟨0, Or.inl rfl⟩⟩)
      exact (@algebraGe_iff ex1Lang ℕ ℕ ex1StructA _ _ _).mpr fun v ↦ by
        change v 0 + 1 ≤ v 0 + 1
        omega
    have hgw_ps : gwpo ex1GeA ex1GtA ex1GeB ex1GtB
        (ex1App .f (ex1App .s (.var 0))) (ex1App .p (ex1App .s (.var 0))) := by
      refine gwpo_iff.mpr (Or.inr ⟨?_, 1, Ex1Sym.f, ![ex1App .s (.var 0)], rfl,
        Or.inr ⟨1, Ex1Sym.p, ![ex1App .s (.var 0)], rfl, fun j ↦ ?_, Or.inl ?_⟩⟩)
      · exact (@algebraGe_iff ex1Lang ℕ ℕ ex1StructA _ _ _).mpr fun v ↦ by
          change v 0 + 1 ≤ v 0 + 1
          omega
      · have hj : j = 0 := Fin.eq_zero j
        subst hj
        exact hgw_s
      · exact (@algebraGt_iff ex1Lang ℕ ℕ ex1StructB _ _ _).mpr fun v ↦ by
          change (v 0 + 1) - 1 < (v 0 + 1) + 1
          omega
    refine mgwpo_iff.mpr ⟨hgeA, hgeB, ?_⟩
    refine gwpo_iff.mpr (Or.inr ⟨hgeA, 1, Ex1Sym.f, ![ex1App .s (.var 0)], rfl,
      Or.inr ⟨1, Ex1Sym.f, ![ex1App .p (ex1App .s (.var 0))], rfl, fun j ↦ ?_, Or.inl hgtB_main⟩⟩)
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    exact hgw_ps

/-- **Example 1 (Section 2)**: The TRS `R = { p(s(x)) → x, f(s(x)) → f(p(s(x))) }` is terminating,
certified by `isReductionOrder_mgwpo`. -/
theorem ex1_terminating : Terminating (RewriteStep ex1TRS) :=
  (terminating_iff_exists_reductionOrder ex1TRS).mpr
    ⟨mgwpo ex1GeA ex1GeA ex1GtA ex1GeB ex1GeB ex1GtB,
      isReductionOrder_mgwpo hasBoundedArity_ex1Lang ex1_tripleA ex1_tripleB ex1_subtermA,
      ex1_oriented⟩

/-- Non-degenerate application of Theorem `thm:mgwpo-mspo2` (total status) on Example 1's
algebras `A` and `B`, confirming joint non-vacuity of the total-status simulation theorem. -/
theorem ex1_total_status_identity :
    mspoPairGe (PartialStatus.total ex1Lang) (fun u v ↦ ex1GeA u v ∧ ex1GeB u v)
      (lexCombGe ex1GeA ex1GtA ex1GeB) (lexCombGt ex1GeA ex1GtA ex1GtB) =
    mgwpoPairGe (PartialStatus.total ex1Lang) ex1GeA ex1GeA ex1GtA ex1GeB ex1GeB ex1GtB ∧
    spoPairGt (PartialStatus.total ex1Lang)
      (lexCombGe ex1GeA ex1GtA ex1GeB) (lexCombGt ex1GeA ex1GtA ex1GtB) =
    gwpoPairGt (PartialStatus.total ex1Lang) ex1GeA ex1GtA ex1GeB ex1GtB :=
  ⟨mspoPairGe_eq_mgwpoPairGe_of_isTotal (PartialStatus.isTotal_total ex1Lang)
      ex1_tripleA ex1_tripleB (ex1_subtermA.isSimple _),
    spoPairGt_eq_gwpoPairGt_of_isTotal (PartialStatus.isTotal_total ex1Lang)
      ex1_tripleA ex1_tripleB (ex1_subtermA.isSimple _)⟩

end Example1

/-! ### Example 2 (`ex:spo`, Section 3): Zantema's `z08` via MSPO Reduction Pair and DP -/

section Example2

/-- Constants `{a, b}` for Example 2 (`ex:spo`). -/
inductive Ex2Const : Type
  /-- Constant `a`. -/
  | a
  /-- Constant `b`. -/
  | b
  deriving DecidableEq

/-- Signature of Example 2 (`ex:spo`): constants `a, b` and binary symbol `f`. -/
@[expose]
def ex2Lang : Language.{0, 0} where
  Functions
    | 0 => Ex2Const
    | 2 => Unit
    | _ => PEmpty
  Relations _ := PEmpty

/-- `ex2Lang` has bounded arity `2`. -/
theorem hasBoundedArity_ex2Lang : HasBoundedArity ex2Lang := by
  refine hasBoundedArity_iff.mpr ⟨2, fun {n} sym ↦ ?_⟩
  match n with
  | 0 => exact Nat.zero_le 2
  | 1 => exact PEmpty.elim sym
  | 2 => exact le_refl 2
  | _ + 3 => exact PEmpty.elim sym

/-- Constant symbol `a` typed as `ex2Lang.Functions 0`. -/
@[expose]
def ex2SymA : ex2Lang.Functions 0 := Ex2Const.a

/-- Constant symbol `b` typed as `ex2Lang.Functions 0`. -/
@[expose]
def ex2SymB : ex2Lang.Functions 0 := Ex2Const.b

/-- Binary function symbol `f` typed as `ex2Lang.Functions 2`. -/
@[expose]
def ex2SymF : ex2Lang.Functions 2 := ()

/-- Unmarked binary symbol `f` in `markedLanguage ex2Lang`. -/
@[expose]
def ex2UnmarkedF : (markedLanguage ex2Lang).Functions 2 := Sum.inl ex2SymF

/-- Marked (tuple) binary symbol `F` in `markedLanguage ex2Lang`. -/
@[expose]
def ex2MarkedF : (markedLanguage ex2Lang).Functions 2 := Sum.inr ex2SymF

/-- Constant `a` as an `ex2Lang`-term. -/
def ex2A : ex2Lang.Term ℕ := Term.func ex2SymA Fin.elim0

/-- Constant `b` as an `ex2Lang`-term. -/
def ex2B : ex2Lang.Term ℕ := Term.func ex2SymB Fin.elim0

/-- Binary application `f(s, t)` in `ex2Lang`. -/
def ex2F (s t : ex2Lang.Term ℕ) : ex2Lang.Term ℕ :=
  Term.func ex2SymF ![s, t]

/-- Left-hand side of Rule 1: `f(a, f(b, f(a, x)))`. -/
def ex2L1 : ex2Lang.Term ℕ := ex2F ex2A (ex2F ex2B (ex2F ex2A (.var 0)))

/-- Right-hand side of Rule 1: `f(a, f(b, f(b, f(a, x))))`. -/
def ex2R1 : ex2Lang.Term ℕ := ex2F ex2A (ex2F ex2B (ex2F ex2B (ex2F ex2A (.var 0))))

/-- Left-hand side of Rule 2: `f(b, f(b, f(b, x)))`. -/
def ex2L2 : ex2Lang.Term ℕ := ex2F ex2B (ex2F ex2B (ex2F ex2B (.var 0)))

/-- Right-hand side of Rule 2: `f(b, f(b, x))`. -/
def ex2R2 : ex2Lang.Term ℕ := ex2F ex2B (ex2F ex2B (.var 0))

/-- Zantema's TRS `z08` from Example 2 (`ex:spo`). -/
def ex2TRS : TRS ex2Lang ℕ := { (ex2L1, ex2R1), (ex2L2, ex2R2) }

private theorem fin2_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) (i : Fin 2) : P i := by
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1

/-- `ex2TRS` is a standard TRS (non-variable LHSs and `Var(r) ⊆ Var(l)`). -/
theorem ex2_isStandard : IsStandardTRS ex2TRS where
  lhs_nonvar := by
    intro l r hmem
    rcases hmem with h1 | h2
    · cases h1
      exact ⟨2, ex2SymF, ![ex2A, ex2F ex2B (ex2F ex2A (.var 0))], rfl⟩
    · cases h2
      exact ⟨2, ex2SymF, ![ex2B, ex2F ex2B (ex2F ex2B (.var 0))], rfl⟩
  var_subset := by
    have hvar_a : ∀ x, ¬ HasVar x ex2A := by
      intro x hx
      rcases (hasVar_func x ex2SymA Fin.elim0).mp hx with ⟨i, _⟩
      exact Fin.elim0 i
    have hvar_b : ∀ x, ¬ HasVar x ex2B := by
      intro x hx
      rcases (hasVar_func x ex2SymB Fin.elim0).mp hx with ⟨i, _⟩
      exact Fin.elim0 i
    have hvar_f : ∀ x s t, HasVar x (ex2F s t) ↔ HasVar x s ∨ HasVar x t := by
      intro x s t
      constructor
      · intro hx
        rcases (hasVar_func x ex2SymF ![s, t]).mp hx with ⟨i, hi⟩
        exact fin2_cases (P := fun j ↦ HasVar x (![s, t] j) → HasVar x s ∨ HasVar x t)
          (fun h ↦ Or.inl h) (fun h ↦ Or.inr h) i hi
      · rintro (hs | ht)
        · exact (hasVar_func x ex2SymF ![s, t]).mpr ⟨0, hs⟩
        · exact (hasVar_func x ex2SymF ![s, t]).mpr ⟨1, ht⟩
    intro l r hmem x hxr
    rcases hmem with h1 | h2
    · cases h1
      have hx0 : x = 0 := by
        simp only [ex2R1, hvar_f, hasVar_var, hvar_a, hvar_b, false_or] at hxr
        exact hxr
      subst hx0
      simp only [ex2L1, hvar_f, hasVar_var, or_true]
    · cases h2
      have hx0 : x = 0 := by
        simp only [ex2R2, hvar_f, hasVar_var, hvar_b, false_or] at hxr
        exact hxr
      subst hx0
      simp only [ex2L2, hvar_f, hasVar_var, or_true]

/-- Helper characterizing proper subterms of `ex2F s t`. -/
private theorem properSubterm_ex2F_iff {u s t : ex2Lang.Term ℕ} :
    ProperSubterm u (ex2F s t) ↔ Subterm u s ∨ Subterm u t := by
  constructor
  · intro h
    cases h with
    | immediate _ _ i =>
      exact fin2_cases (P := fun j ↦ Subterm (![s, t] j) s ∨ Subterm (![s, t] j) t)
        (Or.inl (Subterm.refl _)) (Or.inr (Subterm.refl _)) i
    | step _ _ i h' =>
      exact fin2_cases
        (P := fun j ↦ ProperSubterm u (![s, t] j) → Subterm u s ∨ Subterm u t)
        (fun hs ↦ Or.inl (subterm_iff.mpr (Or.inr hs)))
        (fun ht ↦ Or.inr (subterm_iff.mpr (Or.inr ht))) i h'
  · intro h
    rcases h with hs | ht
    · rcases subterm_iff.mp hs with hEq | hs'
      · rw [hEq]
        exact ProperSubterm.immediate ex2SymF ![s, t] 0
      · exact ProperSubterm.step ex2SymF ![s, t] 0 hs'
    · rcases subterm_iff.mp ht with hEq | ht'
      · rw [hEq]
        exact ProperSubterm.immediate ex2SymF ![s, t] 1
      · exact ProperSubterm.step ex2SymF ![s, t] 1 ht'

private theorem not_properSubterm_const {u : ex2Lang.Term ℕ} {c : ex2Lang.Functions 0} :
    ¬ ProperSubterm u (Term.func c Fin.elim0) := by
  intro h
  cases h with
  | immediate _ _ i => exact Fin.elim0 i
  | step _ _ i _ => exact Fin.elim0 i

private theorem not_properSubterm_var {u : ex2Lang.Term ℕ} {x : ℕ} :
    ¬ ProperSubterm u (.var x) := by
  intro h
  cases h

private theorem termSize_ex2A : termSize ex2A = 1 := by
  simp only [ex2A, termSize_func, Fin.sum_univ_zero, Nat.add_zero]

private theorem termSize_ex2B : termSize ex2B = 1 := by
  simp only [ex2B, termSize_func, Fin.sum_univ_zero, Nat.add_zero]

private theorem termSize_ex2F (s t : ex2Lang.Term ℕ) :
    termSize (ex2F s t) = 1 + (termSize s + termSize t) := by
  simp only [ex2F, termSize_func, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The dependency pairs `DP(R)` of Example 2 consist of the two pairs
`F(a, f(b, f(a, x))) → F(a, f(b, f(b, f(a, x))))` and
`F(a, f(b, f(a, x))) → F(b, f(b, f(a, x)))`. -/
theorem ex2_dependencyPairs_eq :
    dependencyPairs ex2TRS =
      { (markRoot ex2L1, markRoot ex2R1),
        (markRoot ex2L1, markRoot (ex2F ex2B (ex2F ex2B (ex2F ex2A (.var 0))))) } := by
  have hf_def : IsDefinedSymbol ex2TRS ex2SymF :=
    isDefinedSymbol_iff.mpr ⟨![ex2A, ex2F ex2B (ex2F ex2A (.var 0))], ex2R1, Or.inl rfl⟩
  have hnot_c_def : ∀ c : ex2Lang.Functions 0, ¬ IsDefinedSymbol ex2TRS c := by
    intro c hc
    rcases isDefinedSymbol_iff.mp hc with ⟨ls, r, h1 | h2⟩
    · cases h1
    · cases h2
  ext p
  constructor
  · intro hp
    rcases mem_dependencyPairs_iff.mp hp with
      ⟨l, r, u, hmem, husub, hnot_l, ⟨n, g, us, rfl, hg_def⟩, rfl⟩
    have hn : n = 2 := by
      match n with
      | 0 => exact (hnot_c_def g hg_def).elim
      | 1 => exact PEmpty.elim g
      | 2 => rfl
      | _ + 3 => exact PEmpty.elim g
    subst hn
    cases g
    rcases hmem with h1 | h2
    · cases h1
      rcases subterm_iff.mp husub with hEq | hps
      · exact Or.inl (by rw [hEq])
      · rw [ex2R1, properSubterm_ex2F_iff] at hps
        rcases hps with hsA | hs1
        · rcases subterm_iff.mp hsA with hEqA | hA
          · cases hEqA
          · exact (not_properSubterm_const hA).elim
        · rcases subterm_iff.mp hs1 with hEq | hps1
          · exact Or.inr (Set.mem_singleton_iff.mpr (by rw [hEq]))
          · rw [properSubterm_ex2F_iff] at hps1
            rcases hps1 with hsB | hs2
            · rcases subterm_iff.mp hsB with hEqB | hB
              · cases hEqB
              · exact (not_properSubterm_const hB).elim
            · rcases subterm_iff.mp hs2 with hEq | hps2
              · exfalso
                apply hnot_l
                rw [hEq]
                exact ProperSubterm.immediate ex2SymF ![ex2A, ex2F ex2B (ex2F ex2A (.var 0))] 1
              · rw [properSubterm_ex2F_iff] at hps2
                rcases hps2 with hsB2 | hs3
                · rcases subterm_iff.mp hsB2 with hEqB | hB
                  · cases hEqB
                  · exact (not_properSubterm_const hB).elim
                · rcases subterm_iff.mp hs3 with hEq | hps3
                  · exfalso
                    apply hnot_l
                    rw [hEq]
                    exact ProperSubterm.step ex2SymF ![ex2A, ex2F ex2B (ex2F ex2A (.var 0))] 1
                      (ProperSubterm.immediate ex2SymF ![ex2B, ex2F ex2A (.var 0)] 1)
                  · rw [properSubterm_ex2F_iff] at hps3
                    rcases hps3 with hsA2 | hsV
                    · rcases subterm_iff.mp hsA2 with hEqA | hA
                      · cases hEqA
                      · exact (not_properSubterm_const hA).elim
                    · rcases subterm_iff.mp hsV with hEqV | hV
                      · cases hEqV
                      · exact (not_properSubterm_var hV).elim
    · cases h2
      exfalso
      apply hnot_l
      rcases subterm_iff.mp husub with hEq | hps
      · rw [hEq]
        exact ProperSubterm.immediate ex2SymF ![ex2B, ex2F ex2B (ex2F ex2B (.var 0))] 1
      · exact ProperSubterm.step ex2SymF ![ex2B, ex2F ex2B (ex2F ex2B (.var 0))] 1 hps
  · rintro (rfl | rfl)
    · refine mem_dependencyPairs_iff.mpr
        ⟨ex2L1, ex2R1, ex2R1, Or.inl rfl, Subterm.refl _, ?_,
          ⟨2, ex2SymF, ![ex2A, ex2F ex2B (ex2F ex2B (ex2F ex2A (.var 0)))], rfl, hf_def⟩, rfl⟩
      intro hsub
      have hlt := hsub.termSize_lt
      have hsz1 : termSize ex2L1 = 7 := by
        simp only [ex2L1, termSize_ex2F, termSize_ex2A, termSize_ex2B, termSize_var]
      have hsz2 : termSize ex2R1 = 9 := by
        simp only [ex2R1, termSize_ex2F, termSize_ex2A, termSize_ex2B, termSize_var]
      omega
    · refine mem_dependencyPairs_iff.mpr
        ⟨ex2L1, ex2R1, ex2F ex2B (ex2F ex2B (ex2F ex2A (.var 0))), Or.inl rfl,
          subterm_iff.mpr (Or.inr (ProperSubterm.immediate ex2SymF
            ![ex2A, ex2F ex2B (ex2F ex2B (ex2F ex2A (.var 0)))] 1)), ?_,
          ⟨2, ex2SymF, ![ex2B, ex2F ex2B (ex2F ex2A (.var 0))], rfl, hf_def⟩, rfl⟩
      intro hsub
      have hlt := hsub.termSize_lt
      have hsz1 : termSize ex2L1 = 7 := by
        simp only [ex2L1, termSize_ex2F, termSize_ex2A, termSize_ex2B, termSize_var]
      have hsz2 : termSize (ex2F ex2B (ex2F ex2B (ex2F ex2A (.var 0)))) = 7 := by
        simp only [termSize_ex2F, termSize_ex2A, termSize_ex2B, termSize_var]
      omega

/-- Algebra `A` on `ℕ` for `markedLanguage ex2Lang` (Example `ex:spo`):
`f_A(x, y) = F_A(x, y) = x`, `a_A = 1`, `b_A = 0`. -/
@[instance_reducible]
def ex2Struct : (markedLanguage ex2Lang).Structure ℕ where
  funMap {n} sym xs :=
    match n, sym with
    | 0, Sum.inl .a | 0, Sum.inr .a => 1
    | 0, Sum.inl .b | 0, Sum.inr .b => 0
    | 2, Sum.inl () | 2, Sum.inr () => xs 0
  RelMap r _ := PEmpty.elim r

/-- Fresh-root interpretation `f^!_A(x, y) = y`, `F^!_A(x, y) = x`, `a^!_A = 1`, `b^!_A = 0`
(Example `ex:spo`). -/
def ex2FunMapBang : ∀ {n : ℕ}, (markedLanguage ex2Lang).Functions n → (Fin n → ℕ) → ℕ
  | 0, Sum.inl .a, _ | 0, Sum.inr .a, _ => 1
  | 0, Sum.inl .b, _ | 0, Sum.inr .b, _ => 0
  | 2, Sum.inl (), xs => xs 1
  | 2, Sum.inr (), xs => xs 0

/-- Weak order `≥_A` for Example 2. -/
def ex2Ge : (markedLanguage ex2Lang).Term ℕ → (markedLanguage ex2Lang).Term ℕ → Prop :=
  @algebraGe (markedLanguage ex2Lang) ℕ ℕ ex2Struct _

/-- Fresh-root weak relation `⊒_A` for Example 2. -/
def ex2Sqge : (markedLanguage ex2Lang).Term ℕ → (markedLanguage ex2Lang).Term ℕ → Prop :=
  @algebraBangSqge (markedLanguage ex2Lang) ℕ ℕ ex2Struct _ ex2FunMapBang

/-- Fresh-root strict relation `⊐_A` for Example 2. -/
def ex2Sqgt : (markedLanguage ex2Lang).Term ℕ → (markedLanguage ex2Lang).Term ℕ → Prop :=
  @algebraBangSqgt (markedLanguage ex2Lang) ℕ ℕ ex2Struct _ ex2FunMapBang

/-- Partial status `π(F) = [2]` (index `1 : Fin 2`) and `π(f) = π(a) = π(b) = []`
(Example `ex:spo`). -/
def ex2Status : PartialStatus (markedLanguage ex2Lang) where
  positions {n} sym :=
    match n, sym with
    | 2, Sum.inr () => [⟨1, by omega⟩]
    | _, _ => []
  strictlyIncreasing {n} sym := by
    match n, sym with
    | 0, _ => exact List.Pairwise.nil
    | 1, Sum.inl e => exact PEmpty.elim e
    | 1, Sum.inr e => exact PEmpty.elim e
    | 2, Sum.inl () => exact List.Pairwise.nil
    | 2, Sum.inr () => exact List.pairwise_singleton _ _
    | _ + 3, Sum.inl e => exact PEmpty.elim e
    | _ + 3, Sum.inr e => exact PEmpty.elim e

/-- `(≥_A, ⊒_A, ⊐_A)` is a reduction triple for Example 2 (`ex:spo`). -/
theorem ex2_triple : IsReductionTriple ex2Ge ex2Sqge ex2Sqgt := by
  refine @isReductionTriple_algebraBang (markedLanguage ex2Lang) ℕ ℕ ex2Struct _ _
    ex2FunMapBang ?_ ?_ Nat.lt_wfRel.wf
  · refine (@isWeaklyMonotoneAlgebra_iff (markedLanguage ex2Lang) ℕ ex2Struct _).mpr
      fun {n} sym xs ys hxy ↦ ?_
    match n, sym with
    | 0, Sum.inl .a | 0, Sum.inr .a => exact le_refl 1
    | 0, Sum.inl .b | 0, Sum.inr .b => exact le_refl 0
    | 1, Sum.inl e | 1, Sum.inr e => exact PEmpty.elim e
    | 2, Sum.inl () | 2, Sum.inr () => exact hxy 0
    | _ + 3, Sum.inl e | _ + 3, Sum.inr e => exact PEmpty.elim e
  · intro n sym xs ys hxy
    match n, sym with
    | 0, Sum.inl .a | 0, Sum.inr .a => exact le_refl 1
    | 0, Sum.inl .b | 0, Sum.inr .b => exact le_refl 0
    | 1, Sum.inl e | 1, Sum.inr e => exact PEmpty.elim e
    | 2, Sum.inl () => exact hxy 1
    | 2, Sum.inr () => exact hxy 0
    | _ + 3, Sum.inl e | _ + 3, Sum.inr e => exact PEmpty.elim e

private theorem realize_ex2_unmarkA (v : ℕ → ℕ) :
    @Term.realize (markedLanguage ex2Lang) ℕ ex2Struct ℕ v (unmarkTerm ex2A) = 1 := by
  rw [ex2A, unmarkTerm_func]
  rfl

private theorem realize_ex2_unmarkB (v : ℕ → ℕ) :
    @Term.realize (markedLanguage ex2Lang) ℕ ex2Struct ℕ v (unmarkTerm ex2B) = 0 := by
  rw [ex2B, unmarkTerm_func]
  rfl

private theorem realize_ex2_unmarkF (v : ℕ → ℕ) (s t : ex2Lang.Term ℕ) :
    @Term.realize (markedLanguage ex2Lang) ℕ ex2Struct ℕ v (unmarkTerm (ex2F s t)) =
      @Term.realize (markedLanguage ex2Lang) ℕ ex2Struct ℕ v (unmarkTerm s) := by
  rw [ex2F, unmarkTerm_func]
  rfl

private theorem ex2Status_positions_unmarkedF : ex2Status.positions ex2UnmarkedF = [] := rfl

private theorem ex2Status_positions_markedF :
    ex2Status.positions ex2MarkedF = [⟨1, by omega⟩] := rfl

/-- All rules of `ex2TRS` are weakly oriented by `≥_\mspo` (Example `ex:spo`). -/
theorem ex2_trs_oriented :
    ∀ ⦃l r : ex2Lang.Term ℕ⦄, (l, r) ∈ ex2TRS →
      mspoPairGe ex2Status ex2Ge ex2Sqge ex2Sqgt (unmarkTerm l) (unmarkTerm r) := by
  intro l r hmem
  rcases hmem with h1 | h2
  · cases h1
    refine mspoPairGe_iff.mpr ⟨?_, ?_⟩
    · refine (@algebraGe_iff (markedLanguage ex2Lang) ℕ ℕ ex2Struct _ _ _).mpr fun v ↦ ?_
      simp only [ex2L1, ex2R1, realize_ex2_unmarkF, realize_ex2_unmarkA, le_refl]
    · refine spoPairGe_iff.mpr (Or.inr (Or.inl
        ⟨2, ex2UnmarkedF, fun i ↦ unmarkTerm (![ex2A, ex2F ex2B (ex2F ex2A (.var 0))] i),
         2, ex2UnmarkedF,
         fun j ↦ unmarkTerm (![ex2A, ex2F ex2B (ex2F ex2B (ex2F ex2A (.var 0)))] j),
         unmarkTerm_func ex2SymF _, unmarkTerm_func ex2SymF _,
         (fun j hj ↦ by rw [ex2Status_positions_unmarkedF] at hj; cases hj), Or.inr ⟨?_, ?_⟩⟩))
      · refine (@algebraBangSqge_iff (markedLanguage ex2Lang) ℕ ℕ ex2Struct _ ex2FunMapBang _ _).mpr
          (Or.inr ⟨2, 2, ex2UnmarkedF,
            fun i ↦ unmarkTerm (![ex2A, ex2F ex2B (ex2F ex2A (.var 0))] i),
            ex2UnmarkedF,
            fun j ↦ unmarkTerm (![ex2A, ex2F ex2B (ex2F ex2B (ex2F ex2A (.var 0)))] j),
            unmarkTerm_func ex2SymF _, unmarkTerm_func ex2SymF _, fun v ↦ ?_⟩)
        change @Term.realize (markedLanguage ex2Lang) ℕ ex2Struct ℕ v
            (unmarkTerm (ex2F ex2B (ex2F ex2B (ex2F ex2A (.var 0))))) ≤
          @Term.realize (markedLanguage ex2Lang) ℕ ex2Struct ℕ v
            (unmarkTerm (ex2F ex2B (ex2F ex2A (.var 0))))
        simp only [realize_ex2_unmarkF, realize_ex2_unmarkB, le_refl]
      · rw [PartialStatus.apply_eq_map, PartialStatus.apply_eq_map, ex2Status_positions_unmarkedF]
        exact LexGe.nil []
  · cases h2
    refine mspoPairGe_iff.mpr ⟨?_, ?_⟩
    · refine (@algebraGe_iff (markedLanguage ex2Lang) ℕ ℕ ex2Struct _ _ _).mpr fun v ↦ ?_
      simp only [ex2L2, ex2R2, realize_ex2_unmarkF, realize_ex2_unmarkB, le_refl]
    · refine spoPairGe_iff.mpr (Or.inr (Or.inl
        ⟨2, ex2UnmarkedF, fun i ↦ unmarkTerm (![ex2B, ex2F ex2B (ex2F ex2B (.var 0))] i),
         2, ex2UnmarkedF, fun j ↦ unmarkTerm (![ex2B, ex2F ex2B (.var 0)] j),
         unmarkTerm_func ex2SymF _, unmarkTerm_func ex2SymF _,
         (fun j hj ↦ by rw [ex2Status_positions_unmarkedF] at hj; cases hj), Or.inr ⟨?_, ?_⟩⟩))
      · refine (@algebraBangSqge_iff (markedLanguage ex2Lang) ℕ ℕ ex2Struct _ ex2FunMapBang _ _).mpr
          (Or.inr ⟨2, 2, ex2UnmarkedF,
            fun i ↦ unmarkTerm (![ex2B, ex2F ex2B (ex2F ex2B (.var 0))] i),
            ex2UnmarkedF,
            fun j ↦ unmarkTerm (![ex2B, ex2F ex2B (.var 0)] j),
            unmarkTerm_func ex2SymF _, unmarkTerm_func ex2SymF _, fun v ↦ ?_⟩)
        change @Term.realize (markedLanguage ex2Lang) ℕ ex2Struct ℕ v
            (unmarkTerm (ex2F ex2B (.var 0))) ≤
          @Term.realize (markedLanguage ex2Lang) ℕ ex2Struct ℕ v
            (unmarkTerm (ex2F ex2B (ex2F ex2B (.var 0))))
        simp only [realize_ex2_unmarkF, realize_ex2_unmarkB, le_refl]
      · rw [PartialStatus.apply_eq_map, PartialStatus.apply_eq_map, ex2Status_positions_unmarkedF]
        exact LexGe.nil []

/-- All dependency pairs of `ex2TRS` are strictly oriented by `>_\spo` (Example `ex:spo`). -/
theorem ex2_dp_oriented :
    ∀ ⦃s t : (markedLanguage ex2Lang).Term ℕ⦄, (s, t) ∈ dependencyPairs ex2TRS →
      spoPairGt ex2Status ex2Sqge ex2Sqgt s t := by
  rw [ex2_dependencyPairs_eq]
  intro s t hmem
  have hsub_gt : spoPairGt ex2Status ex2Sqge ex2Sqgt
      (unmarkTerm (ex2F ex2B (ex2F ex2A (.var 0))))
      (unmarkTerm (ex2F ex2B (ex2F ex2B (ex2F ex2A (.var 0))))) := by
    refine spoPairGt_iff.mpr (Or.inr
      ⟨2, ex2UnmarkedF, fun i ↦ unmarkTerm (![ex2B, ex2F ex2A (.var 0)] i),
       2, ex2UnmarkedF, fun j ↦ unmarkTerm (![ex2B, ex2F ex2B (ex2F ex2A (.var 0))] j),
       unmarkTerm_func ex2SymF _, unmarkTerm_func ex2SymF _,
       (fun j hj ↦ by rw [ex2Status_positions_unmarkedF] at hj; cases hj), Or.inl ?_⟩)
    refine (@algebraBangSqgt_iff (markedLanguage ex2Lang) ℕ ℕ ex2Struct _ ex2FunMapBang _ _).mpr
      ⟨2, 2, ex2UnmarkedF, fun i ↦ unmarkTerm (![ex2B, ex2F ex2A (.var 0)] i),
       ex2UnmarkedF, fun j ↦ unmarkTerm (![ex2B, ex2F ex2B (ex2F ex2A (.var 0))] j),
       unmarkTerm_func ex2SymF _, unmarkTerm_func ex2SymF _, fun v ↦ ?_⟩
    change @Term.realize (markedLanguage ex2Lang) ℕ ex2Struct ℕ v
        (unmarkTerm (ex2F ex2B (ex2F ex2A (.var 0)))) <
      @Term.realize (markedLanguage ex2Lang) ℕ ex2Struct ℕ v
        (unmarkTerm (ex2F ex2A (.var 0)))
    simp only [realize_ex2_unmarkF, realize_ex2_unmarkA, realize_ex2_unmarkB]
    omega
  have hsub_ge : spoPairGe ex2Status ex2Sqge ex2Sqgt
      (unmarkTerm (ex2F ex2B (ex2F ex2A (.var 0))))
      (unmarkTerm (ex2F ex2B (ex2F ex2B (ex2F ex2A (.var 0))))) :=
    (spoPair_iff_gwpoPair_trivial ex2Status ex2Sqge ex2Sqgt _ _).1.mpr
      (gwpoPairGt_to_ge
        ((spoPair_iff_gwpoPair_trivial ex2Status ex2Sqge ex2Sqgt _ _).2.mp hsub_gt))
  have hrefl : ∀ u : (markedLanguage ex2Lang).Term ℕ,
      spoPairGe ex2Status ex2Sqge ex2Sqgt u u := fun u ↦
    (spoPair_iff_gwpoPair_trivial ex2Status ex2Sqge ex2Sqgt u u).1.mpr
      (gwpoPairGe_refl isReductionTriple_trivial.orderPair ex2_triple.orderPair
        (PartialStatus.isSimple_iff.mpr fun _ _ _ _ ↦ trivial) u)
  rcases hmem with h1 | h2
  · cases h1
    refine spoPairGt_iff.mpr (Or.inr
      ⟨2, ex2MarkedF, fun i ↦ unmarkTerm (![ex2A, ex2F ex2B (ex2F ex2A (.var 0))] i),
       2, ex2MarkedF, fun j ↦ unmarkTerm (![ex2A, ex2F ex2B (ex2F ex2B (ex2F ex2A (.var 0)))] j),
       markRoot_func ex2SymF _, markRoot_func ex2SymF _, fun j hj ↦ ?_, Or.inr ⟨?_, ?_⟩⟩)
    · rw [ex2Status_positions_markedF] at hj
      have hj1 : j = ⟨1, by omega⟩ := List.mem_singleton.mp hj
      subst hj1
      refine spoPairGt_iff.mpr (Or.inl
        ⟨2, ex2MarkedF, fun i ↦ unmarkTerm (![ex2A, ex2F ex2B (ex2F ex2A (.var 0))] i),
         markRoot_func ex2SymF _, ⟨1, by omega⟩,
         by rw [ex2Status_positions_markedF]; exact List.mem_singleton_self _, ?_⟩)
      exact hsub_ge
    · refine (@algebraBangSqge_iff (markedLanguage ex2Lang) ℕ ℕ ex2Struct _ ex2FunMapBang _ _).mpr
        (Or.inr ⟨2, 2, ex2MarkedF,
          fun i ↦ unmarkTerm (![ex2A, ex2F ex2B (ex2F ex2A (.var 0))] i),
          ex2MarkedF,
          fun j ↦ unmarkTerm (![ex2A, ex2F ex2B (ex2F ex2B (ex2F ex2A (.var 0)))] j),
          markRoot_func ex2SymF _, markRoot_func ex2SymF _, fun v ↦ ?_⟩)
      change @Term.realize (markedLanguage ex2Lang) ℕ ex2Struct ℕ v (unmarkTerm ex2A) ≤
        @Term.realize (markedLanguage ex2Lang) ℕ ex2Struct ℕ v (unmarkTerm ex2A)
      exact le_refl _
    · rw [PartialStatus.apply_eq_map, PartialStatus.apply_eq_map, ex2Status_positions_markedF]
      exact LexGt.head hsub_gt
  · cases h2
    refine spoPairGt_iff.mpr (Or.inr
      ⟨2, ex2MarkedF, fun i ↦ unmarkTerm (![ex2A, ex2F ex2B (ex2F ex2A (.var 0))] i),
       2, ex2MarkedF, fun j ↦ unmarkTerm (![ex2B, ex2F ex2B (ex2F ex2A (.var 0))] j),
       markRoot_func ex2SymF _, markRoot_func ex2SymF _, fun j hj ↦ ?_, Or.inl ?_⟩)
    · rw [ex2Status_positions_markedF] at hj
      have hj1 : j = ⟨1, by omega⟩ := List.mem_singleton.mp hj
      subst hj1
      refine spoPairGt_iff.mpr (Or.inl
        ⟨2, ex2MarkedF, fun i ↦ unmarkTerm (![ex2A, ex2F ex2B (ex2F ex2A (.var 0))] i),
         markRoot_func ex2SymF _, ⟨1, by omega⟩,
         by rw [ex2Status_positions_markedF]; exact List.mem_singleton_self _, ?_⟩)
      exact hrefl _
    · refine (@algebraBangSqgt_iff (markedLanguage ex2Lang) ℕ ℕ ex2Struct _ ex2FunMapBang _ _).mpr
        ⟨2, 2, ex2MarkedF, fun i ↦ unmarkTerm (![ex2A, ex2F ex2B (ex2F ex2A (.var 0))] i),
         ex2MarkedF, fun j ↦ unmarkTerm (![ex2B, ex2F ex2B (ex2F ex2A (.var 0))] j),
         markRoot_func ex2SymF _, markRoot_func ex2SymF _, fun v ↦ ?_⟩
      change @Term.realize (markedLanguage ex2Lang) ℕ ex2Struct ℕ v (unmarkTerm ex2B) <
        @Term.realize (markedLanguage ex2Lang) ℕ ex2Struct ℕ v (unmarkTerm ex2A)
      simp only [realize_ex2_unmarkA, realize_ex2_unmarkB]
      omega

/-- **Example 2 (`ex:spo`, Section 3)**: Zantema's `z08` TRS is terminating, certified by
`isReductionPair_mspoPair` and `terminating_of_dependencyPairs`. -/
theorem ex2_terminating : Terminating (RewriteStep ex2TRS) :=
  terminating_of_dependencyPairs ex2_isStandard
    (isReductionPair_mspoPair (hasBoundedArity_markedLanguage hasBoundedArity_ex2Lang) ex2_triple)
    ex2_trs_oriented ex2_dp_oriented

end Example2

/-! ### Example 3 (`ex:non-simulation`, Section 3): Non-Simulation Without Totality -/

section Example3

/-- Signature with a single unary function symbol `f` (Example `ex:non-simulation`). -/
@[expose]
def ex3Lang : Language.{0, 0} where
  Functions
    | 1 => Unit
    | _ => PEmpty
  Relations _ := PEmpty

/-- `ex3Lang` has bounded arity `1`. -/
theorem hasBoundedArity_ex3Lang : HasBoundedArity ex3Lang := by
  refine hasBoundedArity_iff.mpr ⟨1, fun {n} sym ↦ ?_⟩
  match n with
  | 0 => exact PEmpty.elim sym
  | 1 => exact le_refl 1
  | _ + 2 => exact PEmpty.elim sym

/-- Application of the single unary symbol `f` in `ex3Lang`. -/
def ex3AppF {α : Type*} (t : ex3Lang.Term α) : ex3Lang.Term α :=
  Term.func (L := ex3Lang) (l := 1) () ![t]

/-- Partial status with `π(f) = []` (Example `ex:non-simulation`). -/
def ex3Status : PartialStatus ex3Lang where
  positions _ := []
  strictlyIncreasing _ := List.Pairwise.nil

/-- Algebra `A` on `ℕ` with `f_A(x) = x + 1` (Example `ex:non-simulation`). -/
@[instance_reducible]
def ex3StructA : ex3Lang.Structure ℕ where
  funMap {n} sym xs :=
    match n, sym with
    | 1, () => xs 0 + 1
  RelMap r _ := PEmpty.elim r

/-- Weak order `≥_A` induced by `ex3StructA`. -/
def ex3GeA {α : Type*} : ex3Lang.Term α → ex3Lang.Term α → Prop :=
  @algebraGe ex3Lang α ℕ ex3StructA _

/-- Strict order `>_A` induced by `ex3StructA`. -/
def ex3GtA {α : Type*} : ex3Lang.Term α → ex3Lang.Term α → Prop :=
  @algebraGt ex3Lang α ℕ ex3StructA _

/-- `(≥_A, ≥_A, >_A)` is a reduction triple for `ex3Lang`. -/
theorem ex3_tripleA {α : Type*} :
    IsReductionTriple (ex3GeA (α := α)) ex3GeA ex3GtA := by
  refine @isReductionTriple_algebra ex3Lang α ℕ ex3StructA _ _ ?_ Nat.lt_wfRel.wf
  refine (@isWeaklyMonotoneAlgebra_iff ex3Lang ℕ ex3StructA _).mpr fun {n} sym xs ys hxy ↦ ?_
  match n, sym with
  | 0, e => exact PEmpty.elim e
  | 1, () => exact Nat.add_le_add_right (hxy 0) 1
  | _ + 2, e => exact PEmpty.elim e

/-- `≥_A` is vacuously simple with respect to `ex3Status` (`π(f) = []`). -/
theorem ex3_simple {α : Type*} : ex3Status.IsSimple (ex3GeA (α := α)) :=
  PartialStatus.isSimple_iff.mpr fun _ _ _ hi ↦ by cases hi

/-- **Example 3 (`ex:non-simulation`, part 1a)**: For any second relation pair `(sqgeB, sqgtB)`,
`f(x) ≥_\gwpo x` holds by Case 1. -/
theorem ex3_gwpo_ge {α : Type*} (sqgeB sqgtB : ex3Lang.Term α → ex3Lang.Term α → Prop) (x : α) :
    gwpoPairGe ex3Status ex3GeA ex3GtA sqgeB sqgtB (ex3AppF (.var x)) (.var x) := by
  refine gwpoPairGe_iff.mpr (Or.inl ((@algebraGt_iff ex3Lang α ℕ ex3StructA _ _ _).mpr fun v ↦ ?_))
  change v x < v x + 1
  omega

/-- **Example 3 (`ex:non-simulation`, part 1b)**: For any second relation pair `(sqgeB, sqgtB)`,
`f(x) >_\gwpo x` holds by Case 1. -/
theorem ex3_gwpo_gt {α : Type*} (sqgeB sqgtB : ex3Lang.Term α → ex3Lang.Term α → Prop) (x : α) :
    gwpoPairGt ex3Status ex3GeA ex3GtA sqgeB sqgtB (ex3AppF (.var x)) (.var x) := by
  refine gwpoPairGt_iff.mpr (Or.inl ((@algebraGt_iff ex3Lang α ℕ ex3StructA _ _ _).mpr fun v ↦ ?_))
  change v x < v x + 1
  omega

/-- **Example 3 (`ex:non-simulation`, part 2a)**: No SPO `≥_\spo` under `π(f) = []` (regardless
of the underlying order pair `(sqge, sqgt)`) satisfies `f(x) ≥_\spo x`. -/
theorem ex3_spo_not_ge {α : Type*} (sqge sqgt : ex3Lang.Term α → ex3Lang.Term α → Prop) (x : α) :
    ¬ spoPairGe ex3Status sqge sqgt (ex3AppF (.var x)) (.var x) := by
  intro h
  rcases spoPairGe_iff.mp h with
    ⟨_, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, _, _, _, hEq, _, _⟩ | ⟨_, hEq, _⟩
  · cases hi
  · cases hEq
  · cases hEq

/-- **Example 3 (`ex:non-simulation`, part 2b)**: No SPO `>_\spo` under `π(f) = []` (regardless
of the underlying order pair `(sqge, sqgt)`) satisfies `f(x) >_\spo x`. -/
theorem ex3_spo_not_gt {α : Type*} (sqge sqgt : ex3Lang.Term α → ex3Lang.Term α → Prop) (x : α) :
    ¬ spoPairGt ex3Status sqge sqgt (ex3AppF (.var x)) (.var x) := by
  intro h
  rcases spoPairGt_iff.mp h with ⟨_, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, _, _, _, hEq, _, _⟩
  · cases hi
  · cases hEq

/-- Totality of `π` in Theorem `thm:mgwpo-mspo2` is essential: for `ex3Status`, `ex3_tripleA`,
and the trivial second triple, `>_\spo` is strictly contained in `>_\gwpo`
(and `≥_\mspo ≠ ≥_\mgwpo`). -/
theorem ex3_strict_inclusion :
    spoPairGt ex3Status
      (lexCombGe (ex3GeA (α := ℕ)) ex3GtA (fun _ _ ↦ True))
      (lexCombGt ex3GeA ex3GtA (fun _ _ ↦ False)) ≠
    gwpoPairGt ex3Status ex3GeA ex3GtA (fun _ _ ↦ True) (fun _ _ ↦ False) := by
  intro hEq
  have hgt := ex3_gwpo_gt (fun _ _ ↦ True) (fun _ _ ↦ False) (0 : ℕ)
  rw [← hEq] at hgt
  exact ex3_spo_not_gt _ _ 0 hgt

/-- Strict subterm property of `>_A` for `ex3StructA` (`f_A(x) = x + 1`), providing a concrete
non-degenerate witness for Proposition `prop:kbo-like-gwpo`. -/
theorem ex3_strict_subterm {α : Type*} : HasSubtermProperty (ex3GtA (α := α)) := by
  refine hasSubtermProperty_of_trans_arg ex3_tripleA.orderPair.gt_trans fun {n} sym ts i ↦ ?_
  match n, sym with
  | 0, e => exact PEmpty.elim e
  | 1, () =>
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    refine (@algebraGt_iff ex3Lang α ℕ ex3StructA _ _ _).mpr fun v ↦ ?_
    change @Term.realize ex3Lang ℕ ex3StructA α v (ts 0) <
      @Term.realize ex3Lang ℕ ex3StructA α v (ts 0) + 1
    omega
  | _ + 2, e => exact PEmpty.elim e

/-- Concrete non-degenerate witness for Proposition `prop:kbo-like-gwpo` (`gwpo_eq_gwpoKbo`):
on `ex3Lang` with `f_A(x) = x + 1`, `gwpo = gwpoKbo` and both orient `f(x) > x`. -/
theorem ex3_kbo_witness :
    gwpo (ex3GeA (α := ℕ)) ex3GtA (fun _ _ ↦ True) (fun _ _ ↦ False) =
      gwpoKbo ex3GeA ex3GtA (fun _ _ ↦ True) (fun _ _ ↦ False) ∧
    gwpoKbo (ex3GeA (α := ℕ)) ex3GtA (fun _ _ ↦ True) (fun _ _ ↦ False)
      (ex3AppF (.var 0)) (.var 0) := by
  refine ⟨gwpo_eq_gwpoKbo ex3_tripleA.orderPair ex3_strict_subterm, ?_⟩
  refine gwpoKbo_iff.mpr (Or.inl ((@algebraGt_iff ex3Lang ℕ ℕ ex3StructA _ _ _).mpr fun v ↦ ?_))
  change v 0 < v 0 + 1
  omega

end Example3

end Papers.arxiv_2605_29393

end
