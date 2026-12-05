module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikoláš Janota, Michael Rawson, Stephan
   Schulz, "Case Study: Saturations as Explicit Models in Equational Theories",
   arXiv:2602.16324, https://arxiv.org/abs/2602.16324. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16324.EquationalExamples

import Cslib.Foundations.Relation.Confluence
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Case Study 1: Figure 1 Convergent Rewrite System and Infinite Countermodel for `118 → 274`

This module formalizes the 16-rule confluent and terminating rewrite system from Figure 1
(`fig:rw`, `main.tex:367-414`) of Mikoláš Janota, Michael Rawson, and Stephan Schulz, *Case Study:
Saturations as Explicit Models in Equational Theories* (`arXiv:2602.16324`), proving both
termination (via LPO with `* ≻ f₀ ≻ f₁ ≻ f₄ ≻ f₃ ≻ f₂ ≻ b ≻ a`) and confluence (via all 22
critical pairs and Newman's lemma from `Cslib`), and instantiating the Section 3 explicit Herbrand
model construction to obtain an explicit infinite countermodel to `118 → 274`.

## Main definitions

- `Fig1Const`, `Fig1Bin`, `fig1Lang`: the signature `{*, f₀, f₁, a, b, f₂, f₃, f₄}` of Figure 1.
- `fig1Prec` and `fig1Ord`: LPO ordering with `* ≻ f₀ ≻ f₁ ≻ f₄ ≻ f₃ ≻ f₂ ≻ b ≻ a`.
- `fig1Rules`: the exact 16 rewrite rules of Figure 1 (`main.tex:372-391`).
- `Countermodel118_274` and `cm118Mul`: the explicit infinite Herbrand countermodel.

## Main results

- `fig1Rules_preordered`: every rule of Figure 1 is strictly oriented left-to-right by `fig1Ord`.
- `fig1Rules_terminating` and `fig1Rules_convergent`: termination and confluence of Figure 1.
- `countermodel118_274_satisfies_118`: `Countermodel118_274` satisfies Equation `118`.
- `countermodel118_274_vampire_defs`: `Countermodel118_274` satisfies Vampire's five auxiliary
  definitions `f₀, f₁, f₂, f₃, f₄` (`main.tex:407-411`).
- `countermodel118_274_not_274`: `a` and `((b * a) * b) * b` normalise to distinct normal forms
  `a` and `f₄`, refuting Equation `274`.
- `countermodel118_274_infinite` and `not_imp_118_274`: `Countermodel118_274` is an infinite
  countermodel to `118 → 274`.
-/

public section

namespace Papers.arxiv_2602_16324

open FirstOrder FirstOrder.Language

/-! ### Signature, LPO precedence, and the 16 rewrite rules of Figure 1 -/

/-- Constants `{a, b, f₂, f₃, f₄}` of Figure 1 (`main.tex:372-412`). -/
public inductive Fig1Const : Type where
  | a : Fig1Const
  | b : Fig1Const
  | f2 : Fig1Const
  | f3 : Fig1Const
  | f4 : Fig1Const
  deriving DecidableEq

/-- Binary function symbols `{*, f₀, f₁}` of Figure 1 (`main.tex:372-412`). -/
public inductive Fig1Bin : Type where
  | mul : Fig1Bin
  | f0 : Fig1Bin
  | f1 : Fig1Bin
  deriving DecidableEq

/-- First-order algebraic signature of Figure 1 (`fig:rw`). -/
@[expose] public def fig1Lang : Language.{0, 0} where
  Functions
    | 0 => Fig1Const
    | 2 => Fig1Bin
    | _ => PEmpty
  Relations _ := PEmpty

/-- Constant term in `fig1Lang`. -/
@[expose] public def fig1C {V : Type*} (c : Fig1Const) : fig1Lang.Term V :=
  Term.func (l := 0) c Fin.elim0

/-- Binary application term in `fig1Lang`. -/
@[expose] public def fig1B {V : Type*} (op : Fig1Bin) (s t : fig1Lang.Term V) :
    fig1Lang.Term V :=
  Term.func (l := 2) op ![s, t]

/-- Term shorthand `s * t` in `fig1Lang`. -/
public abbrev fig1Mul {V : Type*} (s t : fig1Lang.Term V) : fig1Lang.Term V :=
  fig1B .mul s t

/-- Term shorthand `f₀(s, t)` in `fig1Lang`. -/
public abbrev fig1F0 {V : Type*} (s t : fig1Lang.Term V) : fig1Lang.Term V :=
  fig1B .f0 s t

/-- Term shorthand `f₁(s, t)` in `fig1Lang`. -/
public abbrev fig1F1 {V : Type*} (s t : fig1Lang.Term V) : fig1Lang.Term V :=
  fig1B .f1 s t

/-- Constant `a` in `fig1Lang`. -/
public abbrev fig1A {V : Type*} : fig1Lang.Term V := fig1C .a

/-- Constant `b` in `fig1Lang`. -/
public abbrev fig1ConstB {V : Type*} : fig1Lang.Term V := fig1C .b

/-- Constant `f₂` in `fig1Lang`. -/
public abbrev fig1F2 {V : Type*} : fig1Lang.Term V := fig1C .f2

/-- Constant `f₃` in `fig1Lang`. -/
public abbrev fig1F3 {V : Type*} : fig1Lang.Term V := fig1C .f3

/-- Constant `f₄` in `fig1Lang`. -/
public abbrev fig1F4 {V : Type*} : fig1Lang.Term V := fig1C .f4

/-- Symbol rank encoding the precedence `* ≻ f₀ ≻ f₁ ≻ f₄ ≻ f₃ ≻ f₂ ≻ b ≻ a`. -/
@[expose] public def fig1Rank : (Σ n, fig1Lang.Functions n) → ℕ
  | ⟨0, Fig1Const.a⟩ => 0
  | ⟨0, Fig1Const.b⟩ => 1
  | ⟨0, Fig1Const.f2⟩ => 2
  | ⟨0, Fig1Const.f3⟩ => 3
  | ⟨0, Fig1Const.f4⟩ => 4
  | ⟨2, Fig1Bin.f1⟩ => 5
  | ⟨2, Fig1Bin.f0⟩ => 6
  | ⟨2, Fig1Bin.mul⟩ => 7
  | ⟨1, e⟩ => PEmpty.elim e
  | ⟨_ + 3, e⟩ => PEmpty.elim e

private theorem fig1Rank_injective : Function.Injective fig1Rank := by
  rintro ⟨m, f⟩ ⟨n, g⟩ h
  match m, f, n, g with
  | 0, c₁, 0, c₂ =>
    cases c₁ <;> cases c₂ <;> first | rfl | (simp [fig1Rank] at h)
  | 2, b₁, 2, b₂ =>
    cases b₁ <;> cases b₂ <;> first | rfl | (simp [fig1Rank] at h)
  | 0, c₁, 2, b₂ =>
    cases c₁ <;> cases b₂ <;> simp [fig1Rank] at h
  | 2, b₁, 0, c₂ =>
    cases b₁ <;> cases c₂ <;> simp [fig1Rank] at h
  | 1, e, _, _ => exact PEmpty.elim e
  | _ + 3, e, _, _ => exact PEmpty.elim e
  | _, _, 1, e => exact PEmpty.elim e
  | _, _, _ + 3, e => exact PEmpty.elim e

/-- LPO symbol precedence `* ≻ f₀ ≻ f₁ ≻ f₄ ≻ f₃ ≻ f₂ ≻ b ≻ a` for Figure 1. -/
public def fig1Prec : SymbolPrecedence fig1Lang where
  lt x y := fig1Rank x < fig1Rank y
  irrefl _ := Nat.lt_irrefl _
  trans := Nat.lt_trans
  total hne := Nat.lt_or_gt_of_ne fun h ↦ hne (fig1Rank_injective h)
  wf := InvImage.wf fig1Rank Nat.lt_wfRel.wf

/-- LPO ground term ordering for Figure 1. -/
public def fig1Ord : GroundTermOrdering fig1Lang :=
  lpoOrdering fig1Prec

/-- The 16 rewrite rules of Figure 1 (`fig:rw`, `main.tex:372-391`), indexed by `Fin 16`, with
variable `0` for `x` and variable `1` for `y`. -/
@[expose] public def fig1RuleList : List (Equation fig1Lang (Fin 2)) :=
  let x : fig1Lang.Term (Fin 2) := Term.var 0
  let y : fig1Lang.Term (Fin 2) := Term.var 1
  [ ⟨fig1Mul fig1F2 fig1F4, fig1F0 fig1ConstB fig1F4⟩,
    ⟨fig1F0 (fig1F0 (fig1F0 x x) x) x, x⟩,
    ⟨fig1Mul fig1F2 fig1A, fig1F0 fig1ConstB fig1A⟩,
    ⟨fig1F0 fig1F2 fig1ConstB, fig1F4⟩,
    ⟨fig1Mul y (fig1F0 x y), x⟩,
    ⟨fig1F0 x (fig1F0 x x), x⟩,
    ⟨fig1Mul x (fig1F0 x y), fig1F0 y (fig1F0 x y)⟩,
    ⟨fig1Mul (fig1Mul x y) y, fig1F0 x y⟩,
    ⟨fig1Mul fig1F4 fig1ConstB, fig1F0 fig1F3 fig1ConstB⟩,
    ⟨fig1Mul fig1ConstB fig1A, fig1F2⟩,
    ⟨fig1Mul fig1F3 fig1ConstB, fig1F4⟩,
    ⟨fig1F1 y x, x⟩,
    ⟨fig1Mul fig1F2 fig1ConstB, fig1F3⟩,
    ⟨fig1Mul (fig1F0 x y) y, fig1F0 (fig1Mul x y) y⟩,
    ⟨fig1Mul fig1ConstB fig1F4, fig1F2⟩,
    ⟨fig1Mul x x, fig1F0 (fig1F0 x x) x⟩ ]

/-- The set of 16 rewrite rules in Figure 1 (`main.tex:372-391`). -/
@[expose] public def fig1Rules : Set (Equation fig1Lang (Fin 2)) :=
  { r | r ∈ fig1RuleList }

/-! ### Basic term helpers and pre-ordered LPO termination of Figure 1 -/

private theorem fig1C_subst {α β : Type*} (c : Fig1Const) (σ : α → fig1Lang.Term β) :
    (fig1C c).subst σ = fig1C c := by
  simp only [fig1C, Term.subst]
  congr 1; funext i; exact Fin.elim0 i

private theorem fig1B_subst {α β : Type*} (op : Fig1Bin) (s t : fig1Lang.Term α)
    (σ : α → fig1Lang.Term β) :
    (fig1B op s t).subst σ = fig1B op (s.subst σ) (t.subst σ) := by
  simp only [fig1B, Term.subst]
  congr 1; funext i; fin_cases i <;> rfl

private theorem fig1B_eq_iff {op₁ op₂ : Fig1Bin} {u₁ v₁ u₂ v₂ : GroundTerm fig1Lang} :
    fig1B op₁ u₁ v₁ = fig1B op₂ u₂ v₂ ↔ op₁ = op₂ ∧ u₁ = u₂ ∧ v₁ = v₂ := by
  constructor
  · intro h
    injection h with _ hop hts
    exact ⟨hop, congrFun hts 0, congrFun hts 1⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

private theorem fig1C_eq_iff {c₁ c₂ : Fig1Const} :
    (fig1C c₁ : GroundTerm fig1Lang) = fig1C c₂ ↔ c₁ = c₂ := by
  constructor
  · intro h
    injection h
  · rintro rfl; rfl

private theorem groundTermSize_fig1B (op : Fig1Bin) (u v : GroundTerm fig1Lang) :
    groundTermSize (fig1B op u v) = 1 + groundTermSize u + groundTermSize v := by
  have h : groundTermSize (fig1B op u v) = 1 + ∑ i : Fin 2, groundTermSize (![u, v] i) :=
    groundTermSize_func (L := fig1Lang) (n := 2) (op : fig1Lang.Functions 2) ![u, v]
  rw [h]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  omega

private theorem lpoGt_mul_const (u v : GroundTerm fig1Lang) (c : Fig1Const) :
    LpoGt fig1Prec.lt (fig1Mul u v) (fig1C c) :=
  .prec_gt (by cases c <;> decide : fig1Rank ⟨0, c⟩ < fig1Rank ⟨2, Fig1Bin.mul⟩)
    (fun j ↦ Fin.elim0 j)

private theorem lpoGt_f0_const (u v : GroundTerm fig1Lang) (c : Fig1Const) :
    LpoGt fig1Prec.lt (fig1F0 u v) (fig1C c) :=
  .prec_gt (by cases c <;> decide : fig1Rank ⟨0, c⟩ < fig1Rank ⟨2, Fig1Bin.f0⟩)
    (fun j ↦ Fin.elim0 j)

private theorem lpoGt_mul_f0 {u v a b : GroundTerm fig1Lang}
    (ha : LpoGt fig1Prec.lt (fig1Mul u v) a) (hb : LpoGt fig1Prec.lt (fig1Mul u v) b) :
    LpoGt fig1Prec.lt (fig1Mul u v) (fig1F0 a b) :=
  .prec_gt (by decide : fig1Rank ⟨2, Fig1Bin.f0⟩ < fig1Rank ⟨2, Fig1Bin.mul⟩)
    (fun j ↦ match j with | ⟨0, _⟩ => ha | ⟨1, _⟩ => hb)

/-- Every one of the 16 rewrite rules in Figure 1 (`fig:rw`) is pre-ordered left-to-right under the
LPO ordering `fig1Ord` (`* ≻ f₀ ≻ f₁ ≻ f₄ ≻ f₃ ≻ f₂ ≻ b ≻ a`). -/
theorem fig1Rules_preordered : IsPreordered fig1Rules fig1Ord.lt := by
  intro eq heq σ
  rw [fig1Ord, lpoOrdering_lt]
  simp only [fig1Rules, Set.mem_ofPred_eq, fig1RuleList, List.mem_cons, List.not_mem_nil,
    or_false] at heq
  rcases heq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [fig1B_subst, fig1C_subst, Term.subst]
  · -- R1: f₂ * f₄ → f₀(b, f₄)
    exact lpoGt_mul_f0 (lpoGt_mul_const _ _ .b) (.subterm_eq 1 rfl)
  · -- R2: f₀(f₀(f₀(x, x), x), x) → x
    exact .subterm_eq 1 rfl
  · -- R3: f₂ * a → f₀(b, a)
    exact lpoGt_mul_f0 (lpoGt_mul_const _ _ .b) (.subterm_eq 1 rfl)
  · -- R4: f₀(f₂, b) → f₄
    exact lpoGt_f0_const _ _ .f4
  · -- R5: y * f₀(x, y) → x
    exact .subterm_gt 1 (.subterm_eq 0 rfl)
  · -- R6: f₀(x, f₀(x, x)) → x
    exact .subterm_eq 0 rfl
  · -- R7: x * f₀(x, y) → f₀(y, f₀(x, y))
    exact lpoGt_mul_f0 (.subterm_gt 1 (.subterm_eq 1 rfl)) (.subterm_eq 1 rfl)
  · -- R8: (x * y) * y → f₀(x, y)
    exact lpoGt_mul_f0 (.subterm_gt 0 (.subterm_eq 0 rfl)) (.subterm_eq 1 rfl)
  · -- R9: f₄ * b → f₀(f₃, b)
    exact lpoGt_mul_f0 (lpoGt_mul_const _ _ .f3) (.subterm_eq 1 rfl)
  · -- R10: b * a → f₂
    exact lpoGt_mul_const _ _ .f2
  · -- R11: f₃ * b → f₄
    exact lpoGt_mul_const _ _ .f4
  · -- R12: f₁(y, x) → x
    exact .subterm_eq 1 rfl
  · -- R13: f₂ * b → f₃
    exact lpoGt_mul_const _ _ .f3
  · -- R14: f₀(x, y) * y → f₀(x * y, y)
    refine lpoGt_mul_f0 ?_ (.subterm_eq 1 rfl)
    refine .lex_gt 0 (fun i hi ↦ False.elim (Nat.not_lt_zero i.val hi))
      (.subterm_eq 0 rfl) (fun j ↦ match j with
        | ⟨0, _⟩ => .subterm_gt 0 (.subterm_eq 0 rfl)
        | ⟨1, _⟩ => .subterm_eq 1 rfl)
  · -- R15: b * f₄ → f₂
    exact lpoGt_mul_const _ _ .f2
  · -- R16: x * x → f₀(f₀(x, x), x)
    exact lpoGt_mul_f0 (lpoGt_mul_f0 (.subterm_eq 0 rfl) (.subterm_eq 0 rfl))
      (.subterm_eq 0 rfl)

/-- For Figure 1, ordered rewriting under `fig1Ord` coincides with directed rewriting. -/
theorem fig1_orderedRewrite_eq_directedRewrite :
    OrderedRewrite fig1Rules fig1Ord.lt = DirectedRewrite fig1Rules :=
  orderedRewrite_eq_directedRewrite_of_preordered fig1Rules_preordered

/-- Termination of Figure 1 (`fig:rw`, `main.tex:394`). -/
theorem fig1Rules_terminating : Relation.Terminating (DirectedRewrite fig1Rules) :=
  directedRewrite_terminating_of_preordered fig1Rules_preordered

/-! ### Explicit root/context step presentation for Figure 1 confluence -/

private inductive Fig1Root : GroundTerm fig1Lang → GroundTerm fig1Lang → Prop where
  | r1 : Fig1Root (fig1Mul fig1F2 fig1F4) (fig1F0 fig1ConstB fig1F4)
  | r2 (x : GroundTerm fig1Lang) : Fig1Root (fig1F0 (fig1F0 (fig1F0 x x) x) x) x
  | r3 : Fig1Root (fig1Mul fig1F2 fig1A) (fig1F0 fig1ConstB fig1A)
  | r4 : Fig1Root (fig1F0 fig1F2 fig1ConstB) fig1F4
  | r5 (x y : GroundTerm fig1Lang) : Fig1Root (fig1Mul y (fig1F0 x y)) x
  | r6 (x : GroundTerm fig1Lang) : Fig1Root (fig1F0 x (fig1F0 x x)) x
  | r7 (x y : GroundTerm fig1Lang) : Fig1Root (fig1Mul x (fig1F0 x y)) (fig1F0 y (fig1F0 x y))
  | r8 (x y : GroundTerm fig1Lang) : Fig1Root (fig1Mul (fig1Mul x y) y) (fig1F0 x y)
  | r9 : Fig1Root (fig1Mul fig1F4 fig1ConstB) (fig1F0 fig1F3 fig1ConstB)
  | r10 : Fig1Root (fig1Mul fig1ConstB fig1A) fig1F2
  | r11 : Fig1Root (fig1Mul fig1F3 fig1ConstB) fig1F4
  | r12 (x y : GroundTerm fig1Lang) : Fig1Root (fig1F1 y x) x
  | r13 : Fig1Root (fig1Mul fig1F2 fig1ConstB) fig1F3
  | r14 (x y : GroundTerm fig1Lang) : Fig1Root (fig1Mul (fig1F0 x y) y) (fig1F0 (fig1Mul x y) y)
  | r15 : Fig1Root (fig1Mul fig1ConstB fig1F4) fig1F2
  | r16 (x : GroundTerm fig1Lang) : Fig1Root (fig1Mul x x) (fig1F0 (fig1F0 x x) x)

private inductive Fig1Step : GroundTerm fig1Lang → GroundTerm fig1Lang → Prop where
  | root {s t} : Fig1Root s t → Fig1Step s t
  | left (op : Fig1Bin) {u u' v} : Fig1Step u u' → Fig1Step (fig1B op u v) (fig1B op u' v)
  | right (op : Fig1Bin) {u v v'} : Fig1Step v v' → Fig1Step (fig1B op u v) (fig1B op u v')

private theorem fig1Root_to_directed {s t : GroundTerm fig1Lang} (h : Fig1Root s t) :
    DirectedRewrite fig1Rules s t := by
  have mkStep (k : Fin 16) (σ : Fin 2 → GroundTerm fig1Lang) :
      DirectedRewrite fig1Rules ((fig1RuleList[k.val]).lhs.subst σ)
        ((fig1RuleList[k.val]).rhs.subst σ) :=
    DirectedRewrite.step (R := fig1Rules) .hole (List.getElem_mem k.isLt) σ
  cases h with
  | r1 => simpa [fig1RuleList, fig1B_subst, fig1C_subst] using mkStep 0 ![fig1A, fig1A]
  | r2 => simpa [fig1RuleList, fig1B_subst, Term.subst] using mkStep 1 ![t, fig1A]
  | r3 => simpa [fig1RuleList, fig1B_subst, fig1C_subst] using mkStep 2 ![fig1A, fig1A]
  | r4 => simpa [fig1RuleList, fig1B_subst, fig1C_subst] using mkStep 3 ![fig1A, fig1A]
  | r5 _ y => simpa [fig1RuleList, fig1B_subst, Term.subst] using mkStep 4 ![t, y]
  | r6 => simpa [fig1RuleList, fig1B_subst, Term.subst] using mkStep 5 ![t, fig1A]
  | r7 x y => simpa [fig1RuleList, fig1B_subst, Term.subst] using mkStep 6 ![x, y]
  | r8 x y => simpa [fig1RuleList, fig1B_subst, Term.subst] using mkStep 7 ![x, y]
  | r9 => simpa [fig1RuleList, fig1B_subst, fig1C_subst] using mkStep 8 ![fig1A, fig1A]
  | r10 => simpa [fig1RuleList, fig1B_subst, fig1C_subst] using mkStep 9 ![fig1A, fig1A]
  | r11 => simpa [fig1RuleList, fig1B_subst, fig1C_subst] using mkStep 10 ![fig1A, fig1A]
  | r12 _ y => simpa [fig1RuleList, fig1B_subst, Term.subst] using mkStep 11 ![t, y]
  | r13 => simpa [fig1RuleList, fig1B_subst, fig1C_subst] using mkStep 12 ![fig1A, fig1A]
  | r14 x y => simpa [fig1RuleList, fig1B_subst, Term.subst] using mkStep 13 ![x, y]
  | r15 => simpa [fig1RuleList, fig1B_subst, fig1C_subst] using mkStep 14 ![fig1A, fig1A]
  | r16 x => simpa [fig1RuleList, fig1B_subst, Term.subst] using mkStep 15 ![x, fig1A]

private theorem fig1Step_eq_directedRewrite : Fig1Step = DirectedRewrite fig1Rules := by
  funext s t
  apply propext
  constructor
  · intro h
    induction h with
    | root hr => exact fig1Root_to_directed hr
    | @left op u u' v _ ih =>
      have hctx := directedRewrite_contextClosed fig1Rules (n := 2)
        (op : fig1Lang.Functions 2) ![u, v] 0 ih
      have h1 : Function.update ![u, v] 0 u = ![u, v] := by funext i; fin_cases i <;> rfl
      have h2 : Function.update ![u, v] 0 u' = ![u', v] := by funext i; fin_cases i <;> rfl
      simpa [fig1B, h1, h2] using hctx
    | @right op u v v' _ ih =>
      have hctx := directedRewrite_contextClosed fig1Rules (n := 2)
        (op : fig1Lang.Functions 2) ![u, v] 1 ih
      have h1 : Function.update ![u, v] 1 v = ![u, v] := by funext i; fin_cases i <;> rfl
      have h2 : Function.update ![u, v] 1 v' = ![u, v'] := by funext i; fin_cases i <;> rfl
      simpa [fig1B, h1, h2] using hctx
  · intro h
    cases h with
    | @step C rule hrule σ =>
      have hbase : Fig1Step (rule.lhs.subst σ) (rule.rhs.subst σ) := by
        simp only [fig1Rules, Set.mem_ofPred_eq, fig1RuleList, List.mem_cons, List.not_mem_nil,
          or_false] at hrule
        rcases hrule with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [fig1B_subst, fig1C_subst, Term.subst]
        · exact .root .r1
        · exact .root (.r2 _)
        · exact .root .r3
        · exact .root .r4
        · exact .root (.r5 _ _)
        · exact .root (.r6 _)
        · exact .root (.r7 _ _)
        · exact .root (.r8 _ _)
        · exact .root .r9
        · exact .root .r10
        · exact .root .r11
        · exact .root (.r12 _ _)
        · exact .root .r13
        · exact .root (.r14 _ _)
        · exact .root .r15
        · exact .root (.r16 _)
      induction C with
      | hole => exact hbase
      | @func n f i args ctx ih =>
        match n, f with
        | 0, _ => exact Fin.elim0 i
        | 1, e => exact PEmpty.elim e
        | _ + 3, e => exact PEmpty.elim e
        | 2, op =>
          match i with
          | ⟨0, _⟩ =>
            have h1 : Term.func (L := fig1Lang) (l := 2) op
                (Function.update args ⟨0, by decide⟩ (ctx.fill (rule.lhs.subst σ))) =
                fig1B op (ctx.fill (rule.lhs.subst σ)) (args 1) := by
              change Term.func (L := fig1Lang) (l := 2) op _ =
                Term.func (L := fig1Lang) (l := 2) op _
              congr 1; funext j; fin_cases j <;> simp
            have h2 : Term.func (L := fig1Lang) (l := 2) op
                (Function.update args ⟨0, by decide⟩ (ctx.fill (rule.rhs.subst σ))) =
                fig1B op (ctx.fill (rule.rhs.subst σ)) (args 1) := by
              change Term.func (L := fig1Lang) (l := 2) op _ =
                Term.func (L := fig1Lang) (l := 2) op _
              congr 1; funext j; fin_cases j <;> simp
            rw [GroundContext.fill_func, GroundContext.fill_func, h1, h2]
            exact .left op ih
          | ⟨1, _⟩ =>
            have h1 : Term.func (L := fig1Lang) (l := 2) op
                (Function.update args ⟨1, by decide⟩ (ctx.fill (rule.lhs.subst σ))) =
                fig1B op (args 0) (ctx.fill (rule.lhs.subst σ)) := by
              change Term.func (L := fig1Lang) (l := 2) op _ =
                Term.func (L := fig1Lang) (l := 2) op _
              congr 1; funext j; fin_cases j <;> simp
            have h2 : Term.func (L := fig1Lang) (l := 2) op
                (Function.update args ⟨1, by decide⟩ (ctx.fill (rule.rhs.subst σ))) =
                fig1B op (args 0) (ctx.fill (rule.rhs.subst σ)) := by
              change Term.func (L := fig1Lang) (l := 2) op _ =
                Term.func (L := fig1Lang) (l := 2) op _
              congr 1; funext j; fin_cases j <;> simp
            rw [GroundContext.fill_func, GroundContext.fill_func, h1, h2]
            exact .right op ih

/-! ### Multi-step congruence and inversion lemmas for `Fig1Step` -/

private abbrev Fig1Red := Relation.ReflTransGen Fig1Step
private abbrev Fig1Join := Relation.Join Fig1Red

private theorem fig1Red_bin (op : Fig1Bin) {u u' v v' : GroundTerm fig1Lang}
    (hu : Fig1Red u u') (hv : Fig1Red v v') :
    Fig1Red (fig1B op u v) (fig1B op u' v') := by
  have h1 : Fig1Red (fig1B op u v) (fig1B op u' v) := by
    induction hu with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail (.left op h)
  have h2 : Fig1Red (fig1B op u' v) (fig1B op u' v') := by
    induction hv with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail (.right op h)
  exact h1.trans h2

private theorem fig1Step_not_const (c : Fig1Const) (w : GroundTerm fig1Lang) :
    ¬ Fig1Step (fig1C c) w := by
  intro h
  generalize hs : (fig1C c : GroundTerm fig1Lang) = s at h
  cases h with
  | root hr => cases hr <;> cases hs
  | left _ _ => cases hs
  | right _ _ => cases hs

private theorem fig1Step_inv_bin {op : Fig1Bin} {u v w : GroundTerm fig1Lang}
    (h : Fig1Step (fig1B op u v) w) :
    Fig1Root (fig1B op u v) w ∨
    (∃ u', w = fig1B op u' v ∧ Fig1Step u u') ∨
    (∃ v', w = fig1B op u v' ∧ Fig1Step v v') := by
  generalize hs : fig1B op u v = s at h
  cases h with
  | root hr =>
    left; exact hr
  | left op' hu =>
    rcases fig1B_eq_iff.mp hs.symm with ⟨rfl, rfl, rfl⟩
    exact Or.inr (Or.inl ⟨_, rfl, hu⟩)
  | right op' hv =>
    rcases fig1B_eq_iff.mp hs.symm with ⟨rfl, rfl, rfl⟩
    exact Or.inr (Or.inr ⟨_, rfl, hv⟩)

private theorem fig1Root_inv_f1 {u v w : GroundTerm fig1Lang}
    (h : Fig1Root (fig1F1 u v) w) : w = v := by
  generalize hs : fig1F1 u v = s at h
  cases h <;> simp only [fig1B_eq_iff, reduceCtorEq, false_and, true_and] at hs
  exact hs.2.symm

private theorem fig1Root_inv_f0 {u v w : GroundTerm fig1Lang}
    (h : Fig1Root (fig1F0 u v) w) :
    (u = fig1F0 (fig1F0 v v) v ∧ w = v) ∨
    (u = fig1F2 ∧ v = fig1ConstB ∧ w = fig1F4) ∨
    (v = fig1F0 u u ∧ w = u) := by
  generalize hs : fig1F0 u v = s at h
  cases h <;> simp only [fig1B_eq_iff, reduceCtorEq, false_and, true_and] at hs
  · rcases hs with ⟨rfl, rfl⟩
    exact Or.inl ⟨rfl, rfl⟩
  · rcases hs with ⟨rfl, rfl⟩
    exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  · rcases hs with ⟨rfl, rfl⟩
    exact Or.inr (Or.inr ⟨rfl, rfl⟩)

private theorem fig1Root_not_f0_self (x w : GroundTerm fig1Lang) :
    ¬ Fig1Root (fig1F0 x x) w := by
  intro h
  rcases fig1Root_inv_f0 h with ⟨heq, _⟩ | ⟨h1, h2, _⟩ | ⟨heq, _⟩
  · have hs := congrArg groundTermSize heq
    simp only [groundTermSize_fig1B] at hs
    have := groundTermSize_pos x
    omega
  · rw [h1] at h2
    cases fig1C_eq_iff.mp h2
  · have hs := congrArg groundTermSize heq
    simp only [groundTermSize_fig1B] at hs
    have := groundTermSize_pos x
    omega

private theorem fig1Root_not_f0_f0_self (x w : GroundTerm fig1Lang) :
    ¬ Fig1Root (fig1F0 (fig1F0 x x) x) w := by
  intro h
  rcases fig1Root_inv_f0 h with ⟨heq, _⟩ | ⟨h1, _, _⟩ | ⟨heq, _⟩
  · rcases fig1B_eq_iff.mp heq with ⟨_, heq', _⟩
    have hs := congrArg groundTermSize heq'
    simp only [groundTermSize_fig1B] at hs
    have := groundTermSize_pos x
    omega
  · cases h1
  · have hs := congrArg groundTermSize heq
    simp only [groundTermSize_fig1B] at hs
    have := groundTermSize_pos x
    omega

private theorem fig1Root_inv_mul {u v w : GroundTerm fig1Lang}
    (h : Fig1Root (fig1Mul u v) w) :
    (u = fig1F2 ∧ v = fig1F4 ∧ w = fig1F0 fig1ConstB fig1F4) ∨
    (u = fig1F2 ∧ v = fig1A ∧ w = fig1F0 fig1ConstB fig1A) ∨
    (v = fig1F0 w u) ∨
    (∃ y, v = fig1F0 u y ∧ w = fig1F0 y (fig1F0 u y)) ∨
    (∃ x, u = fig1Mul x v ∧ w = fig1F0 x v) ∨
    (u = fig1F4 ∧ v = fig1ConstB ∧ w = fig1F0 fig1F3 fig1ConstB) ∨
    (u = fig1ConstB ∧ v = fig1A ∧ w = fig1F2) ∨
    (u = fig1F3 ∧ v = fig1ConstB ∧ w = fig1F4) ∨
    (u = fig1F2 ∧ v = fig1ConstB ∧ w = fig1F3) ∨
    (∃ x, u = fig1F0 x v ∧ w = fig1F0 (fig1Mul x v) v) ∨
    (u = fig1ConstB ∧ v = fig1F4 ∧ w = fig1F2) ∨
    (u = v ∧ w = fig1F0 (fig1F0 u u) u) := by
  generalize hs : fig1Mul u v = s at h
  cases h <;> simp only [fig1B_eq_iff, reduceCtorEq, false_and, true_and] at hs
  · rcases hs with ⟨rfl, rfl⟩
    exact Or.inl ⟨rfl, rfl, rfl⟩
  · rcases hs with ⟨rfl, rfl⟩
    exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  · rcases hs with ⟨rfl, rfl⟩
    exact Or.inr (Or.inr (Or.inl rfl))
  · rcases hs with ⟨rfl, rfl⟩
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rfl⟩)))
  · rcases hs with ⟨rfl, rfl⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rfl⟩))))
  · rcases hs with ⟨rfl, rfl⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))
  · rcases hs with ⟨rfl, rfl⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))
  · rcases hs with ⟨rfl, rfl⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))
  · rcases hs with ⟨rfl, rfl⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨rfl, rfl, rfl⟩))))))))
  · rcases hs with ⟨rfl, rfl⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨_, rfl, rfl⟩)))))))))
  · rcases hs with ⟨rfl, rfl⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨rfl, rfl, rfl⟩))))))))))
  · rcases hs with ⟨rfl, rfl⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr ⟨rfl, rfl⟩))))))))))

/-! ### Critical-pair joinability proofs (all 22 critical pairs of Figure 1) -/

/-- Root-vs-root overlaps: the unique nontrivial root overlap is R5 vs R7 (`y * f₀(y, y)`),
which joins via R6. -/
private theorem fig1_join_root_root {s w₁ w₂ : GroundTerm fig1Lang}
    (h₁ : Fig1Root s w₁) (h₂ : Fig1Root s w₂) : Fig1Join w₁ w₂ := by
  cases h₁ with
  | r1 =>
    rcases fig1Root_inv_mul h₂ with ⟨_, _, rfl⟩ | ⟨_, hc, _⟩ | hc | ⟨_, hc, _⟩ | ⟨_, hc, _⟩ |
      ⟨hc, _, _⟩ | ⟨hc, _, _⟩ | ⟨hc, _, _⟩ | ⟨_, hc, _⟩ | ⟨_, hc, _⟩ | ⟨hc, _, _⟩ | ⟨hc, _⟩
    · exact ⟨_, .refl, .refl⟩
    · cases fig1C_eq_iff.mp hc
    · cases hc
    · cases hc
    · cases hc
    · cases fig1C_eq_iff.mp hc
    · cases fig1C_eq_iff.mp hc
    · cases fig1C_eq_iff.mp hc
    · cases fig1C_eq_iff.mp hc
    · cases hc
    · cases fig1C_eq_iff.mp hc
    · cases fig1C_eq_iff.mp hc
  | r2 =>
    rcases fig1Root_inv_f0 h₂ with ⟨_, rfl⟩ | ⟨hc, _, _⟩ | ⟨hc, _⟩
    · exact ⟨_, .refl, .refl⟩
    · cases hc
    · have hs := congrArg groundTermSize hc
      simp only [groundTermSize_fig1B] at hs
      have := groundTermSize_pos w₁
      omega
  | r3 =>
    rcases fig1Root_inv_mul h₂ with ⟨_, hc, _⟩ | ⟨_, _, rfl⟩ | hc | ⟨_, hc, _⟩ | ⟨_, hc, _⟩ |
      ⟨hc, _, _⟩ | ⟨hc, _, _⟩ | ⟨hc, _, _⟩ | ⟨_, hc, _⟩ | ⟨_, hc, _⟩ | ⟨hc, _, _⟩ | ⟨hc, _⟩
    · cases fig1C_eq_iff.mp hc
    · exact ⟨_, .refl, .refl⟩
    · cases hc
    · cases hc
    · cases hc
    · cases fig1C_eq_iff.mp hc
    · cases fig1C_eq_iff.mp hc
    · cases fig1C_eq_iff.mp hc
    · cases fig1C_eq_iff.mp hc
    · cases hc
    · cases fig1C_eq_iff.mp hc
    · cases fig1C_eq_iff.mp hc
  | r4 =>
    rcases fig1Root_inv_f0 h₂ with ⟨hc, _⟩ | ⟨_, _, rfl⟩ | ⟨hc, _⟩
    · cases hc
    · exact ⟨_, .refl, .refl⟩
    · cases hc
  | r5 _ y =>
    rcases fig1Root_inv_mul h₂ with ⟨_, hc, _⟩ | ⟨_, hc, _⟩ | hc | ⟨y', hc, rfl⟩ | ⟨_, hc, _⟩ |
      ⟨_, hc, _⟩ | ⟨_, hc, _⟩ | ⟨_, hc, _⟩ | ⟨_, hc, _⟩ | ⟨_, hc, _⟩ | ⟨_, hc, _⟩ | ⟨hc, _⟩
    · cases hc
    · cases hc
    · rcases fig1B_eq_iff.mp hc with ⟨_, rfl, _⟩
      exact ⟨_, .refl, .refl⟩
    · -- Critical pair R5 vs R7: `y * f₀(y, y)` → `y` and `f₀(y, f₀(y, y))` →[R6] `y`.
      rcases fig1B_eq_iff.mp hc with ⟨_, rfl, rfl⟩
      exact ⟨w₁, .refl, .single (.root (.r6 w₁))⟩
    · have hs := congrArg groundTermSize hc
      simp only [groundTermSize_fig1B] at hs
      have := groundTermSize_pos w₁
      omega
    · cases hc
    · cases hc
    · cases hc
    · cases hc
    · have hs := congrArg groundTermSize hc
      simp only [groundTermSize_fig1B] at hs
      have := groundTermSize_pos w₁
      omega
    · cases hc
    · have hs := congrArg groundTermSize hc
      simp only [groundTermSize_fig1B] at hs
      have := groundTermSize_pos w₁
      omega
  | r6 =>
    rcases fig1Root_inv_f0 h₂ with ⟨hc, _⟩ | ⟨_, hc, _⟩ | ⟨_, rfl⟩
    · have hs := congrArg groundTermSize hc
      simp only [groundTermSize_fig1B] at hs
      have := groundTermSize_pos w₁
      omega
    · cases hc
    · exact ⟨_, .refl, .refl⟩
  | r7 x y =>
    rcases fig1Root_inv_mul h₂ with ⟨_, hc, _⟩ | ⟨_, hc, _⟩ | hc | ⟨y', hc, rfl⟩ | ⟨_, hc, _⟩ |
      ⟨_, hc, _⟩ | ⟨_, hc, _⟩ | ⟨_, hc, _⟩ | ⟨_, hc, _⟩ | ⟨_, hc, _⟩ | ⟨_, hc, _⟩ | ⟨hc, _⟩
    · cases hc
    · cases hc
    · -- Symmetric critical pair R7 vs R5: `f₀(x, f₀(x, x))` →[R6] `x`.
      rcases fig1B_eq_iff.mp hc with ⟨_, hxw, hyx⟩
      rw [← hxw, hyx]
      exact ⟨x, .single (.root (.r6 x)), .refl⟩
    · rcases fig1B_eq_iff.mp hc with ⟨_, _, rfl⟩
      exact ⟨_, .refl, .refl⟩
    · have hs := congrArg groundTermSize hc
      simp only [groundTermSize_fig1B] at hs
      have := groundTermSize_pos y
      omega
    · cases hc
    · cases hc
    · cases hc
    · cases hc
    · have hs := congrArg groundTermSize hc
      simp only [groundTermSize_fig1B] at hs
      have := groundTermSize_pos y
      omega
    · cases hc
    · have hs := congrArg groundTermSize hc
      simp only [groundTermSize_fig1B] at hs
      have := groundTermSize_pos y
      omega
  | r8 x y =>
    rcases fig1Root_inv_mul h₂ with ⟨hc, _, _⟩ | ⟨hc, _, _⟩ | hc | ⟨_, hc, _⟩ | ⟨x', hc, rfl⟩ |
      ⟨hc, _, _⟩ | ⟨hc, _, _⟩ | ⟨hc, _, _⟩ | ⟨hc, _, _⟩ | ⟨_, hc, _⟩ | ⟨hc, _, _⟩ | ⟨hc, _⟩
    · cases hc
    · cases hc
    · have hs := congrArg groundTermSize hc
      simp only [groundTermSize_fig1B] at hs
      have := groundTermSize_pos x
      omega
    · have hs := congrArg groundTermSize hc
      simp only [groundTermSize_fig1B] at hs
      have := groundTermSize_pos x
      omega
    · rcases fig1B_eq_iff.mp hc with ⟨_, rfl, _⟩
      exact ⟨_, .refl, .refl⟩
    · cases hc
    · cases hc
    · cases hc
    · cases hc
    · rcases fig1B_eq_iff.mp hc with ⟨hbin, _, _⟩; cases hbin
    · cases hc
    · have hs := congrArg groundTermSize hc
      simp only [groundTermSize_fig1B] at hs
      have := groundTermSize_pos x
      omega
  | r9 =>
    rcases fig1Root_inv_mul h₂ with ⟨hc, _, _⟩ | ⟨hc, _, _⟩ | hc | ⟨_, hc, _⟩ | ⟨_, hc, _⟩ |
      ⟨_, _, rfl⟩ | ⟨hc, _, _⟩ | ⟨hc, _, _⟩ | ⟨hc, _, _⟩ | ⟨_, hc, _⟩ | ⟨hc, _, _⟩ | ⟨hc, _⟩
    · cases fig1C_eq_iff.mp hc
    · cases fig1C_eq_iff.mp hc
    · cases hc
    · cases hc
    · cases hc
    · exact ⟨_, .refl, .refl⟩
    · cases fig1C_eq_iff.mp hc
    · cases fig1C_eq_iff.mp hc
    · cases fig1C_eq_iff.mp hc
    · cases hc
    · cases fig1C_eq_iff.mp hc
    · cases fig1C_eq_iff.mp hc
  | r10 =>
    rcases fig1Root_inv_mul h₂ with ⟨hc, _, _⟩ | ⟨hc, _, _⟩ | hc | ⟨_, hc, _⟩ | ⟨_, hc, _⟩ |
      ⟨hc, _, _⟩ | ⟨_, _, rfl⟩ | ⟨hc, _, _⟩ | ⟨hc, _, _⟩ | ⟨_, hc, _⟩ | ⟨_, hc, _⟩ | ⟨hc, _⟩
    · cases fig1C_eq_iff.mp hc
    · cases fig1C_eq_iff.mp hc
    · cases hc
    · cases hc
    · cases hc
    · cases fig1C_eq_iff.mp hc
    · exact ⟨_, .refl, .refl⟩
    · cases fig1C_eq_iff.mp hc
    · cases fig1C_eq_iff.mp hc
    · cases hc
    · cases fig1C_eq_iff.mp hc
    · cases fig1C_eq_iff.mp hc
  | r11 =>
    rcases fig1Root_inv_mul h₂ with ⟨hc, _, _⟩ | ⟨hc, _, _⟩ | hc | ⟨_, hc, _⟩ | ⟨_, hc, _⟩ |
      ⟨hc, _, _⟩ | ⟨hc, _, _⟩ | ⟨_, _, rfl⟩ | ⟨hc, _, _⟩ | ⟨_, hc, _⟩ | ⟨hc, _, _⟩ | ⟨hc, _⟩
    · cases fig1C_eq_iff.mp hc
    · cases fig1C_eq_iff.mp hc
    · cases hc
    · cases hc
    · cases hc
    · cases fig1C_eq_iff.mp hc
    · cases fig1C_eq_iff.mp hc
    · exact ⟨_, .refl, .refl⟩
    · cases fig1C_eq_iff.mp hc
    · cases hc
    · cases fig1C_eq_iff.mp hc
    · cases fig1C_eq_iff.mp hc
  | r12 x y =>
    rw [fig1Root_inv_f1 h₂]
    exact ⟨_, .refl, .refl⟩
  | r13 =>
    rcases fig1Root_inv_mul h₂ with ⟨_, hc, _⟩ | ⟨_, hc, _⟩ | hc | ⟨_, hc, _⟩ | ⟨_, hc, _⟩ |
      ⟨hc, _, _⟩ | ⟨hc, _, _⟩ | ⟨hc, _, _⟩ | ⟨_, _, rfl⟩ | ⟨_, hc, _⟩ | ⟨hc, _, _⟩ | ⟨hc, _⟩
    · cases fig1C_eq_iff.mp hc
    · cases fig1C_eq_iff.mp hc
    · cases hc
    · cases hc
    · cases hc
    · cases fig1C_eq_iff.mp hc
    · cases fig1C_eq_iff.mp hc
    · cases fig1C_eq_iff.mp hc
    · exact ⟨_, .refl, .refl⟩
    · cases hc
    · cases fig1C_eq_iff.mp hc
    · cases fig1C_eq_iff.mp hc
  | r14 x y =>
    rcases fig1Root_inv_mul h₂ with ⟨hc, _, _⟩ | ⟨hc, _, _⟩ | hc | ⟨_, hc, _⟩ | ⟨_, hc, _⟩ |
      ⟨hc, _, _⟩ | ⟨hc, _, _⟩ | ⟨hc, _, _⟩ | ⟨hc, _, _⟩ | ⟨x', hc, rfl⟩ | ⟨hc, _, _⟩ | ⟨hc, _⟩
    · cases hc
    · cases hc
    · have hs := congrArg groundTermSize hc
      simp only [groundTermSize_fig1B] at hs
      have := groundTermSize_pos x
      omega
    · have hs := congrArg groundTermSize hc
      simp only [groundTermSize_fig1B] at hs
      have := groundTermSize_pos x
      omega
    · rcases fig1B_eq_iff.mp hc with ⟨hbin, _, _⟩; cases hbin
    · cases hc
    · cases hc
    · cases hc
    · cases hc
    · rcases fig1B_eq_iff.mp hc with ⟨_, rfl, _⟩
      exact ⟨_, .refl, .refl⟩
    · cases hc
    · have hs := congrArg groundTermSize hc
      simp only [groundTermSize_fig1B] at hs
      have := groundTermSize_pos x
      omega
  | r15 =>
    rcases fig1Root_inv_mul h₂ with ⟨hc, _, _⟩ | ⟨hc, _, _⟩ | hc | ⟨_, hc, _⟩ | ⟨_, hc, _⟩ |
      ⟨hc, _, _⟩ | ⟨_, hc, _⟩ | ⟨hc, _, _⟩ | ⟨hc, _, _⟩ | ⟨_, hc, _⟩ | ⟨_, _, rfl⟩ | ⟨hc, _⟩
    · cases fig1C_eq_iff.mp hc
    · cases fig1C_eq_iff.mp hc
    · cases hc
    · cases hc
    · cases hc
    · cases fig1C_eq_iff.mp hc
    · cases fig1C_eq_iff.mp hc
    · cases fig1C_eq_iff.mp hc
    · cases fig1C_eq_iff.mp hc
    · cases hc
    · exact ⟨_, .refl, .refl⟩
    · cases fig1C_eq_iff.mp hc
  | r16 x =>
    rcases fig1Root_inv_mul h₂ with ⟨hc, hc', _⟩ | ⟨hc, hc', _⟩ | hc | ⟨_, hc, _⟩ | ⟨_, hc, _⟩ |
      ⟨hc, hc', _⟩ | ⟨hc, hc', _⟩ | ⟨hc, hc', _⟩ | ⟨hc, hc', _⟩ | ⟨_, hc, _⟩ | ⟨hc, hc', _⟩ |
      ⟨_, rfl⟩
    · rw [hc] at hc'; cases fig1C_eq_iff.mp hc'
    · rw [hc] at hc'; cases fig1C_eq_iff.mp hc'
    · have hs := congrArg groundTermSize hc
      simp only [groundTermSize_fig1B] at hs
      have := groundTermSize_pos w₂
      omega
    · have hs := congrArg groundTermSize hc
      simp only [groundTermSize_fig1B] at hs
      have := groundTermSize_pos x
      omega
    · have hs := congrArg groundTermSize hc
      simp only [groundTermSize_fig1B] at hs
      have := groundTermSize_pos x
      omega
    · rw [hc] at hc'; cases fig1C_eq_iff.mp hc'
    · rw [hc] at hc'; cases fig1C_eq_iff.mp hc'
    · rw [hc] at hc'; cases fig1C_eq_iff.mp hc'
    · rw [hc] at hc'; cases fig1C_eq_iff.mp hc'
    · have hs := congrArg groundTermSize hc
      simp only [groundTermSize_fig1B] at hs
      have := groundTermSize_pos x
      omega
    · rw [hc] at hc'; cases fig1C_eq_iff.mp hc'
    · exact ⟨_, .refl, .refl⟩

/-- Helper step for the repeated 4-step tail `f₀(f₀(x, x), x) * x →* f₀(x, x)`. -/
private theorem fig1_tail_join (x : GroundTerm fig1Lang) :
    Fig1Red (fig1Mul (fig1F0 (fig1F0 x x) x) x) (fig1F0 x x) :=
  Relation.ReflTransGen.head (.root (.r14 _ _)) <|
  Relation.ReflTransGen.head (.left .f0 (.root (.r14 _ _))) <|
  Relation.ReflTransGen.head (.left .f0 (.left .f0 (.root (.r16 x)))) <|
  .single (.left .f0 (.root (.r2 x)))

/-- Root-vs-left-child overlaps (15 critical pairs: 12 for R8 and 3 for R14). -/
private theorem fig1_join_root_left {op : Fig1Bin} {u u' v w₁ : GroundTerm fig1Lang}
    (h₁ : Fig1Root (fig1B op u v) w₁) (h₂ : Fig1Step u u') :
    Fig1Join w₁ (fig1B op u' v) := by
  generalize hs : fig1B op u v = s at h₁
  cases h₁ with
  | r1 =>
    rcases fig1B_eq_iff.mp hs.symm with ⟨rfl, rfl, rfl⟩
    exact False.elim (fig1Step_not_const .f2 _ h₂)
  | r2 =>
    rcases fig1B_eq_iff.mp hs.symm with ⟨rfl, rfl, rfl⟩
    rcases fig1Step_inv_bin h₂ with hr | ⟨u₁, rfl, hu₁⟩ | ⟨x', rfl, hx⟩
    · exact False.elim (fig1Root_not_f0_f0_self w₁ _ hr)
    · rcases fig1Step_inv_bin hu₁ with hr' | ⟨x', rfl, hx⟩ | ⟨x', rfl, hx⟩
      · exact False.elim (fig1Root_not_f0_self w₁ _ hr')
      · refine ⟨x', .single hx, Relation.ReflTransGen.trans ?_ (.single (.root (.r2 x')))⟩
        exact fig1Red_bin .f0
          (fig1Red_bin .f0 (fig1Red_bin .f0 .refl (.single hx)) (.single hx)) (.single hx)
      · refine ⟨x', .single hx, Relation.ReflTransGen.trans ?_ (.single (.root (.r2 x')))⟩
        exact fig1Red_bin .f0
          (fig1Red_bin .f0 (fig1Red_bin .f0 (.single hx) .refl) (.single hx)) (.single hx)
    · refine ⟨x', .single hx, Relation.ReflTransGen.trans ?_ (.single (.root (.r2 x')))⟩
      exact fig1Red_bin .f0
        (fig1Red_bin .f0 (fig1Red_bin .f0 (.single hx) (.single hx)) .refl) (.single hx)
  | r3 =>
    rcases fig1B_eq_iff.mp hs.symm with ⟨rfl, rfl, rfl⟩
    exact False.elim (fig1Step_not_const .f2 _ h₂)
  | r4 =>
    rcases fig1B_eq_iff.mp hs.symm with ⟨rfl, rfl, rfl⟩
    exact False.elim (fig1Step_not_const .f2 _ h₂)
  | r5 _ y =>
    rcases fig1B_eq_iff.mp hs.symm with ⟨rfl, rfl, rfl⟩
    exact ⟨w₁, .refl,
      Relation.ReflTransGen.head (.right .mul (.right .f0 h₂)) (.single (.root (.r5 w₁ u')))⟩
  | r6 =>
    rcases fig1B_eq_iff.mp hs.symm with ⟨rfl, rfl, rfl⟩
    refine ⟨u', .single h₂, Relation.ReflTransGen.trans ?_ (.single (.root (.r6 u')))⟩
    exact fig1Red_bin .f0 .refl (fig1Red_bin .f0 (.single h₂) (.single h₂))
  | r7 x y =>
    rcases fig1B_eq_iff.mp hs.symm with ⟨rfl, rfl, rfl⟩
    refine ⟨fig1F0 y (fig1F0 u' y), .single (.right .f0 (.left .f0 h₂)), ?_⟩
    exact Relation.ReflTransGen.head (.right .mul (.left .f0 h₂)) (.single (.root (.r7 u' y)))
  | r8 x y =>
    rcases fig1B_eq_iff.mp hs.symm with ⟨rfl, rfl, rfl⟩
    rcases fig1Step_inv_bin h₂ with hr | ⟨x', rfl, hx⟩ | ⟨y', rfl, hy⟩
    · -- All 12 critical pairs R8 vs {R1, R3, R5, R7, R8, R9, R10, R11, R13, R14, R15, R16}.
      rcases fig1Root_inv_mul hr with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | heq | ⟨z, heq, rfl⟩ | ⟨z, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨z, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩
      · -- R8 vs R1
        exact ⟨fig1F0 fig1F2 fig1F4, .refl,
          Relation.ReflTransGen.head (.root (.r14 _ _)) (.single (.left .f0 (.root .r15)))⟩
      · -- R8 vs R3
        exact ⟨fig1F0 fig1F2 fig1A, .refl,
          Relation.ReflTransGen.head (.root (.r14 _ _)) (.single (.left .f0 (.root .r10)))⟩
      · -- R8 vs R5
        rw [heq]
        exact ⟨fig1F0 x (fig1F0 u' x), .refl, .single (.root (.r7 u' x))⟩
      · -- R8 vs R7
        rw [heq]
        exact ⟨fig1F0 x (fig1F0 x z), .refl,
          Relation.ReflTransGen.head (.root (.r14 _ _))
            (.single (.left .f0 (.root (.r5 x z))))⟩
      · -- R8 vs R8
        exact ⟨fig1F0 (fig1Mul z y) y, .refl, .single (.root (.r14 z y))⟩
      · -- R8 vs R9
        exact ⟨fig1F0 fig1F4 fig1ConstB, .refl,
          Relation.ReflTransGen.head (.root (.r14 _ _)) (.single (.left .f0 (.root .r11)))⟩
      · -- R8 vs R10
        exact ⟨fig1F0 fig1ConstB fig1A, .refl, .single (.root .r3)⟩
      · -- R8 vs R11
        exact ⟨fig1F0 fig1F3 fig1ConstB, .refl, .single (.root .r9)⟩
      · -- R8 vs R13
        exact ⟨fig1F4, .single (.root .r4), .single (.root .r11)⟩
      · -- R8 vs R14
        exact ⟨fig1F0 (fig1F0 z y) y, .refl,
          Relation.ReflTransGen.head (.root (.r14 _ _)) (.single (.left .f0 (.root (.r8 z y))))⟩
      · -- R8 vs R15
        exact ⟨fig1F0 fig1ConstB fig1F4, .refl, .single (.root .r1)⟩
      · -- R8 vs R16
        exact ⟨fig1F0 x x, .refl, fig1_tail_join x⟩
    · exact ⟨fig1F0 x' y, .single (.left .f0 hx), .single (.root (.r8 x' y))⟩
    · exact ⟨fig1F0 x y', .single (.right .f0 hy),
        Relation.ReflTransGen.head (.right .mul hy) (.single (.root (.r8 x y')))⟩
  | r9 =>
    rcases fig1B_eq_iff.mp hs.symm with ⟨rfl, rfl, rfl⟩
    exact False.elim (fig1Step_not_const .f4 _ h₂)
  | r10 =>
    rcases fig1B_eq_iff.mp hs.symm with ⟨rfl, rfl, rfl⟩
    exact False.elim (fig1Step_not_const .b _ h₂)
  | r11 =>
    rcases fig1B_eq_iff.mp hs.symm with ⟨rfl, rfl, rfl⟩
    exact False.elim (fig1Step_not_const .f3 _ h₂)
  | r12 _ y =>
    rcases fig1B_eq_iff.mp hs.symm with ⟨rfl, rfl, rfl⟩
    exact ⟨w₁, .refl, .single (.root (.r12 w₁ u'))⟩
  | r13 =>
    rcases fig1B_eq_iff.mp hs.symm with ⟨rfl, rfl, rfl⟩
    exact False.elim (fig1Step_not_const .f2 _ h₂)
  | r14 x y =>
    rcases fig1B_eq_iff.mp hs.symm with ⟨rfl, rfl, rfl⟩
    rcases fig1Step_inv_bin h₂ with hr | ⟨x', rfl, hx⟩ | ⟨y', rfl, hy⟩
    · -- All 3 critical pairs R14 vs {R2, R4, R6}.
      rcases fig1Root_inv_f0 hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩
      · -- R14 vs R2
        exact ⟨fig1F0 (fig1F0 u' u') u',
          fig1Red_bin .f0 (fig1_tail_join u') .refl,
          .single (.root (.r16 u'))⟩
      · -- R14 vs R4
        exact ⟨fig1F0 fig1F3 fig1ConstB,
          .single (.left .f0 (.root .r13)),
          .single (.root .r9)⟩
      · -- R14 vs R6
        exact ⟨u',
          Relation.ReflTransGen.head (.left .f0 (.root (.r5 u' u'))) (.single (.root (.r6 u'))),
          .single (.root (.r5 u' u'))⟩
    · exact ⟨fig1F0 (fig1Mul x' y) y, .single (.left .f0 (.left .mul hx)),
        .single (.root (.r14 x' y))⟩
    · exact ⟨fig1F0 (fig1Mul x y') y',
        fig1Red_bin .f0 (.single (.right .mul hy)) (.single hy),
        Relation.ReflTransGen.head (.right .mul hy) (.single (.root (.r14 x y')))⟩
  | r15 =>
    rcases fig1B_eq_iff.mp hs.symm with ⟨rfl, rfl, rfl⟩
    exact False.elim (fig1Step_not_const .b _ h₂)
  | r16 x =>
    rcases fig1B_eq_iff.mp hs.symm with ⟨rfl, rfl, rfl⟩
    refine ⟨fig1F0 (fig1F0 u' u') u', ?_, ?_⟩
    · exact fig1Red_bin .f0 (fig1Red_bin .f0 (.single h₂) (.single h₂)) (.single h₂)
    · exact Relation.ReflTransGen.head (.right .mul h₂) (.single (.root (.r16 u')))

/-- Root-vs-right-child overlaps (6 critical pairs: 3 for R5 and 3 for R7). -/
private theorem fig1_join_root_right {op : Fig1Bin} {u v v' w₁ : GroundTerm fig1Lang}
    (h₁ : Fig1Root (fig1B op u v) w₁) (h₂ : Fig1Step v v') :
    Fig1Join w₁ (fig1B op u v') := by
  generalize hs : fig1B op u v = s at h₁
  cases h₁ with
  | r1 =>
    rcases fig1B_eq_iff.mp hs.symm with ⟨rfl, rfl, rfl⟩
    exact False.elim (fig1Step_not_const .f4 _ h₂)
  | r2 =>
    rcases fig1B_eq_iff.mp hs.symm with ⟨rfl, rfl, rfl⟩
    refine ⟨v', .single h₂, Relation.ReflTransGen.trans ?_ (.single (.root (.r2 v')))⟩
    exact fig1Red_bin .f0
      (fig1Red_bin .f0 (fig1Red_bin .f0 (.single h₂) (.single h₂)) (.single h₂)) .refl
  | r3 =>
    rcases fig1B_eq_iff.mp hs.symm with ⟨rfl, rfl, rfl⟩
    exact False.elim (fig1Step_not_const .a _ h₂)
  | r4 =>
    rcases fig1B_eq_iff.mp hs.symm with ⟨rfl, rfl, rfl⟩
    exact False.elim (fig1Step_not_const .b _ h₂)
  | r5 _ y =>
    rcases fig1B_eq_iff.mp hs.symm with ⟨rfl, rfl, rfl⟩
    rcases fig1Step_inv_bin h₂ with hr | ⟨x', rfl, hx⟩ | ⟨y', rfl, hy⟩
    · -- All 3 critical pairs R5 vs {R2, R4, R6}.
      rcases fig1Root_inv_f0 hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩
      · -- R5 vs R2
        exact ⟨fig1F0 (fig1F0 v' v') v', .refl, .single (.root (.r16 v'))⟩
      · -- R5 vs R4
        exact ⟨fig1F2, .refl, .single (.root .r15)⟩
      · -- R5 vs R6
        exact ⟨v', .refl,
          Relation.ReflTransGen.head (.root (.r14 v' v')) <|
          Relation.ReflTransGen.head (.left .f0 (.root (.r16 v'))) <|
          .single (.root (.r2 v'))⟩
    · exact ⟨x', .single hx, .single (.root (.r5 x' y))⟩
    · exact ⟨w₁, .refl, Relation.ReflTransGen.head (.left .mul hy) (.single (.root (.r5 w₁ y')))⟩
  | r6 =>
    rcases fig1B_eq_iff.mp hs.symm with ⟨rfl, rfl, rfl⟩
    rcases fig1Step_inv_bin h₂ with hr | ⟨x', rfl, hx⟩ | ⟨x', rfl, hx⟩
    · exact False.elim (fig1Root_not_f0_self w₁ _ hr)
    · refine ⟨x', .single hx, Relation.ReflTransGen.trans ?_ (.single (.root (.r6 x')))⟩
      exact fig1Red_bin .f0 (.single hx) (fig1Red_bin .f0 .refl (.single hx))
    · refine ⟨x', .single hx, Relation.ReflTransGen.trans ?_ (.single (.root (.r6 x')))⟩
      exact fig1Red_bin .f0 (.single hx) (fig1Red_bin .f0 (.single hx) .refl)
  | r7 x y =>
    rcases fig1B_eq_iff.mp hs.symm with ⟨rfl, rfl, rfl⟩
    rcases fig1Step_inv_bin h₂ with hr | ⟨x', rfl, hx⟩ | ⟨y', rfl, hy⟩
    · -- All 3 critical pairs R7 vs {R2, R4, R6}.
      rcases fig1Root_inv_f0 hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩
      · -- R7 vs R2
        exact ⟨fig1F0 v' v', .single (.right .f0 (.root (.r2 v'))), fig1_tail_join v'⟩
      · -- R7 vs R4
        exact ⟨fig1F0 fig1ConstB fig1F4, .single (.right .f0 (.root .r4)), .single (.root .r1)⟩
      · -- R7 vs R6
        exact ⟨fig1F0 (fig1F0 v' v') v', .single (.right .f0 (.root (.r6 v'))),
          .single (.root (.r16 v'))⟩
    · exact ⟨fig1F0 y (fig1F0 x' y), .single (.right .f0 (.left .f0 hx)),
        Relation.ReflTransGen.head (.left .mul hx) (.single (.root (.r7 x' y)))⟩
    · exact ⟨fig1F0 y' (fig1F0 x y'),
        fig1Red_bin .f0 (.single hy) (.single (.right .f0 hy)),
        .single (.root (.r7 x y'))⟩
  | r8 x y =>
    rcases fig1B_eq_iff.mp hs.symm with ⟨rfl, rfl, rfl⟩
    exact ⟨fig1F0 x v', .single (.right .f0 h₂),
      Relation.ReflTransGen.head (.left .mul (.right .mul h₂)) (.single (.root (.r8 x v')))⟩
  | r9 =>
    rcases fig1B_eq_iff.mp hs.symm with ⟨rfl, rfl, rfl⟩
    exact False.elim (fig1Step_not_const .b _ h₂)
  | r10 =>
    rcases fig1B_eq_iff.mp hs.symm with ⟨rfl, rfl, rfl⟩
    exact False.elim (fig1Step_not_const .a _ h₂)
  | r11 =>
    rcases fig1B_eq_iff.mp hs.symm with ⟨rfl, rfl, rfl⟩
    exact False.elim (fig1Step_not_const .b _ h₂)
  | r12 _ y =>
    rcases fig1B_eq_iff.mp hs.symm with ⟨rfl, rfl, rfl⟩
    exact ⟨v', .single h₂, .single (.root (.r12 v' y))⟩
  | r13 =>
    rcases fig1B_eq_iff.mp hs.symm with ⟨rfl, rfl, rfl⟩
    exact False.elim (fig1Step_not_const .b _ h₂)
  | r14 x y =>
    rcases fig1B_eq_iff.mp hs.symm with ⟨rfl, rfl, rfl⟩
    exact ⟨fig1F0 (fig1Mul x v') v',
      fig1Red_bin .f0 (.single (.right .mul h₂)) (.single h₂),
      Relation.ReflTransGen.head (.left .mul (.right .f0 h₂)) (.single (.root (.r14 x v')))⟩
  | r15 =>
    rcases fig1B_eq_iff.mp hs.symm with ⟨rfl, rfl, rfl⟩
    exact False.elim (fig1Step_not_const .f4 _ h₂)
  | r16 x =>
    rcases fig1B_eq_iff.mp hs.symm with ⟨rfl, rfl, rfl⟩
    refine ⟨fig1F0 (fig1F0 v' v') v', ?_, ?_⟩
    · exact fig1Red_bin .f0 (fig1Red_bin .f0 (.single h₂) (.single h₂)) (.single h₂)
    · exact Relation.ReflTransGen.head (.left .mul h₂) (.single (.root (.r16 v')))

private theorem fig1Step_locallyConfluent : Relation.LocallyConfluent Fig1Step := by
  intro s
  induction s with
  | var e => exact Empty.elim e
  | @func n f ts ih =>
    match n, f with
    | 0, c =>
      intro b c' hb _
      have hc : Term.func (L := fig1Lang) (l := 0) c ts = fig1C c := by
        change Term.func (L := fig1Lang) (l := 0) c ts =
          Term.func (L := fig1Lang) (l := 0) c Fin.elim0
        congr 1; funext i; exact Fin.elim0 i
      rw [hc] at hb
      exact False.elim (fig1Step_not_const c b hb)
    | 1, e => intro _ _ _ _; exact PEmpty.elim e
    | _ + 3, e => intro _ _ _ _; exact PEmpty.elim e
    | 2, op =>
      intro b c hb hc
      have hts : Term.func (L := fig1Lang) (l := 2) op ts = fig1B op (ts 0) (ts 1) := by
        change Term.func (L := fig1Lang) (l := 2) op ts =
          Term.func (L := fig1Lang) (l := 2) op ![ts 0, ts 1]
        congr 1; funext i; fin_cases i <;> rfl
      rw [hts] at hb hc
      rcases fig1Step_inv_bin hb with hr₁ | ⟨u₁, rfl, hu₁⟩ | ⟨v₁, rfl, hv₁⟩
      · rcases fig1Step_inv_bin hc with hr₂ | ⟨u₂, rfl, hu₂⟩ | ⟨v₂, rfl, hv₂⟩
        · exact fig1_join_root_root hr₁ hr₂
        · exact fig1_join_root_left hr₁ hu₂
        · exact fig1_join_root_right hr₁ hv₂
      · rcases fig1Step_inv_bin hc with hr₂ | ⟨u₂, rfl, hu₂⟩ | ⟨v₂, rfl, hv₂⟩
        · obtain ⟨w, hw₁, hw₂⟩ := fig1_join_root_left hr₂ hu₁
          exact ⟨w, hw₂, hw₁⟩
        · obtain ⟨u', hu₁', hu₂'⟩ := ih 0 hu₁ hu₂
          exact ⟨fig1B op u' (ts 1), fig1Red_bin op hu₁' .refl, fig1Red_bin op hu₂' .refl⟩
        · exact ⟨fig1B op u₁ v₂, .single (.right op hv₂), .single (.left op hu₁)⟩
      · rcases fig1Step_inv_bin hc with hr₂ | ⟨u₂, rfl, hu₂⟩ | ⟨v₂, rfl, hv₂⟩
        · obtain ⟨w, hw₁, hw₂⟩ := fig1_join_root_right hr₂ hv₁
          exact ⟨w, hw₂, hw₁⟩
        · exact ⟨fig1B op u₂ v₁, .single (.left op hu₂), .single (.right op hv₁)⟩
        · obtain ⟨v', hv₁', hv₂'⟩ := ih 1 hv₁ hv₂
          exact ⟨fig1B op (ts 0) v', fig1Red_bin op .refl hv₁', fig1Red_bin op .refl hv₂'⟩

/-- Convergence (confluence and termination) of the 16-rule rewrite system of Figure 1
(`fig:rw`, `main.tex:367-395`), proved via Newman's lemma (`Cslib`). -/
theorem fig1Rules_convergent : Relation.Convergent (DirectedRewrite fig1Rules) := by
  have hloc : Relation.LocallyConfluent (DirectedRewrite fig1Rules) := by
    rw [← fig1Step_eq_directedRewrite]
    exact fig1Step_locallyConfluent
  exact ⟨hloc.terminating_toConfluent fig1Rules_terminating, fig1Rules_terminating⟩

/-! ### Explicit infinite Herbrand countermodel for `118 → 274` (`main.tex:396-414`) -/

/-- Explicit Herbrand countermodel carrier for `118 ∧ ¬274` (`main.tex:396-414`). -/
public abbrev Countermodel118_274 : Type :=
  HerbrandModel fig1Rules_convergent

/-- Binary operation `op` on `Countermodel118_274` interpreting `op : Fig1Bin`. -/
@[expose] public def cm118Bin (op : Fig1Bin) (x y : Countermodel118_274) : Countermodel118_274 :=
  @Structure.funMap fig1Lang Countermodel118_274
    (herbrandModelStructure fig1Rules_convergent (directedRewrite_contextClosed fig1Rules))
    2 op ![x, y]

/-- Primary magma multiplication `*` on `Countermodel118_274`. -/
public abbrev cm118Mul (x y : Countermodel118_274) : Countermodel118_274 :=
  cm118Bin .mul x y

/-- Constant `c : Fig1Const` interpreted in `Countermodel118_274`. -/
@[expose] public def cm118Const (c : Fig1Const) : Countermodel118_274 :=
  HerbrandModel.mk fig1Rules_convergent (fig1C c)

private theorem cm118Bin_mk (op : Fig1Bin) (u v : GroundTerm fig1Lang) :
    cm118Bin op (HerbrandModel.mk fig1Rules_convergent u)
      (HerbrandModel.mk fig1Rules_convergent v) =
    HerbrandModel.mk fig1Rules_convergent (fig1B op u v) := by
  have hfun := HerbrandModel.funMap_mk fig1Rules_convergent
    (directedRewrite_contextClosed fig1Rules) (n := 2) (op : fig1Lang.Functions 2) ![u, v]
  have harg : (fun i ↦ HerbrandModel.mk fig1Rules_convergent (![u, v] i)) =
      ![HerbrandModel.mk fig1Rules_convergent u, HerbrandModel.mk fig1Rules_convergent v] := by
    funext i; fin_cases i <;> rfl
  rw [harg] at hfun
  exact hfun

private theorem fig1Step_to_directed {s t : GroundTerm fig1Lang} (h : Fig1Step s t) :
    DirectedRewrite fig1Rules s t := by
  rw [← fig1Step_eq_directedRewrite]
  exact h

/-- `Countermodel118_274` satisfies Equation `118` (`∀ x y, x = y * ((x * y) * y)`,
`main.tex:397,400`), proved directly via R8 and R5. -/
theorem countermodel118_274_satisfies_118 : Eq118 cm118Mul := by
  intro x y
  rcases HerbrandModel.exists_rep fig1Rules_convergent x with ⟨tx, rfl⟩
  rcases HerbrandModel.exists_rep fig1Rules_convergent y with ⟨ty, rfl⟩
  simp only [cm118Mul, cm118Bin_mk]
  rw [HerbrandModel.mk_eq_iff]
  have hred : Relation.ReflTransGen (DirectedRewrite fig1Rules)
      (fig1Mul ty (fig1Mul (fig1Mul tx ty) ty)) tx :=
    Relation.ReflTransGen.head (fig1Step_to_directed (.right .mul (.root (.r8 tx ty))))
      (.single (fig1Step_to_directed (.root (.r5 tx ty))))
  exact (normalise_eq_of_reflTransGen fig1Rules_convergent hred).symm

/-- `Countermodel118_274` satisfies all five auxiliary definitions introduced by Vampire
(`main.tex:407-411`): `f₀(x, y) = (x * y) * y`, `f₁(x, y) = x * f₀(y, x)`, `f₂ = b * a`,
`f₃ = f₂ * b`, and `f₄ = f₃ * b`. -/
theorem countermodel118_274_vampire_defs :
    (∀ x y, cm118Bin .f0 x y = cm118Mul (cm118Mul x y) y) ∧
    (∀ x y, cm118Bin .f1 x y = cm118Mul x (cm118Bin .f0 y x)) ∧
    cm118Const .f2 = cm118Mul (cm118Const .b) (cm118Const .a) ∧
    cm118Const .f3 = cm118Mul (cm118Const .f2) (cm118Const .b) ∧
    cm118Const .f4 = cm118Mul (cm118Const .f3) (cm118Const .b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    rcases HerbrandModel.exists_rep fig1Rules_convergent x with ⟨tx, rfl⟩
    rcases HerbrandModel.exists_rep fig1Rules_convergent y with ⟨ty, rfl⟩
    simp only [cm118Mul, cm118Bin_mk]
    rw [HerbrandModel.mk_eq_iff]
    exact (normalise_eq_of_step fig1Rules_convergent
      (fig1Step_to_directed (.root (.r8 tx ty)))).symm
  · intro x y
    rcases HerbrandModel.exists_rep fig1Rules_convergent x with ⟨tx, rfl⟩
    rcases HerbrandModel.exists_rep fig1Rules_convergent y with ⟨ty, rfl⟩
    simp only [cm118Mul, cm118Bin_mk]
    rw [HerbrandModel.mk_eq_iff,
      normalise_eq_of_step fig1Rules_convergent (fig1Step_to_directed (.root (.r12 ty tx))),
      normalise_eq_of_step fig1Rules_convergent (fig1Step_to_directed (.root (.r5 ty tx)))]
  · simp only [cm118Const, cm118Mul, cm118Bin_mk]
    rw [HerbrandModel.mk_eq_iff]
    exact (normalise_eq_of_step fig1Rules_convergent (fig1Step_to_directed (.root .r10))).symm
  · simp only [cm118Const, cm118Mul, cm118Bin_mk]
    rw [HerbrandModel.mk_eq_iff]
    exact (normalise_eq_of_step fig1Rules_convergent (fig1Step_to_directed (.root .r13))).symm
  · simp only [cm118Const, cm118Mul, cm118Bin_mk]
    rw [HerbrandModel.mk_eq_iff]
    exact (normalise_eq_of_step fig1Rules_convergent (fig1Step_to_directed (.root .r11))).symm

/-- Normalisation of the Skolemized counterexample term `((b * a) * b) * b` yields `f₄`, while `a`
is already a normal form (`main.tex:401,409-411`). -/
theorem fig1_normalise_a_and_goal :
    normalise fig1Rules_convergent fig1A = fig1A ∧
    normalise fig1Rules_convergent
      (fig1Mul (fig1Mul (fig1Mul fig1ConstB fig1A) fig1ConstB) fig1ConstB) = fig1F4 := by
  have ha_norm : Relation.Normal (DirectedRewrite fig1Rules) fig1A := by
    rw [← fig1Step_eq_directedRewrite]
    exact fun ⟨w, hw⟩ ↦ fig1Step_not_const .a w hw
  have hf4_norm : Relation.Normal (DirectedRewrite fig1Rules) fig1F4 := by
    rw [← fig1Step_eq_directedRewrite]
    exact fun ⟨w, hw⟩ ↦ fig1Step_not_const .f4 w hw
  have hred : Relation.ReflTransGen (DirectedRewrite fig1Rules)
      (fig1Mul (fig1Mul (fig1Mul fig1ConstB fig1A) fig1ConstB) fig1ConstB) fig1F4 :=
    Relation.ReflTransGen.head (fig1Step_to_directed (.left .mul (.left .mul (.root .r10)))) <|
    Relation.ReflTransGen.head (fig1Step_to_directed (.left .mul (.root .r13))) <|
    .single (fig1Step_to_directed (.root .r11))
  exact ⟨normalise_eq_self_of_normal fig1Rules_convergent ha_norm,
    normalise_eq_of_reflTransGen_normal fig1Rules_convergent hred hf4_norm⟩

/-- `Countermodel118_274` falsifies Equation `274` at `(a, b)` (`main.tex:401`):
`a ≠ ((b * a) * b) * b`. -/
theorem countermodel118_274_not_274 : ¬ Eq274 cm118Mul := by
  intro h274
  have hab := h274 (cm118Const .a) (cm118Const .b)
  simp only [cm118Const, cm118Mul, cm118Bin_mk] at hab
  rw [HerbrandModel.mk_eq_iff, fig1_normalise_a_and_goal.1, fig1_normalise_a_and_goal.2] at hab
  cases fig1C_eq_iff.mp hab

/-- Combining Appendix A (`no_finite_countermodel_118_274`) with the Figure 1 explicit Herbrand
countermodel proves that `Countermodel118_274` is infinite (`main.tex:403`). -/
theorem countermodel118_274_infinite : Infinite Countermodel118_274 := by
  by_contra h
  rw [not_infinite_iff_finite] at h
  exact countermodel118_274_not_274
    (no_finite_countermodel_118_274 countermodel118_274_satisfies_118)

/-- Equation `118` does not imply Equation `274` (`main.tex:396-414`). -/
theorem not_imp_118_274 :
    ¬ (∀ (M : Type) (op : M → M → M), Eq118 op → Eq274 op) :=
  fun h ↦ countermodel118_274_not_274
    (h Countermodel118_274 cm118Mul countermodel118_274_satisfies_118)

end Papers.arxiv_2602_16324
