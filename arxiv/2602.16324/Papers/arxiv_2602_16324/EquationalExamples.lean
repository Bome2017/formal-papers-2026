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

public import Papers.arxiv_2602_16324.LexPathOrder

import Cslib.Foundations.Relation.Confluence
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Equational Theories Case Studies: Motivating Examples, Finite Unsatisfiability, and `477 → 1426`

This module formalizes the equational-theory results from Section 4 (`main.tex:282-423`) and
Appendix A (`funsat`, `main.tex:806-837`) of Mikoláš Janota, Michael Rawson, and Stephan Schulz,
*Case Study: Saturations as Explicit Models in Equational Theories* (`arXiv:2602.16324`).

## Main definitions

- `EqAssoc`, `EqComm`, `EqConst`, `Eq118`, `Eq274`, `Eq477`, `Eq1426`: universal magma equations
  from Section 4 and Appendix A.
- `lang477`, `prec477`, `rule477`, `rules477`: the signature `{*, a}`, LPO precedence `* ≻ a`,
  and single pre-ordered rule `y * (x * (y * (y * y))) → x` for `477 ∧ ¬1426` (`main.tex:415-422`).
- `Countermodel477_1426` and `cm477Mul`: the explicit infinite Herbrand countermodel to
  `477 → 1426`.

## Main results

- `not_assoc_imp_comm` (`eq:1`, `main.tex:289,293-295`): associativity does not imply
  commutativity (witnessed by `2 × 2` integer matrix multiplication).
- `not_comm_imp_assoc` (`eq:2`, `main.tex:290,295-297`): commutativity does not imply
  associativity (witnessed by `(x + y) / 2` on `ℚ`).
- `const_imp_comm` (`eq:3`, `main.tex:291,297-299`): constant binary operations are commutative.
- `no_finite_countermodel_118_274` and `no_finite_model_118_not_274` (Appendix A `funsat`,
  `main.tex:806-837`): `118 ∧ ¬274` has no finite model.
- `no_finite_countermodel_477_1426` and `no_finite_model_477_not_1426` (`main.tex:417`):
  `477 ∧ ¬1426` has no finite model.
- `rules477_convergent`, `countermodel477_1426_satisfies_477`, `countermodel477_1426_not_1426`,
  `countermodel477_1426_infinite`, and `not_imp_477_1426`: convergence of the single-rule
  saturation for `477 ∧ ¬1426` and construction of an explicit infinite countermodel.
-/

public section

namespace Papers.arxiv_2602_16324

open FirstOrder FirstOrder.Language

/-! ### Magma equations from Section 4 and Appendix A -/

/-- Associativity: `∀ x y z, (x * y) * z = x * (y * z)`. -/
@[expose] public def EqAssoc {M : Type*} (op : M → M → M) : Prop :=
  ∀ x y z : M, op (op x y) z = op x (op y z)

/-- Commutativity: `∀ x y, x * y = y * x`. -/
@[expose] public def EqComm {M : Type*} (op : M → M → M) : Prop :=
  ∀ x y : M, op x y = op y x

/-- Constant-operation law (`eq:3` LHS): `∀ x y u w, x * y = u * w`. -/
@[expose] public def EqConst {M : Type*} (op : M → M → M) : Prop :=
  ∀ x y u w : M, op x y = op u w

/-- ETP Equation `118` (`main.tex:397,817`): `∀ x y, x = y * ((x * y) * y)`. -/
@[expose] public def Eq118 {M : Type*} (op : M → M → M) : Prop :=
  ∀ x y : M, x = op y (op (op x y) y)

/-- ETP Equation `274` (`main.tex:397,820`): `∀ x y, x = ((y * x) * y) * y`. -/
@[expose] public def Eq274 {M : Type*} (op : M → M → M) : Prop :=
  ∀ x y : M, x = op (op (op y x) y) y

/-- ETP Equation `477` (`main.tex:419`): `∀ x y, x = y * (x * (y * (y * y)))`. -/
@[expose] public def Eq477 {M : Type*} (op : M → M → M) : Prop :=
  ∀ x y : M, x = op y (op x (op y (op y y)))

/-- ETP Equation `1426` (`main.tex:420`): `∀ x, x = (x * x) * (x * (x * x))`. -/
@[expose] public def Eq1426 {M : Type*} (op : M → M → M) : Prop :=
  ∀ x : M, x = op (op x x) (op x (op x x))

/-! ### Motivating ETP implications `(1)`, `(2)`, `(3)` (`main.tex:288-299`) -/

/-- Implication `(1)` (`eq:1`, `main.tex:289,293-295`) does not hold: `2 × 2` integer matrix
multiplication is associative but not commutative. -/
theorem not_assoc_imp_comm :
    ¬ (∀ (M : Type) (op : M → M → M), EqAssoc op → EqComm op) := by
  intro h
  have hcomm := h (Matrix (Fin 2) (Fin 2) ℤ) (· * ·) (fun A B C ↦ Matrix.mul_assoc A B C)
  let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0
  have heq : (A * B) 0 1 = (B * A) 0 1 := congrFun (congrFun (hcomm A B) 0) 1
  simp [A, B, Matrix.mul_apply] at heq

/-- Implication `(2)` (`eq:2`, `main.tex:290,295-297`) does not hold: the midpoint operation
`(x + y) / 2` on `ℚ` is commutative but not associative. -/
theorem not_comm_imp_assoc :
    ¬ (∀ (M : Type) (op : M → M → M), EqComm op → EqAssoc op) := by
  intro h
  let mid : ℚ → ℚ → ℚ := fun x y ↦ (x + y) / 2
  have hcomm : EqComm mid := fun x y ↦ by
    dsimp only [mid]
    rw [add_comm]
  have hassoc := h ℚ mid hcomm 0 0 1
  dsimp only [mid] at hassoc
  norm_num at hassoc

/-- Implication `(3)` (`eq:3`, `main.tex:291,297-299`) holds: a constant binary operation is
necessarily commutative. -/
theorem const_imp_comm {M : Type*} {op : M → M → M} (h : EqConst op) : EqComm op :=
  fun x y ↦ h x y y x

/-! ### Finite unsatisfiability proofs (Appendix A `funsat`, `main.tex:806-837`, & footnote 3) -/

/-- Appendix A (`funsat`, `main.tex:806-837`): in any finite magma satisfying Equation `118`,
Equation `274` also holds. -/
theorem no_finite_countermodel_118_274 {M : Type*} [Finite M] {op : M → M → M}
    (h118 : Eq118 op) : Eq274 op := by
  intro a b
  -- Step 1: Left-multiplication by `b` is surjective by Equation `118`.
  have hsurj : Function.Surjective (fun z : M ↦ op b z) :=
    fun x ↦ ⟨op (op x b) b, (h118 x b).symm⟩
  -- Step 2: Surjective maps on finite types are injective.
  have hinj : Function.Injective (fun z : M ↦ op b z) :=
    Finite.injective_iff_surjective.mpr hsurj
  -- Step 3: Instantiate Equation `118` at `x := b * a`, `y := b`, and cancel left `b`.
  have hinst : op b a = op b (op (op (op b a) b) b) := h118 (op b a) b
  exact hinj hinst

/-- Appendix A (`funsat`, `main.tex:815-821`), clause-set form: there is no finite model of
`x ≈ y * ((x * y) * y)` and `a ≉ ((b * a) * b) * b`. -/
theorem no_finite_model_118_not_274 {M : Type*} [Finite M] {op : M → M → M}
    (h118 : Eq118 op) (a b : M) :
    ¬ (a ≠ op (op (op b a) b) b) :=
  not_not.mpr (no_finite_countermodel_118_274 h118 a b)

/-- Section 4 footnote 3 (`main.tex:416-421`): by the same surjectivity-to-injectivity argument,
in any finite magma satisfying Equation `477`, Equation `1426` also holds. -/
theorem no_finite_countermodel_477_1426 {M : Type*} [Finite M] {op : M → M → M}
    (h477 : Eq477 op) : Eq1426 op := by
  intro a
  have hsurj : Function.Surjective (fun z : M ↦ op a z) :=
    fun x ↦ ⟨op x (op a (op a a)), (h477 x a).symm⟩
  have hinj : Function.Injective (fun z : M ↦ op a z) :=
    Finite.injective_iff_surjective.mpr hsurj
  have hinst : op a a = op a (op (op a a) (op a (op a a))) := h477 (op a a) a
  exact hinj hinst

/-- Clause-set form for `477 ∧ ¬1426` (`main.tex:416-421`): no finite model satisfies
`x ≈ y * (x * (y * (y * y)))` and `a ≉ (a * a) * (a * (a * a))`. -/
theorem no_finite_model_477_not_1426 {M : Type*} [Finite M] {op : M → M → M}
    (h477 : Eq477 op) (a : M) :
    ¬ (a ≠ op (op a a) (op a (op a a))) :=
  not_not.mpr (no_finite_countermodel_477_1426 h477 a)

/-! ### Case Study 2: Convergent TRS and infinite countermodel for `477 → 1426` (`main.tex:415-422`)
-/

/-- Signature `{*, a}` for the already-saturated problem `477 ∧ ¬1426` (`main.tex:415-422`). -/
@[expose] public def lang477 : Language.{0, 0} where
  Functions
    | 0 => PUnit
    | 2 => PUnit
    | _ => PEmpty
  Relations _ := PEmpty

/-- Constant `a` in `lang477`. -/
@[expose] public def term477A {V : Type*} : lang477.Term V :=
  Term.func (l := 0) PUnit.unit Fin.elim0

/-- Binary magma multiplication `s * t` in `lang477`. -/
@[expose] public def term477Mul {V : Type*} (s t : lang477.Term V) : lang477.Term V :=
  Term.func (l := 2) PUnit.unit ![s, t]

/-- Symbol rank for `lang477`: `a = 0 < * = 1`, encoding `* ≻ a`. -/
@[expose] public def rank477 : (Σ n, lang477.Functions n) → ℕ
  | ⟨0, PUnit.unit⟩ => 0
  | ⟨2, PUnit.unit⟩ => 1
  | ⟨1, e⟩ => PEmpty.elim e
  | ⟨_ + 3, e⟩ => PEmpty.elim e

private theorem rank477_injective : Function.Injective rank477 := by
  rintro ⟨m, f⟩ ⟨n, g⟩ h
  match m, f, n, g with
  | 0, PUnit.unit, 0, PUnit.unit => rfl
  | 2, PUnit.unit, 2, PUnit.unit => rfl
  | 0, PUnit.unit, 2, PUnit.unit => simp [rank477] at h
  | 2, PUnit.unit, 0, PUnit.unit => simp [rank477] at h
  | 1, e, _, _ => exact PEmpty.elim e
  | _ + 3, e, _, _ => exact PEmpty.elim e
  | _, _, 1, e => exact PEmpty.elim e
  | _, _, _ + 3, e => exact PEmpty.elim e

/-- LPO symbol precedence `* ≻ a` on `lang477`. -/
public def prec477 : SymbolPrecedence lang477 where
  lt x y := rank477 x < rank477 y
  irrefl _ := Nat.lt_irrefl _
  trans := Nat.lt_trans
  total hne := Nat.lt_or_gt_of_ne fun h ↦ hne (rank477_injective h)
  wf := InvImage.wf rank477 Nat.lt_wfRel.wf

/-- LPO ground term ordering on `lang477`. -/
public def ord477 : GroundTermOrdering lang477 :=
  lpoOrdering prec477

/-- The single pre-ordered rewrite rule `y * (x * (y * (y * y))) → x` (`main.tex:419,422`),
with variable `0` for `x` and variable `1` for `y`. -/
@[expose] public def rule477 : Equation lang477 (Fin 2) :=
  let x : lang477.Term (Fin 2) := Term.var 0
  let y : lang477.Term (Fin 2) := Term.var 1
  ⟨term477Mul y (term477Mul x (term477Mul y (term477Mul y y))), x⟩

/-- The singleton rewrite system `{y * (x * (y * (y * y))) → x}` (`main.tex:415-422`). -/
@[expose] public def rules477 : Set (Equation lang477 (Fin 2)) :=
  {rule477}

private theorem term477Mul_eq_iff {s₁ t₁ s₂ t₂ : GroundTerm lang477} :
    term477Mul s₁ t₁ = term477Mul s₂ t₂ ↔ s₁ = s₂ ∧ t₁ = t₂ := by
  constructor
  · intro h
    injection h with _ _ hts
    exact ⟨congrFun hts 0, congrFun hts 1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem groundTermSize_term477Mul (s t : GroundTerm lang477) :
    groundTermSize (term477Mul s t) = 1 + groundTermSize s + groundTermSize t := by
  have h : groundTermSize (term477Mul s t) = 1 + ∑ i : Fin 2, groundTermSize (![s, t] i) :=
    groundTermSize_func (L := lang477) (n := 2) (PUnit.unit : lang477.Functions 2) ![s, t]
  rw [h]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  omega

private theorem term477Mul_subst {α β : Type*} (s t : lang477.Term α) (σ : α → lang477.Term β) :
    (term477Mul s t).subst σ = term477Mul (s.subst σ) (t.subst σ) := by
  simp only [term477Mul, Term.subst]
  congr 1
  funext i; fin_cases i <;> rfl

private theorem rule477_lhs_subst (σ : Fin 2 → GroundTerm lang477) :
    rule477.lhs.subst σ =
      term477Mul (σ 1) (term477Mul (σ 0) (term477Mul (σ 1) (term477Mul (σ 1) (σ 1)))) := by
  simp only [rule477, term477Mul_subst, Term.subst]

/-- Equation `477` is pre-ordered right-to-left under `ord477` (`main.tex:422`). -/
theorem rules477_preordered : IsPreordered rules477 ord477.lt := by
  intro eq heq σ
  rw [rules477, Set.mem_singleton_iff] at heq
  subst heq
  rw [ord477, lpoOrdering_lt, rule477_lhs_subst]
  exact .subterm_gt 1 (.subterm_eq 0 rfl)

/-- For `rules477`, ordered rewriting and directed rewriting coincide (`main.tex:422`). -/
theorem orderedRewrite_rules477_eq_directedRewrite :
    OrderedRewrite rules477 ord477.lt = DirectedRewrite rules477 :=
  orderedRewrite_eq_directedRewrite_of_preordered rules477_preordered

/-- Termination of `DirectedRewrite rules477`. -/
theorem rules477_terminating : Relation.Terminating (DirectedRewrite rules477) :=
  directedRewrite_terminating_of_preordered rules477_preordered

private theorem rw477_root (x y : GroundTerm lang477) :
    DirectedRewrite rules477
      (term477Mul y (term477Mul x (term477Mul y (term477Mul y y)))) x := by
  let σ : Fin 2 → GroundTerm lang477 := ![x, y]
  have h := DirectedRewrite.step (R := rules477) .hole (Set.mem_singleton rule477) σ
  rw [GroundContext.fill_hole, GroundContext.fill_hole, rule477_lhs_subst] at h
  simpa [rule477, σ] using h

private theorem rw477_left {u u' v : GroundTerm lang477}
    (h : DirectedRewrite rules477 u u') :
    DirectedRewrite rules477 (term477Mul u v) (term477Mul u' v) := by
  have hctx := directedRewrite_contextClosed rules477 (n := 2) (PUnit.unit : lang477.Functions 2)
    ![u, v] 0 h
  have h1 : Function.update ![u, v] 0 u = ![u, v] := by funext i; fin_cases i <;> rfl
  have h2 : Function.update ![u, v] 0 u' = ![u', v] := by funext i; fin_cases i <;> rfl
  simpa [term477Mul, h1, h2] using hctx

private theorem rw477_right {u v v' : GroundTerm lang477}
    (h : DirectedRewrite rules477 v v') :
    DirectedRewrite rules477 (term477Mul u v) (term477Mul u v') := by
  have hctx := directedRewrite_contextClosed rules477 (n := 2) (PUnit.unit : lang477.Functions 2)
    ![u, v] 1 h
  have h1 : Function.update ![u, v] 1 v = ![u, v] := by funext i; fin_cases i <;> rfl
  have h2 : Function.update ![u, v] 1 v' = ![u, v'] := by funext i; fin_cases i <;> rfl
  simpa [term477Mul, h1, h2] using hctx

private theorem rw477_not_const (w : GroundTerm lang477) :
    ¬ DirectedRewrite rules477 term477A w := by
  intro h
  generalize hs : (term477A : GroundTerm lang477) = s at h
  cases h with
  | step C hrule σ =>
    rw [rules477, Set.mem_singleton_iff] at hrule; subst hrule
    cases C with
    | hole =>
      rw [GroundContext.fill_hole, rule477_lhs_subst] at hs
      cases hs
    | func f i args ctx =>
      injection hs with hn
      subst hn
      exact Fin.elim0 i

private theorem rw477_inv_mul {u v w : GroundTerm lang477}
    (h : DirectedRewrite rules477 (term477Mul u v) w) :
    (v = term477Mul w (term477Mul u (term477Mul u u))) ∨
    (∃ u', w = term477Mul u' v ∧ DirectedRewrite rules477 u u') ∨
    (∃ v', w = term477Mul u v' ∧ DirectedRewrite rules477 v v') := by
  generalize hs : term477Mul u v = s at h
  cases h with
  | step C hrule σ =>
    rw [rules477, Set.mem_singleton_iff] at hrule; subst hrule
    cases C with
    | hole =>
      left
      rw [GroundContext.fill_hole, rule477_lhs_subst] at hs
      rcases term477Mul_eq_iff.mp hs with ⟨hu, hv⟩
      rw [GroundContext.fill_hole]
      change v = term477Mul (σ 0) (term477Mul u (term477Mul u u))
      rw [hu, hv]
    | @func n f i args ctx =>
      injection hs with hn hf hargs
      subst hn
      cases f
      have hargs' : ![u, v] = Function.update args i (ctx.fill (rule477.lhs.subst σ)) :=
        eq_of_heq hargs
      fin_cases i
      · right; left
        refine ⟨ctx.fill (rule477.rhs.subst σ), ?_, ?_⟩
        · change Term.func (L := lang477) (l := 2) PUnit.unit
            (Function.update args 0 (ctx.fill (rule477.rhs.subst σ))) =
            Term.func (L := lang477) (l := 2) PUnit.unit ![ctx.fill (rule477.rhs.subst σ), v]
          congr 1; funext j; fin_cases j
          · simp
          · have h1 := congrFun hargs' 1; simpa using h1.symm
        · have h0 := congrFun hargs' 0
          simp only [Matrix.cons_val_zero, Fin.isValue] at h0
          change u = ctx.fill (rule477.lhs.subst σ) at h0
          rw [h0]
          exact .step ctx (Set.mem_singleton rule477) σ
      · right; right
        refine ⟨ctx.fill (rule477.rhs.subst σ), ?_, ?_⟩
        · change Term.func (L := lang477) (l := 2) PUnit.unit
            (Function.update args 1 (ctx.fill (rule477.rhs.subst σ))) =
            Term.func (L := lang477) (l := 2) PUnit.unit ![u, ctx.fill (rule477.rhs.subst σ)]
          congr 1; funext j; fin_cases j
          · have h0 := congrFun hargs' 0; simpa using h0.symm
          · simp
        · have h1 := congrFun hargs' 1
          simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue] at h1
          change v = ctx.fill (rule477.lhs.subst σ) at h1
          rw [h1]
          exact .step ctx (Set.mem_singleton rule477) σ

private theorem rw477_mul_reflTransGen {u u' v v' : GroundTerm lang477}
    (hu : Relation.ReflTransGen (DirectedRewrite rules477) u u')
    (hv : Relation.ReflTransGen (DirectedRewrite rules477) v v') :
    Relation.ReflTransGen (DirectedRewrite rules477) (term477Mul u v) (term477Mul u' v') := by
  have hctx : ContextClosed (DirectedRewrite rules477) := directedRewrite_contextClosed rules477
  exact ContextClosed.reflTransGen_func hctx (n := 2) (PUnit.unit : lang477.Functions 2)
    (fun i ↦ match i with | ⟨0, _⟩ => hu | ⟨1, _⟩ => hv)

private theorem rw477_join_root_step {x y w : GroundTerm lang477}
    (hw : DirectedRewrite rules477
      (term477Mul y (term477Mul x (term477Mul y (term477Mul y y)))) w) :
    Relation.Join (Relation.ReflTransGen (DirectedRewrite rules477)) x w := by
  rcases rw477_inv_mul hw with hroot | ⟨y', rfl, hy⟩ | ⟨v', rfl, hv⟩
  · rcases term477Mul_eq_iff.mp hroot with ⟨rfl, _⟩
    exact ⟨x, .refl, .refl⟩
  · -- Subterm step inside the first `y`: reduce the other 3 copies of `y` to `y'` and fire root.
    refine ⟨x, .refl, Relation.ReflTransGen.trans ?_ (.single (rw477_root x y'))⟩
    exact rw477_mul_reflTransGen .refl
      (rw477_mul_reflTransGen .refl
        (rw477_mul_reflTransGen (.single hy) (rw477_mul_reflTransGen (.single hy) (.single hy))))
  · -- Step inside `x * (y * (y * y))`: check root (impossible by size!), `x`, or `y * (y * y)`.
    rcases rw477_inv_mul hv with hroot1 | ⟨x', rfl, hx⟩ | ⟨v₁, rfl, hv₁⟩
    · -- Root overlap `x * (y * (y * y)) = y₂ * (w * (y₂ * (y₂ * y₂)))` fails by term size!
      rcases term477Mul_eq_iff.mp hroot1 with ⟨_, hright⟩
      rcases term477Mul_eq_iff.mp hright with ⟨hy1, hy2⟩
      have hs1 := congrArg groundTermSize hy2
      rw [hy1, groundTermSize_term477Mul] at hs1
      have hpos := groundTermSize_pos x
      omega
    · exact ⟨x', .single hx, .single (rw477_root x' y)⟩
    · -- Step inside `y * (y * y)`.
      rcases rw477_inv_mul hv₁ with hroot2 | ⟨y', rfl, hy⟩ | ⟨v₂, rfl, hv₂⟩
      · -- Root overlap `y * (y * y) = y₂ * (w * (y₂ * (y₂ * y₂)))` fails by term size!
        rcases term477Mul_eq_iff.mp hroot2 with ⟨_, hright⟩
        have hs := congrArg groundTermSize hright
        simp only [groundTermSize_term477Mul] at hs
        have hpos := groundTermSize_pos y
        omega
      · refine ⟨x, .refl, Relation.ReflTransGen.trans ?_ (.single (rw477_root x y'))⟩
        exact rw477_mul_reflTransGen (.single hy)
          (rw477_mul_reflTransGen .refl
            (rw477_mul_reflTransGen .refl (rw477_mul_reflTransGen (.single hy) (.single hy))))
      · -- Step inside `y * y`.
        rcases rw477_inv_mul hv₂ with hroot3 | ⟨y', rfl, hy⟩ | ⟨y', rfl, hy⟩
        · -- Root overlap `y * y = y₂ * (w * (y₂ * (y₂ * y₂)))` fails by term size!
          have hs := congrArg groundTermSize hroot3
          simp only [groundTermSize_term477Mul] at hs
          have hpos := groundTermSize_pos y
          omega
        · refine ⟨x, .refl, Relation.ReflTransGen.trans ?_ (.single (rw477_root x y'))⟩
          exact rw477_mul_reflTransGen (.single hy)
            (rw477_mul_reflTransGen .refl
              (rw477_mul_reflTransGen (.single hy) (rw477_mul_reflTransGen .refl (.single hy))))
        · refine ⟨x, .refl, Relation.ReflTransGen.trans ?_ (.single (rw477_root x y'))⟩
          exact rw477_mul_reflTransGen (.single hy)
            (rw477_mul_reflTransGen .refl
              (rw477_mul_reflTransGen (.single hy) (rw477_mul_reflTransGen (.single hy) .refl)))

private theorem rules477_locallyConfluent :
    Relation.LocallyConfluent (DirectedRewrite rules477) := by
  intro s
  induction s with
  | var e => exact Empty.elim e
  | @func n f ts ih =>
    match n, f with
    | 0, PUnit.unit =>
      intro b c hb _
      have ha : Term.func (L := lang477) (l := 0) PUnit.unit ts = term477A := by
        change Term.func (L := lang477) (l := 0) PUnit.unit ts =
          Term.func (L := lang477) (l := 0) PUnit.unit Fin.elim0
        congr 1; funext i; exact Fin.elim0 i
      rw [ha] at hb
      exact False.elim (rw477_not_const b hb)
    | 1, e => intro _ _ _ _; exact PEmpty.elim e
    | _ + 3, e => intro _ _ _ _; exact PEmpty.elim e
    | 2, PUnit.unit =>
      intro b c hb hc
      have hts : Term.func (L := lang477) (l := 2) PUnit.unit ts = term477Mul (ts 0) (ts 1) := by
        change Term.func (L := lang477) (l := 2) PUnit.unit ts =
          Term.func (L := lang477) (l := 2) PUnit.unit ![ts 0, ts 1]
        congr 1; funext i; fin_cases i <;> rfl
      rw [hts] at hb hc
      set u := ts 0
      set v := ts 1
      rcases rw477_inv_mul hb with hroot₁ | ⟨u₁, rfl, hu₁⟩ | ⟨v₁, rfl, hv₁⟩
      · rw [hroot₁] at hc
        exact rw477_join_root_step hc
      · rcases rw477_inv_mul hc with hroot₂ | ⟨u₂, rfl, hu₂⟩ | ⟨v₂, rfl, hv₂⟩
        · rw [hroot₂] at hb ⊢
          obtain ⟨w, hw₁, hw₂⟩ := rw477_join_root_step hb
          exact ⟨w, hw₂, hw₁⟩
        · obtain ⟨u', hu₁', hu₂'⟩ := ih 0 hu₁ hu₂
          exact ⟨term477Mul u' v, rw477_mul_reflTransGen hu₁' .refl,
            rw477_mul_reflTransGen hu₂' .refl⟩
        · exact ⟨term477Mul u₁ v₂, .single (rw477_right hv₂), .single (rw477_left hu₁)⟩
      · rcases rw477_inv_mul hc with hroot₂ | ⟨u₂, rfl, hu₂⟩ | ⟨v₂, rfl, hv₂⟩
        · rw [hroot₂] at hb
          obtain ⟨w, hw₁, hw₂⟩ := rw477_join_root_step hb
          exact ⟨w, hw₂, hw₁⟩
        · exact ⟨term477Mul u₂ v₁, .single (rw477_left hu₂), .single (rw477_right hv₁)⟩
        · obtain ⟨v', hv₁', hv₂'⟩ := ih 1 hv₁ hv₂
          exact ⟨term477Mul u v', rw477_mul_reflTransGen .refl hv₁',
            rw477_mul_reflTransGen .refl hv₂'⟩

/-- Convergence (confluence and termination) of the single-rule saturation `rules477`
(`main.tex:415-422`), proved via Newman's lemma from `Cslib`. -/
theorem rules477_convergent : Relation.Convergent (DirectedRewrite rules477) :=
  ⟨rules477_locallyConfluent.terminating_toConfluent rules477_terminating,
   rules477_terminating⟩

/-- Explicit Herbrand countermodel carrier for `477 ∧ ¬1426` (`main.tex:415-422`). -/
public abbrev Countermodel477_1426 : Type :=
  HerbrandModel rules477_convergent

/-- The binary magma operation on `Countermodel477_1426`. -/
@[expose] public def cm477Mul (x y : Countermodel477_1426) : Countermodel477_1426 :=
  @Structure.funMap lang477 Countermodel477_1426
    (herbrandModelStructure rules477_convergent (directedRewrite_contextClosed rules477))
    2 PUnit.unit ![x, y]

/-- `Countermodel477_1426` satisfies Equation `477` (`main.tex:419`). -/
theorem countermodel477_1426_satisfies_477 : Eq477 cm477Mul := by
  intro x y
  rcases HerbrandModel.exists_rep rules477_convergent x with ⟨tx, rfl⟩
  rcases HerbrandModel.exists_rep rules477_convergent y with ⟨ty, rfl⟩
  have hmul : ∀ u v : GroundTerm lang477,
      cm477Mul (HerbrandModel.mk rules477_convergent u)
        (HerbrandModel.mk rules477_convergent v) =
      HerbrandModel.mk rules477_convergent (term477Mul u v) := by
    intro u v
    have hfun := HerbrandModel.funMap_mk rules477_convergent
      (directedRewrite_contextClosed rules477) (n := 2) (PUnit.unit : lang477.Functions 2) ![u, v]
    have harg : (fun i ↦ HerbrandModel.mk rules477_convergent (![u, v] i)) =
        ![HerbrandModel.mk rules477_convergent u, HerbrandModel.mk rules477_convergent v] := by
      funext i; fin_cases i <;> rfl
    rw [harg] at hfun
    exact hfun
  simp only [hmul]
  rw [HerbrandModel.mk_eq_iff]
  exact (normalise_eq_of_step rules477_convergent (rw477_root tx ty)).symm

private theorem normal_477_a : Relation.Normal (DirectedRewrite rules477) term477A :=
  fun ⟨w, hw⟩ ↦ rw477_not_const w hw

private theorem normal_477_aa :
    Relation.Normal (DirectedRewrite rules477) (term477Mul term477A term477A) := by
  rintro ⟨w, hw⟩
  rcases rw477_inv_mul hw with hroot | ⟨_, _, ha⟩ | ⟨_, _, ha⟩
  · cases hroot
  · exact rw477_not_const _ ha
  · exact rw477_not_const _ ha

private theorem normal_477_a_aa :
    Relation.Normal (DirectedRewrite rules477)
      (term477Mul term477A (term477Mul term477A term477A)) := by
  rintro ⟨w, hw⟩
  rcases rw477_inv_mul hw with hroot | ⟨_, _, ha⟩ | ⟨_, _, haa⟩
  · rcases term477Mul_eq_iff.mp hroot with ⟨_, hright⟩
    cases hright
  · exact rw477_not_const _ ha
  · exact normal_477_aa ⟨_, haa⟩

private theorem normal_477_goal_rhs :
    Relation.Normal (DirectedRewrite rules477)
      (term477Mul (term477Mul term477A term477A)
        (term477Mul term477A (term477Mul term477A term477A))) := by
  rintro ⟨w, hw⟩
  rcases rw477_inv_mul hw with hroot | ⟨_, _, haa⟩ | ⟨_, _, haaa⟩
  · rcases term477Mul_eq_iff.mp hroot with ⟨_, hright⟩
    rcases term477Mul_eq_iff.mp hright with ⟨h1, _⟩
    cases h1
  · exact normal_477_aa ⟨_, haa⟩
  · exact normal_477_a_aa ⟨_, haaa⟩

/-- `Countermodel477_1426` falsifies Equation `1426` at `a` (`main.tex:420`):
`a` and `(a * a) * (a * (a * a))` are distinct normal forms. -/
theorem countermodel477_1426_not_1426 : ¬ Eq1426 cm477Mul := by
  intro h1426
  have ha := h1426 (HerbrandModel.mk rules477_convergent term477A)
  have hmul : ∀ u v : GroundTerm lang477,
      cm477Mul (HerbrandModel.mk rules477_convergent u)
        (HerbrandModel.mk rules477_convergent v) =
      HerbrandModel.mk rules477_convergent (term477Mul u v) := by
    intro u v
    have hfun := HerbrandModel.funMap_mk rules477_convergent
      (directedRewrite_contextClosed rules477) (n := 2) (PUnit.unit : lang477.Functions 2) ![u, v]
    have harg : (fun i ↦ HerbrandModel.mk rules477_convergent (![u, v] i)) =
        ![HerbrandModel.mk rules477_convergent u, HerbrandModel.mk rules477_convergent v] := by
      funext i; fin_cases i <;> rfl
    rw [harg] at hfun
    exact hfun
  simp only [hmul] at ha
  rw [HerbrandModel.mk_eq_iff,
    normalise_eq_self_of_normal rules477_convergent normal_477_a,
    normalise_eq_self_of_normal rules477_convergent normal_477_goal_rhs] at ha
  cases ha

/-- Because `477 ∧ ¬1426` has no finite model, `Countermodel477_1426` is infinite
(`main.tex:416-417`). -/
theorem countermodel477_1426_infinite : Infinite Countermodel477_1426 := by
  by_contra h
  rw [not_infinite_iff_finite] at h
  exact countermodel477_1426_not_1426
    (no_finite_countermodel_477_1426 countermodel477_1426_satisfies_477)

/-- Equation `477` does not imply Equation `1426` (`main.tex:416-422`). -/
theorem not_imp_477_1426 :
    ¬ (∀ (M : Type) (op : M → M → M), Eq477 op → Eq1426 op) :=
  fun h ↦ countermodel477_1426_not_1426
    (h Countermodel477_1426 cm477Mul countermodel477_1426_satisfies_477)

end Papers.arxiv_2602_16324
