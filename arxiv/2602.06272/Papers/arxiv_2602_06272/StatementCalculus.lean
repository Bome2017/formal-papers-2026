module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pelle Brooke Borgeke,
"PBNF-transform as a formulation of Propositional Calculus, I", arXiv:2602.06272 (v1),
https://arxiv.org/abs/2602.06272. Original paper copyright (c) 2026 Pelle Brooke Borgeke,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (disclaimer of warranties: Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See Papers/arxiv-2602.06272/README.md. -/

public import Papers.arxiv_2602_06272.FamilyTables

/-!
# Statement Calculus, Substitution Linearity, Canonicity, and Ternary Completeness

Formalizes classical propositional statement forms $S_{c(k, l)}$, semantic entailment and the
entailment-conditional tautology theorem, recursive polynomial compilation by iterated substitution
in the Normal ($g(p, q, 1)$) and Pullback Complement ($g(p', q', 0)$) PBNF families, the Boolean
ring homomorphism law and canonicity of reduced PBNF, algebraic equivalences and non-equivalences on
two and three variables, and the 8-area ternary PBNF calculus including Church's conditioned
disjunction (with Post--Church functional completeness), ternary majority/minority, and ternary
parity from Pelle Brooke Borgeke, *"PBNF-transform as a formulation of Propositional Calculus, I"*
(`arXiv:2602.06272v1`).

## Main declarations

- **Statement forms $S_{c(k, l)}$**: `Stmt`, `Stmt.connectiveCount`, `Stmt.vars`,
  `Stmt.literalCount`, `Stmt.one_le_literalCount`, `Stmt.InClass`, `Stmt.sNot`..`Stmt.sFalse`,
  `Stmt.eval`, `Stmt.evalZMod2`, `Stmt.evalZMod2Dual`.
- **Entailment and tautologies**: `Stmt.IsTautology`, `Stmt.IsContradiction`, `Stmt.LogEquiv`,
  `Stmt.Entails`, `Stmt.entails_iff_isTautology_sImp`, `Stmt.entails_peirce`,
  `Stmt.isTautology_modus_ponens`, `Stmt.logEquiv_sAnd_sImp`.
- **Substitution linearity and PBNF canonicity**: `Stmt.substPolyNormal`, `Stmt.substPolyDual`,
  `Stmt.eval_substPolyNormal`, `Stmt.eval_substPolyDual`, `Stmt.pbnfPolyNormal`,
  `Stmt.pbnfPolyDual`, `Stmt.pbnfPolyNormal_eq_anfPoly`, `Stmt.pbnfPolyDual_eq_anfPoly`,
  `Stmt.booleanization_mk_substPolyNormal`, `Stmt.booleanization_mk_pbnfPolyNormal_unary`,
  `Stmt.booleanization_mk_pbnfPolyNormal_binary`, `Stmt.logEquiv_iff_pbnfPolyNormal_eq`,
  `Stmt.logEquiv_iff_pbnfPolyDual_eq`, `Stmt.isTautology_iff_pbnfPolyNormal_eq_one`,
  `Stmt.isContradiction_iff_pbnfPolyNormal_eq_zero`, `Stmt.pbnfPolyNormal_excluded_middle`,
  `Stmt.pbnfPolyNormal_sNand_self_eq_sNot`, `Stmt.toBinaryOp`, `multilinearPolyEquivFun`,
  `card_multilinearPoly_fin3`.
- **Algebraic laws, converse idempotence, and `Fin 3` non-equivalences**:
  `Stmt.not_logEquiv_sAnd_sOr_fin3`, `Stmt.evalZMod2_sAnd_sOr_eq_iff`,
  `Stmt.logEquiv_sAnd_sOr_spinoff`, `Stmt.logEquiv_sAnd_sOr_distrib`,
  `Stmt.pbnfPolyNormal_sImp_converse`, `Stmt.pbnfPolyNormal_converse_sImp`,
  `evalOnVec4_opImp_opImp_opConv`, `evalOnVec4_opImp_opConv_opImp`, `Stmt.logEquiv_currying`,
  `Stmt.not_logEquiv_converse_currying_fin3`, `Stmt.logEquiv_sAnd_redundant`,
  `Stmt.isTautology_sImp_trans`.
- **Ternary 8-area calculus and Post--Church completeness**: `ternaryAreaInput`,
  `ternaryAreaString`, `ternaryParticle`, `sum_ternaryParticle_eq_one`, `ternaryOpANF`,
  `ternaryOpANF_eq_sum_ternaryParticle`, `churchCondDisj`, `CondDisjExpr`,
  `exists_condDisjExpr_computes`, `ternaryMajority`, `ternaryMinority`, `ternaryParity`.

## Source correspondence

`arXiv:2602.06272v1`:
- **Section 1 (Equation (1.6) and excluded-middle/contradiction normal forms)**: `Stmt`,
  `Stmt.InClass`, `Stmt.one_le_literalCount`, `Stmt.not_logEquiv_sAnd_sOr_fin3`,
  `Stmt.evalZMod2_sAnd_sOr_eq_iff`, `Stmt.logEquiv_sAnd_sOr_spinoff`,
  `Stmt.pbnfPolyNormal_excluded_middle`, `Stmt.pbnfPolyDual_excluded_middle`,
  `Stmt.pbnfPolyNormal_contradiction`.
- **Section 2 (Equations (2.11)--(2.13) and currying example)**: `Stmt.isTautology_modus_ponens`,
  `Stmt.logEquiv_currying`, `Stmt.pbnfPolyNormal_currying_sIff`.
- **Section 3 (Definitions 3.3--3.5, Theorem 3.6, Examples 3.7--3.10, Lemma 3.11, Example 3.12,
  Theorem 3.13, Proposition 3.14, Remark 3.15, Examples 3.16--3.20)**: `Stmt.Entails`,
  `Stmt.entails_iff_isTautology_sImp`, `Stmt.entails_var_self`, `Stmt.entails_var_sOr_left`,
  `Stmt.entails_sAnd_right`, `Stmt.entails_peirce`, `Stmt.logEquiv_sAnd_sOr_distrib`,
  `Stmt.pbnfPolyNormal_sImp_converse`, `Stmt.pbnfPolyNormal_converse_sImp`,
  `Stmt.logEquiv_iff_pbnfPolyNormal_eq`, `Stmt.not_logEquiv_converse_currying_fin3`,
  `card_multilinearPoly_fin3`, `ternaryAreaInput`, `ternaryParticle`, `churchCondDisj`,
  `exists_condDisjExpr_computes`, `ternaryMajority`, `ternaryMinority`, `ternaryParity`,
  `Stmt.logEquiv_sAnd_redundant`, `Stmt.isTautology_sImp_trans`.
- **Section 4 (Example 4.2)**: `Stmt.logEquiv_sAnd_sImp`.
- **Section 5 (Definition 5.1, Example 5.2, Remark 5.4, and concluding remarks)**:
  `Stmt.substPolyNormal`, `Stmt.eval_substPolyNormal`,
  `Stmt.booleanization_mk_pbnfPolyNormal_binary`, `Stmt.toBinaryOp_sImp_sAnd_sImp`,
  `Stmt.pbnfPolyNormal_sNand_self_eq_sNot`. -/

@[expose] public section

namespace Papers.arxiv_2602_06272

/-! ### Part 1: Classical Propositional Statement Forms `S_{c(k, l)}` -/

/-- Classical propositional statement forms over a propositional variable type `V`, built from
atomic statement letters (`var`), unary Boolean operators (`unary`), and binary Boolean operators
(`binary`). -/
inductive Stmt (V : Type*) where
  /-- An atomic propositional letter (literal / null-class operand). -/
  | var (v : V) : Stmt V
  /-- Application of a unary Boolean connective `op : Bool → Bool` to a statement form. -/
  | unary (op : Bool → Bool) (φ : Stmt V) : Stmt V
  /-- Application of a binary Boolean connective `op : Bool → Bool → Bool` to two statement
  forms. -/
  | binary (op : Bool → Bool → Bool) (φ ψ : Stmt V) : Stmt V

namespace Stmt

section SyntaxAndMetrics

variable {V : Type*}

/-- Number $k \ge 0$ of unary and binary operator connectives occurring in `φ`. -/
def connectiveCount : Stmt V → ℕ
  | var _ => 0
  | unary _ φ => φ.connectiveCount + 1
  | binary _ φ ψ => φ.connectiveCount + ψ.connectiveCount + 1
@[simp, grind =] lemma connectiveCount_var (v : V) : (var v).connectiveCount = 0 := rfl
@[simp, grind =] lemma connectiveCount_unary (op : Bool → Bool) (φ : Stmt V) :
    (unary op φ).connectiveCount = φ.connectiveCount + 1 := rfl
@[simp, grind =] lemma connectiveCount_binary (op : Bool → Bool → Bool) (φ ψ : Stmt V) :
    (binary op φ ψ).connectiveCount = φ.connectiveCount + ψ.connectiveCount + 1 := rfl

/-- Finite set of distinct propositional letters occurring in `φ`. -/
noncomputable def vars : Stmt V → Finset V
  | var v => {v}
  | unary _ φ => φ.vars
  | binary _ φ ψ => by classical exact φ.vars ∪ ψ.vars
@[simp, grind =] lemma vars_var (v : V) : (var v).vars = {v} := rfl
@[simp, grind =] lemma vars_unary (op : Bool → Bool) (φ : Stmt V) :
    (unary op φ).vars = φ.vars := rfl
@[simp, grind =] lemma vars_binary [DecidableEq V] (op : Bool → Bool → Bool) (φ ψ : Stmt V) :
    (binary op φ ψ).vars = φ.vars ∪ ψ.vars := by
  ext w; dsimp only [vars]; simp only [Finset.mem_union]

/-- Membership of a propositional letter `w` in `(binary op φ ψ).vars` over any variable type. -/
lemma mem_vars_binary (op : Bool → Bool → Bool) (φ ψ : Stmt V) (w : V) :
    w ∈ (binary op φ ψ).vars ↔ w ∈ φ.vars ∨ w ∈ ψ.vars := by
  classical rw [vars_binary, Finset.mem_union]

/-- The variable set `φ.vars` of every statement form is nonempty. -/
theorem vars_nonempty (φ : Stmt V) : φ.vars.Nonempty := by
  classical
  induction φ with
  | var v => exact Finset.singleton_nonempty v
  | unary _ _ ih => exact ih
  | binary _ _ _ ih₁ _ => rw [vars_binary]; exact ih₁.mono Finset.subset_union_left

/-- Number $l = |\mathrm{vars}(\varphi)|$ of distinct propositional letters occurring in `φ`. -/
noncomputable def literalCount (φ : Stmt V) : ℕ := φ.vars.card
lemma literalCount_def (φ : Stmt V) : φ.literalCount = φ.vars.card := rfl
@[simp, grind =] lemma literalCount_var (v : V) : (var v).literalCount = 1 :=
  Finset.card_singleton v
@[simp, grind =] lemma literalCount_unary (op : Bool → Bool) (φ : Stmt V) :
    (unary op φ).literalCount = φ.literalCount := rfl
/-- Every classical statement form contains at least one propositional letter (`1 ≤ literalCount`),
matching $l \ge 1$ in $S_{c(k, l)}$. -/
theorem one_le_literalCount (φ : Stmt V) : 1 ≤ φ.literalCount :=
  Finset.card_pos.mpr φ.vars_nonempty

/-- Membership in the classical statement-form class $S_{c(k, l)}$ of formulas with `k` connectives
and `l` distinct propositional letters. -/
def InClass (k l : ℕ) (φ : Stmt V) : Prop := φ.connectiveCount = k ∧ φ.literalCount = l
lemma inClass_def (k l : ℕ) (φ : Stmt V) :
    φ.InClass k l = (φ.connectiveCount = k ∧ φ.literalCount = l) := rfl
@[simp, grind =] lemma inClass_iff (k l : ℕ) (φ : Stmt V) :
    φ.InClass k l ↔ φ.connectiveCount = k ∧ φ.literalCount = l := Iff.rfl

/-- Syntactic negation $\lnot \varphi$, defined as `unary uNot φ`. -/
def sNot (φ : Stmt V) : Stmt V := unary uNot φ
lemma sNot_def (φ : Stmt V) : φ.sNot = unary uNot φ := rfl
/-- Syntactic conjunction $\varphi \land \psi$, defined as `binary opAnd φ ψ`. -/
def sAnd (φ ψ : Stmt V) : Stmt V := binary opAnd φ ψ
lemma sAnd_def (φ ψ : Stmt V) : φ.sAnd ψ = binary opAnd φ ψ := rfl
/-- Syntactic disjunction $\varphi \lor \psi$, defined as `binary opOr φ ψ`. -/
def sOr (φ ψ : Stmt V) : Stmt V := binary opOr φ ψ
lemma sOr_def (φ ψ : Stmt V) : φ.sOr ψ = binary opOr φ ψ := rfl
/-- Syntactic material conditional $\varphi \Rightarrow \psi$, defined as `binary opImp φ ψ`. -/
def sImp (φ ψ : Stmt V) : Stmt V := binary opImp φ ψ
lemma sImp_def (φ ψ : Stmt V) : φ.sImp ψ = binary opImp φ ψ := rfl
/-- Syntactic converse conditional $\varphi \Leftarrow \psi$, defined as `binary opConv φ ψ`. -/
def sConv (φ ψ : Stmt V) : Stmt V := binary opConv φ ψ
lemma sConv_def (φ ψ : Stmt V) : φ.sConv ψ = binary opConv φ ψ := rfl
/-- Syntactic biconditional $\varphi \Leftrightarrow \psi$, defined as `binary opIff φ ψ`. -/
def sIff (φ ψ : Stmt V) : Stmt V := binary opIff φ ψ
lemma sIff_def (φ ψ : Stmt V) : φ.sIff ψ = binary opIff φ ψ := rfl
/-- Syntactic exclusive disjunction $\varphi \mid \psi$, defined as `binary opXor φ ψ`. -/
def sXor (φ ψ : Stmt V) : Stmt V := binary opXor φ ψ
lemma sXor_def (φ ψ : Stmt V) : φ.sXor ψ = binary opXor φ ψ := rfl
/-- Syntactic joint denial (NOR) $\varphi \downarrow \psi$, defined as `binary opNor φ ψ`. -/
def sNor (φ ψ : Stmt V) : Stmt V := binary opNor φ ψ
lemma sNor_def (φ ψ : Stmt V) : φ.sNor ψ = binary opNor φ ψ := rfl
/-- Syntactic alternative denial (NAND) $\varphi \uparrow \psi$, defined as `binary opNand φ ψ`. -/
def sNand (φ ψ : Stmt V) : Stmt V := binary opNand φ ψ
lemma sNand_def (φ ψ : Stmt V) : φ.sNand ψ = binary opNand φ ψ := rfl
/-- Constant-true statement form anchored at letter `v`, defined as `unary uOne (var v)`. -/
def sTrue (v : V) : Stmt V := unary uOne (var v)
lemma sTrue_def (v : V) : sTrue v = unary uOne (var v) := rfl
/-- Constant-false statement form anchored at letter `v`, defined as `unary uZero (var v)`. -/
def sFalse (v : V) : Stmt V := unary uZero (var v)
lemma sFalse_def (v : V) : sFalse v = unary uZero (var v) := rfl

/-- Concrete membership witness: `p ∧ (p ⇒ q)` lies in the statement-form class $S_{c(2, 2)}$. -/
theorem inClass_sAnd_sImp_fin2 :
    ((var (0 : Fin 2)).sAnd ((var 0).sImp (var 1))).InClass 2 2 := by
  rw [inClass_iff]
  refine ⟨rfl, ?_⟩
  rw [literalCount_def, sAnd_def, sImp_def, vars_binary, vars_var, vars_binary, vars_var, vars_var]
  decide

/-- Classical Boolean truth-value evaluation of `φ` at an assignment `val : V → Bool`. -/
def eval (val : V → Bool) : Stmt V → Bool
  | var v => val v
  | unary op φ => op (φ.eval val)
  | binary op φ ψ => op (φ.eval val) (ψ.eval val)
@[simp, grind =] lemma eval_var (val : V → Bool) (v : V) : (var v).eval val = val v := rfl
@[simp, grind =] lemma eval_unary (val : V → Bool) (op : Bool → Bool) (φ : Stmt V) :
    (unary op φ).eval val = op (φ.eval val) := rfl
@[simp, grind =] lemma eval_binary (val : V → Bool) (op : Bool → Bool → Bool) (φ ψ : Stmt V) :
    (binary op φ ψ).eval val = op (φ.eval val) (ψ.eval val) := rfl
@[simp, grind =] lemma eval_sNot (val : V → Bool) (φ : Stmt V) : φ.sNot.eval val = !φ.eval val :=
  rfl
@[simp, grind =] lemma eval_sAnd (val : V → Bool) (φ ψ : Stmt V) :
    (φ.sAnd ψ).eval val = (φ.eval val && ψ.eval val) := rfl
@[simp, grind =] lemma eval_sOr (val : V → Bool) (φ ψ : Stmt V) :
    (φ.sOr ψ).eval val = (φ.eval val || ψ.eval val) := rfl
@[simp, grind =] lemma eval_sImp (val : V → Bool) (φ ψ : Stmt V) :
    (φ.sImp ψ).eval val = (!φ.eval val || ψ.eval val) := rfl
@[simp, grind =] lemma eval_sConv (val : V → Bool) (φ ψ : Stmt V) :
    (φ.sConv ψ).eval val = (φ.eval val || !ψ.eval val) := rfl
@[simp, grind =] lemma eval_sIff (val : V → Bool) (φ ψ : Stmt V) :
    (φ.sIff ψ).eval val = (φ.eval val == ψ.eval val) := rfl
@[simp, grind =] lemma eval_sXor (val : V → Bool) (φ ψ : Stmt V) :
    (φ.sXor ψ).eval val = (φ.eval val ^^ ψ.eval val) := rfl
@[simp, grind =] lemma eval_sNor (val : V → Bool) (φ ψ : Stmt V) :
    (φ.sNor ψ).eval val = !(φ.eval val || ψ.eval val) := rfl
@[simp, grind =] lemma eval_sNand (val : V → Bool) (φ ψ : Stmt V) :
    (φ.sNand ψ).eval val = !(φ.eval val && ψ.eval val) := rfl
@[simp, grind =] lemma eval_sTrue (val : V → Bool) (v : V) : (sTrue v).eval val = true := rfl
@[simp, grind =] lemma eval_sFalse (val : V → Bool) (v : V) : (sFalse v).eval val = false := rfl

/-- Standard $\mathbb{Z}_2$ truth evaluation (`1 = true`, `0 = false`) of `φ` at `x`. -/
def evalZMod2 (x : V → ZMod 2) (φ : Stmt V) : ZMod 2 :=
  BooleanFunction.boolEquivZMod2 (φ.eval ((BooleanFunction.boolFunEquivZMod2 V).symm x))
lemma evalZMod2_def (x : V → ZMod 2) (φ : Stmt V) :
    φ.evalZMod2 x =
      BooleanFunction.boolEquivZMod2 (φ.eval ((BooleanFunction.boolFunEquivZMod2 V).symm x)) := rfl
@[simp, grind =] lemma evalZMod2_boolFunEquivZMod2 (val : V → Bool) (φ : Stmt V) :
    φ.evalZMod2 (BooleanFunction.boolFunEquivZMod2 V val) =
      BooleanFunction.boolEquivZMod2 (φ.eval val) := by rw [evalZMod2_def, Equiv.symm_apply_apply]
@[simp, grind =] lemma evalZMod2_var (x : V → ZMod 2) (v : V) : (var v).evalZMod2 x = x v := by
  rw [evalZMod2_def, eval_var, BooleanFunction.boolFunEquivZMod2_symm_apply, Equiv.apply_symm_apply]

/-- Dual $\mathbb{Z}_2$ truth evaluation (`0 = true`, `1 = false`) of `φ` at `x : V → ZMod 2`. -/
def evalZMod2Dual (x : V → ZMod 2) (φ : Stmt V) : ZMod 2 :=
  BooleanFunction.boolEquivZMod2Dual (φ.eval ((BooleanFunction.boolFunEquivZMod2Dual V).symm x))
lemma evalZMod2Dual_def (x : V → ZMod 2) (φ : Stmt V) :
    φ.evalZMod2Dual x =
      BooleanFunction.boolEquivZMod2Dual
        (φ.eval ((BooleanFunction.boolFunEquivZMod2Dual V).symm x)) := rfl
@[simp, grind =] lemma evalZMod2Dual_boolFunEquivZMod2Dual (val : V → Bool) (φ : Stmt V) :
    φ.evalZMod2Dual (BooleanFunction.boolFunEquivZMod2Dual V val) =
      BooleanFunction.boolEquivZMod2Dual (φ.eval val) := by
  rw [evalZMod2Dual_def, Equiv.symm_apply_apply]
@[simp, grind =] lemma evalZMod2Dual_var (x : V → ZMod 2) (v : V) :
    (var v).evalZMod2Dual x = x v := by
  rw [evalZMod2Dual_def, eval_var, BooleanFunction.boolFunEquivZMod2Dual_symm_apply,
    Equiv.apply_symm_apply]

end SyntaxAndMetrics

/-! ### Part 2: Entailment, Tautology, Contradiction, and the Entailment Theorem -/

section EntailmentAndTautology

variable {V : Type*}

/-- A statement form `φ` is a tautology if it evaluates to `true` under every truth assignment. -/
def IsTautology (φ : Stmt V) : Prop := ∀ val : V → Bool, φ.eval val = true
lemma isTautology_def (φ : Stmt V) : φ.IsTautology = ∀ val : V → Bool, φ.eval val = true := rfl
@[simp, grind =] lemma isTautology_iff (φ : Stmt V) :
    φ.IsTautology ↔ ∀ val : V → Bool, φ.eval val = true := Iff.rfl

/-- A statement form `φ` is a contradiction if it evaluates to `false` under every assignment. -/
def IsContradiction (φ : Stmt V) : Prop := ∀ val : V → Bool, φ.eval val = false
lemma isContradiction_def (φ : Stmt V) :
    φ.IsContradiction = ∀ val : V → Bool, φ.eval val = false := rfl
@[simp, grind =] lemma isContradiction_iff (φ : Stmt V) :
    φ.IsContradiction ↔ ∀ val : V → Bool, φ.eval val = false := Iff.rfl

/-- Logical equivalence of statement forms: `φ` and `ψ` agree on every truth assignment. -/
def LogEquiv (φ ψ : Stmt V) : Prop := ∀ val : V → Bool, φ.eval val = ψ.eval val
lemma logEquiv_def (φ ψ : Stmt V) : φ.LogEquiv ψ = ∀ val : V → Bool, φ.eval val = ψ.eval val := rfl
@[simp, grind =] lemma logEquiv_iff (φ ψ : Stmt V) :
    φ.LogEquiv ψ ↔ ∀ val : V → Bool, φ.eval val = ψ.eval val := Iff.rfl
/-- Reflexivity of `Stmt.LogEquiv`. -/
@[refl] theorem LogEquiv.refl (φ : Stmt V) : φ.LogEquiv φ := fun _ ↦ rfl
/-- Symmetry of `Stmt.LogEquiv`. -/
@[symm] theorem LogEquiv.symm {φ ψ : Stmt V} (h : φ.LogEquiv ψ) : ψ.LogEquiv φ :=
  fun val ↦ (h val).symm
/-- Transitivity of `Stmt.LogEquiv`. -/
@[trans] theorem LogEquiv.trans {φ ψ χ : Stmt V} (h₁ : φ.LogEquiv ψ) (h₂ : ψ.LogEquiv χ) :
    φ.LogEquiv χ := fun val ↦ (h₁ val).trans (h₂ val)
/-- Two statement forms are logically equivalent iff `φ.sIff ψ` is a tautology. -/
theorem logEquiv_iff_isTautology_sIff (φ ψ : Stmt V) :
    φ.LogEquiv ψ ↔ (φ.sIff ψ).IsTautology := by
  simp only [logEquiv_iff, isTautology_iff, eval_sIff, beq_iff_eq]

/-- Semantic entailment $S \vdash T$: every assignment making `φ` true also makes `ψ` true. -/
def Entails (φ ψ : Stmt V) : Prop := ∀ val : V → Bool, φ.eval val = true → ψ.eval val = true
lemma entails_def (φ ψ : Stmt V) :
    φ.Entails ψ = ∀ val : V → Bool, φ.eval val = true → ψ.eval val = true := rfl
@[simp, grind =] lemma entails_iff (φ ψ : Stmt V) :
    φ.Entails ψ ↔ ∀ val : V → Bool, φ.eval val = true → ψ.eval val = true := Iff.rfl

/-- Entailment Theorem: `φ` entails `ψ` if and only if `φ.sImp ψ` is a tautology. -/
theorem entails_iff_isTautology_sImp (φ ψ : Stmt V) :
    φ.Entails ψ ↔ (φ.sImp ψ).IsTautology := by
  simp only [entails_iff, isTautology_iff, eval_sImp]
  exact forall_congr' fun val ↦ by cases φ.eval val <;> cases ψ.eval val <;> decide

/-- Reflexive entailment on an atomic letter: `var p ⊢ var p`. -/
theorem entails_var_self (p : V) : (var p).Entails (var p) := fun _ h ↦ h
/-- Self-implication `(var p).sImp (var p)` is a tautology. -/
theorem isTautology_var_sImp_self (p : V) : ((var p).sImp (var p)).IsTautology :=
  (entails_iff_isTautology_sImp _ _).mp (entails_var_self p)
/-- Disjunction introduction: `var p ⊢ (var p).sOr (var q)`. -/
theorem entails_var_sOr_left (p q : V) : (var p).Entails ((var p).sOr (var q)) := by
  intro val hp; rw [eval_var] at hp; simp only [eval_sOr, eval_var, hp, Bool.true_or]
/-- Material implication `p ⇒ (p ∨ q)` is a tautology. -/
theorem isTautology_var_sImp_sOr (p q : V) : ((var p).sImp ((var p).sOr (var q))).IsTautology :=
  (entails_iff_isTautology_sImp _ _).mp (entails_var_sOr_left p q)
/-- Conjunction elimination on the right: `(var p).sAnd (var q) ⊢ var q`. -/
theorem entails_sAnd_right (p q : V) : ((var p).sAnd (var q)).Entails (var q) := by
  intro val h; simp only [eval_sAnd, eval_var, Bool.and_eq_true] at h; exact h.2
/-- Material implication `(p ∧ q) ⇒ q` is a tautology. -/
theorem isTautology_sAnd_sImp_right (p q : V) : (((var p).sAnd (var q)).sImp (var q)).IsTautology :=
  (entails_iff_isTautology_sImp _ _).mp (entails_sAnd_right p q)
/-- Peirce's entailment law: `((p ⇒ q) ⇒ p) ⊢ p`. -/
theorem entails_peirce (p q : V) : (((var p).sImp (var q)).sImp (var p)).Entails (var p) := by
  intro val h; simp only [eval_sImp, eval_var] at h ⊢
  rcases hp : val p <;> rcases hq : val q <;> simp_all
/-- Peirce's law `(((p ⇒ q) ⇒ p) ⇒ p)` is a tautology. -/
theorem isTautology_peirce (p q : V) :
    ((((var p).sImp (var q)).sImp (var p)).sImp (var p)).IsTautology :=
  (entails_iff_isTautology_sImp _ _).mp (entails_peirce p q)
/-- Modus ponens `((p ∧ (p ⇒ q)) ⇒ q)` is a tautology. -/
theorem isTautology_modus_ponens (p q : V) :
    (((var p).sAnd ((var p).sImp (var q))).sImp (var q)).IsTautology := by
  rw [isTautology_iff]; intro val; simp only [eval_sImp, eval_sAnd, eval_var]
  cases val p <;> cases val q <;> rfl
/-- Conditional absorption: `p ∧ (p ⇒ q)` is logically equivalent to `p ∧ q`. -/
theorem logEquiv_sAnd_sImp (p q : V) :
    ((var p).sAnd ((var p).sImp (var q))).LogEquiv ((var p).sAnd (var q)) := by
  intro val; simp only [eval_sAnd, eval_sImp, eval_var]; cases val p <;> cases val q <;> rfl

end EntailmentAndTautology

/-! ### Part 3: Recursive Substitution Linearity and the PBNF Canonicity Theorem -/

section SubstitutionAndCanonicity

private lemma eval_aeval_zmod2 {ι V : Type*} (x : V → ZMod 2)
    (g : ι → MvPolynomial V (ZMod 2)) (P : MvPolynomial ι (ZMod 2)) :
    MvPolynomial.eval x (MvPolynomial.aeval g P) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval x (g i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp | add p q ihp ihq => simp [ihp, ihq] | mul_X p i ih => simp [ih]

private lemma booleanization_mk_aeval {ι V : Type*}
    (g : ι → MvPolynomial V (ZMod 2)) (P : MvPolynomial ι (ZMod 2)) :
    CommRingCat.Booleanization.mk (MvPolynomial V (ZMod 2)) (MvPolynomial.aeval g P) =
      MvPolynomial.aeval
        (fun i ↦ CommRingCat.Booleanization.mk (MvPolynomial V (ZMod 2)) (g i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) c with rfl | rfl <;> simp
  | add p q ihp ihq => simp [ihp, ihq] | mul_X p i ih => simp [ih]

/-- Recursive Normal-family ($g(p, q, 1)$ / $f(p, 1)$) polynomial compilation of `φ : Stmt V` into
`MvPolynomial V (ZMod 2)` via iterated polynomial substitution (`MvPolynomial.aeval`). -/
noncomputable def substPolyNormal {V : Type*} : Stmt V → MvPolynomial V (ZMod 2)
  | var v => MvPolynomial.X v
  | unary op φ => MvPolynomial.aeval ![φ.substPolyNormal] (littleNormalFamily op)
  | binary op φ ψ => MvPolynomial.aeval ![φ.substPolyNormal, ψ.substPolyNormal] (pbnfNormal op)
@[simp, grind =] lemma substPolyNormal_var {V : Type*} (v : V) :
    (var v).substPolyNormal = MvPolynomial.X v := rfl
@[simp, grind =] lemma substPolyNormal_unary {V : Type*} (op : Bool → Bool) (φ : Stmt V) :
    (unary op φ).substPolyNormal =
      MvPolynomial.aeval ![φ.substPolyNormal] (littleNormalFamily op) := rfl
@[simp, grind =] lemma substPolyNormal_binary {V : Type*} (op : Bool → Bool → Bool)
    (φ ψ : Stmt V) :
    (binary op φ ψ).substPolyNormal =
      MvPolynomial.aeval ![φ.substPolyNormal, ψ.substPolyNormal] (pbnfNormal op) := rfl
@[simp, grind =] lemma substPolyNormal_sNot {V : Type*} (φ : Stmt V) :
    φ.sNot.substPolyNormal = φ.substPolyNormal + 1 := by
  rw [sNot_def, substPolyNormal_unary, littleNormalFamily_uNot]; simp
@[simp, grind =] lemma substPolyNormal_sAnd {V : Type*} (φ ψ : Stmt V) :
    (φ.sAnd ψ).substPolyNormal = φ.substPolyNormal * ψ.substPolyNormal := by
  rw [sAnd_def, substPolyNormal_binary, pbnfNormal_opAnd]; simp
@[simp, grind =] lemma substPolyNormal_sOr {V : Type*} (φ ψ : Stmt V) :
    (φ.sOr ψ).substPolyNormal =
      φ.substPolyNormal * ψ.substPolyNormal + φ.substPolyNormal + ψ.substPolyNormal := by
  rw [sOr_def, substPolyNormal_binary, pbnfNormal_opOr]; simp
@[simp, grind =] lemma substPolyNormal_sImp {V : Type*} (φ ψ : Stmt V) :
    (φ.sImp ψ).substPolyNormal =
      φ.substPolyNormal * ψ.substPolyNormal + φ.substPolyNormal + 1 := by
  rw [sImp_def, substPolyNormal_binary, pbnfNormal_opImp]; simp
@[simp, grind =] lemma substPolyNormal_sIff {V : Type*} (φ ψ : Stmt V) :
    (φ.sIff ψ).substPolyNormal = φ.substPolyNormal + ψ.substPolyNormal + 1 := by
  rw [sIff_def, substPolyNormal_binary, pbnfNormal_opIff]; simp
@[simp, grind =] lemma substPolyNormal_sNand {V : Type*} (φ ψ : Stmt V) :
    (φ.sNand ψ).substPolyNormal = φ.substPolyNormal * ψ.substPolyNormal + 1 := by
  rw [sNand_def, substPolyNormal_binary, pbnfNormal_opNand]; simp

/-- Recursive Pullback-Complement-family ($g(p', q', 0)$ / $f(p', 0)$) polynomial compilation of
`φ : Stmt V` into `MvPolynomial V (ZMod 2)` via iterated polynomial substitution. -/
noncomputable def substPolyDual {V : Type*} : Stmt V → MvPolynomial V (ZMod 2)
  | var v => MvPolynomial.X v
  | unary op φ => MvPolynomial.aeval ![φ.substPolyDual] (littlePullbackComplFamily op)
  | binary op φ ψ =>
      MvPolynomial.aeval ![φ.substPolyDual, ψ.substPolyDual] (pbnfPullbackCompl op)
@[simp, grind =] lemma substPolyDual_var {V : Type*} (v : V) :
    (var v).substPolyDual = MvPolynomial.X v := rfl
@[simp, grind =] lemma substPolyDual_unary {V : Type*} (op : Bool → Bool) (φ : Stmt V) :
    (unary op φ).substPolyDual =
      MvPolynomial.aeval ![φ.substPolyDual] (littlePullbackComplFamily op) := rfl
@[simp, grind =] lemma substPolyDual_binary {V : Type*} (op : Bool → Bool → Bool)
    (φ ψ : Stmt V) :
    (binary op φ ψ).substPolyDual =
      MvPolynomial.aeval ![φ.substPolyDual, ψ.substPolyDual] (pbnfPullbackCompl op) := rfl
@[simp, grind =] lemma substPolyDual_sNot {V : Type*} (φ : Stmt V) :
    φ.sNot.substPolyDual = φ.substPolyDual + 1 := by
  rw [sNot_def, substPolyDual_unary, littlePullbackComplFamily_uNot]; simp
@[simp, grind =] lemma substPolyDual_sOr {V : Type*} (φ ψ : Stmt V) :
    (φ.sOr ψ).substPolyDual = φ.substPolyDual * ψ.substPolyDual := by
  rw [sOr_def, substPolyDual_binary, pbnfPullbackCompl_opOr]; simp
@[simp, grind =] lemma substPolyDual_sImp {V : Type*} (φ ψ : Stmt V) :
    (φ.sImp ψ).substPolyDual = φ.substPolyDual * ψ.substPolyDual + ψ.substPolyDual := by
  rw [sImp_def, substPolyDual_binary, pbnfPullbackCompl_opImp]; simp

/-- Exact substitution soundness for `Stmt.substPolyNormal` over an arbitrary variable type `V`:
evaluating `φ.substPolyNormal` at `x : V → ZMod 2` equals `φ.evalZMod2 x`. -/
theorem eval_substPolyNormal {V : Type*} (φ : Stmt V) (x : V → ZMod 2) :
    MvPolynomial.eval x φ.substPolyNormal = φ.evalZMod2 x := by
  induction φ with
  | var v => simp
  | unary op φ ih =>
    rw [substPolyNormal_unary, eval_aeval_zmod2]
    have hpt : (fun i : Fin 1 ↦ MvPolynomial.eval x (![φ.substPolyNormal] i)) =
        ![if false then φ.evalZMod2 x + 1 else φ.evalZMod2 x] := by
      ext i; rw [Subsingleton.elim i 0]; simpa using ih
    rw [hpt, littleNormalFamily_def, eval_unaryPBNFEquiv, evalZMod2_def, evalZMod2_def,
      eval_unary, Equiv.symm_apply_apply, show (1 + 1 : ZMod 2) = 0 by decide, add_zero]
  | binary op φ ψ ih₁ ih₂ =>
    rw [substPolyNormal_binary, eval_aeval_zmod2]
    set v := (BooleanFunction.boolFunEquivZMod2 V).symm x
    have hpt : (fun i : Fin 2 ↦ MvPolynomial.eval x (![φ.substPolyNormal, ψ.substPolyNormal] i)) =
        ![selectorP 0 (binaryInput.symm (φ.eval v, ψ.eval v)),
          selectorQ 0 (binaryInput.symm (φ.eval v, ψ.eval v))] :=
      funext (Fin.forall_fin_two.mpr
        ⟨by dsimp; rw [ih₁, evalZMod2_def]; cases φ.eval v <;> cases ψ.eval v <;> rfl,
          by dsimp; rw [ih₂, evalZMod2_def]; cases φ.eval v <;> cases ψ.eval v <;> rfl⟩)
    rw [hpt, pbnfNormal_def, pbnfNormalEquiv_def, eval_pbnfFamilyEquiv,
      binaryOpNumberString_apply, binaryInput.apply_symm_apply, evalZMod2_def, eval_binary,
      show (1 + 1 : ZMod 2) = 0 by decide, add_zero]

/-- Exact substitution soundness for `Stmt.substPolyDual` over an arbitrary variable type `V`:
evaluating `φ.substPolyDual` at `x : V → ZMod 2` equals `φ.evalZMod2Dual x`. -/
theorem eval_substPolyDual {V : Type*} (φ : Stmt V) (x : V → ZMod 2) :
    MvPolynomial.eval x φ.substPolyDual = φ.evalZMod2Dual x := by
  induction φ with
  | var v => simp
  | unary op φ ih =>
    rw [substPolyDual_unary, eval_aeval_zmod2]
    set b := φ.eval ((BooleanFunction.boolFunEquivZMod2Dual V).symm x)
    have hpt : (fun i : Fin 1 ↦ MvPolynomial.eval x (![φ.substPolyDual] i)) =
        ![if true then BooleanFunction.boolEquivZMod2 b + 1
          else BooleanFunction.boolEquivZMod2 b] := by
      ext i; rw [Subsingleton.elim i 0]; simp only [Matrix.cons_val_zero, ↓reduceIte, ih,
        evalZMod2Dual_def]; exact BooleanFunction.boolEquivZMod2Dual_eq_add_one b
    rw [hpt, littlePullbackComplFamily_def, eval_unaryPBNFEquiv, Equiv.symm_apply_apply,
      add_zero, ← BooleanFunction.boolEquivZMod2Dual_eq_add_one, evalZMod2Dual_def, eval_unary]
  | binary op φ ψ ih₁ ih₂ =>
    rw [substPolyDual_binary, eval_aeval_zmod2]
    set v := (BooleanFunction.boolFunEquivZMod2Dual V).symm x
    have hpt : (fun i : Fin 2 ↦ MvPolynomial.eval x (![φ.substPolyDual, ψ.substPolyDual] i)) =
        ![selectorP 2 (binaryInput.symm (φ.eval v, ψ.eval v)),
          selectorQ 1 (binaryInput.symm (φ.eval v, ψ.eval v))] :=
      funext (Fin.forall_fin_two.mpr
        ⟨by dsimp; rw [ih₁, evalZMod2Dual_def]; cases φ.eval v <;> cases ψ.eval v <;> rfl,
          by dsimp; rw [ih₂, evalZMod2Dual_def]; cases φ.eval v <;> cases ψ.eval v <;> rfl⟩)
    rw [hpt, pbnfPullbackCompl_def, pbnfPullbackComplEquiv_def, eval_pbnfFamilyEquiv,
      binaryOpNumberString_apply, binaryInput.apply_symm_apply, add_zero,
      ← BooleanFunction.boolEquivZMod2Dual_eq_add_one, evalZMod2Dual_def, eval_binary]

private lemma isMultilinearPoly_finset_sum {α σ : Type*} (s : Finset α)
    (f : α → MvPolynomial σ (ZMod 2))
    (hf : ∀ a ∈ s, BooleanFunction.IsMultilinearPoly (f a)) :
    BooleanFunction.IsMultilinearPoly (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isMultilinearPoly_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isMultilinearPoly_add (hf a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma prod_X_eq_monomial {V : Type*} (S : Finset V) :
    (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial V (ZMod 2))) =
      MvPolynomial.monomial (∑ i ∈ S, Finsupp.single i 1) 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

private lemma finset_sum_single_apply {V : Type*} [DecidableEq V] (S : Finset V) (i : V) :
    (∑ j ∈ S, Finsupp.single j (1 : ℕ)) i = if i ∈ S then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finsupp.add_apply, ih]
    by_cases hia : i = a <;> simp [hia, ha]

private lemma isMultilinearPoly_prod_X {V : Type*} (S : Finset V) :
    BooleanFunction.IsMultilinearPoly
      (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial V (ZMod 2))) := by
  classical
  rw [prod_X_eq_monomial, BooleanFunction.isMultilinearPoly_iff]; intro m hm i
  rcases Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm) with rfl
  rw [finset_sum_single_apply]; split_ifs <;> omega

private noncomputable def multilinearReduce {V : Type*} (p : MvPolynomial V (ZMod 2)) :
    MvPolynomial V (ZMod 2) :=
  ∑ m ∈ p.support, MvPolynomial.C (p.coeff m) * ∏ i ∈ m.support, MvPolynomial.X i

private lemma isMultilinearPoly_multilinearReduce {V : Type*} (p : MvPolynomial V (ZMod 2)) :
    BooleanFunction.IsMultilinearPoly (multilinearReduce p) :=
  isMultilinearPoly_finset_sum p.support _ fun _ _ ↦
    isMultilinearPoly_C_mul _ (isMultilinearPoly_prod_X _)

private lemma eval_multilinearReduce {V : Type*} (p : MvPolynomial V (ZMod 2)) (x : V → ZMod 2) :
    MvPolynomial.eval x (multilinearReduce p) = MvPolynomial.eval x p := by
  rw [multilinearReduce, map_sum, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_mul, MvPolynomial.eval_C, map_prod]; congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [MvPolynomial.eval_X,
    BooleanFunction.pow_eq_self_of_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))]

private lemma booleanization_mk_multilinearReduce {V : Type*} (p : MvPolynomial V (ZMod 2)) :
    CommRingCat.Booleanization.mk (MvPolynomial V (ZMod 2)) (multilinearReduce p) =
      CommRingCat.Booleanization.mk (MvPolynomial V (ZMod 2)) p := by
  rw [multilinearReduce, map_sum]; conv_rhs => rw [MvPolynomial.as_sum p, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_mul, map_prod, MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]; congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [map_pow,
    BooleanFunction.pow_eq_self_of_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))]

section CanonicalPBNF

variable {V : Type*}

/-- Canonical reduced Normal-family PBNF polynomial of `φ : Stmt V`, obtained from
`φ.substPolyNormal` by reducing positive variable exponents via $X_i^k \mapsto X_i$. -/
noncomputable def pbnfPolyNormal (φ : Stmt V) : MvPolynomial V (ZMod 2) :=
  ∑ m ∈ φ.substPolyNormal.support,
    MvPolynomial.C (φ.substPolyNormal.coeff m) * ∏ i ∈ m.support, MvPolynomial.X i
lemma pbnfPolyNormal_def (φ : Stmt V) : φ.pbnfPolyNormal =
    ∑ m ∈ φ.substPolyNormal.support,
      MvPolynomial.C (φ.substPolyNormal.coeff m) * ∏ i ∈ m.support, MvPolynomial.X i := rfl
/-- `φ.pbnfPolyNormal` is always multilinear over any variable type `V`. -/
theorem isMultilinearPoly_pbnfPolyNormal (φ : Stmt V) :
    BooleanFunction.IsMultilinearPoly φ.pbnfPolyNormal :=
  isMultilinearPoly_multilinearReduce φ.substPolyNormal
/-- Evaluating `φ.pbnfPolyNormal` at `x : V → ZMod 2` equals `φ.evalZMod2 x`. -/
@[simp, grind =] theorem eval_pbnfPolyNormal (φ : Stmt V) (x : V → ZMod 2) :
    MvPolynomial.eval x φ.pbnfPolyNormal = φ.evalZMod2 x :=
  (eval_multilinearReduce φ.substPolyNormal x).trans (eval_substPolyNormal φ x)

/-- Canonical reduced Pullback-Complement-family PBNF polynomial of `φ : Stmt V`, obtained from
`φ.substPolyDual` by reducing positive variable exponents via $X_i^k \mapsto X_i$. -/
noncomputable def pbnfPolyDual (φ : Stmt V) : MvPolynomial V (ZMod 2) :=
  ∑ m ∈ φ.substPolyDual.support,
    MvPolynomial.C (φ.substPolyDual.coeff m) * ∏ i ∈ m.support, MvPolynomial.X i
lemma pbnfPolyDual_def (φ : Stmt V) : φ.pbnfPolyDual =
    ∑ m ∈ φ.substPolyDual.support,
      MvPolynomial.C (φ.substPolyDual.coeff m) * ∏ i ∈ m.support, MvPolynomial.X i := rfl
/-- `φ.pbnfPolyDual` is always multilinear over any variable type `V`. -/
theorem isMultilinearPoly_pbnfPolyDual (φ : Stmt V) :
    BooleanFunction.IsMultilinearPoly φ.pbnfPolyDual :=
  isMultilinearPoly_multilinearReduce φ.substPolyDual
/-- Evaluating `φ.pbnfPolyDual` at `x : V → ZMod 2` equals `φ.evalZMod2Dual x`. -/
@[simp, grind =] theorem eval_pbnfPolyDual (φ : Stmt V) (x : V → ZMod 2) :
    MvPolynomial.eval x φ.pbnfPolyDual = φ.evalZMod2Dual x :=
  (eval_multilinearReduce φ.substPolyDual x).trans (eval_substPolyDual φ x)

/-- Reducing idempotent powers $X_v^2 = X_v$ in `CommRingCat.Booleanization` identifies
`φ.substPolyNormal` with `φ.pbnfPolyNormal`. -/
theorem booleanization_mk_substPolyNormal (φ : Stmt V) :
    CommRingCat.Booleanization.mk (MvPolynomial V (ZMod 2)) φ.substPolyNormal =
      CommRingCat.Booleanization.mk (MvPolynomial V (ZMod 2)) φ.pbnfPolyNormal :=
  (booleanization_mk_multilinearReduce φ.substPolyNormal).symm
/-- Reducing idempotent powers $X_v^2 = X_v$ in `CommRingCat.Booleanization` identifies
`φ.substPolyDual` with `φ.pbnfPolyDual`. -/
theorem booleanization_mk_substPolyDual (φ : Stmt V) :
    CommRingCat.Booleanization.mk (MvPolynomial V (ZMod 2)) φ.substPolyDual =
      CommRingCat.Booleanization.mk (MvPolynomial V (ZMod 2)) φ.pbnfPolyDual :=
  (booleanization_mk_multilinearReduce φ.substPolyDual).symm
/-- Unary substitution homomorphism law in `CommRingCat.Booleanization`. -/
theorem booleanization_mk_pbnfPolyNormal_unary (op : Bool → Bool) (φ : Stmt V) :
    CommRingCat.Booleanization.mk (MvPolynomial V (ZMod 2)) (unary op φ).pbnfPolyNormal =
      MvPolynomial.aeval
        ![CommRingCat.Booleanization.mk (MvPolynomial V (ZMod 2)) φ.pbnfPolyNormal]
        (littleNormalFamily op) := by
  rw [← booleanization_mk_substPolyNormal, substPolyNormal_unary, booleanization_mk_aeval]
  have hg : (fun i : Fin 1 ↦
      CommRingCat.Booleanization.mk (MvPolynomial V (ZMod 2)) (![φ.substPolyNormal] i)) =
      ![CommRingCat.Booleanization.mk (MvPolynomial V (ZMod 2)) φ.pbnfPolyNormal] := by
    ext i; rw [Subsingleton.elim i 0]; exact booleanization_mk_substPolyNormal φ
  rw [hg]
/-- Binary substitution homomorphism law $g(S \star T) = g(\star)(g(S), g(T))$ in
`CommRingCat.Booleanization`. -/
theorem booleanization_mk_pbnfPolyNormal_binary (op : Bool → Bool → Bool) (φ ψ : Stmt V) :
    CommRingCat.Booleanization.mk (MvPolynomial V (ZMod 2)) (binary op φ ψ).pbnfPolyNormal =
      MvPolynomial.aeval
        ![CommRingCat.Booleanization.mk (MvPolynomial V (ZMod 2)) φ.pbnfPolyNormal,
          CommRingCat.Booleanization.mk (MvPolynomial V (ZMod 2)) ψ.pbnfPolyNormal]
        (pbnfNormal op) := by
  rw [← booleanization_mk_substPolyNormal, substPolyNormal_binary, booleanization_mk_aeval]
  have hg : (fun i : Fin 2 ↦
      CommRingCat.Booleanization.mk (MvPolynomial V (ZMod 2))
        (![φ.substPolyNormal, ψ.substPolyNormal] i)) =
      ![CommRingCat.Booleanization.mk (MvPolynomial V (ZMod 2)) φ.pbnfPolyNormal,
        CommRingCat.Booleanization.mk (MvPolynomial V (ZMod 2)) ψ.pbnfPolyNormal] :=
    funext (Fin.forall_fin_two.mpr
      ⟨booleanization_mk_substPolyNormal φ, booleanization_mk_substPolyNormal ψ⟩)
  rw [hg]

/-- PBNF Canonicity Theorem (Normal family): two statement forms are logically equivalent iff their
`pbnfPolyNormal` polynomials are equal. -/
theorem logEquiv_iff_pbnfPolyNormal_eq (φ ψ : Stmt V) :
    φ.LogEquiv ψ ↔ φ.pbnfPolyNormal = ψ.pbnfPolyNormal := by
  refine ⟨fun h ↦ BooleanFunction.eq_of_isMultilinearPoly_of_eval_eq
    φ.isMultilinearPoly_pbnfPolyNormal ψ.isMultilinearPoly_pbnfPolyNormal fun x ↦ ?_,
    fun h val ↦ ?_⟩
  · rw [eval_pbnfPolyNormal, eval_pbnfPolyNormal, evalZMod2_def, evalZMod2_def, h]
  · have hx := congrArg (MvPolynomial.eval (BooleanFunction.boolFunEquivZMod2 V val)) h
    rw [eval_pbnfPolyNormal, eval_pbnfPolyNormal, evalZMod2_boolFunEquivZMod2,
      evalZMod2_boolFunEquivZMod2] at hx
    exact BooleanFunction.boolEquivZMod2.injective hx
/-- PBNF Canonicity Theorem (Pullback Complement family):
`φ.LogEquiv ψ ↔ φ.pbnfPolyDual = ψ.pbnfPolyDual`. -/
theorem logEquiv_iff_pbnfPolyDual_eq (φ ψ : Stmt V) :
    φ.LogEquiv ψ ↔ φ.pbnfPolyDual = ψ.pbnfPolyDual := by
  refine ⟨fun h ↦ BooleanFunction.eq_of_isMultilinearPoly_of_eval_eq
    φ.isMultilinearPoly_pbnfPolyDual ψ.isMultilinearPoly_pbnfPolyDual fun x ↦ ?_,
    fun h val ↦ ?_⟩
  · rw [eval_pbnfPolyDual, eval_pbnfPolyDual, evalZMod2Dual_def, evalZMod2Dual_def, h]
  · have hx := congrArg (MvPolynomial.eval (BooleanFunction.boolFunEquivZMod2Dual V val)) h
    rw [eval_pbnfPolyDual, eval_pbnfPolyDual, evalZMod2Dual_boolFunEquivZMod2Dual,
      evalZMod2Dual_boolFunEquivZMod2Dual] at hx
    exact BooleanFunction.boolEquivZMod2Dual.injective hx

private lemma pbnfPolyNormal_eq_C_iff (φ : Stmt V) (b : Bool) :
    (∀ val : V → Bool, φ.eval val = b) ↔
      φ.pbnfPolyNormal = MvPolynomial.C (BooleanFunction.boolEquivZMod2 b) := by
  refine ⟨fun h ↦ BooleanFunction.eq_of_isMultilinearPoly_of_eval_eq
    φ.isMultilinearPoly_pbnfPolyNormal (isMultilinearPoly_C _) fun x ↦ ?_, fun h val ↦ ?_⟩
  · rw [eval_pbnfPolyNormal, MvPolynomial.eval_C, evalZMod2_def, h]
  · have hx := congrArg (MvPolynomial.eval (BooleanFunction.boolFunEquivZMod2 V val)) h
    rw [eval_pbnfPolyNormal, MvPolynomial.eval_C, evalZMod2_boolFunEquivZMod2] at hx
    exact BooleanFunction.boolEquivZMod2.injective hx
private lemma pbnfPolyDual_eq_C_iff (φ : Stmt V) (b : Bool) :
    (∀ val : V → Bool, φ.eval val = b) ↔
      φ.pbnfPolyDual = MvPolynomial.C (BooleanFunction.boolEquivZMod2Dual b) := by
  refine ⟨fun h ↦ BooleanFunction.eq_of_isMultilinearPoly_of_eval_eq
    φ.isMultilinearPoly_pbnfPolyDual (isMultilinearPoly_C _) fun x ↦ ?_, fun h val ↦ ?_⟩
  · rw [eval_pbnfPolyDual, MvPolynomial.eval_C, evalZMod2Dual_def, h]
  · have hx := congrArg (MvPolynomial.eval (BooleanFunction.boolFunEquivZMod2Dual V val)) h
    rw [eval_pbnfPolyDual, MvPolynomial.eval_C, evalZMod2Dual_boolFunEquivZMod2Dual] at hx
    exact BooleanFunction.boolEquivZMod2Dual.injective hx

/-- A statement form is a tautology iff its Normal-family PBNF polynomial equals `1`. -/
theorem isTautology_iff_pbnfPolyNormal_eq_one (φ : Stmt V) :
    φ.IsTautology ↔ φ.pbnfPolyNormal = 1 := by simpa using pbnfPolyNormal_eq_C_iff φ true
/-- A statement form is a tautology iff its Pullback-Complement-family PBNF equals `0`. -/
theorem isTautology_iff_pbnfPolyDual_eq_zero (φ : Stmt V) :
    φ.IsTautology ↔ φ.pbnfPolyDual = 0 := by simpa using pbnfPolyDual_eq_C_iff φ true
/-- A statement form is a contradiction iff its Normal-family PBNF polynomial equals `0`. -/
theorem isContradiction_iff_pbnfPolyNormal_eq_zero (φ : Stmt V) :
    φ.IsContradiction ↔ φ.pbnfPolyNormal = 0 := by simpa using pbnfPolyNormal_eq_C_iff φ false
/-- A statement form is a contradiction iff its Pullback-Complement-family PBNF equals `1`. -/
theorem isContradiction_iff_pbnfPolyDual_eq_one (φ : Stmt V) :
    φ.IsContradiction ↔ φ.pbnfPolyDual = 1 := by simpa using pbnfPolyDual_eq_C_iff φ false
/-- Normal-family PBNF polynomial of an atomic propositional letter `var i`. -/
@[simp, grind =] theorem pbnfPolyNormal_var (i : V) :
    (var i).pbnfPolyNormal = MvPolynomial.X i :=
  BooleanFunction.eq_of_isMultilinearPoly_of_eval_eq (var i).isMultilinearPoly_pbnfPolyNormal
    (isMultilinearPoly_X i) fun x ↦ by simp
/-- Normal-family PBNF polynomial of the negated propositional letter `(var i).sNot`. -/
@[simp, grind =] theorem pbnfPolyNormal_sNot_var (i : V) :
    (var i).sNot.pbnfPolyNormal = MvPolynomial.X i + 1 :=
  BooleanFunction.eq_of_isMultilinearPoly_of_eval_eq (var i).sNot.isMultilinearPoly_pbnfPolyNormal
    (isMultilinearPoly_add (isMultilinearPoly_X i) isMultilinearPoly_one) fun x ↦ by
      rw [eval_pbnfPolyNormal, ← eval_substPolyNormal]; simp
/-- Law of excluded middle in Normal-family PBNF: `p ∨ ¬p` reduces to `1`. -/
@[simp, grind =] theorem pbnfPolyNormal_excluded_middle (i : V) :
    ((var i).sOr (var i).sNot).pbnfPolyNormal = 1 := by
  rw [← isTautology_iff_pbnfPolyNormal_eq_one, isTautology_iff]
  intro val; simp only [eval_sOr, eval_sNot, eval_var]; cases val i <;> rfl
/-- Law of excluded middle in Pullback-Complement-family PBNF (`0 = True`): `p ∨ ¬p` reduces to
`0` via `p(p + 1) = 0`. -/
@[simp, grind =] theorem pbnfPolyDual_excluded_middle (i : V) :
    ((var i).sOr (var i).sNot).pbnfPolyDual = 0 := by
  rw [← isTautology_iff_pbnfPolyDual_eq_zero, isTautology_iff]
  intro val; simp only [eval_sOr, eval_sNot, eval_var]; cases val i <;> rfl
/-- Law of non-contradiction in Normal-family PBNF: `p ∧ ¬p` reduces to `0`. -/
@[simp, grind =] theorem pbnfPolyNormal_contradiction (i : V) :
    ((var i).sAnd (var i).sNot).pbnfPolyNormal = 0 := by
  rw [← isContradiction_iff_pbnfPolyNormal_eq_zero, isContradiction_iff]
  intro val; simp only [eval_sAnd, eval_sNot, eval_var]; cases val i <;> rfl
/-- Law of non-contradiction in Pullback-Complement-family PBNF: `p ∧ ¬p` reduces to `1`. -/
@[simp, grind =] theorem pbnfPolyDual_contradiction (i : V) :
    ((var i).sAnd (var i).sNot).pbnfPolyDual = 1 := by
  rw [← isContradiction_iff_pbnfPolyDual_eq_one, isContradiction_iff]
  intro val; simp only [eval_sAnd, eval_sNot, eval_var]; cases val i <;> rfl
/-- Diagonal Sheffer stroke in Normal-family PBNF: `(p ↑ p)` reduces to `X i + 1` via `p^2 = p`. -/
@[simp, grind =] theorem pbnfPolyNormal_sNand_self (i : V) :
    ((var i).sNand (var i)).pbnfPolyNormal = MvPolynomial.X i + 1 :=
  BooleanFunction.eq_of_isMultilinearPoly_of_eval_eq
    ((var i).sNand (var i)).isMultilinearPoly_pbnfPolyNormal
    (isMultilinearPoly_add (isMultilinearPoly_X i) isMultilinearPoly_one) fun x ↦ by
      rw [eval_pbnfPolyNormal, ← eval_substPolyNormal]; simp [BooleanRing.mul_self]
/-- Algebraic decidability of `(p ↑ p) ≡ ¬p` in PBNF: both compile to `X i + 1`. -/
theorem pbnfPolyNormal_sNand_self_eq_sNot (i : V) :
    ((var i).sNand (var i)).pbnfPolyNormal = (var i).sNot.pbnfPolyNormal := by
  rw [pbnfPolyNormal_sNand_self, pbnfPolyNormal_sNot_var]
/-- Logical equivalence of `(p ↑ p)` and `¬p` over any variable type `V`. -/
theorem logEquiv_sNand_self_sNot (i : V) :
    ((var i).sNand (var i)).LogEquiv (var i).sNot := by
  intro val; simp only [eval_sNand, eval_sNot, eval_var, Bool.and_self]

section FiniteANFBridge

variable [Fintype V] [DecidableEq V]

/-- Over a finite variable type `V` with decidable equality, `φ.pbnfPolyNormal` coincides with the
Zhegalkin / Algebraic Normal Form polynomial `BooleanFunction.anfPoly φ.evalZMod2`. -/
theorem pbnfPolyNormal_eq_anfPoly (φ : Stmt V) :
    φ.pbnfPolyNormal = BooleanFunction.anfPoly φ.evalZMod2 :=
  BooleanFunction.eq_of_isMultilinearPoly_of_eval_eq φ.isMultilinearPoly_pbnfPolyNormal
    (BooleanFunction.isMultilinearPoly_anfPoly φ.evalZMod2) fun x ↦
      (eval_pbnfPolyNormal φ x).trans (BooleanFunction.eval_anfPoly φ.evalZMod2 x).symm
/-- Over a finite variable type `V` with decidable equality, `φ.pbnfPolyDual` coincides with the
Zhegalkin / Algebraic Normal Form polynomial `BooleanFunction.anfPoly φ.evalZMod2Dual`. -/
theorem pbnfPolyDual_eq_anfPoly (φ : Stmt V) :
    φ.pbnfPolyDual = BooleanFunction.anfPoly φ.evalZMod2Dual :=
  BooleanFunction.eq_of_isMultilinearPoly_of_eval_eq φ.isMultilinearPoly_pbnfPolyDual
    (BooleanFunction.isMultilinearPoly_anfPoly φ.evalZMod2Dual) fun x ↦
      (eval_pbnfPolyDual φ x).trans (BooleanFunction.eval_anfPoly φ.evalZMod2Dual x).symm

end FiniteANFBridge

end CanonicalPBNF

/-! ### Two-Variable Fiber Pullback (`Fin 2`) -/

section TwoVarFiber

/-- Fiber pullback $g^{-1}_{(p, q, 1)}(\varphi)$ sending any `φ : Stmt (Fin 2)` to the unique
binary Boolean operator computing `φ`. -/
noncomputable def toBinaryOp (φ : Stmt (Fin 2)) : Bool → Bool → Bool :=
  pbnfFiber isCompatible_p_q 1 ⟨φ.pbnfPolyNormal, φ.isMultilinearPoly_pbnfPolyNormal⟩
lemma toBinaryOp_def (φ : Stmt (Fin 2)) :
    φ.toBinaryOp =
      pbnfFiber isCompatible_p_q 1 ⟨φ.pbnfPolyNormal, φ.isMultilinearPoly_pbnfPolyNormal⟩ := rfl

/-- Applying `φ.toBinaryOp` to `(a, b)` evaluates `φ` at `![a, b]`. -/
@[simp, grind =] theorem toBinaryOp_apply (φ : Stmt (Fin 2)) (a b : Bool) :
    φ.toBinaryOp a b = φ.eval ![a, b] := by
  have hpoly : pbnfNormal φ.toBinaryOp = φ.pbnfPolyNormal := by
    rw [pbnfNormal_def, pbnfNormalEquiv_def, toBinaryOp_def]
    exact congrArg Subtype.val (pbnfFamilyEquiv_pbnfFiber isCompatible_p_q 1 _)
  set k : Fin 4 := binaryInput.symm (a, b)
  have hev := eval_pbnfFamilyEquiv isCompatible_p_q 1 φ.toBinaryOp k
  rw [← pbnfNormalEquiv_def, ← pbnfNormal_def, hpoly, eval_pbnfPolyNormal,
    binaryOpNumberString_apply, binaryInput.apply_symm_apply,
    show (1 + 1 : ZMod 2) = 0 by decide, add_zero] at hev
  have hinput : (BooleanFunction.boolFunEquivZMod2 (Fin 2)).symm
      ![selectorP 0 k, selectorQ 0 k] = ![a, b] :=
    funext (Fin.forall_fin_two.mpr ⟨by cases a <;> cases b <;> decide,
      by cases a <;> cases b <;> decide⟩)
  rw [evalZMod2_def, hinput] at hev
  exact BooleanFunction.boolEquivZMod2.injective hev.symm

/-- Uniqueness of the two-variable fiber pullback: `op` computes `φ` on `Fin 2` iff
`op = φ.toBinaryOp`. -/
theorem eq_toBinaryOp_iff (φ : Stmt (Fin 2)) (op : Bool → Bool → Bool) :
    (∀ a b : Bool, op a b = φ.eval ![a, b]) ↔ op = φ.toBinaryOp :=
  ⟨fun h ↦ funext fun a ↦ funext fun b ↦ by rw [h a b, toBinaryOp_apply],
    fun h a b ↦ by rw [h, toBinaryOp_apply]⟩

/-- Pulling back `(p ⇒ q) ∧ (q ⇒ p)` via `g⁻¹_{(p, q, 1)}` recovers `opIff`. -/
theorem toBinaryOp_sImp_sAnd_sImp :
    (((var 0 : Stmt (Fin 2)).sImp (var 1)).sAnd ((var 1).sImp (var 0))).toBinaryOp = opIff := by
  ext a b; rw [toBinaryOp_apply]; cases a <;> cases b <;> rfl

/-- Section 5, Remark 5.4: pulling back `p ∧ ¬p` via `g⁻¹_{(p, q, 1)}` collides with the trivial
operator `opZero` (`ι₀`). -/
theorem toBinaryOp_contradiction_eq_opZero :
    ((var 0 : Stmt (Fin 2)).sAnd (var 0).sNot).toBinaryOp = opZero := by
  ext a b; rw [toBinaryOp_apply]; cases a <;> rfl

/-- Section 5, Remark 5.4: pulling back `p ∨ ¬p` via `g⁻¹_{(p, q, 1)}` collides with the trivial
operator `opOne` (`ι₁`). -/
theorem toBinaryOp_excluded_middle_eq_opOne :
    ((var 0 : Stmt (Fin 2)).sOr (var 0).sNot).toBinaryOp = opOne := by
  ext a b; rw [toBinaryOp_apply]; cases a <;> rfl

end TwoVarFiber

end SubstitutionAndCanonicity

end Stmt

/-! ### Three-Variable Multilinear Cardinality Obstruction (`256 > 16`) -/

section MultilinearCardinality

/-- Canonical bijection between multilinear polynomials in `MvPolynomial σ (ZMod 2)` over a finite
variable type `σ` and truth functions `(σ → ZMod 2) → ZMod 2`, inverse to
`BooleanFunction.anfPoly`. -/
noncomputable def multilinearPolyEquivFun (σ : Type*) [Fintype σ] :
    { P : MvPolynomial σ (ZMod 2) // BooleanFunction.IsMultilinearPoly P } ≃
      ((σ → ZMod 2) → ZMod 2) where
  toFun P x := MvPolynomial.eval x P.1
  invFun g :=
    ⟨@BooleanFunction.anfPoly σ _ (Classical.decEq σ) g,
      @BooleanFunction.isMultilinearPoly_anfPoly σ _ (Classical.decEq σ) g⟩
  left_inv P := Subtype.ext (@BooleanFunction.anfPoly_eval_eq_self σ _ (Classical.decEq σ) P.1 P.2)
  right_inv g := funext (@BooleanFunction.eval_anfPoly σ _ (Classical.decEq σ) g)
lemma multilinearPolyEquivFun_def (σ : Type*) [Fintype σ]
    (P : { P : MvPolynomial σ (ZMod 2) // BooleanFunction.IsMultilinearPoly P })
    (x : σ → ZMod 2) : multilinearPolyEquivFun σ P x = MvPolynomial.eval x P.1 := rfl
@[simp, grind =] lemma multilinearPolyEquivFun_apply (σ : Type*) [Fintype σ]
    (P : { P : MvPolynomial σ (ZMod 2) // BooleanFunction.IsMultilinearPoly P })
    (x : σ → ZMod 2) : multilinearPolyEquivFun σ P x = MvPolynomial.eval x P.1 := rfl

/-- Scoped `Fintype` instance on `{ P : MvPolynomial σ (ZMod 2) // IsMultilinearPoly P }` over a
finite variable type `σ`. -/
noncomputable scoped instance instFintypeMultilinearPolySubtype {σ : Type*} [Fintype σ] :
    Fintype { P : MvPolynomial σ (ZMod 2) // BooleanFunction.IsMultilinearPoly P } := by
  classical exact Fintype.ofEquiv ((σ → ZMod 2) → ZMod 2) (multilinearPolyEquivFun σ).symm

/-- Multilinear polynomials over `ZMod 2` in a finite variable type `σ` have cardinality
$2^{2^{|\sigma|}}$. -/
theorem card_multilinearPoly (σ : Type*) [Fintype σ] :
    Fintype.card { P : MvPolynomial σ (ZMod 2) // BooleanFunction.IsMultilinearPoly P } =
      2 ^ (2 ^ Fintype.card σ) := by
  classical
  rw [Fintype.card_congr (multilinearPolyEquivFun σ), Fintype.card_fun, Fintype.card_fun,
    ZMod.card]
/-- Over three propositional variables (`Fin 3`), there are `256` multilinear PBNF polynomials. -/
theorem card_multilinearPoly_fin3 :
    Fintype.card { P : MvPolynomial (Fin 3) (ZMod 2) // BooleanFunction.IsMultilinearPoly P } =
      256 := by rw [card_multilinearPoly (Fin 3), Fintype.card_fin]; norm_num
/-- Three-variable fiber obstruction: because `256 ≠ 16`, there is no bijection between 3-variable
multilinear PBNF polynomials and `Bool → Bool → Bool`. -/
theorem not_nonempty_equiv_multilinearPoly_fin3_binaryOp :
    ¬ Nonempty ({ P : MvPolynomial (Fin 3) (ZMod 2) // BooleanFunction.IsMultilinearPoly P } ≃
      (Bool → Bool → Bool)) := by
  rintro ⟨e⟩
  have h := Fintype.card_congr e; rw [card_multilinearPoly_fin3, card_binaryBoolOp] at h; omega

end MultilinearCardinality

/-! ### Part 4: Algebraic Laws, Converse Idempotence, and Three-Variable Non-Equivalences -/

section AlgebraicLaws

private lemma isMultilinearPoly_X_mul_X {i j : Fin 3} (hij : i ≠ j) :
    BooleanFunction.IsMultilinearPoly
      (MvPolynomial.X i * MvPolynomial.X j : MvPolynomial (Fin 3) (ZMod 2)) := by
  simpa [Finset.prod_pair hij] using Stmt.isMultilinearPoly_prod_X ({i, j} : Finset (Fin 3))

private lemma isMultilinearPoly_mul_fin3_012 :
    BooleanFunction.IsMultilinearPoly
      (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial (Fin 3) (ZMod 2)) := by
  simpa [Fin.prod_univ_three] using Stmt.isMultilinearPoly_prod_X (Finset.univ : Finset (Fin 3))

private noncomputable def cubicPoly (a₀₁₂ a₀₁ a₀₂ a₁₂ a₀ a₁ a₂ a : ZMod 2) :
    MvPolynomial (Fin 3) (ZMod 2) :=
  MvPolynomial.C a₀₁₂ * (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) +
    MvPolynomial.C a₀₁ * (MvPolynomial.X 0 * MvPolynomial.X 1) +
    MvPolynomial.C a₀₂ * (MvPolynomial.X 0 * MvPolynomial.X 2) +
    MvPolynomial.C a₁₂ * (MvPolynomial.X 1 * MvPolynomial.X 2) +
    MvPolynomial.C a₀ * MvPolynomial.X 0 + MvPolynomial.C a₁ * MvPolynomial.X 1 +
    MvPolynomial.C a₂ * MvPolynomial.X 2 + MvPolynomial.C a

private lemma isMultilinearPoly_cubicPoly (a₀₁₂ a₀₁ a₀₂ a₁₂ a₀ a₁ a₂ a : ZMod 2) :
    BooleanFunction.IsMultilinearPoly (cubicPoly a₀₁₂ a₀₁ a₀₂ a₁₂ a₀ a₁ a₂ a) :=
  isMultilinearPoly_add (isMultilinearPoly_add (isMultilinearPoly_add (isMultilinearPoly_add
    (isMultilinearPoly_add (isMultilinearPoly_add (isMultilinearPoly_add
      (isMultilinearPoly_C_mul a₀₁₂ isMultilinearPoly_mul_fin3_012)
      (isMultilinearPoly_C_mul a₀₁ (isMultilinearPoly_X_mul_X (by decide))))
      (isMultilinearPoly_C_mul a₀₂ (isMultilinearPoly_X_mul_X (by decide))))
      (isMultilinearPoly_C_mul a₁₂ (isMultilinearPoly_X_mul_X (by decide))))
    (isMultilinearPoly_C_mul a₀ (isMultilinearPoly_X 0)))
    (isMultilinearPoly_C_mul a₁ (isMultilinearPoly_X 1)))
    (isMultilinearPoly_C_mul a₂ (isMultilinearPoly_X 2))) (isMultilinearPoly_C a)

private lemma pbnfPolyNormal_fin2_eq (a₁ a₂ a₃ a₄ : ZMod 2) {φ : Stmt (Fin 2)}
    {Q : MvPolynomial (Fin 2) (ZMod 2)} (hQ : Q = quadPoly a₁ a₂ a₃ a₄)
    (hval : ∀ b₀ b₁ : Bool,
      BooleanFunction.boolEquivZMod2 (φ.eval ![b₀, b₁]) =
        a₁ * BooleanFunction.boolEquivZMod2 b₀ * BooleanFunction.boolEquivZMod2 b₁ +
          a₂ * BooleanFunction.boolEquivZMod2 b₀ + a₃ * BooleanFunction.boolEquivZMod2 b₁ + a₄) :
    φ.pbnfPolyNormal = Q := by
  subst hQ
  refine BooleanFunction.eq_of_isMultilinearPoly_of_eval_eq
    φ.isMultilinearPoly_pbnfPolyNormal (isMultilinearPoly_quadPoly a₁ a₂ a₃ a₄) fun x ↦ ?_
  rw [Stmt.eval_pbnfPolyNormal, Stmt.evalZMod2_def, quadPoly_def]
  set v := (BooleanFunction.boolFunEquivZMod2 (Fin 2)).symm x
  have hv : ![v 0, v 1] = v := funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  have hx : ∀ i : Fin 2, x i = BooleanFunction.boolEquivZMod2 (v i) := fun i ↦ by
    simpa [v] using congr_fun
      (Equiv.apply_symm_apply (BooleanFunction.boolFunEquivZMod2 (Fin 2)) x).symm i
  rw [← hv, hval (v 0) (v 1)]; simp [hx 0, hx 1]

private lemma pbnfPolyNormal_fin3_eq (a₀₁₂ a₀₁ a₀₂ a₁₂ a₀ a₁ a₂ a : ZMod 2) {φ : Stmt (Fin 3)}
    {Q : MvPolynomial (Fin 3) (ZMod 2)} (hQ : Q = cubicPoly a₀₁₂ a₀₁ a₀₂ a₁₂ a₀ a₁ a₂ a)
    (hval : ∀ b₀ b₁ b₂ : Bool,
      BooleanFunction.boolEquivZMod2 (φ.eval ![b₀, b₁, b₂]) =
        a₀₁₂ * BooleanFunction.boolEquivZMod2 b₀ * BooleanFunction.boolEquivZMod2 b₁ *
            BooleanFunction.boolEquivZMod2 b₂ +
          a₀₁ * BooleanFunction.boolEquivZMod2 b₀ * BooleanFunction.boolEquivZMod2 b₁ +
          a₀₂ * BooleanFunction.boolEquivZMod2 b₀ * BooleanFunction.boolEquivZMod2 b₂ +
          a₁₂ * BooleanFunction.boolEquivZMod2 b₁ * BooleanFunction.boolEquivZMod2 b₂ +
          a₀ * BooleanFunction.boolEquivZMod2 b₀ + a₁ * BooleanFunction.boolEquivZMod2 b₁ +
          a₂ * BooleanFunction.boolEquivZMod2 b₂ + a) :
    φ.pbnfPolyNormal = Q := by
  subst hQ
  refine BooleanFunction.eq_of_isMultilinearPoly_of_eval_eq φ.isMultilinearPoly_pbnfPolyNormal
    (isMultilinearPoly_cubicPoly a₀₁₂ a₀₁ a₀₂ a₁₂ a₀ a₁ a₂ a) fun x ↦ ?_
  rw [Stmt.eval_pbnfPolyNormal, Stmt.evalZMod2_def, cubicPoly]
  set v := (BooleanFunction.boolFunEquivZMod2 (Fin 3)).symm x
  have hv : ![v 0, v 1, v 2] = v := by ext i; fin_cases i <;> rfl
  have hx : ∀ i : Fin 3, x i = BooleanFunction.boolEquivZMod2 (v i) := fun i ↦ by
    simpa [v] using congr_fun
      (Equiv.apply_symm_apply (BooleanFunction.boolFunEquivZMod2 (Fin 3)) x).symm i
  rw [← hv, hval (v 0) (v 1) (v 2)]; simp [hx 0, hx 1, hx 2, mul_assoc]

namespace Stmt

/-- Normal-family PBNF of `((var 0).sImp (var 1)).sAnd ((var 1).sImp (var 0))` equals
`X 0 + X 1 + 1`. -/
theorem pbnfPolyNormal_sImp_sAnd_sImp :
    (((var 0 : Stmt (Fin 2)).sImp (var 1)).sAnd ((var 1).sImp (var 0))).pbnfPolyNormal =
      MvPolynomial.X 0 + MvPolynomial.X 1 + 1 :=
  pbnfPolyNormal_fin2_eq 0 1 1 1 (by rw [quadPoly_def]; simp) (by decide)
/-- Normal-family PBNF of `((p ∧ q) ∨ r)` on `Fin 3`: `X 0 * X 1 * X 2 + X 0 * X 1 + X 2`. -/
theorem pbnfPolyNormal_sAnd_sOr_fin3 :
    (((var 0 : Stmt (Fin 3)).sAnd (var 1)).sOr (var 2)).pbnfPolyNormal =
      MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 +
        MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 2 :=
  pbnfPolyNormal_fin3_eq 1 1 0 0 0 0 1 0 (by simp [cubicPoly]) (by decide)
/-- Normal-family PBNF of `p ∧ (q ∨ r)` on `Fin 3`:
`X 0 * X 1 * X 2 + X 0 * X 1 + X 0 * X 2`. -/
theorem pbnfPolyNormal_sAnd_sOr_right_fin3 :
    ((var 0 : Stmt (Fin 3)).sAnd ((var 1).sOr (var 2))).pbnfPolyNormal =
      MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 +
        MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 2 :=
  pbnfPolyNormal_fin3_eq 1 1 1 0 0 0 0 0 (by simp [cubicPoly]) (by decide)
/-- Non-associativity between `∧` and `∨`: `(p ∧ q) ∨ r` is not logically equivalent to
`p ∧ (q ∨ r)`. -/
theorem not_logEquiv_sAnd_sOr_fin3 :
    ¬ (((var 0 : Stmt (Fin 3)).sAnd (var 1)).sOr (var 2)).LogEquiv
        ((var 0).sAnd ((var 1).sOr (var 2))) := by
  rw [logEquiv_iff_pbnfPolyNormal_eq, pbnfPolyNormal_sAnd_sOr_fin3,
    pbnfPolyNormal_sAnd_sOr_right_fin3]
  intro h; have hev := congrArg (MvPolynomial.eval ![0, 0, 1]) h; simp at hev
/-- Pointwise agreement locus of `(p ∧ q) ∨ r` and `p ∧ (q ∨ r)` in `ZMod 2`: `x 2 = x 0 * x 2`. -/
theorem evalZMod2_sAnd_sOr_eq_iff (x : Fin 3 → ZMod 2) :
    (((var 0 : Stmt (Fin 3)).sAnd (var 1)).sOr (var 2)).evalZMod2 x =
        ((var 0).sAnd ((var 1).sOr (var 2))).evalZMod2 x ↔ x 2 = x 0 * x 2 := by
  rw [← eval_pbnfPolyNormal, ← eval_pbnfPolyNormal, pbnfPolyNormal_sAnd_sOr_fin3,
    pbnfPolyNormal_sAnd_sOr_right_fin3]
  simp only [map_add, map_mul, MvPolynomial.eval_X, add_right_inj]
/-- Spin-off equivalence from `r = pr`: `(p ∧ q) ∨ (p ∧ r) ≡ p ∧ (q ∨ (p ∧ r))`. -/
theorem logEquiv_sAnd_sOr_spinoff {V : Type*} (p q r : V) :
    (((var p).sAnd (var q)).sOr ((var p).sAnd (var r))).LogEquiv
      ((var p).sAnd ((var q).sOr ((var p).sAnd (var r)))) := by
  intro val; simp only [eval_sOr, eval_sAnd, eval_var]
  cases val p <;> cases val q <;> cases val r <;> rfl
/-- Two-letter specialization `r := q`: `(p ∧ q) ∨ (p ∧ q) ≡ p ∧ (q ∨ (p ∧ q))`. -/
theorem logEquiv_sAnd_sOr_spinoff_self {V : Type*} (p q : V) :
    (((var p).sAnd (var q)).sOr ((var p).sAnd (var q))).LogEquiv
      ((var p).sAnd ((var q).sOr ((var p).sAnd (var q)))) :=
  logEquiv_sAnd_sOr_spinoff p q q
/-- Distributivity of conjunction over disjunction: `p ∧ (q ∨ r) ≡ (p ∧ q) ∨ (p ∧ r)`. -/
theorem logEquiv_sAnd_sOr_distrib {V : Type*} (p q r : V) :
    ((var p).sAnd ((var q).sOr (var r))).LogEquiv
      (((var p).sAnd (var q)).sOr ((var p).sAnd (var r))) := by
  intro val; simp only [eval_sAnd, eval_sOr, eval_var]
  cases val p <;> cases val q <;> cases val r <;> rfl
/-- Normal-family PBNF of `(p ∧ q) ∨ (p ∧ r)` on `Fin 3`, matching `p ∧ (q ∨ r)`. -/
theorem pbnfPolyNormal_sAnd_sOr_distrib_rhs_fin3 :
    (((var 0 : Stmt (Fin 3)).sAnd (var 1)).sOr ((var 0).sAnd (var 2))).pbnfPolyNormal =
      MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 +
        MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 2 :=
  pbnfPolyNormal_fin3_eq 1 1 1 0 0 0 0 0 (by simp [cubicPoly]) (by decide)
/-- Literal and subformula connective counts of the distributivity biconditional on `Fin 3`:
`3` distinct propositional letters and `2 + 3 = 5` connectives across its two sides. -/
theorem literalCount_and_connective_sum_distrib_fin3 :
    ((((var 0 : Stmt (Fin 3)).sAnd ((var 1).sOr (var 2))).sIff
        (((var 0).sAnd (var 1)).sOr ((var 0).sAnd (var 2))))).literalCount = 3 ∧
      ((var 0 : Stmt (Fin 3)).sAnd ((var 1).sOr (var 2))).connectiveCount +
        (((var 0 : Stmt (Fin 3)).sAnd (var 1)).sOr ((var 0).sAnd (var 2))).connectiveCount = 5 :=
  ⟨by simp only [literalCount_def, sIff_def, sAnd_def, sOr_def, vars_binary, vars_var]; decide,
    rfl⟩
/-- A conditional does not entail its converse: `((p ⇒ q) ⇒ (q ⇒ p))` is not a tautology. -/
theorem not_isTautology_sImp_converse :
    ¬ (((var 0 : Stmt (Fin 2)).sImp (var 1)).sImp ((var 1).sImp (var 0))).IsTautology := by
  intro h; have hval := h ![false, true]; simp at hval
/-- Normal-family PBNF of `((p ⇒ q) ⇒ (q ⇒ p))`: reduces to `(X 0 + 1) * X 1 + 1`. -/
theorem pbnfPolyNormal_sImp_converse :
    (((var 0 : Stmt (Fin 2)).sImp (var 1)).sImp ((var 1).sImp (var 0))).pbnfPolyNormal =
      (MvPolynomial.X 0 + 1) * MvPolynomial.X 1 + 1 :=
  pbnfPolyNormal_fin2_eq 1 0 1 1 (by rw [quadPoly_def]; simp; ring) (by decide)
/-- Normal-family PBNF of `((p ⇒ q) ⇒ (q ⇒ p))` equals that of `q ⇒ p`. -/
theorem pbnfPolyNormal_sImp_converse_eq :
    (((var 0 : Stmt (Fin 2)).sImp (var 1)).sImp ((var 1).sImp (var 0))).pbnfPolyNormal =
      ((var 1).sImp (var 0)).pbnfPolyNormal := by
  rw [pbnfPolyNormal_sImp_converse]
  exact (pbnfPolyNormal_fin2_eq 1 0 1 1 (by rw [quadPoly_def]; simp; ring) (by decide)).symm
/-- Logical equivalence `((p ⇒ q) ⇒ (q ⇒ p)) ≡ (q ⇒ p)` over any variable type `V`. -/
theorem logEquiv_sImp_converse {V : Type*} (p q : V) :
    (((var p).sImp (var q)).sImp ((var q).sImp (var p))).LogEquiv ((var q).sImp (var p)) := by
  intro val; simp only [eval_sImp, eval_var]; cases val p <;> cases val q <;> rfl
/-- Entailment `((p ⇒ q) ⇒ (q ⇒ p)) ⊢ (q ⇒ p)` over any variable type `V`. -/
theorem entails_sImp_converse {V : Type*} (p q : V) :
    (((var p).sImp (var q)).sImp ((var q).sImp (var p))).Entails ((var q).sImp (var p)) :=
  fun val h ↦ (logEquiv_sImp_converse p q val).symm.trans h
/-- Symmetric converse-conditional PBNF identity: `((q ⇒ p) ⇒ (p ⇒ q))` has Normal-family PBNF
`X 0 * (X 1 + 1) + 1`, equal to that of `p ⇒ q`. -/
theorem pbnfPolyNormal_converse_sImp :
    (((var 1 : Stmt (Fin 2)).sImp (var 0)).sImp ((var 0).sImp (var 1))).pbnfPolyNormal =
      MvPolynomial.X 0 * (MvPolynomial.X 1 + 1) + 1 :=
  pbnfPolyNormal_fin2_eq 1 1 0 1 (by rw [quadPoly_def]; simp; ring) (by decide)
/-- Normal-family PBNF of `((q ⇒ p) ⇒ (p ⇒ q))` equals that of `p ⇒ q`. -/
theorem pbnfPolyNormal_converse_sImp_eq :
    (((var 1 : Stmt (Fin 2)).sImp (var 0)).sImp ((var 0).sImp (var 1))).pbnfPolyNormal =
      ((var 0).sImp (var 1)).pbnfPolyNormal := by
  rw [pbnfPolyNormal_converse_sImp]
  exact (pbnfPolyNormal_fin2_eq 1 1 0 1 (by rw [quadPoly_def]; simp; ring) (by decide)).symm
/-- Currying / exportation equivalence `((p ∧ q) ⇒ r) ≡ (p ⇒ (q ⇒ r))`. -/
theorem logEquiv_currying {V : Type*} (p q r : V) :
    (((var p).sAnd (var q)).sImp (var r)).LogEquiv ((var p).sImp ((var q).sImp (var r))) := by
  intro val; simp only [eval_sImp, eval_sAnd, eval_var]
  cases val p <;> cases val q <;> cases val r <;> rfl
/-- Normal-family PBNF of `((p ∧ q) ⇒ r)` on `Fin 3`: `X 0 * X 1 * (X 2 + 1) + 1`. -/
theorem pbnfPolyNormal_currying_lhs :
    (((var 0 : Stmt (Fin 3)).sAnd (var 1)).sImp (var 2)).pbnfPolyNormal =
      MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 2 + 1) + 1 :=
  pbnfPolyNormal_fin3_eq 1 1 0 0 0 0 0 1 (by simp [cubicPoly]; ring) (by decide)
/-- Normal-family PBNF of `p ⇒ (q ⇒ r)` on `Fin 3`: `X 0 * X 1 * (X 2 + 1) + 1`. -/
theorem pbnfPolyNormal_currying_rhs :
    ((var 0 : Stmt (Fin 3)).sImp ((var 1).sImp (var 2))).pbnfPolyNormal =
      MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 2 + 1) + 1 :=
  pbnfPolyNormal_fin3_eq 1 1 0 0 0 0 0 1 (by simp [cubicPoly]; ring) (by decide)
/-- The currying biconditional `(((p ∧ q) ⇒ r) ⇔ (p ⇒ (q ⇒ r)))` has Normal-family PBNF `1`. -/
theorem pbnfPolyNormal_currying_sIff :
    ((((var 0 : Stmt (Fin 3)).sAnd (var 1)).sImp (var 2)).sIff
        ((var 0).sImp ((var 1).sImp (var 2)))).pbnfPolyNormal = 1 :=
  (isTautology_iff_pbnfPolyNormal_eq_one _).mp
    ((logEquiv_iff_isTautology_sIff _ _).mp (logEquiv_currying 0 1 2))
/-- Normal-family PBNF of `r ⇒ (p ∧ q)` (`0 = p`, `1 = q`, `2 = r`):
`X 2 * (X 0 * X 1 + 1) + 1`. -/
theorem pbnfPolyNormal_converse_currying_lhs :
    ((var 2 : Stmt (Fin 3)).sImp ((var 0).sAnd (var 1))).pbnfPolyNormal =
      MvPolynomial.X 2 * (MvPolynomial.X 0 * MvPolynomial.X 1 + 1) + 1 :=
  pbnfPolyNormal_fin3_eq 1 0 0 0 0 0 1 1 (by simp [cubicPoly]; ring) (by decide)
/-- Normal-family PBNF of `((q ⇒ r) ⇒ p)` (`0 = p`, `1 = q`, `2 = r`):
`(X 2 + 1) * X 1 * (X 0 + 1) + X 0`. -/
theorem pbnfPolyNormal_converse_currying_rhs :
    (((var 1 : Stmt (Fin 3)).sImp (var 2)).sImp (var 0)).pbnfPolyNormal =
      (MvPolynomial.X 2 + 1) * MvPolynomial.X 1 * (MvPolynomial.X 0 + 1) + MvPolynomial.X 0 :=
  pbnfPolyNormal_fin3_eq 1 1 0 1 1 1 0 0 (by simp [cubicPoly]; ring) (by decide)
/-- Converse non-equivalence: `r ⇒ (p ∧ q)` is not logically equivalent to `(q ⇒ r) ⇒ p`. -/
theorem not_logEquiv_converse_currying_fin3 :
    ¬ ((var 2 : Stmt (Fin 3)).sImp ((var 0).sAnd (var 1))).LogEquiv
        (((var 1).sImp (var 2)).sImp (var 0)) := by
  rw [logEquiv_iff_pbnfPolyNormal_eq, pbnfPolyNormal_converse_currying_lhs,
    pbnfPolyNormal_converse_currying_rhs]
  intro h; have hev := congrArg (MvPolynomial.eval ![0, 0, 0]) h; simp at hev
/-- Redundant conjunction equivalence `((p ∧ q) ∧ r) ≡ (p ∧ (q ∧ (q ∧ r)))`. -/
theorem logEquiv_sAnd_redundant {V : Type*} (p q r : V) :
    (((var p).sAnd (var q)).sAnd (var r)).LogEquiv
      ((var p).sAnd ((var q).sAnd ((var q).sAnd (var r)))) := by
  intro val; simp only [eval_sAnd, eval_var]; cases val p <;> cases val q <;> cases val r <;> rfl
/-- Both `((p ∧ q) ∧ r)` and `p ∧ (q ∧ (q ∧ r))` have Normal-family PBNF `X 0 * X 1 * X 2` on
`Fin 3`. -/
theorem pbnfPolyNormal_sAnd_redundant_fin3 :
    (((var 0 : Stmt (Fin 3)).sAnd (var 1)).sAnd (var 2)).pbnfPolyNormal =
        MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 ∧
      ((var 0 : Stmt (Fin 3)).sAnd ((var 1).sAnd ((var 1).sAnd (var 2)))).pbnfPolyNormal =
        MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 :=
  ⟨pbnfPolyNormal_fin3_eq 1 0 0 0 0 0 0 0 (by simp [cubicPoly]) (by decide),
    pbnfPolyNormal_fin3_eq 1 0 0 0 0 0 0 0 (by simp [cubicPoly]) (by decide)⟩
/-- Transitivity of material implication `(((p ⇒ q) ∧ (q ⇒ r)) ⇒ (p ⇒ r))` is a tautology. -/
theorem isTautology_sImp_trans {V : Type*} (p q r : V) :
    ((((var p).sImp (var q)).sAnd ((var q).sImp (var r))).sImp
        ((var p).sImp (var r))).IsTautology := by
  rw [isTautology_iff]; intro val; simp only [eval_sImp, eval_sAnd, eval_var]
  cases val p <;> cases val q <;> cases val r <;> rfl
/-- Normal-family PBNF of `(((p ⇒ q) ∧ (q ⇒ r)) ⇒ (p ⇒ r))` on `Fin 3` equals `1`. -/
theorem pbnfPolyNormal_sImp_trans_fin3 :
    ((((var 0 : Stmt (Fin 3)).sImp (var 1)).sAnd ((var 1).sImp (var 2))).sImp
        ((var 0).sImp (var 2))).pbnfPolyNormal = 1 :=
  (isTautology_iff_pbnfPolyNormal_eq_one _).mp (isTautology_sImp_trans 0 1 2)

end Stmt

/-- Operator-vector idempotence $(\Leftarrow)^{\Rightarrow} = \Leftarrow$: evaluating `opImp` on
`(N(⇒), N(⇐)) = (1011, 1101)` returns `N(⇐) = 1101`. -/
theorem evalOnVec4_opImp_opImp_opConv :
    evalOnVec4 opImp (binaryOpNumberString opImp) (binaryOpNumberString opConv) =
      binaryOpNumberString opConv := by
  rw [binaryOpNumberString_opImp, binaryOpNumberString_opConv]; ext k; fin_cases k <;> decide
/-- Operator-vector idempotence $(\Rightarrow)^{\Leftarrow} = \Rightarrow$: evaluating `opImp` on
`(N(⇐), N(⇒)) = (1101, 1011)` returns `N(⇒) = 1011`. -/
theorem evalOnVec4_opImp_opConv_opImp :
    evalOnVec4 opImp (binaryOpNumberString opConv) (binaryOpNumberString opImp) =
      binaryOpNumberString opImp := by
  rw [binaryOpNumberString_opConv, binaryOpNumberString_opImp]; ext k; fin_cases k <;> decide

end AlgebraicLaws

/-! ### Part 5: Ternary Operators, 8-Area Partition, and Post--Church Functional Completeness -/

section TernaryCalculus

private lemma eq_of_sub_eq_two_mul {A B C : MvPolynomial (Fin 3) (ZMod 2)}
    (h : A - B = 2 * C) : A = B := by
  have h2 : (2 : MvPolynomial (Fin 3) (ZMod 2)) = 0 := by
    rw [← map_ofNat MvPolynomial.C 2, show (2 : ZMod 2) = 0 by decide, map_zero]
  rw [h2, zero_mul, sub_eq_zero] at h; exact h

/-- Eight-area ternary truth-assignment ordering `Fin 8 ≃ (Fin 3 → Bool)` ordered by decreasing
Hamming weight: `0 ↦ ![true, true, true]`, `1 ↦ ![true, true, false]`,
`2 ↦ ![true, false, true]`, `3 ↦ ![false, true, true]`, `4 ↦ ![true, false, false]`,
`5 ↦ ![false, true, false]`, `6 ↦ ![false, false, true]`, `7 ↦ ![false, false, false]`. -/
def ternaryAreaInput : Fin 8 ≃ (Fin 3 → Bool) where
  toFun
    | 0 => ![true, true, true] | 1 => ![true, true, false]
    | 2 => ![true, false, true] | 3 => ![false, true, true]
    | 4 => ![true, false, false] | 5 => ![false, true, false]
    | 6 => ![false, false, true] | 7 => ![false, false, false]
  invFun v :=
    match v 0, v 1, v 2 with
    | true, true, true => 0 | true, true, false => 1
    | true, false, true => 2 | false, true, true => 3
    | true, false, false => 4 | false, true, false => 5
    | false, false, true => 6 | false, false, false => 7
  left_inv k := by fin_cases k <;> rfl
  right_inv v := by
    ext i
    rcases h0 : v 0 <;> rcases h1 : v 1 <;> rcases h2 : v 2 <;>
      (fin_cases i <;> simp [h0, h1, h2])
lemma ternaryAreaInput_def (k : Fin 8) :
    ternaryAreaInput k = match k with
      | 0 => ![true, true, true] | 1 => ![true, true, false]
      | 2 => ![true, false, true] | 3 => ![false, true, true]
      | 4 => ![true, false, false] | 5 => ![false, true, false]
      | 6 => ![false, false, true] | 7 => ![false, false, false] := rfl
@[simp, grind =] lemma ternaryAreaInput_zero : ternaryAreaInput 0 = ![true, true, true] := rfl
@[simp, grind =] lemma ternaryAreaInput_one : ternaryAreaInput 1 = ![true, true, false] := rfl
@[simp, grind =] lemma ternaryAreaInput_two : ternaryAreaInput 2 = ![true, false, true] := rfl
@[simp, grind =] lemma ternaryAreaInput_three : ternaryAreaInput 3 = ![false, true, true] := rfl
@[simp, grind =] lemma ternaryAreaInput_four : ternaryAreaInput 4 = ![true, false, false] := rfl
@[simp, grind =] lemma ternaryAreaInput_five : ternaryAreaInput 5 = ![false, true, false] := rfl
@[simp, grind =] lemma ternaryAreaInput_six : ternaryAreaInput 6 = ![false, false, true] := rfl
@[simp, grind =] lemma ternaryAreaInput_seven : ternaryAreaInput 7 = ![false, false, false] := rfl

/-- Number-string encoding `N(f) : Fin 8 → ZMod 2` of `f : (Fin 3 → Bool) → Bool` along
`ternaryAreaInput`. -/
def ternaryAreaString (f : (Fin 3 → Bool) → Bool) : Fin 8 → ZMod 2 :=
  fun k ↦ BooleanFunction.boolEquivZMod2 (f (ternaryAreaInput k))
lemma ternaryAreaString_def (f : (Fin 3 → Bool) → Bool) :
    ternaryAreaString f = fun k ↦ BooleanFunction.boolEquivZMod2 (f (ternaryAreaInput k)) := rfl
@[simp, grind =] lemma ternaryAreaString_apply (f : (Fin 3 → Bool) → Bool) (k : Fin 8) :
    ternaryAreaString f k = BooleanFunction.boolEquivZMod2 (f (ternaryAreaInput k)) := rfl

/-- The `k`-th ternary DBNF minterm particle in `MvPolynomial (Fin 3) (ZMod 2)`, defined as
`BooleanFunction.mintermPoly (ternaryAreaInput k)`. -/
noncomputable def ternaryParticle (k : Fin 8) : MvPolynomial (Fin 3) (ZMod 2) :=
  BooleanFunction.mintermPoly (ternaryAreaInput k)
lemma ternaryParticle_def (k : Fin 8) :
    ternaryParticle k = BooleanFunction.mintermPoly (ternaryAreaInput k) := rfl

/-- First ternary minterm particle (`111`): `X 0 * X 1 * X 2`. -/
theorem ternaryParticle_zero :
    ternaryParticle 0 = MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 := by
  rw [ternaryParticle_def, BooleanFunction.mintermPoly_def, Fin.prod_univ_three]; simp
/-- Second ternary minterm particle (`110`): `X 0 * X 1 * (X 2 + 1)`. -/
theorem ternaryParticle_one :
    ternaryParticle 1 = MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 2 + 1) := by
  rw [ternaryParticle_def, BooleanFunction.mintermPoly_def, Fin.prod_univ_three]; simp
/-- Third ternary minterm particle (`101`): `X 0 * (X 1 + 1) * X 2`. -/
theorem ternaryParticle_two :
    ternaryParticle 2 = MvPolynomial.X 0 * (MvPolynomial.X 1 + 1) * MvPolynomial.X 2 := by
  rw [ternaryParticle_def, BooleanFunction.mintermPoly_def, Fin.prod_univ_three]; simp
/-- Fourth ternary minterm particle (`011`): `(X 0 + 1) * X 1 * X 2`. -/
theorem ternaryParticle_three :
    ternaryParticle 3 = (MvPolynomial.X 0 + 1) * MvPolynomial.X 1 * MvPolynomial.X 2 := by
  rw [ternaryParticle_def, BooleanFunction.mintermPoly_def, Fin.prod_univ_three]; simp
/-- Fifth ternary minterm particle (`100`): `X 0 * (X 1 + 1) * (X 2 + 1)`. -/
theorem ternaryParticle_four :
    ternaryParticle 4 = MvPolynomial.X 0 * (MvPolynomial.X 1 + 1) * (MvPolynomial.X 2 + 1) := by
  rw [ternaryParticle_def, BooleanFunction.mintermPoly_def, Fin.prod_univ_three]; simp
/-- Sixth ternary minterm particle (`010`): `(X 0 + 1) * X 1 * (X 2 + 1)`. -/
theorem ternaryParticle_five :
    ternaryParticle 5 = (MvPolynomial.X 0 + 1) * MvPolynomial.X 1 * (MvPolynomial.X 2 + 1) := by
  rw [ternaryParticle_def, BooleanFunction.mintermPoly_def, Fin.prod_univ_three]; simp
/-- Seventh ternary minterm particle (`001`): `(X 0 + 1) * (X 1 + 1) * X 2`. -/
theorem ternaryParticle_six :
    ternaryParticle 6 = (MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1) * MvPolynomial.X 2 := by
  rw [ternaryParticle_def, BooleanFunction.mintermPoly_def, Fin.prod_univ_three]; simp
/-- Eighth ternary minterm particle (`000`): `(X 0 + 1) * (X 1 + 1) * (X 2 + 1)`. -/
theorem ternaryParticle_seven :
    ternaryParticle 7 =
      (MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1) * (MvPolynomial.X 2 + 1) := by
  rw [ternaryParticle_def, BooleanFunction.mintermPoly_def, Fin.prod_univ_three]; simp
/-- Full 8-monomial expansion of the eighth ternary particle `(p + 1)(q + 1)(r + 1)`. -/
theorem ternaryParticle_seven_expanded :
    ternaryParticle 7 =
      MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 +
        MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 2 +
        MvPolynomial.X 1 * MvPolynomial.X 2 + MvPolynomial.X 0 + MvPolynomial.X 1 +
        MvPolynomial.X 2 + 1 := by rw [ternaryParticle_seven]; ring

private lemma ml_of_cubic (a₀₁₂ a₀₁ a₀₂ a₁₂ a₀ a₁ a₂ a : ZMod 2)
    {P : MvPolynomial (Fin 3) (ZMod 2)} (h : P = cubicPoly a₀₁₂ a₀₁ a₀₂ a₁₂ a₀ a₁ a₂ a) :
    BooleanFunction.IsMultilinearPoly P :=
  h ▸ isMultilinearPoly_cubicPoly a₀₁₂ a₀₁ a₀₂ a₁₂ a₀ a₁ a₂ a

private lemma isMultilinearPoly_ternaryParticle (k : Fin 8) :
    BooleanFunction.IsMultilinearPoly (ternaryParticle k) := by
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · exact ml_of_cubic 1 0 0 0 0 0 0 0 (by rw [ternaryParticle_zero]; simp [cubicPoly])
  · exact ml_of_cubic 1 1 0 0 0 0 0 0 (by rw [ternaryParticle_one, cubicPoly]; simp; ring)
  · exact ml_of_cubic 1 0 1 0 0 0 0 0 (by rw [ternaryParticle_two, cubicPoly]; simp; ring)
  · exact ml_of_cubic 1 0 0 1 0 0 0 0 (by rw [ternaryParticle_three, cubicPoly]; simp; ring)
  · exact ml_of_cubic 1 1 1 0 1 0 0 0 (by rw [ternaryParticle_four, cubicPoly]; simp; ring)
  · exact ml_of_cubic 1 1 0 1 0 1 0 0 (by rw [ternaryParticle_five, cubicPoly]; simp; ring)
  · exact ml_of_cubic 1 0 1 1 0 0 1 0 (by rw [ternaryParticle_six, cubicPoly]; simp; ring)
  · exact ml_of_cubic 1 1 1 1 1 1 1 1 (by rw [ternaryParticle_seven_expanded, cubicPoly]; simp)

/-- The eight ternary DBNF minterm particles sum to `1` in `MvPolynomial (Fin 3) (ZMod 2)`. -/
theorem sum_ternaryParticle_eq_one : (∑ k : Fin 8, ternaryParticle k) = 1 := by
  refine BooleanFunction.eq_of_isMultilinearPoly_of_eval_eq
    (Stmt.isMultilinearPoly_finset_sum Finset.univ _ fun k _ ↦ isMultilinearPoly_ternaryParticle k)
    isMultilinearPoly_one fun x ↦ ?_
  rw [map_sum, map_one]; simp_rw [ternaryParticle_def, ← BooleanFunction.mintermFun_def]
  rw [Equiv.sum_comp ternaryAreaInput (fun a ↦ BooleanFunction.mintermFun a x)]
  simpa using congr_fun (BooleanFunction.sum_mintermFun (σ := Fin 3)) x

/-- Canonical ANF polynomial of a ternary Boolean operator `f : (Fin 3 → Bool) → Bool` over
`ZMod 2`. -/
noncomputable def ternaryOpANF (f : (Fin 3 → Bool) → Bool) : MvPolynomial (Fin 3) (ZMod 2) :=
  BooleanFunction.anfPoly fun x : Fin 3 → ZMod 2 ↦
    BooleanFunction.boolEquivZMod2 (f ((BooleanFunction.boolFunEquivZMod2 (Fin 3)).symm x))
lemma ternaryOpANF_def (f : (Fin 3 → Bool) → Bool) :
    ternaryOpANF f = BooleanFunction.anfPoly fun x : Fin 3 → ZMod 2 ↦
      BooleanFunction.boolEquivZMod2 (f ((BooleanFunction.boolFunEquivZMod2 (Fin 3)).symm x)) :=
  rfl

/-- General 8-area ternary DBNF-to-PBNF synthesis: `ternaryOpANF f` equals
`∑ k : Fin 8, C (ternaryAreaString f k) * ternaryParticle k`. -/
theorem ternaryOpANF_eq_sum_ternaryParticle (f : (Fin 3 → Bool) → Bool) :
    ternaryOpANF f = ∑ k : Fin 8, MvPolynomial.C (ternaryAreaString f k) * ternaryParticle k := by
  rw [ternaryOpANF_def]
  refine BooleanFunction.eq_of_isMultilinearPoly_of_eval_eq
    (BooleanFunction.isMultilinearPoly_anfPoly _)
    (Stmt.isMultilinearPoly_finset_sum Finset.univ _ fun k _ ↦
      isMultilinearPoly_C_mul _ (isMultilinearPoly_ternaryParticle k)) fun x ↦ ?_
  rw [BooleanFunction.eval_anfPoly, map_sum]
  simp_rw [map_mul, MvPolynomial.eval_C, ternaryParticle_def, ← BooleanFunction.mintermFun_def,
    ternaryAreaString_apply]
  rw [Equiv.sum_comp ternaryAreaInput
    (fun a ↦ BooleanFunction.boolEquivZMod2 (f a) * BooleanFunction.mintermFun a x)]
  let g : (Fin 3 → ZMod 2) → ZMod 2 := fun y ↦
    BooleanFunction.boolEquivZMod2 (f ((BooleanFunction.boolFunEquivZMod2 (Fin 3)).symm y))
  have hg := congr_fun (BooleanFunction.fun_eq_sum_mintermFun g) x
  simp only [g, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Equiv.symm_apply_apply] at hg
  exact hg

/-! ### Church's Conditioned Disjunction `[p, q, r]` and Functional Completeness -/

/-- Church's conditioned disjunction $[p, q, r]$ (`if q then p else r`). -/
def churchCondDisj (p q r : Bool) : Bool := if q then p else r
lemma churchCondDisj_def (p q r : Bool) : churchCondDisj p q r = if q then p else r := rfl
@[simp, grind =] lemma churchCondDisj_apply (p q r : Bool) :
    churchCondDisj p q r = if q then p else r := rfl
/-- Eight-area number string of Church's conditioned disjunction: `![1, 1, 1, 0, 0, 0, 1, 0]`. -/
theorem ternaryAreaString_churchCondDisj :
    ternaryAreaString (fun v ↦ churchCondDisj (v 0) (v 1) (v 2)) = ![1, 1, 1, 0, 0, 0, 1, 0] := by
  ext k; fin_cases k <;> decide
/-- Minterm sum of Church's conditioned disjunction over areas 1, 2, 3, and 7 (`0, 1, 2, 6`):
`pqr + pq(r + 1) + p(q + 1)r + (p + 1)(q + 1)r = pq + qr + r`. -/
theorem churchCondDisj_minterm_sum :
    ternaryParticle 0 + ternaryParticle 1 + ternaryParticle 2 + ternaryParticle 6 =
      MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 * MvPolynomial.X 2 +
        MvPolynomial.X 2 := by
  refine eq_of_sub_eq_two_mul (C := 2 * (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) +
    MvPolynomial.X 0 * MvPolynomial.X 2) ?_
  rw [ternaryParticle_zero, ternaryParticle_one, ternaryParticle_two, ternaryParticle_six]; ring
/-- Canonical ANF polynomial of Church's conditioned disjunction equals
`X 0 * X 1 + X 1 * X 2 + X 2`. -/
theorem ternaryOpANF_churchCondDisj :
    ternaryOpANF (fun v ↦ churchCondDisj (v 0) (v 1) (v 2)) =
      MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 * MvPolynomial.X 2 +
        MvPolynomial.X 2 := by
  rw [ternaryOpANF_eq_sum_ternaryParticle, ternaryAreaString_churchCondDisj, Fin.sum_univ_eight]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_one, map_zero,
    one_mul, zero_mul, add_zero]
  exact churchCondDisj_minterm_sum
/-- Reversal De Morgan duality of conditioned disjunction: `(!churchCondDisj (!p) (!q) (!r)) =
churchCondDisj r q p`. -/
theorem churchCondDisj_dual_swap (p q r : Bool) :
    (!churchCondDisj (!p) (!q) (!r)) = churchCondDisj r q p := by
  cases p <;> cases q <;> cases r <;> rfl

/-- Propositional expressions over `Fin n` generated solely from variables, constants `true` and
`false`, and Church's conditioned disjunction `[e₁, e₂, e₃]`. -/
inductive CondDisjExpr (n : ℕ) where
  /-- An `n`-ary Boolean input variable `i : Fin n`. -/
  | var (i : Fin n) : CondDisjExpr n
  /-- Constant `true` (`t`). -/
  | cTrue : CondDisjExpr n
  /-- Constant `false` (`f`). -/
  | cFalse : CondDisjExpr n
  /-- Conditioned disjunction `[e₁, e₂, e₃]` (`if e₂ then e₁ else e₃`). -/
  | cond (e₁ e₂ e₃ : CondDisjExpr n) : CondDisjExpr n

namespace CondDisjExpr

/-- Truth-value evaluation of a `CondDisjExpr n` at `v : Fin n → Bool`. -/
def eval {n : ℕ} (v : Fin n → Bool) : CondDisjExpr n → Bool
  | var i => v i | cTrue => true | cFalse => false
  | cond e₁ e₂ e₃ => churchCondDisj (e₁.eval v) (e₂.eval v) (e₃.eval v)
@[simp, grind =] lemma eval_var {n : ℕ} (v : Fin n → Bool) (i : Fin n) :
    (var i).eval v = v i := rfl
@[simp, grind =] lemma eval_cTrue {n : ℕ} (v : Fin n → Bool) :
    (cTrue : CondDisjExpr n).eval v = true := rfl
@[simp, grind =] lemma eval_cFalse {n : ℕ} (v : Fin n → Bool) :
    (cFalse : CondDisjExpr n).eval v = false := rfl
@[simp, grind =] lemma eval_cond {n : ℕ} (v : Fin n → Bool) (e₁ e₂ e₃ : CondDisjExpr n) :
    (cond e₁ e₂ e₃).eval v = churchCondDisj (e₁.eval v) (e₂.eval v) (e₃.eval v) := rfl

/-- Shifts all variable indices `i ↦ i.succ` from `CondDisjExpr n` into `CondDisjExpr (n + 1)`. -/
def liftSucc {n : ℕ} : CondDisjExpr n → CondDisjExpr (n + 1)
  | var i => var i.succ | cTrue => cTrue | cFalse => cFalse
  | cond e₁ e₂ e₃ => cond e₁.liftSucc e₂.liftSucc e₃.liftSucc
@[simp, grind =] lemma eval_liftSucc {n : ℕ} (e : CondDisjExpr n) (v : Fin (n + 1) → Bool) :
    e.liftSucc.eval v = e.eval (fun i ↦ v i.succ) := by
  induction e with
  | var _ => rfl | cTrue => rfl | cFalse => rfl
  | cond _ _ _ ih₁ ih₂ ih₃ => rw [liftSucc, eval_cond, eval_cond, ih₁, ih₂, ih₃]

/-- Canonical Shannon-expansion synthesis of a `CondDisjExpr n` from `f : (Fin n → Bool) → Bool`. -/
def ofTruthTable : ∀ {n : ℕ}, ((Fin n → Bool) → Bool) → CondDisjExpr n
  | 0, f => if f Fin.elim0 then cTrue else cFalse
  | _ + 1, f =>
      cond (ofTruthTable (fun w ↦ f (Fin.cons true w))).liftSucc (var 0)
        (ofTruthTable (fun w ↦ f (Fin.cons false w))).liftSucc
/-- `CondDisjExpr.ofTruthTable f` computes `f` at every input `v : Fin n → Bool`. -/
@[simp, grind =] theorem eval_ofTruthTable :
    ∀ {n : ℕ} (f : (Fin n → Bool) → Bool) (v : Fin n → Bool), (ofTruthTable f).eval v = f v
  | 0, f, v => by
      have hv : v = Fin.elim0 := Subsingleton.elim v Fin.elim0
      subst hv; dsimp only [ofTruthTable]; cases hf : f Fin.elim0 <;> rfl
  | _ + 1, f, v => by
      dsimp only [ofTruthTable]
      rw [eval_cond, eval_var, eval_liftSucc, eval_liftSucc, eval_ofTruthTable, eval_ofTruthTable,
        churchCondDisj_apply]
      have hcons : Fin.cons (v 0) (fun i ↦ v i.succ) = v := Fin.cons_self_tail v
      rcases h0 : v 0 with _ | _ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        (rw [h0] at hcons; exact congrArg f hcons)

end CondDisjExpr

/-- Post--Church functional completeness of `([p, q, r], true, false)`: every `n`-ary Boolean
function `f : (Fin n → Bool) → Bool` is computed by a `CondDisjExpr n`. -/
theorem exists_condDisjExpr_computes {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∃ e : CondDisjExpr n, ∀ v : Fin n → Bool, e.eval v = f v :=
  ⟨CondDisjExpr.ofTruthTable f, CondDisjExpr.eval_ofTruthTable f⟩

/-! ### Ternary Majority, Minority, and Parity Operators -/

/-- Ternary majority connective $M(p, q, r) = (p \land q) \lor (p \land r) \lor (q \land r)$. -/
def ternaryMajority (p q r : Bool) : Bool := (p && q) || (p && r) || (q && r)
lemma ternaryMajority_def (p q r : Bool) :
    ternaryMajority p q r = ((p && q) || (p && r) || (q && r)) := rfl
@[simp, grind =] lemma ternaryMajority_apply (p q r : Bool) :
    ternaryMajority p q r = ((p && q) || (p && r) || (q && r)) := rfl
/-- Ternary minority connective: pointwise Boolean complement of `ternaryMajority`. -/
def ternaryMinority (p q r : Bool) : Bool := !(ternaryMajority p q r)
lemma ternaryMinority_def (p q r : Bool) :
    ternaryMinority p q r = !(ternaryMajority p q r) := rfl
@[simp, grind =] lemma ternaryMinority_apply (p q r : Bool) :
    ternaryMinority p q r = !((p && q) || (p && r) || (q && r)) := rfl
/-- Eight-area number string of `ternaryMajority`: `![1, 1, 1, 1, 0, 0, 0, 0]`. -/
theorem ternaryAreaString_ternaryMajority :
    ternaryAreaString (fun v ↦ ternaryMajority (v 0) (v 1) (v 2)) = ![1, 1, 1, 1, 0, 0, 0, 0] := by
  ext k; fin_cases k <;> decide
/-- Minterm sum of `ternaryMajority` over areas 1, 2, 3, and 4 (`0, 1, 2, 3`) equals
`X 0 * X 1 + X 0 * X 2 + X 1 * X 2`. -/
theorem ternaryMajority_minterm_sum :
    ternaryParticle 0 + ternaryParticle 1 + ternaryParticle 2 + ternaryParticle 3 =
      MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 2 +
        MvPolynomial.X 1 * MvPolynomial.X 2 := by
  refine eq_of_sub_eq_two_mul (C := 2 * (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2)) ?_
  rw [ternaryParticle_zero, ternaryParticle_one, ternaryParticle_two, ternaryParticle_three]; ring
/-- Canonical ANF polynomial of `ternaryMajority` equals `X 0 * X 1 + X 0 * X 2 + X 1 * X 2`. -/
theorem ternaryOpANF_ternaryMajority :
    ternaryOpANF (fun v ↦ ternaryMajority (v 0) (v 1) (v 2)) =
      MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 2 +
        MvPolynomial.X 1 * MvPolynomial.X 2 := by
  rw [ternaryOpANF_eq_sum_ternaryParticle, ternaryAreaString_ternaryMajority, Fin.sum_univ_eight]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_one, map_zero,
    one_mul, zero_mul, add_zero]
  exact ternaryMajority_minterm_sum
/-- Normal-family PBNF of `((p ∧ q) ∨ (p ∧ r)) ∨ (q ∧ r)` equals
`X 0 * X 1 + X 0 * X 2 + X 1 * X 2`. -/
theorem pbnfPolyNormal_ternaryMajority_stmt :
    ((((Stmt.var 0 : Stmt (Fin 3)).sAnd (Stmt.var 1)).sOr
        ((Stmt.var 0).sAnd (Stmt.var 2))).sOr
        ((Stmt.var 1).sAnd (Stmt.var 2))).pbnfPolyNormal =
      MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 2 +
        MvPolynomial.X 1 * MvPolynomial.X 2 :=
  pbnfPolyNormal_fin3_eq 0 1 1 1 0 0 0 0 (by simp [cubicPoly]) (by decide)
/-- Threshold characterization of `ternaryMajority`: returns `true` iff at least `2` inputs are
`true`. -/
theorem ternaryMajority_eq_true_iff (p q r : Bool) :
    ternaryMajority p q r = true ↔
      2 ≤ (if p then 1 else 0) + (if q then 1 else 0) + (if r then 1 else 0) := by
  cases p <;> cases q <;> cases r <;> decide
/-- Strict De Morgan self-duality of `ternaryMajority`:
`(!ternaryMajority (!p) (!q) (!r)) = ternaryMajority p q r`. -/
theorem ternaryMajority_self_dual (p q r : Bool) :
    (!ternaryMajority (!p) (!q) (!r)) = ternaryMajority p q r := by
  cases p <;> cases q <;> cases r <;> rfl
/-- Shifting truth reading to `0 = True` (`boolEquivZMod2Dual`) identifies `ternaryMinority` with
`ternaryMajority` in standard reading (`1 = True`). -/
theorem boolEquivZMod2Dual_ternaryMinority (p q r : Bool) :
    BooleanFunction.boolEquivZMod2Dual (ternaryMinority p q r) =
      BooleanFunction.boolEquivZMod2 (ternaryMajority p q r) := by
  cases p <;> cases q <;> cases r <;> rfl

/-- Ternary parity connective $+pqr$: iterated exclusive disjunction `p ^^ q ^^ r`. -/
def ternaryParity (p q r : Bool) : Bool := p ^^ q ^^ r
lemma ternaryParity_def (p q r : Bool) : ternaryParity p q r = (p ^^ q ^^ r) := rfl
@[simp, grind =] lemma ternaryParity_apply (p q r : Bool) :
    ternaryParity p q r = (p ^^ q ^^ r) := rfl
/-- Eight-area number string of `ternaryParity`: `![1, 0, 0, 0, 1, 1, 1, 0]`. -/
theorem ternaryAreaString_ternaryParity :
    ternaryAreaString (fun v ↦ ternaryParity (v 0) (v 1) (v 2)) = ![1, 0, 0, 0, 1, 1, 1, 0] := by
  ext k; fin_cases k <;> decide
/-- Minterm sum of `ternaryParity` over areas 1, 5, 6, and 7 (`0, 4, 5, 6`) reduces to
`X 0 + X 1 + X 2` (`p + q + r`). -/
theorem ternaryParity_minterm_sum :
    ternaryParticle 0 + ternaryParticle 4 + ternaryParticle 5 + ternaryParticle 6 =
      MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 := by
  refine eq_of_sub_eq_two_mul (C := 2 * (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) +
    MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 2 +
    MvPolynomial.X 1 * MvPolynomial.X 2) ?_
  rw [ternaryParticle_zero, ternaryParticle_four, ternaryParticle_five, ternaryParticle_six]; ring
/-- Canonical ANF polynomial of `ternaryParity` equals `X 0 + X 1 + X 2` (`p + q + r`). -/
theorem ternaryOpANF_ternaryParity :
    ternaryOpANF (fun v ↦ ternaryParity (v 0) (v 1) (v 2)) =
      MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 := by
  rw [ternaryOpANF_eq_sum_ternaryParticle, ternaryAreaString_ternaryParity, Fin.sum_univ_eight]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_one, map_zero,
    one_mul, zero_mul, add_zero]
  exact ternaryParity_minterm_sum
/-- Parity characterization: `ternaryParity p q r = true` iff an odd number of inputs are `true`. -/
theorem ternaryParity_eq_true_iff_odd (p q r : Bool) :
    ternaryParity p q r = true ↔
      Odd ((if p then 1 else 0) + (if q then 1 else 0) + (if r then 1 else 0)) := by
  cases p <;> cases q <;> cases r <;> decide

end TernaryCalculus

end Papers.arxiv_2602_06272
