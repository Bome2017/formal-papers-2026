module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaleem Ullah Qasim, Jiashu Zhang, Hao Li,
   Muhammad Kafeel Shaheen, "VERIFY-RL: Verifiable Recursive Decomposition for Reinforcement
   Learning in Mathematical Reasoning", arXiv:2602.07559 (v1), https://arxiv.org/abs/2602.07559.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07559.Expression
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Symbolic Differentiation, Containment, and Calculus Decomposition Rules

This module formalizes symbolic differentiation, analytical `HasDerivAt` soundness on regularity
domains, structural containment, solution containment, verifiable decomposition edges, and the
chain, product, and sum rule results in Section 3.2 of `arXiv:2602.07559v1` (`VerifyRL.tex`).

## Main declarations

- `BasisFn.derivFactor`, `BasisFn.hasDerivAt_eval`: symbolic derivative factors for primitive
  basis functions and their analytical `HasDerivAt` soundness on `BasisFn.domain`.
- `Expr.deriv`, `Expr.hasDerivAt_eval`, `Expr.hasDerivAt_eval_comp`: symbolic differentiation
  operator on expressions and `HasDerivAt` soundness on `Expr.domain` and compositions.
- `structurallyContained`: subtree containment between expressions, with reflexivity,
  transitivity, direct-child lemmas, and depth and size monotonicity.
- `Expr.terms`, `Expr.factors`, `solContained`: additive term and multiplicative factor
  extraction and solution containment `c.deriv ∈ p.deriv.factors ∨ c.deriv ∈ p.deriv.terms`.
- `DecompRule`, `isRuleChild`, `isVerifiableEdge`, `isWeakVerifiableEdge`: rule-based
  parent-child relations and the V1--V3 edge verification predicates.
- `chain_rule_verifiable`, `chain_rule_depth_ge_two`: verification of the chain rule (`thm:chain`).
- `product_rule_weak_verifiable_left`, `product_rule_weak_verifiable_right`,
  `product_rule_strict_v1_iff_left`, `product_rule_strict_v1_iff_right`,
  `product_rule_not_both_strict`, `product_rule_counterexample_equal_depth`,
  `product_rule_counterexample_fig1`: sharp weak-V1 repair and standing-assumption counterexamples
  for the product rule (`thm:product`).
- `sum_rule_verifiable_left`, `sum_rule_verifiable_right`: verification of the sum rule
  (`lem:sum`).

## Source correspondence

- Section 3.2 (`sec:decomposition`): `Expr.deriv`, `Expr.hasDerivAt_eval`.
- Definition 4 (`def:containment`): `structurallyContained`.
- Definition 5 (`def:solution_containment`): `Expr.terms`, `Expr.factors`, `solContained`.
- Definition 6 (`def:verifiable`): `DecompRule`, `isRuleChild`, `isVerifiableEdge`,
  `isWeakVerifiableEdge`.
- Theorem 1 (`thm:chain`): `chain_rule_verifiable`, `chain_rule_depth_ge_two`.
- Theorem 2 (`thm:product`): `product_rule_weak_verifiable_left`,
  `product_rule_weak_verifiable_right`, `product_rule_strict_v1_iff_left`,
  `product_rule_strict_v1_iff_right`, `product_rule_not_both_strict`,
  `product_rule_counterexample_equal_depth`, `product_rule_counterexample_fig1`.
- Lemma 1 (`lem:sum`): `sum_rule_verifiable_left`, `sum_rule_verifiable_right`.
-/

@[expose] public section

namespace Papers.arxiv_2602_07559

/-! ## Symbolic Differentiation -/

namespace BasisFn

/-- Outer derivative factor of a basis function applied to an argument expression `a`, used in
the symbolic chain rule `(b a)' = b.derivFactor a * a'`. -/
noncomputable def derivFactor : BasisFn → Expr → Expr
  | .sin, a => .basis .cos a
  | .cos, a => .mul (.const (-1)) (.basis .sin a)
  | .exp, a => .basis .exp a
  | .log, a => .basis (.pow (-1)) a
  | .tan, a => .basis (.pow (-2)) (.basis .cos a)
  | .pow n, a => .mul (.const (n : ℝ)) (.basis (.pow (n - 1)) a)

/-- Equational characterization of `BasisFn.derivFactor`. -/
theorem derivFactor_def (b : BasisFn) (a : Expr) :
    b.derivFactor a = match b with
      | .sin => .basis .cos a
      | .cos => .mul (.const (-1)) (.basis .sin a)
      | .exp => .basis .exp a
      | .log => .basis (.pow (-1)) a
      | .tan => .basis (.pow (-2)) (.basis .cos a)
      | .pow n => .mul (.const (n : ℝ)) (.basis (.pow (n - 1)) a) := by
  cases b <;> rfl

/-- Outer derivative factor of `BasisFn.sin`. -/
@[simp] theorem derivFactor_sin (a : Expr) :
    derivFactor .sin a = .basis .cos a := rfl

/-- Outer derivative factor of `BasisFn.cos`. -/
@[simp] theorem derivFactor_cos (a : Expr) :
    derivFactor .cos a = .mul (.const (-1)) (.basis .sin a) := rfl

/-- Outer derivative factor of `BasisFn.exp`. -/
@[simp] theorem derivFactor_exp (a : Expr) :
    derivFactor .exp a = .basis .exp a := rfl

/-- Outer derivative factor of `BasisFn.log`. -/
@[simp] theorem derivFactor_log (a : Expr) :
    derivFactor .log a = .basis (.pow (-1)) a := rfl

/-- Outer derivative factor of `BasisFn.tan`. -/
@[simp] theorem derivFactor_tan (a : Expr) :
    derivFactor .tan a = .basis (.pow (-2)) (.basis .cos a) := rfl

/-- Outer derivative factor of `BasisFn.pow n`. -/
@[simp] theorem derivFactor_pow (n : ℤ) (a : Expr) :
    derivFactor (.pow n) a = .mul (.const (n : ℝ)) (.basis (.pow (n - 1)) a) := rfl

/-- Substituting `a` into `b.derivFactor .var` yields `b.derivFactor a`. -/
@[simp] theorem derivFactor_var_comp (b : BasisFn) (a : Expr) :
    (b.derivFactor .var).comp a = b.derivFactor a := by
  cases b <;> simp

/-- Analytical soundness of `BasisFn.derivFactor`: every basis function is differentiable on its
regularity domain with derivative `(b.derivFactor .var).eval y`. -/
theorem hasDerivAt_eval (b : BasisFn) {y : ℝ} (hy : y ∈ b.domain) :
    HasDerivAt b.eval ((b.derivFactor .var).eval y) y := by
  cases b with
  | sin =>
      rw [show (BasisFn.sin).eval = Real.sin from funext eval_sin]
      simpa using Real.hasDerivAt_sin y
  | cos =>
      rw [show (BasisFn.cos).eval = Real.cos from funext eval_cos]
      simpa [mul_comm] using Real.hasDerivAt_cos y
  | exp =>
      rw [show (BasisFn.exp).eval = Real.exp from funext eval_exp]
      simpa using Real.hasDerivAt_exp y
  | log =>
      rw [show (BasisFn.log).eval = Real.log from funext eval_log]
      simp only [domain_log, Set.mem_Ioi] at hy
      simpa [zpow_neg_one] using Real.hasDerivAt_log (ne_of_gt hy)
  | tan =>
      rw [show (BasisFn.tan).eval = Real.tan from funext eval_tan]
      simp only [domain_tan, Set.mem_ofPred_eq] at hy
      have heq : (Real.cos y) ^ (-2 : ℤ) = (Real.cos y ^ 2)⁻¹ := by
        rw [show (-2 : ℤ) = -(2 : ℕ) by norm_num, zpow_neg, zpow_natCast]
      simpa [heq] using Real.hasDerivAt_tan hy
  | pow n =>
      rw [show (pow n).eval = fun x : ℝ ↦ x ^ n from funext (eval_pow n)]
      have hdom : y ≠ 0 ∨ (0 : ℤ) ≤ n := by
        simp only [domain_pow] at hy
        split_ifs at hy with hle
        · exact Or.inr hle
        · exact Or.inl hy
      simpa using hasDerivAt_zpow n y hdom

end BasisFn

namespace Expr

/-- Symbolic differentiation operator `e ↦ d/dx [e]` on expressions. -/
noncomputable def deriv : Expr → Expr
  | .var => .const 1
  | .const _ => .const 0
  | .basis b a => .mul (b.derivFactor a) a.deriv
  | .mul u v => .add (.mul u v.deriv) (.mul v u.deriv)
  | .add u v => .add u.deriv v.deriv

/-- Equational characterization of `Expr.deriv`. -/
theorem deriv_def (e : Expr) :
    e.deriv = match e with
      | .var => .const 1
      | .const _ => .const 0
      | .basis b a => .mul (b.derivFactor a) a.deriv
      | .mul u v => .add (.mul u v.deriv) (.mul v u.deriv)
      | .add u v => .add u.deriv v.deriv := by
  cases e <;> rfl

/-- Symbolic derivative of `Expr.var`. -/
@[simp] theorem deriv_var : deriv .var = .const 1 := rfl

/-- Symbolic derivative of `Expr.const c`. -/
@[simp] theorem deriv_const (c : ℝ) : deriv (.const c) = .const 0 := rfl

/-- Symbolic derivative of `Expr.basis b a`. -/
@[simp] theorem deriv_basis (b : BasisFn) (a : Expr) :
    deriv (.basis b a) = .mul (b.derivFactor a) a.deriv := rfl

/-- Symbolic derivative of `Expr.mul u v`. -/
@[simp] theorem deriv_mul (u v : Expr) :
    deriv (.mul u v) = .add (.mul u v.deriv) (.mul v u.deriv) := rfl

/-- Symbolic derivative of `Expr.add u v`. -/
@[simp] theorem deriv_add (u v : Expr) :
    deriv (.add u v) = .add u.deriv v.deriv := rfl

/-- Analytical soundness of symbolic differentiation: at every point `x ∈ e.domain`, `e.eval` has
derivative `e.deriv.eval x`. -/
theorem hasDerivAt_eval (e : Expr) {x : ℝ} (hx : x ∈ e.domain) :
    HasDerivAt e.eval (e.deriv.eval x) x := by
  induction e with
  | var =>
      rw [show (Expr.var).eval = id from funext eval_var]
      simpa using hasDerivAt_id x
  | const c =>
      rw [show (Expr.const c).eval = fun _ ↦ c from funext (eval_const c)]
      simpa using hasDerivAt_const x c
  | basis b arg ih =>
      simp only [domain_basis, Set.mem_inter_iff, Set.mem_ofPred_eq] at hx
      have hb := b.hasDerivAt_eval hx.2
      have harg := ih hx.1
      have hcomp := hb.comp x harg
      have heval : (b.eval ∘ arg.eval) = (Expr.basis b arg).eval :=
        funext fun t ↦ (eval_basis b arg t).symm
      have hfactor : (b.derivFactor .var).eval (arg.eval x) = (b.derivFactor arg).eval x := by
        rw [← eval_comp, BasisFn.derivFactor_var_comp]
      rw [heval, hfactor] at hcomp
      simpa using hcomp
  | mul u v ihu ihv =>
      simp only [domain_mul, Set.mem_inter_iff] at hx
      have hmul := (ihu hx.1).mul (ihv hx.2)
      have heval : u.eval * v.eval = (Expr.mul u v).eval :=
        funext fun t ↦ (eval_mul u v t).symm
      have hderiv : u.deriv.eval x * v.eval x + u.eval x * v.deriv.eval x =
          (Expr.mul u v).deriv.eval x := by
        simp only [deriv_mul, eval_add, eval_mul]
        ring
      rwa [heval, hderiv] at hmul
  | add u v ihu ihv =>
      simp only [domain_add, Set.mem_inter_iff] at hx
      have hadd := (ihu hx.1).add (ihv hx.2)
      have heval : u.eval + v.eval = (Expr.add u v).eval :=
        funext fun t ↦ (eval_add u v t).symm
      have hderiv : u.deriv.eval x + v.deriv.eval x = (Expr.add u v).deriv.eval x := rfl
      rwa [heval, hderiv] at hadd

/-- Analytical chain rule for expression composition `f.comp g`. -/
theorem hasDerivAt_eval_comp (f g : Expr) {x : ℝ}
    (hg : x ∈ g.domain) (hf : g.eval x ∈ f.domain) :
    HasDerivAt (f.comp g).eval ((f.deriv.comp g).eval x * g.deriv.eval x) x := by
  have hcomp := (f.hasDerivAt_eval hf).comp x (g.hasDerivAt_eval hg)
  have heval : f.eval ∘ g.eval = (f.comp g).eval := by
    ext y
    exact (eval_comp f g y).symm
  rwa [heval, ← eval_comp f.deriv g x] at hcomp

end Expr

/-! ## Structural Containment -/

/-- Expression `c` is structurally contained in `p` when `c.toTree` is a subtree of `p.toTree`. -/
def structurallyContained (c p : Expr) : Prop :=
  c.toTree.IsSubtree p.toTree

/-- Equational characterization of `structurallyContained`. -/
theorem structurallyContained_def (c p : Expr) :
    structurallyContained c p ↔ c.toTree.IsSubtree p.toTree :=
  Iff.rfl

/-- Reflexivity of `structurallyContained`. -/
theorem structurallyContained_refl (e : Expr) : structurallyContained e e :=
  ExprTree.isSubtree_refl e.toTree

/-- Transitivity of `structurallyContained`. -/
theorem structurallyContained_trans {a b c : Expr}
    (hab : structurallyContained a b) (hbc : structurallyContained b c) :
    structurallyContained a c :=
  ExprTree.isSubtree_trans hab hbc

/-- The argument of a basis application is structurally contained in the application. -/
theorem structurallyContained_basis (b : BasisFn) (arg : Expr) :
    structurallyContained arg (.basis b arg) :=
  ExprTree.isSubtree_child_of_mem (by simp)

/-- The left factor of a product is structurally contained in the product. -/
theorem structurallyContained_mul_left (u v : Expr) :
    structurallyContained u (.mul u v) :=
  ExprTree.isSubtree_child_of_mem (by simp)

/-- The right factor of a product is structurally contained in the product. -/
theorem structurallyContained_mul_right (u v : Expr) :
    structurallyContained v (.mul u v) :=
  ExprTree.isSubtree_child_of_mem (by simp)

/-- The left summand of a sum is structurally contained in the sum. -/
theorem structurallyContained_add_left (u v : Expr) :
    structurallyContained u (.add u v) :=
  ExprTree.isSubtree_child_of_mem (by simp)

/-- The right summand of a sum is structurally contained in the sum. -/
theorem structurallyContained_add_right (u v : Expr) :
    structurallyContained v (.add u v) :=
  ExprTree.isSubtree_child_of_mem (by simp)

/-- Any structurally contained expression has depth at most that of the enclosing expression. -/
theorem depth_le_of_structurallyContained {c p : Expr} (h : structurallyContained c p) :
    c.depth ≤ p.depth := by
  simpa [structurallyContained_def] using ExprTree.depth_le_of_isSubtree h

private theorem size_le_of_subtreeAt {p c : Expr} {path : List ℕ}
    (h : p.toTree.subtreeAt path = some c.toTree) : c.size ≤ p.size := by
  induction p generalizing path with
  | var =>
      cases path with
      | nil =>
          simp only [Expr.toTree_var, ExprTree.subtreeAt_nil, Option.some.injEq] at h
          have hc : Expr.var = c := Expr.toTree_injective h
          subst hc; exact le_rfl
      | cons i rest => simp at h
  | const k =>
      cases path with
      | nil =>
          simp only [Expr.toTree_const, ExprTree.subtreeAt_nil, Option.some.injEq] at h
          have hc : Expr.const k = c := Expr.toTree_injective h
          subst hc; exact le_rfl
      | cons i rest => simp at h
  | basis b arg ih =>
      cases path with
      | nil =>
          simp only [Expr.toTree_basis, ExprTree.subtreeAt_nil, Option.some.injEq] at h
          have hc : Expr.basis b arg = c := Expr.toTree_injective h
          subst hc; exact le_rfl
      | cons i rest =>
          cases i with
          | zero =>
              simp only [Expr.toTree_basis, ExprTree.subtreeAt_node_cons, List.getElem?_cons_zero,
                Option.bind_some] at h
              have hle := ih h
              simp only [Expr.size_basis]
              omega
          | succ j =>
              simp only [Expr.toTree_basis, ExprTree.subtreeAt_node_cons, List.getElem?_cons_succ,
                List.getElem?_nil, Option.bind_none] at h
              cases h
  | mul u v ihu ihv =>
      cases path with
      | nil =>
          simp only [Expr.toTree_mul, ExprTree.subtreeAt_nil, Option.some.injEq] at h
          have hc : Expr.mul u v = c := Expr.toTree_injective h
          subst hc; exact le_rfl
      | cons i rest =>
          cases i with
          | zero =>
              simp only [Expr.toTree_mul, ExprTree.subtreeAt_node_cons, List.getElem?_cons_zero,
                Option.bind_some] at h
              have hle := ihu h
              simp only [Expr.size_mul]
              omega
          | succ j =>
              cases j with
              | zero =>
                  simp only [Expr.toTree_mul, ExprTree.subtreeAt_node_cons,
                    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some] at h
                  have hle := ihv h
                  simp only [Expr.size_mul]
                  omega
              | succ k =>
                  simp only [Expr.toTree_mul, ExprTree.subtreeAt_node_cons,
                    List.getElem?_cons_succ, List.getElem?_nil, Option.bind_none] at h
                  cases h
  | add u v ihu ihv =>
      cases path with
      | nil =>
          simp only [Expr.toTree_add, ExprTree.subtreeAt_nil, Option.some.injEq] at h
          have hc : Expr.add u v = c := Expr.toTree_injective h
          subst hc; exact le_rfl
      | cons i rest =>
          cases i with
          | zero =>
              simp only [Expr.toTree_add, ExprTree.subtreeAt_node_cons, List.getElem?_cons_zero,
                Option.bind_some] at h
              have hle := ihu h
              simp only [Expr.size_add]
              omega
          | succ j =>
              cases j with
              | zero =>
                  simp only [Expr.toTree_add, ExprTree.subtreeAt_node_cons,
                    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some] at h
                  have hle := ihv h
                  simp only [Expr.size_add]
                  omega
              | succ k =>
                  simp only [Expr.toTree_add, ExprTree.subtreeAt_node_cons,
                    List.getElem?_cons_succ, List.getElem?_nil, Option.bind_none] at h
                  cases h

/-- Any structurally contained expression has syntactic size at most that of the enclosing
expression. -/
theorem size_le_of_structurallyContained {c p : Expr} (h : structurallyContained c p) :
    c.size ≤ p.size := by
  rw [structurallyContained_def, ExprTree.isSubtree_def] at h
  obtain ⟨path, hpath⟩ := h
  exact size_le_of_subtreeAt hpath

/-! ## Solution Containment -/

namespace Expr

/-- Additive terms appearing in an expression, collecting sums and their top-level summands. -/
def terms : Expr → List Expr
  | .add u v => .add u v :: (u.terms ++ v.terms)
  | e => [e]

/-- Equational characterization of `Expr.terms`. -/
theorem terms_def (e : Expr) :
    e.terms = match e with
      | .add u v => .add u v :: (u.terms ++ v.terms)
      | .var => [.var]
      | .const c => [.const c]
      | .basis b a => [.basis b a]
      | .mul u v => [.mul u v] := by
  cases e <;> rfl

/-- Additive terms of `Expr.var`. -/
@[simp] theorem terms_var : terms .var = [.var] := rfl

/-- Additive terms of `Expr.const c`. -/
@[simp] theorem terms_const (c : ℝ) : terms (.const c) = [.const c] := rfl

/-- Additive terms of `Expr.basis b a`. -/
@[simp] theorem terms_basis (b : BasisFn) (a : Expr) : terms (.basis b a) = [.basis b a] := rfl

/-- Additive terms of `Expr.mul u v`. -/
@[simp] theorem terms_mul (u v : Expr) : terms (.mul u v) = [.mul u v] := rfl

/-- Additive terms of `Expr.add u v`. -/
@[simp] theorem terms_add (u v : Expr) :
    terms (.add u v) = .add u v :: (u.terms ++ v.terms) := rfl

/-- Every expression appears among its own additive terms. -/
@[simp] theorem mem_terms_self (e : Expr) : e ∈ e.terms := by
  cases e <;> simp

/-- Terms of the left summand belong to the terms of the sum. -/
theorem mem_terms_add_left {e u : Expr} (v : Expr) (h : e ∈ u.terms) :
    e ∈ (Expr.add u v).terms := by
  simp [h]

/-- Terms of the right summand belong to the terms of the sum. -/
theorem mem_terms_add_right (u : Expr) {e v : Expr} (h : e ∈ v.terms) :
    e ∈ (Expr.add u v).terms := by
  simp [h]

/-- Multiplicative factors extracted from an expression (descending across additive terms and
collecting direct product factors together with recursive factors). -/
def factors : Expr → List Expr
  | .mul u v => .mul u v :: u :: v :: (u.factors ++ v.factors)
  | .add u v => u.factors ++ v.factors
  | e => [e]

/-- Equational characterization of `Expr.factors`. -/
theorem factors_def (e : Expr) :
    e.factors = match e with
      | .mul u v => .mul u v :: u :: v :: (u.factors ++ v.factors)
      | .add u v => u.factors ++ v.factors
      | .var => [.var]
      | .const c => [.const c]
      | .basis b a => [.basis b a] := by
  cases e <;> rfl

/-- Multiplicative factors of `Expr.var`. -/
@[simp] theorem factors_var : factors .var = [.var] := rfl

/-- Multiplicative factors of `Expr.const c`. -/
@[simp] theorem factors_const (c : ℝ) : factors (.const c) = [.const c] := rfl

/-- Multiplicative factors of `Expr.basis b a`. -/
@[simp] theorem factors_basis (b : BasisFn) (a : Expr) :
    factors (.basis b a) = [.basis b a] := rfl

/-- Multiplicative factors of `Expr.mul u v`. -/
@[simp] theorem factors_mul (u v : Expr) :
    factors (.mul u v) = .mul u v :: u :: v :: (u.factors ++ v.factors) := rfl

/-- Multiplicative factors of `Expr.add u v`. -/
@[simp] theorem factors_add (u v : Expr) :
    factors (.add u v) = u.factors ++ v.factors := rfl

/-- Direct left factor membership for `Expr.mul`. -/
theorem mem_factors_mul_left (u v : Expr) : u ∈ (Expr.mul u v).factors := by
  simp

/-- Direct right factor membership for `Expr.mul`. -/
theorem mem_factors_mul_right (u v : Expr) : v ∈ (Expr.mul u v).factors := by
  simp

/-- Factors of the left summand belong to the factors of the sum. -/
theorem mem_factors_add_left {e u : Expr} (v : Expr) (h : e ∈ u.factors) :
    e ∈ (Expr.add u v).factors := by
  simp [h]

/-- Factors of the right summand belong to the factors of the sum. -/
theorem mem_factors_add_right (u : Expr) {e v : Expr} (h : e ∈ v.factors) :
    e ∈ (Expr.add u v).factors := by
  simp [h]

/-- Every expression appears in either its multiplicative factors or its additive terms. -/
theorem mem_factors_or_terms_self (e : Expr) : e ∈ e.factors ∨ e ∈ e.terms := by
  cases e <;> simp

end Expr

/-- Solution containment `σ(c) ⪯ σ(p)`: the symbolic derivative of `c` appears as a
multiplicative factor or additive term of the symbolic derivative of `p`. -/
def solContained (c p : Expr) : Prop :=
  c.deriv ∈ p.deriv.factors ∨ c.deriv ∈ p.deriv.terms

/-- Equational characterization of `solContained`. -/
theorem solContained_def (c p : Expr) :
    solContained c p ↔ c.deriv ∈ p.deriv.factors ∨ c.deriv ∈ p.deriv.terms :=
  Iff.rfl

/-- Solution containment is reflexive. -/
@[simp] theorem solContained_refl (e : Expr) : solContained e e :=
  Expr.mem_factors_or_terms_self e.deriv

/-- Solution containment holds for the chain rule child `g` of `b g`. -/
@[simp] theorem solContained_basis (b : BasisFn) (g : Expr) :
    solContained g (.basis b g) :=
  Or.inl (by simp [Expr.deriv_basis, Expr.factors_mul])

/-- Solution containment holds for the left factor of a product `u * v`. -/
@[simp] theorem solContained_mul_left (u v : Expr) : solContained u (.mul u v) :=
  Or.inl (by simp [Expr.deriv_mul])

/-- Solution containment holds for the right factor of a product `u * v`. -/
@[simp] theorem solContained_mul_right (u v : Expr) : solContained v (.mul u v) :=
  Or.inl (by simp [Expr.deriv_mul])

/-- Solution containment holds for the left summand of a sum `u + v`. -/
@[simp] theorem solContained_add_left (u v : Expr) : solContained u (.add u v) :=
  Or.inr (by simp [Expr.deriv_add])

/-- Solution containment holds for the right summand of a sum `u + v`. -/
@[simp] theorem solContained_add_right (u v : Expr) : solContained v (.add u v) :=
  Or.inr (by simp [Expr.deriv_add])

/-! ## Verifiable Decomposition Rules -/

/-- Calculus decomposition rule tags: chain rule, product rule, and sum rule. -/
inductive DecompRule : Type where
  | chain : DecompRule
  | product : DecompRule
  | sum : DecompRule
  deriving DecidableEq, Repr

/-- Syntactic parent-child relation induced by a calculus decomposition rule `r`. -/
def isRuleChild (r : DecompRule) (p c : Expr) : Prop :=
  match r with
  | .chain => ∃ b, p = .basis b c
  | .product => ∃ u v, p = .mul u v ∧ (c = u ∨ c = v)
  | .sum => ∃ u v, p = .add u v ∧ (c = u ∨ c = v)

/-- Equational characterization of `isRuleChild`. -/
theorem isRuleChild_def (r : DecompRule) (p c : Expr) :
    isRuleChild r p c ↔
      match r with
      | .chain => ∃ b, p = .basis b c
      | .product => ∃ u v, p = .mul u v ∧ (c = u ∨ c = v)
      | .sum => ∃ u v, p = .add u v ∧ (c = u ∨ c = v) :=
  Iff.rfl

/-- Characterization of `isRuleChild` for the chain rule. -/
@[simp] theorem isRuleChild_chain (p c : Expr) :
    isRuleChild .chain p c ↔ ∃ b, p = .basis b c :=
  Iff.rfl

/-- Characterization of `isRuleChild` for the product rule. -/
@[simp] theorem isRuleChild_product (p c : Expr) :
    isRuleChild .product p c ↔ ∃ u v, p = .mul u v ∧ (c = u ∨ c = v) :=
  Iff.rfl

/-- Characterization of `isRuleChild` for the sum rule. -/
@[simp] theorem isRuleChild_sum (p c : Expr) :
    isRuleChild .sum p c ↔ ∃ u v, p = .add u v ∧ (c = u ∨ c = v) :=
  Iff.rfl

/-- A basis application relates to its argument via `.chain`. -/
theorem isRuleChild_basis (b : BasisFn) (g : Expr) :
    isRuleChild .chain (.basis b g) g :=
  ⟨b, rfl⟩

/-- A product relates to its left factor via `.product`. -/
theorem isRuleChild_mul_left (u v : Expr) :
    isRuleChild .product (.mul u v) u :=
  ⟨u, v, rfl, Or.inl rfl⟩

/-- A product relates to its right factor via `.product`. -/
theorem isRuleChild_mul_right (u v : Expr) :
    isRuleChild .product (.mul u v) v :=
  ⟨u, v, rfl, Or.inr rfl⟩

/-- A sum relates to its left summand via `.sum`. -/
theorem isRuleChild_add_left (u v : Expr) :
    isRuleChild .sum (.add u v) u :=
  ⟨u, v, rfl, Or.inl rfl⟩

/-- A sum relates to its right summand via `.sum`. -/
theorem isRuleChild_add_right (u v : Expr) :
    isRuleChild .sum (.add u v) v :=
  ⟨u, v, rfl, Or.inr rfl⟩

/-- Every rule-derived child is structurally contained in its parent. -/
theorem isRuleChild_imp_structurallyContained {r : DecompRule} {p c : Expr}
    (h : isRuleChild r p c) : structurallyContained c p := by
  cases r with
  | chain =>
      obtain ⟨b, rfl⟩ := h
      exact structurallyContained_basis b c
  | product =>
      obtain ⟨u, v, rfl, rfl | rfl⟩ := h
      · exact structurallyContained_mul_left c v
      · exact structurallyContained_mul_right u c
  | sum =>
      obtain ⟨u, v, rfl, rfl | rfl⟩ := h
      · exact structurallyContained_add_left c v
      · exact structurallyContained_add_right u c

/-- Verifiable decomposition edge predicate encoding properties V1--V3, with strict depth
decrease `c.depth < p.depth` for `.chain` and `.product` and weak decrease `c.depth ≤ p.depth`
for `.sum`. -/
def isVerifiableEdge (p c : Expr) (r : DecompRule) : Prop :=
  (match r with
    | .chain | .product => c.depth < p.depth
    | .sum => c.depth ≤ p.depth) ∧
    solContained c p ∧ structurallyContained c p ∧ isRuleChild r p c

/-- Equational characterization of `isVerifiableEdge`. -/
theorem isVerifiableEdge_def (p c : Expr) (r : DecompRule) :
    isVerifiableEdge p c r ↔
      (match r with
        | .chain | .product => c.depth < p.depth
        | .sum => c.depth ≤ p.depth) ∧
        solContained c p ∧ structurallyContained c p ∧ isRuleChild r p c :=
  Iff.rfl

/-- Characterization of `isVerifiableEdge` for `.chain`. -/
theorem isVerifiableEdge_chain_iff (p c : Expr) :
    isVerifiableEdge p c .chain ↔
      c.depth < p.depth ∧ solContained c p ∧ structurallyContained c p ∧ isRuleChild .chain p c :=
  Iff.rfl

/-- Characterization of `isVerifiableEdge` for `.product`. -/
theorem isVerifiableEdge_product_iff (p c : Expr) :
    isVerifiableEdge p c .product ↔
      c.depth < p.depth ∧ solContained c p ∧ structurallyContained c p ∧ isRuleChild .product p c :=
  Iff.rfl

/-- Characterization of `isVerifiableEdge` for `.sum`. -/
theorem isVerifiableEdge_sum_iff (p c : Expr) :
    isVerifiableEdge p c .sum ↔
      c.depth ≤ p.depth ∧ solContained c p ∧ structurallyContained c p ∧ isRuleChild .sum p c :=
  Iff.rfl

/-- Weakly verifiable decomposition edge predicate relaxing V1 to `c.depth ≤ p.depth` for all
rules. -/
def isWeakVerifiableEdge (p c : Expr) (r : DecompRule) : Prop :=
  c.depth ≤ p.depth ∧ solContained c p ∧ structurallyContained c p ∧ isRuleChild r p c

/-- Equational characterization of `isWeakVerifiableEdge`. -/
theorem isWeakVerifiableEdge_def (p c : Expr) (r : DecompRule) :
    isWeakVerifiableEdge p c r ↔
      c.depth ≤ p.depth ∧ solContained c p ∧ structurallyContained c p ∧ isRuleChild r p c :=
  Iff.rfl

/-- Every strict verifiable edge is a weakly verifiable edge. -/
theorem isVerifiableEdge_imp_isWeakVerifiableEdge {p c : Expr} {r : DecompRule}
    (h : isVerifiableEdge p c r) : isWeakVerifiableEdge p c r := by
  rw [isVerifiableEdge_def] at h
  rw [isWeakVerifiableEdge_def]
  refine ⟨?_, h.2⟩
  cases r with
  | chain | product => exact le_of_lt h.1
  | sum => exact h.1

/-! ## Chain, Product, and Sum Rule Verification -/

/-- Chain rule decomposition satisfies V1--V3 for any basis function and inner expression. -/
theorem chain_rule_verifiable (b : BasisFn) (g : Expr) :
    isVerifiableEdge (.basis b g) g .chain := by
  rw [isVerifiableEdge_chain_iff]
  refine ⟨?_, solContained_basis b g, structurallyContained_basis b g, isRuleChild_basis b g⟩
  simp [Expr.depth_basis]

/-- Any composed basis expression with positive inner depth has depth at least `2`. -/
theorem chain_rule_depth_ge_two (b : BasisFn) {g : Expr} (hg : 0 < g.depth) :
    2 ≤ (Expr.basis b g).depth := by
  simp only [Expr.depth_basis]
  omega

/-- Product rule decomposition for the left factor always satisfies weak V1--V3 and strictly
reduces syntactic size. -/
theorem product_rule_weak_verifiable_left (u v : Expr) :
    isWeakVerifiableEdge (.mul u v) u .product ∧ u.size < (Expr.mul u v).size := by
  refine ⟨⟨?_, solContained_mul_left u v, structurallyContained_mul_left u v,
    isRuleChild_mul_left u v⟩, ?_⟩
  · simp [Expr.depth_mul]
  · simp only [Expr.size_mul]
    have hv := Expr.size_pos v
    omega

/-- Product rule decomposition for the right factor always satisfies weak V1--V3 and strictly
reduces syntactic size. -/
theorem product_rule_weak_verifiable_right (u v : Expr) :
    isWeakVerifiableEdge (.mul u v) v .product ∧ v.size < (Expr.mul u v).size := by
  refine ⟨⟨?_, solContained_mul_right u v, structurallyContained_mul_right u v,
    isRuleChild_mul_right u v⟩, ?_⟩
  · simp [Expr.depth_mul]
  · simp only [Expr.size_mul]
    have hu := Expr.size_pos u
    omega

/-- Strict V1 holds for the left factor `u` of `u * v` if and only if `u.depth < v.depth`. -/
theorem product_rule_strict_v1_iff_left (u v : Expr) :
    u.depth < (Expr.mul u v).depth ↔ u.depth < v.depth := by
  simp only [Expr.depth_mul, lt_max_iff, lt_self_iff_false, false_or]

/-- Strict V1 holds for the right factor `v` of `u * v` if and only if `v.depth < u.depth`. -/
theorem product_rule_strict_v1_iff_right (u v : Expr) :
    v.depth < (Expr.mul u v).depth ↔ v.depth < u.depth := by
  simp only [Expr.depth_mul, lt_max_iff, lt_self_iff_false, or_false]

/-- Both factors of a product `u * v` cannot simultaneously satisfy strict `.product`
verifiability. -/
theorem product_rule_not_both_strict (u v : Expr) :
    ¬ (isVerifiableEdge (.mul u v) u .product ∧ isVerifiableEdge (.mul u v) v .product) := by
  rintro ⟨hl, hr⟩
  rw [isVerifiableEdge_product_iff, product_rule_strict_v1_iff_left] at hl
  rw [isVerifiableEdge_product_iff, product_rule_strict_v1_iff_right] at hr
  omega

/-- Equal-depth product counterexample `sin(x) * exp(x)`: regular at `0` with non-vanishing
factor derivatives, yet neither factor satisfies strict `.product` verifiability. -/
theorem product_rule_counterexample_equal_depth :
    (0 : ℝ) ∈ exprEqualDepthProduct.domain ∧
      exprSinX.deriv.eval 0 ≠ 0 ∧
      exprExpX.deriv.eval 0 ≠ 0 ∧
      ¬ isVerifiableEdge exprEqualDepthProduct exprSinX .product ∧
      ¬ isVerifiableEdge exprEqualDepthProduct exprExpX .product := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change (0 : ℝ) ∈ (Expr.mul (.basis .sin .var) (.basis .exp .var)).domain
    simp
  · change ((Expr.basis .sin .var).deriv).eval 0 ≠ 0
    simp
  · change ((Expr.basis .exp .var).deriv).eval 0 ≠ 0
    simp
  · intro h
    rw [isVerifiableEdge_product_iff] at h
    have hlt := h.1
    rw [depth_exprSinX, depth_exprEqualDepthProduct] at hlt
    omega
  · intro h
    rw [isVerifiableEdge_product_iff] at h
    have hlt := h.1
    rw [depth_exprExpX, depth_exprEqualDepthProduct] at hlt
    omega

/-- Compositional product counterexample `sin(x^2) * exp(x)`: regular at `1` with non-vanishing
factor derivatives; the shallower factor `exp(x)` satisfies strict `.product` verifiability while
the deeper compositional factor `sin(x^2)` violates strict V1. -/
theorem product_rule_counterexample_fig1 :
    (1 : ℝ) ∈ exprFig1Product.domain ∧
      exprSinXSq.deriv.eval 1 ≠ 0 ∧
      exprExpX.deriv.eval 1 ≠ 0 ∧
      isVerifiableEdge exprFig1Product exprExpX .product ∧
      ¬ isVerifiableEdge exprFig1Product exprSinXSq .product := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [domain_exprFig1Product]
    trivial
  · change ((Expr.basis .sin (.basis (.pow 2) .var)).deriv).eval 1 ≠ 0
    simp only [Expr.deriv_basis, BasisFn.derivFactor_sin, BasisFn.derivFactor_pow,
      Expr.deriv_var, Expr.eval_mul, Expr.eval_basis, Expr.eval_const, Expr.eval_var,
      BasisFn.eval_cos, BasisFn.eval_pow, one_zpow, mul_one, Int.cast_ofNat]
    have hmem : (1 : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      have hpi := Real.pi_gt_three
      constructor <;> linarith
    have hcos : Real.cos 1 ≠ 0 := (Real.cos_pos_of_mem_Ioo hmem).ne'
    exact mul_ne_zero hcos (by norm_num)
  · change ((Expr.basis .exp .var).deriv).eval 1 ≠ 0
    simp
  · rw [isVerifiableEdge_product_iff]
    refine ⟨?_, solContained_mul_right exprSinXSq exprExpX,
      structurallyContained_mul_right exprSinXSq exprExpX,
      isRuleChild_mul_right exprSinXSq exprExpX⟩
    rw [depth_exprExpX, depth_exprFig1Product]
    omega
  · intro h
    rw [isVerifiableEdge_product_iff] at h
    have hlt := h.1
    rw [depth_exprSinXSq, depth_exprFig1Product] at hlt
    omega

/-- Sum rule decomposition for the left summand satisfies V1--V3 and strictly reduces syntactic
size. -/
theorem sum_rule_verifiable_left (u v : Expr) :
    isVerifiableEdge (.add u v) u .sum ∧ u.size < (Expr.add u v).size := by
  refine ⟨⟨?_, solContained_add_left u v, structurallyContained_add_left u v,
    isRuleChild_add_left u v⟩, ?_⟩
  · simp [Expr.depth_add]
  · simp only [Expr.size_add]
    have hv := Expr.size_pos v
    omega

/-- Sum rule decomposition for the right summand satisfies V1--V3 and strictly reduces syntactic
size. -/
theorem sum_rule_verifiable_right (u v : Expr) :
    isVerifiableEdge (.add u v) v .sum ∧ v.size < (Expr.add u v).size := by
  refine ⟨⟨?_, solContained_add_right u v, structurallyContained_add_right u v,
    isRuleChild_add_right u v⟩, ?_⟩
  · simp [Expr.depth_add]
  · simp only [Expr.size_add]
    have hu := Expr.size_pos u
    omega

end Papers.arxiv_2602_07559
