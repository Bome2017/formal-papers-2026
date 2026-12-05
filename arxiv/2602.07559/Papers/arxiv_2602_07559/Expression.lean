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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Expression Syntax, Trees, Nesting Depth, and Difficulty Partitions

This module formalizes the symbolic differentiation problem space, expression trees, nesting depth
measure, and difficulty level partition for `arXiv:2602.07559v1` (`VerifyRL.tex`).

## Main declarations

- `BasisFn`: primitive unary basis functions (`sin`, `cos`, `exp`, `log`, `tan`, `pow n`), with
  real semantics (`BasisFn.eval`), open regularity domains (`BasisFn.domain`,
  `BasisFn.isOpen_domain`), and continuity (`BasisFn.continuousOn_eval`).
- `Expr`: abstract syntax of expressions built from variables, real constants, basis applications,
  products, and sums, with real evaluation (`Expr.eval`), open regularity domains (`Expr.domain`,
  `Expr.isOpen_domain`, `Expr.continuousOn_eval`), nesting depth (`Expr.depth`), syntactic size
  (`Expr.size`), and variable substitution (`Expr.comp`).
- `ExprLabel`, `ExprTree`, `Expr.toTree`, `ExprTree.depth`, `ExprTree.subtreeAt`,
  `ExprTree.IsSubtree`: rose-tree representation of expressions, tree nesting depth agreeing with
  expression depth (`ExprTree.depth_toTree`), injectivity (`Expr.toTree_injective`), and subtree
  reachability.
- `difficultyPartition`, `inDifficultyLevels`: depth-based difficulty classes `D_1` through `D_5`.
- Concrete benchmark expressions (`exprXSq` through `exprSumDepth2`) with verified depth and domain
  witnesses.

## Source correspondence

- Section 3.1 (`sec:problem`): `BasisFn`, `Expr`, `Expr.eval`, `Expr.domain`, `Expr.comp`.
- Definition 1 (`def:expr_tree`): `ExprLabel`, `ExprTree`, `Expr.toTree`.
- Definition 2 (`def:depth`): `Expr.depth`, `ExprTree.depth`, `ExprTree.depth_toTree`.
- Definition 3 (`def:difficulty`): `difficultyPartition`, `inDifficultyLevels`, and `D_1`--`D_5`
  benchmark expressions (plus Figure 1, Table 1, and Table 2 benchmarks).

## Formalization Notes

None in Section 3.1; every expression's regularity domain `Expr.domain` is tracked explicitly as an
open subset of `ℝ` on which `Expr.eval` is continuous (handling `log`, `tan`, and negative integer
powers cleanly).
-/

@[expose] public section

namespace Papers.arxiv_2602_07559

/-! ## Basis Functions -/

/-- Primitive unary basis functions forming the function basis for symbolic expressions:
`sin`, `cos`, `exp`, `log`, `tan`, and integer power maps `x ↦ x ^ n`. -/
inductive BasisFn : Type where
  | sin : BasisFn
  | cos : BasisFn
  | exp : BasisFn
  | log : BasisFn
  | tan : BasisFn
  | pow (n : ℤ) : BasisFn
  deriving DecidableEq, Repr

namespace BasisFn

/-- Real-valued semantics of a basis function. -/
noncomputable def eval : BasisFn → ℝ → ℝ
  | .sin, x => Real.sin x
  | .cos, x => Real.cos x
  | .exp, x => Real.exp x
  | .log, x => Real.log x
  | .tan, x => Real.tan x
  | .pow n, x => x ^ n

/-- Equational characterization of `BasisFn.eval`. -/
theorem eval_def (b : BasisFn) (x : ℝ) :
    b.eval x = match b with
      | .sin => Real.sin x
      | .cos => Real.cos x
      | .exp => Real.exp x
      | .log => Real.log x
      | .tan => Real.tan x
      | .pow n => x ^ n := by
  cases b <;> rfl

/-- Evaluation of `BasisFn.sin`. -/
@[simp] theorem eval_sin (x : ℝ) : eval .sin x = Real.sin x := rfl
/-- Evaluation of `BasisFn.cos`. -/
@[simp] theorem eval_cos (x : ℝ) : eval .cos x = Real.cos x := rfl
/-- Evaluation of `BasisFn.exp`. -/
@[simp] theorem eval_exp (x : ℝ) : eval .exp x = Real.exp x := rfl
/-- Evaluation of `BasisFn.log`. -/
@[simp] theorem eval_log (x : ℝ) : eval .log x = Real.log x := rfl
/-- Evaluation of `BasisFn.tan`. -/
@[simp] theorem eval_tan (x : ℝ) : eval .tan x = Real.tan x := rfl
/-- Evaluation of `BasisFn.pow n`. -/
@[simp] theorem eval_pow (n : ℤ) (x : ℝ) : eval (.pow n) x = x ^ n := rfl

/-- Natural open domain of regularity of a basis function on `ℝ`. -/
def domain : BasisFn → Set ℝ
  | .sin => Set.univ
  | .cos => Set.univ
  | .exp => Set.univ
  | .log => Set.Ioi 0
  | .tan => {y : ℝ | Real.cos y ≠ 0}
  | .pow n => if 0 ≤ n then Set.univ else {y : ℝ | y ≠ 0}

/-- Equational characterization of `BasisFn.domain`. -/
theorem domain_def (b : BasisFn) :
    b.domain = match b with
      | .sin => Set.univ
      | .cos => Set.univ
      | .exp => Set.univ
      | .log => Set.Ioi 0
      | .tan => {y : ℝ | Real.cos y ≠ 0}
      | .pow n => if 0 ≤ n then Set.univ else {y : ℝ | y ≠ 0} := by
  cases b <;> rfl

/-- Domain of `BasisFn.sin`. -/
@[simp] theorem domain_sin : domain .sin = Set.univ := rfl
/-- Domain of `BasisFn.cos`. -/
@[simp] theorem domain_cos : domain .cos = Set.univ := rfl
/-- Domain of `BasisFn.exp`. -/
@[simp] theorem domain_exp : domain .exp = Set.univ := rfl
/-- Domain of `BasisFn.log`. -/
@[simp] theorem domain_log : domain .log = Set.Ioi 0 := rfl
/-- Domain of `BasisFn.tan`. -/
@[simp] theorem domain_tan : domain .tan = {y : ℝ | Real.cos y ≠ 0} := rfl
/-- Domain of `BasisFn.pow n`. -/
@[simp] theorem domain_pow (n : ℤ) :
    domain (.pow n) = if 0 ≤ n then Set.univ else {y : ℝ | y ≠ 0} := rfl

/-- Every basis function's regularity domain is an open subset of `ℝ`. -/
theorem isOpen_domain (b : BasisFn) : IsOpen b.domain := by
  cases b with
  | sin | cos | exp => exact isOpen_univ
  | log => exact isOpen_Ioi
  | tan => exact isOpen_ne.preimage Real.continuous_cos
  | pow n =>
      dsimp only [domain]
      split_ifs
      · exact isOpen_univ
      · exact isOpen_ne

/-- Every basis function is continuous on its regularity domain. -/
theorem continuousOn_eval (b : BasisFn) : ContinuousOn b.eval b.domain := by
  cases b with
  | sin => exact Real.continuous_sin.continuousOn
  | cos => exact Real.continuous_cos.continuousOn
  | exp => exact Real.continuous_exp.continuousOn
  | log =>
      intro y hy
      exact (Real.hasDerivAt_log (ne_of_gt hy)).continuousAt.continuousWithinAt
  | tan =>
      intro y hy
      exact (Real.continuousAt_tan.mpr hy).continuousWithinAt
  | pow n =>
      dsimp only [domain]
      split_ifs with hn
      · have heval : (pow n).eval = fun x : ℝ ↦ x ^ n.toNat := by
          ext x
          rw [eval_pow, ← zpow_natCast, Int.toNat_of_nonneg hn]
        rw [heval]
        exact (continuous_pow n.toNat).continuousOn
      · intro y hy
        exact (continuousAt_zpow₀ y n (Or.inl hy)).continuousWithinAt

end BasisFn

/-! ## Expression Syntax, Semantics, Depth, and Composition -/

/-- Symbolic expressions generated from the indeterminate `var`, real constants, unary basis
function applications, products, and sums. -/
inductive Expr : Type where
  | var : Expr
  | const (c : ℝ) : Expr
  | basis (b : BasisFn) (arg : Expr) : Expr
  | mul (lhs rhs : Expr) : Expr
  | add (lhs rhs : Expr) : Expr

namespace Expr

/-- Real-valued function represented by an `Expr`. -/
noncomputable def eval : Expr → ℝ → ℝ
  | .var, x => x
  | .const c, _ => c
  | .basis b arg, x => b.eval (arg.eval x)
  | .mul lhs rhs, x => lhs.eval x * rhs.eval x
  | .add lhs rhs, x => lhs.eval x + rhs.eval x

/-- Equational characterization of `Expr.eval`. -/
theorem eval_def (e : Expr) (x : ℝ) :
    e.eval x = match e with
      | .var => x
      | .const c => c
      | .basis b arg => b.eval (arg.eval x)
      | .mul lhs rhs => lhs.eval x * rhs.eval x
      | .add lhs rhs => lhs.eval x + rhs.eval x := by
  cases e <;> rfl

/-- Evaluation of `Expr.var`. -/
@[simp] theorem eval_var (x : ℝ) : eval .var x = x := rfl
/-- Evaluation of `Expr.const c`. -/
@[simp] theorem eval_const (c x : ℝ) : eval (.const c) x = c := rfl
/-- Evaluation of `Expr.basis b arg`. -/
@[simp] theorem eval_basis (b : BasisFn) (arg : Expr) (x : ℝ) :
    eval (.basis b arg) x = b.eval (arg.eval x) := rfl
/-- Evaluation of `Expr.mul lhs rhs`. -/
@[simp] theorem eval_mul (lhs rhs : Expr) (x : ℝ) :
    eval (.mul lhs rhs) x = lhs.eval x * rhs.eval x := rfl
/-- Evaluation of `Expr.add lhs rhs`. -/
@[simp] theorem eval_add (lhs rhs : Expr) (x : ℝ) :
    eval (.add lhs rhs) x = lhs.eval x + rhs.eval x := rfl

/-- Natural open domain of regularity of an `Expr` on `ℝ`, tracking where all subexpressions
lie inside their respective basis-function domains. -/
def domain : Expr → Set ℝ
  | .var => Set.univ
  | .const _ => Set.univ
  | .basis b arg => arg.domain ∩ {x : ℝ | arg.eval x ∈ b.domain}
  | .mul lhs rhs => lhs.domain ∩ rhs.domain
  | .add lhs rhs => lhs.domain ∩ rhs.domain

/-- Equational characterization of `Expr.domain`. -/
theorem domain_def (e : Expr) :
    e.domain = match e with
      | .var => Set.univ
      | .const _ => Set.univ
      | .basis b arg => arg.domain ∩ {x : ℝ | arg.eval x ∈ b.domain}
      | .mul lhs rhs => lhs.domain ∩ rhs.domain
      | .add lhs rhs => lhs.domain ∩ rhs.domain := by
  cases e <;> rfl

/-- Domain of `Expr.var`. -/
@[simp] theorem domain_var : domain .var = Set.univ := rfl
/-- Domain of `Expr.const c`. -/
@[simp] theorem domain_const (c : ℝ) : domain (.const c) = Set.univ := rfl
/-- Domain of `Expr.basis b arg`. -/
@[simp] theorem domain_basis (b : BasisFn) (arg : Expr) :
    domain (.basis b arg) = arg.domain ∩ {x : ℝ | arg.eval x ∈ b.domain} := rfl
/-- Domain of `Expr.mul lhs rhs`. -/
@[simp] theorem domain_mul (lhs rhs : Expr) :
    domain (.mul lhs rhs) = lhs.domain ∩ rhs.domain := rfl
/-- Domain of `Expr.add lhs rhs`. -/
@[simp] theorem domain_add (lhs rhs : Expr) :
    domain (.add lhs rhs) = lhs.domain ∩ rhs.domain := rfl

/-- Every expression evaluates to a continuous function on its regularity domain. -/
theorem continuousOn_eval (e : Expr) : ContinuousOn e.eval e.domain := by
  induction e with
  | var => exact continuousOn_id
  | const c => exact continuousOn_const
  | basis b arg ih =>
      exact b.continuousOn_eval.comp (ih.mono Set.inter_subset_left) fun _ hx ↦ hx.2
  | mul lhs rhs ihl ihr =>
      exact (ihl.mono Set.inter_subset_left).mul (ihr.mono Set.inter_subset_right)
  | add lhs rhs ihl ihr =>
      exact (ihl.mono Set.inter_subset_left).add (ihr.mono Set.inter_subset_right)

/-- Every expression's regularity domain is an open subset of `ℝ`. -/
theorem isOpen_domain (e : Expr) : IsOpen e.domain := by
  induction e with
  | var | const _ => exact isOpen_univ
  | basis b arg ih => exact arg.continuousOn_eval.isOpen_inter_preimage ih b.isOpen_domain
  | mul lhs rhs ihl ihr => exact ihl.inter ihr
  | add lhs rhs ihl ihr => exact ihl.inter ihr

/-- Nesting depth `δ(e)` of an expression: leaves have depth `0`, basis applications add `1`,
and products and sums take the maximum child depth. -/
def depth : Expr → ℕ
  | .var => 0
  | .const _ => 0
  | .basis _ arg => 1 + arg.depth
  | .mul lhs rhs => max lhs.depth rhs.depth
  | .add lhs rhs => max lhs.depth rhs.depth

/-- Equational characterization of `Expr.depth`. -/
theorem depth_def (e : Expr) :
    e.depth = match e with
      | .var => 0
      | .const _ => 0
      | .basis _ arg => 1 + arg.depth
      | .mul lhs rhs => max lhs.depth rhs.depth
      | .add lhs rhs => max lhs.depth rhs.depth := by
  cases e <;> rfl

/-- Depth of `Expr.var`. -/
@[simp] theorem depth_var : depth .var = 0 := rfl
/-- Depth of `Expr.const c`. -/
@[simp] theorem depth_const (c : ℝ) : depth (.const c) = 0 := rfl
/-- Depth of `Expr.basis b arg`. -/
@[simp] theorem depth_basis (b : BasisFn) (arg : Expr) :
    depth (.basis b arg) = 1 + arg.depth := rfl
/-- Depth of `Expr.mul lhs rhs`. -/
@[simp] theorem depth_mul (lhs rhs : Expr) :
    depth (.mul lhs rhs) = max lhs.depth rhs.depth := rfl
/-- Depth of `Expr.add lhs rhs`. -/
@[simp] theorem depth_add (lhs rhs : Expr) :
    depth (.add lhs rhs) = max lhs.depth rhs.depth := rfl

/-- Syntactic node count of an `Expr`. -/
def size : Expr → ℕ
  | .var => 1
  | .const _ => 1
  | .basis _ arg => 1 + arg.size
  | .mul lhs rhs => 1 + lhs.size + rhs.size
  | .add lhs rhs => 1 + lhs.size + rhs.size

/-- Equational characterization of `Expr.size`. -/
theorem size_def (e : Expr) :
    e.size = match e with
      | .var => 1
      | .const _ => 1
      | .basis _ arg => 1 + arg.size
      | .mul lhs rhs => 1 + lhs.size + rhs.size
      | .add lhs rhs => 1 + lhs.size + rhs.size := by
  cases e <;> rfl

/-- Size of `Expr.var`. -/
@[simp] theorem size_var : size .var = 1 := rfl
/-- Size of `Expr.const c`. -/
@[simp] theorem size_const (c : ℝ) : size (.const c) = 1 := rfl
/-- Size of `Expr.basis b arg`. -/
@[simp] theorem size_basis (b : BasisFn) (arg : Expr) :
    size (.basis b arg) = 1 + arg.size := rfl
/-- Size of `Expr.mul lhs rhs`. -/
@[simp] theorem size_mul (lhs rhs : Expr) :
    size (.mul lhs rhs) = 1 + lhs.size + rhs.size := rfl
/-- Size of `Expr.add lhs rhs`. -/
@[simp] theorem size_add (lhs rhs : Expr) :
    size (.add lhs rhs) = 1 + lhs.size + rhs.size := rfl

/-- Every expression has strictly positive syntactic size. -/
theorem size_pos (e : Expr) : 0 < e.size := by
  cases e <;> simp

/-- Boolean predicate checking whether the indeterminate `var` occurs syntactically in `e`. -/
def hasVar : Expr → Bool
  | .var => true
  | .const _ => false
  | .basis _ arg => arg.hasVar
  | .mul lhs rhs => lhs.hasVar || rhs.hasVar
  | .add lhs rhs => lhs.hasVar || rhs.hasVar

/-- Equational characterization of `Expr.hasVar`. -/
theorem hasVar_def (e : Expr) :
    e.hasVar = match e with
      | .var => true
      | .const _ => false
      | .basis _ arg => arg.hasVar
      | .mul lhs rhs => lhs.hasVar || rhs.hasVar
      | .add lhs rhs => lhs.hasVar || rhs.hasVar := by
  cases e <;> rfl

/-- `Expr.var` contains the indeterminate. -/
@[simp] theorem hasVar_var : hasVar .var = true := rfl
/-- `Expr.const c` does not contain the indeterminate. -/
@[simp] theorem hasVar_const (c : ℝ) : hasVar (.const c) = false := rfl
/-- `Expr.hasVar` on `Expr.basis`. -/
@[simp] theorem hasVar_basis (b : BasisFn) (arg : Expr) :
    hasVar (.basis b arg) = arg.hasVar := rfl
/-- `Expr.hasVar` on `Expr.mul`. -/
@[simp] theorem hasVar_mul (lhs rhs : Expr) :
    hasVar (.mul lhs rhs) = (lhs.hasVar || rhs.hasVar) := rfl
/-- `Expr.hasVar` on `Expr.add`. -/
@[simp] theorem hasVar_add (lhs rhs : Expr) :
    hasVar (.add lhs rhs) = (lhs.hasVar || rhs.hasVar) := rfl

/-- An expression with no occurrence of `var` evaluates to a constant function on `ℝ`. -/
theorem eval_eq_of_not_hasVar {e : Expr} (he : e.hasVar = false) (x y : ℝ) :
    e.eval x = e.eval y := by
  induction e with
  | var => simp at he
  | const c => rfl
  | basis b arg ih => simp only [hasVar_basis] at he; simp only [eval_basis, ih he]
  | mul lhs rhs ihl ihr =>
      simp only [hasVar_mul, Bool.or_eq_false_iff] at he; simp only [eval_mul, ihl he.1, ihr he.2]
  | add lhs rhs ihl ihr =>
      simp only [hasVar_add, Bool.or_eq_false_iff] at he; simp only [eval_add, ihl he.1, ihr he.2]

/-- Membership in the domain of a `var`-free expression is independent of the point. -/
theorem mem_domain_iff_of_not_hasVar {e : Expr} (he : e.hasVar = false) (x y : ℝ) :
    x ∈ e.domain ↔ y ∈ e.domain := by
  induction e with
  | var => simp at he
  | const c => simp
  | basis b arg ih =>
      simp only [hasVar_basis] at he
      simp only [domain_basis, Set.mem_inter_iff, Set.mem_ofPred_eq]
      rw [ih he, eval_eq_of_not_hasVar he x y]
  | mul lhs rhs ihl ihr =>
      simp only [hasVar_mul, Bool.or_eq_false_iff] at he
      simp only [domain_mul, Set.mem_inter_iff, ihl he.1, ihr he.2]
  | add lhs rhs ihl ihr =>
      simp only [hasVar_add, Bool.or_eq_false_iff] at he
      simp only [domain_add, Set.mem_inter_iff, ihl he.1, ihr he.2]

/-- Syntactic composition `f.comp g` substituting `g` for every occurrence of `var` in `f`. -/
def comp : Expr → Expr → Expr
  | .var, g => g
  | .const c, _ => .const c
  | .basis b arg, g => .basis b (arg.comp g)
  | .mul lhs rhs, g => .mul (lhs.comp g) (rhs.comp g)
  | .add lhs rhs, g => .add (lhs.comp g) (rhs.comp g)

/-- Equational characterization of `Expr.comp`. -/
theorem comp_def (f g : Expr) :
    f.comp g = match f with
      | .var => g
      | .const c => .const c
      | .basis b arg => .basis b (arg.comp g)
      | .mul lhs rhs => .mul (lhs.comp g) (rhs.comp g)
      | .add lhs rhs => .add (lhs.comp g) (rhs.comp g) := by
  cases f <;> rfl

/-- Composition with `Expr.var` on the left is the identity on expressions. -/
@[simp] theorem var_comp (g : Expr) : comp .var g = g := rfl
/-- Composition with `Expr.const c` on the left returns `.const c`. -/
@[simp] theorem comp_const (c : ℝ) (g : Expr) : comp (.const c) g = .const c := rfl
/-- Composition distributes over `Expr.basis`. -/
@[simp] theorem comp_basis (b : BasisFn) (arg g : Expr) :
    comp (.basis b arg) g = .basis b (arg.comp g) := rfl
/-- Composition distributes over `Expr.mul`. -/
@[simp] theorem comp_mul (lhs rhs g : Expr) :
    comp (.mul lhs rhs) g = .mul (lhs.comp g) (rhs.comp g) := rfl
/-- Composition distributes over `Expr.add`. -/
@[simp] theorem comp_add (lhs rhs g : Expr) :
    comp (.add lhs rhs) g = .add (lhs.comp g) (rhs.comp g) := rfl

/-- Composition with `Expr.var` on the right leaves every expression unchanged. -/
@[simp] theorem comp_var (f : Expr) : f.comp .var = f := by
  induction f with
  | var | const _ => rfl
  | basis _ _ ih => simp [ih]
  | mul _ _ ihl ihr | add _ _ ihl ihr => simp [ihl, ihr]

/-- Substituting into an expression with no `var` leaves the expression unchanged. -/
theorem comp_of_not_hasVar {f : Expr} (hf : f.hasVar = false) (g : Expr) : f.comp g = f := by
  induction f with
  | var => simp at hf
  | const c => rfl
  | basis _ _ ih => simp only [hasVar_basis] at hf; simp [ih hf]
  | mul _ _ ihl ihr =>
      simp only [hasVar_mul, Bool.or_eq_false_iff] at hf; simp [ihl hf.1, ihr hf.2]
  | add _ _ ihl ihr =>
      simp only [hasVar_add, Bool.or_eq_false_iff] at hf; simp [ihl hf.1, ihr hf.2]

/-- Expression composition is associative. -/
theorem comp_assoc (f g h : Expr) : (f.comp g).comp h = f.comp (g.comp h) := by
  induction f with
  | var | const _ => rfl
  | basis _ _ ih => simp [ih]
  | mul _ _ ihl ihr | add _ _ ihl ihr => simp [ihl, ihr]

/-- Semantic soundness of expression composition: `(f.comp g).eval x = f.eval (g.eval x)`. -/
theorem eval_comp (f g : Expr) (x : ℝ) : (f.comp g).eval x = f.eval (g.eval x) := by
  induction f with
  | var | const _ => rfl
  | basis _ _ ih => simp [ih]
  | mul _ _ ihl ihr | add _ _ ihl ihr => simp [ihl, ihr]

/-- If `x` lies in `g.domain` and `g.eval x` lies in `f.domain`, then `x` lies in
`(f.comp g).domain`. -/
theorem mem_domain_comp_of_mem {f g : Expr} {x : ℝ}
    (hg : x ∈ g.domain) (hf : g.eval x ∈ f.domain) :
    x ∈ (f.comp g).domain := by
  induction f with
  | var => exact hg
  | const c => trivial
  | basis b arg ih =>
      simp only [domain_basis, Set.mem_inter_iff, Set.mem_ofPred_eq] at hf ⊢
      exact ⟨ih hf.1, by simpa [eval_comp] using hf.2⟩
  | mul lhs rhs ihl ihr =>
      simp only [domain_mul, Set.mem_inter_iff] at hf ⊢; exact ⟨ihl hf.1, ihr hf.2⟩
  | add lhs rhs ihl ihr =>
      simp only [domain_add, Set.mem_inter_iff] at hf ⊢; exact ⟨ihl hf.1, ihr hf.2⟩

private theorem mem_domain_comp_bin {lhs rhs g : Expr} {x : ℝ}
    (hvar : (lhs.hasVar || rhs.hasVar) = true)
    (ihl : lhs.hasVar = true → (x ∈ (lhs.comp g).domain ↔ x ∈ g.domain ∧ g.eval x ∈ lhs.domain))
    (ihr : rhs.hasVar = true → (x ∈ (rhs.comp g).domain ↔ x ∈ g.domain ∧ g.eval x ∈ rhs.domain)) :
    (x ∈ (lhs.comp g).domain ∧ x ∈ (rhs.comp g).domain) ↔
      x ∈ g.domain ∧ (g.eval x ∈ lhs.domain ∧ g.eval x ∈ rhs.domain) := by
  simp only [Bool.or_eq_true] at hvar
  rcases hvar with hl | hr
  · by_cases hr' : rhs.hasVar = true
    · rw [ihl hl, ihr hr']; tauto
    · have hrFalse : rhs.hasVar = false := Bool.eq_false_iff.mpr hr'
      rw [comp_of_not_hasVar hrFalse g, ihl hl, mem_domain_iff_of_not_hasVar hrFalse x (g.eval x)]
      tauto
  · by_cases hl' : lhs.hasVar = true
    · rw [ihl hl', ihr hr]; tauto
    · have hlFalse : lhs.hasVar = false := Bool.eq_false_iff.mpr hl'
      rw [comp_of_not_hasVar hlFalse g, ihr hr, mem_domain_iff_of_not_hasVar hlFalse x (g.eval x)]
      tauto

/-- Domain characterization of `f.comp g` when the outer expression `f` depends syntactically on
the indeterminate `var`. -/
theorem mem_domain_comp {f g : Expr} (hf : f.hasVar = true) (x : ℝ) :
    x ∈ (f.comp g).domain ↔ x ∈ g.domain ∧ g.eval x ∈ f.domain := by
  induction f with
  | var => simp
  | const c => simp at hf
  | basis b arg ih =>
      simp only [hasVar_basis] at hf
      simp only [comp_basis, domain_basis, Set.mem_inter_iff, Set.mem_ofPred_eq,
        ih hf, eval_comp]
      tauto
  | mul lhs rhs ihl ihr => exact mem_domain_comp_bin hf ihl ihr
  | add lhs rhs ihl ihr => exact mem_domain_comp_bin hf ihl ihr

end Expr

/-! ## Expression Trees -/

/-- Node labels for expression trees: unary basis functions, multiplication, and addition. -/
inductive ExprLabel : Type where
  | basis (b : BasisFn) : ExprLabel
  | mul : ExprLabel
  | add : ExprLabel
  deriving DecidableEq, Repr

/-- Rose-tree representation of symbolic expressions, with leaves for `x` and real constants and
labelled internal nodes with ordered child lists. -/
inductive ExprTree : Type where
  | leafVar : ExprTree
  | leafConst (c : ℝ) : ExprTree
  | node (label : ExprLabel) (children : List ExprTree) : ExprTree

/-- Convert an abstract syntax expression `e : Expr` into its canonical `ExprTree`. -/
def Expr.toTree : Expr → ExprTree
  | .var => .leafVar
  | .const c => .leafConst c
  | .basis b arg => .node (.basis b) [arg.toTree]
  | .mul lhs rhs => .node .mul [lhs.toTree, rhs.toTree]
  | .add lhs rhs => .node .add [lhs.toTree, rhs.toTree]

namespace Expr

/-- Equational characterization of `Expr.toTree`. -/
theorem toTree_def (e : Expr) :
    e.toTree = match e with
      | .var => .leafVar
      | .const c => .leafConst c
      | .basis b arg => .node (.basis b) [arg.toTree]
      | .mul lhs rhs => .node .mul [lhs.toTree, rhs.toTree]
      | .add lhs rhs => .node .add [lhs.toTree, rhs.toTree] := by
  cases e <;> rfl

/-- Tree conversion of `Expr.var`. -/
@[simp] theorem toTree_var : toTree .var = .leafVar := rfl
/-- Tree conversion of `Expr.const c`. -/
@[simp] theorem toTree_const (c : ℝ) : toTree (.const c) = .leafConst c := rfl
/-- Tree conversion of `Expr.basis b arg`. -/
@[simp] theorem toTree_basis (b : BasisFn) (arg : Expr) :
    toTree (.basis b arg) = .node (.basis b) [arg.toTree] := rfl
/-- Tree conversion of `Expr.mul lhs rhs`. -/
@[simp] theorem toTree_mul (lhs rhs : Expr) :
    toTree (.mul lhs rhs) = .node .mul [lhs.toTree, rhs.toTree] := rfl
/-- Tree conversion of `Expr.add lhs rhs`. -/
@[simp] theorem toTree_add (lhs rhs : Expr) :
    toTree (.add lhs rhs) = .node .add [lhs.toTree, rhs.toTree] := rfl

/-- Injectivity of `Expr.toTree`. -/
theorem toTree_injective : Function.Injective Expr.toTree := by
  intro e₁ e₂ h
  induction e₁ generalizing e₂ with
  | var =>
      cases e₂ with
      | var => rfl
      | const _ | basis _ _ | mul _ _ | add _ _ => cases h
  | const c₁ =>
      cases e₂ with
      | const c₂ => simp only [toTree_const, ExprTree.leafConst.injEq] at h; rw [h]
      | var | basis _ _ | mul _ _ | add _ _ => cases h
  | basis b₁ a₁ ih =>
      cases e₂ with
      | basis b₂ a₂ =>
          simp only [toTree_basis, ExprTree.node.injEq, ExprLabel.basis.injEq,
            List.cons.injEq, and_true] at h
          exact congrArg₂ Expr.basis h.1 (ih h.2)
      | var | const _ | mul _ _ | add _ _ => cases h
  | mul l₁ r₁ ihl ihr =>
      cases e₂ with
      | mul l₂ r₂ =>
          simp only [toTree_mul, ExprTree.node.injEq, true_and, List.cons.injEq, and_true] at h
          exact congrArg₂ Expr.mul (ihl h.1) (ihr h.2)
      | var | const _ | basis _ _ | add _ _ => cases h
  | add l₁ r₁ ihl ihr =>
      cases e₂ with
      | add l₂ r₂ =>
          simp only [toTree_add, ExprTree.node.injEq, true_and, List.cons.injEq, and_true] at h
          exact congrArg₂ Expr.add (ihl h.1) (ihr h.2)
      | var | const _ | basis _ _ | mul _ _ => cases h

end Expr

namespace ExprTree

mutual
  /-- Nesting depth of an `ExprTree`, counting basis nodes on any root-to-leaf path. -/
  def depth : ExprTree → ℕ
    | .leafVar => 0
    | .leafConst _ => 0
    | .node (.basis _) children => 1 + maxDepth children
    | .node .mul children => maxDepth children
    | .node .add children => maxDepth children

  /-- Maximum nesting depth across a list of child expression trees (`0` on `[]`). -/
  def maxDepth : List ExprTree → ℕ
    | [] => 0
    | [t] => depth t
    | t :: ts => max (depth t) (maxDepth ts)
end

/-- Equational characterization of `ExprTree.depth`. -/
theorem depth_def (t : ExprTree) :
    t.depth = match t with
      | .leafVar => 0
      | .leafConst _ => 0
      | .node (.basis _) children => 1 + maxDepth children
      | .node .mul children => maxDepth children
      | .node .add children => maxDepth children := by
  cases t with | leafVar | leafConst _ => rfl | node lbl _ => cases lbl <;> rfl

/-- Equational characterization of `ExprTree.maxDepth`. -/
theorem maxDepth_def (ts : List ExprTree) :
    maxDepth ts = match ts with
      | [] => 0
      | [t] => t.depth
      | t :: u :: rest => max t.depth (maxDepth (u :: rest)) := by
  cases ts with | nil => rfl | cons _ rest => cases rest <;> rfl

/-- Depth of `ExprTree.leafVar`. -/
@[simp] theorem depth_leafVar : depth .leafVar = 0 := rfl
/-- Depth of `ExprTree.leafConst c`. -/
@[simp] theorem depth_leafConst (c : ℝ) : depth (.leafConst c) = 0 := rfl
/-- Depth of a basis-labelled `ExprTree.node`. -/
@[simp] theorem depth_node_basis (b : BasisFn) (ts : List ExprTree) :
    depth (.node (.basis b) ts) = 1 + maxDepth ts := rfl
/-- Depth of a multiplication `ExprTree.node`. -/
@[simp] theorem depth_node_mul (ts : List ExprTree) : depth (.node .mul ts) = maxDepth ts := rfl
/-- Depth of an addition `ExprTree.node`. -/
@[simp] theorem depth_node_add (ts : List ExprTree) : depth (.node .add ts) = maxDepth ts := rfl
/-- `ExprTree.maxDepth` on the empty list. -/
@[simp] theorem maxDepth_nil : maxDepth [] = 0 := rfl
/-- `ExprTree.maxDepth` on a singleton list. -/
@[simp] theorem maxDepth_singleton (t : ExprTree) : maxDepth [t] = t.depth := rfl
/-- `ExprTree.maxDepth` on a list of two or more elements. -/
@[simp] theorem maxDepth_cons_cons (t u : ExprTree) (ts : List ExprTree) :
    maxDepth (t :: u :: ts) = max t.depth (maxDepth (u :: ts)) := rfl

/-- Depth of a unary basis node `[t]`. -/
theorem depth_node_basis_singleton (b : BasisFn) (t : ExprTree) :
    depth (.node (.basis b) [t]) = 1 + t.depth := rfl
/-- Depth of a binary product node `[u, v]`. -/
theorem depth_node_mul_pair (u v : ExprTree) :
    depth (.node .mul [u, v]) = max u.depth v.depth := rfl
/-- Depth of a binary sum node `[u, v]`. -/
theorem depth_node_add_pair (u v : ExprTree) :
    depth (.node .add [u, v]) = max u.depth v.depth := rfl

private theorem foldl_max_eq_max_foldl (acc : ℕ) (xs : List ℕ) :
    xs.foldl max acc = max acc (xs.foldl max 0) := by
  induction xs generalizing acc with
  | nil => simp
  | cons y ys ih =>
      simp only [List.foldl_cons, Nat.zero_max]
      rw [ih (max acc y), ih y, max_assoc]

/-- `ExprTree.maxDepth` coincides with folding `max` over mapped child depths from `0`. -/
theorem maxDepth_eq_foldl (ts : List ExprTree) :
    maxDepth ts = (ts.map ExprTree.depth).foldl max 0 := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
      cases rest with
      | nil => simp
      | cons u us =>
          rw [maxDepth_cons_cons, ih]
          simp only [List.map_cons, List.foldl_cons, Nat.zero_max]
          rw [foldl_max_eq_max_foldl u.depth, foldl_max_eq_max_foldl (max t.depth u.depth),
            max_assoc]

/-- Depth of a multiplication node expressed via `List.foldl max 0`. -/
theorem depth_node_mul_eq_foldl (ts : List ExprTree) :
    depth (.node .mul ts) = (ts.map ExprTree.depth).foldl max 0 := maxDepth_eq_foldl ts
/-- Depth of an addition node expressed via `List.foldl max 0`. -/
theorem depth_node_add_eq_foldl (ts : List ExprTree) :
    depth (.node .add ts) = (ts.map ExprTree.depth).foldl max 0 := maxDepth_eq_foldl ts
/-- Depth of a basis node expressed via `List.foldl max 0`. -/
theorem depth_node_basis_eq_foldl (b : BasisFn) (ts : List ExprTree) :
    depth (.node (.basis b) ts) = 1 + (ts.map ExprTree.depth).foldl max 0 := by
  rw [depth_node_basis, maxDepth_eq_foldl]

/-- Every element of `ts` has depth at most `maxDepth ts`. -/
theorem le_maxDepth_of_mem {t : ExprTree} {ts : List ExprTree} (ht : t ∈ ts) :
    t.depth ≤ maxDepth ts := by
  induction ts with
  | nil => simp at ht
  | cons u rest ih =>
      cases rest with
      | nil =>
          simp only [List.mem_singleton] at ht
          subst ht; exact le_rfl
      | cons v us =>
          rw [maxDepth_cons_cons]
          rcases List.mem_cons.mp ht with rfl | hmem
          · exact le_max_left _ _
          · exact le_trans (ih hmem) (le_max_right _ _)

/-- Tree depth agrees with expression depth under `Expr.toTree`. -/
@[simp] theorem depth_toTree (e : Expr) : e.toTree.depth = e.depth := by
  induction e with
  | var | const _ => rfl
  | basis _ _ ih => simp [ih]
  | mul _ _ ihl ihr | add _ _ ihl ihr => simp [ihl, ihr]

/-- Navigate to the subtree at child-index path `path` inside an `ExprTree`. -/
def subtreeAt (t : ExprTree) (path : List ℕ) : Option ExprTree :=
  match path, t with
  | [], _ => some t
  | _ :: _, .leafVar => none
  | _ :: _, .leafConst _ => none
  | i :: rest, .node _ cs => (cs[i]?).bind (·.subtreeAt rest)

/-- Equational characterization of `ExprTree.subtreeAt`. -/
theorem subtreeAt_def (t : ExprTree) (path : List ℕ) :
    t.subtreeAt path = match path, t with
      | [], _ => some t
      | _ :: _, .leafVar => none
      | _ :: _, .leafConst _ => none
      | i :: rest, .node _ cs => (cs[i]?).bind (·.subtreeAt rest) := by
  cases path <;> cases t <;> rfl

/-- `ExprTree.subtreeAt` at the empty path returns the tree itself. -/
@[simp] theorem subtreeAt_nil (t : ExprTree) : t.subtreeAt [] = some t := rfl
/-- `ExprTree.subtreeAt` on `leafVar` with a nonempty path returns `none`. -/
@[simp] theorem subtreeAt_leafVar_cons (i : ℕ) (rest : List ℕ) :
    ExprTree.leafVar.subtreeAt (i :: rest) = none := rfl
/-- `ExprTree.subtreeAt` on `leafConst c` with a nonempty path returns `none`. -/
@[simp] theorem subtreeAt_leafConst_cons (c : ℝ) (i : ℕ) (rest : List ℕ) :
    (ExprTree.leafConst c).subtreeAt (i :: rest) = none := rfl
/-- `ExprTree.subtreeAt` on `node lbl cs` with a nonempty path descends into `cs[i]?`. -/
@[simp] theorem subtreeAt_node_cons (lbl : ExprLabel) (cs : List ExprTree)
    (i : ℕ) (rest : List ℕ) :
    (ExprTree.node lbl cs).subtreeAt (i :: rest) = (cs[i]?).bind (·.subtreeAt rest) := rfl

/-- Sequential path composition for `ExprTree.subtreeAt`. -/
theorem subtreeAt_append (t : ExprTree) (p q : List ℕ) :
    t.subtreeAt (p ++ q) = (t.subtreeAt p).bind (·.subtreeAt q) := by
  induction p generalizing t with
  | nil => simp
  | cons i rest ih =>
      cases t with
      | leafVar | leafConst _ => simp
      | node lbl cs =>
          simp only [List.cons_append, subtreeAt_node_cons]
          cases hci : cs[i]? with
          | none => simp
          | some child => simp [ih child]

/-- Structural subtree relation: `sub` appears at some path in `root`. -/
def IsSubtree (sub root : ExprTree) : Prop :=
  ∃ path : List ℕ, root.subtreeAt path = some sub

/-- Equational characterization of `ExprTree.IsSubtree`. -/
theorem isSubtree_def (sub root : ExprTree) :
    sub.IsSubtree root ↔ ∃ path : List ℕ, root.subtreeAt path = some sub := Iff.rfl

/-- Reflexivity of `ExprTree.IsSubtree`. -/
theorem isSubtree_refl (t : ExprTree) : t.IsSubtree t := ⟨[], rfl⟩

/-- Every direct child of an internal node is a subtree of that node. -/
theorem isSubtree_child_of_mem {lbl : ExprLabel} {cs : List ExprTree} {sub : ExprTree}
    (hmem : sub ∈ cs) : sub.IsSubtree (.node lbl cs) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
  exact ⟨[i], by simp [List.getElem?_eq_getElem hi]⟩

/-- Transitivity of `ExprTree.IsSubtree`. -/
theorem isSubtree_trans {a b c : ExprTree} (hab : a.IsSubtree b) (hbc : b.IsSubtree c) :
    a.IsSubtree c := by
  obtain ⟨p, hp⟩ := hbc
  obtain ⟨q, hq⟩ := hab
  exact ⟨p ++ q, by rw [subtreeAt_append, hp, Option.bind_some, hq]⟩

/-- Any tree reached via `ExprTree.subtreeAt` has depth at most that of the root. -/
theorem depth_le_of_subtreeAt {root sub : ExprTree} {path : List ℕ}
    (h : root.subtreeAt path = some sub) : sub.depth ≤ root.depth := by
  induction path generalizing root with
  | nil =>
      simp only [subtreeAt_nil, Option.some.injEq] at h; subst h; exact le_rfl
  | cons i rest ih =>
      cases root with
      | leafVar | leafConst _ => simp at h
      | node lbl cs =>
          simp only [subtreeAt_node_cons] at h
          cases hci : cs[i]? with
          | none => simp [hci] at h
          | some child =>
              simp only [hci, Option.bind_some] at h
              have hchild : child.depth ≤ maxDepth cs :=
                le_maxDepth_of_mem (List.mem_of_getElem? hci)
              have hsub : sub.depth ≤ child.depth := ih h
              cases lbl with
              | basis _ => rw [depth_node_basis]; omega
              | mul => rw [depth_node_mul]; exact le_trans hsub hchild
              | add => rw [depth_node_add]; exact le_trans hsub hchild

/-- Every subtree has depth at most the depth of its enclosing tree. -/
theorem depth_le_of_isSubtree {sub root : ExprTree} (h : sub.IsSubtree root) :
    sub.depth ≤ root.depth := by
  obtain ⟨path, hpath⟩ := h; exact depth_le_of_subtreeAt hpath

end ExprTree

/-! ## Difficulty Partition -/

/-- The difficulty class `D_k = {p ∈ Expr | δ(p) = k}` of expressions with nesting depth `k`. -/
def difficultyPartition (k : ℕ) : Set Expr :=
  {p : Expr | p.depth = k}

/-- Equational characterization of `difficultyPartition`. -/
theorem difficultyPartition_def (k : ℕ) :
    difficultyPartition k = {p : Expr | p.depth = k} :=
  rfl

/-- Membership characterization for `difficultyPartition`. -/
@[simp] theorem mem_difficultyPartition (k : ℕ) (p : Expr) :
    p ∈ difficultyPartition k ↔ p.depth = k :=
  Iff.rfl

/-- Predicate expressing that an expression belongs to one of the five curriculum difficulty levels
`D_1` through `D_5`. -/
def inDifficultyLevels (p : Expr) : Prop :=
  p.depth ∈ ({1, 2, 3, 4, 5} : Finset ℕ)

/-- Equational characterization of `inDifficultyLevels`. -/
theorem inDifficultyLevels_def (p : Expr) :
    inDifficultyLevels p ↔ p.depth ∈ ({1, 2, 3, 4, 5} : Finset ℕ) :=
  Iff.rfl

/-- Disjunctive characterization of `inDifficultyLevels`. -/
theorem inDifficultyLevels_iff (p : Expr) :
    inDifficultyLevels p ↔
      p.depth = 1 ∨ p.depth = 2 ∨ p.depth = 3 ∨ p.depth = 4 ∨ p.depth = 5 := by
  simp [inDifficultyLevels]

/-- Equivalence between `inDifficultyLevels` and membership in one of `D_1` through `D_5`. -/
theorem inDifficultyLevels_iff_exists_mem (p : Expr) :
    inDifficultyLevels p ↔ ∃ k ∈ ({1, 2, 3, 4, 5} : Finset ℕ), p ∈ difficultyPartition k := by
  simp [inDifficultyLevels]

/-! ## Benchmark Expressions and Verified Depth/Domain Witnesses -/

/-- Benchmark expression `x^2` (level `D_1`). -/
def exprXSq : Expr := .basis (.pow 2) .var
/-- Benchmark expression `sin(x)` (level `D_1`). -/
def exprSinX : Expr := .basis .sin .var
/-- Benchmark expression `exp(x)` (level `D_1`). -/
def exprExpX : Expr := .basis .exp .var
/-- Benchmark expression `sin(x^2)` (level `D_2`). -/
def exprSinXSq : Expr := .basis .sin exprXSq
/-- Benchmark expression `cos(x^2)` (level `D_2`). -/
def exprCosXSq : Expr := .basis .cos exprXSq
/-- Benchmark expression `tan(x^2)` (level `D_2`). -/
def exprTanXSq : Expr := .basis .tan exprXSq
/-- Benchmark expression `sin(cos(x^2))` (level `D_3`). -/
def exprSinCosXSq : Expr := .basis .sin exprCosXSq
/-- Benchmark expression `cos(tan(x^2))` (level `D_3`). -/
def exprCosTanXSq : Expr := .basis .cos exprTanXSq
/-- Benchmark expression `sin(cos(tan(x^2)))` (level `D_4`). -/
def exprSinCosTanXSq : Expr := .basis .sin exprCosTanXSq
/-- Benchmark expression `sin(cos(exp(log(x^2))))` (level `D_5`). -/
def exprSinCosExpLogXSq : Expr := .basis .sin (.basis .cos (.basis .exp (.basis .log exprXSq)))
/-- Benchmark product expression `sin(x^2) * exp(x)` from the framework diagram (level `D_2`). -/
def exprFig1Product : Expr := .mul exprSinXSq exprExpX
/-- Benchmark equal-depth product expression `sin(x) * exp(x)` (level `D_1`). -/
def exprEqualDepthProduct : Expr := .mul exprSinX exprExpX
/-- Benchmark sum expression `sin(x^2) + cos(x^2)` (level `D_2`). -/
def exprSumDepth2 : Expr := .add exprSinXSq exprCosXSq

/-- Nesting depth of `exprXSq` is `1`. -/
@[simp] theorem depth_exprXSq : exprXSq.depth = 1 := rfl
/-- `exprXSq` belongs to `D_1`. -/
theorem mem_difficultyPartition_exprXSq : exprXSq ∈ difficultyPartition 1 := rfl
/-- `exprXSq` lies in the five-level curriculum range. -/
theorem inDifficultyLevels_exprXSq : inDifficultyLevels exprXSq := by simp [inDifficultyLevels]
/-- Nesting depth of `exprSinX` is `1`. -/
@[simp] theorem depth_exprSinX : exprSinX.depth = 1 := rfl
/-- Nesting depth of `exprExpX` is `1`. -/
@[simp] theorem depth_exprExpX : exprExpX.depth = 1 := rfl
/-- Nesting depth of `exprSinXSq` is `2`. -/
@[simp] theorem depth_exprSinXSq : exprSinXSq.depth = 2 := rfl
/-- `exprSinXSq` belongs to `D_2`. -/
theorem mem_difficultyPartition_exprSinXSq : exprSinXSq ∈ difficultyPartition 2 := rfl
/-- Nesting depth of `exprCosXSq` is `2`. -/
@[simp] theorem depth_exprCosXSq : exprCosXSq.depth = 2 := rfl
/-- Nesting depth of `exprTanXSq` is `2`. -/
@[simp] theorem depth_exprTanXSq : exprTanXSq.depth = 2 := rfl
/-- Nesting depth of `exprSinCosXSq` is `3`. -/
@[simp] theorem depth_exprSinCosXSq : exprSinCosXSq.depth = 3 := rfl
/-- `exprSinCosXSq` belongs to `D_3`. -/
theorem mem_difficultyPartition_exprSinCosXSq : exprSinCosXSq ∈ difficultyPartition 3 := rfl
/-- Nesting depth of `exprCosTanXSq` is `3`. -/
@[simp] theorem depth_exprCosTanXSq : exprCosTanXSq.depth = 3 := rfl
/-- Nesting depth of `exprSinCosTanXSq` is `4`. -/
@[simp] theorem depth_exprSinCosTanXSq : exprSinCosTanXSq.depth = 4 := rfl
/-- `exprSinCosTanXSq` belongs to `D_4`. -/
theorem mem_difficultyPartition_exprSinCosTanXSq : exprSinCosTanXSq ∈ difficultyPartition 4 := rfl
/-- `exprSinCosTanXSq` lies in the five-level curriculum range. -/
theorem inDifficultyLevels_exprSinCosTanXSq : inDifficultyLevels exprSinCosTanXSq := by
  simp [inDifficultyLevels]
/-- Nesting depth of `exprSinCosExpLogXSq` is `5`. -/
@[simp] theorem depth_exprSinCosExpLogXSq : exprSinCosExpLogXSq.depth = 5 := rfl
/-- `exprSinCosExpLogXSq` belongs to `D_5`. -/
theorem mem_difficultyPartition_exprSinCosExpLogXSq :
    exprSinCosExpLogXSq ∈ difficultyPartition 5 := rfl
/-- `exprSinCosExpLogXSq` lies in the five-level curriculum range. -/
theorem inDifficultyLevels_exprSinCosExpLogXSq : inDifficultyLevels exprSinCosExpLogXSq := by
  simp [inDifficultyLevels]
/-- Nesting depth of `exprFig1Product` is `2`. -/
@[simp] theorem depth_exprFig1Product : exprFig1Product.depth = 2 := rfl
/-- `exprFig1Product` belongs to `D_2`. -/
theorem mem_difficultyPartition_exprFig1Product : exprFig1Product ∈ difficultyPartition 2 := rfl
/-- Nesting depth of `exprEqualDepthProduct` is `1`. -/
@[simp] theorem depth_exprEqualDepthProduct : exprEqualDepthProduct.depth = 1 := rfl
/-- `exprEqualDepthProduct` belongs to `D_1`. -/
theorem mem_difficultyPartition_exprEqualDepthProduct :
    exprEqualDepthProduct ∈ difficultyPartition 1 := rfl
/-- Nesting depth of `exprSumDepth2` is `2`. -/
@[simp] theorem depth_exprSumDepth2 : exprSumDepth2.depth = 2 := rfl
/-- `exprSumDepth2` belongs to `D_2`. -/
theorem mem_difficultyPartition_exprSumDepth2 : exprSumDepth2 ∈ difficultyPartition 2 := rfl

/-- Equational characterization of `exprTanXSq`. -/
theorem exprTanXSq_def : exprTanXSq = .basis .tan exprXSq := rfl
/-- Equational characterization of `exprCosTanXSq`. -/
theorem exprCosTanXSq_def : exprCosTanXSq = .basis .cos exprTanXSq := rfl
/-- Equational characterization of `exprSinCosTanXSq`. -/
theorem exprSinCosTanXSq_def : exprSinCosTanXSq = .basis .sin exprCosTanXSq := rfl
/-- Equational characterization of `exprSinCosExpLogXSq`. -/
theorem exprSinCosExpLogXSq_def :
    exprSinCosExpLogXSq = .basis .sin (.basis .cos (.basis .exp (.basis .log exprXSq))) := rfl

/-- `1` lies in the regularity domain of `sin(cos(exp(log(x^2))))`. -/
theorem one_mem_domain_exprSinCosExpLogXSq : (1 : ℝ) ∈ exprSinCosExpLogXSq.domain := by
  simp [exprSinCosExpLogXSq, exprXSq]

/-- `0` does not lie in the regularity domain of `sin(cos(exp(log(x^2))))`. -/
theorem zero_not_mem_domain_exprSinCosExpLogXSq : (0 : ℝ) ∉ exprSinCosExpLogXSq.domain := by
  simp [exprSinCosExpLogXSq, exprXSq]

/-- `1 / 2` lies in the regularity domain of `sin(cos(tan(x^2)))`. -/
theorem half_mem_domain_exprSinCosTanXSq : (1 / 2 : ℝ) ∈ exprSinCosTanXSq.domain := by
  simp only [exprSinCosTanXSq, exprCosTanXSq, exprTanXSq, exprXSq,
    Expr.domain_basis, Expr.domain_var, BasisFn.domain_sin, BasisFn.domain_cos,
    BasisFn.domain_tan, BasisFn.domain_pow, Expr.eval_basis, Expr.eval_var,
    BasisFn.eval_pow, Set.mem_inter_iff, Set.mem_univ, Set.mem_ofPred_eq,
    true_and, and_true]
  constructor
  · simp
  · have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have hmem : ((1 / 2 : ℝ) ^ (2 : ℤ)) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      norm_num
      constructor <;> linarith
    exact (Real.cos_pos_of_mem_Ioo hmem).ne'

/-- `exprSinXSq` is everywhere regular on `ℝ`. -/
theorem domain_exprSinXSq : exprSinXSq.domain = Set.univ := by
  ext x; simp [exprSinXSq, exprXSq]

/-- `exprFig1Product` is everywhere regular on `ℝ`. -/
theorem domain_exprFig1Product : exprFig1Product.domain = Set.univ := by
  ext x; simp [exprFig1Product, exprSinXSq, exprExpX, exprXSq]

/-- `exprSumDepth2` is everywhere regular on `ℝ`. -/
theorem domain_exprSumDepth2 : exprSumDepth2.domain = Set.univ := by
  ext x; simp [exprSumDepth2, exprSinXSq, exprCosXSq, exprXSq]

/-- `exprXSq.toTree` is a subtree of `exprTanXSq.toTree`. -/
theorem toTree_exprXSq_isSubtree_exprTanXSq : exprXSq.toTree.IsSubtree exprTanXSq.toTree :=
  ExprTree.isSubtree_child_of_mem (by simp)

/-- `exprCosTanXSq.toTree` is a subtree of `exprSinCosTanXSq.toTree`. -/
theorem toTree_exprCosTanXSq_isSubtree_exprSinCosTanXSq :
    exprCosTanXSq.toTree.IsSubtree exprSinCosTanXSq.toTree :=
  ExprTree.isSubtree_child_of_mem (by simp)

/-- `exprSinXSq.toTree` is a subtree of `exprFig1Product.toTree`. -/
theorem toTree_exprSinXSq_isSubtree_exprFig1Product :
    exprSinXSq.toTree.IsSubtree exprFig1Product.toTree :=
  ExprTree.isSubtree_child_of_mem (by simp)

end Papers.arxiv_2602_07559
