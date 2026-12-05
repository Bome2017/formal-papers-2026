module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Adrian Göß,
"Clash of MINLP Relaxations: Piecewise Linear vs. Global Parabolic",
arXiv:2603.16505 (v1), https://arxiv.org/abs/2603.16505v1.
Original paper copyright (c) 2026 Adrian Göß, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Analysis.BoundedVariation.Polygonal.Basic
public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.IntegerProgramming.Basic

/-!
# Mixed-Integer Nonlinear Programming Formulations and Piecewise Linear Relaxations

Formalization of the optimization models, factorable expression trees, $\varepsilon$-relaxation
framework, and piecewise linear (PWL) incremental ($\delta$-) method from `arXiv:2603.16505v1`
(`problem.tex`, Sections 2.1–2.3), verified under standard Lean axioms.

## Main declarations and source correspondence

- **Interval length**: `Papers.arxiv_2603_16505.intervalLen`,
  `Papers.arxiv_2603_16505.intervalLen_of_le`,
  `Papers.arxiv_2603_16505.nonempty_Ioo_iff_intervalLen_pos_of_le`.
- **General MINLP and factorable functions**: `Papers.arxiv_2603_16505.MixedIntNLP`,
  `Papers.arxiv_2603_16505.MixedIntNLP.IsFeasible`,
  `Papers.arxiv_2603_16505.MixedIntNLP.feasibleSet`,
  `Papers.arxiv_2603_16505.MixedIntNLP.IsOptimal`,
  `Papers.arxiv_2603_16505.eq_zero_iff_le_zero_and_neg_le_zero`,
  `Papers.arxiv_2603_16505.MixedIntNLP.withEqCon`,
  `Papers.arxiv_2603_16505.MixedIntNLP.feasibleSet_withEqCon`,
  `Papers.arxiv_2603_16505.FactorableUnaryOp`, `Papers.arxiv_2603_16505.FactorableBinaryOp`,
  `Papers.arxiv_2603_16505.FactorableExpr`, `Papers.arxiv_2603_16505.IsFactorable`,
  `Papers.arxiv_2603_16505.isFactorable_sin_mul_sq`,
  `Papers.arxiv_2603_16505.sin_mul_sq_le_zero_iff`,
  `Papers.arxiv_2603_16505.sin_mul_bounds_of_mem_Icc`.
- **Univariate MINLPs and $\varepsilon$-relaxations**:
  `Papers.arxiv_2603_16505.UnivariateMINLP`,
  `Papers.arxiv_2603_16505.UnivariateMINLP.IsExactFeasible`,
  `Papers.arxiv_2603_16505.UnivariateMINLP.IsApproxFeasible`,
  `Papers.arxiv_2603_16505.UnivariateMINLP.IsRelaxFeasible`,
  `Papers.arxiv_2603_16505.IsEpsRelaxationOn`,
  `Papers.arxiv_2603_16505.IsEpsUnderestimatorOn`,
  `Papers.arxiv_2603_16505.UnivariateMINLP.sInf_approx_le_sInf_relax`,
  `Papers.arxiv_2603_16505.UnivariateMINLP.sInf_relax_le_sInf_exact`,
  `Papers.arxiv_2603_16505.UnivariateMINLP.relax_minimizer_approx_and_lower_bound`.
- **Piecewise linear model and incremental method**: `IntervalSubdivision.piecewiseLinear`,
  `Papers.arxiv_2603_16505.pwlPiece`, `Papers.arxiv_2603_16505.piecewiseLinear_eq_pwlPiece`,
  `Papers.arxiv_2603_16505.piecewiseLinear_sub_const`,
  `Papers.arxiv_2603_16505.IsPwlIncremental`,
  `Papers.arxiv_2603_16505.exists_isPwlIncremental_iff`,
  `Papers.arxiv_2603_16505.pwlRelaxation`,
  `Papers.arxiv_2603_16505.pwlRelaxation_eq_piecewiseLinear_sub`,
  `Papers.arxiv_2603_16505.isEpsUnderestimatorOn_pwlRelaxation`,
  `Papers.arxiv_2603_16505.witness_piecewiseLinear_sq_not_underestimator`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_16505

open Optimization

/-! ### Interval length and nonemptiness -/

/-- The length $|x_{\mathrm{ub}} - x_{\mathrm{lb}}|$ of an interval `[xLb, xUb]`. -/
def intervalLen (xLb xUb : ℝ) : ℝ := |xUb - xLb|
theorem intervalLen_def : intervalLen = fun xLb xUb ↦ |xUb - xLb| := by rfl
@[simp, grind =] theorem intervalLen_apply (xLb xUb : ℝ) :
    intervalLen xLb xUb = |xUb - xLb| := by rfl
/-- Interval length is nonnegative. -/
lemma intervalLen_nonneg (xLb xUb : ℝ) : 0 ≤ intervalLen xLb xUb := by simp
/-- Interval length is symmetric in its endpoints. -/
lemma intervalLen_comm (xLb xUb : ℝ) : intervalLen xLb xUb = intervalLen xUb xLb := by
  simp [abs_sub_comm]
/-- A degenerate interval with equal endpoints has length zero. -/
lemma intervalLen_self (x : ℝ) : intervalLen x x = 0 := by simp
/-- When `xLb ≤ xUb`, the interval length equals `xUb - xLb`. -/
lemma intervalLen_of_le {xLb xUb : ℝ} (h : xLb ≤ xUb) : intervalLen xLb xUb = xUb - xLb := by
  rw [intervalLen_apply, abs_of_nonneg (sub_nonneg.mpr h)]
/-- When `xLb < xUb`, the interval length is strictly positive. -/
lemma intervalLen_pos_of_lt {xLb xUb : ℝ} (h : xLb < xUb) : 0 < intervalLen xLb xUb := by
  rw [intervalLen_of_le h.le]; linarith
/-- For `xLb ≤ xUb`, `(xLb, xUb)` is nonempty iff its length is strictly positive. -/
theorem nonempty_Ioo_iff_intervalLen_pos_of_le {xLb xUb : ℝ} (h : xLb ≤ xUb) :
    (Set.Ioo xLb xUb).Nonempty ↔ 0 < intervalLen xLb xUb := by
  rw [Set.nonempty_Ioo, intervalLen_of_le h, sub_pos]

/-! ### General MINLP formulation and equality-constraint remodeling -/

/-- A general mixed-integer nonlinear program over variables `ι` and constraints `κ`. -/
@[ext]
structure MixedIntNLP (ι κ : Type*) where
  /-- Objective function to be minimized. -/
  obj : (ι → ℝ) → ℝ
  /-- Inequality constraint functions `con j x' ≤ 0`. -/
  con : κ → (ι → ℝ) → ℝ
  /-- Componentwise lower bounds on decision variables. -/
  lower : ι → ℝ
  /-- Componentwise upper bounds on decision variables. -/
  upper : ι → ℝ

/-- An equality constraint `g x' = 0` is equivalent to `g x' ≤ 0 ∧ -g x' ≤ 0`. -/
theorem eq_zero_iff_le_zero_and_neg_le_zero {α : Type*} (g : α → ℝ) (x' : α) :
    g x' = 0 ↔ g x' ≤ 0 ∧ -g x' ≤ 0 :=
  ⟨fun h ↦ by simp [h], fun ⟨h1, h2⟩ ↦ by linarith⟩

namespace MixedIntNLP
variable {ι κ : Type*}

/-- Feasibility of `x'` for `P : MixedIntNLP ι κ` with integer coordinate set `I`. -/
def IsFeasible (P : MixedIntNLP ι κ) (I : Set ι) (x' : ι → ℝ) : Prop :=
  (∀ j, P.con j x' ≤ 0) ∧ x' ∈ mixedIntPoints I ∧ x' ∈ Set.Icc P.lower P.upper
lemma isFeasible_def (P : MixedIntNLP ι κ) (I : Set ι) (x' : ι → ℝ) :
    P.IsFeasible I x' =
      ((∀ j, P.con j x' ≤ 0) ∧ x' ∈ mixedIntPoints I ∧ x' ∈ Set.Icc P.lower P.upper) := by rfl
@[simp, grind =] lemma isFeasible_iff (P : MixedIntNLP ι κ) (I : Set ι) (x' : ι → ℝ) :
    P.IsFeasible I x' ↔
      (∀ j, P.con j x' ≤ 0) ∧ x' ∈ mixedIntPoints I ∧ x' ∈ Set.Icc P.lower P.upper := by rfl

/-- Feasible set of `P : MixedIntNLP ι κ` with integer-constrained coordinates `I`. -/
def feasibleSet (P : MixedIntNLP ι κ) (I : Set ι) : Set (ι → ℝ) := {x' | P.IsFeasible I x'}
lemma feasibleSet_def (P : MixedIntNLP ι κ) (I : Set ι) :
    P.feasibleSet I = {x' | P.IsFeasible I x'} := by rfl
@[simp, grind =] lemma mem_feasibleSet_iff (P : MixedIntNLP ι κ) (I : Set ι) (x' : ι → ℝ) :
    x' ∈ P.feasibleSet I ↔ P.IsFeasible I x' := by rfl

/-- Global optimality of `x'` for `P : MixedIntNLP ι κ` over integer coordinates `I`. -/
def IsOptimal (P : MixedIntNLP ι κ) (I : Set ι) (x' : ι → ℝ) : Prop :=
  x' ∈ P.feasibleSet I ∧ ∀ y ∈ P.feasibleSet I, P.obj x' ≤ P.obj y
lemma isOptimal_def (P : MixedIntNLP ι κ) (I : Set ι) (x' : ι → ℝ) :
    P.IsOptimal I x' =
      (x' ∈ P.feasibleSet I ∧ ∀ y ∈ P.feasibleSet I, P.obj x' ≤ P.obj y) := by rfl
@[simp, grind =] lemma isOptimal_iff (P : MixedIntNLP ι κ) (I : Set ι) (x' : ι → ℝ) :
    P.IsOptimal I x' ↔
      x' ∈ P.feasibleSet I ∧ ∀ y ∈ P.feasibleSet I, P.obj x' ≤ P.obj y := by rfl

/-- Augmenting `P` with `g x' = 0` remodeled as `g x' ≤ 0` and `-g x' ≤ 0`. -/
def withEqCon (P : MixedIntNLP ι κ) (g : (ι → ℝ) → ℝ) : MixedIntNLP ι (κ ⊕ Bool) where
  obj := P.obj
  con := Sum.elim P.con (fun b x' ↦ if b then g x' else -g x')
  lower := P.lower
  upper := P.upper
lemma withEqCon_def (P : MixedIntNLP ι κ) (g : (ι → ℝ) → ℝ) :
    P.withEqCon g =
      ⟨P.obj, Sum.elim P.con (fun b x' ↦ if b then g x' else -g x'), P.lower, P.upper⟩ := by rfl
@[simp, grind =] lemma withEqCon_obj (P : MixedIntNLP ι κ) (g : (ι → ℝ) → ℝ) :
    (P.withEqCon g).obj = P.obj := by rfl
@[simp, grind =] lemma withEqCon_con (P : MixedIntNLP ι κ) (g : (ι → ℝ) → ℝ) :
    (P.withEqCon g).con = Sum.elim P.con (fun b x' ↦ if b then g x' else -g x') := by rfl
@[simp, grind =] lemma withEqCon_lower (P : MixedIntNLP ι κ) (g : (ι → ℝ) → ℝ) :
    (P.withEqCon g).lower = P.lower := by rfl
@[simp, grind =] lemma withEqCon_upper (P : MixedIntNLP ι κ) (g : (ι → ℝ) → ℝ) :
    (P.withEqCon g).upper = P.upper := by rfl

/-- Membership in `(P.withEqCon g).feasibleSet I` is `x' ∈ P.feasibleSet I ∧ g x' = 0`. -/
theorem mem_feasibleSet_withEqCon_iff (P : MixedIntNLP ι κ) (g : (ι → ℝ) → ℝ) (I : Set ι)
    (x' : ι → ℝ) : x' ∈ (P.withEqCon g).feasibleSet I ↔ x' ∈ P.feasibleSet I ∧ g x' = 0 := by
  simp only [mem_feasibleSet_iff, isFeasible_iff, withEqCon_con, withEqCon_lower, withEqCon_upper,
    Sum.forall, Sum.elim_inl, Sum.elim_inr, Bool.forall_bool, Bool.false_eq_true, ↓reduceIte,
    eq_zero_iff_le_zero_and_neg_le_zero]
  tauto

/-- Remodeling `g x' = 0` as opposite inequalities intersects `P.feasibleSet I` with `g = 0`. -/
theorem feasibleSet_withEqCon (P : MixedIntNLP ι κ) (g : (ι → ℝ) → ℝ) (I : Set ι) :
    (P.withEqCon g).feasibleSet I = P.feasibleSet I ∩ {x' | g x' = 0} :=
  Set.ext fun x' ↦ P.mem_feasibleSet_withEqCon_iff g I x'

end MixedIntNLP

/-! ### Factorable functions and expression trees -/

/-- Elementary unary operations permitted in factorable expression trees. -/
inductive FactorableUnaryOp where
  /-- Sine operation. -/ | sin
  /-- Cosine operation. -/ | cos
  /-- Exponential operation. -/ | exp
  /-- Natural logarithm operation. -/ | log
  /-- Absolute value operation. -/ | abs
  deriving DecidableEq

namespace FactorableUnaryOp
/-- Real evaluation of an elementary unary operation. -/
noncomputable def eval : FactorableUnaryOp → ℝ → ℝ
  | .sin => Real.sin | .cos => Real.cos | .exp => Real.exp | .log => Real.log | .abs => _root_.abs
lemma eval_def (op : FactorableUnaryOp) :
    op.eval = match op with
      | .sin => Real.sin | .cos => Real.cos | .exp => Real.exp | .log => Real.log
      | .abs => _root_.abs := by cases op <;> rfl
@[simp, grind =] lemma eval_sin (x : ℝ) : sin.eval x = Real.sin x := by rfl
@[simp, grind =] lemma eval_cos (x : ℝ) : cos.eval x = Real.cos x := by rfl
@[simp, grind =] lemma eval_exp (x : ℝ) : exp.eval x = Real.exp x := by rfl
@[simp, grind =] lemma eval_log (x : ℝ) : log.eval x = Real.log x := by rfl
@[simp, grind =] lemma eval_abs (x : ℝ) : abs.eval x = |x| := by rfl
end FactorableUnaryOp

/-- Elementary binary operations permitted in factorable expression trees. -/
inductive FactorableBinaryOp where
  /-- Addition operation. -/ | add
  /-- Multiplication operation. -/ | mul
  /-- Division operation. -/ | div
  /-- Real power operation. -/ | rpow
  deriving DecidableEq

namespace FactorableBinaryOp
/-- Real evaluation of an elementary binary operation. -/
noncomputable def eval : FactorableBinaryOp → ℝ → ℝ → ℝ
  | .add => (· + ·) | .mul => (· * ·) | .div => (· / ·) | .rpow => Real.rpow
lemma eval_def (op : FactorableBinaryOp) :
    op.eval = match op with
      | .add => (· + ·) | .mul => (· * ·) | .div => (· / ·) | .rpow => Real.rpow := by
  cases op <;> rfl
@[simp, grind =] lemma eval_add (x y : ℝ) : add.eval x y = x + y := by rfl
@[simp, grind =] lemma eval_mul (x y : ℝ) : mul.eval x y = x * y := by rfl
@[simp, grind =] lemma eval_div (x y : ℝ) : div.eval x y = x / y := by rfl
@[simp, grind =] lemma eval_rpow (x y : ℝ) : rpow.eval x y = x ^ y := by rfl
end FactorableBinaryOp

/-- Expression tree representing a factorable function on `ι → ℝ`. -/
inductive FactorableExpr (ι : Type*) where
  /-- Constant leaf with value `c`. -/ | const (c : ℝ)
  /-- Variable leaf referring to coordinate `i`. -/ | var (i : ι)
  /-- Unary operation node. -/ | unary (op : FactorableUnaryOp) (e : FactorableExpr ι)
  /-- Binary operation node. -/ | binary (op : FactorableBinaryOp) (e₁ e₂ : FactorableExpr ι)

namespace FactorableExpr
/-- Evaluation of a factorable expression tree `e : FactorableExpr ι` at `x : ι → ℝ`. -/
noncomputable def eval {ι : Type*} : FactorableExpr ι → (ι → ℝ) → ℝ
  | .const c, _ => c
  | .var i, x => x i
  | .unary op e, x => op.eval (e.eval x)
  | .binary op e₁ e₂, x => op.eval (e₁.eval x) (e₂.eval x)
@[simp, grind =] lemma eval_const {ι : Type*} (c : ℝ) (x : ι → ℝ) : (const c).eval x = c := by rfl
@[simp, grind =] lemma eval_var {ι : Type*} (i : ι) (x : ι → ℝ) : (var i).eval x = x i := by rfl
@[simp, grind =] lemma eval_unary {ι : Type*} (op : FactorableUnaryOp) (e : FactorableExpr ι)
    (x : ι → ℝ) : (unary op e).eval x = op.eval (e.eval x) := by rfl
@[simp, grind =] lemma eval_binary {ι : Type*} (op : FactorableBinaryOp)
    (e₁ e₂ : FactorableExpr ι) (x : ι → ℝ) :
    (binary op e₁ e₂).eval x = op.eval (e₁.eval x) (e₂.eval x) := by rfl
end FactorableExpr

/-- A function `g : (ι → ℝ) → ℝ` is factorable if it is represented by a `FactorableExpr ι`. -/
def IsFactorable {ι : Type*} (g : (ι → ℝ) → ℝ) : Prop :=
  ∃ e : FactorableExpr ι, ∀ x, e.eval x = g x
lemma isFactorable_def {ι : Type*} (g : (ι → ℝ) → ℝ) :
    IsFactorable g = ∃ e : FactorableExpr ι, ∀ x, e.eval x = g x := by rfl
@[simp, grind =] lemma isFactorable_iff {ι : Type*} (g : (ι → ℝ) → ℝ) :
    IsFactorable g ↔ ∃ e : FactorableExpr ι, ∀ x, e.eval x = g x := by rfl

section FactorableClosure
variable {ι : Type*} {g g₁ g₂ : (ι → ℝ) → ℝ}

/-- Every constant function is factorable. -/
theorem isFactorable_const (c : ℝ) : IsFactorable (fun _ : ι → ℝ ↦ c) :=
  ⟨.const c, fun _ ↦ by simp⟩
/-- Every coordinate projection is factorable. -/
theorem isFactorable_var (i : ι) : IsFactorable (fun x : ι → ℝ ↦ x i) :=
  ⟨.var i, fun _ ↦ by simp⟩
/-- Pointwise sum of factorable functions is factorable. -/
theorem IsFactorable.add : IsFactorable g₁ → IsFactorable g₂ → IsFactorable (fun x ↦ g₁ x + g₂ x)
  | ⟨e₁, h₁⟩, ⟨e₂, h₂⟩ => ⟨.binary .add e₁ e₂, fun x ↦ by simp [h₁ x, h₂ x]⟩
/-- Pointwise product of factorable functions is factorable. -/
theorem IsFactorable.mul : IsFactorable g₁ → IsFactorable g₂ → IsFactorable (fun x ↦ g₁ x * g₂ x)
  | ⟨e₁, h₁⟩, ⟨e₂, h₂⟩ => ⟨.binary .mul e₁ e₂, fun x ↦ by simp [h₁ x, h₂ x]⟩
/-- Pointwise negation of a factorable function is factorable. -/
theorem IsFactorable.neg : IsFactorable g → IsFactorable (fun x ↦ -g x)
  | ⟨e, h⟩ => ⟨.binary .mul (.const (-1)) e, fun x ↦ by simp [h x]⟩
/-- Pointwise difference of factorable functions is factorable. -/
theorem IsFactorable.sub (hg₁ : IsFactorable g₁) (hg₂ : IsFactorable g₂) :
    IsFactorable (fun x ↦ g₁ x - g₂ x) := by simpa only [sub_eq_add_neg] using hg₁.add hg₂.neg
/-- Pointwise quotient of factorable functions is factorable. -/
theorem IsFactorable.div : IsFactorable g₁ → IsFactorable g₂ → IsFactorable (fun x ↦ g₁ x / g₂ x)
  | ⟨e₁, h₁⟩, ⟨e₂, h₂⟩ => ⟨.binary .div e₁ e₂, fun x ↦ by simp [h₁ x, h₂ x]⟩
/-- Pointwise real power of factorable functions is factorable. -/
theorem IsFactorable.rpow : IsFactorable g₁ → IsFactorable g₂ → IsFactorable (fun x ↦ g₁ x ^ g₂ x)
  | ⟨e₁, h₁⟩, ⟨e₂, h₂⟩ => ⟨.binary .rpow e₁ e₂, fun x ↦ by simp [h₁ x, h₂ x]⟩
/-- Every natural-number power of a factorable function is factorable. -/
theorem IsFactorable.pow (hg : IsFactorable g) (k : ℕ) : IsFactorable (fun x ↦ g x ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using isFactorable_const (ι := ι) 1
  | succ n ih => simpa only [pow_succ] using ih.mul hg
/-- Composition of a factorable function with `Real.sin` is factorable. -/
theorem IsFactorable.sin : IsFactorable g → IsFactorable (fun x ↦ Real.sin (g x))
  | ⟨e, h⟩ => ⟨.unary .sin e, fun x ↦ by simp [h x]⟩
/-- Composition of a factorable function with `Real.cos` is factorable. -/
theorem IsFactorable.cos : IsFactorable g → IsFactorable (fun x ↦ Real.cos (g x))
  | ⟨e, h⟩ => ⟨.unary .cos e, fun x ↦ by simp [h x]⟩
/-- Composition of a factorable function with `Real.exp` is factorable. -/
theorem IsFactorable.exp : IsFactorable g → IsFactorable (fun x ↦ Real.exp (g x))
  | ⟨e, h⟩ => ⟨.unary .exp e, fun x ↦ by simp [h x]⟩
/-- Composition of a factorable function with `Real.log` is factorable. -/
theorem IsFactorable.log : IsFactorable g → IsFactorable (fun x ↦ Real.log (g x))
  | ⟨e, h⟩ => ⟨.unary .log e, fun x ↦ by simp [h x]⟩
/-- Composition of a factorable function with `abs` is factorable. -/
theorem IsFactorable.abs : IsFactorable g → IsFactorable (fun x ↦ |g x|)
  | ⟨e, h⟩ => ⟨.unary .abs e, fun x ↦ by simp [h x]⟩
end FactorableClosure

/-- The worked example $g(x') = \sin(x'_0 x'_1)^2$ on `Fin 2 → ℝ` is factorable. -/
theorem isFactorable_sin_mul_sq :
    IsFactorable (fun x' : Fin 2 → ℝ ↦ Real.sin (x' 0 * x' 1) ^ 2) :=
  (((isFactorable_var 0).mul (isFactorable_var 1)).sin).pow 2

/-- Auxiliary-variable reformulation of $\sin(x'_0 x'_1)^2 \leq 0$. -/
theorem sin_mul_sq_le_zero_iff (x' : Fin 2 → ℝ) :
    Real.sin (x' 0 * x' 1) ^ 2 ≤ 0 ↔
      ∃ xTilde y : ℝ, y ^ 2 ≤ 0 ∧ y = Real.sin xTilde ∧ xTilde = x' 0 * x' 1 :=
  ⟨fun h ↦ ⟨x' 0 * x' 1, Real.sin (x' 0 * x' 1), h, rfl, rfl⟩,
    fun ⟨_, _, h, hy, hx⟩ ↦ hx ▸ hy ▸ h⟩

/-- Bound propagation for $\sin(x'_0 x'_1)^2$ on $[1, 2] \times [0, \pi / 4]$. -/
theorem sin_mul_bounds_of_mem_Icc {x' : Fin 2 → ℝ} (h₀ : x' 0 ∈ Set.Icc (1 : ℝ) 2)
    (h₁ : x' 1 ∈ Set.Icc (0 : ℝ) (Real.pi / 4)) :
    x' 0 * x' 1 ∈ Set.Icc (0 : ℝ) (Real.pi / 2) ∧
      Real.sin (x' 0 * x' 1) ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ x' 0 * x' 1 := mul_nonneg (by linarith [h₀.1]) h₁.1
  have h2 : x' 0 * x' 1 ≤ Real.pi / 2 :=
    (mul_le_mul h₀.2 h₁.2 h₁.1 (by norm_num)).trans_eq (by ring)
  exact ⟨⟨h0, h2⟩, Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]),
    Real.sin_le_one _⟩

/-! ### Univariate-separated MINLPs and $\varepsilon$-relaxations -/

/-- `fHat` is an `ε`-relaxation of `f` on `D` if `f x - fHat x ≤ ε` for every `x ∈ D`. -/
def IsEpsRelaxationOn (f fHat : ℝ → ℝ) (D : Set ℝ) (ε : ℝ) : Prop := ∀ x ∈ D, f x - fHat x ≤ ε
lemma isEpsRelaxationOn_def (f fHat : ℝ → ℝ) (D : Set ℝ) (ε : ℝ) :
    IsEpsRelaxationOn f fHat D ε = ∀ x ∈ D, f x - fHat x ≤ ε := by rfl
@[simp, grind =] lemma isEpsRelaxationOn_iff (f fHat : ℝ → ℝ) (D : Set ℝ) (ε : ℝ) :
    IsEpsRelaxationOn f fHat D ε ↔ ∀ x ∈ D, f x - fHat x ≤ ε := by rfl

/-- `fHat` is an `ε`-underestimator of `f` on `D` if `f x - ε ≤ fHat x ≤ f x` on `D`. -/
def IsEpsUnderestimatorOn (f fHat : ℝ → ℝ) (D : Set ℝ) (ε : ℝ) : Prop :=
  ∀ x ∈ D, f x - ε ≤ fHat x ∧ fHat x ≤ f x
lemma isEpsUnderestimatorOn_def (f fHat : ℝ → ℝ) (D : Set ℝ) (ε : ℝ) :
    IsEpsUnderestimatorOn f fHat D ε = ∀ x ∈ D, f x - ε ≤ fHat x ∧ fHat x ≤ f x := by rfl
@[simp, grind =] lemma isEpsUnderestimatorOn_iff (f fHat : ℝ → ℝ) (D : Set ℝ) (ε : ℝ) :
    IsEpsUnderestimatorOn f fHat D ε ↔ ∀ x ∈ D, f x - ε ≤ fHat x ∧ fHat x ≤ f x := by rfl

/-- Every `ε`-underestimator of `f` on `D` is an `ε`-relaxation of `f` on `D`. -/
theorem IsEpsUnderestimatorOn.isEpsRelaxationOn {f fHat : ℝ → ℝ} {D : Set ℝ} {ε : ℝ}
    (h : IsEpsUnderestimatorOn f fHat D ε) : IsEpsRelaxationOn f fHat D ε := fun x hx ↦ by
  rw [isEpsUnderestimatorOn_iff] at h; linarith [(h x hx).1]

/-- Every `ε`-underestimator of `f` on `D` globally underestimates `f` on `D`. -/
theorem IsEpsUnderestimatorOn.le {f fHat : ℝ → ℝ} {D : Set ℝ} {ε : ℝ}
    (h : IsEpsUnderestimatorOn f fHat D ε) {x : ℝ} (hx : x ∈ D) : fHat x ≤ f x := by
  rw [isEpsUnderestimatorOn_iff] at h; exact (h x hx).2

/-- A univariate-separated MINLP with `n` decision variables and `m` univariate constraints. -/
@[ext]
structure UnivariateMINLP (n m : ℕ) where
  /-- Objective function on the `x`-variables. -/
  obj : (Fin n → ℝ) → ℝ
  /-- Index `i_j` selecting the coordinate of `x` entering constraint `j`. -/
  varIdx : Fin m → Fin n
  /-- Univariate nonlinear constraint functions `f_j`. -/
  nlCon : Fin m → ℝ → ℝ

namespace UnivariateMINLP

section FeasibilityDefs
variable {n m : ℕ} (P : UnivariateMINLP n m) (fHat : Fin m → ℝ → ℝ)
  (Ω : Set ((Fin n → ℝ) × (Fin m → ℝ))) (ε : ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ)
  (z : (Fin n → ℝ) × (Fin m → ℝ))

/-- Exact feasibility of `(x, y)` for `P` over `Ω`. -/
def IsExactFeasible : Prop := (∀ j, P.nlCon j (x (P.varIdx j)) ≤ y j) ∧ (x, y) ∈ Ω
lemma isExactFeasible_def :
    P.IsExactFeasible Ω x y = ((∀ j, P.nlCon j (x (P.varIdx j)) ≤ y j) ∧ (x, y) ∈ Ω) := by rfl
@[simp, grind =] lemma isExactFeasible_iff :
    P.IsExactFeasible Ω x y ↔ (∀ j, P.nlCon j (x (P.varIdx j)) ≤ y j) ∧ (x, y) ∈ Ω := by rfl

/-- Exact feasible set of `P` over `Ω`. -/
def exactFeasibleSet : Set ((Fin n → ℝ) × (Fin m → ℝ)) := {p | P.IsExactFeasible Ω p.1 p.2}
lemma exactFeasibleSet_def : P.exactFeasibleSet Ω = {p | P.IsExactFeasible Ω p.1 p.2} := by rfl
@[simp, grind =] lemma mem_exactFeasibleSet_iff :
    z ∈ P.exactFeasibleSet Ω ↔ P.IsExactFeasible Ω z.1 z.2 := by rfl

/-- `ε`-approximate feasibility of `(x, y)` for `P` over `Ω`. -/
def IsApproxFeasible : Prop := (∀ j, P.nlCon j (x (P.varIdx j)) ≤ y j + ε) ∧ (x, y) ∈ Ω
lemma isApproxFeasible_def :
    P.IsApproxFeasible Ω ε x y =
      ((∀ j, P.nlCon j (x (P.varIdx j)) ≤ y j + ε) ∧ (x, y) ∈ Ω) := by rfl
@[simp, grind =] lemma isApproxFeasible_iff :
    P.IsApproxFeasible Ω ε x y ↔
      (∀ j, P.nlCon j (x (P.varIdx j)) ≤ y j + ε) ∧ (x, y) ∈ Ω := by rfl

/-- `ε`-approximate feasible set of `P` over `Ω`. -/
def approxFeasibleSet : Set ((Fin n → ℝ) × (Fin m → ℝ)) := {p | P.IsApproxFeasible Ω ε p.1 p.2}
lemma approxFeasibleSet_def :
    P.approxFeasibleSet Ω ε = {p | P.IsApproxFeasible Ω ε p.1 p.2} := by rfl
@[simp, grind =] lemma mem_approxFeasibleSet_iff :
    z ∈ P.approxFeasibleSet Ω ε ↔ P.IsApproxFeasible Ω ε z.1 z.2 := by rfl

/-- Relaxed feasibility of `(x, y)` for `P` with surrogates `fHat` over `Ω`. -/
def IsRelaxFeasible : Prop := (∀ j, fHat j (x (P.varIdx j)) ≤ y j) ∧ (x, y) ∈ Ω
lemma isRelaxFeasible_def :
    P.IsRelaxFeasible fHat Ω x y = ((∀ j, fHat j (x (P.varIdx j)) ≤ y j) ∧ (x, y) ∈ Ω) := by rfl
@[simp, grind =] lemma isRelaxFeasible_iff :
    P.IsRelaxFeasible fHat Ω x y ↔ (∀ j, fHat j (x (P.varIdx j)) ≤ y j) ∧ (x, y) ∈ Ω := by rfl

/-- Relaxed feasible set of `P` with surrogates `fHat` over `Ω`. -/
def relaxFeasibleSet : Set ((Fin n → ℝ) × (Fin m → ℝ)) := {p | P.IsRelaxFeasible fHat Ω p.1 p.2}
lemma relaxFeasibleSet_def :
    P.relaxFeasibleSet fHat Ω = {p | P.IsRelaxFeasible fHat Ω p.1 p.2} := by rfl
@[simp, grind =] lemma mem_relaxFeasibleSet_iff :
    z ∈ P.relaxFeasibleSet fHat Ω ↔ P.IsRelaxFeasible fHat Ω z.1 z.2 := by rfl
end FeasibilityDefs

section RelaxationSoundness
variable {n m : ℕ} {P : UnivariateMINLP n m} {fHat : Fin m → ℝ → ℝ}
  {Ω : Set ((Fin n → ℝ) × (Fin m → ℝ))} {D : Fin m → Set ℝ} {ε : ℝ}

/-- Every relaxed-feasible pair is `ε`-approximately feasible under `ε`-relaxation surrogates. -/
theorem IsRelaxFeasible.isApproxFeasible {x : Fin n → ℝ} {y : Fin m → ℝ}
    (hdom : ∀ z ∈ Ω, ∀ j, z.1 (P.varIdx j) ∈ D j)
    (hrel : ∀ j, IsEpsRelaxationOn (P.nlCon j) (fHat j) (D j) ε)
    (hxy : P.IsRelaxFeasible fHat Ω x y) : P.IsApproxFeasible Ω ε x y := by
  rw [isRelaxFeasible_iff] at hxy; rw [isApproxFeasible_iff]
  refine ⟨fun j ↦ ?_, hxy.2⟩
  linarith [(isEpsRelaxationOn_iff _ _ _ _).mp (hrel j) _ (hdom (x, y) hxy.2 j), hxy.1 j]
/-- Under `ε`-relaxation surrogates, `P.relaxFeasibleSet fHat Ω ⊆ P.approxFeasibleSet Ω ε`. -/
theorem relaxFeasibleSet_subset_approxFeasibleSet (hdom : ∀ z ∈ Ω, ∀ j, z.1 (P.varIdx j) ∈ D j)
    (hrel : ∀ j, IsEpsRelaxationOn (P.nlCon j) (fHat j) (D j) ε) :
    P.relaxFeasibleSet fHat Ω ⊆ P.approxFeasibleSet Ω ε := fun _ hz ↦ by
  rw [mem_approxFeasibleSet_iff]; rw [mem_relaxFeasibleSet_iff] at hz
  exact hz.isApproxFeasible hdom hrel
/-- Every exact-feasible pair is relaxed-feasible under globally underestimating surrogates. -/
theorem IsExactFeasible.isRelaxFeasible {x : Fin n → ℝ} {y : Fin m → ℝ}
    (hdom : ∀ z ∈ Ω, ∀ j, z.1 (P.varIdx j) ∈ D j) (hle : ∀ j, ∀ t ∈ D j, fHat j t ≤ P.nlCon j t)
    (hxy : P.IsExactFeasible Ω x y) : P.IsRelaxFeasible fHat Ω x y := by
  rw [isExactFeasible_iff] at hxy; rw [isRelaxFeasible_iff]
  exact ⟨fun j ↦ (hle j _ (hdom (x, y) hxy.2 j)).trans (hxy.1 j), hxy.2⟩
/-- Under underestimating surrogates, `P.exactFeasibleSet Ω ⊆ P.relaxFeasibleSet fHat Ω`. -/
theorem exactFeasibleSet_subset_relaxFeasibleSet (hdom : ∀ z ∈ Ω, ∀ j, z.1 (P.varIdx j) ∈ D j)
    (hle : ∀ j, ∀ t ∈ D j, fHat j t ≤ P.nlCon j t) :
    P.exactFeasibleSet Ω ⊆ P.relaxFeasibleSet fHat Ω := fun _ hz ↦ by
  rw [mem_relaxFeasibleSet_iff]; rw [mem_exactFeasibleSet_iff] at hz
  exact hz.isRelaxFeasible hdom hle
/-- Under `ε`-underestimators, the `ε`-approximate infimum lower-bounds the relaxed infimum. -/
theorem sInf_approx_le_sInf_relax (hdom : ∀ z ∈ Ω, ∀ j, z.1 (P.varIdx j) ∈ D j)
    (hunder : ∀ j, IsEpsUnderestimatorOn (P.nlCon j) (fHat j) (D j) ε)
    (hne : (P.exactFeasibleSet Ω).Nonempty)
    (hbdd : BddBelow ((fun z ↦ P.obj z.1) '' P.approxFeasibleSet Ω ε)) :
    sInf ((fun z ↦ P.obj z.1) '' P.approxFeasibleSet Ω ε) ≤
      sInf ((fun z ↦ P.obj z.1) '' P.relaxFeasibleSet fHat Ω) :=
  csInf_le_csInf hbdd
    ((hne.mono (P.exactFeasibleSet_subset_relaxFeasibleSet hdom
      (fun j _ ht ↦ (hunder j).le ht))).image _)
    (Set.image_mono (P.relaxFeasibleSet_subset_approxFeasibleSet hdom
      (fun j ↦ (hunder j).isEpsRelaxationOn)))
/-- Under `ε`-underestimators, the relaxed infimum lower-bounds the exact infimum. -/
theorem sInf_relax_le_sInf_exact (hdom : ∀ z ∈ Ω, ∀ j, z.1 (P.varIdx j) ∈ D j)
    (hunder : ∀ j, IsEpsUnderestimatorOn (P.nlCon j) (fHat j) (D j) ε)
    (hne : (P.exactFeasibleSet Ω).Nonempty)
    (hbdd : BddBelow ((fun z ↦ P.obj z.1) '' P.approxFeasibleSet Ω ε)) :
    sInf ((fun z ↦ P.obj z.1) '' P.relaxFeasibleSet fHat Ω) ≤
      sInf ((fun z ↦ P.obj z.1) '' P.exactFeasibleSet Ω) :=
  csInf_le_csInf
    (hbdd.mono (Set.image_mono (P.relaxFeasibleSet_subset_approxFeasibleSet hdom
      (fun j ↦ (hunder j).isEpsRelaxationOn))))
    (hne.image _)
    (Set.image_mono (P.exactFeasibleSet_subset_relaxFeasibleSet hdom
      (fun j _ ht ↦ (hunder j).le ht)))
/-- Any global minimizer of the relaxed problem with `ε`-underestimator surrogates is
`ε`-approximately feasible and lower-bounds `P.obj` over all exact-feasible points. -/
theorem relax_minimizer_approx_and_lower_bound {xStar : Fin n → ℝ} {yStar : Fin m → ℝ}
    (hdom : ∀ z ∈ Ω, ∀ j, z.1 (P.varIdx j) ∈ D j)
    (hunder : ∀ j, IsEpsUnderestimatorOn (P.nlCon j) (fHat j) (D j) ε)
    (hfeas : (xStar, yStar) ∈ P.relaxFeasibleSet fHat Ω)
    (hopt : ∀ z ∈ P.relaxFeasibleSet fHat Ω, P.obj xStar ≤ P.obj z.1) :
    (xStar, yStar) ∈ P.approxFeasibleSet Ω ε ∧
      ∀ z ∈ P.exactFeasibleSet Ω, P.obj xStar ≤ P.obj z.1 :=
  ⟨P.relaxFeasibleSet_subset_approxFeasibleSet hdom
      (fun j ↦ (hunder j).isEpsRelaxationOn) hfeas,
    fun z hz ↦ hopt z (P.exactFeasibleSet_subset_relaxFeasibleSet hdom
      (fun j _ ht ↦ (hunder j).le ht) hz)⟩
end RelaxationSoundness
end UnivariateMINLP

/-! ### Piecewise linear interpolation, incremental method, and shift relaxation -/

section PiecewiseLinear
/-- Single linear interpolating piece of `f` between endpoints `tLeft` and `tRight`. -/
noncomputable def pwlPiece (f : ℝ → ℝ) (tLeft tRight x : ℝ) : ℝ :=
  f tLeft * ((tRight - x) / (tRight - tLeft)) + f tRight * ((x - tLeft) / (tRight - tLeft))
theorem pwlPiece_def (f : ℝ → ℝ) (tLeft tRight : ℝ) :
    pwlPiece f tLeft tRight = fun x ↦
      f tLeft * ((tRight - x) / (tRight - tLeft)) +
        f tRight * ((x - tLeft) / (tRight - tLeft)) := by rfl
@[simp, grind =] theorem pwlPiece_apply (f : ℝ → ℝ) (tLeft tRight x : ℝ) :
    pwlPiece f tLeft tRight x =
      f tLeft * ((tRight - x) / (tRight - tLeft)) +
        f tRight * ((x - tLeft) / (tRight - tLeft)) := by rfl
/-- Evaluating `pwlPiece` at `tLeft` recovers `f tLeft` when `tLeft ≠ tRight`. -/
lemma pwlPiece_left (f : ℝ → ℝ) {tLeft tRight : ℝ} (h : tLeft ≠ tRight) :
    pwlPiece f tLeft tRight tLeft = f tLeft := by simp [sub_ne_zero.mpr h.symm]
/-- Evaluating `pwlPiece` at `tRight` recovers `f tRight` when `tLeft ≠ tRight`. -/
lemma pwlPiece_right (f : ℝ → ℝ) {tLeft tRight : ℝ} (h : tLeft ≠ tRight) :
    pwlPiece f tLeft tRight tRight = f tRight := by simp [sub_ne_zero.mpr h.symm]
/-- Incremental slope-intercept form of `pwlPiece` when `tLeft ≠ tRight`. -/
lemma pwlPiece_eq_add_mul (f : ℝ → ℝ) {tLeft tRight x : ℝ} (h : tLeft ≠ tRight) :
    pwlPiece f tLeft tRight x =
      f tLeft + ((x - tLeft) / (tRight - tLeft)) * (f tRight - f tLeft) := by
  rw [pwlPiece_apply]; field_simp [sub_ne_zero.mpr h.symm]; ring
/-- Shifting `f` by `c` shifts `pwlPiece` by `c` when `tLeft ≠ tRight`. -/
lemma pwlPiece_sub_const (f : ℝ → ℝ) {tLeft tRight x : ℝ} (c : ℝ) (h : tLeft ≠ tRight) :
    pwlPiece (fun z ↦ f z - c) tLeft tRight x = pwlPiece f tLeft tRight x - c := by
  rw [pwlPiece_eq_add_mul _ h, pwlPiece_eq_add_mul _ h]; ring
/-- Every single linear piece `pwlPiece f tLeft tRight` is continuous. -/
lemma continuous_pwlPiece (f : ℝ → ℝ) (tLeft tRight : ℝ) :
    Continuous (pwlPiece f tLeft tRight) := by rw [pwlPiece_def]; fun_prop
/-- For an interval subdivision `P` with strictly increasing breakpoints, `P.piecewiseLinear f`
agrees on each cell `[P.pts k.castSucc, P.pts k.succ]` with `pwlPiece`. -/
theorem piecewiseLinear_eq_pwlPiece {xLb xUb : ℝ} (P : IntervalSubdivision xLb xUb)
    (ht : StrictMono P.pts) (f : ℝ → ℝ) {k : Fin P.n} {x : ℝ}
    (hx : x ∈ Set.Icc (P.pts k.castSucc) (P.pts k.succ)) :
    P.piecewiseLinear f x = pwlPiece f (P.pts k.castSucc) (P.pts k.succ) x := by
  rw [P.piecewiseLinear_eq_lineMap f k hx, AffineMap.lineMap_apply_module, pwlPiece_apply]
  simp only [smul_eq_mul]; field_simp [sub_ne_zero.mpr (ht k.castSucc_lt_succ).ne']; ring
/-- Shifting `f` by a constant `c` shifts `P.piecewiseLinear f` by `c`. -/
theorem piecewiseLinear_sub_const {xLb xUb : ℝ} (P : IntervalSubdivision xLb xUb)
    (f : ℝ → ℝ) (c x : ℝ) :
    P.piecewiseLinear (fun z ↦ f z - c) x = P.piecewiseLinear f x - c := by
  change P.piecewiseLinear (f - fun _ ↦ c) x = P.piecewiseLinear f x - c
  rw [P.piecewiseLinear_sub, P.piecewiseLinear_const, Pi.sub_apply]

/-- Incremental ($\delta$-) mixed-integer formulation for piecewise linear interpolation of `f`
over `P : IntervalSubdivision xLb xUb` with increments `δ` and binary activations `u`. -/
def IsPwlIncremental {xLb xUb : ℝ} (P : IntervalSubdivision xLb xUb) (f : ℝ → ℝ)
    (δ : Fin P.n → ℝ) (u : Fin (P.n - 1) → ℝ) (x w : ℝ) : Prop :=
  (∀ j : Fin (P.n - 1), δ ⟨(j : ℕ) + 1, by omega⟩ ≤ u j) ∧
  x = P.pts 0 + ∑ k : Fin P.n, δ k * (P.pts k.succ - P.pts k.castSucc) ∧
  w = f (P.pts 0) + ∑ k : Fin P.n, δ k * (f (P.pts k.succ) - f (P.pts k.castSucc)) ∧
  δ ⟨0, P.hn⟩ ≤ 1 ∧ (∀ j : Fin (P.n - 1), u j ≤ δ ⟨(j : ℕ), by omega⟩) ∧
  0 ≤ δ ⟨P.n - 1, Nat.sub_lt P.hn Nat.one_pos⟩ ∧ (∀ j : Fin (P.n - 1), IsBinary (u j))
lemma isPwlIncremental_def {xLb xUb : ℝ} (P : IntervalSubdivision xLb xUb) (f : ℝ → ℝ)
    (δ : Fin P.n → ℝ) (u : Fin (P.n - 1) → ℝ) (x w : ℝ) :
    IsPwlIncremental P f δ u x w =
      ((∀ j : Fin (P.n - 1), δ ⟨(j : ℕ) + 1, by omega⟩ ≤ u j) ∧
        x = P.pts 0 + ∑ k : Fin P.n, δ k * (P.pts k.succ - P.pts k.castSucc) ∧
        w = f (P.pts 0) + ∑ k : Fin P.n, δ k * (f (P.pts k.succ) - f (P.pts k.castSucc)) ∧
        δ ⟨0, P.hn⟩ ≤ 1 ∧ (∀ j : Fin (P.n - 1), u j ≤ δ ⟨(j : ℕ), by omega⟩) ∧
        0 ≤ δ ⟨P.n - 1, Nat.sub_lt P.hn Nat.one_pos⟩ ∧
        (∀ j : Fin (P.n - 1), IsBinary (u j))) := by rfl
@[simp, grind =] lemma isPwlIncremental_iff {xLb xUb : ℝ} (P : IntervalSubdivision xLb xUb)
    (f : ℝ → ℝ) (δ : Fin P.n → ℝ) (u : Fin (P.n - 1) → ℝ) (x w : ℝ) :
    IsPwlIncremental P f δ u x w ↔
      (∀ j : Fin (P.n - 1), δ ⟨(j : ℕ) + 1, by omega⟩ ≤ u j) ∧
        x = P.pts 0 + ∑ k : Fin P.n, δ k * (P.pts k.succ - P.pts k.castSucc) ∧
        w = f (P.pts 0) + ∑ k : Fin P.n, δ k * (f (P.pts k.succ) - f (P.pts k.castSucc)) ∧
        δ ⟨0, P.hn⟩ ≤ 1 ∧ (∀ j : Fin (P.n - 1), u j ≤ δ ⟨(j : ℕ), by omega⟩) ∧
        0 ≤ δ ⟨P.n - 1, Nat.sub_lt P.hn Nat.one_pos⟩ ∧
        (∀ j : Fin (P.n - 1), IsBinary (u j)) := by rfl

private lemma sum_fin_split_last {K : ℕ} (hK : 0 < K) (g : Fin K → ℝ) :
    ∑ k : Fin K, g k =
      (∑ j : Fin (K - 1), g ⟨(j : ℕ), by omega⟩) + g ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'; exact Fin.sum_univ_castSucc g
private lemma sum_fin_sub_eq {K : ℕ} (g : Fin (K + 1) → ℝ) :
    ∑ k : Fin K, (g k.succ - g k.castSucc) = g (Fin.last K) - g 0 := by
  induction K with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hih : ∑ i : Fin m, (g i.castSucc.succ - g i.castSucc.castSucc) =
        g (Fin.last m).castSucc - g 0 := by
      simpa [Fin.castSucc_zero] using ih (fun i ↦ g i.castSucc)
    rw [hih, Fin.succ_last]; ring
private lemma sum_fin_active_eq {K : ℕ} (g : Fin (K + 1) → ℝ) (δ : Fin K → ℝ) (k₀ : Fin K)
    (h1 : ∀ k : Fin K, k < k₀ → δ k = 1) (h0 : ∀ k : Fin K, k₀ < k → δ k = 0) :
    g 0 + ∑ k : Fin K, δ k * (g k.succ - g k.castSucc) =
      g k₀.castSucc + δ k₀ * (g k₀.succ - g k₀.castSucc) := by
  induction K with
  | zero => exact Fin.elim0 k₀
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    by_cases hlast : k₀ = Fin.last m
    · subst hlast
      have hsum : ∑ k : Fin m, δ k.castSucc * (g k.castSucc.succ - g k.castSucc.castSucc) =
          g (Fin.last m).castSucc - g 0 := by
        rw [Finset.sum_congr rfl fun k _ ↦ by
          rw [h1 k.castSucc (Fin.castSucc_lt_last k), one_mul, Fin.succ_castSucc]]
        exact sum_fin_sub_eq (fun i ↦ g i.castSucc)
      rw [hsum]; ring
    · obtain ⟨j₀, rfl⟩ := Fin.exists_castSucc_eq.mpr hlast
      have hih : g 0 + ∑ k : Fin m, δ k.castSucc * (g k.castSucc.succ - g k.castSucc.castSucc) =
          g j₀.castSucc.castSucc +
            δ j₀.castSucc * (g j₀.castSucc.succ - g j₀.castSucc.castSucc) := by
        simpa [Fin.castSucc_zero] using ih (fun i ↦ g i.castSucc) (fun k ↦ δ k.castSucc) j₀
          (fun k hk ↦ h1 k.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hk))
          (fun k hk ↦ h0 k.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hk))
      rw [h0 (Fin.last m) (Fin.castSucc_lt_last j₀), zero_mul, add_zero, hih]

section IncrementalProperties
variable {xLb xUb : ℝ} {P : IntervalSubdivision xLb xUb} {f : ℝ → ℝ}
  {δ : Fin P.n → ℝ} {u : Fin (P.n - 1) → ℝ} {x w : ℝ}
private lemma IsPwlIncremental.antitone_delta (h : IsPwlIncremental P f δ u x w) :
    Antitone δ := by
  rw [isPwlIncremental_iff] at h
  have hstep : ∀ (a : Fin P.n) (d : ℕ) (hd : (a : ℕ) + d < P.n), δ ⟨(a : ℕ) + d, hd⟩ ≤ δ a := by
    intro a d; induction d with
    | zero => intro _; exact le_rfl
    | succ n ih =>
      intro hd; let j : Fin (P.n - 1) := ⟨(a : ℕ) + n, by omega⟩
      have h1 : δ ⟨(a : ℕ) + (n + 1), hd⟩ ≤ u j := by simpa only [j, Nat.add_assoc] using h.1 j
      exact h1.trans ((h.2.2.2.2.1 j).trans (ih (by omega)))
  intro a b hab
  convert hstep a ((b : ℕ) - (a : ℕ)) (by omega) using 2
  exact Fin.ext (Nat.add_sub_of_le hab).symm
/-- Every increment variable `δ k` in an incremental PWL solution lies in `[0, 1]`. -/
theorem IsPwlIncremental.delta_mem_Icc (h : IsPwlIncremental P f δ u x w) (k : Fin P.n) :
    δ k ∈ Set.Icc (0 : ℝ) 1 := by
  have hant := h.antitone_delta; rw [isPwlIncremental_iff] at h
  exact ⟨h.2.2.2.2.2.1.trans (hant (show (k : ℕ) ≤ P.n - 1 by omega)),
    (hant (Nat.zero_le _)).trans h.2.2.2.1⟩
/-- The binary activation variables `u` in an incremental PWL solution are nonincreasing. -/
theorem IsPwlIncremental.antitone_u (h : IsPwlIncremental P f δ u x w) : Antitone u := by
  have hant := h.antitone_delta; rw [isPwlIncremental_iff] at h
  intro i j hij; rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (h.2.2.2.2.1 j).trans
      ((hant (show (⟨(i : ℕ) + 1, by omega⟩ : Fin P.n) ≤ ⟨(j : ℕ), by omega⟩ from
        Nat.succ_le_of_lt hlt)).trans (h.1 i))
/-- The activated binary sum $t_0 + \sum_{j=0}^{n-2} u_j (t_{j+1} - t_j)$ is at most `x`. -/
theorem IsPwlIncremental.sum_u_le_x (h : IsPwlIncremental P f δ u x w) :
    P.pts 0 + ∑ j : Fin (P.n - 1),
      u j * (P.pts ⟨(j : ℕ) + 1, by omega⟩ - P.pts ⟨(j : ℕ), by omega⟩) ≤ x := by
  rw [isPwlIncremental_iff] at h; rw [h.2.1, sum_fin_split_last P.hn]
  have hsum :
      ∑ j : Fin (P.n - 1), u j * (P.pts ⟨(j : ℕ) + 1, by omega⟩ - P.pts ⟨(j : ℕ), by omega⟩) ≤
        ∑ j : Fin (P.n - 1), δ ⟨(j : ℕ), by omega⟩ *
          (P.pts (⟨(j : ℕ), by omega⟩ : Fin P.n).succ -
            P.pts (⟨(j : ℕ), by omega⟩ : Fin P.n).castSucc) :=
    Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right (h.2.2.2.2.1 j) (P.sub_nonneg_pts ⟨(j : ℕ), by omega⟩)
  let kLast : Fin P.n := ⟨P.n - 1, Nat.sub_lt P.hn Nat.one_pos⟩
  linarith [mul_nonneg h.2.2.2.2.2.1 (P.sub_nonneg_pts kLast)]
private lemma IsPwlIncremental.exists_active_index (h : IsPwlIncremental P f δ u x w) :
    ∃ k₀ : Fin P.n, (∀ k : Fin P.n, k < k₀ → δ k = 1) ∧ (∀ k : Fin P.n, k₀ < k → δ k = 0) := by
  classical
  have hant := h.antitone_delta; have hmem := h.delta_mem_Icc; rw [isPwlIncremental_iff] at h
  by_cases hzero : ∃ j : Fin (P.n - 1), u j = 0
  · let s : Finset (Fin (P.n - 1)) := Finset.univ.filter (fun j ↦ u j = 0)
    have hs : s.Nonempty := by rcases hzero with ⟨j, hj⟩; exact ⟨j, by simp [s, hj]⟩
    let j₀ : Fin (P.n - 1) := s.min' hs
    have hj₀ : u j₀ = 0 := (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
    refine ⟨⟨(j₀ : ℕ), by omega⟩, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · let j : Fin (P.n - 1) := ⟨(k : ℕ), by have : (k : ℕ) < (j₀ : ℕ) := hk; omega⟩
      have hj_ne : u j ≠ 0 := fun hju ↦ by
        have : (j₀ : ℕ) ≤ (k : ℕ) := Finset.min'_le s j (by simp [s, hju])
        have : (k : ℕ) < (j₀ : ℕ) := hk; omega
      exact le_antisymm (hmem k).2 (((h.2.2.2.2.2.2 j).eq_one_of_ne_zero hj_ne) ▸ h.2.2.2.2.1 j)
    · have hle : (⟨(j₀ : ℕ) + 1, by omega⟩ : Fin P.n) ≤ k := Nat.succ_le_of_lt hk
      exact le_antisymm ((hant hle).trans ((h.1 j₀).trans hj₀.le)) (hmem k).1
  · push Not at hzero
    refine ⟨⟨P.n - 1, Nat.sub_lt P.hn Nat.one_pos⟩, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · let j : Fin (P.n - 1) := ⟨(k : ℕ), hk⟩
      have hj1 : u j = 1 := (h.2.2.2.2.2.2 j).eq_one_of_ne_zero (hzero j)
      exact le_antisymm (hmem k).2 (hj1 ▸ h.2.2.2.2.1 j)
    · have : P.n - 1 < (k : ℕ) := hk; omega
/-- The argument `x` of any incremental PWL solution lies in `[xLb, xUb]`. -/
theorem IsPwlIncremental.x_mem_Icc (h : IsPwlIncremental P f δ u x w) :
    x ∈ Set.Icc xLb xUb := by
  have hmem := h.delta_mem_Icc; rw [isPwlIncremental_iff] at h
  have hnonneg : 0 ≤ ∑ k : Fin P.n, δ k * (P.pts k.succ - P.pts k.castSucc) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hmem k).1 (P.sub_nonneg_pts k)
  have hle : ∑ k : Fin P.n, δ k * (P.pts k.succ - P.pts k.castSucc) ≤
      P.pts (Fin.last P.n) - P.pts 0 := by
    rw [← sum_fin_sub_eq P.pts]
    exact Finset.sum_le_sum fun k _ ↦
      (mul_le_mul_of_nonneg_right (hmem k).2 (P.sub_nonneg_pts k)).trans_eq (one_mul _)
  exact ⟨by linarith [h.2.1, P.pts_zero], by linarith [h.2.1, P.pts_zero, P.pts_last]⟩
/-- Under strictly increasing breakpoints, `w` equals `P.piecewiseLinear f x`. -/
theorem IsPwlIncremental.w_eq_piecewiseLinear (ht : StrictMono P.pts)
    (h : IsPwlIncremental P f δ u x w) : w = P.piecewiseLinear f x := by
  obtain ⟨k₀, h1, h0⟩ := h.exists_active_index
  have hδ := h.delta_mem_Icc k₀; rw [isPwlIncremental_iff] at h
  have hx_eq : x = P.pts k₀.castSucc + δ k₀ * (P.pts k₀.succ - P.pts k₀.castSucc) := by
    rw [h.2.1, sum_fin_active_eq P.pts δ k₀ h1 h0]
  have hw_eq : w =
      f (P.pts k₀.castSucc) + δ k₀ * (f (P.pts k₀.succ) - f (P.pts k₀.castSucc)) := by
    rw [h.2.2.1, sum_fin_active_eq (fun i ↦ f (P.pts i)) δ k₀ h1 h0]
  have hstep : 0 < P.pts k₀.succ - P.pts k₀.castSucc := sub_pos.mpr (ht k₀.castSucc_lt_succ)
  have hx_mem : x ∈ Set.Icc (P.pts k₀.castSucc) (P.pts k₀.succ) :=
    ⟨by have := mul_nonneg hδ.1 hstep.le; linarith,
      by have := mul_le_mul_of_nonneg_right hδ.2 hstep.le; linarith⟩
  have hδ_val : δ k₀ = (x - P.pts k₀.castSucc) / (P.pts k₀.succ - P.pts k₀.castSucc) := by
    rw [hx_eq]; field_simp [hstep.ne']; ring
  rw [hw_eq, hδ_val, piecewiseLinear_eq_pwlPiece P ht f hx_mem,
    pwlPiece_eq_add_mul f (ht k₀.castSucc_lt_succ).ne]
end IncrementalProperties

/-- Every `x ∈ [xLb, xUb]` admits `(δ, u)` realizing `(x, P.piecewiseLinear f x)` in
`IsPwlIncremental` when `P.pts` is strictly increasing. -/
theorem exists_isPwlIncremental_of_mem_Icc {xLb xUb : ℝ} (P : IntervalSubdivision xLb xUb)
    (ht : StrictMono P.pts) (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Set.Icc xLb xUb) :
    ∃ δ u, IsPwlIncremental P f δ u x (P.piecewiseLinear f x) := by
  obtain ⟨k₀, hk₀⟩ := P.exists_mem_Icc hx
  have hstep : 0 < P.pts k₀.succ - P.pts k₀.castSucc := sub_pos.mpr (ht k₀.castSucc_lt_succ)
  let θ : ℝ := (x - P.pts k₀.castSucc) / (P.pts k₀.succ - P.pts k₀.castSucc)
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hk₀.1) hstep.le
  have hθ1 : θ ≤ 1 := (div_le_one hstep).mpr (by linarith [hk₀.2])
  let δ : Fin P.n → ℝ := fun k ↦ if k < k₀ then 1 else if k = k₀ then θ else 0
  let u : Fin (P.n - 1) → ℝ := fun j ↦ if (j : ℕ) < (k₀ : ℕ) then 1 else 0
  have hδ1 : ∀ k, δ k ≤ 1 := fun k ↦ by dsimp [δ]; split_ifs <;> linarith
  have hδ0 : ∀ k, 0 ≤ δ k := fun k ↦ by dsimp [δ]; split_ifs <;> linarith
  have h1 : ∀ k < k₀, δ k = 1 := fun k hk ↦ by simp [δ, hk]
  have h0 : ∀ k, k₀ < k → δ k = 0 := fun k hk ↦ by simp [δ, not_lt.mpr hk.le, hk.ne']
  refine ⟨δ, u, (isPwlIncremental_iff _ _ _ _ _ _).mpr
    ⟨?_, ?_, ?_, hδ1 ⟨0, P.hn⟩, ?_, hδ0 ⟨P.n - 1, Nat.sub_lt P.hn Nat.one_pos⟩,
      fun _ ↦ isBinary_ite _⟩⟩
  · intro j; by_cases hj : (j : ℕ) < (k₀ : ℕ)
    · simpa only [u, hj, ↓reduceIte] using hδ1 ⟨(j : ℕ) + 1, by omega⟩
    · simp [u, hj, h0 ⟨(j : ℕ) + 1, by omega⟩ (show (k₀ : ℕ) < (j : ℕ) + 1 by omega)]
  · rw [sum_fin_active_eq P.pts δ k₀ h1 h0, show δ k₀ = θ by simp [δ]]
    dsimp [θ]; field_simp [hstep.ne']; ring
  · rw [sum_fin_active_eq (fun i ↦ f (P.pts i)) δ k₀ h1 h0, show δ k₀ = θ by simp [δ],
      piecewiseLinear_eq_pwlPiece P ht f hk₀, pwlPiece_eq_add_mul f (ht k₀.castSucc_lt_succ).ne]
  · intro j; by_cases hj : (j : ℕ) < (k₀ : ℕ)
    · simp [u, hj, h1 ⟨(j : ℕ), by omega⟩ hj]
    · simpa only [u, hj, ↓reduceIte] using hδ0 ⟨(j : ℕ), by omega⟩
/-- Exact characterization of the incremental ($\delta$-) PWL formulation under strictly
increasing breakpoints: `(x, w)` is realizable iff `x ∈ [xLb, xUb]` and
`w = P.piecewiseLinear f x`. -/
theorem exists_isPwlIncremental_iff {xLb xUb : ℝ} (P : IntervalSubdivision xLb xUb)
    (ht : StrictMono P.pts) (f : ℝ → ℝ) (x w : ℝ) :
    (∃ δ u, IsPwlIncremental P f δ u x w) ↔
      x ∈ Set.Icc xLb xUb ∧ w = P.piecewiseLinear f x :=
  ⟨fun ⟨_, _, h⟩ ↦ ⟨h.x_mem_Icc, h.w_eq_piecewiseLinear ht⟩,
    fun ⟨hx, hw⟩ ↦ hw ▸ exists_isPwlIncremental_of_mem_Icc P ht f hx⟩

/-- Shifted piecewise linear relaxation `P.piecewiseLinear f x - ε / 2`. -/
noncomputable def pwlRelaxation {xLb xUb : ℝ} (P : IntervalSubdivision xLb xUb)
    (f : ℝ → ℝ) (ε x : ℝ) : ℝ := P.piecewiseLinear f x - ε / 2
theorem pwlRelaxation_def {xLb xUb : ℝ} (P : IntervalSubdivision xLb xUb) (f : ℝ → ℝ) (ε : ℝ) :
    pwlRelaxation P f ε = fun x ↦ P.piecewiseLinear f x - ε / 2 := by rfl
@[simp, grind =] theorem pwlRelaxation_apply {xLb xUb : ℝ} (P : IntervalSubdivision xLb xUb)
    (f : ℝ → ℝ) (ε x : ℝ) : pwlRelaxation P f ε x = P.piecewiseLinear f x - ε / 2 := by rfl
/-- Shifting `f` by `ε / 2` before piecewise linear interpolation equals `pwlRelaxation P f ε`. -/
theorem pwlRelaxation_eq_piecewiseLinear_sub {xLb xUb : ℝ} (P : IntervalSubdivision xLb xUb)
    (f : ℝ → ℝ) (ε x : ℝ) :
    pwlRelaxation P f ε x = P.piecewiseLinear (fun z ↦ f z - ε / 2) x := by
  rw [piecewiseLinear_sub_const, pwlRelaxation_apply]
/-- If `P.piecewiseLinear f` approximates `f` within `ε / 2` on `[xLb, xUb]`, then
`pwlRelaxation P f ε` is an `ε`-underestimator of `f` on `[xLb, xUb]` with uniform error `≤ ε`. -/
theorem isEpsUnderestimatorOn_pwlRelaxation {xLb xUb : ℝ} {P : IntervalSubdivision xLb xUb}
    {f : ℝ → ℝ} {ε : ℝ}
    (h : ∀ x ∈ Set.Icc xLb xUb, |P.piecewiseLinear f x - f x| ≤ ε / 2) :
    IsEpsUnderestimatorOn f (pwlRelaxation P f ε) (Set.Icc xLb xUb) ε ∧
      ∀ x ∈ Set.Icc xLb xUb, |pwlRelaxation P f ε x - f x| ≤ ε := by
  refine ⟨(isEpsUnderestimatorOn_iff _ _ _ _).mpr fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have habs := abs_le.mp (h x hx)
    simp only [pwlRelaxation_apply]; constructor <;> linarith
  · have habs := abs_le.mp (h x hx)
    simp only [pwlRelaxation_apply]; exact abs_le.mpr ⟨by linarith, by linarith⟩
/-- Concrete counterexample showing that an unshifted `(1 / 4)`-approximation need not
underestimate `f`: for `f(z) = z ^ 2` on `IntervalSubdivision.uniform (0 ≤ 1) 1`, the uniform
error on `[0, 1]` is at most `1 / 4` yet the interpolant strictly exceeds `z ^ 2` at `1 / 2`. -/
theorem witness_piecewiseLinear_sq_not_underestimator :
    (∀ x ∈ Set.Icc (0 : ℝ) 1,
      |(IntervalSubdivision.uniform (by norm_num : (0 : ℝ) ≤ 1) 1 Nat.one_pos).piecewiseLinear
          (fun z ↦ z ^ 2) x - x ^ 2| ≤ 1 / 4) ∧
      (1 / 2 : ℝ) ^ 2 <
        (IntervalSubdivision.uniform (by norm_num : (0 : ℝ) ≤ 1) 1 Nat.one_pos).piecewiseLinear
          (fun z ↦ z ^ 2) (1 / 2) := by
  let P := IntervalSubdivision.uniform (by norm_num : (0 : ℝ) ≤ 1) 1 Nat.one_pos
  have ht : StrictMono P.pts := IntervalSubdivision.strictMono_uniform zero_lt_one 1 Nat.one_pos
  let k₀ : Fin P.n := ⟨0, P.hn⟩
  have h0 : P.pts k₀.castSucc = 0 := P.pts_zero
  have h1 : P.pts k₀.succ = 1 := by
    rw [show k₀.succ = Fin.last P.n from Fin.ext (by simp [k₀, P]), P.pts_last]
  have hval : ∀ x ∈ Set.Icc (0 : ℝ) 1, P.piecewiseLinear (fun z ↦ z ^ 2) x = x := fun x hx ↦ by
    have hx' : x ∈ Set.Icc (P.pts k₀.castSucc) (P.pts k₀.succ) := by rwa [h0, h1]
    rw [piecewiseLinear_eq_pwlPiece P ht (fun z ↦ z ^ 2) hx', h0, h1]; simp
  refine ⟨fun x hx ↦ ?_, by rw [hval (1 / 2) (by norm_num)]; norm_num⟩
  rw [hval x hx]
  exact abs_le.mpr ⟨by nlinarith [hx.1, hx.2], by nlinarith [sq_nonneg (x - 1 / 2)]⟩
end PiecewiseLinear
end Papers.arxiv_2603_16505
