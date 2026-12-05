module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Dančo, Karel Chvalovský, Mikoláš
   Janota, "Revisiting Incremental Linearization for Nonlinear Integer Arithmetic",
   arXiv:2608.04835, https://arxiv.org/abs/2608.04835. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Group.Unbundled.Int
public import Mathlib.Data.Finset.Basic

/-!
# QF_NIA and QF_LIA Syntax, Semantics, Substitutions, and Monomials

This module formalizes Section 2 of Dančo, Chvalovský, and Janota,
*Revisiting Incremental Linearization for Nonlinear Integer Arithmetic* (`arXiv:2608.04835`).

## Main definitions

* `Term`: quantifier-free integer arithmetic terms over the SMT-LIB signature
  `{+, -, ·, div, mod, abs}` with integer numerals and variables.
* `RelOp`, `Atom`, `Literal`, `Formula`: quantifier-free atoms over `{<, ≤, ≈, ≥, >}`,
  signed literals, and Boolean formulas.
* `Term.IsLinear`, `Atom.IsLinear`, `Literal.IsLinear`, `Formula.IsLinear`: syntactic
  characterization of the QF_LIA fragment (multiplication only by integer constants, and
  `div`/`mod` only by nonzero integer constants).
* `Term.eval`, `Atom.eval`, `Literal.eval`, `Formula.eval`, `Formula.Satisfiable`,
  `Formula.Valid`: standard integer interpretation using SMT-LIB Euclidean `div`/`mod`
  (`Int.ediv`, `Int.emod`).
* `Term.subst`, `Formula.subst`: simultaneous term substitution.
* `Monomial`: finite products of variable powers `x₁^{k₁} ⋯ xₙ^{kₙ}`.

## Main results

* `Term.eval_subst`, `Formula.eval_subst`: soundness of simultaneous substitution.
* `Term.eval_eq_of_eq_on_vars`, `Literal.eval_iff_of_eq_on_vars`,
  `Formula.eval_iff_of_eq_on_vars`: coincidence lemmas showing evaluation depends only on
  occurring variables.
* `Monomial.eval_toTerm`: agreement between monomial evaluation and syntactic term evaluation.
-/

public section

namespace Papers.arxiv_2608_04835

section Terms

variable {V W U : Type*}

/-- Quantifier-free nonlinear integer arithmetic (QF_NIA) terms over variable type `V`,
matching Section 2 of `arXiv:2608.04835`. -/
inductive Term (V : Type*) where
  /-- Integer constant (numeral). -/
  | const (c : ℤ)
  /-- Integer variable. -/
  | var (x : V)
  /-- Unary negation. -/
  | neg (t : Term V)
  /-- Integer addition. -/
  | add (t₁ t₂ : Term V)
  /-- Integer subtraction. -/
  | sub (t₁ t₂ : Term V)
  /-- Integer multiplication. -/
  | mul (t₁ t₂ : Term V)
  /-- SMT-LIB Euclidean integer division (`div`). -/
  | ediv (t₁ t₂ : Term V)
  /-- SMT-LIB Euclidean integer modulo (`mod`). -/
  | emod (t₁ t₂ : Term V)
  /-- Integer absolute value (`abs`). -/
  | abs (t : Term V)
  deriving DecidableEq

/-- Scale a term on the left by an integer numeral `c`. -/
def Term.scale (c : ℤ) (t : Term V) : Term V :=
  .mul (.const c) t

/-- Fixed-exponent power `t ^ k` built from multiplication and `const 1`. -/
def Term.pow (t : Term V) : ℕ → Term V
  | 0 => .const 1
  | 1 => t
  | k + 2 => .mul (t.pow (k + 1)) t

/-- Check whether a term is an integer numeral. -/
def Term.isConst : Term V → Bool
  | .const _ => true
  | _ => false

/-- Check whether a term is a nonzero integer numeral. -/
def Term.isNonzeroConst : Term V → Bool
  | .const c => decide (c ≠ 0)
  | _ => false

/-- Boolean decision procedure for syntactic membership in QF_LIA:
multiplication is restricted to constant factors, and `div`/`mod` are restricted to
nonzero constant divisors. -/
def Term.isLinear : Term V → Bool
  | .const _ => true
  | .var _ => true
  | .neg t => t.isLinear
  | .add t₁ t₂ => t₁.isLinear && t₂.isLinear
  | .sub t₁ t₂ => t₁.isLinear && t₂.isLinear
  | .mul t₁ t₂ => (t₁.isConst && t₂.isLinear) || (t₁.isLinear && t₂.isConst)
  | .ediv t₁ t₂ => t₁.isLinear && t₂.isNonzeroConst
  | .emod t₁ t₂ => t₁.isLinear && t₂.isNonzeroConst
  | .abs t => t.isLinear

/-- Prop-level predicate asserting that a term belongs to QF_LIA. -/
def Term.IsLinear (t : Term V) : Prop :=
  t.isLinear = true

instance instDecidablePredTermIsLinear : DecidablePred (Term.IsLinear (V := V)) :=
  fun t ↦ inferInstanceAs (Decidable (t.isLinear = true))

@[simp]
theorem Term.isLinear_const (c : ℤ) : (Term.const c : Term V).IsLinear := by
  rfl

@[simp]
theorem Term.isLinear_var (x : V) : (Term.var x).IsLinear := by
  rfl

@[simp]
theorem Term.isLinear_neg {t : Term V} : (Term.neg t).IsLinear ↔ t.IsLinear := by
  rfl

@[simp]
theorem Term.isLinear_abs {t : Term V} : (Term.abs t).IsLinear ↔ t.IsLinear := by
  rfl

/-- Negation preserves QF_LIA linearity. -/
theorem Term.IsLinear.neg {t : Term V} (ht : t.IsLinear) : (Term.neg t).IsLinear :=
  Term.isLinear_neg.2 ht

/-- Absolute value preserves QF_LIA linearity. -/
theorem Term.IsLinear.abs {t : Term V} (ht : t.IsLinear) : (Term.abs t).IsLinear :=
  Term.isLinear_abs.2 ht

theorem Term.isLinear_add_iff {t₁ t₂ : Term V} :
    (Term.add t₁ t₂).IsLinear ↔ t₁.IsLinear ∧ t₂.IsLinear := by
  simp [Term.IsLinear, Term.isLinear]

theorem Term.isLinear_sub_iff {t₁ t₂ : Term V} :
    (Term.sub t₁ t₂).IsLinear ↔ t₁.IsLinear ∧ t₂.IsLinear := by
  simp [Term.IsLinear, Term.isLinear]

/-- Addition preserves QF_LIA linearity. -/
theorem Term.IsLinear.add {t₁ t₂ : Term V} (h₁ : t₁.IsLinear) (h₂ : t₂.IsLinear) :
    (Term.add t₁ t₂).IsLinear :=
  Term.isLinear_add_iff.2 ⟨h₁, h₂⟩

/-- Subtraction preserves QF_LIA linearity. -/
theorem Term.IsLinear.sub {t₁ t₂ : Term V} (h₁ : t₁.IsLinear) (h₂ : t₂.IsLinear) :
    (Term.sub t₁ t₂).IsLinear :=
  Term.isLinear_sub_iff.2 ⟨h₁, h₂⟩

/-- Left multiplication by an integer numeral preserves QF_LIA linearity. -/
theorem Term.IsLinear.mul_const_left (c : ℤ) {t : Term V} (ht : t.IsLinear) :
    (Term.mul (.const c) t).IsLinear := by
  rw [Term.IsLinear] at ht
  simp [Term.IsLinear, Term.isLinear, Term.isConst, ht]

/-- Right multiplication by an integer numeral preserves QF_LIA linearity. -/
theorem Term.IsLinear.mul_const_right {t : Term V} (c : ℤ) (ht : t.IsLinear) :
    (Term.mul t (.const c)).IsLinear := by
  rw [Term.IsLinear] at ht
  simp [Term.IsLinear, Term.isLinear, Term.isConst, ht]

/-- Scaling by an integer numeral preserves QF_LIA linearity. -/
theorem Term.IsLinear.scale (c : ℤ) {t : Term V} (ht : t.IsLinear) :
    (t.scale c).IsLinear :=
  ht.mul_const_left c

/-- Division by a nonzero integer numeral preserves QF_LIA linearity. -/
theorem Term.IsLinear.ediv_const {t : Term V} {c : ℤ} (ht : t.IsLinear) (hc : c ≠ 0) :
    (Term.ediv t (.const c)).IsLinear := by
  rw [Term.IsLinear] at ht
  simp [Term.IsLinear, Term.isLinear, Term.isNonzeroConst, ht, hc]

/-- Modulo by a nonzero integer numeral preserves QF_LIA linearity. -/
theorem Term.IsLinear.emod_const {t : Term V} {c : ℤ} (ht : t.IsLinear) (hc : c ≠ 0) :
    (Term.emod t (.const c)).IsLinear := by
  rw [Term.IsLinear] at ht
  simp [Term.IsLinear, Term.isLinear, Term.isNonzeroConst, ht, hc]

/-- Standard integer interpretation of a QF_NIA term under an assignment `μ : V → ℤ`,
using SMT-LIB Euclidean `div` (`Int.ediv`) and `mod` (`Int.emod`). -/
def Term.eval (μ : V → ℤ) : Term V → ℤ
  | .const c => c
  | .var x => μ x
  | .neg t => -(t.eval μ)
  | .add t₁ t₂ => t₁.eval μ + t₂.eval μ
  | .sub t₁ t₂ => t₁.eval μ - t₂.eval μ
  | .mul t₁ t₂ => t₁.eval μ * t₂.eval μ
  | .ediv t₁ t₂ => t₁.eval μ / t₂.eval μ
  | .emod t₁ t₂ => t₁.eval μ % t₂.eval μ
  | .abs t => |t.eval μ|

@[simp]
theorem Term.eval_const (μ : V → ℤ) (c : ℤ) : (Term.const c).eval μ = c := by rfl

@[simp]
theorem Term.eval_var (μ : V → ℤ) (x : V) : (Term.var x).eval μ = μ x := by rfl

@[simp]
theorem Term.eval_neg (μ : V → ℤ) (t : Term V) : (Term.neg t).eval μ = -(t.eval μ) := by rfl

@[simp]
theorem Term.eval_add (μ : V → ℤ) (t₁ t₂ : Term V) :
    (Term.add t₁ t₂).eval μ = t₁.eval μ + t₂.eval μ := by rfl

@[simp]
theorem Term.eval_sub (μ : V → ℤ) (t₁ t₂ : Term V) :
    (Term.sub t₁ t₂).eval μ = t₁.eval μ - t₂.eval μ := by rfl

@[simp]
theorem Term.eval_mul (μ : V → ℤ) (t₁ t₂ : Term V) :
    (Term.mul t₁ t₂).eval μ = t₁.eval μ * t₂.eval μ := by rfl

@[simp]
theorem Term.eval_ediv (μ : V → ℤ) (t₁ t₂ : Term V) :
    (Term.ediv t₁ t₂).eval μ = t₁.eval μ / t₂.eval μ := by rfl

@[simp]
theorem Term.eval_emod (μ : V → ℤ) (t₁ t₂ : Term V) :
    (Term.emod t₁ t₂).eval μ = t₁.eval μ % t₂.eval μ := by rfl

@[simp]
theorem Term.eval_abs (μ : V → ℤ) (t : Term V) : (Term.abs t).eval μ = |t.eval μ| := by rfl

@[simp]
theorem Term.eval_scale (μ : V → ℤ) (c : ℤ) (t : Term V) :
    (t.scale c).eval μ = c * t.eval μ := by rfl

@[simp]
theorem Term.eval_pow (μ : V → ℤ) (t : Term V) : ∀ k : ℕ, (t.pow k).eval μ = (t.eval μ) ^ k
  | 0 => by simp [Term.pow]
  | 1 => by simp [Term.pow]
  | k + 2 => by
      simp only [Term.pow, Term.eval_mul, Term.eval_pow μ t (k + 1), pow_succ]

/-- Simultaneous substitution of terms for variables in a QF_NIA term. -/
def Term.subst (σ : V → Term W) : Term V → Term W
  | .const c => .const c
  | .var x => σ x
  | .neg t => .neg (t.subst σ)
  | .add t₁ t₂ => .add (t₁.subst σ) (t₂.subst σ)
  | .sub t₁ t₂ => .sub (t₁.subst σ) (t₂.subst σ)
  | .mul t₁ t₂ => .mul (t₁.subst σ) (t₂.subst σ)
  | .ediv t₁ t₂ => .ediv (t₁.subst σ) (t₂.subst σ)
  | .emod t₁ t₂ => .emod (t₁.subst σ) (t₂.subst σ)
  | .abs t => .abs (t.subst σ)

/-- Variable renaming on terms. -/
def Term.rename (f : V → W) (t : Term V) : Term W :=
  t.subst (fun x ↦ .var (f x))

/-- Soundness of simultaneous substitution on terms. -/
theorem Term.eval_subst (μ : W → ℤ) (σ : V → Term W) (t : Term V) :
    (t.subst σ).eval μ = t.eval (fun x ↦ (σ x).eval μ) := by
  induction t with
  | const _ => rfl
  | var _ => rfl
  | neg t ih => simp [Term.subst, ih]
  | add t₁ t₂ ih₁ ih₂ => simp [Term.subst, ih₁, ih₂]
  | sub t₁ t₂ ih₁ ih₂ => simp [Term.subst, ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ => simp [Term.subst, ih₁, ih₂]
  | ediv t₁ t₂ ih₁ ih₂ => simp [Term.subst, ih₁, ih₂]
  | emod t₁ t₂ ih₁ ih₂ => simp [Term.subst, ih₁, ih₂]
  | abs t ih => simp [Term.subst, ih]

/-- Soundness of variable renaming on terms. -/
theorem Term.eval_rename (μ : W → ℤ) (f : V → W) (t : Term V) :
    (t.rename f).eval μ = t.eval (μ ∘ f) := by
  simpa [Term.rename, Function.comp_def] using Term.eval_subst μ (fun x ↦ .var (f x)) t

/-- Identity substitution leaves every term unchanged. -/
theorem Term.subst_id (t : Term V) : t.subst Term.var = t := by
  induction t with
  | const _ => rfl
  | var _ => rfl
  | neg t ih => simp [Term.subst, ih]
  | add t₁ t₂ ih₁ ih₂ => simp [Term.subst, ih₁, ih₂]
  | sub t₁ t₂ ih₁ ih₂ => simp [Term.subst, ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ => simp [Term.subst, ih₁, ih₂]
  | ediv t₁ t₂ ih₁ ih₂ => simp [Term.subst, ih₁, ih₂]
  | emod t₁ t₂ ih₁ ih₂ => simp [Term.subst, ih₁, ih₂]
  | abs t ih => simp [Term.subst, ih]

/-- Composition of term substitutions. -/
theorem Term.subst_comp (τ : W → Term U) (σ : V → Term W) (t : Term V) :
    (t.subst σ).subst τ = t.subst (fun x ↦ (σ x).subst τ) := by
  induction t with
  | const _ => rfl
  | var _ => rfl
  | neg t ih => simp [Term.subst, ih]
  | add t₁ t₂ ih₁ ih₂ => simp [Term.subst, ih₁, ih₂]
  | sub t₁ t₂ ih₁ ih₂ => simp [Term.subst, ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ => simp [Term.subst, ih₁, ih₂]
  | ediv t₁ t₂ ih₁ ih₂ => simp [Term.subst, ih₁, ih₂]
  | emod t₁ t₂ ih₁ ih₂ => simp [Term.subst, ih₁, ih₂]
  | abs t ih => simp [Term.subst, ih]

private lemma Term.isConst_eq_true_iff {t : Term V} :
    t.isConst = true ↔ ∃ c : ℤ, t = .const c := by
  cases t <;> simp [Term.isConst]

/-- Variable renaming preserves QF_LIA linearity of terms. -/
theorem Term.IsLinear.rename (f : V → W) {t : Term V} (ht : t.IsLinear) :
    (t.rename f).IsLinear := by
  induction t with
  | const _ => exact Term.isLinear_const _
  | var _ => exact Term.isLinear_var _
  | neg t ih => exact ih ht
  | add t₁ t₂ ih₁ ih₂ =>
      obtain ⟨h₁, h₂⟩ := Term.isLinear_add_iff.1 ht
      exact (ih₁ h₁).add (ih₂ h₂)
  | sub t₁ t₂ ih₁ ih₂ =>
      obtain ⟨h₁, h₂⟩ := Term.isLinear_sub_iff.1 ht
      exact (ih₁ h₁).sub (ih₂ h₂)
  | mul t₁ t₂ ih₁ ih₂ =>
      simp only [Term.IsLinear, Term.isLinear, Bool.or_eq_true, Bool.and_eq_true] at ht
      rcases ht with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · obtain ⟨c, rfl⟩ := Term.isConst_eq_true_iff.1 h₁
        exact (ih₂ h₂).mul_const_left c
      · obtain ⟨c, rfl⟩ := Term.isConst_eq_true_iff.1 h₂
        exact (ih₁ h₁).mul_const_right c
  | ediv t₁ t₂ ih₁ _ =>
      cases t₂ with
      | const c =>
          simp only [Term.IsLinear, Term.isLinear, Term.isNonzeroConst, Bool.and_eq_true,
            decide_eq_true_eq] at ht
          exact (ih₁ ht.1).ediv_const ht.2
      | _ => simp [Term.IsLinear, Term.isLinear, Term.isNonzeroConst] at ht
  | emod t₁ t₂ ih₁ _ =>
      cases t₂ with
      | const c =>
          simp only [Term.IsLinear, Term.isLinear, Term.isNonzeroConst, Bool.and_eq_true,
            decide_eq_true_eq] at ht
          exact (ih₁ ht.1).emod_const ht.2
      | _ => simp [Term.IsLinear, Term.isLinear, Term.isNonzeroConst] at ht
  | abs t ih => exact ih ht

/-- Finite set of variables occurring in a term. -/
def Term.vars [DecidableEq V] : Term V → Finset V
  | .const _ => ∅
  | .var x => {x}
  | .neg t => t.vars
  | .add t₁ t₂ => t₁.vars ∪ t₂.vars
  | .sub t₁ t₂ => t₁.vars ∪ t₂.vars
  | .mul t₁ t₂ => t₁.vars ∪ t₂.vars
  | .ediv t₁ t₂ => t₁.vars ∪ t₂.vars
  | .emod t₁ t₂ => t₁.vars ∪ t₂.vars
  | .abs t => t.vars

@[simp]
theorem Term.vars_const [DecidableEq V] (c : ℤ) : (Term.const c : Term V).vars = ∅ := by rfl

@[simp]
theorem Term.vars_var [DecidableEq V] (x : V) : (Term.var x).vars = {x} := by rfl

@[simp]
theorem Term.vars_neg [DecidableEq V] (t : Term V) : (Term.neg t).vars = t.vars := by rfl

@[simp]
theorem Term.vars_add [DecidableEq V] (t₁ t₂ : Term V) :
    (Term.add t₁ t₂).vars = t₁.vars ∪ t₂.vars := by rfl

@[simp]
theorem Term.vars_sub [DecidableEq V] (t₁ t₂ : Term V) :
    (Term.sub t₁ t₂).vars = t₁.vars ∪ t₂.vars := by rfl

@[simp]
theorem Term.vars_mul [DecidableEq V] (t₁ t₂ : Term V) :
    (Term.mul t₁ t₂).vars = t₁.vars ∪ t₂.vars := by rfl

@[simp]
theorem Term.vars_ediv [DecidableEq V] (t₁ t₂ : Term V) :
    (Term.ediv t₁ t₂).vars = t₁.vars ∪ t₂.vars := by rfl

@[simp]
theorem Term.vars_emod [DecidableEq V] (t₁ t₂ : Term V) :
    (Term.emod t₁ t₂).vars = t₁.vars ∪ t₂.vars := by rfl

@[simp]
theorem Term.vars_abs [DecidableEq V] (t : Term V) : (Term.abs t).vars = t.vars := by rfl

/-- Coincidence lemma for terms: evaluation depends only on variables occurring in the term. -/
theorem Term.eval_eq_of_eq_on_vars [DecidableEq V] {μ₁ μ₂ : V → ℤ} {t : Term V}
    (h : ∀ x ∈ t.vars, μ₁ x = μ₂ x) : t.eval μ₁ = t.eval μ₂ := by
  induction t with
  | const _ => rfl
  | var x => exact h x (by simp)
  | neg t ih =>
      simp only [Term.eval_neg]
      rw [ih (fun x hx ↦ h x hx)]
  | add t₁ t₂ ih₁ ih₂ =>
      simp only [Term.eval_add]
      rw [ih₁ (fun x hx ↦ h x (Finset.mem_union_left _ hx)),
        ih₂ (fun x hx ↦ h x (Finset.mem_union_right _ hx))]
  | sub t₁ t₂ ih₁ ih₂ =>
      simp only [Term.eval_sub]
      rw [ih₁ (fun x hx ↦ h x (Finset.mem_union_left _ hx)),
        ih₂ (fun x hx ↦ h x (Finset.mem_union_right _ hx))]
  | mul t₁ t₂ ih₁ ih₂ =>
      simp only [Term.eval_mul]
      rw [ih₁ (fun x hx ↦ h x (Finset.mem_union_left _ hx)),
        ih₂ (fun x hx ↦ h x (Finset.mem_union_right _ hx))]
  | ediv t₁ t₂ ih₁ ih₂ =>
      simp only [Term.eval_ediv]
      rw [ih₁ (fun x hx ↦ h x (Finset.mem_union_left _ hx)),
        ih₂ (fun x hx ↦ h x (Finset.mem_union_right _ hx))]
  | emod t₁ t₂ ih₁ ih₂ =>
      simp only [Term.eval_emod]
      rw [ih₁ (fun x hx ↦ h x (Finset.mem_union_left _ hx)),
        ih₂ (fun x hx ↦ h x (Finset.mem_union_right _ hx))]
  | abs t ih =>
      simp only [Term.eval_abs]
      rw [ih (fun x hx ↦ h x hx)]

end Terms

section Formulas

variable {V W U : Type*}

/-- Predicate symbols `{<, ≤, ≈, ≥, >}` of QF_NIA and QF_LIA. -/
inductive RelOp where
  /-- Strict less-than `<`. -/
  | lt
  /-- Less-than-or-equal `≤`. -/
  | le
  /-- Equality `≈`. -/
  | eq
  /-- Greater-than-or-equal `≥`. -/
  | ge
  /-- Strict greater-than `>`. -/
  | gt
  deriving DecidableEq

/-- Standard integer interpretation of a predicate symbol. -/
def RelOp.eval : RelOp → ℤ → ℤ → Prop
  | .lt, a, b => a < b
  | .le, a, b => a ≤ b
  | .eq, a, b => a = b
  | .ge, a, b => a ≥ b
  | .gt, a, b => a > b

@[simp]
theorem RelOp.eval_lt (a b : ℤ) : RelOp.lt.eval a b ↔ a < b := by rfl

@[simp]
theorem RelOp.eval_le (a b : ℤ) : RelOp.le.eval a b ↔ a ≤ b := by rfl

@[simp]
theorem RelOp.eval_eq (a b : ℤ) : RelOp.eq.eval a b ↔ a = b := by rfl

@[simp]
theorem RelOp.eval_ge (a b : ℤ) : RelOp.ge.eval a b ↔ a ≥ b := by rfl

@[simp]
theorem RelOp.eval_gt (a b : ℤ) : RelOp.gt.eval a b ↔ a > b := by rfl

/-- Computable Boolean evaluation of a predicate symbol. -/
def RelOp.evalB : RelOp → ℤ → ℤ → Bool
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)
  | .eq, a, b => decide (a = b)
  | .ge, a, b => decide (a ≥ b)
  | .gt, a, b => decide (a > b)

theorem RelOp.evalB_eq_true_iff (op : RelOp) (a b : ℤ) :
    op.evalB a b = true ↔ op.eval a b := by
  cases op <;> simp [RelOp.evalB, RelOp.eval]

/-- An atomic QF_NIA formula `lhs op rhs`. -/
@[ext]
structure Atom (V : Type*) where
  /-- Predicate symbol. -/
  op : RelOp
  /-- Left-hand term. -/
  lhs : Term V
  /-- Right-hand term. -/
  rhs : Term V
  deriving DecidableEq

/-- Boolean check for QF_LIA linearity of an atom. -/
def Atom.isLinear (a : Atom V) : Bool :=
  a.lhs.isLinear && a.rhs.isLinear

/-- Prop-level predicate asserting that an atom belongs to QF_LIA. -/
def Atom.IsLinear (a : Atom V) : Prop :=
  a.isLinear = true

instance instDecidablePredAtomIsLinear : DecidablePred (Atom.IsLinear (V := V)) :=
  fun a ↦ inferInstanceAs (Decidable (a.isLinear = true))

theorem Atom.isLinear_iff (a : Atom V) :
    a.IsLinear ↔ a.lhs.IsLinear ∧ a.rhs.IsLinear := by
  simp [Atom.IsLinear, Atom.isLinear, Term.IsLinear]

/-- Evaluate an atom under an integer assignment `μ`. -/
def Atom.eval (μ : V → ℤ) (a : Atom V) : Prop :=
  a.op.eval (a.lhs.eval μ) (a.rhs.eval μ)

@[simp]
theorem Atom.eval_mk (μ : V → ℤ) (op : RelOp) (lhs rhs : Term V) :
    (Atom.mk op lhs rhs).eval μ ↔ op.eval (lhs.eval μ) (rhs.eval μ) := by rfl

theorem Atom.eval_iff_rel (μ : V → ℤ) (a : Atom V) :
    a.eval μ ↔ a.op.eval (a.lhs.eval μ) (a.rhs.eval μ) := by rfl

/-- Computable Boolean evaluation of an atom under `μ`. -/
def Atom.evalB (μ : V → ℤ) (a : Atom V) : Bool :=
  a.op.evalB (a.lhs.eval μ) (a.rhs.eval μ)

theorem Atom.evalB_eq_true_iff (μ : V → ℤ) (a : Atom V) :
    a.evalB μ = true ↔ a.eval μ :=
  RelOp.evalB_eq_true_iff a.op (a.lhs.eval μ) (a.rhs.eval μ)

/-- Simultaneous substitution on atoms. -/
def Atom.subst (σ : V → Term W) (a : Atom V) : Atom W :=
  ⟨a.op, a.lhs.subst σ, a.rhs.subst σ⟩

/-- Soundness of simultaneous substitution on atoms. -/
theorem Atom.eval_subst (μ : W → ℤ) (σ : V → Term W) (a : Atom V) :
    (a.subst σ).eval μ ↔ a.eval (fun x ↦ (σ x).eval μ) := by
  simp only [Atom.eval, Atom.subst, Term.eval_subst]

/-- Finite set of variables occurring in an atom. -/
def Atom.vars [DecidableEq V] (a : Atom V) : Finset V :=
  a.lhs.vars ∪ a.rhs.vars

@[simp]
theorem Atom.vars_mk [DecidableEq V] (op : RelOp) (lhs rhs : Term V) :
    (Atom.mk op lhs rhs).vars = lhs.vars ∪ rhs.vars := by rfl

/-- Coincidence lemma for atoms. -/
theorem Atom.eval_iff_of_eq_on_vars [DecidableEq V] {μ₁ μ₂ : V → ℤ} {a : Atom V}
    (h : ∀ x ∈ a.vars, μ₁ x = μ₂ x) : a.eval μ₁ ↔ a.eval μ₂ := by
  have h₁ : a.lhs.eval μ₁ = a.lhs.eval μ₂ :=
    Term.eval_eq_of_eq_on_vars (fun x hx ↦ h x (Finset.mem_union_left _ hx))
  have h₂ : a.rhs.eval μ₁ = a.rhs.eval μ₂ :=
    Term.eval_eq_of_eq_on_vars (fun x hx ↦ h x (Finset.mem_union_right _ hx))
  simp only [Atom.eval, h₁, h₂]

/-- A signed atomic formula (positive or negative literal). -/
inductive Literal (V : Type*) where
  /-- Positive literal `a`. -/
  | pos (a : Atom V)
  /-- Negative literal `¬a`. -/
  | neg (a : Atom V)
  deriving DecidableEq

/-- Underlying atom of a literal. -/
def Literal.atom : Literal V → Atom V
  | .pos a => a
  | .neg a => a

/-- Boolean check for QF_LIA linearity of a literal. -/
def Literal.isLinear (ℓ : Literal V) : Bool :=
  ℓ.atom.isLinear

/-- Prop-level predicate asserting that a literal belongs to QF_LIA. -/
def Literal.IsLinear (ℓ : Literal V) : Prop :=
  ℓ.isLinear = true

/-- Evaluate a literal under an integer assignment `μ`. -/
def Literal.eval (μ : V → ℤ) : Literal V → Prop
  | .pos a => a.eval μ
  | .neg a => ¬ a.eval μ

/-- Computable Boolean evaluation of a literal under `μ`. -/
def Literal.evalB (μ : V → ℤ) : Literal V → Bool
  | .pos a => a.evalB μ
  | .neg a => !(a.evalB μ)

@[simp]
theorem Literal.eval_pos (μ : V → ℤ) (a : Atom V) : (Literal.pos a).eval μ ↔ a.eval μ := by
  rfl

@[simp]
theorem Literal.eval_neg (μ : V → ℤ) (a : Atom V) : (Literal.neg a).eval μ ↔ ¬ a.eval μ := by
  rfl

theorem Literal.evalB_eq_true_iff (μ : V → ℤ) (ℓ : Literal V) :
    ℓ.evalB μ = true ↔ ℓ.eval μ := by
  cases ℓ with
  | pos a => exact Atom.evalB_eq_true_iff μ a
  | neg a =>
      simp only [Literal.evalB, Literal.eval, Bool.not_eq_true', ← Atom.evalB_eq_true_iff μ a]
      cases a.evalB μ <;> simp

/-- Finite set of variables occurring in a literal. -/
def Literal.vars [DecidableEq V] (ℓ : Literal V) : Finset V :=
  ℓ.atom.vars

@[simp]
theorem Literal.vars_pos [DecidableEq V] (a : Atom V) : (Literal.pos a).vars = a.vars := by rfl

@[simp]
theorem Literal.vars_neg [DecidableEq V] (a : Atom V) : (Literal.neg a).vars = a.vars := by rfl

/-- Coincidence lemma for literals. -/
theorem Literal.eval_iff_of_eq_on_vars [DecidableEq V] {μ₁ μ₂ : V → ℤ} {ℓ : Literal V}
    (h : ∀ x ∈ ℓ.vars, μ₁ x = μ₂ x) : ℓ.eval μ₁ ↔ ℓ.eval μ₂ := by
  cases ℓ with
  | pos a => exact Atom.eval_iff_of_eq_on_vars h
  | neg a => exact not_congr (Atom.eval_iff_of_eq_on_vars h)

/-- Quantifier-free formulas over QF_NIA atoms. -/
inductive Formula (V : Type*) where
  /-- Logical truth `⊤`. -/
  | top
  /-- Logical falsehood `⊥`. -/
  | bot
  /-- Arithmetic atom. -/
  | atom (a : Atom V)
  /-- Logical negation. -/
  | not (φ : Formula V)
  /-- Logical conjunction. -/
  | and (φ ψ : Formula V)
  /-- Logical disjunction. -/
  | or (φ ψ : Formula V)
  /-- Logical implication. -/
  | imp (φ ψ : Formula V)
  /-- Logical biconditional. -/
  | iff (φ ψ : Formula V)
  deriving DecidableEq

/-- Smart constructor for `<`. -/
def Formula.lt (t₁ t₂ : Term V) : Formula V := .atom ⟨.lt, t₁, t₂⟩

/-- Smart constructor for `≤`. -/
def Formula.le (t₁ t₂ : Term V) : Formula V := .atom ⟨.le, t₁, t₂⟩

/-- Smart constructor for `≈`. -/
def Formula.eq (t₁ t₂ : Term V) : Formula V := .atom ⟨.eq, t₁, t₂⟩

/-- Smart constructor for `≥`. -/
def Formula.ge (t₁ t₂ : Term V) : Formula V := .atom ⟨.ge, t₁, t₂⟩

/-- Smart constructor for `>`. -/
def Formula.gt (t₁ t₂ : Term V) : Formula V := .atom ⟨.gt, t₁, t₂⟩

/-- Smart constructor for `≠`. -/
def Formula.ne (t₁ t₂ : Term V) : Formula V := .not (.eq t₁ t₂)

/-- Smart constructor for congruence modulo a constant `m`: `t₁ mod m = t₂ mod m`. -/
def Formula.modEq (m : ℤ) (t₁ t₂ : Term V) : Formula V :=
  .eq (.emod t₁ (.const m)) (.emod t₂ (.const m))

/-- Embed a literal as a formula. -/
def Formula.ofLiteral : Literal V → Formula V
  | .pos a => .atom a
  | .neg a => .not (.atom a)

/-- Finite conjunction of a list of formulas. -/
def Formula.conj : List (Formula V) → Formula V
  | [] => .top
  | φ :: φs => .and φ (Formula.conj φs)

@[simp]
theorem Formula.conj_nil : Formula.conj ([] : List (Formula V)) = .top := by rfl

@[simp]
theorem Formula.conj_cons (φ : Formula V) (φs : List (Formula V)) :
    Formula.conj (φ :: φs) = .and φ (Formula.conj φs) := by rfl

/-- Unfolding equality for `Formula.le` as an atomic formula. -/
theorem Formula.le_eq_atom (t₁ t₂ : Term V) : Formula.le t₁ t₂ = .atom ⟨.le, t₁, t₂⟩ := by rfl

/-- Unfolding equality for `Formula.ge` as an atomic formula. -/
theorem Formula.ge_eq_atom (t₁ t₂ : Term V) : Formula.ge t₁ t₂ = .atom ⟨.ge, t₁, t₂⟩ := by rfl

/-- Boolean decision procedure for syntactic membership of a formula in QF_LIA. -/
def Formula.isLinear : Formula V → Bool
  | .top => true
  | .bot => true
  | .atom a => a.isLinear
  | .not φ => φ.isLinear
  | .and φ ψ => φ.isLinear && ψ.isLinear
  | .or φ ψ => φ.isLinear && ψ.isLinear
  | .imp φ ψ => φ.isLinear && ψ.isLinear
  | .iff φ ψ => φ.isLinear && ψ.isLinear

/-- Prop-level predicate asserting that a formula belongs to QF_LIA. -/
def Formula.IsLinear (φ : Formula V) : Prop :=
  φ.isLinear = true

instance instDecidablePredFormulaIsLinear : DecidablePred (Formula.IsLinear (V := V)) :=
  fun φ ↦ inferInstanceAs (Decidable (φ.isLinear = true))

@[simp]
theorem Formula.isLinear_top : (Formula.top : Formula V).IsLinear := by rfl

@[simp]
theorem Formula.isLinear_bot : (Formula.bot : Formula V).IsLinear := by rfl

@[simp]
theorem Formula.isLinear_atom (a : Atom V) : (Formula.atom a).IsLinear ↔ a.IsLinear := by rfl

@[simp]
theorem Formula.isLinear_not (φ : Formula V) : (Formula.not φ).IsLinear ↔ φ.IsLinear := by rfl

theorem Formula.isLinear_and_iff (φ ψ : Formula V) :
    (Formula.and φ ψ).IsLinear ↔ φ.IsLinear ∧ ψ.IsLinear := by
  simp [Formula.IsLinear, Formula.isLinear]

theorem Formula.isLinear_or_iff (φ ψ : Formula V) :
    (Formula.or φ ψ).IsLinear ↔ φ.IsLinear ∧ ψ.IsLinear := by
  simp [Formula.IsLinear, Formula.isLinear]

theorem Formula.isLinear_imp_iff (φ ψ : Formula V) :
    (Formula.imp φ ψ).IsLinear ↔ φ.IsLinear ∧ ψ.IsLinear := by
  simp [Formula.IsLinear, Formula.isLinear]

theorem Formula.isLinear_iff_iff (φ ψ : Formula V) :
    (Formula.iff φ ψ).IsLinear ↔ φ.IsLinear ∧ ψ.IsLinear := by
  simp [Formula.IsLinear, Formula.isLinear]

/-- Negation preserves QF_LIA linearity. -/
theorem Formula.IsLinear.not {φ : Formula V} (h : φ.IsLinear) :
    (Formula.not φ).IsLinear :=
  (Formula.isLinear_not φ).2 h

/-- Conjunction preserves QF_LIA linearity. -/
theorem Formula.IsLinear.and {φ ψ : Formula V} (h₁ : φ.IsLinear) (h₂ : ψ.IsLinear) :
    (Formula.and φ ψ).IsLinear :=
  (Formula.isLinear_and_iff φ ψ).2 ⟨h₁, h₂⟩

/-- Disjunction preserves QF_LIA linearity. -/
theorem Formula.IsLinear.or {φ ψ : Formula V} (h₁ : φ.IsLinear) (h₂ : ψ.IsLinear) :
    (Formula.or φ ψ).IsLinear :=
  (Formula.isLinear_or_iff φ ψ).2 ⟨h₁, h₂⟩

/-- Implication preserves QF_LIA linearity. -/
theorem Formula.IsLinear.imp {φ ψ : Formula V} (h₁ : φ.IsLinear) (h₂ : ψ.IsLinear) :
    (Formula.imp φ ψ).IsLinear :=
  (Formula.isLinear_imp_iff φ ψ).2 ⟨h₁, h₂⟩

/-- Biconditional preserves QF_LIA linearity. -/
theorem Formula.IsLinear.iff {φ ψ : Formula V} (h₁ : φ.IsLinear) (h₂ : ψ.IsLinear) :
    (Formula.iff φ ψ).IsLinear :=
  (Formula.isLinear_iff_iff φ ψ).2 ⟨h₁, h₂⟩

/-- Comparison atoms built from linear terms belong to QF_LIA. -/
theorem Formula.isLinear_rel (op : RelOp) {t₁ t₂ : Term V}
    (h₁ : t₁.IsLinear) (h₂ : t₂.IsLinear) :
    (Formula.atom ⟨op, t₁, t₂⟩).IsLinear :=
  (Atom.isLinear_iff ⟨op, t₁, t₂⟩).2 ⟨h₁, h₂⟩

/-- Strict `<` between linear terms belongs to QF_LIA. -/
theorem Formula.isLinear_lt {t₁ t₂ : Term V} (h₁ : t₁.IsLinear) (h₂ : t₂.IsLinear) :
    (Formula.lt t₁ t₂).IsLinear :=
  Formula.isLinear_rel .lt h₁ h₂

/-- `≤` between linear terms belongs to QF_LIA. -/
theorem Formula.isLinear_le {t₁ t₂ : Term V} (h₁ : t₁.IsLinear) (h₂ : t₂.IsLinear) :
    (Formula.le t₁ t₂).IsLinear :=
  Formula.isLinear_rel .le h₁ h₂

/-- `≈` between linear terms belongs to QF_LIA. -/
theorem Formula.isLinear_eq {t₁ t₂ : Term V} (h₁ : t₁.IsLinear) (h₂ : t₂.IsLinear) :
    (Formula.eq t₁ t₂).IsLinear :=
  Formula.isLinear_rel .eq h₁ h₂

/-- `≥` between linear terms belongs to QF_LIA. -/
theorem Formula.isLinear_ge {t₁ t₂ : Term V} (h₁ : t₁.IsLinear) (h₂ : t₂.IsLinear) :
    (Formula.ge t₁ t₂).IsLinear :=
  Formula.isLinear_rel .ge h₁ h₂

/-- Strict `>` between linear terms belongs to QF_LIA. -/
theorem Formula.isLinear_gt {t₁ t₂ : Term V} (h₁ : t₁.IsLinear) (h₂ : t₂.IsLinear) :
    (Formula.gt t₁ t₂).IsLinear :=
  Formula.isLinear_rel .gt h₁ h₂

/-- Disequality `≠` between linear terms belongs to QF_LIA. -/
theorem Formula.isLinear_ne {t₁ t₂ : Term V} (h₁ : t₁.IsLinear) (h₂ : t₂.IsLinear) :
    (Formula.ne t₁ t₂).IsLinear :=
  (Formula.isLinear_eq h₁ h₂).not

/-- Congruence modulo a nonzero integer constant preserves QF_LIA linearity. -/
theorem Formula.isLinear_modEq {m : ℤ} (hm : m ≠ 0) {t₁ t₂ : Term V}
    (h₁ : t₁.IsLinear) (h₂ : t₂.IsLinear) :
    (Formula.modEq m t₁ t₂).IsLinear :=
  Formula.isLinear_rel .eq (h₁.emod_const hm) (h₂.emod_const hm)

/-- A finite conjunction is linear iff all its conjuncts are linear. -/
theorem Formula.isLinear_conj_iff (φs : List (Formula V)) :
    (Formula.conj φs).IsLinear ↔ ∀ φ ∈ φs, φ.IsLinear := by
  induction φs with
  | nil => simp [Formula.conj]
  | cons φ φs ih =>
      simp only [Formula.conj, Formula.isLinear_and_iff, ih, List.mem_cons, forall_eq_or_imp]

/-- Standard integer semantics of a quantifier-free formula under assignment `μ : V → ℤ`. -/
def Formula.eval (μ : V → ℤ) : Formula V → Prop
  | .top => True
  | .bot => False
  | .atom a => a.eval μ
  | .not φ => ¬ φ.eval μ
  | .and φ ψ => φ.eval μ ∧ ψ.eval μ
  | .or φ ψ => φ.eval μ ∨ ψ.eval μ
  | .imp φ ψ => φ.eval μ → ψ.eval μ
  | .iff φ ψ => φ.eval μ ↔ ψ.eval μ

/-- Computable Boolean evaluation of a quantifier-free formula under `μ : V → ℤ`. -/
def Formula.evalB (μ : V → ℤ) : Formula V → Bool
  | .top => true
  | .bot => false
  | .atom a => a.evalB μ
  | .not φ => !(φ.evalB μ)
  | .and φ ψ => φ.evalB μ && ψ.evalB μ
  | .or φ ψ => φ.evalB μ || ψ.evalB μ
  | .imp φ ψ => !(φ.evalB μ) || ψ.evalB μ
  | .iff φ ψ => φ.evalB μ == ψ.evalB μ

@[simp]
theorem Formula.evalB_top (μ : V → ℤ) : (Formula.top : Formula V).evalB μ = true := by rfl

@[simp]
theorem Formula.evalB_bot (μ : V → ℤ) : (Formula.bot : Formula V).evalB μ = false := by rfl

@[simp]
theorem Formula.evalB_atom (μ : V → ℤ) (a : Atom V) :
    (Formula.atom a).evalB μ = a.evalB μ := by rfl

@[simp]
theorem Formula.evalB_not (μ : V → ℤ) (φ : Formula V) :
    (Formula.not φ).evalB μ = !(φ.evalB μ) := by rfl

@[simp]
theorem Formula.evalB_and (μ : V → ℤ) (φ ψ : Formula V) :
    (Formula.and φ ψ).evalB μ = (φ.evalB μ && ψ.evalB μ) := by rfl

@[simp]
theorem Formula.evalB_or (μ : V → ℤ) (φ ψ : Formula V) :
    (Formula.or φ ψ).evalB μ = (φ.evalB μ || ψ.evalB μ) := by rfl

@[simp]
theorem Formula.evalB_imp (μ : V → ℤ) (φ ψ : Formula V) :
    (Formula.imp φ ψ).evalB μ = (!(φ.evalB μ) || ψ.evalB μ) := by rfl

@[simp]
theorem Formula.evalB_iff (μ : V → ℤ) (φ ψ : Formula V) :
    (Formula.iff φ ψ).evalB μ = (φ.evalB μ == ψ.evalB μ) := by rfl

@[simp]
theorem Formula.eval_top (μ : V → ℤ) : (Formula.top : Formula V).eval μ ↔ True := by rfl

@[simp]
theorem Formula.eval_bot (μ : V → ℤ) : (Formula.bot : Formula V).eval μ ↔ False := by rfl

@[simp]
theorem Formula.eval_atom (μ : V → ℤ) (a : Atom V) : (Formula.atom a).eval μ ↔ a.eval μ := by
  rfl

@[simp]
theorem Formula.eval_not (μ : V → ℤ) (φ : Formula V) : (Formula.not φ).eval μ ↔ ¬ φ.eval μ := by
  rfl

@[simp]
theorem Formula.eval_and (μ : V → ℤ) (φ ψ : Formula V) :
    (Formula.and φ ψ).eval μ ↔ φ.eval μ ∧ ψ.eval μ := by rfl

@[simp]
theorem Formula.eval_or (μ : V → ℤ) (φ ψ : Formula V) :
    (Formula.or φ ψ).eval μ ↔ φ.eval μ ∨ ψ.eval μ := by rfl

@[simp]
theorem Formula.eval_imp (μ : V → ℤ) (φ ψ : Formula V) :
    (Formula.imp φ ψ).eval μ ↔ (φ.eval μ → ψ.eval μ) := by rfl

@[simp]
theorem Formula.eval_iff (μ : V → ℤ) (φ ψ : Formula V) :
    (Formula.iff φ ψ).eval μ ↔ (φ.eval μ ↔ ψ.eval μ) := by rfl

@[simp]
theorem Formula.eval_lt (μ : V → ℤ) (t₁ t₂ : Term V) :
    (Formula.lt t₁ t₂).eval μ ↔ t₁.eval μ < t₂.eval μ := by rfl

@[simp]
theorem Formula.eval_le (μ : V → ℤ) (t₁ t₂ : Term V) :
    (Formula.le t₁ t₂).eval μ ↔ t₁.eval μ ≤ t₂.eval μ := by rfl

@[simp]
theorem Formula.eval_eq (μ : V → ℤ) (t₁ t₂ : Term V) :
    (Formula.eq t₁ t₂).eval μ ↔ t₁.eval μ = t₂.eval μ := by rfl

@[simp]
theorem Formula.eval_ge (μ : V → ℤ) (t₁ t₂ : Term V) :
    (Formula.ge t₁ t₂).eval μ ↔ t₁.eval μ ≥ t₂.eval μ := by rfl

@[simp]
theorem Formula.eval_gt (μ : V → ℤ) (t₁ t₂ : Term V) :
    (Formula.gt t₁ t₂).eval μ ↔ t₁.eval μ > t₂.eval μ := by rfl

@[simp]
theorem Formula.eval_ne (μ : V → ℤ) (t₁ t₂ : Term V) :
    (Formula.ne t₁ t₂).eval μ ↔ t₁.eval μ ≠ t₂.eval μ := by rfl

@[simp]
theorem Formula.eval_modEq (μ : V → ℤ) (m : ℤ) (t₁ t₂ : Term V) :
    (Formula.modEq m t₁ t₂).eval μ ↔ t₁.eval μ % m = t₂.eval μ % m := by rfl

@[simp]
theorem Formula.eval_ofLiteral (μ : V → ℤ) (ℓ : Literal V) :
    (Formula.ofLiteral ℓ).eval μ ↔ ℓ.eval μ := by
  cases ℓ <;> rfl

theorem Formula.eval_conj_iff (μ : V → ℤ) (φs : List (Formula V)) :
    (Formula.conj φs).eval μ ↔ ∀ φ ∈ φs, φ.eval μ := by
  induction φs with
  | nil => simp [Formula.conj]
  | cons φ φs ih =>
      simp only [Formula.conj, Formula.eval_and, ih, List.mem_cons, forall_eq_or_imp]

/-- Agreement between computable Boolean evaluation and propositional semantics. -/
theorem Formula.evalB_eq_true_iff (μ : V → ℤ) (φ : Formula V) :
    φ.evalB μ = true ↔ φ.eval μ := by
  induction φ with
  | top => simp [Formula.evalB]
  | bot => simp [Formula.evalB]
  | atom a => exact Atom.evalB_eq_true_iff μ a
  | not φ ih =>
      simp only [Formula.evalB, Formula.eval_not, ← ih]
      cases φ.evalB μ <;> simp
  | and φ ψ ih₁ ih₂ =>
      simp only [Formula.evalB, Formula.eval_and, Bool.and_eq_true, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ =>
      simp only [Formula.evalB, Formula.eval_or, Bool.or_eq_true, ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ =>
      simp only [Formula.evalB, Formula.eval_imp, ← ih₁, ← ih₂]
      cases φ.evalB μ <;> cases ψ.evalB μ <;> simp
  | iff φ ψ ih₁ ih₂ =>
      simp only [Formula.evalB, Formula.eval_iff, ← ih₁, ← ih₂]
      cases φ.evalB μ <;> cases ψ.evalB μ <;> simp

/-- Characterization of `evalB = false` as logical falsity. -/
theorem Formula.evalB_eq_false_iff (μ : V → ℤ) (φ : Formula V) :
    φ.evalB μ = false ↔ ¬ φ.eval μ := by
  rw [← Formula.evalB_eq_true_iff μ φ]
  cases φ.evalB μ <;> simp

instance instDecidableFormulaEval (μ : V → ℤ) (φ : Formula V) : Decidable (φ.eval μ) :=
  decidable_of_iff (φ.evalB μ = true) (Formula.evalB_eq_true_iff μ φ)

/-- A formula is satisfiable if some integer assignment satisfies it. -/
def Formula.Satisfiable (φ : Formula V) : Prop :=
  ∃ μ : V → ℤ, φ.eval μ

/-- A formula is valid if every integer assignment satisfies it. -/
def Formula.Valid (φ : Formula V) : Prop :=
  ∀ μ : V → ℤ, φ.eval μ

/-- Characterization of formula satisfiability. -/
theorem Formula.satisfiable_iff (φ : Formula V) :
    φ.Satisfiable ↔ ∃ μ : V → ℤ, φ.eval μ := by rfl

/-- Characterization of formula validity. -/
theorem Formula.valid_iff (φ : Formula V) :
    φ.Valid ↔ ∀ μ : V → ℤ, φ.eval μ := by rfl

/-- Simultaneous substitution on formulas. -/
def Formula.subst (σ : V → Term W) : Formula V → Formula W
  | .top => .top
  | .bot => .bot
  | .atom a => .atom (a.subst σ)
  | .not φ => .not (φ.subst σ)
  | .and φ ψ => .and (φ.subst σ) (ψ.subst σ)
  | .or φ ψ => .or (φ.subst σ) (ψ.subst σ)
  | .imp φ ψ => .imp (φ.subst σ) (ψ.subst σ)
  | .iff φ ψ => .iff (φ.subst σ) (ψ.subst σ)

/-- Variable renaming on formulas. -/
def Formula.rename (f : V → W) (φ : Formula V) : Formula W :=
  φ.subst (fun x ↦ .var (f x))

/-- Soundness of simultaneous substitution on formulas. -/
theorem Formula.eval_subst (μ : W → ℤ) (σ : V → Term W) (φ : Formula V) :
    (φ.subst σ).eval μ ↔ φ.eval (fun x ↦ (σ x).eval μ) := by
  induction φ with
  | top => rfl
  | bot => rfl
  | atom a => exact Atom.eval_subst μ σ a
  | not φ ih => exact not_congr ih
  | and φ ψ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | or φ ψ ih₁ ih₂ => exact or_congr ih₁ ih₂
  | imp φ ψ ih₁ ih₂ => exact imp_congr ih₁ ih₂
  | iff φ ψ ih₁ ih₂ => exact iff_congr ih₁ ih₂

/-- Soundness of variable renaming on formulas. -/
theorem Formula.eval_rename (μ : W → ℤ) (f : V → W) (φ : Formula V) :
    (φ.rename f).eval μ ↔ φ.eval (μ ∘ f) := by
  simpa [Formula.rename, Function.comp_def] using Formula.eval_subst μ (fun x ↦ .var (f x)) φ

/-- Identity substitution leaves every formula unchanged. -/
theorem Formula.subst_id (φ : Formula V) : φ.subst Term.var = φ := by
  induction φ with
  | top => rfl
  | bot => rfl
  | atom a =>
      simp only [Formula.subst, Atom.subst, Term.subst_id]
  | not φ ih => simp [Formula.subst, ih]
  | and φ ψ ih₁ ih₂ => simp [Formula.subst, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [Formula.subst, ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ => simp [Formula.subst, ih₁, ih₂]
  | iff φ ψ ih₁ ih₂ => simp [Formula.subst, ih₁, ih₂]

/-- Finite set of variables occurring in a formula. -/
def Formula.vars [DecidableEq V] : Formula V → Finset V
  | .top => ∅
  | .bot => ∅
  | .atom a => a.vars
  | .not φ => φ.vars
  | .and φ ψ => φ.vars ∪ ψ.vars
  | .or φ ψ => φ.vars ∪ ψ.vars
  | .imp φ ψ => φ.vars ∪ ψ.vars
  | .iff φ ψ => φ.vars ∪ ψ.vars

@[simp]
theorem Formula.vars_top [DecidableEq V] : (Formula.top : Formula V).vars = ∅ := by rfl

@[simp]
theorem Formula.vars_bot [DecidableEq V] : (Formula.bot : Formula V).vars = ∅ := by rfl

@[simp]
theorem Formula.vars_atom [DecidableEq V] (a : Atom V) : (Formula.atom a).vars = a.vars := by rfl

@[simp]
theorem Formula.vars_not [DecidableEq V] (φ : Formula V) : (Formula.not φ).vars = φ.vars := by rfl

@[simp]
theorem Formula.vars_and [DecidableEq V] (φ ψ : Formula V) :
    (Formula.and φ ψ).vars = φ.vars ∪ ψ.vars := by rfl

@[simp]
theorem Formula.vars_or [DecidableEq V] (φ ψ : Formula V) :
    (Formula.or φ ψ).vars = φ.vars ∪ ψ.vars := by rfl

@[simp]
theorem Formula.vars_imp [DecidableEq V] (φ ψ : Formula V) :
    (Formula.imp φ ψ).vars = φ.vars ∪ ψ.vars := by rfl

@[simp]
theorem Formula.vars_iff [DecidableEq V] (φ ψ : Formula V) :
    (Formula.iff φ ψ).vars = φ.vars ∪ ψ.vars := by rfl

@[simp]
theorem Formula.vars_le [DecidableEq V] (t₁ t₂ : Term V) :
    (Formula.le t₁ t₂).vars = t₁.vars ∪ t₂.vars := by rfl

@[simp]
theorem Formula.vars_ge [DecidableEq V] (t₁ t₂ : Term V) :
    (Formula.ge t₁ t₂).vars = t₁.vars ∪ t₂.vars := by rfl

/-- Coincidence lemma for formulas: truth depends only on occurring variables. -/
theorem Formula.eval_iff_of_eq_on_vars [DecidableEq V] {μ₁ μ₂ : V → ℤ} {φ : Formula V}
    (h : ∀ x ∈ φ.vars, μ₁ x = μ₂ x) : φ.eval μ₁ ↔ φ.eval μ₂ := by
  induction φ with
  | top => rfl
  | bot => rfl
  | atom a => exact Atom.eval_iff_of_eq_on_vars h
  | not φ ih => exact not_congr (ih h)
  | and φ ψ ih₁ ih₂ =>
      exact and_congr (ih₁ (fun x hx ↦ h x (Finset.mem_union_left _ hx)))
        (ih₂ (fun x hx ↦ h x (Finset.mem_union_right _ hx)))
  | or φ ψ ih₁ ih₂ =>
      exact or_congr (ih₁ (fun x hx ↦ h x (Finset.mem_union_left _ hx)))
        (ih₂ (fun x hx ↦ h x (Finset.mem_union_right _ hx)))
  | imp φ ψ ih₁ ih₂ =>
      exact imp_congr (ih₁ (fun x hx ↦ h x (Finset.mem_union_left _ hx)))
        (ih₂ (fun x hx ↦ h x (Finset.mem_union_right _ hx)))
  | iff φ ψ ih₁ ih₂ =>
      exact iff_congr (ih₁ (fun x hx ↦ h x (Finset.mem_union_left _ hx)))
        (ih₂ (fun x hx ↦ h x (Finset.mem_union_right _ hx)))

end Formulas

section Monomials

variable {V : Type*}

/-- A monomial `x₁^{k₁} ⋯ xₙ^{kₙ}` over variable type `V` with nonnegative integer exponents,
matching Section 2 of `arXiv:2608.04835`. -/
@[ext]
structure Monomial (V : Type*) where
  /-- List of `(variable, exponent)` factors. -/
  factors : List (V × ℕ)
  deriving DecidableEq

/-- Evaluate a monomial under an integer assignment `μ : V → ℤ`. -/
def Monomial.eval (μ : V → ℤ) (m : Monomial V) : ℤ :=
  (m.factors.map (fun p ↦ μ p.1 ^ p.2)).prod

/-- Total degree `∑ᵢ kᵢ` of a monomial. -/
def Monomial.totalDegree (m : Monomial V) : ℕ :=
  (m.factors.map Prod.snd).sum

/-- Convert a monomial into a syntactic QF_NIA term. -/
def Monomial.toTerm (m : Monomial V) : Term V :=
  m.factors.foldr (fun p acc ↦ .mul ((Term.var p.1).pow p.2) acc) (.const 1)

@[simp]
theorem Monomial.eval_nil (μ : V → ℤ) : (⟨[]⟩ : Monomial V).eval μ = 1 := by rfl

@[simp]
theorem Monomial.eval_cons (μ : V → ℤ) (p : V × ℕ) (fs : List (V × ℕ)) :
    (⟨p :: fs⟩ : Monomial V).eval μ = μ p.1 ^ p.2 * (⟨fs⟩ : Monomial V).eval μ := by rfl

/-- Monomial evaluation agrees with syntactic term evaluation of `Monomial.toTerm`. -/
theorem Monomial.eval_toTerm (μ : V → ℤ) (m : Monomial V) :
    m.toTerm.eval μ = m.eval μ := by
  rcases m with ⟨fs⟩
  induction fs with
  | nil => rfl
  | cons p fs ih =>
      simp only [Monomial.toTerm, List.foldr_cons, Term.eval_mul, Term.eval_pow, Term.eval_var]
      simpa [Monomial.toTerm, Monomial.eval] using congrArg (μ p.1 ^ p.2 * ·) ih

end Monomials

end Papers.arxiv_2608_04835

end
