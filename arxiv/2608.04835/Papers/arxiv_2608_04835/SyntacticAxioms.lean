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

public import Papers.arxiv_2608_04835.Purification
public import Papers.arxiv_2608_04835.SecantAxioms

import Mathlib.Tactic.Linarith

/-!
# Syntactic QF_LIA Linearization Axiom Schemas

This module encodes every linearization axiom family from Section 4
and Section 3 (lazy congruence and sign-aware power monotonicity) of Dančo, Chvalovský, and
Janota, *Revisiting Incremental Linearization for Nonlinear Integer Arithmetic*
(`arXiv:2608.04835`) as explicit QF_LIA formulas over `ExtVar V`, and proves syntactic
linearity, NIA validity, and strict spurious-model exclusion.

## Main definitions

* `secantCondFormula`: syntactic QF_LIA encoding of Table `\ref{tab:secant-conds}`.
* `powSignAxiom`, `powEqAxiom`, `powGapAxiom`, `powLinLBAxiom`, `powLinUBAxiom`, `powModAxiom`,
  `powAxioms`: Table `\ref{tab:pow-axioms}` axioms for `\llbracket x^k \rrbracket`.
* `mulPowSignAxiom`, `mulPowEqZeroLeftAxiom`, `mulPowEqZeroRightAxiom`,
  `mulPowEqLeftPureAxiom`, `mulPowEqRightPureAxiom`, `mulPowEqPointAxiom`, `mulPowModAxiom`,
  `mulPowLinLBAxiom`, `mulPowLinUBAxiom`, `mulTangentAxioms`, `mulPowAxioms`:
  Tables `\ref{tab:mul-axioms}`–`\ref{tab:mul-tangent-axioms}` axioms for
  `\llbracket x^k y^l \rrbracket`.
* `divAxioms`, `modAxioms`: Subsection 4.3 *Fix-divisor* and *Large-divisor* axioms.
* `congruenceAxioms`: Section 3 lazy congruence and sign-aware monotonicity axioms.
* `allAxiomsForPure`, `violatedAxiomsForPure`: per-pure axiom instantiation and model filtering.

## Main results

* `violatedAxiomsForPure_isLinear`: every generated axiom belongs syntactically to QF_LIA.
* `violatedAxiomsForPure_niaValid`: every generated axiom is valid under NIA semantics.
* `violatedAxiomsForPure_nonempty_and_refutes`: every spurious model violating a well-formed
  pure (with nonzero divisor for `div`/`mod`) is strictly refuted by at least one generated axiom.
-/

public section

namespace Papers.arxiv_2608_04835

section SyntacticAxioms

variable {V : Type*}

/-! ### Syntactic QF_LIA Secant Condition Formula (Table `\ref{tab:secant-conds}`) -/

/-- Syntactic QF_LIA formula encoding the secant domain condition `C(x^k, v^k, dir)` of
Table `\ref{tab:secant-conds}`. -/
def secantCondFormula (dir : SecantDir) (x : V) (k : ℕ) (v : ℤ) : Formula (ExtVar V) :=
  match dir with
  | .down =>
      if 0 ≤ v then
        Formula.ge (origVar x) (.const v)
      else if Even k then
        Formula.le (origVar x) (.const v)
      else
        Formula.and (Formula.ge (origVar x) (.const v)) (Formula.le (origVar x) (.const 0))
  | .up =>
      if 0 ≤ v then
        Formula.and (Formula.ge (origVar x) (.const 0)) (Formula.le (origVar x) (.const v))
      else if Even k then
        Formula.and (Formula.ge (origVar x) (.const v)) (Formula.le (origVar x) (.const 0))
      else
        Formula.le (origVar x) (.const v)

/-- `secantCondFormula` belongs to QF_LIA. -/
theorem secantCondFormula_isLinear (dir : SecantDir) (x : V) (k : ℕ) (v : ℤ) :
    (secantCondFormula dir x k v).IsLinear := by
  cases dir with
  | down =>
      dsimp only [secantCondFormula]
      split_ifs
      · exact Formula.isLinear_ge (origVar_isLinear x) (Term.isLinear_const v)
      · exact Formula.isLinear_le (origVar_isLinear x) (Term.isLinear_const v)
      · exact (Formula.isLinear_ge (origVar_isLinear x) (Term.isLinear_const v)).and
          (Formula.isLinear_le (origVar_isLinear x) (Term.isLinear_const 0))
  | up =>
      dsimp only [secantCondFormula]
      split_ifs
      · exact (Formula.isLinear_ge (origVar_isLinear x) (Term.isLinear_const 0)).and
          (Formula.isLinear_le (origVar_isLinear x) (Term.isLinear_const v))
      · exact (Formula.isLinear_ge (origVar_isLinear x) (Term.isLinear_const v)).and
          (Formula.isLinear_le (origVar_isLinear x) (Term.isLinear_const 0))
      · exact Formula.isLinear_le (origVar_isLinear x) (Term.isLinear_const v)

/-- Semantics of `secantCondFormula` matches `secantCond`. -/
theorem secantCondFormula_eval (dir : SecantDir) (x : V) (k : ℕ) (v : ℤ)
    (μ : ExtVar V → ℤ) :
    (secantCondFormula dir x k v).eval μ ↔ secantCond dir k v (μ (.inl x)) := by
  cases dir with
  | down =>
      rw [secantCond_down_iff]
      dsimp only [secantCondFormula]
      split_ifs <;> simp
  | up =>
      rw [secantCond_up_iff]
      dsimp only [secantCondFormula]
      split_ifs <;> simp

/-! ### Subsection 4.1: Syntactic Axioms for `\llbracket x ^ k \rrbracket` -/

/-- Syntactic *Sign* axiom for `\llbracket x ^ k \rrbracket` (Table `\ref{tab:pow-axioms}`). -/
def powSignAxiom (x : V) (k : ℕ) : Formula (ExtVar V) :=
  if Even k then
    Formula.ge (pureVar (.pow x k)) (.const 0)
  else
    Formula.iff (Formula.gt (origVar x) (.const 0)) (Formula.gt (pureVar (.pow x k)) (.const 0))

/-- Syntactic *Eq-zero* / *Eq* axiom for `\llbracket x ^ k \rrbracket` at `v`
(Table `\ref{tab:pow-axioms}`). -/
def powEqAxiom (x : V) (k : ℕ) (v : ℤ) : Formula (ExtVar V) :=
  if v = 0 then
    Formula.iff (Formula.eq (pureVar (.pow x k)) (.const 0)) (Formula.eq (origVar x) (.const 0))
  else if Even k then
    Formula.iff (Formula.eq (pureVar (.pow x k)) (.const (v ^ k)))
      (Formula.or (Formula.eq (origVar x) (.const v)) (Formula.eq (origVar x) (.const (-v))))
  else
    Formula.iff (Formula.eq (pureVar (.pow x k)) (.const (v ^ k)))
      (Formula.eq (origVar x) (.const v))

/-- Syntactic *Gap* axiom for `\llbracket x ^ k \rrbracket` at `v`
(Table `\ref{tab:pow-axioms}`). -/
def powGapAxiom (x : V) (k : ℕ) (v : ℤ) : Formula (ExtVar V) :=
  if Even k then
    Formula.or (Formula.le (pureVar (.pow x k)) (.const (v ^ k)))
      (Formula.ge (pureVar (.pow x k)) (.const ((|v| + 1) ^ k)))
  else
    Formula.or (Formula.le (pureVar (.pow x k)) (.const (v ^ k)))
      (Formula.ge (pureVar (.pow x k)) (.const ((v + 1) ^ k)))

/-- Syntactic *Lin. LB* axiom for `\llbracket x ^ k \rrbracket` at `v`
(Table `\ref{tab:pow-axioms}`). -/
def powLinLBAxiom (x : V) (k : ℕ) (v : ℤ) : Formula (ExtVar V) :=
  Formula.imp (secantCondFormula .down x k v)
    (Formula.ge (pureVar (.pow x k)) ((origVar x).scale (v ^ (k - 1))))

/-- Semantic evaluation of `powLinLBAxiom`. -/
theorem powLinLBAxiom_eval (x : V) (k : ℕ) (v : ℤ) (μ : ExtVar V → ℤ) :
    (powLinLBAxiom x k v).eval μ ↔
      (secantCond .down k v (μ (.inl x)) → μ (.inr (.pow x k)) ≥ v ^ (k - 1) * μ (.inl x)) := by
  simp only [powLinLBAxiom, Formula.eval_imp, secantCondFormula_eval, Formula.eval_ge,
    pureVar_eval, Term.eval_scale, origVar_eval]

/-- `powLinLBAxiom` is never equal to `Formula.top`. -/
theorem powLinLBAxiom_ne_top (x : V) (k : ℕ) (v : ℤ) :
    powLinLBAxiom x k v ≠ .top := by
  simp [powLinLBAxiom]

/-- Syntactic *Lin. UB* axiom for `\llbracket x ^ k \rrbracket` at `v`
(Table `\ref{tab:pow-axioms}`). -/
def powLinUBAxiom (x : V) (k : ℕ) (v : ℤ) : Formula (ExtVar V) :=
  Formula.imp (secantCondFormula .up x k v)
    (Formula.le (pureVar (.pow x k)) ((origVar x).scale (v ^ (k - 1))))

/-- Syntactic *Mod* axiom for `\llbracket x ^ k \rrbracket` at `v` modulo `m`
(Table `\ref{tab:pow-axioms}` and line 371 converse for `m = 2`). -/
def powModAxiom (x : V) (k : ℕ) (v m : ℤ) : Formula (ExtVar V) :=
  if m = 2 then
    Formula.iff (Formula.modEq 2 (origVar x) (.const v))
      (Formula.modEq 2 (pureVar (.pow x k)) (.const (v ^ k)))
  else
    Formula.imp (Formula.modEq m (origVar x) (.const v))
      (Formula.modEq m (pureVar (.pow x k)) (.const (v ^ k)))

/-- Complete list of Table `\ref{tab:pow-axioms}` axioms for `\llbracket x ^ k \rrbracket`
at model value `v` (with default modulus `m = 2`). -/
def powAxioms (x : V) (k : ℕ) (v : ℤ) (m : ℤ := 2) : List (Formula (ExtVar V)) :=
  [ powSignAxiom x k,
    powEqAxiom x k v,
    powLinLBAxiom x k v,
    powLinUBAxiom x k v ] ++
  (if v ≠ 0 then [powGapAxiom x k v] else []) ++
  (if v ≠ 0 ∧ m ≠ 0 then [powModAxiom x k v m] else [])

/-- Every axiom in `powAxioms` belongs syntactically to QF_LIA. -/
theorem powAxioms_isLinear (x : V) (k : ℕ) (v m : ℤ) :
    ∀ ψ ∈ powAxioms x k v m, ψ.IsLinear := by
  intro ψ hψ
  have hSign : (powSignAxiom x k).IsLinear := by
    dsimp only [powSignAxiom]
    split_ifs
    · exact Formula.isLinear_ge (pureVar_isLinear _) (Term.isLinear_const _)
    · exact (Formula.isLinear_gt (origVar_isLinear _) (Term.isLinear_const _)).iff
        (Formula.isLinear_gt (pureVar_isLinear _) (Term.isLinear_const _))
  have hEq : (powEqAxiom x k v).IsLinear := by
    dsimp only [powEqAxiom]
    split_ifs
    · exact (Formula.isLinear_eq (pureVar_isLinear _) (Term.isLinear_const _)).iff
        (Formula.isLinear_eq (origVar_isLinear _) (Term.isLinear_const _))
    · exact (Formula.isLinear_eq (pureVar_isLinear _) (Term.isLinear_const _)).iff
        ((Formula.isLinear_eq (origVar_isLinear _) (Term.isLinear_const _)).or
          (Formula.isLinear_eq (origVar_isLinear _) (Term.isLinear_const _)))
    · exact (Formula.isLinear_eq (pureVar_isLinear _) (Term.isLinear_const _)).iff
        (Formula.isLinear_eq (origVar_isLinear _) (Term.isLinear_const _))
  have hLB : (powLinLBAxiom x k v).IsLinear :=
    (secantCondFormula_isLinear .down x k v).imp
      (Formula.isLinear_ge (pureVar_isLinear _) ((origVar_isLinear x).scale _))
  have hUB : (powLinUBAxiom x k v).IsLinear :=
    (secantCondFormula_isLinear .up x k v).imp
      (Formula.isLinear_le (pureVar_isLinear _) ((origVar_isLinear x).scale _))
  have hGap : (powGapAxiom x k v).IsLinear := by
    dsimp only [powGapAxiom]
    split_ifs <;> exact (Formula.isLinear_le (pureVar_isLinear _) (Term.isLinear_const _)).or
      (Formula.isLinear_ge (pureVar_isLinear _) (Term.isLinear_const _))
  have hMod : m ≠ 0 → (powModAxiom x k v m).IsLinear := by
    intro hm
    dsimp only [powModAxiom]
    split_ifs
    · exact (Formula.isLinear_modEq (by omega) (origVar_isLinear x) (Term.isLinear_const _)).iff
        (Formula.isLinear_modEq (by omega) (pureVar_isLinear _) (Term.isLinear_const _))
    · exact (Formula.isLinear_modEq hm (origVar_isLinear x) (Term.isLinear_const _)).imp
        (Formula.isLinear_modEq hm (pureVar_isLinear _) (Term.isLinear_const _))
  simp only [powAxioms, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hψ
  rcases hψ with ((rfl | rfl | rfl | rfl) | hgap) | hmod
  · exact hSign
  · exact hEq
  · exact hLB
  · exact hUB
  · by_cases hv : v ≠ 0
    · rw [ite_eq_left hv] at hgap
      simp only [List.mem_singleton] at hgap
      rwa [hgap]
    · rw [ite_eq_right hv] at hgap
      simp at hgap
  · by_cases hvm : v ≠ 0 ∧ m ≠ 0
    · rw [ite_eq_left hvm] at hmod
      simp only [List.mem_singleton] at hmod
      rw [hmod]
      exact hMod hvm.2
    · rw [ite_eq_right hvm] at hmod
      simp at hmod

/-- Every axiom in `powAxioms` is NIA-valid whenever `1 ≤ k`. -/
theorem powAxioms_niaValid {x : V} {k : ℕ} (hk : 1 ≤ k) (v m : ℤ) :
    ∀ ψ ∈ powAxioms x k v m, ψ.NIAValid := by
  intro ψ hψ
  rw [Formula.niaValid_iff]
  intro μ
  have hSign : (powSignAxiom x k).eval (niaLift μ) := by
    dsimp only [powSignAxiom]
    split_ifs with heven
    · simp only [Formula.eval_ge, pureVar_eval, niaLift_inr, PureKey.eval_pow, Term.eval_const]
      exact pow_nonneg_of_even heven (μ x)
    · simp only [Formula.eval_iff, Formula.eval_gt, origVar_eval, pureVar_eval, niaLift_inl,
        niaLift_inr, PureKey.eval_pow, Term.eval_const]
      exact pow_pos_iff_of_odd (Nat.not_even_iff_odd.1 heven) (μ x)
  have hEq : (powEqAxiom x k v).eval (niaLift μ) := by
    dsimp only [powEqAxiom]
    split_ifs with hv0 heven
    · simp only [Formula.eval_iff, Formula.eval_eq, pureVar_eval, origVar_eval, niaLift_inr,
        niaLift_inl, PureKey.eval_pow, Term.eval_const]
      exact pow_eq_zero_iff_eq_zero hk (μ x)
    · simp only [Formula.eval_iff, Formula.eval_eq, Formula.eval_or, pureVar_eval, origVar_eval,
        niaLift_inr, niaLift_inl, PureKey.eval_pow, Term.eval_const]
      exact pow_eq_pow_iff_of_even hk heven (μ x) v
    · simp only [Formula.eval_iff, Formula.eval_eq, pureVar_eval, origVar_eval, niaLift_inr,
        niaLift_inl, PureKey.eval_pow, Term.eval_const]
      exact pow_eq_pow_iff_of_odd (Nat.not_even_iff_odd.1 heven) (μ x) v
  have hLB : (powLinLBAxiom x k v).eval (niaLift μ) := by
    simp only [powLinLBAxiom, Formula.eval_imp, secantCondFormula_eval, Formula.eval_ge,
      pureVar_eval, niaLift_inr, PureKey.eval_pow, Term.eval_scale, origVar_eval, niaLift_inl]
    intro hc
    exact (secantCond_down_chain hk hc).2
  have hUB : (powLinUBAxiom x k v).eval (niaLift μ) := by
    simp only [powLinUBAxiom, Formula.eval_imp, secantCondFormula_eval, Formula.eval_le,
      pureVar_eval, niaLift_inr, PureKey.eval_pow, Term.eval_scale, origVar_eval, niaLift_inl]
    intro hc
    exact (secantCond_up_chain hk hc).1
  have hGap : (powGapAxiom x k v).eval (niaLift μ) := by
    dsimp only [powGapAxiom]
    split_ifs with heven
    · simp only [Formula.eval_or, Formula.eval_le, Formula.eval_ge, pureVar_eval, niaLift_inr,
        PureKey.eval_pow, Term.eval_const]
      exact pow_gap_of_even heven (μ x) v
    · simp only [Formula.eval_or, Formula.eval_le, Formula.eval_ge, pureVar_eval, niaLift_inr,
        PureKey.eval_pow, Term.eval_const]
      exact pow_gap_of_odd (Nat.not_even_iff_odd.1 heven) (μ x) v
  have hMod : (powModAxiom x k v m).eval (niaLift μ) := by
    dsimp only [powModAxiom]
    split_ifs
    · simp only [Formula.eval_iff, Formula.eval_modEq, origVar_eval, pureVar_eval,
        niaLift_inl, niaLift_inr, PureKey.eval_pow, Term.eval_const]
      exact (pow_modEq_two_iff hk (μ x) v).symm
    · simp only [Formula.eval_imp, Formula.eval_modEq, origVar_eval, pureVar_eval,
        niaLift_inl, niaLift_inr, PureKey.eval_pow, Term.eval_const]
      exact pow_modEq_of_modEq
  simp only [powAxioms, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hψ
  rcases hψ with ((rfl | rfl | rfl | rfl) | hgap) | hmod
  · exact hSign
  · exact hEq
  · exact hLB
  · exact hUB
  · by_cases hv : v ≠ 0
    · rw [ite_eq_left hv] at hgap
      simp only [List.mem_singleton] at hgap
      rwa [hgap]
    · rw [ite_eq_right hv] at hgap
      simp at hgap
  · by_cases hvm : v ≠ 0 ∧ m ≠ 0
    · rw [ite_eq_left hvm] at hmod
      simp only [List.mem_singleton] at hmod
      rwa [hmod]
    · rw [ite_eq_right hvm] at hmod
      simp at hmod

/-- The *Eq-zero* / *Eq* axiom strictly excludes any spurious model where `μ(x) = v` and
`μ(\llbracket x^k \rrbracket) ≠ v^k`. -/
theorem powEqAxiom_refutes_spurious {x : V} {k : ℕ} {v : ℤ} {μ : ExtVar V → ℤ}
    (hk : 1 ≤ k) (hxv : μ (.inl x) = v) (hne : μ (.inr (.pow x k)) ≠ v ^ k) :
    ¬ (powEqAxiom x k v).eval μ := by
  dsimp only [powEqAxiom]
  split_ifs with hv0 heven
  · subst hv0
    simp only [Formula.eval_iff, Formula.eval_eq, pureVar_eval, origVar_eval, Term.eval_const]
    intro hiff
    rw [zero_pow (by omega)] at hne
    exact hne (hiff.2 hxv)
  · simp only [Formula.eval_iff, Formula.eval_eq, Formula.eval_or, pureVar_eval, origVar_eval,
      Term.eval_const]
    intro hiff
    exact hne (hiff.2 (Or.inl hxv))
  · simp only [Formula.eval_iff, Formula.eval_eq, pureVar_eval, origVar_eval, Term.eval_const]
    intro hiff
    exact hne (hiff.2 hxv)

/-! ### Subsection 4.2: Syntactic Axioms for `\llbracket x ^ k y ^ l \rrbracket` -/

/-- Syntactic *Sign* axiom for `\llbracket x^k y^l \rrbracket` (Table `\ref{tab:mul-axioms}`). -/
def mulPowSignAxiom (x y : V) (k l : ℕ) : Formula (ExtVar V) :=
  if Even k then
    if Even l then
      Formula.ge (pureVar (.mulPow x y k l)) (.const 0)
    else
      Formula.iff
        (Formula.and (Formula.ne (origVar x) (.const 0)) (Formula.gt (origVar y) (.const 0)))
        (Formula.gt (pureVar (.mulPow x y k l)) (.const 0))
  else
    if Even l then
      Formula.iff
        (Formula.and (Formula.gt (origVar x) (.const 0)) (Formula.ne (origVar y) (.const 0)))
        (Formula.gt (pureVar (.mulPow x y k l)) (.const 0))
    else
      Formula.iff
        (Formula.or
          (Formula.and (Formula.gt (origVar x) (.const 0)) (Formula.gt (origVar y) (.const 0)))
          (Formula.and (Formula.lt (origVar x) (.const 0)) (Formula.lt (origVar y) (.const 0))))
        (Formula.gt (pureVar (.mulPow x y k l)) (.const 0))

/-- Syntactic *Eq-zero* axiom for `x = 0` (Table `\ref{tab:mul-axioms}`). -/
def mulPowEqZeroLeftAxiom (x y : V) (k l : ℕ) : Formula (ExtVar V) :=
  Formula.imp (Formula.eq (origVar x) (.const 0))
    (Formula.eq (pureVar (.mulPow x y k l)) (.const 0))

/-- Syntactic *Eq-zero* axiom for `y = 0` (Table `\ref{tab:mul-axioms}`). -/
def mulPowEqZeroRightAxiom (x y : V) (k l : ℕ) : Formula (ExtVar V) :=
  Formula.imp (Formula.eq (origVar y) (.const 0))
    (Formula.eq (pureVar (.mulPow x y k l)) (.const 0))

/-- Syntactic *Eq* axiom fixing `x = v` and reusing `\llbracket y ^ l \rrbracket`
(or `y` when `l = 1`, Table `\ref{tab:mul-axioms}`). -/
def mulPowEqLeftPureAxiom (x y : V) (k l : ℕ) (v : ℤ) : Formula (ExtVar V) :=
  let yTerm : Term (ExtVar V) := if l = 1 then origVar y else pureVar (.pow y l)
  Formula.imp (Formula.eq (origVar x) (.const v))
    (Formula.eq (pureVar (.mulPow x y k l)) (yTerm.scale (v ^ k)))

/-- Syntactic *Eq* axiom fixing `y = w` and reusing `\llbracket x ^ k \rrbracket`
(or `x` when `k = 1`, Table `\ref{tab:mul-axioms}`). -/
def mulPowEqRightPureAxiom (x y : V) (k l : ℕ) (w : ℤ) : Formula (ExtVar V) :=
  let xTerm : Term (ExtVar V) := if k = 1 then origVar x else pureVar (.pow x k)
  Formula.imp (Formula.eq (origVar y) (.const w))
    (Formula.eq (pureVar (.mulPow x y k l)) (xTerm.scale (w ^ l)))

/-- Syntactic pointwise *Eq* axiom `x = v ∧ y = w → \llbracket x^k y^l \rrbracket = v^k w^l`
(Table `\ref{tab:mul-axioms}`). -/
def mulPowEqPointAxiom (x y : V) (k l : ℕ) (v w : ℤ) : Formula (ExtVar V) :=
  Formula.imp
    (Formula.and (Formula.eq (origVar x) (.const v)) (Formula.eq (origVar y) (.const w)))
    (Formula.eq (pureVar (.mulPow x y k l)) (.const (v ^ k * w ^ l)))

/-- Syntactic *Mod* axiom for `\llbracket x^k y^l \rrbracket` (Table `\ref{tab:mul-axioms}`). -/
def mulPowModAxiom (x y : V) (k l : ℕ) (v w m : ℤ) : Formula (ExtVar V) :=
  Formula.imp
    (Formula.and (Formula.modEq m (origVar x) (.const v))
      (Formula.modEq m (origVar y) (.const w)))
    (Formula.modEq m (pureVar (.mulPow x y k l)) (.const (v ^ k * w ^ l)))

/-- Syntactic *Lin. LB* axiom for `\llbracket x^k y^l \rrbracket` (Table `\ref{tab:mul-axioms-lb}`),
linearizing `x` while keeping `y` constant at `w`. -/
def mulPowLinLBAxiom (x y : V) (k l : ℕ) (v w : ℤ) : Formula (ExtVar V) :=
  let dirX : SecantDir := if 0 < w ^ l then .down else .up
  let dirY : SecantDir := if 0 < v ^ k then .down else .up
  Formula.imp
    (Formula.and (secantCondFormula dirX x k v) (secantCondFormula dirY y l w))
    (Formula.ge (pureVar (.mulPow x y k l)) ((origVar x).scale (v ^ (k - 1) * w ^ l)))

/-- Syntactic *Lin. UB* axiom for `\llbracket x^k y^l \rrbracket` (Table `\ref{tab:mul-axioms-ub}`),
linearizing `x` while keeping `y` constant at `w`. -/
def mulPowLinUBAxiom (x y : V) (k l : ℕ) (v w : ℤ) : Formula (ExtVar V) :=
  let dirX : SecantDir := if 0 < w ^ l then .up else .down
  let dirY : SecantDir := if 0 < v ^ k then .up else .down
  Formula.imp
    (Formula.and (secantCondFormula dirX x k v) (secantCondFormula dirY y l w))
    (Formula.le (pureVar (.mulPow x y k l)) ((origVar x).scale (v ^ (k - 1) * w ^ l)))

/-- Bilinear tangent-plane term `w * x + v * y - v * w` (Table `\ref{tab:mul-tangent-axioms}`). -/
def tangentPlaneTerm (x y : V) (v w : ℤ) : Term (ExtVar V) :=
  .sub (.add ((origVar x).scale w) ((origVar y).scale v)) (.const (v * w))

/-- Syntactic *Tangent* axioms for `\llbracket x y \rrbracket` at `(v, w)`
(Table `\ref{tab:mul-tangent-axioms}`). -/
def mulTangentAxioms (x y : V) (v w : ℤ) : List (Formula (ExtVar V)) :=
  let tp := tangentPlaneTerm x y v w
  let p := pureVar (.mulPow x y 1 1)
  [ Formula.imp (Formula.and (Formula.gt (origVar x) (.const v))
      (Formula.lt (origVar y) (.const w))) (Formula.lt p tp),
    Formula.imp (Formula.and (Formula.lt (origVar x) (.const v))
      (Formula.gt (origVar y) (.const w))) (Formula.lt p tp),
    Formula.imp (Formula.and (Formula.lt (origVar x) (.const v))
      (Formula.lt (origVar y) (.const w))) (Formula.gt p tp),
    Formula.imp (Formula.and (Formula.gt (origVar x) (.const v))
      (Formula.gt (origVar y) (.const w))) (Formula.gt p tp) ]

/-- Complete list of Section 4.2 axioms for `\llbracket x^k y^l \rrbracket` at `(v, w)`. -/
def mulPowAxioms (x y : V) (k l : ℕ) (v w : ℤ) (m : ℤ := 2) : List (Formula (ExtVar V)) :=
  [ mulPowSignAxiom x y k l,
    mulPowEqPointAxiom x y k l v w ] ++
  (if v = 0 then [mulPowEqZeroLeftAxiom x y k l] else []) ++
  (if w = 0 then [mulPowEqZeroRightAxiom x y k l] else []) ++
  (if v ≠ 0 ∧ w ≠ 0 then
    [mulPowLinLBAxiom x y k l v w, mulPowLinUBAxiom x y k l v w] ++
    (if m ≠ 0 then [mulPowModAxiom x y k l v w m] else [])
   else []) ++
  (if k = 1 ∧ l = 1 then mulTangentAxioms x y v w else [])

/-- Linearity of `mulPowSignAxiom`. -/
theorem mulPowSignAxiom_isLinear (x y : V) (k l : ℕ) : (mulPowSignAxiom x y k l).IsLinear := by
  dsimp only [mulPowSignAxiom]
  split_ifs
  · exact Formula.isLinear_ge (pureVar_isLinear _) (Term.isLinear_const _)
  · exact ((Formula.isLinear_ne (origVar_isLinear _) (Term.isLinear_const _)).and
      (Formula.isLinear_gt (origVar_isLinear _) (Term.isLinear_const _))).iff
      (Formula.isLinear_gt (pureVar_isLinear _) (Term.isLinear_const _))
  · exact ((Formula.isLinear_gt (origVar_isLinear _) (Term.isLinear_const _)).and
      (Formula.isLinear_ne (origVar_isLinear _) (Term.isLinear_const _))).iff
      (Formula.isLinear_gt (pureVar_isLinear _) (Term.isLinear_const _))
  · exact (((Formula.isLinear_gt (origVar_isLinear _) (Term.isLinear_const _)).and
      (Formula.isLinear_gt (origVar_isLinear _) (Term.isLinear_const _))).or
      ((Formula.isLinear_lt (origVar_isLinear _) (Term.isLinear_const _)).and
        (Formula.isLinear_lt (origVar_isLinear _) (Term.isLinear_const _)))).iff
      (Formula.isLinear_gt (pureVar_isLinear _) (Term.isLinear_const _))

/-- NIA validity of `mulPowSignAxiom` for `k ≥ 1, l ≥ 1`. -/
theorem mulPowSignAxiom_niaValid {x y : V} {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    (mulPowSignAxiom x y k l).NIAValid := by
  rw [Formula.niaValid_iff]
  intro μ
  dsimp only [mulPowSignAxiom]
  split_ifs with hek hel hel
  · simp only [Formula.eval_ge, pureVar_eval, niaLift_inr, PureKey.eval_mulPow, Term.eval_const]
    exact mulPow_nonneg_of_even_even hek hel (μ x) (μ y)
  · simp only [Formula.eval_iff, Formula.eval_and, Formula.eval_ne, Formula.eval_gt,
      origVar_eval, pureVar_eval, niaLift_inl, niaLift_inr, PureKey.eval_mulPow, Term.eval_const]
    exact mulPow_pos_iff_of_even_odd hk hek (Nat.not_even_iff_odd.1 hel) (μ x) (μ y)
  · simp only [Formula.eval_iff, Formula.eval_and, Formula.eval_gt, Formula.eval_ne,
      origVar_eval, pureVar_eval, niaLift_inl, niaLift_inr, PureKey.eval_mulPow, Term.eval_const]
    exact mulPow_pos_iff_of_odd_even (Nat.not_even_iff_odd.1 hek) hl hel (μ x) (μ y)
  · simp only [Formula.eval_iff, Formula.eval_or, Formula.eval_and, Formula.eval_gt,
      Formula.eval_lt, origVar_eval, pureVar_eval, niaLift_inl, niaLift_inr, PureKey.eval_mulPow,
      Term.eval_const]
    exact mulPow_pos_iff_of_odd_odd
      (Nat.not_even_iff_odd.1 hek) (Nat.not_even_iff_odd.1 hel) (μ x) (μ y)

/-- Linearity of `mulPowEqLeftPureAxiom`. -/
theorem mulPowEqLeftPureAxiom_isLinear (x y : V) (k l : ℕ) (v : ℤ) :
    (mulPowEqLeftPureAxiom x y k l v).IsLinear := by
  dsimp only [mulPowEqLeftPureAxiom]
  refine (Formula.isLinear_eq (origVar_isLinear x) (Term.isLinear_const v)).imp ?_
  refine Formula.isLinear_eq (pureVar_isLinear _) ?_
  split_ifs
  · exact (origVar_isLinear y).scale _
  · exact (pureVar_isLinear _).scale _

/-- NIA validity of `mulPowEqLeftPureAxiom`. -/
theorem mulPowEqLeftPureAxiom_niaValid (x y : V) (k l : ℕ) (v : ℤ) :
    (mulPowEqLeftPureAxiom x y k l v).NIAValid := by
  rw [Formula.niaValid_iff]
  intro μ
  dsimp only [mulPowEqLeftPureAxiom]
  split_ifs with hl1
  · subst hl1
    simp only [Formula.eval_imp, Formula.eval_eq, origVar_eval, pureVar_eval, Term.eval_const,
      Term.eval_scale, niaLift_inl, niaLift_inr, PureKey.eval_mulPow, pow_one]
    intro hx
    simpa [pow_one] using mulPow_eq_of_left (k := k) (l := 1) hx
  · simp only [Formula.eval_imp, Formula.eval_eq, origVar_eval, pureVar_eval, Term.eval_const,
      Term.eval_scale, niaLift_inl, niaLift_inr, PureKey.eval_mulPow, PureKey.eval_pow]
    intro hx
    exact mulPow_eq_of_left hx

/-- Linearity of `mulPowEqRightPureAxiom`. -/
theorem mulPowEqRightPureAxiom_isLinear (x y : V) (k l : ℕ) (w : ℤ) :
    (mulPowEqRightPureAxiom x y k l w).IsLinear := by
  dsimp only [mulPowEqRightPureAxiom]
  refine (Formula.isLinear_eq (origVar_isLinear y) (Term.isLinear_const w)).imp ?_
  refine Formula.isLinear_eq (pureVar_isLinear _) ?_
  split_ifs
  · exact (origVar_isLinear x).scale _
  · exact (pureVar_isLinear _).scale _

/-- NIA validity of `mulPowEqRightPureAxiom`. -/
theorem mulPowEqRightPureAxiom_niaValid (x y : V) (k l : ℕ) (w : ℤ) :
    (mulPowEqRightPureAxiom x y k l w).NIAValid := by
  rw [Formula.niaValid_iff]
  intro μ
  dsimp only [mulPowEqRightPureAxiom]
  split_ifs with hk1
  · subst hk1
    simp only [Formula.eval_imp, Formula.eval_eq, origVar_eval, pureVar_eval, Term.eval_const,
      Term.eval_scale, niaLift_inl, niaLift_inr, PureKey.eval_mulPow, pow_one]
    intro hy
    simpa [pow_one] using mulPow_eq_of_right (k := 1) (l := l) hy
  · simp only [Formula.eval_imp, Formula.eval_eq, origVar_eval, pureVar_eval, Term.eval_const,
      Term.eval_scale, niaLift_inl, niaLift_inr, PureKey.eval_mulPow, PureKey.eval_pow]
    intro hy
    exact mulPow_eq_of_right hy

/-- Linearity of `mulPowLinLBAxiom`. -/
theorem mulPowLinLBAxiom_isLinear (x y : V) (k l : ℕ) (v w : ℤ) :
    (mulPowLinLBAxiom x y k l v w).IsLinear :=
  ((secantCondFormula_isLinear _ x k v).and (secantCondFormula_isLinear _ y l w)).imp
    (Formula.isLinear_ge (pureVar_isLinear _) ((origVar_isLinear x).scale _))

/-- Linearity of `mulPowLinUBAxiom`. -/
theorem mulPowLinUBAxiom_isLinear (x y : V) (k l : ℕ) (v w : ℤ) :
    (mulPowLinUBAxiom x y k l v w).IsLinear :=
  ((secantCondFormula_isLinear _ x k v).and (secantCondFormula_isLinear _ y l w)).imp
    (Formula.isLinear_le (pureVar_isLinear _) ((origVar_isLinear x).scale _))

/-- NIA validity of `mulPowLinLBAxiom` whenever `k ≥ 1`, `l ≥ 1`, `v ≠ 0`, and `w ≠ 0`. -/
theorem mulPowLinLBAxiom_niaValid {x y : V} {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    {v w : ℤ} (hv : v ≠ 0) (hw : w ≠ 0) :
    (mulPowLinLBAxiom x y k l v w).NIAValid := by
  rw [Formula.niaValid_iff]
  intro μ
  have hvk_ne : v ^ k ≠ 0 := pow_ne_zero k hv
  have hwl_ne : w ^ l ≠ 0 := pow_ne_zero l hw
  simp only [mulPowLinLBAxiom, Formula.eval_imp, Formula.eval_and, secantCondFormula_eval,
    Formula.eval_ge, pureVar_eval, niaLift_inr, PureKey.eval_mulPow, Term.eval_scale, origVar_eval,
    niaLift_inl]
  rintro ⟨hcx, hcy⟩
  have hmul : v ^ (k - 1) * w ^ l * μ x = v ^ (k - 1) * μ x * w ^ l := by
    rw [mul_right_comm]
  rw [hmul]
  by_cases hvk : 0 < v ^ k
  · by_cases hwl : 0 < w ^ l
    · simp only [hvk, hwl, ↓reduceIte] at hcx hcy
      exact mulPow_linLB_pos_pos hk hl hvk hwl hcx hcy
    · have hwl' : w ^ l < 0 := lt_of_le_of_ne (le_of_not_gt hwl) hwl_ne
      simp only [hvk, hwl, ↓reduceIte] at hcx hcy
      exact mulPow_linLB_pos_neg hk hl hvk hwl' hcx hcy
  · have hvk' : v ^ k < 0 := lt_of_le_of_ne (le_of_not_gt hvk) hvk_ne
    by_cases hwl : 0 < w ^ l
    · simp only [hvk, hwl, ↓reduceIte] at hcx hcy
      exact mulPow_linLB_neg_pos hk hl hvk' hwl hcx hcy
    · have hwl' : w ^ l < 0 := lt_of_le_of_ne (le_of_not_gt hwl) hwl_ne
      simp only [hvk, hwl, ↓reduceIte] at hcx hcy
      exact mulPow_linLB_neg_neg hk hl hvk' hwl' hcx hcy

/-- NIA validity of `mulPowLinUBAxiom` whenever `k ≥ 1`, `l ≥ 1`, `v ≠ 0`, and `w ≠ 0`. -/
theorem mulPowLinUBAxiom_niaValid {x y : V} {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    {v w : ℤ} (hv : v ≠ 0) (hw : w ≠ 0) :
    (mulPowLinUBAxiom x y k l v w).NIAValid := by
  rw [Formula.niaValid_iff]
  intro μ
  have hvk_ne : v ^ k ≠ 0 := pow_ne_zero k hv
  have hwl_ne : w ^ l ≠ 0 := pow_ne_zero l hw
  simp only [mulPowLinUBAxiom, Formula.eval_imp, Formula.eval_and, secantCondFormula_eval,
    Formula.eval_le, pureVar_eval, niaLift_inr, PureKey.eval_mulPow, Term.eval_scale, origVar_eval,
    niaLift_inl]
  rintro ⟨hcx, hcy⟩
  have hmul : v ^ (k - 1) * w ^ l * μ x = v ^ (k - 1) * μ x * w ^ l := by
    rw [mul_right_comm]
  rw [hmul]
  by_cases hvk : 0 < v ^ k
  · by_cases hwl : 0 < w ^ l
    · simp only [hvk, hwl, ↓reduceIte] at hcx hcy
      exact mulPow_linUB_pos_pos hk hl hvk hwl hcx hcy
    · have hwl' : w ^ l < 0 := lt_of_le_of_ne (le_of_not_gt hwl) hwl_ne
      simp only [hvk, hwl, ↓reduceIte] at hcx hcy
      exact mulPow_linUB_pos_neg hk hl hvk hwl' hcx hcy
  · have hvk' : v ^ k < 0 := lt_of_le_of_ne (le_of_not_gt hvk) hvk_ne
    by_cases hwl : 0 < w ^ l
    · simp only [hvk, hwl, ↓reduceIte] at hcx hcy
      exact mulPow_linUB_neg_pos hk hl hvk' hwl hcx hcy
    · have hwl' : w ^ l < 0 := lt_of_le_of_ne (le_of_not_gt hwl) hwl_ne
      simp only [hvk, hwl, ↓reduceIte] at hcx hcy
      exact mulPow_linUB_neg_neg hk hl hvk' hwl' hcx hcy

/-- Linearity of every tangent axiom in `mulTangentAxioms`. -/
theorem mulTangentAxioms_isLinear (x y : V) (v w : ℤ) :
    ∀ ψ ∈ mulTangentAxioms x y v w, ψ.IsLinear := by
  have htp : (tangentPlaneTerm x y v w).IsLinear :=
    (((origVar_isLinear x).scale w).add ((origVar_isLinear y).scale v)).sub (Term.isLinear_const _)
  intro ψ hψ
  simp only [mulTangentAxioms, List.mem_cons, List.not_mem_nil, or_false] at hψ
  rcases hψ with rfl | rfl | rfl | rfl
  · exact ((Formula.isLinear_gt (origVar_isLinear x) (Term.isLinear_const v)).and
      (Formula.isLinear_lt (origVar_isLinear y) (Term.isLinear_const w))).imp
      (Formula.isLinear_lt (pureVar_isLinear _) htp)
  · exact ((Formula.isLinear_lt (origVar_isLinear x) (Term.isLinear_const v)).and
      (Formula.isLinear_gt (origVar_isLinear y) (Term.isLinear_const w))).imp
      (Formula.isLinear_lt (pureVar_isLinear _) htp)
  · exact ((Formula.isLinear_lt (origVar_isLinear x) (Term.isLinear_const v)).and
      (Formula.isLinear_lt (origVar_isLinear y) (Term.isLinear_const w))).imp
      (Formula.isLinear_gt (pureVar_isLinear _) htp)
  · exact ((Formula.isLinear_gt (origVar_isLinear x) (Term.isLinear_const v)).and
      (Formula.isLinear_gt (origVar_isLinear y) (Term.isLinear_const w))).imp
      (Formula.isLinear_gt (pureVar_isLinear _) htp)

/-- NIA validity of every tangent axiom in `mulTangentAxioms`. -/
theorem mulTangentAxioms_niaValid (x y : V) (v w : ℤ) :
    ∀ ψ ∈ mulTangentAxioms x y v w, ψ.NIAValid := by
  intro ψ hψ
  rw [Formula.niaValid_iff]
  intro μ
  simp only [mulTangentAxioms, List.mem_cons, List.not_mem_nil, or_false] at hψ
  rcases hψ with rfl | rfl | rfl | rfl
  · simp only [Formula.eval_imp, Formula.eval_and, Formula.eval_gt, Formula.eval_lt,
      origVar_eval, pureVar_eval, tangentPlaneTerm, Term.eval_sub, Term.eval_add, Term.eval_scale,
      Term.eval_const, niaLift_inl, niaLift_inr, PureKey.eval_mulPow, pow_one]
    rintro ⟨hx, hy⟩
    exact mul_tangent_gt_lt hx hy
  · simp only [Formula.eval_imp, Formula.eval_and, Formula.eval_lt, Formula.eval_gt,
      origVar_eval, pureVar_eval, tangentPlaneTerm, Term.eval_sub, Term.eval_add, Term.eval_scale,
      Term.eval_const, niaLift_inl, niaLift_inr, PureKey.eval_mulPow, pow_one]
    rintro ⟨hx, hy⟩
    exact mul_tangent_lt_gt hx hy
  · simp only [Formula.eval_imp, Formula.eval_and, Formula.eval_lt, Formula.eval_gt,
      origVar_eval, pureVar_eval, tangentPlaneTerm, Term.eval_sub, Term.eval_add, Term.eval_scale,
      Term.eval_const, niaLift_inl, niaLift_inr, PureKey.eval_mulPow, pow_one]
    rintro ⟨hx, hy⟩
    exact mul_tangent_lt_lt hx hy
  · simp only [Formula.eval_imp, Formula.eval_and, Formula.eval_gt,
      origVar_eval, pureVar_eval, tangentPlaneTerm, Term.eval_sub, Term.eval_add, Term.eval_scale,
      Term.eval_const, niaLift_inl, niaLift_inr, PureKey.eval_mulPow, pow_one]
    rintro ⟨hx, hy⟩
    exact mul_tangent_gt_gt hx hy

/-- Every axiom in `mulPowAxioms` belongs syntactically to QF_LIA. -/
theorem mulPowAxioms_isLinear (x y : V) (k l : ℕ) (v w m : ℤ) :
    ∀ ψ ∈ mulPowAxioms x y k l v w m, ψ.IsLinear := by
  intro ψ hψ
  simp only [mulPowAxioms, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hψ
  rcases hψ with ((((rfl | rfl) | hz1) | hz2) | hlin) | htan
  · exact mulPowSignAxiom_isLinear x y k l
  · exact ((Formula.isLinear_eq (origVar_isLinear x) (Term.isLinear_const v)).and
      (Formula.isLinear_eq (origVar_isLinear y) (Term.isLinear_const w))).imp
      (Formula.isLinear_eq (pureVar_isLinear _) (Term.isLinear_const _))
  · by_cases hv0 : v = 0
    · rw [ite_eq_left hv0] at hz1
      simp only [List.mem_singleton] at hz1
      rw [hz1]
      exact (Formula.isLinear_eq (origVar_isLinear x) (Term.isLinear_const 0)).imp
        (Formula.isLinear_eq (pureVar_isLinear _) (Term.isLinear_const 0))
    · rw [ite_eq_right hv0] at hz1
      simp at hz1
  · by_cases hw0 : w = 0
    · rw [ite_eq_left hw0] at hz2
      simp only [List.mem_singleton] at hz2
      rw [hz2]
      exact (Formula.isLinear_eq (origVar_isLinear y) (Term.isLinear_const 0)).imp
        (Formula.isLinear_eq (pureVar_isLinear _) (Term.isLinear_const 0))
    · rw [ite_eq_right hw0] at hz2
      simp at hz2
  · by_cases hvw : v ≠ 0 ∧ w ≠ 0
    · rw [ite_eq_left hvw] at hlin
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hlin
      rcases hlin with (rfl | rfl) | hmod
      · exact mulPowLinLBAxiom_isLinear x y k l v w
      · exact mulPowLinUBAxiom_isLinear x y k l v w
      · by_cases hm : m ≠ 0
        · rw [ite_eq_left hm] at hmod
          simp only [List.mem_singleton] at hmod
          rw [hmod]
          exact ((Formula.isLinear_modEq hm (origVar_isLinear x) (Term.isLinear_const v)).and
            (Formula.isLinear_modEq hm (origVar_isLinear y) (Term.isLinear_const w))).imp
            (Formula.isLinear_modEq hm (pureVar_isLinear _) (Term.isLinear_const _))
        · rw [ite_eq_right hm] at hmod
          simp at hmod
    · rw [ite_eq_right hvw] at hlin
      simp at hlin
  · by_cases hkl : k = 1 ∧ l = 1
    · rw [ite_eq_left hkl] at htan
      exact mulTangentAxioms_isLinear x y v w ψ htan
    · rw [ite_eq_right hkl] at htan
      simp at htan

/-- Every axiom in `mulPowAxioms` is NIA-valid whenever `1 ≤ k` and `1 ≤ l`. -/
theorem mulPowAxioms_niaValid {x y : V} {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (v w m : ℤ) :
    ∀ ψ ∈ mulPowAxioms x y k l v w m, ψ.NIAValid := by
  intro ψ hψ
  rw [Formula.niaValid_iff]
  intro μ
  simp only [mulPowAxioms, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hψ
  rcases hψ with ((((rfl | rfl) | hz1) | hz2) | hlin) | htan
  · exact (Formula.niaValid_iff _).1 (mulPowSignAxiom_niaValid hk hl) μ
  · simp only [mulPowEqPointAxiom, Formula.eval_imp, Formula.eval_and, Formula.eval_eq,
      origVar_eval, pureVar_eval, niaLift_inl, niaLift_inr, PureKey.eval_mulPow, Term.eval_const]
    rintro ⟨hx, hy⟩
    exact mulPow_eq_of_both hx hy
  · by_cases hv0 : v = 0
    · rw [ite_eq_left hv0] at hz1
      simp only [List.mem_singleton] at hz1
      rw [hz1]
      simp only [mulPowEqZeroLeftAxiom, Formula.eval_imp, Formula.eval_eq, origVar_eval,
        pureVar_eval, niaLift_inl, niaLift_inr, PureKey.eval_mulPow, Term.eval_const]
      intro hx
      exact mulPow_eq_zero_of_left hk hx
    · rw [ite_eq_right hv0] at hz1
      simp at hz1
  · by_cases hw0 : w = 0
    · rw [ite_eq_left hw0] at hz2
      simp only [List.mem_singleton] at hz2
      rw [hz2]
      simp only [mulPowEqZeroRightAxiom, Formula.eval_imp, Formula.eval_eq, origVar_eval,
        pureVar_eval, niaLift_inl, niaLift_inr, PureKey.eval_mulPow, Term.eval_const]
      intro hy
      exact mulPow_eq_zero_of_right hl hy
    · rw [ite_eq_right hw0] at hz2
      simp at hz2
  · by_cases hvw : v ≠ 0 ∧ w ≠ 0
    · rw [ite_eq_left hvw] at hlin
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hlin
      rcases hlin with (rfl | rfl) | hmod
      · exact (Formula.niaValid_iff _).1 (mulPowLinLBAxiom_niaValid hk hl hvw.1 hvw.2) μ
      · exact (Formula.niaValid_iff _).1 (mulPowLinUBAxiom_niaValid hk hl hvw.1 hvw.2) μ
      · by_cases hm : m ≠ 0
        · rw [ite_eq_left hm] at hmod
          simp only [List.mem_singleton] at hmod
          rw [hmod]
          simp only [mulPowModAxiom, Formula.eval_imp, Formula.eval_and, Formula.eval_modEq,
            origVar_eval, pureVar_eval, niaLift_inl, niaLift_inr, PureKey.eval_mulPow,
            Term.eval_const]
          rintro ⟨hx, hy⟩
          exact mulPow_modEq_of_modEq hx hy
        · rw [ite_eq_right hm] at hmod
          simp at hmod
    · rw [ite_eq_right hvw] at hlin
      simp at hlin
  · by_cases hkl : k = 1 ∧ l = 1
    · rw [ite_eq_left hkl] at htan
      exact (Formula.niaValid_iff _).1 (mulTangentAxioms_niaValid x y v w ψ htan) μ
    · rw [ite_eq_right hkl] at htan
      simp at htan

/-- The pointwise *Eq* axiom strictly excludes any spurious model for
`\llbracket x^k y^l \rrbracket`. -/
theorem mulPowEqPointAxiom_refutes_spurious {x y : V} {k l : ℕ} {v w : ℤ} {μ : ExtVar V → ℤ}
    (hxv : μ (.inl x) = v) (hyw : μ (.inl y) = w)
    (hne : μ (.inr (.mulPow x y k l)) ≠ v ^ k * w ^ l) :
    ¬ (mulPowEqPointAxiom x y k l v w).eval μ := by
  simp only [mulPowEqPointAxiom, Formula.eval_imp, Formula.eval_and, Formula.eval_eq,
    origVar_eval, pureVar_eval, Term.eval_const]
  intro himp
  exact hne (himp ⟨hxv, hyw⟩)

/-! ### Subsection 4.3: Syntactic Axioms for `div` and `mod` -/

/-- Syntactic *Fix-divisor* axiom for `div` (Subsection 4.3, line 629). -/
def divFixDivisorAxiom (x y : V) (w : ℤ) : Formula (ExtVar V) :=
  Formula.imp (Formula.eq (origVar y) (.const w))
    (Formula.eq (pureVar (.ediv x y)) (.ediv (origVar x) (.const w)))

/-- Syntactic *Fix-divisor* axiom for `mod` (Subsection 4.3, line 631). -/
def modFixDivisorAxiom (x y : V) (w : ℤ) : Formula (ExtVar V) :=
  Formula.imp (Formula.eq (origVar y) (.const w))
    (Formula.eq (pureVar (.emod x y)) (.emod (origVar x) (.const w)))

/-- Syntactic *Large-divisor* axiom for `div` (Subsection 4.3, lines 640 & 647). -/
def divLargeDivisorAxiom (x y : V) (v : ℤ) : Formula (ExtVar V) :=
  if 0 ≤ v then
    Formula.imp
      (Formula.and (Formula.eq (origVar x) (.const v))
        (Formula.gt (.abs (origVar y)) (.const v)))
      (Formula.eq (pureVar (.ediv x y)) (.const 0))
  else
    Formula.and
      (Formula.imp
        (Formula.and (Formula.eq (origVar x) (.const v))
          (Formula.and (Formula.ge (.abs (origVar y)) (.const |v|))
            (Formula.gt (origVar y) (.const 0))))
        (Formula.eq (pureVar (.ediv x y)) (.const (-1))))
      (Formula.imp
        (Formula.and (Formula.eq (origVar x) (.const v))
          (Formula.and (Formula.ge (.abs (origVar y)) (.const |v|))
            (Formula.lt (origVar y) (.const 0))))
        (Formula.eq (pureVar (.ediv x y)) (.const 1)))

/-- Syntactic *Large-divisor* axiom for `mod` (Subsection 4.3, lines 642 & 648). -/
def modLargeDivisorAxiom (x y : V) (v : ℤ) : Formula (ExtVar V) :=
  if 0 ≤ v then
    Formula.imp
      (Formula.and (Formula.eq (origVar x) (.const v))
        (Formula.gt (.abs (origVar y)) (.const v)))
      (Formula.eq (pureVar (.emod x y)) (.const v))
  else
    Formula.imp
      (Formula.and (Formula.eq (origVar x) (.const v))
        (Formula.gt (.abs (origVar y)) (.const |v|)))
      (Formula.eq (pureVar (.emod x y)) (.sub (.abs (origVar y)) (.const |v|)))

/-- Complete list of Subsection 4.3 QF_LIA axioms for `\llbracket x div y \rrbracket`. -/
def divAxioms (x y : V) (v w : ℤ) : List (Formula (ExtVar V)) :=
  (if w ≠ 0 then [divFixDivisorAxiom x y w] else []) ++ [divLargeDivisorAxiom x y v]

/-- Complete list of Subsection 4.3 QF_LIA axioms for `\llbracket x mod y \rrbracket`. -/
def modAxioms (x y : V) (v w : ℤ) : List (Formula (ExtVar V)) :=
  (if w ≠ 0 then [modFixDivisorAxiom x y w] else []) ++ [modLargeDivisorAxiom x y v]

/-- Every axiom in `divAxioms` belongs syntactically to QF_LIA. -/
theorem divAxioms_isLinear (x y : V) (v w : ℤ) :
    ∀ ψ ∈ divAxioms x y v w, ψ.IsLinear := by
  intro ψ hψ
  simp only [divAxioms, List.mem_append, List.mem_singleton] at hψ
  rcases hψ with hfix | rfl
  · split_ifs at hfix with hw
    · simp only [List.mem_singleton] at hfix
      rw [hfix]
      exact (Formula.isLinear_eq (origVar_isLinear y) (Term.isLinear_const w)).imp
        (Formula.isLinear_eq (pureVar_isLinear _) ((origVar_isLinear x).ediv_const hw))
    · simp at hfix
  · dsimp only [divLargeDivisorAxiom]
    split_ifs
    · exact ((Formula.isLinear_eq (origVar_isLinear x) (Term.isLinear_const v)).and
        (Formula.isLinear_gt (origVar_isLinear y).abs (Term.isLinear_const v))).imp
        (Formula.isLinear_eq (pureVar_isLinear _) (Term.isLinear_const 0))
    · exact (((Formula.isLinear_eq (origVar_isLinear x) (Term.isLinear_const v)).and
        ((Formula.isLinear_ge (origVar_isLinear y).abs (Term.isLinear_const |v|)).and
          (Formula.isLinear_gt (origVar_isLinear y) (Term.isLinear_const 0)))).imp
        (Formula.isLinear_eq (pureVar_isLinear _) (Term.isLinear_const (-1)))).and
        (((Formula.isLinear_eq (origVar_isLinear x) (Term.isLinear_const v)).and
          ((Formula.isLinear_ge (origVar_isLinear y).abs (Term.isLinear_const |v|)).and
            (Formula.isLinear_lt (origVar_isLinear y) (Term.isLinear_const 0)))).imp
          (Formula.isLinear_eq (pureVar_isLinear _) (Term.isLinear_const 1)))

/-- Every axiom in `modAxioms` belongs syntactically to QF_LIA. -/
theorem modAxioms_isLinear (x y : V) (v w : ℤ) :
    ∀ ψ ∈ modAxioms x y v w, ψ.IsLinear := by
  intro ψ hψ
  simp only [modAxioms, List.mem_append, List.mem_singleton] at hψ
  rcases hψ with hfix | rfl
  · split_ifs at hfix with hw
    · simp only [List.mem_singleton] at hfix
      rw [hfix]
      exact (Formula.isLinear_eq (origVar_isLinear y) (Term.isLinear_const w)).imp
        (Formula.isLinear_eq (pureVar_isLinear _) ((origVar_isLinear x).emod_const hw))
    · simp at hfix
  · dsimp only [modLargeDivisorAxiom]
    split_ifs
    · exact ((Formula.isLinear_eq (origVar_isLinear x) (Term.isLinear_const v)).and
        (Formula.isLinear_gt (origVar_isLinear y).abs (Term.isLinear_const v))).imp
        (Formula.isLinear_eq (pureVar_isLinear _) (Term.isLinear_const v))
    · exact ((Formula.isLinear_eq (origVar_isLinear x) (Term.isLinear_const v)).and
        (Formula.isLinear_gt (origVar_isLinear y).abs (Term.isLinear_const |v|))).imp
        (Formula.isLinear_eq (pureVar_isLinear _)
          ((origVar_isLinear y).abs.sub (Term.isLinear_const |v|)))

/-- Every axiom in `divAxioms` is NIA-valid. -/
theorem divAxioms_niaValid (x y : V) (v w : ℤ) :
    ∀ ψ ∈ divAxioms x y v w, ψ.NIAValid := by
  intro ψ hψ
  rw [Formula.niaValid_iff]
  intro μ
  simp only [divAxioms, List.mem_append, List.mem_singleton] at hψ
  rcases hψ with hfix | rfl
  · split_ifs at hfix with hw
    · simp only [List.mem_singleton] at hfix
      rw [hfix]
      simp only [divFixDivisorAxiom, Formula.eval_imp, Formula.eval_eq, origVar_eval, pureVar_eval,
        Term.eval_const, Term.eval_ediv, niaLift_inl, niaLift_inr, PureKey.eval_ediv]
      intro hy
      exact ediv_fixDivisor hy
    · simp at hfix
  · dsimp only [divLargeDivisorAxiom]
    split_ifs with hv
    · simp only [Formula.eval_imp, Formula.eval_and, Formula.eval_eq, Formula.eval_gt,
        origVar_eval, pureVar_eval, Term.eval_abs, Term.eval_const, niaLift_inl, niaLift_inr,
        PureKey.eval_ediv]
      rintro ⟨hx, hy⟩
      exact ediv_largeDivisor_nonneg hv hx hy
    · have hvneg : v < 0 := lt_of_not_ge hv
      simp only [Formula.eval_and, Formula.eval_imp, Formula.eval_eq, Formula.eval_ge,
        Formula.eval_gt, Formula.eval_lt, origVar_eval, pureVar_eval, Term.eval_abs,
        Term.eval_const, niaLift_inl, niaLift_inr, PureKey.eval_ediv]
      refine ⟨?_, ?_⟩
      · rintro ⟨hx, hyabs, hypos⟩
        exact ediv_largeDivisor_neg_pos hvneg hx hyabs hypos
      · rintro ⟨hx, hyabs, hyneg⟩
        exact ediv_largeDivisor_neg_neg hvneg hx hyabs hyneg

/-- Every axiom in `modAxioms` is NIA-valid. -/
theorem modAxioms_niaValid (x y : V) (v w : ℤ) :
    ∀ ψ ∈ modAxioms x y v w, ψ.NIAValid := by
  intro ψ hψ
  rw [Formula.niaValid_iff]
  intro μ
  simp only [modAxioms, List.mem_append, List.mem_singleton] at hψ
  rcases hψ with hfix | rfl
  · split_ifs at hfix with hw
    · simp only [List.mem_singleton] at hfix
      rw [hfix]
      simp only [modFixDivisorAxiom, Formula.eval_imp, Formula.eval_eq, origVar_eval, pureVar_eval,
        Term.eval_const, Term.eval_emod, niaLift_inl, niaLift_inr, PureKey.eval_emod]
      intro hy
      exact emod_fixDivisor hy
    · simp at hfix
  · dsimp only [modLargeDivisorAxiom]
    split_ifs with hv
    · simp only [Formula.eval_imp, Formula.eval_and, Formula.eval_eq, Formula.eval_gt,
        origVar_eval, pureVar_eval, Term.eval_abs, Term.eval_const, niaLift_inl, niaLift_inr,
        PureKey.eval_emod]
      rintro ⟨hx, hy⟩
      exact emod_largeDivisor_nonneg hv hx hy
    · have hvneg : v < 0 := lt_of_not_ge hv
      simp only [Formula.eval_imp, Formula.eval_and, Formula.eval_eq, Formula.eval_gt,
        origVar_eval, pureVar_eval, Term.eval_sub, Term.eval_abs, Term.eval_const,
        niaLift_inl, niaLift_inr, PureKey.eval_emod]
      rintro ⟨hx, hy⟩
      exact emod_largeDivisor_neg hvneg hx hy

/-- *Fix-divisor* for `div` strictly excludes any spurious model when `μ(y) = w`. -/
theorem divFixDivisorAxiom_refutes_spurious {x y : V} {w : ℤ} {μ : ExtVar V → ℤ}
    (hyw : μ (.inl y) = w) (hne : μ (.inr (.ediv x y)) ≠ μ (.inl x) / w) :
    ¬ (divFixDivisorAxiom x y w).eval μ := by
  simp only [divFixDivisorAxiom, Formula.eval_imp, Formula.eval_eq, origVar_eval, pureVar_eval,
    Term.eval_const, Term.eval_ediv]
  intro himp
  exact hne (himp hyw)

/-- *Fix-divisor* for `mod` strictly excludes any spurious model when `μ(y) = w`. -/
theorem modFixDivisorAxiom_refutes_spurious {x y : V} {w : ℤ} {μ : ExtVar V → ℤ}
    (hyw : μ (.inl y) = w) (hne : μ (.inr (.emod x y)) ≠ μ (.inl x) % w) :
    ¬ (modFixDivisorAxiom x y w).eval μ := by
  simp only [modFixDivisorAxiom, Formula.eval_imp, Formula.eval_eq, origVar_eval, pureVar_eval,
    Term.eval_const, Term.eval_emod]
  intro himp
  exact hne (himp hyw)

/-! ### Section 3: Lazy Congruence and Sign-Aware Power Monotonicity Axioms -/

/-- Syntactic congruence and sign-aware monotonicity axioms for a pair of pure constants
(Section 3, lines 311–316 of `main.tex`). -/
def congruenceAxioms : PureKey V → PureKey V → List (Formula (ExtVar V))
  | .pow x k, .pow y k' =>
      if k = k' then
        if Even k then
          [ Formula.imp
              (Formula.and (Formula.ge (origVar x) (.const 0))
                (Formula.le (origVar x) (origVar y)))
              (Formula.le (pureVar (.pow x k)) (pureVar (.pow y k'))),
            Formula.imp
              (Formula.and (Formula.le (origVar x) (origVar y))
                (Formula.le (origVar y) (.const 0)))
              (Formula.le (pureVar (.pow y k')) (pureVar (.pow x k))),
            Formula.imp
              (Formula.or (Formula.eq (origVar x) (origVar y))
                (Formula.eq (origVar x) (.neg (origVar y))))
              (Formula.eq (pureVar (.pow x k)) (pureVar (.pow y k'))) ]
        else
          [ Formula.imp (Formula.le (origVar x) (origVar y))
              (Formula.le (pureVar (.pow x k)) (pureVar (.pow y k'))),
            Formula.imp (Formula.le (origVar y) (origVar x))
              (Formula.le (pureVar (.pow y k')) (pureVar (.pow x k))) ]
      else []
  | .mulPow x₁ y₁ k l, .mulPow x₂ y₂ k' l' =>
      if k = k' ∧ l = l' then
        [ Formula.imp
            (Formula.and (Formula.eq (origVar x₁) (origVar x₂))
              (Formula.eq (origVar y₁) (origVar y₂)))
            (Formula.eq (pureVar (.mulPow x₁ y₁ k l)) (pureVar (.mulPow x₂ y₂ k' l'))) ]
      else []
  | .ediv x₁ y₁, .ediv x₂ y₂ =>
      [ Formula.imp
          (Formula.and (Formula.eq (origVar x₁) (origVar x₂))
            (Formula.eq (origVar y₁) (origVar y₂)))
          (Formula.eq (pureVar (.ediv x₁ y₁)) (pureVar (.ediv x₂ y₂))) ]
  | .emod x₁ y₁, .emod x₂ y₂ =>
      [ Formula.imp
          (Formula.and (Formula.eq (origVar x₁) (origVar x₂))
            (Formula.eq (origVar y₁) (origVar y₂)))
          (Formula.eq (pureVar (.emod x₁ y₁)) (pureVar (.emod x₂ y₂))) ]
  | _, _ => []

/-- Every congruence or power-monotonicity axiom belongs syntactically to QF_LIA. -/
theorem congruenceAxioms_isLinear (p₁ p₂ : PureKey V) :
    ∀ ψ ∈ congruenceAxioms p₁ p₂, ψ.IsLinear := by
  intro ψ hψ
  cases p₁ <;> cases p₂ <;> simp only [congruenceAxioms] at hψ
  · split_ifs at hψ with hk heven
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl
      · exact ((Formula.isLinear_ge (origVar_isLinear _) (Term.isLinear_const _)).and
          (Formula.isLinear_le (origVar_isLinear _) (origVar_isLinear _))).imp
          (Formula.isLinear_le (pureVar_isLinear _) (pureVar_isLinear _))
      · exact ((Formula.isLinear_le (origVar_isLinear _) (origVar_isLinear _)).and
          (Formula.isLinear_le (origVar_isLinear _) (Term.isLinear_const _))).imp
          (Formula.isLinear_le (pureVar_isLinear _) (pureVar_isLinear _))
      · exact ((Formula.isLinear_eq (origVar_isLinear _) (origVar_isLinear _)).or
          (Formula.isLinear_eq (origVar_isLinear _) (origVar_isLinear _).neg)).imp
          (Formula.isLinear_eq (pureVar_isLinear _) (pureVar_isLinear _))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl
      · exact (Formula.isLinear_le (origVar_isLinear _) (origVar_isLinear _)).imp
          (Formula.isLinear_le (pureVar_isLinear _) (pureVar_isLinear _))
      · exact (Formula.isLinear_le (origVar_isLinear _) (origVar_isLinear _)).imp
          (Formula.isLinear_le (pureVar_isLinear _) (pureVar_isLinear _))
    · simp at hψ
  · simp at hψ
  · simp at hψ
  · simp at hψ
  · simp at hψ
  · split_ifs at hψ with hkl
    · simp only [List.mem_singleton] at hψ
      rw [hψ]
      exact ((Formula.isLinear_eq (origVar_isLinear _) (origVar_isLinear _)).and
        (Formula.isLinear_eq (origVar_isLinear _) (origVar_isLinear _))).imp
        (Formula.isLinear_eq (pureVar_isLinear _) (pureVar_isLinear _))
    · simp at hψ
  · simp at hψ
  · simp at hψ
  · simp at hψ
  · simp at hψ
  · simp only [List.mem_singleton] at hψ
    rw [hψ]
    exact ((Formula.isLinear_eq (origVar_isLinear _) (origVar_isLinear _)).and
      (Formula.isLinear_eq (origVar_isLinear _) (origVar_isLinear _))).imp
      (Formula.isLinear_eq (pureVar_isLinear _) (pureVar_isLinear _))
  · simp at hψ
  · simp at hψ
  · simp at hψ
  · simp at hψ
  · simp only [List.mem_singleton] at hψ
    rw [hψ]
    exact ((Formula.isLinear_eq (origVar_isLinear _) (origVar_isLinear _)).and
      (Formula.isLinear_eq (origVar_isLinear _) (origVar_isLinear _))).imp
      (Formula.isLinear_eq (pureVar_isLinear _) (pureVar_isLinear _))

/-- Every congruence or power-monotonicity axiom is NIA-valid. -/
theorem congruenceAxioms_niaValid (p₁ p₂ : PureKey V) :
    ∀ ψ ∈ congruenceAxioms p₁ p₂, ψ.NIAValid := by
  intro ψ hψ
  rw [Formula.niaValid_iff]
  intro μ
  cases p₁ <;> cases p₂ <;> simp only [congruenceAxioms] at hψ
  · split_ifs at hψ with hk heven
    · subst hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl
      · simp only [Formula.eval_imp, Formula.eval_and, Formula.eval_ge, Formula.eval_le,
          origVar_eval, pureVar_eval, Term.eval_const, niaLift_inl, niaLift_inr, PureKey.eval_pow]
        rintro ⟨hx, hxy⟩
        exact pow_mono_nonneg_of_even hx hxy
      · simp only [Formula.eval_imp, Formula.eval_and, Formula.eval_le, origVar_eval,
          pureVar_eval, Term.eval_const, niaLift_inl, niaLift_inr, PureKey.eval_pow]
        rintro ⟨hxy, hy⟩
        exact pow_antitone_nonpos_of_even heven hxy hy
      · simp only [Formula.eval_imp, Formula.eval_or, Formula.eval_eq, origVar_eval,
          pureVar_eval, Term.eval_neg, niaLift_inl, niaLift_inr, PureKey.eval_pow]
        rintro (hxy | hxy)
        · rw [hxy]
        · rw [hxy, heven.neg_pow]
    · subst hk
      have hodd : Odd _ := Nat.not_even_iff_odd.1 heven
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl
      · simp only [Formula.eval_imp, Formula.eval_le, origVar_eval, pureVar_eval,
          niaLift_inl, niaLift_inr, PureKey.eval_pow]
        intro hxy
        exact pow_mono_of_odd hodd hxy
      · simp only [Formula.eval_imp, Formula.eval_le, origVar_eval, pureVar_eval,
          niaLift_inl, niaLift_inr, PureKey.eval_pow]
        intro hyx
        exact pow_mono_of_odd hodd hyx
    · simp at hψ
  · simp at hψ
  · simp at hψ
  · simp at hψ
  · simp at hψ
  · split_ifs at hψ with hkl
    · obtain ⟨rfl, rfl⟩ := hkl
      simp only [List.mem_singleton] at hψ
      rw [hψ]
      simp only [Formula.eval_imp, Formula.eval_and, Formula.eval_eq, origVar_eval, pureVar_eval,
        niaLift_inl, niaLift_inr, PureKey.eval_mulPow]
      rintro ⟨hx, hy⟩
      exact mulPow_congr hx hy
    · simp at hψ
  · simp at hψ
  · simp at hψ
  · simp at hψ
  · simp at hψ
  · simp only [List.mem_singleton] at hψ
    rw [hψ]
    simp only [Formula.eval_imp, Formula.eval_and, Formula.eval_eq, origVar_eval, pureVar_eval,
      niaLift_inl, niaLift_inr, PureKey.eval_ediv]
    rintro ⟨hx, hy⟩
    rw [hx, hy]
  · simp at hψ
  · simp at hψ
  · simp at hψ
  · simp at hψ
  · simp only [List.mem_singleton] at hψ
    rw [hψ]
    simp only [Formula.eval_imp, Formula.eval_and, Formula.eval_eq, origVar_eval, pureVar_eval,
      niaLift_inl, niaLift_inr, PureKey.eval_emod]
    rintro ⟨hx, hy⟩
    rw [hx, hy]

/-! ### Unified Per-Pure Axiom Generator (Section 3, lines 305–310) -/

/-- All Section 4 axioms instantiated for a pure `p` at the current LIA model `μ`. -/
def allAxiomsForPure (p : PureKey V) (μ : ExtVar V → ℤ) : List (Formula (ExtVar V)) :=
  match p with
  | .pow x k => powAxioms x k (μ (.inl x))
  | .mulPow x y k l => mulPowAxioms x y k l (μ (.inl x)) (μ (.inl y))
  | .ediv x y => divAxioms x y (μ (.inl x)) (μ (.inl y))
  | .emod x y => modAxioms x y (μ (.inl x)) (μ (.inl y))

/-- Filtered list of axioms for `p` that are violated by the current LIA model `μ`
(Section 3, lines 305–306: "we add to `𝒩` every axiom in our axiom set for `t` that is
violated by `μ`"). -/
def violatedAxiomsForPure (p : PureKey V) (μ : ExtVar V → ℤ) : List (Formula (ExtVar V)) :=
  (allAxiomsForPure p μ).filter (fun ψ ↦ !(ψ.evalB μ))

/-- Membership characterization for `violatedAxiomsForPure`. -/
theorem mem_violatedAxiomsForPure_iff (p : PureKey V) (μ : ExtVar V → ℤ)
    (ψ : Formula (ExtVar V)) :
    ψ ∈ violatedAxiomsForPure p μ ↔ ψ ∈ allAxiomsForPure p μ ∧ ¬ ψ.eval μ := by
  simp only [violatedAxiomsForPure, List.mem_filter, Bool.not_eq_true',
    Formula.evalB_eq_false_iff]

/-- The *Lin. LB* axiom belongs to `allAxiomsForPure (.pow x k) μ`. -/
theorem powLinLBAxiom_mem_allAxiomsForPure (x : V) (k : ℕ) (μ : ExtVar V → ℤ) :
    powLinLBAxiom x k (μ (.inl x)) ∈ allAxiomsForPure (.pow x k) μ := by
  simp [allAxiomsForPure, powAxioms]

/-- Every axiom generated by `allAxiomsForPure` belongs syntactically to QF_LIA. -/
theorem allAxiomsForPure_isLinear (p : PureKey V) (μ : ExtVar V → ℤ) :
    ∀ ψ ∈ allAxiomsForPure p μ, ψ.IsLinear := by
  cases p with
  | pow x k => exact powAxioms_isLinear x k (μ (.inl x)) 2
  | mulPow x y k l => exact mulPowAxioms_isLinear x y k l (μ (.inl x)) (μ (.inl y)) 2
  | ediv x y => exact divAxioms_isLinear x y (μ (.inl x)) (μ (.inl y))
  | emod x y => exact modAxioms_isLinear x y (μ (.inl x)) (μ (.inl y))

/-- Every axiom generated by `allAxiomsForPure` is NIA-valid whenever `p.WellFormed`. -/
theorem allAxiomsForPure_niaValid {p : PureKey V} (hp : p.WellFormed) (μ : ExtVar V → ℤ) :
    ∀ ψ ∈ allAxiomsForPure p μ, ψ.NIAValid := by
  cases p with
  | pow x k =>
      have hk : 2 ≤ k := (PureKey.wellFormed_pow x k).1 hp
      exact powAxioms_niaValid (by omega) (μ (.inl x)) 2
  | mulPow x y k l =>
      obtain ⟨hk, hl⟩ := (PureKey.wellFormed_mulPow_iff x y k l).1 hp
      exact mulPowAxioms_niaValid hk hl (μ (.inl x)) (μ (.inl y)) 2
  | ediv x y => exact divAxioms_niaValid x y (μ (.inl x)) (μ (.inl y))
  | emod x y => exact modAxioms_niaValid x y (μ (.inl x)) (μ (.inl y))

/-- Every axiom generated by `violatedAxiomsForPure` belongs syntactically to QF_LIA. -/
theorem violatedAxiomsForPure_isLinear (p : PureKey V) (μ : ExtVar V → ℤ) :
    ∀ ψ ∈ violatedAxiomsForPure p μ, ψ.IsLinear := by
  intro ψ hψ
  exact allAxiomsForPure_isLinear p μ ψ (List.mem_of_mem_filter hψ)

/-- Every axiom generated by `violatedAxiomsForPure` is NIA-valid whenever `p.WellFormed`. -/
theorem violatedAxiomsForPure_niaValid {p : PureKey V} (hp : p.WellFormed) (μ : ExtVar V → ℤ) :
    ∀ ψ ∈ violatedAxiomsForPure p μ, ψ.NIAValid := by
  intro ψ hψ
  exact allAxiomsForPure_niaValid hp μ ψ (List.mem_of_mem_filter hψ)

/-- Every axiom in `violatedAxiomsForPure p μ` is genuinely falsified by `μ`. -/
theorem violatedAxiomsForPure_falsified {p : PureKey V} {μ : ExtVar V → ℤ}
    {ψ : Formula (ExtVar V)} (hψ : ψ ∈ violatedAxiomsForPure p μ) :
    ¬ ψ.eval μ := by
  have hf := (List.mem_filter.1 hψ).2
  simp only [Bool.not_eq_true'] at hf
  exact (Formula.evalB_eq_false_iff μ ψ).1 hf

/-- Strict spurious-model exclusion theorem: whenever a well-formed pure `p` disagrees with its
NIA semantics under `μ` (with nonzero divisor if `p` is `ediv`/`emod`),
`violatedAxiomsForPure p μ` contains an axiom falsified by `μ`. -/
theorem violatedAxiomsForPure_nonempty_and_refutes {p : PureKey V} (hp : p.WellFormed)
    {μ : ExtVar V → ℤ} (hdiv : p.DivisorNonzeroAt μ)
    (hfail : μ (.inr p) ≠ p.eval (origPart μ)) :
    ∃ ψ ∈ violatedAxiomsForPure p μ, ¬ ψ.eval μ := by
  cases p with
  | pow x k =>
      have hk : 2 ≤ k := (PureKey.wellFormed_pow x k).1 hp
      have hk1 : 1 ≤ k := by omega
      have hfail' : μ (.inr (.pow x k)) ≠ μ (.inl x) ^ k := by
        simpa using hfail
      refine ⟨powEqAxiom x k (μ (.inl x)), ?_, ?_⟩
      · refine List.mem_filter.2 ⟨?_, ?_⟩
        · simp [allAxiomsForPure, powAxioms]
        · have hnot := powEqAxiom_refutes_spurious hk1 rfl hfail'
          have hf := (Formula.evalB_eq_false_iff μ _).2 hnot
          simp [hf]
      · exact powEqAxiom_refutes_spurious hk1 rfl hfail'
  | mulPow x y k l =>
      have hfail' : μ (.inr (.mulPow x y k l)) ≠ μ (.inl x) ^ k * μ (.inl y) ^ l := by
        simpa using hfail
      refine ⟨mulPowEqPointAxiom x y k l (μ (.inl x)) (μ (.inl y)), ?_, ?_⟩
      · refine List.mem_filter.2 ⟨?_, ?_⟩
        · simp [allAxiomsForPure, mulPowAxioms]
        · have hnot := mulPowEqPointAxiom_refutes_spurious rfl rfl hfail'
          have hf := (Formula.evalB_eq_false_iff μ _).2 hnot
          simp [hf]
      · exact mulPowEqPointAxiom_refutes_spurious rfl rfl hfail'
  | ediv x y =>
      have hy : μ (.inl y) ≠ 0 := (PureKey.divisorNonzeroAt_ediv μ x y).1 hdiv
      have hfail' : μ (.inr (.ediv x y)) ≠ μ (.inl x) / μ (.inl y) := by
        simpa using hfail
      refine ⟨divFixDivisorAxiom x y (μ (.inl y)), ?_, ?_⟩
      · refine List.mem_filter.2 ⟨?_, ?_⟩
        · simp [allAxiomsForPure, divAxioms, hy]
        · have hnot := divFixDivisorAxiom_refutes_spurious rfl hfail'
          have hf := (Formula.evalB_eq_false_iff μ _).2 hnot
          simp [hf]
      · exact divFixDivisorAxiom_refutes_spurious rfl hfail'
  | emod x y =>
      have hy : μ (.inl y) ≠ 0 := (PureKey.divisorNonzeroAt_emod μ x y).1 hdiv
      have hfail' : μ (.inr (.emod x y)) ≠ μ (.inl x) % μ (.inl y) := by
        simpa using hfail
      refine ⟨modFixDivisorAxiom x y (μ (.inl y)), ?_, ?_⟩
      · refine List.mem_filter.2 ⟨?_, ?_⟩
        · simp [allAxiomsForPure, modAxioms, hy]
        · have hnot := modFixDivisorAxiom_refutes_spurious rfl hfail'
          have hf := (Formula.evalB_eq_false_iff μ _).2 hnot
          simp [hf]
      · exact modFixDivisorAxiom_refutes_spurious rfl hfail'

end SyntacticAxioms

end Papers.arxiv_2608_04835

end
