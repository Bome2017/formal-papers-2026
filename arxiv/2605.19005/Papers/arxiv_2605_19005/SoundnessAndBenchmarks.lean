module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiantan Hong, Rupanshu Soi, Yihong Zhang,
   Alex Aiken, "Rewrite System Showdown: Stochastic Search vs. EqSat", arXiv:2605.19005,
   https://arxiv.org/abs/2605.19005. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2605_19005.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Soundness of Partial Rewrite Rules, Integration Costs, and Benchmark Identities

Formalization of Sections 3.2, 3.3, 3.5, and the directionality/unsoundness discussion in
Section 4 (`main.tex:343-465, 549-585, 605-608`) of Hong, Soi, Zhang, and Aiken,
*Rewrite System Showdown: Stochastic Search vs. EqSat* (`arXiv:2605.19005`).

## Main definitions

- `ArithExpr`, `ArithExpr.eval`, `ArithExpr.dom`: algebraic expressions with genuine partial
  division semantics (`Option ℝ`, returning `none` on division by zero, `main.tex:359-361`).
- `CancelRulesStep`: contextual rewrite system comprising `cancel` (guarded syntactically by
  `b ≠ 0`), `e - e ⇒ 0`, `0 / e ⇒ 0`, `1 * e ⇒ e`, and `e / 1 ⇒ e` (`main.tex:356, 372-375`).
- `IntegExpr`, `eqSatIntegCost`, `stochIntegCost`: integration/differentiation expression trees
  and the two cost functions from Section 3.3 (`main.tex:412-417`).

## Main results

- `trig_identity_example`: `sin x ^ 4 - cos x ^ 4 + 1 = 2 * sin x ^ 2` (`main.tex:345`).
- `dom_recipRHS_ssubset_dom_recipLHS` and `recip_syntactic_guard_unsound`: `recip` shrinks the
  domain and breaks soundness even under its syntactic `b ≠ 0` guard (`main.tex:355, 362-366`).
- `dom_cancelLHS_ssubset_dom_cancelRHS`, `cancel_forward_sound`,
  `cancelRules_forward_refinement_sound`, `cancelRules_not_refines_one_zero`, and
  `cancelRules_eqsat_derives_one_eq_zero`: `cancel` enlarges the domain, is unconditionally
  refinement-sound in directed stochastic search (`const 1` can never reach `const 0`), yet
  induces `1 ≈ 0` in EqSat's symmetric congruence closure (`main.tex:356, 367-375, 606-607`).
- `div_self_forward_sound` and `div_self_eqsat_derives_one_eq_zero`: the same directed-vs-EqSat
  separation for `x / x ⇒ 1` (`main.tex:607`).
- `integ_example_x_cos`, `integ_example_usub`, `eqSatIntegCost_linearity`, and
  `stochIntegCost_linearity_lt`: Section 3.3 integration identities and exact cost-change
  theorems for linearity of integration (`main.tex:409, 413-417, 447-449`).
- `halide_ineq_int` and `halide_ineq_real`: `max i 2 < max (i + 3) 3` (`main.tex:579`).
-/

public section

namespace Papers.arxiv_2605_19005

/-! ### Section 3.2: Trigonometric identity (`main.tex:345`) -/

/-- Trigonometric simplification benchmark identity (`main.tex:345`):
`sin^4 x - cos^4 x + 1 = 2 sin^2 x` for all `x : ℝ`. -/
public theorem trig_identity_example (x : ℝ) :
    Real.sin x ^ 4 - Real.cos x ^ 4 + 1 = 2 * Real.sin x ^ 2 := by
  have hpyth : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq x]
  have hpow4 : Real.cos x ^ 4 = (1 - Real.sin x ^ 2) ^ 2 := by
    calc
      Real.cos x ^ 4 = (Real.cos x ^ 2) ^ 2 := by ring
      _ = (1 - Real.sin x ^ 2) ^ 2 := by rw [hpyth]
  rw [hpow4]
  ring

/-! ### Section 3.2 & Section 4: Partial semantics and unsoundness (`main.tex:351-375, 605-608`) -/

/-- Algebraic expression syntax for partial-semantics analysis of division rewrite rules
(`main.tex:354-375`). -/
public inductive ArithExpr : Type
  | const (r : ℝ)
  | var (name : String)
  | add (e₁ e₂ : ArithExpr)
  | sub (e₁ e₂ : ArithExpr)
  | mul (e₁ e₂ : ArithExpr)
  | div (e₁ e₂ : ArithExpr)

/-- Partial real-valued semantics of `ArithExpr`: returns `none` whenever a division by `0`
occurs, and `some v` otherwise (`main.tex:360`). -/
public noncomputable def ArithExpr.eval (ρ : String → ℝ) : ArithExpr → Option ℝ
  | .const r => some r
  | .var name => some (ρ name)
  | .add e₁ e₂ =>
    match e₁.eval ρ, e₂.eval ρ with
    | some v₁, some v₂ => some (v₁ + v₂)
    | _, _ => none
  | .sub e₁ e₂ =>
    match e₁.eval ρ, e₂.eval ρ with
    | some v₁, some v₂ => some (v₁ - v₂)
    | _, _ => none
  | .mul e₁ e₂ =>
    match e₁.eval ρ, e₂.eval ρ with
    | some v₁, some v₂ => some (v₁ * v₂)
    | _, _ => none
  | .div e₁ e₂ => by
    classical
    exact match e₁.eval ρ, e₂.eval ρ with
    | some v₁, some v₂ => if v₂ = 0 then none else some (v₁ / v₂)
    | _, _ => none

/-- Semantic domain of `e`: the set of variable assignments `ρ` on which `e.eval ρ` is defined
(`main.tex:360`). -/
public def ArithExpr.dom (e : ArithExpr) : Set (String → ℝ) :=
  {ρ | (e.eval ρ).isSome}

/-- Evaluation of a constant expression. -/
@[simp] public theorem ArithExpr.eval_const (ρ : String → ℝ) (r : ℝ) :
    (ArithExpr.const r).eval ρ = some r := by rfl

/-- Evaluation of a variable expression. -/
@[simp] public theorem ArithExpr.eval_var (ρ : String → ℝ) (name : String) :
    (ArithExpr.var name).eval ρ = some (ρ name) := by rfl

/-- Evaluation of a subtraction expression. -/
public theorem ArithExpr.eval_sub (ρ : String → ℝ) (e₁ e₂ : ArithExpr) :
    (ArithExpr.sub e₁ e₂).eval ρ =
      match e₁.eval ρ, e₂.eval ρ with
      | some v₁, some v₂ => some (v₁ - v₂)
      | _, _ => none := by rfl

/-- Evaluation of a multiplication expression. -/
public theorem ArithExpr.eval_mul (ρ : String → ℝ) (e₁ e₂ : ArithExpr) :
    (ArithExpr.mul e₁ e₂).eval ρ =
      match e₁.eval ρ, e₂.eval ρ with
      | some v₁, some v₂ => some (v₁ * v₂)
      | _, _ => none := by rfl

/-- Evaluation of a division expression when both operands are defined. -/
public theorem ArithExpr.eval_div_of_some {ρ : String → ℝ} {e₁ e₂ : ArithExpr} {v₁ v₂ : ℝ}
    (h₁ : e₁.eval ρ = some v₁) (h₂ : e₂.eval ρ = some v₂) :
    (ArithExpr.div e₁ e₂).eval ρ = if v₂ = 0 then none else some (v₁ / v₂) := by
  classical
  simp [ArithExpr.eval, h₁, h₂]

/-- Characterizes when `(ArithExpr.div e₁ e₂).eval ρ = some v`. -/
public theorem ArithExpr.eval_div_eq_some_iff {ρ : String → ℝ} {e₁ e₂ : ArithExpr} {v : ℝ} :
    (ArithExpr.div e₁ e₂).eval ρ = some v ↔
      ∃ v₁ v₂, e₁.eval ρ = some v₁ ∧ e₂.eval ρ = some v₂ ∧ v₂ ≠ 0 ∧ v = v₁ / v₂ := by
  classical
  simp only [ArithExpr.eval]
  cases h₁ : e₁.eval ρ with
  | none => simp
  | some v₁ =>
    cases h₂ : e₂.eval ρ with
    | none => simp
    | some v₂ =>
      by_cases hv : v₂ = 0 <;> simp [hv, eq_comm]

/-- Left-hand side `b / a` of rule `recip` (`main.tex:355`). -/
public def recipLHS (a b : ArithExpr) : ArithExpr := .div b a

/-- Right-hand side `1 / (a / b)` of rule `recip` (`main.tex:355`). -/
public def recipRHS (a b : ArithExpr) : ArithExpr := .div (.const 1) (.div a b)

/-- Left-hand side `(a * b) / (c * b)` of rule `cancel` (`main.tex:356`). -/
public def cancelLHS (a b c : ArithExpr) : ArithExpr := .div (.mul a b) (.mul c b)

/-- Right-hand side `a / c` of rule `cancel` (`main.tex:356`). -/
public def cancelRHS (a c : ArithExpr) : ArithExpr := .div a c

/-- Exact domain inclusion for `recip` (`main.tex:363`):
`dom (RHS recip) ⊂ dom (LHS recip)` on symbolic variables `a, b`. -/
public theorem dom_recipRHS_ssubset_dom_recipLHS :
    (recipRHS (.var "a") (.var "b")).dom ⊂ (recipLHS (.var "a") (.var "b")).dom := by
  constructor
  · intro ρ hρ
    rw [ArithExpr.dom, Set.mem_ofPred_eq, Option.isSome_iff_exists] at hρ ⊢
    rcases hρ with ⟨v, hv⟩
    rw [recipRHS, ArithExpr.eval_div_eq_some_iff] at hv
    rcases hv with ⟨_, w, _, hdiv, hw_ne, _⟩
    rw [ArithExpr.eval_div_eq_some_iff] at hdiv
    rcases hdiv with ⟨va, vb, hva, hvb, hvb_ne, rfl⟩
    have hva_ne : va ≠ 0 := by
      intro hzero
      apply hw_ne
      simp [hzero]
    refine ⟨vb / va, ?_⟩
    rw [recipLHS, ArithExpr.eval_div_eq_some_iff]
    exact ⟨vb, va, hvb, hva, hva_ne, rfl⟩
  · intro hsub
    let ρ : String → ℝ := fun s ↦ if s = "a" then 1 else 0
    have hmem : ρ ∈ (recipLHS (.var "a") (.var "b")).dom := by
      rw [ArithExpr.dom, Set.mem_ofPred_eq, Option.isSome_iff_exists]
      refine ⟨0, ?_⟩
      rw [recipLHS, ArithExpr.eval_div_eq_some_iff]
      refine ⟨0, 1, ?_, ?_, one_ne_zero, by norm_num⟩
      · simp [ρ]
      · simp [ρ]
    have hmemR := hsub hmem
    rw [ArithExpr.dom, Set.mem_ofPred_eq, Option.isSome_iff_exists] at hmemR
    rcases hmemR with ⟨v, hv⟩
    rw [recipRHS, ArithExpr.eval_div_eq_some_iff] at hv
    rcases hv with ⟨_, w, _, hdiv, _, _⟩
    rw [ArithExpr.eval_div_eq_some_iff] at hdiv
    rcases hdiv with ⟨_, vb, _, hvb, hvb_ne, _⟩
    simp [ρ] at hvb
    exact hvb_ne hvb.symm

/-- Unsoundness of syntactically guarded `recip` (`main.tex:362-366`): taking `a = 1` and
`b = x - x`, `b` is syntactically nonzero (`b ≠ const 0`), yet `recipLHS a b` evaluates to
`some 0` in every environment while `recipRHS a b` is undefined (`none`). -/
public theorem recip_syntactic_guard_unsound :
    let a := ArithExpr.const 1
    let b := ArithExpr.sub (.var "x") (.var "x")
    b ≠ .const 0 ∧
      ∀ ρ : String → ℝ, (recipLHS a b).eval ρ = some 0 ∧ (recipRHS a b).eval ρ = none := by
  intro a b
  refine ⟨?_, fun ρ ↦ ?_⟩
  · intro h
    simp only [b] at h
    cases h
  · have hb : b.eval ρ = some 0 := by
      simp [b, ArithExpr.eval_sub]
    constructor
    · rw [recipLHS, ArithExpr.eval_div_of_some hb (ArithExpr.eval_const ρ 1)]
      simp
    · classical
      simp only [recipRHS, ArithExpr.eval]
      rw [ArithExpr.eval_const, hb]
      simp

/-- Exact domain characterization of `cancelLHS (var "a") (var "b") (var "c")`:
both `b ≠ 0` and `c ≠ 0` are required (clarifying `main.tex:361`, which omits `c ≠ 0`). -/
public theorem mem_dom_cancelLHS_iff (ρ : String → ℝ) :
    ρ ∈ (cancelLHS (.var "a") (.var "b") (.var "c")).dom ↔ ρ "b" ≠ 0 ∧ ρ "c" ≠ 0 := by
  rw [ArithExpr.dom, Set.mem_ofPred_eq, Option.isSome_iff_exists]
  constructor
  · rintro ⟨v, hv⟩
    rw [cancelLHS, ArithExpr.eval_div_eq_some_iff] at hv
    rcases hv with ⟨_, v₂, _, hmul, hv₂_ne, _⟩
    simp only [ArithExpr.eval_mul, ArithExpr.eval_var, Option.some.injEq] at hmul
    rw [← hmul] at hv₂_ne
    exact ⟨right_ne_zero_of_mul hv₂_ne, left_ne_zero_of_mul hv₂_ne⟩
  · rintro ⟨hb, hc⟩
    refine ⟨(ρ "a" * ρ "b") / (ρ "c" * ρ "b"), ?_⟩
    rw [cancelLHS, ArithExpr.eval_div_eq_some_iff]
    exact ⟨ρ "a" * ρ "b", ρ "c" * ρ "b", by simp [ArithExpr.eval_mul],
      by simp [ArithExpr.eval_mul], mul_ne_zero hc hb, rfl⟩

/-- Concrete witness for the Formalization Note on `main.tex:361`: when `a = 1, b = 1, c = 0`,
`b ≠ 0` holds yet `cancelLHS` is undefined because `c * b = 0`. -/
public theorem cancelLHS_undef_when_c_zero :
    let ρ : String → ℝ := fun s ↦ if s = "c" then 0 else 1
    ρ "b" ≠ 0 ∧ (cancelLHS (.var "a") (.var "b") (.var "c")).eval ρ = none := by
  intro ρ
  refine ⟨by simp [ρ], ?_⟩
  have hnot : ρ ∉ (cancelLHS (.var "a") (.var "b") (.var "c")).dom := by
    rw [mem_dom_cancelLHS_iff]
    simp [ρ]
  rw [ArithExpr.dom, Set.mem_ofPred_eq, Option.not_isSome_iff_eq_none] at hnot
  exact hnot

/-- Exact domain inclusion for `cancel` (`main.tex:368`):
`dom (LHS cancel) ⊂ dom (RHS cancel)` on symbolic variables `a, b, c`. -/
public theorem dom_cancelLHS_ssubset_dom_cancelRHS :
    (cancelLHS (.var "a") (.var "b") (.var "c")).dom ⊂
      (cancelRHS (.var "a") (.var "c")).dom := by
  constructor
  · intro ρ hρ
    rw [mem_dom_cancelLHS_iff] at hρ
    rw [ArithExpr.dom, Set.mem_ofPred_eq, Option.isSome_iff_exists]
    refine ⟨ρ "a" / ρ "c", ?_⟩
    rw [cancelRHS, ArithExpr.eval_div_eq_some_iff]
    exact ⟨ρ "a", ρ "c", rfl, rfl, hρ.2, rfl⟩
  · intro hsub
    let ρ : String → ℝ := fun s ↦ if s = "b" then 0 else 1
    have hR : ρ ∈ (cancelRHS (.var "a") (.var "c")).dom := by
      rw [ArithExpr.dom, Set.mem_ofPred_eq, Option.isSome_iff_exists]
      refine ⟨1, ?_⟩
      rw [cancelRHS, ArithExpr.eval_div_eq_some_iff]
      exact ⟨1, 1, by simp [ρ], by simp [ρ], one_ne_zero, by norm_num⟩
    have hL := (mem_dom_cancelLHS_iff ρ).mp (hsub hR)
    simp [ρ] at hL

/-- **Forward refinement soundness of `cancel` (`main.tex:367-371`)**: whenever
`(a * b) / (c * b)` evaluates to `some v`, `a / c` is also defined and evaluates to `some v`. -/
public theorem cancel_forward_sound (ρ : String → ℝ) (a b c : ArithExpr) (v : ℝ)
    (h : (cancelLHS a b c).eval ρ = some v) : (cancelRHS a c).eval ρ = some v := by
  rw [cancelLHS, ArithExpr.eval_div_eq_some_iff] at h
  rcases h with ⟨v₁, v₂, hm₁, hm₂, hv₂_ne, rfl⟩
  rw [ArithExpr.eval_mul] at hm₁ hm₂
  cases ha : a.eval ρ with
  | none => simp [ha] at hm₁
  | some va =>
    cases hb : b.eval ρ with
    | none => simp [ha, hb] at hm₁
    | some vb =>
      cases hc : c.eval ρ with
      | none => simp [hc] at hm₂
      | some vc =>
        simp only [ha, hb, Option.some.injEq] at hm₁
        simp only [hc, hb, Option.some.injEq] at hm₂
        subst hm₁; subst hm₂
        have hvc : vc ≠ 0 := left_ne_zero_of_mul hv₂_ne
        have hvb : vb ≠ 0 := right_ne_zero_of_mul hv₂_ne
        rw [cancelRHS, ArithExpr.eval_div_eq_some_iff]
        refine ⟨va, vc, ha, hc, hvc, ?_⟩
        exact mul_div_mul_right va vc hvb

/-- **Forward refinement soundness of `x / x ⇒ 1` (`main.tex:607`)**: whenever `e / e` evaluates to
`some v`, `v = 1 = (const 1).eval ρ`. -/
public theorem div_self_forward_sound (ρ : String → ℝ) (e : ArithExpr) (v : ℝ)
    (h : (ArithExpr.div e e).eval ρ = some v) : (ArithExpr.const 1).eval ρ = some v := by
  rw [ArithExpr.eval_div_eq_some_iff] at h
  rcases h with ⟨v₁, v₂, h₁, h₂, hv₂_ne, rfl⟩
  rw [h₁] at h₂
  injection h₂ with heq
  subst heq
  simp [div_self hv₂_ne]

/-- Contextual one-step rewrite relation combining syntactically guarded `cancel` with the sound
algebraic rules `e - e ⇒ 0`, `0 / e ⇒ 0`, `1 * e ⇒ e`, and `e / 1 ⇒ e` (`main.tex:356, 372-375`). -/
public inductive CancelRulesStep : ArithExpr → ArithExpr → Prop
  | cancel (a b c : ArithExpr) (hb : b ≠ .const 0) :
      CancelRulesStep (cancelLHS a b c) (cancelRHS a c)
  | subSelf (e : ArithExpr) :
      CancelRulesStep (.sub e e) (.const 0)
  | zeroDiv (e : ArithExpr) :
      CancelRulesStep (.div (.const 0) e) (.const 0)
  | mulOneLeft (e : ArithExpr) :
      CancelRulesStep (.mul (.const 1) e) e
  | divOne (e : ArithExpr) :
      CancelRulesStep (.div e (.const 1)) e
  | addLeft {e₁ e₁' e₂ : ArithExpr} :
      CancelRulesStep e₁ e₁' → CancelRulesStep (.add e₁ e₂) (.add e₁' e₂)
  | addRight {e₁ e₂ e₂' : ArithExpr} :
      CancelRulesStep e₂ e₂' → CancelRulesStep (.add e₁ e₂) (.add e₁ e₂')
  | subLeft {e₁ e₁' e₂ : ArithExpr} :
      CancelRulesStep e₁ e₁' → CancelRulesStep (.sub e₁ e₂) (.sub e₁' e₂)
  | subRight {e₁ e₂ e₂' : ArithExpr} :
      CancelRulesStep e₂ e₂' → CancelRulesStep (.sub e₁ e₂) (.sub e₁ e₂')
  | mulLeft {e₁ e₁' e₂ : ArithExpr} :
      CancelRulesStep e₁ e₁' → CancelRulesStep (.mul e₁ e₂) (.mul e₁' e₂)
  | mulRight {e₁ e₂ e₂' : ArithExpr} :
      CancelRulesStep e₂ e₂' → CancelRulesStep (.mul e₁ e₂) (.mul e₁ e₂')
  | divLeft {e₁ e₁' e₂ : ArithExpr} :
      CancelRulesStep e₁ e₁' → CancelRulesStep (.div e₁ e₂) (.div e₁' e₂)
  | divRight {e₁ e₂ e₂' : ArithExpr} :
      CancelRulesStep e₂ e₂' → CancelRulesStep (.div e₁ e₂) (.div e₁ e₂')

/-- Every single step of `CancelRulesStep` is forward refinement-sound. -/
public theorem cancelRulesStep_forward_sound {s t : ArithExpr} (hstep : CancelRulesStep s t) :
    ∀ (ρ : String → ℝ) (v : ℝ), s.eval ρ = some v → t.eval ρ = some v := by
  induction hstep with
  | cancel a b c _ => exact fun ρ v h ↦ cancel_forward_sound ρ a b c v h
  | subSelf e =>
    intro ρ v h
    rw [ArithExpr.eval_sub] at h
    cases he : e.eval ρ with
    | none => simp [he] at h
    | some ve =>
      simp only [he, Option.some.injEq] at h
      subst h
      simp
  | zeroDiv e =>
    intro ρ v h
    rw [ArithExpr.eval_div_eq_some_iff] at h
    rcases h with ⟨v₁, v₂, h₁, _, _, rfl⟩
    simp only [ArithExpr.eval_const, Option.some.injEq] at h₁
    subst h₁
    simp
  | mulOneLeft e =>
    intro ρ v h
    rw [ArithExpr.eval_mul] at h
    cases he : e.eval ρ with
    | none => simp [he] at h
    | some ve =>
      simp only [ArithExpr.eval_const, he, one_mul, Option.some.injEq] at h
      subst h
      rfl
  | divOne e =>
    intro ρ v h
    rw [ArithExpr.eval_div_eq_some_iff] at h
    rcases h with ⟨v₁, v₂, h₁, h₂, _, rfl⟩
    simp only [ArithExpr.eval_const, Option.some.injEq] at h₂
    subst h₂
    simpa using h₁
  | @addLeft e₁ e₁' e₂ _ ih =>
    intro ρ v h
    simp only [ArithExpr.eval] at h ⊢
    cases h₁ : e₁.eval ρ with
    | none => simp [h₁] at h
    | some v₁ =>
      cases h₂ : e₂.eval ρ with
      | none => simp [h₁, h₂] at h
      | some v₂ =>
        simp only [h₁, h₂] at h
        rw [ih ρ v₁ h₁]
        exact h
  | @addRight e₁ e₂ e₂' _ ih =>
    intro ρ v h
    simp only [ArithExpr.eval] at h ⊢
    cases h₁ : e₁.eval ρ with
    | none => simp [h₁] at h
    | some v₁ =>
      cases h₂ : e₂.eval ρ with
      | none => simp [h₁, h₂] at h
      | some v₂ =>
        simp only [h₁, h₂] at h
        rw [ih ρ v₂ h₂]
        exact h
  | @subLeft e₁ e₁' e₂ _ ih =>
    intro ρ v h
    simp only [ArithExpr.eval] at h ⊢
    cases h₁ : e₁.eval ρ with
    | none => simp [h₁] at h
    | some v₁ =>
      cases h₂ : e₂.eval ρ with
      | none => simp [h₁, h₂] at h
      | some v₂ =>
        simp only [h₁, h₂] at h
        rw [ih ρ v₁ h₁]
        exact h
  | @subRight e₁ e₂ e₂' _ ih =>
    intro ρ v h
    simp only [ArithExpr.eval] at h ⊢
    cases h₁ : e₁.eval ρ with
    | none => simp [h₁] at h
    | some v₁ =>
      cases h₂ : e₂.eval ρ with
      | none => simp [h₁, h₂] at h
      | some v₂ =>
        simp only [h₁, h₂] at h
        rw [ih ρ v₂ h₂]
        exact h
  | @mulLeft e₁ e₁' e₂ _ ih =>
    intro ρ v h
    simp only [ArithExpr.eval] at h ⊢
    cases h₁ : e₁.eval ρ with
    | none => simp [h₁] at h
    | some v₁ =>
      cases h₂ : e₂.eval ρ with
      | none => simp [h₁, h₂] at h
      | some v₂ =>
        simp only [h₁, h₂] at h
        rw [ih ρ v₁ h₁]
        exact h
  | @mulRight e₁ e₂ e₂' _ ih =>
    intro ρ v h
    simp only [ArithExpr.eval] at h ⊢
    cases h₁ : e₁.eval ρ with
    | none => simp [h₁] at h
    | some v₁ =>
      cases h₂ : e₂.eval ρ with
      | none => simp [h₁, h₂] at h
      | some v₂ =>
        simp only [h₁, h₂] at h
        rw [ih ρ v₂ h₂]
        exact h
  | divLeft _ ih =>
    intro ρ v h
    rw [ArithExpr.eval_div_eq_some_iff] at h ⊢
    rcases h with ⟨v₁, v₂, h₁, h₂, hv₂, rfl⟩
    exact ⟨v₁, v₂, ih ρ v₁ h₁, h₂, hv₂, rfl⟩
  | divRight _ ih =>
    intro ρ v h
    rw [ArithExpr.eval_div_eq_some_iff] at h ⊢
    rcases h with ⟨v₁, v₂, h₁, h₂, hv₂, rfl⟩
    exact ⟨v₁, v₂, h₁, ih ρ v₂ h₂, hv₂, rfl⟩

/-- **Stochastic Search Soundness under `cancel` (`main.tex:367, 606`)**: any multi-step directed
refinement `Refines CancelRulesStep s t` preserves every defined evaluation. -/
public theorem cancelRules_forward_refinement_sound {s t : ArithExpr}
    (h : Refines CancelRulesStep s t) :
    ∀ (ρ : String → ℝ) (v : ℝ), s.eval ρ = some v → t.eval ρ = some v := by
  rw [refines_iff] at h
  induction h with
  | refl => exact fun _ _ hv ↦ hv
  | tail _ hstep ih => exact fun ρ v hv ↦ cancelRulesStep_forward_sound hstep ρ v (ih ρ v hv)

/-- **Stochastic Search Cannot Derive `1 →* 0` (`main.tex:367-371, 606`)**: directed rewriting
under `CancelRulesStep` never rewrites `const 1` to `const 0`. -/
public theorem cancelRules_not_refines_one_zero :
    ¬ Refines CancelRulesStep (.const 1) (.const 0) := by
  intro href
  have h := cancelRules_forward_refinement_sound href (fun _ ↦ 0) 1 rfl
  simp only [ArithExpr.eval_const, Option.some.injEq] at h
  norm_num at h

/-- **EqSat Unsoundness Proof of `1 = 0` (`main.tex:372-375`)**: in the symmetric-transitive
congruence closure (`RewriteEquiv CancelRulesStep`), reversing `cancel` derives `const 1 ≈ const 0`
via `1 ⇐ 1/1 ⇐ (1*(x-x))/(1*(x-x)) ⇒ (x-x)/(x-x) ⇒ 0/(x-x) ⇒ 0`. -/
public theorem cancelRules_eqsat_derives_one_eq_zero :
    RewriteEquiv CancelRulesStep (.const 1) (.const 0) := by
  let b : ArithExpr := .sub (.var "x") (.var "x")
  have hb : b ≠ .const 0 := by intro h; simp only [b] at h; cases h
  have h1 : RewriteEquiv CancelRulesStep (.div (.const 1) (.const 1)) (.const 1) :=
    rewriteEquiv_rel (CancelRulesStep.divOne (.const 1))
  have h2 : RewriteEquiv CancelRulesStep (cancelLHS (.const 1) b (.const 1))
      (cancelRHS (.const 1) (.const 1)) :=
    rewriteEquiv_rel (CancelRulesStep.cancel (.const 1) b (.const 1) hb)
  have h3 : RewriteEquiv CancelRulesStep (cancelLHS (.const 1) b (.const 1))
      (.div b (.mul (.const 1) b)) :=
    rewriteEquiv_rel (CancelRulesStep.divLeft (CancelRulesStep.mulOneLeft b))
  have h4 : RewriteEquiv CancelRulesStep (.div b (.mul (.const 1) b)) (.div b b) :=
    rewriteEquiv_rel (CancelRulesStep.divRight (CancelRulesStep.mulOneLeft b))
  have h5 : RewriteEquiv CancelRulesStep (.div b b) (.div (.const 0) b) :=
    rewriteEquiv_rel (CancelRulesStep.divLeft (CancelRulesStep.subSelf (.var "x")))
  have h6 : RewriteEquiv CancelRulesStep (.div (.const 0) b) (.const 0) :=
    rewriteEquiv_rel (CancelRulesStep.zeroDiv b)
  exact rewriteEquiv_trans (rewriteEquiv_symm h1)
    (rewriteEquiv_trans (rewriteEquiv_symm h2)
      (rewriteEquiv_trans h3 (rewriteEquiv_trans h4 (rewriteEquiv_trans h5 h6))))

/-- **Strict Separation of Refinement vs. Equivalence (`main.tex:606`)**: `CancelRulesStep`
witnesses a ruleset on which `RewriteEquiv` strictly exceeds `Refines`. -/
public theorem refines_strict_subrelation_rewriteEquiv :
    ∃ (R : ArithExpr → ArithExpr → Prop) (s t : ArithExpr),
      RewriteEquiv R s t ∧ ¬ Refines R s t :=
  ⟨CancelRulesStep, .const 1, .const 0,
    cancelRules_eqsat_derives_one_eq_zero, cancelRules_not_refines_one_zero⟩

/-- Minimal ruleset for Section 4 (`main.tex:607`): `x / x ⇒ 1`, `x - x ⇒ 0`, `0 / y ⇒ 0`. -/
public inductive DivSelfRulesStep : ArithExpr → ArithExpr → Prop
  | divSelf (e : ArithExpr) : DivSelfRulesStep (.div e e) (.const 1)
  | subSelf (e : ArithExpr) : DivSelfRulesStep (.sub e e) (.const 0)
  | zeroDiv (e : ArithExpr) : DivSelfRulesStep (.div (.const 0) e) (.const 0)
  | divLeft {e₁ e₁' e₂ : ArithExpr} :
      DivSelfRulesStep e₁ e₁' → DivSelfRulesStep (.div e₁ e₂) (.div e₁' e₂)

/-- Every directed refinement under `DivSelfRulesStep` (`x / x ⇒ 1`, `main.tex:607`) is sound,
so stochastic search cannot derive `const 1 →* const 0`. -/
public theorem divSelfRules_not_refines_one_zero :
    ¬ Refines DivSelfRulesStep (.const 1) (.const 0) := by
  have hstep : ∀ {s t : ArithExpr}, DivSelfRulesStep s t →
      ∀ (ρ : String → ℝ) (v : ℝ), s.eval ρ = some v → t.eval ρ = some v := by
    intro s t h
    induction h with
    | divSelf e => exact fun ρ v hv ↦ div_self_forward_sound ρ e v hv
    | subSelf e =>
      intro ρ v hv
      rw [ArithExpr.eval_sub] at hv
      cases he : e.eval ρ with
      | none => simp [he] at hv
      | some ve =>
        simp only [he, Option.some.injEq] at hv
        subst hv; simp
    | zeroDiv e =>
      intro ρ v hv
      rw [ArithExpr.eval_div_eq_some_iff] at hv
      rcases hv with ⟨v₁, _, h₁, _, _, rfl⟩
      simp only [ArithExpr.eval_const, Option.some.injEq] at h₁
      subst h₁; simp
    | divLeft _ ih =>
      intro ρ v hv
      rw [ArithExpr.eval_div_eq_some_iff] at hv ⊢
      rcases hv with ⟨v₁, v₂, h₁, h₂, hv₂, rfl⟩
      exact ⟨v₁, v₂, ih ρ v₁ h₁, h₂, hv₂, rfl⟩
  have hsound : ∀ {s t : ArithExpr}, Relation.ReflTransGen DivSelfRulesStep s t →
      ∀ (ρ : String → ℝ) (v : ℝ), s.eval ρ = some v → t.eval ρ = some v := by
    intro s t hrel
    induction hrel with
    | refl => exact fun _ _ hv ↦ hv
    | tail _ hs ih => exact fun ρ v hv ↦ hstep hs ρ v (ih ρ v hv)
  intro href
  rw [refines_iff] at href
  have h01 := hsound href (fun _ ↦ 0) 1 rfl
  simp only [ArithExpr.eval_const, Option.some.injEq] at h01
  norm_num at h01

/-- EqSat's symmetric closure of `x / x ⇒ 1` (`main.tex:607`) derives `const 1 ≈ const 0` in
3 steps (`1 ⇐ (x - x)/(x - x) ⇒ 0/(x - x) ⇒ 0`, `main.tex:374`). -/
public theorem divSelfRules_eqsat_derives_one_eq_zero :
    RewriteEquiv DivSelfRulesStep (.const 1) (.const 0) := by
  let b : ArithExpr := .sub (.var "x") (.var "x")
  have h1 : RewriteEquiv DivSelfRulesStep (.div b b) (.const 1) :=
    rewriteEquiv_rel (DivSelfRulesStep.divSelf b)
  have h2 : RewriteEquiv DivSelfRulesStep (.div b b) (.div (.const 0) b) :=
    rewriteEquiv_rel (DivSelfRulesStep.divLeft (DivSelfRulesStep.subSelf (.var "x")))
  have h3 : RewriteEquiv DivSelfRulesStep (.div (.const 0) b) (.const 0) :=
    rewriteEquiv_rel (DivSelfRulesStep.zeroDiv b)
  exact rewriteEquiv_trans (rewriteEquiv_symm h1) (rewriteEquiv_trans h2 h3)

/-! ### Section 3.3: Indefinite integration identities and cost functions (`main.tex:405-465`) -/

/-- Indefinite integration benchmark identity (`main.tex:409`):
`d/dx (x sin x + cos x) = x cos x`. -/
public theorem integ_example_x_cos (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * Real.sin t + Real.cos t) (x * Real.cos x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t * Real.sin t) (1 * Real.sin x + x * Real.cos x) x :=
    (hasDerivAt_id x).mul (Real.hasDerivAt_sin x)
  have h2 : HasDerivAt Real.cos (-Real.sin x) x := Real.hasDerivAt_cos x
  convert h1.add h2 using 1
  ring

/-- Indefinite integration u-substitution example (`main.tex:447-449`):
`d/dx (-(1/3) cos (x^3)) = x^2 sin (x^3)`. -/
public theorem integ_example_usub (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -(1 / 3 : ℝ) * Real.cos (t ^ 3)) (x ^ 2 * Real.sin (x ^ 3)) x := by
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x := by
    simpa using hasDerivAt_pow 3 x
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (t ^ 3)) (-Real.sin (x ^ 3) * (3 * x ^ 2)) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (x ^ 3)).comp x hpow
  have hmul := hcos.const_mul (-(1 / 3 : ℝ))
  convert hmul using 1
  ring

/-- Expression AST for the Section 3.3 indefinite integration benchmark (`main.tex:412-417`). -/
public inductive IntegExpr : Type
  | const (r : ℝ)
  | var (name : String)
  | add (e₁ e₂ : IntegExpr)
  | mul (e₁ e₂ : IntegExpr)
  | integ (e : IntegExpr)
  | diff (e : IntegExpr)

/-- EqSat cost function for Section 3.3 (`main.tex:413`): `AstSize` where `integ` and `diff`
nodes have weight `100` and all other function symbols have weight `1`. -/
public def eqSatIntegCost : IntegExpr → ℕ
  | .const _ => 1
  | .var _ => 1
  | .add e₁ e₂ => 1 + eqSatIntegCost e₁ + eqSatIntegCost e₂
  | .mul e₁ e₂ => 1 + eqSatIntegCost e₁ + eqSatIntegCost e₂
  | .integ e => 100 + eqSatIntegCost e
  | .diff e => 100 + eqSatIntegCost e

/-- Stochastic search cost function for Section 3.3 (`main.tex:416`): weighs `integ` and `diff`
nodes by the square of their child's cost (plus the child's cost, as in `AstSize`). -/
public def stochIntegCost : IntegExpr → ℕ
  | .const _ => 1
  | .var _ => 1
  | .add e₁ e₂ => 1 + stochIntegCost e₁ + stochIntegCost e₂
  | .mul e₁ e₂ => 1 + stochIntegCost e₁ + stochIntegCost e₂
  | .integ e => (stochIntegCost e) ^ 2 + stochIntegCost e
  | .diff e => (stochIntegCost e) ^ 2 + stochIntegCost e

/-- Every expression has strictly positive `stochIntegCost`. -/
public theorem stochIntegCost_pos : ∀ e : IntegExpr, 0 < stochIntegCost e
  | .const _ => by simp [stochIntegCost]
  | .var _ => by simp [stochIntegCost]
  | .add e₁ e₂ => by simp [stochIntegCost]
  | .mul e₁ e₂ => by simp [stochIntegCost]
  | .integ e => by
    have h := stochIntegCost_pos e
    simp only [stochIntegCost]
    nlinarith
  | .diff e => by
    have h := stochIntegCost_pos e
    simp only [stochIntegCost]
    nlinarith

/-- **EqSat cost penalty on linearity of integration (`main.tex:414`)**: rewriting
`∫ (a + b) dx ⇒ ∫ a dx + ∫ b dx` increases `eqSatIntegCost` by exactly `100`. -/
public theorem eqSatIntegCost_linearity (a b : IntegExpr) :
    eqSatIntegCost (.add (.integ a) (.integ b)) = eqSatIntegCost (.integ (.add a b)) + 100 := by
  simp only [eqSatIntegCost]
  omega

/-- **Stochastic search quadratic cost strictly favors linearity of integration
(`main.tex:416-417`)**: rewriting `∫ (a + b) dx ⇒ ∫ a dx + ∫ b dx` strictly decreases
`stochIntegCost` for every pair of subexpressions `a, b`. -/
public theorem stochIntegCost_linearity_lt (a b : IntegExpr) :
    stochIntegCost (.add (.integ a) (.integ b)) < stochIntegCost (.integ (.add a b)) := by
  have ha := stochIntegCost_pos a
  have hb := stochIntegCost_pos b
  simp only [stochIntegCost]
  nlinarith

/-! ### Section 3.5: Halide compiler inequality example (`main.tex:579`) -/

/-- Halide compiler symbolic inequality example over `ℤ` (`main.tex:579`):
`max i 2 < max (i + 3) 3` for all integers `i`. -/
public theorem halide_ineq_int (i : ℤ) : max i 2 < max (i + 3) 3 := by
  omega

/-- Halide compiler symbolic inequality example over `ℝ` (`main.tex:579`):
`max x 2 < max (x + 3) 3` for all reals `x`. -/
public theorem halide_ineq_real (x : ℝ) : max x 2 < max (x + 3) 3 := by
  rcases le_or_gt x 2 with hx | hx
  · rw [max_eq_right hx]
    exact lt_of_lt_of_le (by norm_num : (2 : ℝ) < 3) (le_max_right _ _)
  · rw [max_eq_left hx.le]
    exact lt_of_lt_of_le (by linarith : x < x + 3) (le_max_left _ _)

end Papers.arxiv_2605_19005

end
