module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David B. Hulak, Arthur F. Ramos, Ruy J. G.
   B. de Queiroz, "Token-Sensitive Enclosure Semantics for Measurement-Bearing Expressions",
   arXiv:2604.07626, https://arxiv.org/abs/2604.07626. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Order.Interval.Basic

import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.NormNum

/-!
# Token-Sensitive Expression Syntax and Enclosure Semantics

This module formalizes Section 1 of David B. Hulak, Arthur F. Ramos, and Ruy J. G. B. de Queiroz,
*Token-Sensitive Enclosure Semantics for Measurement-Bearing Expressions* (`arXiv:2604.07626`).

## Main definitions

* `Papers.arxiv_2604_07626.Expr`: Arithmetic expressions with exact rational leaves and
  token-tagged measured leaves carrying closed rational intervals (`NonemptyInterval ℚ`) and
  dimension tags (Section 1.1, Definition "Expressions", `main.tex:170-185`).
* `Papers.arxiv_2604_07626.TokenEnv`: Hidden-value environments assigning one rational value to
  each observation token (Section 1.2, Definition "Token environment", `main.tex:195-201`).
* `Papers.arxiv_2604_07626.TokenConsistent`: Consistency of a token environment with all measured
  interval bounds appearing in an expression (Section 1.2, Definition "Token consistency",
  `main.tex:203-215`).
* `Papers.arxiv_2604_07626.eval`: Structural rational evaluation of an expression in a token
  environment (Section 1.2, `main.tex:217-232`).
* `Papers.arxiv_2604_07626.enclosure`: Warranted enclosure of an expression as the set of
  rational values realized by token-consistent environments (Section 1.2, Definition "Warranted
  enclosure", `main.tex:234-242`).
* `Papers.arxiv_2604_07626.Licensed`: Denotational containment predicate `enclosure e' ⊆
  enclosure e` underlying claim-tightening rewrites (Section 2, `main.tex:296-313`).

## Main results

* `Papers.arxiv_2604_07626.enclosure_exact`: Exact leaves denote singleton enclosures `{q}`.
* `Papers.arxiv_2604_07626.enclosure_meas`: Measured leaves denote their closed rational
  interval `(I : Set ℚ)`.
* `Papers.arxiv_2604_07626.example_token_identity_changes_enclosure`: Example of Section 1.2
  (`main.tex:258-266`) showing that on `[2, 5]`, same-token subtraction has enclosure `{0}` while
  distinct-token subtraction realizes both `0` and `3`.

## Formalization notes

The paper treats observation tokens as an opaque set using only equality (`main.tex:158-161`) and
treats dimension tags as uninterpreted syntactic annotations (`main.tex:187-191`). Accordingly,
`Expr` is parameterized universe-polymorphically over arbitrary types `Token : Type u` and
`Dim : Type v`, and closed rational intervals `[ℓ, u]` with `ℓ ≤ u` are represented directly by
Mathlib's canonical `NonemptyInterval ℚ`.
-/

public section

namespace Papers.arxiv_2604_07626

universe u v

/-- Arithmetic expressions bearing exact rational leaves and observation-token-tagged measured
leaves over an opaque token type `Token` and dimension-tag type `Dim`
(Section 1.1, Definition "Expressions", `main.tex:170-185`). -/
inductive Expr (Token : Type u) (Dim : Type v) : Type (max u v)
  /-- An exact rational constant `q` annotated with dimension tag `d`. -/
  | exact (q : ℚ) (d : Dim)
  /-- A measured leaf carrying observation token `t`, closed rational interval `interval`,
  and dimension tag `d`. -/
  | meas (t : Token) (interval : NonemptyInterval ℚ) (d : Dim)
  /-- Addition of two expressions. -/
  | add (e₁ e₂ : Expr Token Dim)
  /-- Subtraction of two expressions. -/
  | sub (e₁ e₂ : Expr Token Dim)
  /-- Multiplication of two expressions. -/
  | mul (e₁ e₂ : Expr Token Dim)
  /-- Total rational division of two expressions (with `x / 0 = 0` in `ℚ`). -/
  | div (e₁ e₂ : Expr Token Dim)
  /-- Unary negation of an expression. -/
  | neg (e : Expr Token Dim)

/-- A token environment assigns one hidden exact rational value to each observation token
(Section 1.2, Definition "Token environment", `main.tex:195-201`). -/
abbrev TokenEnv (Token : Type u) : Type u := Token → ℚ

section Semantics

variable {Token : Type u} {Dim : Type v}

/-- An environment `σ` is token-consistent with an expression `e` when every measured leaf
`Expr.meas t I d` occurring in `e` satisfies `σ t ∈ I`, i.e. `I.fst ≤ σ t ∧ σ t ≤ I.snd`
(Section 1.2, Definition "Token consistency", `main.tex:203-215`). -/
def TokenConsistent (σ : TokenEnv Token) : Expr Token Dim → Prop
  | .exact _ _ => True
  | .meas t I _ => σ t ∈ I
  | .add e₁ e₂ => TokenConsistent σ e₁ ∧ TokenConsistent σ e₂
  | .sub e₁ e₂ => TokenConsistent σ e₁ ∧ TokenConsistent σ e₂
  | .mul e₁ e₂ => TokenConsistent σ e₁ ∧ TokenConsistent σ e₂
  | .div e₁ e₂ => TokenConsistent σ e₁ ∧ TokenConsistent σ e₂
  | .neg e => TokenConsistent σ e

/-- Every token environment is consistent with an exact leaf. -/
@[simp]
theorem tokenConsistent_exact (σ : TokenEnv Token) (q : ℚ) (d : Dim) :
    TokenConsistent σ (.exact q d) := by
  trivial

/-- Token consistency on a measured leaf reduces to membership in its closed interval. -/
@[simp]
theorem tokenConsistent_meas_iff (σ : TokenEnv Token) (t : Token) (I : NonemptyInterval ℚ)
    (d : Dim) : TokenConsistent σ (.meas t I d) ↔ σ t ∈ I := by
  rfl

/-- Token consistency distributes conjunctively over addition. -/
theorem tokenConsistent_add_iff (σ : TokenEnv Token) (e₁ e₂ : Expr Token Dim) :
    TokenConsistent σ (.add e₁ e₂) ↔ TokenConsistent σ e₁ ∧ TokenConsistent σ e₂ := by
  rfl

/-- Token consistency distributes conjunctively over subtraction. -/
theorem tokenConsistent_sub_iff (σ : TokenEnv Token) (e₁ e₂ : Expr Token Dim) :
    TokenConsistent σ (.sub e₁ e₂) ↔ TokenConsistent σ e₁ ∧ TokenConsistent σ e₂ := by
  rfl

/-- Token consistency distributes conjunctively over multiplication. -/
theorem tokenConsistent_mul_iff (σ : TokenEnv Token) (e₁ e₂ : Expr Token Dim) :
    TokenConsistent σ (.mul e₁ e₂) ↔ TokenConsistent σ e₁ ∧ TokenConsistent σ e₂ := by
  rfl

/-- Token consistency distributes conjunctively over division. -/
theorem tokenConsistent_div_iff (σ : TokenEnv Token) (e₁ e₂ : Expr Token Dim) :
    TokenConsistent σ (.div e₁ e₂) ↔ TokenConsistent σ e₁ ∧ TokenConsistent σ e₂ := by
  rfl

/-- Token consistency on a negated expression is equivalent to consistency on the operand. -/
@[simp]
theorem tokenConsistent_neg_iff (σ : TokenEnv Token) (e : Expr Token Dim) :
    TokenConsistent σ (.neg e) ↔ TokenConsistent σ e := by
  rfl

/-- Structural rational evaluation of an expression in a token environment `σ`
(Section 1.2, `main.tex:217-232`). Rational division is total (`x / 0 = 0`). -/
def eval (σ : TokenEnv Token) : Expr Token Dim → ℚ
  | .exact q _ => q
  | .meas t _ _ => σ t
  | .add e₁ e₂ => eval σ e₁ + eval σ e₂
  | .sub e₁ e₂ => eval σ e₁ - eval σ e₂
  | .mul e₁ e₂ => eval σ e₁ * eval σ e₂
  | .div e₁ e₂ => eval σ e₁ / eval σ e₂
  | .neg e => -eval σ e

/-- Evaluation of an exact leaf returns its rational value. -/
@[simp]
theorem eval_exact (σ : TokenEnv Token) (q : ℚ) (d : Dim) :
    eval σ (.exact q d) = q := by
  rfl

/-- Evaluation of a measured leaf reads its token in the environment. -/
@[simp]
theorem eval_meas (σ : TokenEnv Token) (t : Token) (I : NonemptyInterval ℚ) (d : Dim) :
    eval σ (.meas t I d) = σ t := by
  rfl

/-- Evaluation preserves addition. -/
@[simp]
theorem eval_add (σ : TokenEnv Token) (e₁ e₂ : Expr Token Dim) :
    eval σ (.add e₁ e₂) = eval σ e₁ + eval σ e₂ := by
  rfl

/-- Evaluation preserves subtraction. -/
@[simp]
theorem eval_sub (σ : TokenEnv Token) (e₁ e₂ : Expr Token Dim) :
    eval σ (.sub e₁ e₂) = eval σ e₁ - eval σ e₂ := by
  rfl

/-- Evaluation preserves multiplication. -/
@[simp]
theorem eval_mul (σ : TokenEnv Token) (e₁ e₂ : Expr Token Dim) :
    eval σ (.mul e₁ e₂) = eval σ e₁ * eval σ e₂ := by
  rfl

/-- Evaluation preserves total rational division. -/
@[simp]
theorem eval_div (σ : TokenEnv Token) (e₁ e₂ : Expr Token Dim) :
    eval σ (.div e₁ e₂) = eval σ e₁ / eval σ e₂ := by
  rfl

/-- Evaluation preserves unary negation. -/
@[simp]
theorem eval_neg (σ : TokenEnv Token) (e : Expr Token Dim) :
    eval σ (.neg e) = -eval σ e := by
  rfl

/-- The token-sensitive warranted enclosure of an expression `e`: the set of rational values
realizable under token-consistent environments
(Section 1.2, Definition "Warranted enclosure", `main.tex:234-242`). -/
def enclosure (e : Expr Token Dim) : Set ℚ :=
  {v : ℚ | ∃ σ : TokenEnv Token, TokenConsistent σ e ∧ eval σ e = v}

/-- Characterization of membership in the warranted enclosure of `e`. -/
theorem mem_enclosure_iff (e : Expr Token Dim) (v : ℚ) :
    v ∈ enclosure e ↔ ∃ σ : TokenEnv Token, TokenConsistent σ e ∧ eval σ e = v := by
  rfl

/-- Any token-consistent environment witnesses that its evaluation lies in the enclosure. -/
theorem mem_enclosure_of_eval {e : Expr Token Dim} {σ : TokenEnv Token}
    (hσ : TokenConsistent σ e) : eval σ e ∈ enclosure e := by
  exact ⟨σ, hσ, rfl⟩

/-- The warranted enclosure of an exact leaf `Expr.exact q d` is the singleton `{q}`. -/
@[simp]
theorem enclosure_exact (q : ℚ) (d : Dim) :
    enclosure (Token := Token) (.exact q d) = {q} := by
  ext v
  simp only [mem_enclosure_iff, tokenConsistent_exact, eval_exact, true_and, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, rfl⟩
    rfl
  · rintro rfl
    exact ⟨fun _ ↦ 0, rfl⟩

/-- The warranted enclosure of a measured leaf `Expr.meas t I d` is its closed interval `I`. -/
@[simp]
theorem enclosure_meas (t : Token) (I : NonemptyInterval ℚ) (d : Dim) :
    enclosure (.meas t I d) = (I : Set ℚ) := by
  ext v
  simp only [mem_enclosure_iff, tokenConsistent_meas_iff, eval_meas, SetLike.mem_coe]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact hσ
  · intro hv
    exact ⟨fun _ ↦ v, hv, rfl⟩

/-- Underlying denotational containment predicate `enclosure e' ⊆ enclosure e` licensing a
claim-tightening step from `e` to `e'` (Section 2, `main.tex:296-313`). -/
def Licensed (e e' : Expr Token Dim) : Prop :=
  enclosure e' ⊆ enclosure e

/-- Characterization of `Licensed` as reverse inclusion of warranted enclosures. -/
theorem licensed_iff (e e' : Expr Token Dim) :
    Licensed e e' ↔ enclosure e' ⊆ enclosure e := by
  rfl

/-- Every expression licenses itself. -/
theorem licensed_refl (e : Expr Token Dim) : Licensed e e := by
  exact fun _ h ↦ h

/-- Denotational licensing is transitive. -/
theorem licensed_trans {e₁ e₂ e₃ : Expr Token Dim}
    (h₁₂ : Licensed e₁ e₂) (h₂₃ : Licensed e₂ e₃) : Licensed e₁ e₃ := by
  exact fun _ hv ↦ h₁₂ (h₂₃ hv)

/-- Closed rational interval `[2, 5]` used in the introductory example of Section 1.2
(`main.tex:258-266`). -/
def exampleIntervalTwoFive : NonemptyInterval ℚ :=
  ⟨⟨2, 5⟩, by norm_num⟩

/-- Lower endpoint of `exampleIntervalTwoFive`. -/
@[simp]
theorem exampleIntervalTwoFive_fst : exampleIntervalTwoFive.fst = 2 := by
  rfl

/-- Upper endpoint of `exampleIntervalTwoFive`. -/
@[simp]
theorem exampleIntervalTwoFive_snd : exampleIntervalTwoFive.snd = 5 := by
  rfl

/-- Example "Token identity changes an enclosure" (Section 1.2, `main.tex:258-266`):
on `I = [2, 5]`, `Meas(t, I, d) - Meas(t, I, d)` has enclosure `{0}`, whereas for `t₁ ≠ t₂`,
`Meas(t₁, I, d) - Meas(t₂, I, d)` realizes both `0` and `3`. -/
theorem example_token_identity_changes_enclosure {t t₁ t₂ : Token} (ht : t₁ ≠ t₂) (d : Dim) :
    enclosure (.sub (.meas t exampleIntervalTwoFive d) (.meas t exampleIntervalTwoFive d)) = {0} ∧
    (0 : ℚ) ∈ enclosure (.sub (.meas t₁ exampleIntervalTwoFive d)
      (.meas t₂ exampleIntervalTwoFive d)) ∧
    (3 : ℚ) ∈ enclosure (.sub (.meas t₁ exampleIntervalTwoFive d)
      (.meas t₂ exampleIntervalTwoFive d)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · ext v
    simp only [mem_enclosure_iff, tokenConsistent_sub_iff, tokenConsistent_meas_iff,
      eval_sub, eval_meas, Set.mem_singleton_iff]
    constructor
    · rintro ⟨σ, _, rfl⟩
      exact sub_self (σ t)
    · rintro rfl
      refine ⟨fun _ ↦ 2, ⟨?_, ?_⟩, by norm_num⟩ <;>
        simp only [NonemptyInterval.mem_def, exampleIntervalTwoFive_fst,
          exampleIntervalTwoFive_snd] <;> norm_num
  · refine ⟨fun _ ↦ 2, ?_, by norm_num⟩
    rw [tokenConsistent_sub_iff]
    constructor <;>
      simp only [tokenConsistent_meas_iff, NonemptyInterval.mem_def,
        exampleIntervalTwoFive_fst, exampleIntervalTwoFive_snd] <;> norm_num
  · refine ⟨Function.update (fun _ ↦ (2 : ℚ)) t₁ 5, ?_, ?_⟩
    · rw [tokenConsistent_sub_iff]
      refine ⟨?_, ?_⟩
      · simp only [tokenConsistent_meas_iff, Function.update_self, NonemptyInterval.mem_def,
          exampleIntervalTwoFive_fst, exampleIntervalTwoFive_snd]
        norm_num
      · simp only [tokenConsistent_meas_iff, Function.update_of_ne ht.symm,
          NonemptyInterval.mem_def, exampleIntervalTwoFive_fst, exampleIntervalTwoFive_snd]
        norm_num
    · simp only [eval_sub, eval_meas, Function.update_self, Function.update_of_ne ht.symm]
      norm_num

end Semantics

end Papers.arxiv_2604_07626
