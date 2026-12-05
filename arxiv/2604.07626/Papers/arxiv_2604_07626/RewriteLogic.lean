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

public import Papers.arxiv_2604_07626.Semantics

/-!
# Rewrite Classification as Enclosure Logic and Exact-Fragment Conservativity

This module formalizes Sections 2 and 3 of David B. Hulak, Arthur F. Ramos, and Ruy J. G. B. de
Queiroz, *Token-Sensitive Enclosure Semantics for Measurement-Bearing Expressions*
(`arXiv:2604.07626`).

## Main definitions

* `Papers.arxiv_2604_07626.RewritesTo`: Claim-tightening rewrite relation `e ⇝ e'`, defined as
  enclosure containment `enclosure e' ⊆ enclosure e` (Section 2, Definition "Claim-tightening
  rewrite", `main.tex:296-307`).
* `Papers.arxiv_2604_07626.Interchangeable`: Bidirectional enclosure equality `enclosure e =
  enclosure e'` (Section 2, Definition "Interchangeability and one-way-only rewrites",
  `main.tex:315-327`).
* `Papers.arxiv_2604_07626.OneWayOnly`: Strictly one-way containment rewrite `RewritesTo e e' ∧
  ¬ RewritesTo e' e` (Section 2, `main.tex:315-327`).
* `Papers.arxiv_2604_07626.IsExact`: Predicate characterizing expressions whose leaves are all
  exact constants (Section 3, Definition "Exact fragment", `main.tex:380-386`).
* `Papers.arxiv_2604_07626.exactValue`: Total rational value of an expression under the constant
  zero environment, agreeing with `eval σ` for every environment `σ` on exact expressions
  (Section 3, `main.tex:380-386`).

## Main results

* `Papers.arxiv_2604_07626.rewritesTo_refl`, `rewritesTo_trans`,
  `interchangeable_equivalence`, `interchangeable_iff_rewrites_both`: Proposition "Basic laws"
  (Section 2, `main.tex:334-349`).
* `Papers.arxiv_2604_07626.rewrites_to_exact_iff_mem`,
  `interchangeable_exact_iff_singleton`: Proposition "Exact-target criterion"
  (Section 2, `main.tex:351-373`).
* `Papers.arxiv_2604_07626.rewrites_exact_iff_exactValue_eq`,
  `interchangeable_exact_iff_exactValue_eq`, `exact_expressions_not_one_way_only`:
  Theorem "Exact-fragment conservativity" (Section 3, `main.tex:388-414`).
-/

public section

namespace Papers.arxiv_2604_07626

universe u v

section RewriteClassification

variable {Token : Type u} {Dim : Type v}

/-- Claim-tightening rewrite judgment `e ⇝ e'`, holding when every value warranted by `e'` is
already warranted by `e`, i.e., `enclosure e' ⊆ enclosure e`
(Section 2, Definition "Claim-tightening rewrite", `main.tex:296-313`). -/
def RewritesTo (e e' : Expr Token Dim) : Prop :=
  Licensed e e'

/-- Equivalence between `RewritesTo` and the underlying denotational predicate `Licensed`. -/
theorem rewritesTo_iff_licensed (e e' : Expr Token Dim) :
    RewritesTo e e' ↔ Licensed e e' := by
  rfl

/-- Characterization of `RewritesTo` as reverse containment of warranted enclosures. -/
theorem rewritesTo_iff (e e' : Expr Token Dim) :
    RewritesTo e e' ↔ enclosure e' ⊆ enclosure e := by
  exact licensed_iff e e'

/-- Interchangeability judgment `e ⇌ e'`, holding when `e` and `e'` have identical warranted
enclosures (Section 2, Definition "Interchangeability and one-way-only rewrites",
`main.tex:315-327`). -/
def Interchangeable (e e' : Expr Token Dim) : Prop :=
  enclosure e = enclosure e'

/-- Characterization of interchangeability as equality of warranted enclosures. -/
theorem interchangeable_iff (e e' : Expr Token Dim) :
    Interchangeable e e' ↔ enclosure e = enclosure e' := by
  rfl

/-- One-way-only rewrite judgment: `e` rewrites to `e'` by enclosure containment, while `e'` does
not rewrite back to `e` (Section 2, Definition "Interchangeability and one-way-only rewrites",
`main.tex:315-327`). -/
def OneWayOnly (e e' : Expr Token Dim) : Prop :=
  RewritesTo e e' ∧ ¬ RewritesTo e' e

/-- Characterization of `OneWayOnly` as asymmetric containment. -/
theorem oneWayOnly_iff (e e' : Expr Token Dim) :
    OneWayOnly e e' ↔ RewritesTo e e' ∧ ¬ RewritesTo e' e := by
  rfl

/-- Proposition "Basic laws" (Section 2, `main.tex:334-349`), reflexivity of `RewritesTo`. -/
theorem rewritesTo_refl (e : Expr Token Dim) : RewritesTo e e := by
  exact licensed_refl e

/-- Proposition "Basic laws" (Section 2, `main.tex:334-349`), transitivity of `RewritesTo`. -/
theorem rewritesTo_trans {e₁ e₂ e₃ : Expr Token Dim}
    (h₁₂ : RewritesTo e₁ e₂) (h₂₃ : RewritesTo e₂ e₃) : RewritesTo e₁ e₃ := by
  exact licensed_trans h₁₂ h₂₃

/-- Proposition "Basic laws" (Section 2, `main.tex:334-349`), reflexivity of `Interchangeable`. -/
theorem interchangeable_refl (e : Expr Token Dim) : Interchangeable e e := by
  rfl

/-- Proposition "Basic laws" (Section 2, `main.tex:334-349`), symmetry of `Interchangeable`. -/
theorem interchangeable_symm {e₁ e₂ : Expr Token Dim}
    (h : Interchangeable e₁ e₂) : Interchangeable e₂ e₁ := by
  exact h.symm

/-- Proposition "Basic laws" (Section 2, `main.tex:334-349`), transitivity of
`Interchangeable`. -/
theorem interchangeable_trans {e₁ e₂ e₃ : Expr Token Dim}
    (h₁₂ : Interchangeable e₁ e₂) (h₂₃ : Interchangeable e₂ e₃) : Interchangeable e₁ e₃ := by
  exact h₁₂.trans h₂₃

/-- Proposition "Basic laws" (Section 2, `main.tex:334-349`): `Interchangeable` is an
equivalence relation on expressions. -/
theorem interchangeable_equivalence :
    Equivalence (Interchangeable (Token := Token) (Dim := Dim)) where
  refl := interchangeable_refl
  symm h := interchangeable_symm h
  trans h₁ h₂ := interchangeable_trans h₁ h₂

/-- Proposition "Basic laws" (Section 2, `main.tex:334-349`): two expressions are interchangeable
if and only if each rewrites to the other. -/
theorem interchangeable_iff_rewrites_both (e e' : Expr Token Dim) :
    Interchangeable e e' ↔ RewritesTo e e' ∧ RewritesTo e' e := by
  rw [interchangeable_iff, rewritesTo_iff, rewritesTo_iff, Set.Subset.antisymm_iff]
  exact and_comm

/-- A one-way-only rewrite is never an interchangeability. -/
theorem oneWayOnly_not_interchangeable {e e' : Expr Token Dim}
    (h : OneWayOnly e e') : ¬ Interchangeable e e' := by
  intro hinter
  exact h.2 ((interchangeable_iff_rewrites_both e e').mp hinter).2

/-- A rewrite is one-way-only if and only if the target enclosure is a strict subset of the
source enclosure. -/
theorem oneWayOnly_iff_ssubset (e e' : Expr Token Dim) :
    OneWayOnly e e' ↔ enclosure e' ⊂ enclosure e := by
  rw [oneWayOnly_iff, rewritesTo_iff, rewritesTo_iff]
  rfl

/-- Proposition "Exact-target criterion" (Section 2, `main.tex:351-373`), first part:
`e` rewrites to `Expr.exact q d` if and only if `q` lies in the warranted enclosure of `e`. -/
theorem rewrites_to_exact_iff_mem (e : Expr Token Dim) (q : ℚ) (d : Dim) :
    RewritesTo e (.exact q d) ↔ q ∈ enclosure e := by
  rw [rewritesTo_iff, enclosure_exact, Set.singleton_subset_iff]

/-- Proposition "Exact-target criterion" (Section 2, `main.tex:351-373`), second part:
`e` is interchangeable with `Expr.exact q d` if and only if the warranted enclosure of `e` is
the singleton `{q}`. -/
theorem interchangeable_exact_iff_singleton (e : Expr Token Dim) (q : ℚ) (d : Dim) :
    Interchangeable e (.exact q d) ↔ enclosure e = {q} := by
  rw [interchangeable_iff, enclosure_exact]

end RewriteClassification

section ExactFragment

variable {Token : Type u} {Dim : Type v}

/-- An expression lies in the exact fragment when every leaf is an exact constant
(Section 3, Definition "Exact fragment", `main.tex:380-386`). -/
def IsExact : Expr Token Dim → Prop
  | .exact _ _ => True
  | .meas _ _ _ => False
  | .add e₁ e₂ => IsExact e₁ ∧ IsExact e₂
  | .sub e₁ e₂ => IsExact e₁ ∧ IsExact e₂
  | .mul e₁ e₂ => IsExact e₁ ∧ IsExact e₂
  | .div e₁ e₂ => IsExact e₁ ∧ IsExact e₂
  | .neg e => IsExact e

/-- An exact leaf lies in the exact fragment. -/
@[simp]
theorem isExact_exact (q : ℚ) (d : Dim) : IsExact (Token := Token) (.exact q d) := by
  trivial

/-- A measured leaf does not lie in the exact fragment. -/
@[simp]
theorem not_isExact_meas (t : Token) (I : NonemptyInterval ℚ) (d : Dim) :
    ¬ IsExact (.meas t I d) := by
  exact id

/-- Addition lies in the exact fragment iff both operands do. -/
theorem isExact_add_iff (e₁ e₂ : Expr Token Dim) :
    IsExact (.add e₁ e₂) ↔ IsExact e₁ ∧ IsExact e₂ := by
  rfl

/-- Subtraction lies in the exact fragment iff both operands do. -/
theorem isExact_sub_iff (e₁ e₂ : Expr Token Dim) :
    IsExact (.sub e₁ e₂) ↔ IsExact e₁ ∧ IsExact e₂ := by
  rfl

/-- Multiplication lies in the exact fragment iff both operands do. -/
theorem isExact_mul_iff (e₁ e₂ : Expr Token Dim) :
    IsExact (.mul e₁ e₂) ↔ IsExact e₁ ∧ IsExact e₂ := by
  rfl

/-- Division lies in the exact fragment iff both operands do. -/
theorem isExact_div_iff (e₁ e₂ : Expr Token Dim) :
    IsExact (.div e₁ e₂) ↔ IsExact e₁ ∧ IsExact e₂ := by
  rfl

/-- Negation lies in the exact fragment iff its operand does. -/
@[simp]
theorem isExact_neg_iff (e : Expr Token Dim) :
    IsExact (.neg e) ↔ IsExact e := by
  rfl

/-- Canonical rational value of an exact expression, defined by evaluating in the zero
environment (Section 3, Definition "Exact fragment", `main.tex:380-386`). By
`eval_eq_exactValue`, on exact expressions this agrees with `eval σ` for every environment `σ`. -/
def exactValue (e : Expr Token Dim) : ℚ :=
  eval (fun _ ↦ 0) e

/-- `exactValue` on an exact leaf returns its rational constant. -/
@[simp]
theorem exactValue_exact (q : ℚ) (d : Dim) :
    exactValue (Token := Token) (.exact q d) = q := by
  exact eval_exact _ q d

/-- `exactValue` preserves addition. -/
@[simp]
theorem exactValue_add (e₁ e₂ : Expr Token Dim) :
    exactValue (.add e₁ e₂) = exactValue e₁ + exactValue e₂ := by
  exact eval_add _ e₁ e₂

/-- `exactValue` preserves subtraction. -/
@[simp]
theorem exactValue_sub (e₁ e₂ : Expr Token Dim) :
    exactValue (.sub e₁ e₂) = exactValue e₁ - exactValue e₂ := by
  exact eval_sub _ e₁ e₂

/-- `exactValue` preserves multiplication. -/
@[simp]
theorem exactValue_mul (e₁ e₂ : Expr Token Dim) :
    exactValue (.mul e₁ e₂) = exactValue e₁ * exactValue e₂ := by
  exact eval_mul _ e₁ e₂

/-- `exactValue` preserves total rational division. -/
@[simp]
theorem exactValue_div (e₁ e₂ : Expr Token Dim) :
    exactValue (.div e₁ e₂) = exactValue e₁ / exactValue e₂ := by
  exact eval_div _ e₁ e₂

/-- `exactValue` preserves unary negation. -/
@[simp]
theorem exactValue_neg (e : Expr Token Dim) :
    exactValue (.neg e) = -exactValue e := by
  exact eval_neg _ e

/-- Every token environment is token-consistent with any exact expression. -/
theorem tokenConsistent_of_isExact {e : Expr Token Dim} (he : IsExact e) (σ : TokenEnv Token) :
    TokenConsistent σ e := by
  induction e with
  | exact _ _ => exact tokenConsistent_exact σ _ _
  | meas _ _ _ => exact False.elim he
  | add e₁ e₂ ih₁ ih₂ =>
    rw [isExact_add_iff] at he
    rw [tokenConsistent_add_iff]
    exact ⟨ih₁ he.1, ih₂ he.2⟩
  | sub e₁ e₂ ih₁ ih₂ =>
    rw [isExact_sub_iff] at he
    rw [tokenConsistent_sub_iff]
    exact ⟨ih₁ he.1, ih₂ he.2⟩
  | mul e₁ e₂ ih₁ ih₂ =>
    rw [isExact_mul_iff] at he
    rw [tokenConsistent_mul_iff]
    exact ⟨ih₁ he.1, ih₂ he.2⟩
  | div e₁ e₂ ih₁ ih₂ =>
    rw [isExact_div_iff] at he
    rw [tokenConsistent_div_iff]
    exact ⟨ih₁ he.1, ih₂ he.2⟩
  | neg e ih =>
    rw [isExact_neg_iff] at he
    rw [tokenConsistent_neg_iff]
    exact ih he

/-- On an exact expression, evaluation is independent of the token environment and equals
`exactValue e` (Section 3, `main.tex:382-385`). -/
theorem eval_eq_exactValue {e : Expr Token Dim} (he : IsExact e) (σ : TokenEnv Token) :
    eval σ e = exactValue e := by
  induction e with
  | exact _ _ => simp only [eval_exact, exactValue_exact]
  | meas _ _ _ => exact False.elim he
  | add e₁ e₂ ih₁ ih₂ =>
    rw [isExact_add_iff] at he
    simp only [eval_add, exactValue_add, ih₁ he.1, ih₂ he.2]
  | sub e₁ e₂ ih₁ ih₂ =>
    rw [isExact_sub_iff] at he
    simp only [eval_sub, exactValue_sub, ih₁ he.1, ih₂ he.2]
  | mul e₁ e₂ ih₁ ih₂ =>
    rw [isExact_mul_iff] at he
    simp only [eval_mul, exactValue_mul, ih₁ he.1, ih₂ he.2]
  | div e₁ e₂ ih₁ ih₂ =>
    rw [isExact_div_iff] at he
    simp only [eval_div, exactValue_div, ih₁ he.1, ih₂ he.2]
  | neg e ih =>
    rw [isExact_neg_iff] at he
    simp only [eval_neg, exactValue_neg, ih he]

/-- The warranted enclosure of any exact expression `e` is the singleton `{exactValue e}`
(Section 3, proof of Theorem "Exact-fragment conservativity", `main.tex:406-408`). -/
theorem enclosure_of_isExact {e : Expr Token Dim} (he : IsExact e) :
    enclosure e = {exactValue e} := by
  ext v
  simp only [mem_enclosure_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨σ, _, rfl⟩
    exact eval_eq_exactValue he σ
  · rintro rfl
    exact ⟨fun _ ↦ 0, tokenConsistent_of_isExact he _, rfl⟩

/-- Theorem "Exact-fragment conservativity" (Section 3, `main.tex:388-414`), part 1:
between exact expressions, claim-tightening rewrite collapses to equality of exact values. -/
theorem rewrites_exact_iff_exactValue_eq {e e' : Expr Token Dim}
    (he : IsExact e) (he' : IsExact e') :
    RewritesTo e e' ↔ exactValue e = exactValue e' := by
  rw [rewritesTo_iff, enclosure_of_isExact he, enclosure_of_isExact he',
    Set.singleton_subset_iff, Set.mem_singleton_iff, eq_comm]

/-- Theorem "Exact-fragment conservativity" (Section 3, `main.tex:388-414`), part 2:
between exact expressions, interchangeability collapses to equality of exact values. -/
theorem interchangeable_exact_iff_exactValue_eq {e e' : Expr Token Dim}
    (he : IsExact e) (he' : IsExact e') :
    Interchangeable e e' ↔ exactValue e = exactValue e' := by
  rw [interchangeable_iff, enclosure_of_isExact he, enclosure_of_isExact he',
    Set.singleton_eq_singleton_iff]

/-- Theorem "Exact-fragment conservativity" (Section 3, `main.tex:388-414`), part 3:
there are no one-way-only rewrites between exact expressions. -/
theorem exact_expressions_not_one_way_only {e e' : Expr Token Dim}
    (he : IsExact e) (he' : IsExact e') :
    ¬ OneWayOnly e e' := by
  rintro ⟨h₁, h₂⟩
  rw [rewrites_exact_iff_exactValue_eq he he'] at h₁
  rw [rewrites_exact_iff_exactValue_eq he' he] at h₂
  exact h₂ h₁.symm

end ExactFragment

end Papers.arxiv_2604_07626
