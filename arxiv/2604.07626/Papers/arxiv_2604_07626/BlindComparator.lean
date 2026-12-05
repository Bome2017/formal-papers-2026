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

public import Papers.arxiv_2604_07626.RewriteFamilies

import Mathlib.Tactic.NormNum

/-!
# Provenance-Blind Expressions and the Token-Erasure Limitation Theorem

This module formalizes Section 5 of David B. Hulak, Arthur F. Ramos, and Ruy J. G. B. de Queiroz,
*Token-Sensitive Enclosure Semantics for Measurement-Bearing Expressions* (`arXiv:2604.07626`).

## Main definitions

* `Papers.arxiv_2604_07626.BlindExpr`: Token-erased arithmetic expressions retaining intervals,
  dimension tags, and syntax trees (Section 5, Definition "Provenance-blind expression",
  `main.tex:560-579`).
* `Papers.arxiv_2604_07626.forgetTokens`: Homomorphic token-erasure map
  `Expr Token Dim → BlindExpr Dim` (Section 5, `main.tex:566-578`).
* `Papers.arxiv_2604_07626.blindEnclosure`: Compositional interval-style blind enclosure
  semantics on `BlindExpr Dim` (Section 5, Definition "Blind enclosure", `main.tex:581-599`).

## Main results

* `Papers.arxiv_2604_07626.enclosure_subset_blindEnclosure`: Every token-sensitive warranted
  enclosure is contained in the compositional blind enclosure of its token erasure.
* `Papers.arxiv_2604_07626.blind_cancellation_patterns_agree_but_rewrite_classes_differ`:
  Theorem "Blind agreement with rewrite-class disagreement", item 1 (Section 5, `main.tex:601-626`).
* `Papers.arxiv_2604_07626.blind_background_patterns_agree_but_rewrite_classes_differ`:
  Theorem "Blind agreement with rewrite-class disagreement", item 2 (Section 5, `main.tex:601-626`).
* `Papers.arxiv_2604_07626.blind_division_patterns_agree_but_rewrite_classes_differ`:
  Theorem "Blind agreement with rewrite-class disagreement", item 3 (Section 5, `main.tex:601-626`).
* `Papers.arxiv_2604_07626.no_blind_classifier_for_interchangeability`,
  `Papers.arxiv_2604_07626.no_blind_enclosure_classifier_for_interchangeability`:
  No predicate on token-erased syntax or on blind enclosures can recover token-sensitive
  interchangeability whenever `Token` is nontrivial and `Dim` is nonempty.
* `Papers.arxiv_2604_07626.concrete_witness_all_families`: Joint non-vacuity witness on
  concrete non-degenerate tokens (`ℕ`), dimension tags (`String`), and rational intervals.
-/

public section

namespace Papers.arxiv_2604_07626

universe u v

/-- Provenance-blind expressions mirroring `Expr`, except measured leaves carry only an interval
and a dimension tag without an observation token
(Section 5, Definition "Provenance-blind expression", `main.tex:560-579`). -/
inductive BlindExpr (Dim : Type v) : Type v
  /-- An exact rational constant `q` annotated with dimension tag `d`. -/
  | exact (q : ℚ) (d : Dim)
  /-- A provenance-blind measured leaf carrying closed rational interval `interval` and dimension
  tag `d`. -/
  | meas (interval : NonemptyInterval ℚ) (d : Dim)
  /-- Addition of two provenance-blind expressions. -/
  | add (e₁ e₂ : BlindExpr Dim)
  /-- Subtraction of two provenance-blind expressions. -/
  | sub (e₁ e₂ : BlindExpr Dim)
  /-- Multiplication of two provenance-blind expressions. -/
  | mul (e₁ e₂ : BlindExpr Dim)
  /-- Total rational division of two provenance-blind expressions. -/
  | div (e₁ e₂ : BlindExpr Dim)
  /-- Unary negation of a provenance-blind expression. -/
  | neg (e : BlindExpr Dim)

section BlindSemantics

variable {Token : Type u} {Dim : Type v}

/-- Forgetful map erasing observation tokens from measured leaves and acting homomorphically on
arithmetic constructors (Section 5, `main.tex:566-578`). -/
def forgetTokens : Expr Token Dim → BlindExpr Dim
  | .exact q d => .exact q d
  | .meas _ I d => .meas I d
  | .add e₁ e₂ => .add (forgetTokens e₁) (forgetTokens e₂)
  | .sub e₁ e₂ => .sub (forgetTokens e₁) (forgetTokens e₂)
  | .mul e₁ e₂ => .mul (forgetTokens e₁) (forgetTokens e₂)
  | .div e₁ e₂ => .div (forgetTokens e₁) (forgetTokens e₂)
  | .neg e => .neg (forgetTokens e)

/-- `forgetTokens` maps exact leaves to blind exact leaves. -/
@[simp]
theorem forgetTokens_exact (q : ℚ) (d : Dim) :
    forgetTokens (Token := Token) (.exact q d) = .exact q d := by
  rfl

/-- `forgetTokens` erases the token from a measured leaf. -/
@[simp]
theorem forgetTokens_meas (t : Token) (I : NonemptyInterval ℚ) (d : Dim) :
    forgetTokens (.meas t I d) = .meas I d := by
  rfl

/-- `forgetTokens` preserves addition. -/
@[simp]
theorem forgetTokens_add (e₁ e₂ : Expr Token Dim) :
    forgetTokens (.add e₁ e₂) = .add (forgetTokens e₁) (forgetTokens e₂) := by
  rfl

/-- `forgetTokens` preserves subtraction. -/
@[simp]
theorem forgetTokens_sub (e₁ e₂ : Expr Token Dim) :
    forgetTokens (.sub e₁ e₂) = .sub (forgetTokens e₁) (forgetTokens e₂) := by
  rfl

/-- `forgetTokens` preserves multiplication. -/
@[simp]
theorem forgetTokens_mul (e₁ e₂ : Expr Token Dim) :
    forgetTokens (.mul e₁ e₂) = .mul (forgetTokens e₁) (forgetTokens e₂) := by
  rfl

/-- `forgetTokens` preserves division. -/
@[simp]
theorem forgetTokens_div (e₁ e₂ : Expr Token Dim) :
    forgetTokens (.div e₁ e₂) = .div (forgetTokens e₁) (forgetTokens e₂) := by
  rfl

/-- `forgetTokens` preserves unary negation. -/
@[simp]
theorem forgetTokens_neg (e : Expr Token Dim) :
    forgetTokens (.neg e) = .neg (forgetTokens e) := by
  rfl

/-- Compositional provenance-blind enclosure semantics interpreting exact leaves as singletons,
measured leaves as their intervals, and arithmetic nodes pointwise without shared-token coupling
(Section 5, Definition "Blind enclosure", `main.tex:581-599`). -/
def blindEnclosure : BlindExpr Dim → Set ℚ
  | .exact q _ => {q}
  | .meas I _ => (I : Set ℚ)
  | .add a b => {v : ℚ | ∃ x ∈ blindEnclosure a, ∃ y ∈ blindEnclosure b, x + y = v}
  | .sub a b => {v : ℚ | ∃ x ∈ blindEnclosure a, ∃ y ∈ blindEnclosure b, x - y = v}
  | .mul a b => {v : ℚ | ∃ x ∈ blindEnclosure a, ∃ y ∈ blindEnclosure b, x * y = v}
  | .div a b => {v : ℚ | ∃ x ∈ blindEnclosure a, ∃ y ∈ blindEnclosure b, x / y = v}
  | .neg a => {v : ℚ | ∃ x ∈ blindEnclosure a, -x = v}

/-- Blind enclosure of an exact leaf is the singleton `{q}`. -/
@[simp]
theorem blindEnclosure_exact (q : ℚ) (d : Dim) :
    blindEnclosure (.exact q d) = {q} := by
  rfl

/-- Blind enclosure of a measured leaf is its closed interval `(I : Set ℚ)`. -/
@[simp]
theorem blindEnclosure_meas (I : NonemptyInterval ℚ) (d : Dim) :
    blindEnclosure (.meas I d) = (I : Set ℚ) := by
  rfl

/-- Membership characterization for blind enclosure of an addition. -/
theorem mem_blindEnclosure_add_iff (a b : BlindExpr Dim) (v : ℚ) :
    v ∈ blindEnclosure (.add a b) ↔
      ∃ x ∈ blindEnclosure a, ∃ y ∈ blindEnclosure b, x + y = v := by
  rfl

/-- Membership characterization for blind enclosure of a subtraction. -/
theorem mem_blindEnclosure_sub_iff (a b : BlindExpr Dim) (v : ℚ) :
    v ∈ blindEnclosure (.sub a b) ↔
      ∃ x ∈ blindEnclosure a, ∃ y ∈ blindEnclosure b, x - y = v := by
  rfl

/-- Membership characterization for blind enclosure of a multiplication. -/
theorem mem_blindEnclosure_mul_iff (a b : BlindExpr Dim) (v : ℚ) :
    v ∈ blindEnclosure (.mul a b) ↔
      ∃ x ∈ blindEnclosure a, ∃ y ∈ blindEnclosure b, x * y = v := by
  rfl

/-- Membership characterization for blind enclosure of a division. -/
theorem mem_blindEnclosure_div_iff (a b : BlindExpr Dim) (v : ℚ) :
    v ∈ blindEnclosure (.div a b) ↔
      ∃ x ∈ blindEnclosure a, ∃ y ∈ blindEnclosure b, x / y = v := by
  rfl

/-- Membership characterization for blind enclosure of a negation. -/
theorem mem_blindEnclosure_neg_iff (a : BlindExpr Dim) (v : ℚ) :
    v ∈ blindEnclosure (.neg a) ↔ ∃ x ∈ blindEnclosure a, -x = v := by
  rfl

/-- Soundness of provenance-blind over-approximation: every value warranted by the token-sensitive
enclosure of `e` belongs to the compositional blind enclosure of `forgetTokens e`. -/
theorem enclosure_subset_blindEnclosure (e : Expr Token Dim) :
    enclosure e ⊆ blindEnclosure (forgetTokens e) := by
  induction e with
  | exact q d =>
    simp only [enclosure_exact, forgetTokens_exact, blindEnclosure_exact, subset_rfl]
  | meas t I d =>
    simp only [enclosure_meas, forgetTokens_meas, blindEnclosure_meas, subset_rfl]
  | add e₁ e₂ ih₁ ih₂ =>
    intro v hv
    rw [mem_enclosure_iff] at hv
    rcases hv with ⟨σ, hσ, rfl⟩
    rw [tokenConsistent_add_iff] at hσ
    rw [forgetTokens_add, mem_blindEnclosure_add_iff]
    exact ⟨eval σ e₁, ih₁ (mem_enclosure_of_eval hσ.1),
      eval σ e₂, ih₂ (mem_enclosure_of_eval hσ.2), (eval_add σ e₁ e₂).symm⟩
  | sub e₁ e₂ ih₁ ih₂ =>
    intro v hv
    rw [mem_enclosure_iff] at hv
    rcases hv with ⟨σ, hσ, rfl⟩
    rw [tokenConsistent_sub_iff] at hσ
    rw [forgetTokens_sub, mem_blindEnclosure_sub_iff]
    exact ⟨eval σ e₁, ih₁ (mem_enclosure_of_eval hσ.1),
      eval σ e₂, ih₂ (mem_enclosure_of_eval hσ.2), (eval_sub σ e₁ e₂).symm⟩
  | mul e₁ e₂ ih₁ ih₂ =>
    intro v hv
    rw [mem_enclosure_iff] at hv
    rcases hv with ⟨σ, hσ, rfl⟩
    rw [tokenConsistent_mul_iff] at hσ
    rw [forgetTokens_mul, mem_blindEnclosure_mul_iff]
    exact ⟨eval σ e₁, ih₁ (mem_enclosure_of_eval hσ.1),
      eval σ e₂, ih₂ (mem_enclosure_of_eval hσ.2), (eval_mul σ e₁ e₂).symm⟩
  | div e₁ e₂ ih₁ ih₂ =>
    intro v hv
    rw [mem_enclosure_iff] at hv
    rcases hv with ⟨σ, hσ, rfl⟩
    rw [tokenConsistent_div_iff] at hσ
    rw [forgetTokens_div, mem_blindEnclosure_div_iff]
    exact ⟨eval σ e₁, ih₁ (mem_enclosure_of_eval hσ.1),
      eval σ e₂, ih₂ (mem_enclosure_of_eval hσ.2), (eval_div σ e₁ e₂).symm⟩
  | neg e ih =>
    intro v hv
    rw [mem_enclosure_iff] at hv
    rcases hv with ⟨σ, hσ, rfl⟩
    rw [tokenConsistent_neg_iff] at hσ
    rw [forgetTokens_neg, mem_blindEnclosure_neg_iff]
    exact ⟨eval σ e, ih (mem_enclosure_of_eval hσ), (eval_neg σ e).symm⟩

end BlindSemantics

section LimitationTheorems

variable {Token : Type u} {Dim : Type v}

/-- Theorem "Blind agreement with rewrite-class disagreement", item 1 (Section 5,
`main.tex:601-626`): same-token and distinct-token cancellation have identical token-erased
syntax and identical blind enclosures, yet the former is interchangeable with `Expr.exact 0 d`
while the latter is strictly one-way-only to `Expr.exact 0 d`. -/
theorem blind_cancellation_patterns_agree_but_rewrite_classes_differ
    {t t₁ t₂ : Token} (ht : t₁ ≠ t₂) (I : NonemptyInterval ℚ) (hI : I.fst < I.snd) (d : Dim) :
    forgetTokens (.sub (.meas t I d) (.meas t I d)) =
      forgetTokens (.sub (.meas t₁ I d) (.meas t₂ I d)) ∧
    blindEnclosure (forgetTokens (.sub (.meas t I d) (.meas t I d))) =
      blindEnclosure (forgetTokens (.sub (.meas t₁ I d) (.meas t₂ I d))) ∧
    Interchangeable (.sub (.meas t I d) (.meas t I d)) (.exact 0 d) ∧
    OneWayOnly (.sub (.meas t₁ I d) (.meas t₂ I d)) (.exact 0 d) :=
  by exact ⟨rfl, rfl,
    same_token_subtraction_interchangeable_exact_zero t I d,
    distinct_token_subtraction_one_way_only_to_exact_zero ht I hI d⟩

/-- Theorem "Blind agreement with rewrite-class disagreement", item 2 (Section 5,
`main.tex:601-626`): shared-background and distinct-background subtraction have identical
token-erased syntax and identical blind enclosures, yet the former is interchangeable with the
signal while the latter is strictly one-way-only to the signal. -/
theorem blind_background_patterns_agree_but_rewrite_classes_differ
    {tₛ t_b t_b₁ t_b₂ : Token} (hsb : tₛ ≠ t_b) (hs1 : tₛ ≠ t_b₁) (hs2 : tₛ ≠ t_b₂)
    (h12 : t_b₁ ≠ t_b₂) (Iₛ I_b : NonemptyInterval ℚ) (hIb : I_b.fst < I_b.snd) (d : Dim) :
    forgetTokens (.sub (.add (.meas tₛ Iₛ d) (.meas t_b I_b d)) (.meas t_b I_b d)) =
      forgetTokens (.sub (.add (.meas tₛ Iₛ d) (.meas t_b₁ I_b d)) (.meas t_b₂ I_b d)) ∧
    blindEnclosure (forgetTokens
        (.sub (.add (.meas tₛ Iₛ d) (.meas t_b I_b d)) (.meas t_b I_b d))) =
      blindEnclosure (forgetTokens
        (.sub (.add (.meas tₛ Iₛ d) (.meas t_b₁ I_b d)) (.meas t_b₂ I_b d))) ∧
    Interchangeable
      (.sub (.add (.meas tₛ Iₛ d) (.meas t_b I_b d)) (.meas t_b I_b d))
      (.meas tₛ Iₛ d) ∧
    OneWayOnly
      (.sub (.add (.meas tₛ Iₛ d) (.meas t_b₁ I_b d)) (.meas t_b₂ I_b d))
      (.meas tₛ Iₛ d) := by
  exact ⟨rfl, rfl,
    shared_offset_subtraction_interchangeable_signal hsb Iₛ I_b d,
    distinct_background_subtraction_one_way_only_to_signal hs1 hs2 h12 Iₛ I_b hIb d⟩

/-- Theorem "Blind agreement with rewrite-class disagreement", item 3 (Section 5,
`main.tex:601-626`): same-token and distinct-token self-division over a positive nondegenerate
interval have identical token-erased syntax and identical blind enclosures, yet the former is
interchangeable with `Expr.exact 1 d` while the latter is strictly one-way-only to
`Expr.exact 1 d`. -/
theorem blind_division_patterns_agree_but_rewrite_classes_differ
    {t t₁ t₂ : Token} (ht : t₁ ≠ t₂) (I : NonemptyInterval ℚ)
    (hpos : 0 < I.fst) (hI : I.fst < I.snd) (d : Dim) :
    forgetTokens (.div (.meas t I d) (.meas t I d)) =
      forgetTokens (.div (.meas t₁ I d) (.meas t₂ I d)) ∧
    blindEnclosure (forgetTokens (.div (.meas t I d) (.meas t I d))) =
      blindEnclosure (forgetTokens (.div (.meas t₁ I d) (.meas t₂ I d))) ∧
    Interchangeable (.div (.meas t I d) (.meas t I d)) (.exact 1 d) ∧
    OneWayOnly (.div (.meas t₁ I d) (.meas t₂ I d)) (.exact 1 d) := by
  exact ⟨rfl, rfl,
    same_token_division_interchangeable_exact_one_positive t I hpos d,
    distinct_token_division_one_way_only_to_exact_one_positive ht I hpos hI d⟩

/-- Provenance-blind insufficiency corollary (Section 5, `main.tex:628-632`): whenever there exist
at least two distinct tokens and at least one dimension tag, no relation on token-erased syntax
can recover token-sensitive interchangeability. -/
theorem no_blind_classifier_for_interchangeability [Nontrivial Token] [Nonempty Dim] :
    ¬ ∃ f : BlindExpr Dim → BlindExpr Dim → Prop,
      ∀ e₁ e₂ : Expr Token Dim,
        f (forgetTokens e₁) (forgetTokens e₂) ↔ Interchangeable e₁ e₂ := by
  rintro ⟨f, hf⟩
  rcases exists_pair_ne Token with ⟨t₁, t₂, ht⟩
  rcases ‹Nonempty Dim› with ⟨d⟩
  have hI : exampleIntervalTwoFive.fst < exampleIntervalTwoFive.snd := by
    simp only [exampleIntervalTwoFive_fst, exampleIntervalTwoFive_snd]
    norm_num
  have hsep := blind_cancellation_patterns_agree_but_rewrite_classes_differ
    (t := t₁) ht exampleIntervalTwoFive hI d
  have h1 : f (forgetTokens (.sub (.meas t₁ exampleIntervalTwoFive d)
      (.meas t₁ exampleIntervalTwoFive d))) (forgetTokens (.exact 0 d)) :=
    (hf _ _).mpr hsep.2.2.1
  rw [hsep.1] at h1
  exact oneWayOnly_not_interchangeable hsep.2.2.2 ((hf _ _).mp h1)

/-- Provenance-blind enclosure insufficiency corollary (Section 5, `main.tex:628-632`): whenever
there exist at least two distinct tokens and at least one dimension tag, no relation on blind
enclosures can recover token-sensitive interchangeability. -/
theorem no_blind_enclosure_classifier_for_interchangeability [Nontrivial Token] [Nonempty Dim] :
    ¬ ∃ f : Set ℚ → Set ℚ → Prop,
      ∀ e₁ e₂ : Expr Token Dim,
        f (blindEnclosure (forgetTokens e₁)) (blindEnclosure (forgetTokens e₂)) ↔
          Interchangeable e₁ e₂ := by
  rintro ⟨f, hf⟩
  refine no_blind_classifier_for_interchangeability (Token := Token) (Dim := Dim)
    ⟨fun b₁ b₂ ↦ f (blindEnclosure b₁) (blindEnclosure b₂), fun e₁ e₂ ↦ hf e₁ e₂⟩

end LimitationTheorems

section ConcreteWitness

/-- Closed rational interval `[10, 12]` used as a signal interval in the joint non-vacuity
witness. -/
def witnessSignalInterval : NonemptyInterval ℚ :=
  ⟨⟨10, 12⟩, by norm_num⟩

/-- Joint non-vacuity witness instantiating the cancellation, background-subtraction, and
self-division blind-agreement/rewrite-disagreement theorems simultaneously on concrete
non-degenerate tokens (`0, 1, 2 : ℕ`), dimension tag `"m" : String`, and closed rational
intervals `[10, 12]` and `[2, 5]`. -/
theorem concrete_witness_all_families :
    (Interchangeable (Token := ℕ) (Dim := String)
        (.sub (.meas 0 exampleIntervalTwoFive "m") (.meas 0 exampleIntervalTwoFive "m"))
        (.exact 0 "m") ∧
      OneWayOnly (Token := ℕ) (Dim := String)
        (.sub (.meas 0 exampleIntervalTwoFive "m") (.meas 1 exampleIntervalTwoFive "m"))
        (.exact 0 "m")) ∧
    (Interchangeable (Token := ℕ) (Dim := String)
        (.sub (.add (.meas 0 witnessSignalInterval "m") (.meas 1 exampleIntervalTwoFive "m"))
          (.meas 1 exampleIntervalTwoFive "m"))
        (.meas 0 witnessSignalInterval "m") ∧
      OneWayOnly (Token := ℕ) (Dim := String)
        (.sub (.add (.meas 0 witnessSignalInterval "m") (.meas 1 exampleIntervalTwoFive "m"))
          (.meas 2 exampleIntervalTwoFive "m"))
        (.meas 0 witnessSignalInterval "m")) ∧
    (Interchangeable (Token := ℕ) (Dim := String)
        (.div (.meas 0 exampleIntervalTwoFive "m") (.meas 0 exampleIntervalTwoFive "m"))
        (.exact 1 "m") ∧
      OneWayOnly (Token := ℕ) (Dim := String)
        (.div (.meas 0 exampleIntervalTwoFive "m") (.meas 1 exampleIntervalTwoFive "m"))
        (.exact 1 "m")) := by
  have hpos : (0 : ℚ) < exampleIntervalTwoFive.fst := by
    simp only [exampleIntervalTwoFive_fst]
    norm_num
  have hnd : exampleIntervalTwoFive.fst < exampleIntervalTwoFive.snd := by
    simp only [exampleIntervalTwoFive_fst, exampleIntervalTwoFive_snd]
    norm_num
  have h01 : (0 : ℕ) ≠ 1 := by decide
  have h02 : (0 : ℕ) ≠ 2 := by decide
  have h12 : (1 : ℕ) ≠ 2 := by decide
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact same_token_subtraction_interchangeable_exact_zero 0 exampleIntervalTwoFive "m"
  · exact distinct_token_subtraction_one_way_only_to_exact_zero h01 exampleIntervalTwoFive hnd "m"
  · exact shared_offset_subtraction_interchangeable_signal h01
      witnessSignalInterval exampleIntervalTwoFive "m"
  · exact distinct_background_subtraction_one_way_only_to_signal h01 h02 h12
      witnessSignalInterval exampleIntervalTwoFive hnd "m"
  · exact same_token_division_interchangeable_exact_one_positive 0
      exampleIntervalTwoFive hpos "m"
  · exact distinct_token_division_one_way_only_to_exact_one_positive h01
      exampleIntervalTwoFive hpos hnd "m"

end ConcreteWitness

end Papers.arxiv_2604_07626
