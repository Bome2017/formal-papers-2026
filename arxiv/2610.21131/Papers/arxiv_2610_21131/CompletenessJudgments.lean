module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jason Z. S. Hu, "Normalization by Evaluation with Substitutions as Operations",
arXiv:2610.21131 (v1), https://arxiv.org/abs/2610.21131v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2610_21131.CompletenessCtxPer

/-!
# Semantic Judgments and Universe PER Inversion Helpers (`sec_comp.tex:1615–1794`)

This module formalizes Section 6.9 and existential/elimination helpers for `UnivPer`,
`SemSubty`, and `CtxPer` of Jason Z. S. Hu,
*"Normalization by Evaluation with Substitutions as Operations"* (`arXiv:2610.21131v1`),
under standard Lean axioms.

## Main declarations

* `RelFour`: four-value relatedness pattern `{x₁, x₂, x₃, x₄} ⊆ R`.
* `UnivPer.uPi_of_exists`, `UnivPer.pi_mem_elim`, `UnivPer.pi_mem_of_eval`,
  `SemSubty.subPi_of_exists`, `CtxPer.ext_of_exists`, `CtxPer.ext_tail`,
  `CtxPer.ext_mem_drop`, `CtxPer.ext_mem_unpack`, `CtxPer.ext_mem_head`,
  `CtxPer.ext_mem_of_eval`, `CtxPer.envExt_mem_of_eval`: ergonomic constructors and
  inversion lemmas for `UnivPer`, `SemSubty`, and `CtxPer`.
* `SemWk`, `semWk_id`, `semWk_shift`, `semWk_comp`: semantic weakening judgment and closure
  rules.
* `SemSubstEq`, `SemTermEqAt`, `SemTermEq`, `SemSubtyJudgeAt`, `SemSubtyJudge`, `SemCtxWf`,
  `SemCtxWf.ctxPer`: semantic judgments for substitutions, terms, subtyping, and contexts.

## Source correspondence

* Semantic judgments (`\label{sec:comp:sem-judge}`, `sec_comp.tex:1615–1794`):
  `\label{def:sem-wk-judge}` (`SemWk`), `\label{lem:sem-wk-id}` (`semWk_id`),
  `\label{lem:sem-wk-shift}` (`semWk_shift`), `\label{lem:sem-wk-comp}` (`semWk_comp`),
  `\label{def:sem-subst-eq}` (`SemSubstEq`), `\label{def:sem-term-eq}` (`SemTermEqAt`,
  `SemTermEq`), `\label{def:sem-subty-judge}` (`SemSubtyJudgeAt`, `SemSubtyJudge`),
  `\label{def:sem-ctx}` (`SemCtxWf`), `\label{lem:sem-ctx-per}` (`SemCtxWf.ctxPer`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_21131

/-! ## Four-Value Relatedness `{a₁, a₂, a₃, a₄} ⊆ R` (`sec_comp.tex:1617–1622`) -/

/-- The four-value relatedness pattern `{x₁, x₂, x₃, x₄} ⊆ R`, defined as the chain
`R x₁ x₂ ∧ R x₂ x₃ ∧ R x₃ x₄`. -/
def RelFour {α : Type*} (R : α → α → Prop) (x₁ x₂ x₃ x₄ : α) : Prop :=
  R x₁ x₂ ∧ R x₂ x₃ ∧ R x₃ x₄

/-- Equivalence unfolding `RelFour R x₁ x₂ x₃ x₄`. -/
theorem relFour_iff {α : Type*} {R : α → α → Prop} {x₁ x₂ x₃ x₄ : α} :
    RelFour R x₁ x₂ x₃ x₄ ↔ R x₁ x₂ ∧ R x₂ x₃ ∧ R x₃ x₄ :=
  Iff.rfl

/-- Constructor for `RelFour R x₁ x₂ x₃ x₄` from the three consecutive chain links. -/
theorem RelFour.mk {α : Type*} {R : α → α → Prop} {x₁ x₂ x₃ x₄ : α}
    (h12 : R x₁ x₂) (h23 : R x₂ x₃) (h34 : R x₃ x₄) : RelFour R x₁ x₂ x₃ x₄ :=
  ⟨h12, h23, h34⟩

/-- First link `R x₁ x₂` of `RelFour R x₁ x₂ x₃ x₄`. -/
theorem RelFour.r12 {α : Type*} {R : α → α → Prop} {x₁ x₂ x₃ x₄ : α}
    (h : RelFour R x₁ x₂ x₃ x₄) : R x₁ x₂ := h.1

/-- Second link `R x₂ x₃` of `RelFour R x₁ x₂ x₃ x₄`. -/
theorem RelFour.r23 {α : Type*} {R : α → α → Prop} {x₁ x₂ x₃ x₄ : α}
    (h : RelFour R x₁ x₂ x₃ x₄) : R x₂ x₃ := h.2.1

/-- Third link `R x₃ x₄` of `RelFour R x₁ x₂ x₃ x₄`. -/
theorem RelFour.r34 {α : Type*} {R : α → α → Prop} {x₁ x₂ x₃ x₄ : α}
    (h : RelFour R x₁ x₂ x₃ x₄) : R x₃ x₄ := h.2.2

/-- Relatedness `R x₁ x₃` from `RelFour R x₁ x₂ x₃ x₄` when `R` is a PER. -/
theorem RelFour.r13 {α : Type*} {R : α → α → Prop} {x₁ x₂ x₃ x₄ : α}
    (hR : IsPer R) (h : RelFour R x₁ x₂ x₃ x₄) : R x₁ x₃ :=
  hR.trans h.1 h.2.1

/-- Relatedness `R x₂ x₄` from `RelFour R x₁ x₂ x₃ x₄` when `R` is a PER. -/
theorem RelFour.r24 {α : Type*} {R : α → α → Prop} {x₁ x₂ x₃ x₄ : α}
    (hR : IsPer R) (h : RelFour R x₁ x₂ x₃ x₄) : R x₂ x₄ :=
  hR.trans h.2.1 h.2.2

/-- End-to-end relatedness `R x₁ x₄` from `RelFour R x₁ x₂ x₃ x₄` when `R` is a PER. -/
theorem RelFour.r14 {α : Type*} {R : α → α → Prop} {x₁ x₂ x₃ x₄ : α}
    (hR : IsPer R) (h : RelFour R x₁ x₂ x₃ x₄) : R x₁ x₄ :=
  hR.trans (h.r13 hR) h.2.2

/-- Reversed first link `R x₂ x₁` from `RelFour R x₁ x₂ x₃ x₄` when `R` is a PER. -/
theorem RelFour.r21 {α : Type*} {R : α → α → Prop} {x₁ x₂ x₃ x₄ : α}
    (hR : IsPer R) (h : RelFour R x₁ x₂ x₃ x₄) : R x₂ x₁ :=
  hR.symm h.1

/-- Reversed second link `R x₃ x₂` from `RelFour R x₁ x₂ x₃ x₄` when `R` is a PER. -/
theorem RelFour.r32 {α : Type*} {R : α → α → Prop} {x₁ x₂ x₃ x₄ : α}
    (hR : IsPer R) (h : RelFour R x₁ x₂ x₃ x₄) : R x₃ x₂ :=
  hR.symm h.2.1

/-- Reversed third link `R x₄ x₃` from `RelFour R x₁ x₂ x₃ x₄` when `R` is a PER. -/
theorem RelFour.r43 {α : Type*} {R : α → α → Prop} {x₁ x₂ x₃ x₄ : α}
    (hR : IsPer R) (h : RelFour R x₁ x₂ x₃ x₄) : R x₄ x₃ :=
  hR.symm h.2.2

/-- Reversed relatedness `R x₃ x₁` from `RelFour R x₁ x₂ x₃ x₄` when `R` is a PER. -/
theorem RelFour.r31 {α : Type*} {R : α → α → Prop} {x₁ x₂ x₃ x₄ : α}
    (hR : IsPer R) (h : RelFour R x₁ x₂ x₃ x₄) : R x₃ x₁ :=
  hR.symm (h.r13 hR)

/-- Reversed relatedness `R x₄ x₂` from `RelFour R x₁ x₂ x₃ x₄` when `R` is a PER. -/
theorem RelFour.r42 {α : Type*} {R : α → α → Prop} {x₁ x₂ x₃ x₄ : α}
    (hR : IsPer R) (h : RelFour R x₁ x₂ x₃ x₄) : R x₄ x₂ :=
  hR.symm (h.r24 hR)

/-- Reversed end-to-end relatedness `R x₄ x₁` from `RelFour R x₁ x₂ x₃ x₄` when `R` is a PER. -/
theorem RelFour.r41 {α : Type*} {R : α → α → Prop} {x₁ x₂ x₃ x₄ : α}
    (hR : IsPer R) (h : RelFour R x₁ x₂ x₃ x₄) : R x₄ x₁ :=
  hR.symm (h.r14 hR)

/-- Self-relatedness `R x₁ x₁` from `RelFour R x₁ x₂ x₃ x₄` when `R` is a PER. -/
theorem RelFour.r11 {α : Type*} {R : α → α → Prop} {x₁ x₂ x₃ x₄ : α}
    (hR : IsPer R) (h : RelFour R x₁ x₂ x₃ x₄) : R x₁ x₁ :=
  hR.self_left h.1

/-- Self-relatedness `R x₂ x₂` from `RelFour R x₁ x₂ x₃ x₄` when `R` is a PER. -/
theorem RelFour.r22 {α : Type*} {R : α → α → Prop} {x₁ x₂ x₃ x₄ : α}
    (hR : IsPer R) (h : RelFour R x₁ x₂ x₃ x₄) : R x₂ x₂ :=
  hR.self_right h.1

/-- Self-relatedness `R x₃ x₃` from `RelFour R x₁ x₂ x₃ x₄` when `R` is a PER. -/
theorem RelFour.r33 {α : Type*} {R : α → α → Prop} {x₁ x₂ x₃ x₄ : α}
    (hR : IsPer R) (h : RelFour R x₁ x₂ x₃ x₄) : R x₃ x₃ :=
  hR.self_left h.2.2

/-- Self-relatedness `R x₄ x₄` from `RelFour R x₁ x₂ x₃ x₄` when `R` is a PER. -/
theorem RelFour.r44 {α : Type*} {R : α → α → Prop} {x₁ x₂ x₃ x₄ : α}
    (hR : IsPer R) (h : RelFour R x₁ x₂ x₃ x₄) : R x₄ x₄ :=
  hR.self_right h.2.2

/-- Reversal `RelFour R x₄ x₃ x₂ x₁` of `RelFour R x₁ x₂ x₃ x₄` when `R` is a PER. -/
theorem RelFour.reverse {α : Type*} {R : α → α → Prop} {x₁ x₂ x₃ x₄ : α}
    (hR : IsPer R) (h : RelFour R x₁ x₂ x₃ x₄) : RelFour R x₄ x₃ x₂ x₁ :=
  ⟨h.r43 hR, h.r32 hR, h.r21 hR⟩

/-- Constant four-tuple `RelFour R x x x x` from `R x x`. -/
theorem RelFour.of_const {α : Type*} {R : α → α → Prop} {x : α} (hx : R x x) :
    RelFour R x x x x :=
  ⟨hx, hx, hx⟩

/-- Transport of `RelFour` along pointwise relational equivalence `RelEquiv R R'`. -/
theorem RelFour.of_relEquiv {α : Type*} {R R' : α → α → Prop} {x₁ x₂ x₃ x₄ : α}
    (hEq : RelEquiv R R') (h : RelFour R x₁ x₂ x₃ x₄) :
    RelFour R' x₁ x₂ x₃ x₄ :=
  ⟨(hEq.iff _ _).mp h.1, (hEq.iff _ _).mp h.2.1, (hEq.iff _ _).mp h.2.2⟩

/-- `UnivPer i · · R` is a PER on types `D`. -/
theorem isPer_univPer {i : ℕ} {R : D → D → Prop} :
    IsPer (fun X Y => UnivPer i X Y R) :=
  isPer_iff.mpr ⟨fun hXY => hXY.symm, fun hXY hYZ => hXY.trans hYZ⟩

/-- Transport of a four-value `UnivPer i` chain along right-equivalence `RelEquiv R R'`. -/
theorem RelFour.univPer_relEquiv {i : ℕ} {R R' : D → D → Prop} {A₁ A₂ A₃ A₄ : D}
    (h : RelFour (fun X Y => UnivPer i X Y R) A₁ A₂ A₃ A₄) (hEq : RelEquiv R R') :
    RelFour (fun X Y => UnivPer i X Y R') A₁ A₂ A₃ A₄ :=
  ⟨h.1.relEquiv_right hEq, h.2.1.relEquiv_right hEq, h.2.2.relEquiv_right hEq⟩

/-! ## Ergonomic Constructors and Inversion Lemmas for `UnivPer`, `SemSubty`, and `CtxPer` -/

/-- Existential form of `UnivPer.uPi`: constructs `Π(A, T, ρ) ≈ Π(A', T', ρ') ∈ 𝒰_i ↘ R`
from pointwise existential codomain evaluations. -/
theorem UnivPer.uPi_of_exists {i : ℕ} {A A' : D} {T T' : Exp} {ρ ρ' : Env}
    {R_I : D → D → Prop}
    (hA : UnivPer i A A' R_I)
    (hCod : ∀ {a a' : D}, R_I a a' →
      ∃ B B' : D, ∃ R_B : D → D → Prop,
        Eval T (envExt ρ a) B ∧ Eval T' (envExt ρ' a') B' ∧ UnivPer i B B' R_B) :
    ∃ R : D → D → Prop,
      UnivPer i (.pi A T ρ) (.pi A' T' ρ') R ∧
      (∀ f f' : D, R f f' ↔
        ∀ {a a' : D}, R_I a a' →
          ∃ B B' : D, ∃ R_B : D → D → Prop, ∃ c c' : D,
            Eval T (envExt ρ a) B ∧ Eval T' (envExt ρ' a') B' ∧
            UnivPer i B B' R_B ∧ EvalApp f a c ∧ EvalApp f' a' c' ∧ R_B c c') := by
  let B : ∀ {a a' : D}, R_I a a' → D := fun h => Classical.choose (hCod h)
  have hB_spec : ∀ {a a' : D} (h : R_I a a'),
      ∃ B' : D, ∃ R_B : D → D → Prop,
        Eval T (envExt ρ a) (B h) ∧ Eval T' (envExt ρ' a') B' ∧ UnivPer i (B h) B' R_B :=
    fun h => Classical.choose_spec (hCod h)
  let B' : ∀ {a a' : D}, R_I a a' → D := fun h => Classical.choose (hB_spec h)
  have hB'_spec : ∀ {a a' : D} (h : R_I a a'),
      ∃ R_B : D → D → Prop,
        Eval T (envExt ρ a) (B h) ∧ Eval T' (envExt ρ' a') (B' h) ∧
        UnivPer i (B h) (B' h) R_B :=
    fun h => Classical.choose_spec (hB_spec h)
  let R_O : ∀ {a a' : D}, R_I a a' → D → D → Prop := fun h => Classical.choose (hB'_spec h)
  have hRO_spec : ∀ {a a' : D} (h : R_I a a'),
      Eval T (envExt ρ a) (B h) ∧ Eval T' (envExt ρ' a') (B' h) ∧
      UnivPer i (B h) (B' h) (R_O h) :=
    fun h => Classical.choose_spec (hB'_spec h)
  refine ⟨PiPer R_I R_O,
    UnivPer.uPi hA hA.isPer (fun h => (hRO_spec h).1) (fun h => (hRO_spec h).2.1)
      (fun h => (hRO_spec h).2.2) (RelEquiv.refl _),
    fun f f' => (piPer_iff).trans ?_⟩
  constructor
  · intro hf a a' ha
    rcases hf ha with ⟨c, c', hc, hc', hcc'⟩
    exact ⟨B ha, B' ha, R_O ha, c, c',
      (hRO_spec ha).1, (hRO_spec ha).2.1, (hRO_spec ha).2.2, hc, hc', hcc'⟩
  · intro hf a a' ha
    rcases hf ha with ⟨B₁, B₂, R_B, c, c', hB₁, _, hUB, hc, hc', hcc'⟩
    have hEqB : B₁ = B ha := hB₁.det (hRO_spec ha).1
    have hUB' : UnivPer i (B ha) B₂ R_B := hEqB ▸ hUB
    have hEqR : RelEquiv R_B (R_O ha) := UnivPer.functional hUB' (hRO_spec ha).2.2
    exact ⟨c, c', hc, hc', (hEqR.iff c c').mp hcc'⟩

/-- Membership elimination for `Π(A, T, ρ) ≈ Π(A', T', ρ') ∈ 𝒰_i ↘ R`. -/
theorem UnivPer.pi_mem_elim {i j : ℕ} {A A' B B' : D} {T T' : Exp} {ρ ρ' : Env}
    {R R_I R_B : D → D → Prop} {f f' a a' : D}
    (hPi : UnivPer i (.pi A T ρ) (.pi A' T' ρ') R)
    (hA : UnivPer i A A' R_I)
    (hf : R f f') (ha : R_I a a')
    (hBT : Eval T (envExt ρ a) B) (_hBT' : Eval T' (envExt ρ' a') B')
    (hUB : UnivPer j B B' R_B) :
    ∃ c c' : D, EvalApp f a c ∧ EvalApp f' a' c' ∧ R_B c c' := by
  rw [univPer_iff] at hPi
  cases hPi with
  | @uPi _ _ _ _ _ _ R_I0 B₀ B₀' R_O _ hA0 _ hBT0 _ hCod0 hR0 =>
    have hEqI : RelEquiv R_I R_I0 := UnivPer.functional hA (univPer_iff.mpr hA0)
    have ha0 : R_I0 a a' := (hEqI.iff a a').mp ha
    rcases piPer_iff.mp ((hR0.iff f f').mp hf) ha0 with ⟨c, c', hc, hc', hcc'⟩
    have hEqB : B = B₀ ha0 := hBT.det (hBT0 ha0)
    have hU0 : UnivPer i B (B₀' ha0) (R_O ha0) := hEqB ▸ univPer_iff.mpr (hCod0 ha0)
    have hEqO : RelEquiv (R_O ha0) R_B := UnivPer.functional hU0 hUB
    exact ⟨c, c', hc, hc', (hEqO.iff c c').mp hcc'⟩

/-- Membership introduction for `Π(A, T, ρ) ≈ Π(A', T', ρ') ∈ 𝒰_i ↘ R`. -/
theorem UnivPer.pi_mem_of_eval {i : ℕ} {A A' : D} {T T' : Exp} {ρ ρ' : Env}
    {R R_I : D → D → Prop} {f f' : D}
    (hPi : UnivPer i (.pi A T ρ) (.pi A' T' ρ') R)
    (hA : UnivPer i A A' R_I)
    (happ : ∀ {a a' : D}, R_I a a' →
      ∃ B B' : D, ∃ R_B : D → D → Prop, ∃ c c' : D,
        Eval T (envExt ρ a) B ∧ Eval T' (envExt ρ' a') B' ∧
        UnivPer i B B' R_B ∧ EvalApp f a c ∧ EvalApp f' a' c' ∧ R_B c c') :
    R f f' := by
  rw [univPer_iff] at hPi
  cases hPi with
  | @uPi _ _ _ _ _ _ R_I0 B₀ B₀' R_O _ hA0 _ hBT0 _ hCod0 hR0 =>
    have hEqI : RelEquiv R_I R_I0 := UnivPer.functional hA (univPer_iff.mpr hA0)
    apply (hR0.iff f f').mpr
    refine piPer_iff.mpr (fun {a a'} ha0 => ?_)
    have ha : R_I a a' := (hEqI.iff a a').mpr ha0
    rcases happ ha with ⟨B, B', R_B, c, c', hBT, _, hUB, hc, hc', hcc'⟩
    have hEqB : B = B₀ ha0 := hBT.det (hBT0 ha0)
    have hU0 : UnivPer i B (B₀' ha0) (R_O ha0) := hEqB ▸ univPer_iff.mpr (hCod0 ha0)
    have hEqO : RelEquiv R_B (R_O ha0) := UnivPer.functional hUB hU0
    exact ⟨c, c', hc, hc', (hEqO.iff c c').mp hcc'⟩

/-- Existential form of `SemSubty.subPi`: constructs `Π(A, T, ρ) <:_i Π(A', T', ρ')` from
pointwise existential codomain evaluations. -/
theorem SemSubty.subPi_of_exists {i : ℕ} {A A' : D} {T T' : Exp} {ρ ρ' : Env}
    {R_I : D → D → Prop}
    (hA : UnivPer i A A' R_I)
    (hCod : ∀ {a a' : D}, R_I a a' →
      ∃ B B' : D, Eval T (envExt ρ a) B ∧ Eval T' (envExt ρ' a') B' ∧ SemSubty i B B')
    (hPi1 : UnivElem i (.pi A T ρ) (.pi A T ρ))
    (hPi2 : UnivElem i (.pi A' T' ρ') (.pi A' T' ρ')) :
    SemSubty i (.pi A T ρ) (.pi A' T' ρ') := by
  let B : ∀ {a a' : D}, R_I a a' → D := fun h => Classical.choose (hCod h)
  have hB_spec : ∀ {a a' : D} (h : R_I a a'),
      ∃ B' : D, Eval T (envExt ρ a) (B h) ∧ Eval T' (envExt ρ' a') B' ∧ SemSubty i (B h) B' :=
    fun h => Classical.choose_spec (hCod h)
  let B' : ∀ {a a' : D}, R_I a a' → D := fun h => Classical.choose (hB_spec h)
  have hB'_spec : ∀ {a a' : D} (h : R_I a a'),
      Eval T (envExt ρ a) (B h) ∧ Eval T' (envExt ρ' a') (B' h) ∧ SemSubty i (B h) (B' h) :=
    fun h => Classical.choose_spec (hB_spec h)
  exact SemSubty.subPi hA (fun h => (hB'_spec h).1) (fun h => (hB'_spec h).2.1)
    (fun h => (hB'_spec h).2.2) hPi1 hPi2

/-- Existential form of `CtxPer.ext`: constructs `∃ R, CtxPer (S :: Γ) (S' :: Γ') R` from
pointwise existential head evaluations. -/
theorem CtxPer.ext_of_exists {Γ Γ' : Ctx} {S S' : Exp} {i : ℕ}
    {R_T : Env → Env → Prop}
    (hT : CtxPer Γ Γ' R_T)
    (hHead : ∀ {ρ ρ' : Env}, R_T ρ ρ' →
      ∃ A A' : D, ∃ R_S : D → D → Prop,
        Eval S ρ A ∧ Eval S' ρ' A' ∧ UnivPer i A A' R_S) :
    ∃ R : Env → Env → Prop, CtxPer (S :: Γ) (S' :: Γ') R := by
  let A : ∀ {ρ ρ' : Env}, R_T ρ ρ' → D := fun h => Classical.choose (hHead h)
  have hA_spec : ∀ {ρ ρ' : Env} (h : R_T ρ ρ'),
      ∃ A' : D, ∃ R_S : D → D → Prop,
        Eval S ρ (A h) ∧ Eval S' ρ' A' ∧ UnivPer i (A h) A' R_S :=
    fun h => Classical.choose_spec (hHead h)
  let A' : ∀ {ρ ρ' : Env}, R_T ρ ρ' → D := fun h => Classical.choose (hA_spec h)
  have hA'_spec : ∀ {ρ ρ' : Env} (h : R_T ρ ρ'),
      ∃ R_S : D → D → Prop,
        Eval S ρ (A h) ∧ Eval S' ρ' (A' h) ∧ UnivPer i (A h) (A' h) R_S :=
    fun h => Classical.choose_spec (hA_spec h)
  let R_H : ∀ {ρ ρ' : Env}, R_T ρ ρ' → D → D → Prop := fun h => Classical.choose (hA'_spec h)
  have hRH_spec : ∀ {ρ ρ' : Env} (h : R_T ρ ρ'),
      Eval S ρ (A h) ∧ Eval S' ρ' (A' h) ∧ UnivPer i (A h) (A' h) (R_H h) :=
    fun h => Classical.choose_spec (hA'_spec h)
  exact ⟨CtxExtPer R_T R_H,
    CtxPer.ext hT hT.isPer (fun h => (hRH_spec h).1) (fun h => (hRH_spec h).2.1)
      (fun h => (hRH_spec h).2.2) (RelEquiv.refl _)⟩

/-- Tail projection from `CtxPer (S :: Γ) (S' :: Γ') R`. -/
theorem CtxPer.ext_tail {Γ Γ' : Ctx} {S S' : Exp} {R : Env → Env → Prop}
    (hExt : CtxPer (S :: Γ) (S' :: Γ') R) :
    ∃ R_T : Env → Env → Prop, CtxPer Γ Γ' R_T := by
  cases hExt with
  | ext hT _ _ _ _ _ => exact ⟨_, hT⟩

/-- Tail environment relatedness from `CtxPer (S :: Γ) (S' :: Γ') R`. -/
theorem CtxPer.ext_mem_drop {Γ Γ' : Ctx} {S S' : Exp} {R R_T : Env → Env → Prop}
    {ρ ρ' : Env}
    (hExt : CtxPer (S :: Γ) (S' :: Γ') R) (hT : CtxPer Γ Γ' R_T) (hρ : R ρ ρ') :
    R_T (envDrop ρ) (envDrop ρ') := by
  cases hExt with
  | ext hT0 _ _ _ _ hR0 =>
    rcases ctxExtPer_iff.mp ((hR0.iff ρ ρ').mp hρ) with ⟨hd0, _⟩
    exact ((CtxPer.functional hT0 hT).iff _ _).mp hd0

/-- Unpacks head and tail relatedness from `CtxPer (S :: Γ) (S' :: Γ') R`. -/
theorem CtxPer.ext_mem_unpack {Γ Γ' : Ctx} {S S' : Exp} {R R_T : Env → Env → Prop}
    {ρ ρ' : Env}
    (hExt : CtxPer (S :: Γ) (S' :: Γ') R) (hT : CtxPer Γ Γ' R_T) (hρ : R ρ ρ') :
    R_T (envDrop ρ) (envDrop ρ') ∧
      ∃ i : ℕ, ∃ A A' : D, ∃ R_S : D → D → Prop,
        Eval S (envDrop ρ) A ∧ Eval S' (envDrop ρ') A' ∧
        UnivPer i A A' R_S ∧ R_S (ρ 0) (ρ' 0) := by
  cases hExt with
  | @ext _ _ _ _ i R_T0 A₀ A₀' R_H0 _ hT0 _ hAS0 hAS0' hHead0 hR0 =>
    rcases ctxExtPer_iff.mp ((hR0.iff ρ ρ').mp hρ) with ⟨hd0, h0⟩
    have hd : R_T (envDrop ρ) (envDrop ρ') := ((CtxPer.functional hT0 hT).iff _ _).mp hd0
    exact ⟨hd, i, A₀ hd0, A₀' hd0, R_H0 hd0,
      hAS0 hd0, hAS0' hd0, hHead0 hd0, h0⟩

/-- Head value relatedness in any PER `R_S` governing `⟦S⟧(ρ[⇑])` from
`CtxPer (S :: Γ) (S' :: Γ') R`. -/
theorem CtxPer.ext_mem_head {Γ Γ' : Ctx} {S S' : Exp} {j : ℕ}
    {R : Env → Env → Prop} {A B : D} {R_S : D → D → Prop} {ρ ρ' : Env}
    (hExt : CtxPer (S :: Γ) (S' :: Γ') R) (hρ : R ρ ρ')
    (hA : Eval S (envDrop ρ) A) (hU : UnivPer j A B R_S) :
    R_S (ρ 0) (ρ' 0) := by
  cases hExt with
  | @ext _ _ _ _ i R_T0 A₀ A₀' R_H0 _ _ _ hAS0 _ hHead0 hR0 =>
    rcases ctxExtPer_iff.mp ((hR0.iff ρ ρ').mp hρ) with ⟨hd0, h0⟩
    have hEqA : A = A₀ hd0 := hA.det (hAS0 hd0)
    have hU0 : UnivPer i A (A₀' hd0) (R_H0 hd0) := hEqA ▸ hHead0 hd0
    have hEqR : RelEquiv (R_H0 hd0) R_S := UnivPer.functional hU0 hU
    exact (hEqR.iff _ _).mp h0

/-- Membership introduction for `CtxPer (S :: Γ) (S' :: Γ') R` from tail relatedness and
head relatedness in any PER `R_S` governing `⟦S⟧(ρ[⇑])`. -/
theorem CtxPer.ext_mem_of_eval {Γ Γ' : Ctx} {S S' : Exp} {j : ℕ}
    {R R_T : Env → Env → Prop} {A B : D} {R_S : D → D → Prop} {ρ ρ' : Env}
    (hExt : CtxPer (S :: Γ) (S' :: Γ') R) (hT : CtxPer Γ Γ' R_T)
    (hd : R_T (envDrop ρ) (envDrop ρ'))
    (hA : Eval S (envDrop ρ) A) (hU : UnivPer j A B R_S)
    (h0 : R_S (ρ 0) (ρ' 0)) :
    R ρ ρ' := by
  cases hExt with
  | @ext _ _ _ _ i R_T0 A₀ A₀' R_H0 _ hT0 _ hAS0 _ hHead0 hR0 =>
    have hd0 : R_T0 (envDrop ρ) (envDrop ρ') := ((CtxPer.functional hT hT0).iff _ _).mp hd
    have hEqA : A = A₀ hd0 := hA.det (hAS0 hd0)
    have hU0 : UnivPer i A (A₀' hd0) (R_H0 hd0) := hEqA ▸ hHead0 hd0
    have hEqR : RelEquiv R_S (R_H0 hd0) := UnivPer.functional hU hU0
    exact (hR0.iff ρ ρ').mpr (ctxExtPer_iff.mpr ⟨hd0, (hEqR.iff _ _).mp h0⟩)

/-- Specialized membership introduction for extended environments `envExt ρ a` and
`envExt ρ' a'`. -/
theorem CtxPer.envExt_mem_of_eval {Γ Γ' : Ctx} {S S' : Exp} {j : ℕ}
    {R R_T : Env → Env → Prop} {A B : D} {R_S : D → D → Prop} {ρ ρ' : Env} {a a' : D}
    (hExt : CtxPer (S :: Γ) (S' :: Γ') R) (hT : CtxPer Γ Γ' R_T)
    (hρ : R_T ρ ρ') (hA : Eval S ρ A) (hU : UnivPer j A B R_S) (ha : R_S a a') :
    R (envExt ρ a) (envExt ρ' a') := by
  apply hExt.ext_mem_of_eval hT
  · simpa [envDrop_envExt] using hρ
  · simpa [envDrop_envExt] using hA
  · exact hU
  · simpa using ha

/-! ## Section 6.9: Semantic Judgments (`\label{sec:comp:sem-judge}`, `sec_comp.tex:1615–1794`) -/

/-- Semantic weakening judgment `Γ ⊨_w ψ : Δ`. -/
def SemWk (Γ : Ctx) (ψ : Wk) (Δ : Ctx) : Prop :=
  ∃ R R' : Env → Env → Prop,
    CtxPer Γ Γ R ∧ CtxPer Δ Δ R' ∧
    ∀ {ρ ρ' : Env}, R ρ ρ' → R' (evalWk ψ ρ) (evalWk ψ ρ')

/-- Equivalence unfolding `SemWk Γ ψ Δ`. -/
theorem semWk_iff {Γ : Ctx} {ψ : Wk} {Δ : Ctx} :
    SemWk Γ ψ Δ ↔
      ∃ R R' : Env → Env → Prop,
        CtxPer Γ Γ R ∧ CtxPer Δ Δ R' ∧
        ∀ {ρ ρ' : Env}, R ρ ρ' → R' (evalWk ψ ρ) (evalWk ψ ρ') :=
  Iff.rfl

/-- If `Γ ≈ Γ ↘ R`, then `Γ ⊨_w id : Γ`. -/
theorem semWk_id {Γ : Ctx} {R : Env → Env → Prop} (hΓ : CtxPer Γ Γ R) :
    SemWk Γ wkId Γ := by
  refine ⟨R, R, hΓ, hΓ, fun hρ => ?_⟩
  simpa [evalWk_id] using hρ

/-- If `Γ, x : T ≈ Γ, x : T ↘ R`, then
`Γ, x : T ⊨_w ⇑ : Γ`. -/
theorem semWk_shift {Γ : Ctx} {T : Exp} {R : Env → Env → Prop}
    (hExt : CtxPer (T :: Γ) (T :: Γ) R) :
    SemWk (T :: Γ) wkShift Γ := by
  rcases hExt.ext_tail with ⟨R_T, hT⟩
  refine ⟨R, R_T, hExt, hT, fun hρ => ?_⟩
  rw [evalWk_shift]
  exact hExt.ext_mem_drop hT hρ

/-- If `Γ ⊨_w ψ : Γ'` and `Γ' ⊨_w φ : Γ''`,
then `Γ ⊨_w φ ∘ ψ : Γ''` (note: in our `wkComp ψ φ` notation from `Syntax.lean`,
`(wkComp ψ φ) x = φ (ψ x)`, so `evalWk (wkComp ψ φ) ρ = evalWk ψ (evalWk φ ρ)`). -/
theorem semWk_comp {Γ Γ' Γ'' : Ctx} {ψ φ : Wk}
    (hφ : SemWk Γ φ Γ') (hψ : SemWk Γ' ψ Γ'') :
    SemWk Γ (wkComp ψ φ) Γ'' := by
  rcases hφ with ⟨R_Γ, R_Γ'1, hΓ, hΓ'1, hφ_map⟩
  rcases hψ with ⟨R_Γ'2, R_Γ'', hΓ'2, hΓ'', hψ_map⟩
  have hEq : RelEquiv R_Γ'1 R_Γ'2 := CtxPer.functional hΓ'1 hΓ'2
  refine ⟨R_Γ, R_Γ'', hΓ, hΓ'', fun hρ => ?_⟩
  rw [evalWk_comp]
  exact hψ_map ((hEq.iff _ _).mp (hφ_map hρ))

/-- Semantic substitution equality `Γ ⊨ σ ≈ σ' : Δ`. -/
def SemSubstEq (Γ : Ctx) (σ σ' : Subst) (Δ : Ctx) : Prop :=
  ∃ R R_O : Env → Env → Prop,
    CtxPer Γ Γ R ∧ CtxPer Δ Δ R_O ∧
    ∀ {Γ' : Ctx} {R' : Env → Env → Prop} {ψ : Wk} {ρ ρ' : Env},
      CtxPer Γ' Γ' R' → SemWk Γ' ψ Γ → R' ρ ρ' →
      ∃ ρ₁ ρ₂ ρ₃ ρ₄ : Env,
        EvalSubst (substWk σ ψ) ρ ρ₁ ∧
        EvalSubst σ (evalWk ψ ρ) ρ₂ ∧
        EvalSubst σ' (evalWk ψ ρ') ρ₃ ∧
        EvalSubst (substWk σ' ψ) ρ' ρ₄ ∧
        RelFour R_O ρ₁ ρ₂ ρ₃ ρ₄

/-- Equivalence unfolding `SemSubstEq Γ σ σ' Δ`. -/
theorem semSubstEq_iff {Γ : Ctx} {σ σ' : Subst} {Δ : Ctx} :
    SemSubstEq Γ σ σ' Δ ↔
      ∃ R R_O : Env → Env → Prop,
        CtxPer Γ Γ R ∧ CtxPer Δ Δ R_O ∧
        ∀ {Γ' : Ctx} {R' : Env → Env → Prop} {ψ : Wk} {ρ ρ' : Env},
          CtxPer Γ' Γ' R' → SemWk Γ' ψ Γ → R' ρ ρ' →
          ∃ ρ₁ ρ₂ ρ₃ ρ₄ : Env,
            EvalSubst (substWk σ ψ) ρ ρ₁ ∧
            EvalSubst σ (evalWk ψ ρ) ρ₂ ∧
            EvalSubst σ' (evalWk ψ ρ') ρ₃ ∧
            EvalSubst (substWk σ' ψ) ρ' ρ₄ ∧
            RelFour R_O ρ₁ ρ₂ ρ₃ ρ₄ :=
  Iff.rfl

/-- Level-indexed semantic term equality judgment `Γ ⊨ t ≈ t' : T` at universe level `i`. -/
def SemTermEqAt (i : ℕ) (Γ : Ctx) (t t' T : Exp) : Prop :=
  ∃ R : Env → Env → Prop,
    CtxPer Γ Γ R ∧
    ∀ {Γ' : Ctx} {R' : Env → Env → Prop} {σ σ' : Subst} {ρ ρ' : Env},
      CtxPer Γ' Γ' R' → SemSubstEq Γ' σ σ' Γ → R' ρ ρ' →
      ∃ ρ_σ ρ_σ' : Env, ∃ A₁ A₂ A₃ A₄ a₁ a₂ a₃ a₄ : D, ∃ R_T : D → D → Prop,
        EvalSubst σ ρ ρ_σ ∧ EvalSubst σ' ρ' ρ_σ' ∧
        Eval (T.subst σ) ρ A₁ ∧ Eval T ρ_σ A₂ ∧
        Eval T ρ_σ' A₃ ∧ Eval (T.subst σ') ρ' A₄ ∧
        RelFour (fun X Y => UnivPer i X Y R_T) A₁ A₂ A₃ A₄ ∧
        Eval (t.subst σ) ρ a₁ ∧ Eval t ρ_σ a₂ ∧
        Eval t' ρ_σ' a₃ ∧ Eval (t'.subst σ') ρ' a₄ ∧
        RelFour R_T a₁ a₂ a₃ a₄

/-- Equivalence unfolding `SemTermEqAt i Γ t t' T`. -/
theorem semTermEqAt_iff {i : ℕ} {Γ : Ctx} {t t' T : Exp} :
    SemTermEqAt i Γ t t' T ↔
      ∃ R : Env → Env → Prop,
        CtxPer Γ Γ R ∧
        ∀ {Γ' : Ctx} {R' : Env → Env → Prop} {σ σ' : Subst} {ρ ρ' : Env},
          CtxPer Γ' Γ' R' → SemSubstEq Γ' σ σ' Γ → R' ρ ρ' →
          ∃ ρ_σ ρ_σ' : Env, ∃ A₁ A₂ A₃ A₄ a₁ a₂ a₃ a₄ : D, ∃ R_T : D → D → Prop,
            EvalSubst σ ρ ρ_σ ∧ EvalSubst σ' ρ' ρ_σ' ∧
            Eval (T.subst σ) ρ A₁ ∧ Eval T ρ_σ A₂ ∧
            Eval T ρ_σ' A₃ ∧ Eval (T.subst σ') ρ' A₄ ∧
            RelFour (fun X Y => UnivPer i X Y R_T) A₁ A₂ A₃ A₄ ∧
            Eval (t.subst σ) ρ a₁ ∧ Eval t ρ_σ a₂ ∧
            Eval t' ρ_σ' a₃ ∧ Eval (t'.subst σ') ρ' a₄ ∧
            RelFour R_T a₁ a₂ a₃ a₄ :=
  Iff.rfl

/-- Semantic judgment for terms `Γ ⊨ t ≈ t' : T`. -/
def SemTermEq (Γ : Ctx) (t t' T : Exp) : Prop :=
  ∃ i : ℕ, SemTermEqAt i Γ t t' T

/-- Equivalence between `SemTermEq` and the existential over `SemTermEqAt`. -/
@[simp]
theorem semTermEq_iff {Γ : Ctx} {t t' T : Exp} :
    SemTermEq Γ t t' T ↔ ∃ i : ℕ, SemTermEqAt i Γ t t' T :=
  Iff.rfl

/-- Cumulativity of level-indexed semantic term equality `SemTermEqAt`. -/
theorem SemTermEqAt.cumul {i j : ℕ} {Γ : Ctx} {t t' T : Exp}
    (h : SemTermEqAt i Γ t t' T) (hij : i ≤ j) : SemTermEqAt j Γ t t' T := by
  rcases h with ⟨R, hΓ, hBody⟩
  refine ⟨R, hΓ, fun hΓ' hσσ' hρρ' => ?_⟩
  rcases hBody hΓ' hσσ' hρρ' with
    ⟨ρ_σ, ρ_σ', A₁, A₂, A₃, A₄, a₁, a₂, a₃, a₄, R_T,
      hσ, hσ', hA₁, hA₂, hA₃, hA₄, hRelA, ha₁, ha₂, ha₃, ha₄, hRela⟩
  exact ⟨ρ_σ, ρ_σ', A₁, A₂, A₃, A₄, a₁, a₂, a₃, a₄, R_T,
    hσ, hσ', hA₁, hA₂, hA₃, hA₄,
    ⟨hRelA.1.cumul hij, hRelA.2.1.cumul hij, hRelA.2.2.cumul hij⟩,
    ha₁, ha₂, ha₃, ha₄, hRela⟩

/-- Extracts context PER validity `∃ R, CtxPer Γ Γ R` from `Γ ⊨ t ≈ t' : T`. -/
theorem SemTermEq.ctxPer {Γ : Ctx} {t t' T : Exp} (h : SemTermEq Γ t t' T) :
    ∃ R, CtxPer Γ Γ R := by
  rcases h with ⟨_, R, hΓ, _⟩
  exact ⟨R, hΓ⟩

/-- Unpacks a semantic type equality judgment `Γ ⊨ S ≈ S' : Ty_i` directly into a four-value
`UnivPer i` relation on the evaluations of `S` and `S'`. -/
theorem SemTermEq.ty_unpack {Γ Γ' : Ctx} {S S' : Exp} {i : ℕ}
    {R' : Env → Env → Prop} {σ σ' : Subst} {ρ ρ' : Env}
    (hS : SemTermEq Γ S S' (.ty i))
    (hΓ' : CtxPer Γ' Γ' R') (hσσ' : SemSubstEq Γ' σ σ' Γ) (hρρ' : R' ρ ρ') :
    ∃ ρ_σ ρ_σ' : Env, ∃ A₁ A₂ A₃ A₄ : D, ∃ R_S : D → D → Prop,
      EvalSubst σ ρ ρ_σ ∧ EvalSubst σ' ρ' ρ_σ' ∧
      Eval (S.subst σ) ρ A₁ ∧ Eval S ρ_σ A₂ ∧
      Eval S' ρ_σ' A₃ ∧ Eval (S'.subst σ') ρ' A₄ ∧
      RelFour (fun X Y => UnivPer i X Y R_S) A₁ A₂ A₃ A₄ := by
  rcases hS with ⟨k, R, _, hBody⟩
  rcases hBody hΓ' hσσ' hρρ' with
    ⟨ρ_σ, ρ_σ', U₁, U₂, U₃, U₄, A₁, A₂, A₃, A₄, R_T,
      hσ, hσ', hU₁, hU₂, _, _, hRelU, hA₁, hA₂, hA₃, hA₄, hRelA⟩
  rw [Exp.subst_ty] at hU₁
  have hEqU1 : U₁ = .u i := hU₁.det (Eval.u i ρ)
  have hEqU2 : U₂ = .u i := hU₂.det (Eval.u i ρ_σ)
  have hUU : UnivPer k (.u i) (.u i) R_T := by
    cases hEqU1
    cases hEqU2
    exact hRelU.1
  rw [univPer_iff] at hUU
  cases hUU with
  | uUniv _ hEqR =>
    have hE12 : UnivElem i A₁ A₂ := (hEqR.iff A₁ A₂).mp hRelA.1
    have hE23 : UnivElem i A₂ A₃ := (hEqR.iff A₂ A₃).mp hRelA.2.1
    have hE34 : UnivElem i A₃ A₄ := (hEqR.iff A₃ A₄).mp hRelA.2.2
    rw [univElem_iff] at hE12 hE23 hE34
    rcases hE12 with ⟨R₁, hU12⟩
    rcases hE23 with ⟨R₂, hU23⟩
    rcases hE34 with ⟨R₃, hU34⟩
    have hEq12 : RelEquiv R₁ R₂ := UnivPer.functional hU12.symm hU23
    have hU23' : UnivPer i A₂ A₃ R₁ := hU23.relEquiv_right hEq12.symm
    have hEq13 : RelEquiv R₁ R₃ := UnivPer.functional hU23'.symm hU34
    have hU34' : UnivPer i A₃ A₄ R₁ := hU34.relEquiv_right hEq13.symm
    exact ⟨ρ_σ, ρ_σ', A₁, A₂, A₃, A₄, R₁,
      hσ, hσ', hA₁, hA₂, hA₃, hA₄, ⟨hU12, hU23', hU34'⟩⟩

/-- Packs a four-value `UnivPer i` relation on the evaluations of `S` and `S'` into the
semantic type equality judgment `Γ ⊨ S ≈ S' : Ty_i`. -/
theorem SemTermEq.ty_pack {Γ : Ctx} {S S' : Exp} {i : ℕ} {R : Env → Env → Prop}
    (hΓ : CtxPer Γ Γ R)
    (hBody : ∀ {Γ' : Ctx} {R' : Env → Env → Prop} {σ σ' : Subst} {ρ ρ' : Env},
      CtxPer Γ' Γ' R' → SemSubstEq Γ' σ σ' Γ → R' ρ ρ' →
      ∃ ρ_σ ρ_σ' : Env, ∃ A₁ A₂ A₃ A₄ : D, ∃ R_S : D → D → Prop,
        EvalSubst σ ρ ρ_σ ∧ EvalSubst σ' ρ' ρ_σ' ∧
        Eval (S.subst σ) ρ A₁ ∧ Eval S ρ_σ A₂ ∧
        Eval S' ρ_σ' A₃ ∧ Eval (S'.subst σ') ρ' A₄ ∧
        RelFour (fun X Y => UnivPer i X Y R_S) A₁ A₂ A₃ A₄) :
    SemTermEq Γ S S' (.ty i) := by
  refine ⟨i + 1, R, hΓ, fun {Γ' R' σ σ' ρ ρ'} hΓ' hσσ' hρρ' => ?_⟩
  rcases hBody hΓ' hσσ' hρρ' with
    ⟨ρ_σ, ρ_σ', A₁, A₂, A₃, A₄, R_S, hσ, hσ', hA₁, hA₂, hA₃, hA₄, hRelA⟩
  have hUU : UnivPer (i + 1) (.u i) (.u i) (UnivElem i) :=
    UnivPer.uUniv (Nat.lt_succ_self i) (RelEquiv.refl _)
  refine ⟨ρ_σ, ρ_σ', .u i, .u i, .u i, .u i, A₁, A₂, A₃, A₄, UnivElem i,
    hσ, hσ', ?_, Eval.u i ρ_σ, Eval.u i ρ_σ', ?_,
    RelFour.of_const hUU, hA₁, hA₂, hA₃, hA₄,
    ⟨univElem_iff.mpr ⟨R_S, hRelA.1⟩,
     univElem_iff.mpr ⟨R_S, hRelA.2.1⟩,
     univElem_iff.mpr ⟨R_S, hRelA.2.2⟩⟩⟩
  · simpa [Exp.subst_ty] using Eval.u i ρ
  · simpa [Exp.subst_ty] using Eval.u i ρ'

/-- Level-indexed semantic subtyping judgment `Γ ⊨ S ⊆ T` at level `i`. -/
def SemSubtyJudgeAt (i : ℕ) (Γ : Ctx) (S T : Exp) : Prop :=
  ∃ R : Env → Env → Prop,
    CtxPer Γ Γ R ∧
    ∀ {Γ' : Ctx} {R' : Env → Env → Prop} {σ σ' : Subst} {ρ ρ' : Env},
      CtxPer Γ' Γ' R' → SemSubstEq Γ' σ σ' Γ → R' ρ ρ' →
      ∃ ρ_σ ρ_σ' : Env, ∃ A₁ A₂ B₂ B₁ : D,
        EvalSubst σ ρ ρ_σ ∧ EvalSubst σ' ρ' ρ_σ' ∧
        Eval (S.subst σ) ρ A₁ ∧ Eval S ρ_σ A₂ ∧
        Eval T ρ_σ' B₂ ∧ Eval (T.subst σ') ρ' B₁ ∧
        UnivElem i A₁ A₂ ∧ UnivElem i B₁ B₂ ∧ SemSubty i A₂ B₂

/-- Equivalence unfolding `SemSubtyJudgeAt i Γ S T`. -/
theorem semSubtyJudgeAt_iff {i : ℕ} {Γ : Ctx} {S T : Exp} :
    SemSubtyJudgeAt i Γ S T ↔
      ∃ R : Env → Env → Prop,
        CtxPer Γ Γ R ∧
        ∀ {Γ' : Ctx} {R' : Env → Env → Prop} {σ σ' : Subst} {ρ ρ' : Env},
          CtxPer Γ' Γ' R' → SemSubstEq Γ' σ σ' Γ → R' ρ ρ' →
          ∃ ρ_σ ρ_σ' : Env, ∃ A₁ A₂ B₂ B₁ : D,
            EvalSubst σ ρ ρ_σ ∧ EvalSubst σ' ρ' ρ_σ' ∧
            Eval (S.subst σ) ρ A₁ ∧ Eval S ρ_σ A₂ ∧
            Eval T ρ_σ' B₂ ∧ Eval (T.subst σ') ρ' B₁ ∧
            UnivElem i A₁ A₂ ∧ UnivElem i B₁ B₂ ∧ SemSubty i A₂ B₂ :=
  Iff.rfl

/-- Semantic subtyping judgment `Γ ⊨ S ⊆ T`. -/
def SemSubtyJudge (Γ : Ctx) (S T : Exp) : Prop :=
  ∃ i : ℕ, SemSubtyJudgeAt i Γ S T

/-- Equivalence between `SemSubtyJudge` and the existential over `SemSubtyJudgeAt`. -/
@[simp]
theorem semSubtyJudge_iff {Γ : Ctx} {S T : Exp} :
    SemSubtyJudge Γ S T ↔ ∃ i : ℕ, SemSubtyJudgeAt i Γ S T :=
  Iff.rfl

/-- Cumulativity of level-indexed semantic subtyping `SemSubtyJudgeAt`. -/
theorem SemSubtyJudgeAt.cumul {i j : ℕ} {Γ : Ctx} {S T : Exp}
    (h : SemSubtyJudgeAt i Γ S T) (hij : i ≤ j) : SemSubtyJudgeAt j Γ S T := by
  rcases h with ⟨R, hΓ, hBody⟩
  refine ⟨R, hΓ, fun hΓ' hσσ' hρρ' => ?_⟩
  rcases hBody hΓ' hσσ' hρρ' with
    ⟨ρ_σ, ρ_σ', A₁, A₂, B₂, B₁, hσ, hσ', hA₁, hA₂, hB₂, hB₁, hEA, hEB, hSub⟩
  exact ⟨ρ_σ, ρ_σ', A₁, A₂, B₂, B₁, hσ, hσ', hA₁, hA₂, hB₂, hB₁,
    hEA.cumul hij, hEB.cumul hij, hSub.cumul hij⟩

/-- Semantic context well-formedness `⊨ Γ`. -/
inductive SemCtxWf : Ctx → Prop where
  /-- Rule `Sem-Ctx-Emp`: `⊨ ·`. -/
  | emp : SemCtxWf []
  /-- Rule `Sem-Ctx-Ext`: if `⊨ Γ`, `(Γ, x : S) ≈ (Γ, x : S) ↘ R`, and `Γ ⊨ S ≈ S : Ty_i`,
  then `⊨ Γ, x : S`. -/
  | ext {Γ : Ctx} {S : Exp} {i : ℕ} {R : Env → Env → Prop} :
      SemCtxWf Γ →
      CtxPer (S :: Γ) (S :: Γ) R →
      SemTermEq Γ S S (.ty i) →
      SemCtxWf (S :: Γ)

/-- If `⊨ Γ`, then `Γ ≈ Γ ↘ R` for some `R`. -/
theorem SemCtxWf.ctxPer {Γ : Ctx} (h : SemCtxWf Γ) :
    ∃ R : Env → Env → Prop, CtxPer Γ Γ R := by
  cases h with
  | emp => exact ⟨_, CtxPer.emp_top⟩
  | ext _ hR _ => exact ⟨_, hR⟩

end Papers.arxiv_2610_21131
