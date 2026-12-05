module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuliano Rosella, Yale Weiss, "Post
   Completeness in Conditional Logic", arXiv:2607.21320, https://arxiv.org/abs/2607.21320v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2607_21320.PostAndLattices
public import Papers.arxiv_2607_21320.Semantics

/-!
# Regular and Normal Post Complete Conditional Logics

This module formalizes Section 3.2 of `arXiv:2607.21320v1` (*Post Completeness in Conditional
Logic* by Giuliano Rosella and Yale Weiss): the complete classification of Post complete regular,
normal, variably strict, and regular connexive conditional logics, single-point neighborhood and
proposition selection frame characterizations for these systems, unconditional consistency of at
least one closed conditional profile `(x)`, a finite proposition selection counterexample to the
unrestricted embedding claim, and repaired Makinson-style embedding and frame corollaries.

## Main declarations

- `RegularPCIndex`, `regularSet`, `complete_on_fmBot_of_regularSet_subset`: the nine closed
  conditional sets `(top)`–`(bot)` and closed-fragment negation-completeness over regular logics.
- `regularRHS`, `regularAxiom`, `regularPCLogic`, `regularTrans`,
  `mem_regularPCLogic_iff_isTautology_regularTrans`: the nine characteristic schemata, their
  truth-functional translations into the `boxright`-free fragment, and exact theoremhood
  equivalence.
- `isRegular_and_isPostComplete_regularPCLogic`, `setOf_isRegular_and_isPostComplete`,
  `card_regular_postComplete`: the nine Post complete regular conditional logics.
- `setOf_isNormal_and_isPostComplete`, `card_normal_postComplete`,
  `setOf_isVariablyStrict_and_isPostComplete`, `card_variablyStrict_postComplete`,
  `not_isConsistentLogic_of_isNormal_of_isConnexive`,
  `setOf_isRegular_isConnexive_isPostComplete`: exact classifications of Post complete normal
  (`4`), variably strict (`2`), and regular connexive (`2`) conditional logics.
- `exists_regularSet_isConsistentSet`, `counterPropFrame`,
  `exists_consistent_normal_not_subset_regularPCLogic`,
  `subset_regularPCLogic_of_exists_consistent_regJoin`,
  `subset_normal_regularPCLogic_of_exists_consistent_regJoin`: unconditional `(x)`-consistency
  under `+`, the 2-world `Bool` counterexample under `⊕`, and the repaired embedding theorems.
- `singleRegNbhdFrame`, `logic_singleRegNbhdFrame`, `singlePropFrame`, `logic_singlePropFrame`,
  `exists_regular_neighborhoodFrame_of_exists_consistent_regJoin`,
  `exists_propSelectionFrame_of_exists_consistent_regJoin`: exact single-point neighborhood and
  proposition selection frames and repaired semantic corollaries.

## Source correspondence

- `\label{Lemma:RegularSets}` (`main.tex` lines 360–366) → `complete_on_fmBot_of_regularSet_subset`
- `\label{Lemma:RegularPCLogics}` (`main.tex` lines 417–433) →
  `isRegular_and_isPostComplete_regularPCLogic`
- `\label{Lemma:RegularSetsInclusion}` (`main.tex` lines 438–441) →
  `regularSet_subset_regularPCLogic`
- `\label{Theorem:RegularPCLogics}` (`main.tex` lines 443–451) →
  `setOf_isRegular_and_isPostComplete`, `card_regular_postComplete`,
  `cardinal_regular_postComplete`
- `\label{Corollary:NormalPCLogics}` (`main.tex` lines 453–459) →
  `isNormal_regularPCLogic_iff`, `setOf_isNormal_and_isPostComplete`, `card_normal_postComplete`
- `\label{Corollary:NormalVSLogics}` (`main.tex` lines 461–467) →
  `isVariablyStrict_regularPCLogic_iff`, `setOf_isVariablyStrict_and_isPostComplete`,
  `card_variablyStrict_postComplete`
- Connexive conditional logics (`main.tex` lines 510–516) →
  `not_isConsistentLogic_of_isNormal_of_isConnexive`,
  `setOf_isRegular_isConnexive_isPostComplete`, `card_regular_connexive_postComplete`
- `\label{Theorem:RegularSublogics}` & `\label{Corollary:NormalSublogics}` (`main.tex` lines
  473–524) → `exists_regularSet_isConsistentSet`, `exists_normal_regularSet_isConsistentSet`,
  `counterPropFrame`, `exists_consistent_normal_not_subset_regularPCLogic`,
  `subset_regularPCLogic_of_exists_consistent_regJoin`, `exists_subset_regularPCLogic_iff`,
  `subset_normal_regularPCLogic_of_exists_consistent_regJoin`,
  `exists_subset_normal_regularPCLogic_iff`
- `\label{Corollary:RegularFrames}` & `\label{Corollary:NormalFrames}` (`main.tex` lines 532–587)
  → `singleRegNbhdFrame`, `logic_singleRegNbhdFrame`, `singlePropFrame`, `logic_singlePropFrame`,
  `exists_regular_neighborhoodFrame_of_exists_consistent_regJoin`,
  `exists_propSelectionFrame_of_exists_consistent_regJoin`

## Axioms and source discrepancies

All declarations in this module depend only on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

Source discrepancies: In the proof of `\label{Theorem:RegularSublogics}`, lines 478–505
establish that
for every consistent regular conditional logic `L` at least one of the nine sets `(x)` is
`L`-consistent (`IsConsistentSet L (regularSet x)`, i.e., `L + (x)` is consistent), whereas line
507 invokes consistency of the regular join `L ⊕ (x)` (`regJoin L (regularSet x)`). Closing
`L + (x)` under `RCEA` need not preserve consistency: the 2-world proposition selection frame
`counterPropFrame` on `Bool` defines a consistent normal conditional logic that is not contained
in any of the nine Post complete regular logics `regularPCLogic x`. Both the valid `(x)`
consistency step (`exists_regularSet_isConsistentSet`) and the repaired regular-join embedding
and frame theorems are formalized here; see `README.md#formalization-notes` (and
`SeminormalIncompleteness.lean` for the frame-incompleteness counterexample to
`\label{Corollary:RegularFrames}` and `\label{Corollary:NormalFrames}`).
-/

public section

namespace Papers.arxiv_2607_21320

/-! ### Nine regular closed conditional sets and completeness on `fmBot` -/

/-- Index type for the nine Post complete regular conditional logics. -/
inductive RegularPCIndex : Type
  | top
  | disj
  | ant
  | imp
  | con
  | conj
  | nant
  | nconj
  | bot
  deriving DecidableEq

instance instFintypeRegularPCIndex : Fintype RegularPCIndex where
  elems := {.top, .disj, .ant, .imp, .con, .conj, .nant, .nconj, .bot}
  complete x := by cases x <;> decide

/-- There are `9` indices in `RegularPCIndex` (`Fintype.card`). -/
@[simp] theorem card_regularPCIndex : Fintype.card RegularPCIndex = 9 := by decide

/-- There are `9` indices in `RegularPCIndex` (`Nat.card`). -/
theorem natCard_regularPCIndex : Nat.card RegularPCIndex = 9 := by
  rw [Nat.card_eq_fintype_card, card_regularPCIndex]

/-- Four-element list enumerating the closed conditional formulas of the `x`-th regular set. -/
def regularSetList : RegularPCIndex → List Fm
  | .top => [CondFormula.top.boxright .top, CondFormula.top.boxright .bot,
      CondFormula.bot.boxright .top, CondFormula.bot.boxright .bot]
  | .disj => [CondFormula.top.boxright .top, CondFormula.top.boxright .bot,
      CondFormula.bot.boxright .top, (CondFormula.bot.boxright .bot).neg]
  | .ant => [CondFormula.top.boxright .top, CondFormula.top.boxright .bot,
      (CondFormula.bot.boxright .top).neg, (CondFormula.bot.boxright .bot).neg]
  | .imp => [CondFormula.top.boxright .top, (CondFormula.top.boxright .bot).neg,
      CondFormula.bot.boxright .top, CondFormula.bot.boxright .bot]
  | .con => [CondFormula.top.boxright .top, (CondFormula.top.boxright .bot).neg,
      CondFormula.bot.boxright .top, (CondFormula.bot.boxright .bot).neg]
  | .conj => [CondFormula.top.boxright .top, (CondFormula.top.boxright .bot).neg,
      (CondFormula.bot.boxright .top).neg, (CondFormula.bot.boxright .bot).neg]
  | .nant => [(CondFormula.top.boxright .top).neg, (CondFormula.top.boxright .bot).neg,
      CondFormula.bot.boxright .top, CondFormula.bot.boxright .bot]
  | .nconj => [(CondFormula.top.boxright .top).neg, (CondFormula.top.boxright .bot).neg,
      CondFormula.bot.boxright .top, (CondFormula.bot.boxright .bot).neg]
  | .bot => [(CondFormula.top.boxright .top).neg, (CondFormula.top.boxright .bot).neg,
      (CondFormula.bot.boxright .top).neg, (CondFormula.bot.boxright .bot).neg]

/-- The nine incompatible 4-element subsets `(top)`–`(bot)` of `fmBot`. -/
def regularSet : RegularPCIndex → Set Fm
  | .top => {CondFormula.top.boxright .top, CondFormula.top.boxright .bot,
      CondFormula.bot.boxright .top, CondFormula.bot.boxright .bot}
  | .disj => {CondFormula.top.boxright .top, CondFormula.top.boxright .bot,
      CondFormula.bot.boxright .top, (CondFormula.bot.boxright .bot).neg}
  | .ant => {CondFormula.top.boxright .top, CondFormula.top.boxright .bot,
      (CondFormula.bot.boxright .top).neg, (CondFormula.bot.boxright .bot).neg}
  | .imp => {CondFormula.top.boxright .top, (CondFormula.top.boxright .bot).neg,
      CondFormula.bot.boxright .top, CondFormula.bot.boxright .bot}
  | .con => {CondFormula.top.boxright .top, (CondFormula.top.boxright .bot).neg,
      CondFormula.bot.boxright .top, (CondFormula.bot.boxright .bot).neg}
  | .conj => {CondFormula.top.boxright .top, (CondFormula.top.boxright .bot).neg,
      (CondFormula.bot.boxright .top).neg, (CondFormula.bot.boxright .bot).neg}
  | .nant => {(CondFormula.top.boxright .top).neg, (CondFormula.top.boxright .bot).neg,
      CondFormula.bot.boxright .top, CondFormula.bot.boxright .bot}
  | .nconj => {(CondFormula.top.boxright .top).neg, (CondFormula.top.boxright .bot).neg,
      CondFormula.bot.boxright .top, (CondFormula.bot.boxright .bot).neg}
  | .bot => {(CondFormula.top.boxright .top).neg, (CondFormula.top.boxright .bot).neg,
      (CondFormula.bot.boxright .top).neg, (CondFormula.bot.boxright .bot).neg}

private theorem mem_regularSet_iff_mem_regularSetList (x : RegularPCIndex) (φ : Fm) :
    φ ∈ regularSet x ↔ φ ∈ regularSetList x := by
  cases x <;> simp [regularSet, regularSetList]

/-- Every formula in `regularSet x` is closed (`regularSet x ⊆ fmBot`). -/
theorem regularSet_subset_fmBot (x : RegularPCIndex) : regularSet x ⊆ fmBot := by
  cases x <;> rintro φ (rfl | rfl | rfl | rfl) <;> simp

private theorem iff_top_of_mem {L : Set Fm} (hC : IsCondLogic L) {ψ : Fm} (h : ψ ∈ L) :
    ψ.iff .top ∈ L := by
  refine hC.mem_of_tautology_imp₁ (CondFormula.isTautology_iff.mpr fun v c ↦ ?_) h
  simp only [CondFormula.boolEval_imp, CondFormula.boolEval_iff, CondFormula.boolEval_top]
  cases ψ.boolEval v c <;> rfl

private theorem iff_bot_of_neg_mem {L : Set Fm} (hC : IsCondLogic L) {ψ : Fm} (h : ψ.neg ∈ L) :
    ψ.iff .bot ∈ L := by
  refine hC.mem_of_tautology_imp₁ (CondFormula.isTautology_iff.mpr fun v c ↦ ?_) h
  simp only [CondFormula.boolEval_imp, CondFormula.boolEval_neg, CondFormula.boolEval_iff,
    CondFormula.boolEval_bot]
  cases ψ.boolEval v c <;> rfl

private theorem neg_mem_of_iff_of_neg_mem {L : Set Fm} (hC : IsCondLogic L) {α β : Fm}
    (hiff : α.iff β ∈ L) (hneg : β.neg ∈ L) : α.neg ∈ L := by
  refine hC.mem_of_tautology_imp₂ (CondFormula.isTautology_iff.mpr fun v c ↦ ?_) hiff hneg
  simp only [CondFormula.boolEval_imp, CondFormula.boolEval_iff, CondFormula.boolEval_neg]
  cases α.boolEval v c <;> cases β.boolEval v c <;> rfl

private theorem boxright_top_bot_mem_or_neg_mem {L : Set Fm} {x : RegularPCIndex}
    (hx : regularSet x ⊆ L) (b₁ b₂ : Bool) :
    ((if b₁ then CondFormula.top else .bot).boxright (if b₂ then .top else .bot)) ∈ L ∨
      ((if b₁ then CondFormula.top else .bot).boxright (if b₂ then .top else .bot)).neg ∈ L := by
  cases x <;> simp only [regularSet, Set.insert_subset_iff, Set.singleton_subset_iff] at hx <;>
    rcases hx with ⟨h₁, h₂, h₃, h₄⟩ <;> cases b₁ <;> cases b₂
  all_goals
    first
    | exact Or.inl h₁ | exact Or.inr h₁
    | exact Or.inl h₂ | exact Or.inr h₂
    | exact Or.inl h₃ | exact Or.inr h₃
    | exact Or.inl h₄ | exact Or.inr h₄

/-- Any regular conditional logic containing one of the nine sets `regularSet x` decides every
closed formula in `fmBot`. -/
theorem complete_on_fmBot_of_regularSet_subset {L : Set Fm} (hL : IsRegular L)
    {x : RegularPCIndex} (hx : regularSet x ⊆ L) : ∀ φ ∈ fmBot, φ ∈ L ∨ φ.neg ∈ L := by
  have hC := hL.isCondLogic
  intro φ hφBot
  have hφ : φ.IsClosed := mem_fmBot_iff.mp hφBot
  clear hφBot
  induction φ with
  | var p => exact False.elim (CondFormula.isClosed_var p hφ)
  | bot => exact Or.inr hC.not_bot
  | neg ψ ih =>
    rcases ih (CondFormula.isClosed_neg ψ |>.mp hφ) with hψ | hneg
    · refine Or.inr (hC.mem_of_tautology_imp₁ (CondFormula.isTautology_iff.mpr fun v c ↦ ?_) hψ)
      simp only [CondFormula.boolEval_imp, CondFormula.boolEval_neg]
      cases ψ.boolEval v c <;> rfl
    · exact Or.inl hneg
  | or ψ θ ihψ ihθ =>
    obtain ⟨hψCl, hθCl⟩ := CondFormula.isClosed_or ψ θ |>.mp hφ
    rcases ihψ hψCl with hψ | hψNeg
    · refine Or.inl (hC.mem_of_tautology_imp₁ (CondFormula.isTautology_iff.mpr fun v c ↦ ?_) hψ)
      simp only [CondFormula.boolEval_imp, CondFormula.boolEval_or]
      cases ψ.boolEval v c <;> cases θ.boolEval v c <;> rfl
    · rcases ihθ hθCl with hθ | hθNeg
      · refine Or.inl (hC.mem_of_tautology_imp₁ (CondFormula.isTautology_iff.mpr fun v c ↦ ?_) hθ)
        simp only [CondFormula.boolEval_imp, CondFormula.boolEval_or]
        cases ψ.boolEval v c <;> cases θ.boolEval v c <;> rfl
      · refine Or.inr
          (hC.mem_of_tautology_imp₂ (CondFormula.isTautology_iff.mpr fun v c ↦ ?_) hψNeg hθNeg)
        simp only [CondFormula.boolEval_imp, CondFormula.boolEval_neg, CondFormula.boolEval_or]
        cases ψ.boolEval v c <;> cases θ.boolEval v c <;> rfl
  | boxright ψ θ ihψ ihθ =>
    obtain ⟨hψCl, hθCl⟩ := CondFormula.isClosed_boxright ψ θ |>.mp hφ
    have h₁ : ∃ b₁ : Bool, ψ.iff (if b₁ then .top else .bot) ∈ L := by
      rcases ihψ hψCl with hψ | hψNeg
      · exact ⟨true, iff_top_of_mem hC hψ⟩
      · exact ⟨false, iff_bot_of_neg_mem hC hψNeg⟩
    have h₂ : ∃ b₂ : Bool, θ.iff (if b₂ then .top else .bot) ∈ L := by
      rcases ihθ hθCl with hθ | hθNeg
      · exact ⟨true, iff_top_of_mem hC hθ⟩
      · exact ⟨false, iff_bot_of_neg_mem hC hθNeg⟩
    obtain ⟨b₁, hb₁⟩ := h₁
    obtain ⟨b₂, hb₂⟩ := h₂
    let t₁ : Fm := if b₁ then .top else .bot
    let t₂ : Fm := if b₂ then .top else .bot
    have hiff : (ψ.boxright θ).iff (t₁.boxright t₂) ∈ L :=
      hC.iff_trans (hL.rcea θ hb₁) (hL.isSemiregular.rcec t₁ hb₂)
    rcases boxright_top_bot_mem_or_neg_mem hx b₁ b₂ with hpos | hneg
    · exact Or.inl (hC.mp hpos (hC.iff_mpr hiff))
    · exact Or.inr (neg_mem_of_iff_of_neg_mem hC hiff hneg)

/-! ### Characteristic schemata, translations, and classification of regular Post complete logics -/

/-- Truth-functional right-hand side `RHS(X)` of the `x`-th characteristic conditional schema. -/
def regularRHS (x : RegularPCIndex) (φ ψ : Fm) : Fm :=
  match x with
  | .top => .top
  | .disj => φ.or ψ
  | .ant => φ
  | .imp => φ.imp ψ
  | .con => ψ
  | .conj => φ.and ψ
  | .nant => φ.neg
  | .nconj => φ.neg.and ψ
  | .bot => .bot

@[simp] theorem subst_regularRHS (x : RegularPCIndex) (σ : PropVar → Fm) (φ ψ : Fm) :
    (regularRHS x φ ψ).subst σ = regularRHS x (φ.subst σ) (ψ.subst σ) := by
  cases x <;> simp [regularRHS]

/-- `regularRHS x φ ψ` is `boxright`-free whenever `φ` and `ψ` are `boxright`-free. -/
theorem isBoxrightFree_regularRHS (x : RegularPCIndex) {φ ψ : Fm}
    (hφ : φ.IsBoxrightFree) (hψ : ψ.IsBoxrightFree) :
    (regularRHS x φ ψ).IsBoxrightFree := by
  cases x <;> simp [regularRHS, hφ, hψ]

private theorem boolEval_regularRHS_congr (x : RegularPCIndex)
    {v : PropVar → Bool} {c : Fm → Fm → Bool} {φ₁ φ₂ ψ₁ ψ₂ : Fm}
    (hφ : φ₁.boolEval v c = φ₂.boolEval v c) (hψ : ψ₁.boolEval v c = ψ₂.boolEval v c) :
    (regularRHS x φ₁ ψ₁).boolEval v c = (regularRHS x φ₂ ψ₂).boolEval v c := by
  cases x <;> simp [regularRHS, hφ, hψ]

/-- Characteristic biconditional schema `(φ ⊞ ψ) ↔ RHS(x)` for `x : RegularPCIndex`. -/
def regularAxiom (x : RegularPCIndex) (φ ψ : Fm) : Fm :=
  (φ.boxright ψ).iff (regularRHS x φ ψ)

theorem regularAxiom_def (x : RegularPCIndex) (φ ψ : Fm) :
    regularAxiom x φ ψ = (φ.boxright ψ).iff (regularRHS x φ ψ) := by rfl

/-- The set of all instances of `regularAxiom x`. -/
def regularAxiomSet (x : RegularPCIndex) : Set Fm :=
  {θ : Fm | ∃ φ ψ : Fm, θ = regularAxiom x φ ψ}

theorem regularAxiomSet_def (x : RegularPCIndex) :
    regularAxiomSet x = {θ : Fm | ∃ φ ψ : Fm, θ = regularAxiom x φ ψ} := by rfl

@[simp] theorem mem_regularAxiomSet_iff {x : RegularPCIndex} {θ : Fm} :
    θ ∈ regularAxiomSet x ↔ ∃ φ ψ : Fm, θ = regularAxiom x φ ψ := Iff.rfl

/-- The `x`-th Post complete regular conditional logic `CR ⊕ X`. -/
def regularPCLogic (x : RegularPCIndex) : Set Fm :=
  regJoin logicCR (regularAxiomSet x)

theorem regularPCLogic_def (x : RegularPCIndex) :
    regularPCLogic x = regJoin logicCR (regularAxiomSet x) := by rfl

/-- `regularPCLogic x` is a regular conditional logic. -/
theorem isRegular_regularPCLogic (x : RegularPCIndex) : IsRegular (regularPCLogic x) :=
  isRegular_regJoin logicCR (regularAxiomSet x)

/-- Every instance of `regularAxiom x` is a theorem of `regularPCLogic x`. -/
theorem regularAxiom_mem_regularPCLogic (x : RegularPCIndex) (φ ψ : Fm) :
    regularAxiom x φ ψ ∈ regularPCLogic x :=
  subset_regJoin_right logicCR (regularAxiomSet x) ⟨φ, ψ, rfl⟩

/-- Truth-functional translation `φ^{τ(X)}` eliminating `boxright` via `regularRHS x`. -/
def regularTrans (x : RegularPCIndex) : Fm → Fm
  | .var p => .var p
  | .bot => .bot
  | .neg φ => .neg (regularTrans x φ)
  | .or φ ψ => .or (regularTrans x φ) (regularTrans x ψ)
  | .boxright φ ψ => regularRHS x (regularTrans x φ) (regularTrans x ψ)

@[simp] theorem regularTrans_var (x : RegularPCIndex) (p : PropVar) :
    regularTrans x (.var p) = .var p := by rfl
@[simp] theorem regularTrans_bot (x : RegularPCIndex) :
    regularTrans x .bot = .bot := by rfl
@[simp] theorem regularTrans_neg (x : RegularPCIndex) (φ : Fm) :
    regularTrans x φ.neg = (regularTrans x φ).neg := by rfl
@[simp] theorem regularTrans_or (x : RegularPCIndex) (φ ψ : Fm) :
    regularTrans x (φ.or ψ) = (regularTrans x φ).or (regularTrans x ψ) := by rfl
@[simp] theorem regularTrans_boxright (x : RegularPCIndex) (φ ψ : Fm) :
    regularTrans x (φ.boxright ψ) = regularRHS x (regularTrans x φ) (regularTrans x ψ) := by rfl

@[simp] theorem regularTrans_top (x : RegularPCIndex) : regularTrans x .top = .top := by
  rw [CondFormula.top_def]; rfl
@[simp] theorem regularTrans_imp (x : RegularPCIndex) (φ ψ : Fm) :
    regularTrans x (φ.imp ψ) = (regularTrans x φ).imp (regularTrans x ψ) := by
  rw [CondFormula.imp_def, CondFormula.imp_def]; rfl
@[simp] theorem regularTrans_and (x : RegularPCIndex) (φ ψ : Fm) :
    regularTrans x (φ.and ψ) = (regularTrans x φ).and (regularTrans x ψ) := by
  rw [CondFormula.and_def, CondFormula.and_def]; rfl
@[simp] theorem regularTrans_iff (x : RegularPCIndex) (φ ψ : Fm) :
    regularTrans x (φ.iff ψ) = (regularTrans x φ).iff (regularTrans x ψ) := by
  rw [CondFormula.iff_def, CondFormula.iff_def]; simp

@[simp] theorem regularTrans_regularRHS (x : RegularPCIndex) (φ ψ : Fm) :
    regularTrans x (regularRHS x φ ψ) = regularRHS x (regularTrans x φ) (regularTrans x ψ) := by
  cases x <;> simp [regularRHS]

/-- The translation `regularTrans x φ` always lies in the `boxright`-free fragment. -/
theorem isBoxrightFree_regularTrans (x : RegularPCIndex) (φ : Fm) :
    (regularTrans x φ).IsBoxrightFree := by
  induction φ with
  | var _ => exact CondFormula.isBoxrightFree_var _
  | bot => exact CondFormula.isBoxrightFree_bot
  | neg φ ih => exact CondFormula.isBoxrightFree_neg _ |>.mpr ih
  | or φ ψ ih₁ ih₂ => exact CondFormula.isBoxrightFree_or _ _ |>.mpr ⟨ih₁, ih₂⟩
  | boxright _ _ ih₁ ih₂ => exact isBoxrightFree_regularRHS x ih₁ ih₂

/-- `regularTrans x` acts as the identity on `boxright`-free formulas. -/
theorem regularTrans_eq_self_of_isBoxrightFree (x : RegularPCIndex) {φ : Fm}
    (h : φ.IsBoxrightFree) : regularTrans x φ = φ := by
  induction φ with
  | var _ => rfl
  | bot => rfl
  | neg φ ih => simp [ih (CondFormula.isBoxrightFree_neg φ |>.mp h)]
  | or φ ψ ih₁ ih₂ =>
    obtain ⟨h₁, h₂⟩ := CondFormula.isBoxrightFree_or φ ψ |>.mp h
    simp [ih₁ h₁, ih₂ h₂]
  | boxright φ ψ => exact False.elim (CondFormula.isBoxrightFree_boxright φ ψ h)

private theorem regularTrans_subst (x : RegularPCIndex) (σ : PropVar → Fm) (φ : Fm) :
    regularTrans x (φ.subst σ) = (regularTrans x φ).subst (fun p ↦ regularTrans x (σ p)) := by
  induction φ <;> simp [*]

private theorem boolEval_regularTrans (x : RegularPCIndex) (v : PropVar → Bool)
    (c : Fm → Fm → Bool) (φ : Fm) :
    (regularTrans x φ).boolEval v c =
      φ.boolEval v
        (fun α β ↦ (regularRHS x (regularTrans x α) (regularTrans x β)).boolEval v c) := by
  induction φ <;> simp [*]

private theorem boolEval_regularRHS_eq (x : RegularPCIndex)
    (v : PropVar → Bool) (c : Fm → Fm → Bool) (α β : Fm) :
    (regularRHS x α β).boolEval v c =
      match x with
      | .top => true
      | .disj => α.boolEval v c || β.boolEval v c
      | .ant => α.boolEval v c
      | .imp => !(α.boolEval v c) || β.boolEval v c
      | .con => β.boolEval v c
      | .conj => α.boolEval v c && β.boolEval v c
      | .nant => !(α.boolEval v c)
      | .nconj => !(α.boolEval v c) && β.boolEval v c
      | .bot => false := by
  cases x <;> simp [regularRHS]

private theorem isRegular_setOf_isTautology_regularTrans (x : RegularPCIndex) :
    IsRegular {ψ : Fm | (regularTrans x ψ).IsTautology} := by
  rw [isRegular_iff, isSemiregular_iff, isCondLogic_iff, closedRCEC_iff, closedRCEA_iff]
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · intro φ hφ
    rw [Set.mem_ofPred_eq, CondFormula.isTautology_iff]
    intro v c
    rw [boolEval_regularTrans]
    exact CondFormula.isTautology_iff.mp hφ v _
  · intro φ ψ hφ himp
    exact hφ.mp (by simpa using himp)
  · intro φ σ hφ
    change (regularTrans x (φ.subst σ)).IsTautology
    rw [regularTrans_subst]
    exact hφ.subst _
  · intro φ ψ θ
    rw [Set.mem_ofPred_eq, axiomCM_def, CondFormula.isTautology_iff]
    intro v c
    simp only [regularTrans_imp, regularTrans_boxright, regularTrans_and,
      CondFormula.boolEval_imp, CondFormula.boolEval_and, boolEval_regularRHS_eq]
    cases (regularTrans x φ).boolEval v c <;>
      cases (regularTrans x ψ).boolEval v c <;>
      cases (regularTrans x θ).boolEval v c <;>
      cases x <;> rfl
  · intro φ ψ θ
    rw [Set.mem_ofPred_eq, axiomCC_def, CondFormula.isTautology_iff]
    intro v c
    simp only [regularTrans_imp, regularTrans_boxright, regularTrans_and,
      CondFormula.boolEval_imp, CondFormula.boolEval_and, boolEval_regularRHS_eq]
    cases (regularTrans x φ).boolEval v c <;>
      cases (regularTrans x ψ).boolEval v c <;>
      cases (regularTrans x θ).boolEval v c <;>
      cases x <;> rfl
  · intro φ ψ θ hiff
    rw [Set.mem_ofPred_eq, CondFormula.isTautology_iff] at hiff ⊢
    intro v c
    have heq : (regularTrans x φ).boolEval v c = (regularTrans x ψ).boolEval v c := by
      have h := hiff v c
      simpa [CondFormula.boolEval_iff] using h
    simp [boolEval_regularRHS_congr x rfl heq]
  · intro φ ψ θ hiff
    rw [Set.mem_ofPred_eq, CondFormula.isTautology_iff] at hiff ⊢
    intro v c
    have heq : (regularTrans x φ).boolEval v c = (regularTrans x ψ).boolEval v c := by
      have h := hiff v c
      simpa [CondFormula.boolEval_iff] using h
    simp [boolEval_regularRHS_congr x heq rfl]

/-- Every formula `φ` is provably equivalent in `regularPCLogic x` to `regularTrans x φ`. -/
theorem iff_regularTrans_mem_regularPCLogic (x : RegularPCIndex) (φ : Fm) :
    φ.iff (regularTrans x φ) ∈ regularPCLogic x := by
  have hR := isRegular_regularPCLogic x
  have hC := hR.isCondLogic
  induction φ with
  | var p => exact hC.iff_refl (.var p)
  | bot => exact hC.iff_refl .bot
  | neg φ ih =>
    refine hC.mem_of_tautology_imp₁ (CondFormula.isTautology_iff.mpr fun v c ↦ ?_) ih
    simp only [regularTrans_neg, CondFormula.boolEval_imp, CondFormula.boolEval_iff,
      CondFormula.boolEval_neg]
    cases φ.boolEval v c <;> cases (regularTrans x φ).boolEval v c <;> rfl
  | or φ ψ ih₁ ih₂ =>
    refine hC.mem_of_tautology_imp₂ (CondFormula.isTautology_iff.mpr fun v c ↦ ?_) ih₁ ih₂
    simp only [regularTrans_or, CondFormula.boolEval_imp, CondFormula.boolEval_iff,
      CondFormula.boolEval_or]
    cases φ.boolEval v c <;> cases (regularTrans x φ).boolEval v c <;>
      cases ψ.boolEval v c <;> cases (regularTrans x ψ).boolEval v c <;> rfl
  | boxright φ ψ ih₁ ih₂ =>
    have h₁ := hR.rcea ψ ih₁
    have h₂ := hR.isSemiregular.rcec (regularTrans x φ) ih₂
    have h₃ := regularAxiom_mem_regularPCLogic x (regularTrans x φ) (regularTrans x ψ)
    rw [regularAxiom_def] at h₃
    exact hC.iff_trans (hC.iff_trans h₁ h₂) h₃

/-- Exact translation characterization: `φ ∈ regularPCLogic x` iff `regularTrans x φ` is a
classical propositional tautology. -/
theorem mem_regularPCLogic_iff_isTautology_regularTrans {x : RegularPCIndex} {φ : Fm} :
    φ ∈ regularPCLogic x ↔ (regularTrans x φ).IsTautology := by
  constructor
  · intro hφ
    have hSub : regularPCLogic x ⊆ {ψ : Fm | (regularTrans x ψ).IsTautology} := by
      refine regJoin_minimal (isRegular_setOf_isTautology_regularTrans x)
        (logicCR_subset (isRegular_setOf_isTautology_regularTrans x)) ?_
      rintro _ ⟨α, β, rfl⟩
      rw [Set.mem_ofPred_eq, regularAxiom_def, CondFormula.isTautology_iff]
      intro v c
      simp
    exact hSub hφ
  · intro htaut
    have hC := (isRegular_regularPCLogic x).isCondLogic
    exact hC.mp (hC.tautology htaut) (hC.iff_mpr (iff_regularTrans_mem_regularPCLogic x φ))

/-- Post completeness of classical propositional logic on `boxright`-free non-tautologies:
adding any `boxright`-free non-tautology `ψ` to a conditional logic `K` yields `bot ∈ K`. -/
theorem bot_mem_of_isBoxrightFree_of_not_isTautology {K : Set Fm} (hK : IsCondLogic K)
    {ψ : Fm} (hFree : ψ.IsBoxrightFree) (hNot : ¬ ψ.IsTautology) (hψK : ψ ∈ K) :
    CondFormula.bot ∈ K := by
  rw [CondFormula.isTautology_iff] at hNot
  push Not at hNot
  obtain ⟨v, c, hfalse⟩ := hNot
  have hval : ψ.boolEval v c = false := Bool.eq_false_iff.mpr hfalse
  let σ : PropVar → Fm := fun p ↦ if v p then .top else .bot
  have hNegTaut : (ψ.subst σ).neg.IsTautology := by
    rw [CondFormula.isTautology_iff]
    intro v' c'
    simp only [CondFormula.boolEval_neg, CondFormula.boolEval_subst]
    have hv : (fun p ↦ (σ p).boolEval v' c') = v := by
      funext p
      cases hp : v p <;> simp [σ, hp]
    rw [hv, CondFormula.boolEval_eq_of_isBoxrightFree hFree v _ c, hval]
    rfl
  have hPos : ψ.subst σ ∈ K := hK.subst σ hψK
  have hNeg : (ψ.subst σ).neg ∈ K := hK.tautology hNegTaut
  refine hK.mem_of_tautology_imp₂ (CondFormula.isTautology_iff.mpr fun v' c' ↦ ?_) hPos hNeg
  simp only [CondFormula.boolEval_imp, CondFormula.boolEval_neg, CondFormula.boolEval_bot]
  cases (ψ.subst σ).boolEval v' c' <;> rfl

/-- Each of the nine systems `regularPCLogic x` (`CR ⊕ X`) is a Post complete regular
conditional logic. -/
theorem isRegular_and_isPostComplete_regularPCLogic (x : RegularPCIndex) :
    IsRegular (regularPCLogic x) ∧ IsPostComplete (regularPCLogic x) := by
  refine ⟨isRegular_regularPCLogic x,
    isPostComplete_iff.mpr ⟨(isRegular_regularPCLogic x).isCondLogic, ?_, ?_⟩⟩
  · rw [isConsistentLogic_iff, mem_regularPCLogic_iff_isTautology_regularTrans, regularTrans_bot]
    exact CondFormula.not_isTautology_bot
  · intro K hK hSub hKCons
    obtain ⟨φ, hφK, hφNot⟩ := Set.exists_of_ssubset hSub
    have hiffK : φ.iff (regularTrans x φ) ∈ K :=
      hSub.le (iff_regularTrans_mem_regularPCLogic x φ)
    have hTransK : regularTrans x φ ∈ K := hK.mp hφK (hK.iff_mp hiffK)
    have hNotTaut : ¬ (regularTrans x φ).IsTautology :=
      mem_regularPCLogic_iff_isTautology_regularTrans.not.mp hφNot
    exact isConsistentLogic_iff.mp hKCons
      (bot_mem_of_isBoxrightFree_of_not_isTautology hK (isBoxrightFree_regularTrans x φ)
        hNotTaut hTransK)

/-- Every `regularSet x` is contained in the corresponding logic `regularPCLogic x`. -/
theorem regularSet_subset_regularPCLogic (x : RegularPCIndex) :
    regularSet x ⊆ regularPCLogic x := by
  intro φ hφ
  rw [mem_regularPCLogic_iff_isTautology_regularTrans, CondFormula.isTautology_iff]
  cases x <;> rcases hφ with rfl | rfl | rfl | rfl <;> intro _ _ <;> simp [regularRHS]

private theorem not_isConsistentLogic_of_regularSet_ne {L : Set Fm} (hC : IsCondLogic L)
    {x y : RegularPCIndex} (hne : x ≠ y) (hx : regularSet x ⊆ L) (hy : regularSet y ⊆ L) :
    ¬ IsConsistentLogic L := by
  rw [isConsistentLogic_iff, not_not]
  have contra {α : Fm} (h₁ : α ∈ L) (h₂ : α.neg ∈ L) : CondFormula.bot ∈ L := by
    refine hC.mem_of_tautology_imp₂ (CondFormula.isTautology_iff.mpr fun v c ↦ ?_) h₁ h₂
    simp only [CondFormula.boolEval_imp, CondFormula.boolEval_neg, CondFormula.boolEval_bot]
    cases α.boolEval v c <;> rfl
  cases x <;> cases y <;>
    simp only [regularSet, Set.insert_subset_iff, Set.singleton_subset_iff] at hx hy <;>
    rcases hx with ⟨hx₁, hx₂, hx₃, hx₄⟩ <;> rcases hy with ⟨hy₁, hy₂, hy₃, hy₄⟩
  all_goals
    first
    | exact False.elim (hne rfl)
    | exact contra hx₁ hy₁ | exact contra hy₁ hx₁
    | exact contra hx₂ hy₂ | exact contra hy₂ hx₂
    | exact contra hx₃ hy₃ | exact contra hy₃ hx₃
    | exact contra hx₄ hy₄ | exact contra hy₄ hx₄

/-- The nine logics `regularPCLogic x` are pairwise distinct. -/
theorem regularPCLogic_injective : Function.Injective regularPCLogic := by
  intro x y hxy
  by_contra hne
  have hPC := (isRegular_and_isPostComplete_regularPCLogic x).2
  exact not_isConsistentLogic_of_regularSet_ne hPC.isCondLogic hne
    (regularSet_subset_regularPCLogic x) (hxy ▸ regularSet_subset_regularPCLogic y)
    hPC.isConsistentLogic

private theorem exists_regularSet_subset_of_regular_postComplete {L : Set Fm}
    (hR : IsRegular L) (hPC : IsPostComplete L) : ∃ x : RegularPCIndex, regularSet x ⊆ L := by
  have hC := hR.isCondLogic
  have hComp := (postNumber_eq_one_iff hC hPC.isConsistentLogic).mp hPC.postNumber_eq_one
  let A : Fm := CondFormula.top.boxright .top
  let B : Fm := CondFormula.top.boxright .bot
  let C : Fm := CondFormula.bot.boxright .top
  let D : Fm := CondFormula.bot.boxright .bot
  have hBA : B.imp A ∈ L := hR.isSemiregular.boxright_bot_imp_boxright_top .top
  have hDC : D.imp C ∈ L := hR.isSemiregular.boxright_bot_imp_boxright_top .bot
  have noBoth {α : Fm} (h₁ : α ∈ L) (h₂ : α.neg ∈ L) : False := by
    apply isConsistentLogic_iff.mp hPC.isConsistentLogic
    refine hC.mem_of_tautology_imp₂ (CondFormula.isTautology_iff.mpr fun v c ↦ ?_) h₁ h₂
    simp only [CondFormula.boolEval_imp, CondFormula.boolEval_neg, CondFormula.boolEval_bot]
    cases α.boolEval v c <;> rfl
  have hTopCases : (A ∈ L ∧ B ∈ L) ∨ (A ∈ L ∧ B.neg ∈ L) ∨ (A.neg ∈ L ∧ B.neg ∈ L) := by
    rcases hComp A (by simp [A]) with hA | hAn <;> rcases hComp B (by simp [B]) with hB | hBn
    · exact Or.inl ⟨hA, hB⟩
    · exact Or.inr (Or.inl ⟨hA, hBn⟩)
    · exact False.elim (noBoth (hC.mp hB hBA) hAn)
    · exact Or.inr (Or.inr ⟨hAn, hBn⟩)
  have hBotCases : (C ∈ L ∧ D ∈ L) ∨ (C ∈ L ∧ D.neg ∈ L) ∨ (C.neg ∈ L ∧ D.neg ∈ L) := by
    rcases hComp C (by simp [C]) with hCp | hCn <;> rcases hComp D (by simp [D]) with hDp | hDn
    · exact Or.inl ⟨hCp, hDp⟩
    · exact Or.inr (Or.inl ⟨hCp, hDn⟩)
    · exact False.elim (noBoth (hC.mp hDp hDC) hCn)
    · exact Or.inr (Or.inr ⟨hCn, hDn⟩)
  rcases hTopCases with ⟨hA, hB⟩ | ⟨hA, hBn⟩ | ⟨hAn, hBn⟩ <;>
    rcases hBotCases with ⟨hCp, hDp⟩ | ⟨hCp, hDn⟩ | ⟨hCn, hDn⟩
  · refine ⟨.top, ?_⟩; rintro _ (rfl | rfl | rfl | rfl) <;> assumption
  · refine ⟨.disj, ?_⟩; rintro _ (rfl | rfl | rfl | rfl) <;> assumption
  · refine ⟨.ant, ?_⟩; rintro _ (rfl | rfl | rfl | rfl) <;> assumption
  · refine ⟨.imp, ?_⟩; rintro _ (rfl | rfl | rfl | rfl) <;> assumption
  · refine ⟨.con, ?_⟩; rintro _ (rfl | rfl | rfl | rfl) <;> assumption
  · refine ⟨.conj, ?_⟩; rintro _ (rfl | rfl | rfl | rfl) <;> assumption
  · refine ⟨.nant, ?_⟩; rintro _ (rfl | rfl | rfl | rfl) <;> assumption
  · refine ⟨.nconj, ?_⟩; rintro _ (rfl | rfl | rfl | rfl) <;> assumption
  · refine ⟨.bot, ?_⟩; rintro _ (rfl | rfl | rfl | rfl) <;> assumption

/-- Classification theorem: the Post complete regular conditional logics are precisely the nine
systems `regularPCLogic x`. -/
theorem setOf_isRegular_and_isPostComplete :
    {L : Set Fm | IsRegular L ∧ IsPostComplete L} = Set.range regularPCLogic := by
  ext L
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨hR, hPC⟩
    obtain ⟨x, hx⟩ := exists_regularSet_subset_of_regular_postComplete hR hPC
    refine ⟨x, ?_⟩
    let K₀ := regJoin logicCR (regularSet x)
    have hK₀Reg : IsRegular K₀ := isRegular_regJoin logicCR (regularSet x)
    have hK₀Comp : ∀ φ ∈ fmBot, φ ∈ K₀ ∨ φ.neg ∈ K₀ :=
      complete_on_fmBot_of_regularSet_subset hK₀Reg (subset_regJoin_right _ _)
    have hSubL : K₀ ⊆ L := regJoin_minimal hR (logicCR_subset hR) hx
    have hSubX : K₀ ⊆ regularPCLogic x := regJoin_minimal (isRegular_regularPCLogic x)
      (logicCR_subset (isRegular_regularPCLogic x)) (regularSet_subset_regularPCLogic x)
    exact eq_of_postComplete_of_complete_on_fmBot hK₀Reg.isCondLogic hK₀Comp
      (isRegular_and_isPostComplete_regularPCLogic x).2 hSubX hPC hSubL
  · rintro ⟨x, rfl⟩
    exact isRegular_and_isPostComplete_regularPCLogic x

private theorem mem_range_regularPCLogic_iff {L : Set Fm} :
    L ∈ Set.range regularPCLogic ↔ IsRegular L ∧ IsPostComplete L := by
  rw [← setOf_isRegular_and_isPostComplete]; rfl

/-- Bijection between `RegularPCIndex` and Post complete regular conditional logics. -/
noncomputable def equivRegularPostComplete :
    RegularPCIndex ≃ {L : Set Fm // IsRegular L ∧ IsPostComplete L} where
  toFun x := ⟨regularPCLogic x, isRegular_and_isPostComplete_regularPCLogic x⟩
  invFun L := Classical.choose (mem_range_regularPCLogic_iff.mpr L.2)
  left_inv x := regularPCLogic_injective (Classical.choose_spec
    (mem_range_regularPCLogic_iff.mpr (isRegular_and_isPostComplete_regularPCLogic x)))
  right_inv L := Subtype.ext (Classical.choose_spec (mem_range_regularPCLogic_iff.mpr L.2))

/-- There are exactly `9` Post complete regular conditional logics (`Nat.card`). -/
theorem card_regular_postComplete :
    Nat.card {L : Set Fm // IsRegular L ∧ IsPostComplete L} = 9 := by
  rw [← Nat.card_congr equivRegularPostComplete, natCard_regularPCIndex]

/-- There are exactly `9` Post complete regular conditional logics (`Cardinal.mk`). -/
theorem cardinal_regular_postComplete :
    Cardinal.mk {L : Set Fm // IsRegular L ∧ IsPostComplete L} = 9 := by
  rw [← Cardinal.mk_congr equivRegularPostComplete, Cardinal.mk_fintype, card_regularPCIndex]
  norm_cast

/-! ### Normal, variably strict, and connexive Post complete conditional logics -/

/-- Predicate singling out the four normal indices `.top`, `.disj`, `.imp`, `.con`. -/
def RegularPCIndex.IsNormalIndex (x : RegularPCIndex) : Prop :=
  x = .top ∨ x = .disj ∨ x = .imp ∨ x = .con

instance instDecidablePredIsNormalIndex : DecidablePred RegularPCIndex.IsNormalIndex :=
  fun x ↦ inferInstanceAs (Decidable (x = .top ∨ x = .disj ∨ x = .imp ∨ x = .con))

/-- `regularPCLogic x` is normal if and only if `x` is one of `.top`, `.disj`, `.imp`, `.con`. -/
theorem isNormal_regularPCLogic_iff {x : RegularPCIndex} :
    IsNormal (regularPCLogic x) ↔ x.IsNormalIndex := by
  constructor
  · intro hN
    have h₁ : axiomCN .top ∈ regularPCLogic x := hN.cn .top
    have h₂ : axiomCN .bot ∈ regularPCLogic x := hN.cn .bot
    rw [axiomCN_def, mem_regularPCLogic_iff_isTautology_regularTrans,
      CondFormula.isTautology_iff] at h₁ h₂
    have ht₁ := h₁ (fun _ ↦ false) (fun _ _ ↦ false)
    have ht₂ := h₂ (fun _ ↦ false) (fun _ _ ↦ false)
    cases x <;> simp [regularRHS] at ht₁ ht₂
    all_goals simp [RegularPCIndex.IsNormalIndex]
  · rintro (rfl | rfl | rfl | rfl) <;>
      refine isNormal_iff.mpr ⟨isRegular_regularPCLogic _, fun φ ↦ ?_⟩ <;>
      rw [axiomCN_def, mem_regularPCLogic_iff_isTautology_regularTrans,
        CondFormula.isTautology_iff] <;>
      intro v c <;> simp [regularRHS]

/-- For the four normal indices, `CR ⊕ X` coincides with `CK ⊕ X`. -/
theorem regularPCLogic_eq_regJoin_logicCK {x : RegularPCIndex} (hx : x.IsNormalIndex) :
    regularPCLogic x = regJoin logicCK (regularAxiomSet x) := by
  apply Set.Subset.antisymm
  · exact regJoin_minimal (isRegular_regJoin _ _)
      ((logicCR_subset isRegular_logicCK).trans (subset_regJoin_left _ _))
      (subset_regJoin_right _ _)
  · exact regJoin_minimal (isRegular_regularPCLogic x)
      (logicCK_subset (isNormal_regularPCLogic_iff.mpr hx))
      (subset_regJoin_right _ _)

/-- There are exactly four Post complete normal conditional logics: `.top`, `.disj`, `.imp`, and
`.con`. -/
theorem setOf_isNormal_and_isPostComplete :
    {L : Set Fm | IsNormal L ∧ IsPostComplete L} =
      {regularPCLogic .top, regularPCLogic .disj,
       regularPCLogic .imp, regularPCLogic .con} := by
  ext L
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hN, hPC⟩
    rcases mem_range_regularPCLogic_iff.mpr ⟨hN.isRegular, hPC⟩ with ⟨x, rfl⟩
    rcases isNormal_regularPCLogic_iff.mp hN with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨isNormal_regularPCLogic_iff.mpr (Or.inl rfl),
        (isRegular_and_isPostComplete_regularPCLogic .top).2⟩
    · exact ⟨isNormal_regularPCLogic_iff.mpr (Or.inr (Or.inl rfl)),
        (isRegular_and_isPostComplete_regularPCLogic .disj).2⟩
    · exact ⟨isNormal_regularPCLogic_iff.mpr (Or.inr (Or.inr (Or.inl rfl))),
        (isRegular_and_isPostComplete_regularPCLogic .imp).2⟩
    · exact ⟨isNormal_regularPCLogic_iff.mpr (Or.inr (Or.inr (Or.inr rfl))),
        (isRegular_and_isPostComplete_regularPCLogic .con).2⟩

private noncomputable def equivNormalPostComplete :
    {x : RegularPCIndex // x.IsNormalIndex} ≃ {L : Set Fm // IsNormal L ∧ IsPostComplete L} where
  toFun x := ⟨regularPCLogic x.1, isNormal_regularPCLogic_iff.mpr x.2,
    (isRegular_and_isPostComplete_regularPCLogic x.1).2⟩
  invFun L :=
    let hex := mem_range_regularPCLogic_iff.mpr ⟨L.2.1.isRegular, L.2.2⟩
    ⟨Classical.choose hex,
      isNormal_regularPCLogic_iff.mp ((Classical.choose_spec hex).symm ▸ L.2.1)⟩
  left_inv x := Subtype.ext (regularPCLogic_injective (Classical.choose_spec
    (mem_range_regularPCLogic_iff.mpr
      ⟨(isNormal_regularPCLogic_iff.mpr x.2).isRegular,
       (isRegular_and_isPostComplete_regularPCLogic x.1).2⟩)))
  right_inv L := Subtype.ext (Classical.choose_spec
    (mem_range_regularPCLogic_iff.mpr ⟨L.2.1.isRegular, L.2.2⟩))

/-- There are exactly `4` Post complete normal conditional logics (`Nat.card`). -/
theorem card_normal_postComplete :
    Nat.card {L : Set Fm // IsNormal L ∧ IsPostComplete L} = 4 := by
  rw [← Nat.card_congr equivNormalPostComplete, Nat.card_eq_fintype_card]
  decide

/-- There are exactly `4` Post complete normal conditional logics (`Cardinal.mk`). -/
theorem cardinal_normal_postComplete :
    Cardinal.mk {L : Set Fm // IsNormal L ∧ IsPostComplete L} = 4 := by
  rw [← Cardinal.mk_congr equivNormalPostComplete, Cardinal.mk_fintype]
  have hc : Fintype.card {x : RegularPCIndex // x.IsNormalIndex} = 4 := by decide
  rw [hc]
  norm_cast

/-- Predicate singling out the two variably strict indices `.top` and `.imp`. -/
def RegularPCIndex.IsVariablyStrictIndex (x : RegularPCIndex) : Prop :=
  x = .top ∨ x = .imp

instance instDecidablePredIsVariablyStrictIndex :
    DecidablePred RegularPCIndex.IsVariablyStrictIndex :=
  fun x ↦ inferInstanceAs (Decidable (x = .top ∨ x = .imp))

/-- `regularPCLogic x` is variably strict if and only if `x = .top` or `x = .imp`. -/
theorem isVariablyStrict_regularPCLogic_iff {x : RegularPCIndex} :
    IsVariablyStrict (regularPCLogic x) ↔ x.IsVariablyStrictIndex := by
  constructor
  · intro hVS
    have hN : x.IsNormalIndex := isNormal_regularPCLogic_iff.mp hVS.isNormal
    have hID : axiomID .bot ∈ regularPCLogic x := (isVariablyStrict_iff.mp hVS).2.1 .bot
    rw [axiomID_def, mem_regularPCLogic_iff_isTautology_regularTrans,
      CondFormula.isTautology_iff] at hID
    have ht := hID (fun _ ↦ false) (fun _ _ ↦ false)
    rcases hN with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · simp [regularRHS] at ht
    · exact Or.inr rfl
    · simp [regularRHS] at ht
  · rintro (rfl | rfl)
    · refine isVariablyStrict_iff.mpr ⟨isNormal_regularPCLogic_iff.mpr (Or.inl rfl),
        fun φ ↦ ?_, fun φ ψ ↦ ?_, fun φ ψ θ ↦ ?_, fun φ ψ θ ↦ ?_, fun φ ψ θ ↦ ?_⟩
      all_goals
        first
        | (rw [axiomID_def, mem_regularPCLogic_iff_isTautology_regularTrans,
             CondFormula.isTautology_iff]; intro _ _; simp [regularRHS])
        | (rw [axiomMOD_def, mem_regularPCLogic_iff_isTautology_regularTrans,
             CondFormula.isTautology_iff]; intro _ _; simp [regularRHS])
        | (rw [axiomSE_def, mem_regularPCLogic_iff_isTautology_regularTrans,
             CondFormula.isTautology_iff]; intro _ _; simp [regularRHS])
        | (rw [axiomSI_def, mem_regularPCLogic_iff_isTautology_regularTrans,
             CondFormula.isTautology_iff]; intro _ _; simp [regularRHS])
        | (rw [axiomRM_def, mem_regularPCLogic_iff_isTautology_regularTrans,
             CondFormula.isTautology_iff]; intro _ _; simp [regularRHS])
    · refine isVariablyStrict_iff.mpr
        ⟨isNormal_regularPCLogic_iff.mpr (Or.inr (Or.inr (Or.inl rfl))),
          fun φ ↦ ?_, fun φ ψ ↦ ?_, fun φ ψ θ ↦ ?_, fun φ ψ θ ↦ ?_, fun φ ψ θ ↦ ?_⟩
      · rw [axiomID_def, mem_regularPCLogic_iff_isTautology_regularTrans,
          CondFormula.isTautology_iff]
        intro v c; simp only [regularTrans_boxright, regularRHS, CondFormula.boolEval_imp]
        cases (regularTrans .imp φ).boolEval v c <;> rfl
      · rw [axiomMOD_def, mem_regularPCLogic_iff_isTautology_regularTrans,
          CondFormula.isTautology_iff]
        intro v c
        simp only [regularTrans_imp, regularTrans_boxright, regularTrans_neg, regularTrans_bot,
          regularRHS, CondFormula.boolEval_imp, CondFormula.boolEval_neg,
          CondFormula.boolEval_bot]
        cases (regularTrans .imp φ).boolEval v c <;>
          cases (regularTrans .imp ψ).boolEval v c <;> rfl
      · rw [axiomSE_def, mem_regularPCLogic_iff_isTautology_regularTrans,
          CondFormula.isTautology_iff]
        intro v c
        simp only [regularTrans_imp, regularTrans_boxright, regularTrans_and, regularRHS,
          CondFormula.boolEval_imp, CondFormula.boolEval_and]
        cases (regularTrans .imp φ).boolEval v c <;>
          cases (regularTrans .imp ψ).boolEval v c <;>
          cases (regularTrans .imp θ).boolEval v c <;> rfl
      · rw [axiomSI_def, mem_regularPCLogic_iff_isTautology_regularTrans,
          CondFormula.isTautology_iff]
        intro v c
        simp only [regularTrans_imp, regularTrans_boxright, regularTrans_neg, regularTrans_and,
          regularRHS, CondFormula.boolEval_imp, CondFormula.boolEval_neg,
          CondFormula.boolEval_and]
        cases (regularTrans .imp φ).boolEval v c <;>
          cases (regularTrans .imp ψ).boolEval v c <;>
          cases (regularTrans .imp θ).boolEval v c <;> rfl
      · rw [axiomRM_def, mem_regularPCLogic_iff_isTautology_regularTrans,
          CondFormula.isTautology_iff]
        intro v c
        simp only [regularTrans_imp, regularTrans_boxright, regularTrans_and, regularRHS,
          CondFormula.boolEval_imp, CondFormula.boolEval_and]
        cases (regularTrans .imp φ).boolEval v c <;>
          cases (regularTrans .imp ψ).boolEval v c <;>
          cases (regularTrans .imp θ).boolEval v c <;> rfl

/-- There are exactly two Post complete variably strict conditional logics: `.top` and `.imp`. -/
theorem setOf_isVariablyStrict_and_isPostComplete :
    {L : Set Fm | IsVariablyStrict L ∧ IsPostComplete L} =
      {regularPCLogic .top, regularPCLogic .imp} := by
  ext L
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hVS, hPC⟩
    rcases mem_range_regularPCLogic_iff.mpr ⟨hVS.isNormal.isRegular, hPC⟩ with ⟨x, rfl⟩
    rcases isVariablyStrict_regularPCLogic_iff.mp hVS with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨isVariablyStrict_regularPCLogic_iff.mpr (Or.inl rfl),
        (isRegular_and_isPostComplete_regularPCLogic .top).2⟩
    · exact ⟨isVariablyStrict_regularPCLogic_iff.mpr (Or.inr rfl),
        (isRegular_and_isPostComplete_regularPCLogic .imp).2⟩

private noncomputable def equivVariablyStrictPostComplete :
    {x : RegularPCIndex // x.IsVariablyStrictIndex} ≃
      {L : Set Fm // IsVariablyStrict L ∧ IsPostComplete L} where
  toFun x := ⟨regularPCLogic x.1, isVariablyStrict_regularPCLogic_iff.mpr x.2,
    (isRegular_and_isPostComplete_regularPCLogic x.1).2⟩
  invFun L :=
    let hex := mem_range_regularPCLogic_iff.mpr ⟨L.2.1.isNormal.isRegular, L.2.2⟩
    ⟨Classical.choose hex,
      isVariablyStrict_regularPCLogic_iff.mp ((Classical.choose_spec hex).symm ▸ L.2.1)⟩
  left_inv x := Subtype.ext (regularPCLogic_injective (Classical.choose_spec
    (mem_range_regularPCLogic_iff.mpr
      ⟨(isVariablyStrict_regularPCLogic_iff.mpr x.2).isNormal.isRegular,
       (isRegular_and_isPostComplete_regularPCLogic x.1).2⟩)))
  right_inv L := Subtype.ext (Classical.choose_spec
    (mem_range_regularPCLogic_iff.mpr ⟨L.2.1.isNormal.isRegular, L.2.2⟩))

/-- There are exactly `2` Post complete variably strict conditional logics (`Nat.card`). -/
theorem card_variablyStrict_postComplete :
    Nat.card {L : Set Fm // IsVariablyStrict L ∧ IsPostComplete L} = 2 := by
  rw [← Nat.card_congr equivVariablyStrictPostComplete, Nat.card_eq_fintype_card]
  decide

/-- There are exactly `2` Post complete variably strict conditional logics (`Cardinal.mk`). -/
theorem cardinal_variablyStrict_postComplete :
    Cardinal.mk {L : Set Fm // IsVariablyStrict L ∧ IsPostComplete L} = 2 := by
  rw [← Cardinal.mk_congr equivVariablyStrictPostComplete, Cardinal.mk_fintype]
  have hc : Fintype.card {x : RegularPCIndex // x.IsVariablyStrictIndex} = 2 := by decide
  rw [hc]
  norm_cast

/-- No normal connexive conditional logic is consistent. -/
theorem not_isConsistentLogic_of_isNormal_of_isConnexive {L : Set Fm}
    (hN : IsNormal L) (hC : IsConnexive L) : ¬ IsConsistentLogic L := by
  rw [isConsistentLogic_iff, not_not]
  have h₁ : CondFormula.top.neg.boxright .top ∈ L := by
    simpa [axiomCN_def] using hN.cn CondFormula.top.neg
  have h₂ : (CondFormula.top.neg.boxright .top).neg ∈ L := by
    simpa [axiomAristotle_def] using hC.aristotle .top
  refine hN.isCondLogic.mem_of_tautology_imp₂
    (CondFormula.isTautology_iff.mpr fun v c ↦ ?_) h₁ h₂
  simp only [CondFormula.boolEval_imp, CondFormula.boolEval_neg, CondFormula.boolEval_bot]
  cases (CondFormula.top.neg.boxright .top).boolEval v c <;> rfl

/-- Predicate singling out the two connexive regular indices `.bot` and `.conj`. -/
def RegularPCIndex.IsConnexiveIndex (x : RegularPCIndex) : Prop :=
  x = .bot ∨ x = .conj

instance instDecidablePredIsConnexiveIndex :
    DecidablePred RegularPCIndex.IsConnexiveIndex :=
  fun x ↦ inferInstanceAs (Decidable (x = .bot ∨ x = .conj))

/-- `regularPCLogic x` is connexive if and only if `x = .bot` or `x = .conj`. -/
theorem isConnexive_regularPCLogic_iff {x : RegularPCIndex} :
    IsConnexive (regularPCLogic x) ↔ x = .bot ∨ x = .conj := by
  constructor
  · intro hC
    have h₁ : axiomAristotle .top ∈ regularPCLogic x := hC.aristotle .top
    have h₂ : axiomAristotle .bot ∈ regularPCLogic x := hC.aristotle .bot
    rw [axiomAristotle_def, mem_regularPCLogic_iff_isTautology_regularTrans,
      CondFormula.isTautology_iff] at h₁ h₂
    have ht₁ := h₁ (fun _ ↦ false) (fun _ _ ↦ false)
    have ht₂ := h₂ (fun _ ↦ false) (fun _ _ ↦ false)
    cases x <;> simp [regularRHS] at ht₁ ht₂
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rintro (rfl | rfl)
    · refine isConnexive_iff.mpr ⟨(isRegular_regularPCLogic .bot).isCondLogic, fun φ ↦ ?_⟩
      rw [axiomAristotle_def, mem_regularPCLogic_iff_isTautology_regularTrans,
        CondFormula.isTautology_iff]
      intro _ _; simp [regularRHS]
    · refine isConnexive_iff.mpr ⟨(isRegular_regularPCLogic .conj).isCondLogic, fun φ ↦ ?_⟩
      rw [axiomAristotle_def, mem_regularPCLogic_iff_isTautology_regularTrans,
        CondFormula.isTautology_iff]
      intro v c
      simp only [regularTrans_neg, regularTrans_boxright, regularRHS,
        CondFormula.boolEval_neg, CondFormula.boolEval_and]
      cases (regularTrans .conj φ).boolEval v c <;> rfl

/-- The Post complete regular connexive conditional logics are precisely `regularPCLogic .bot`
and `regularPCLogic .conj`. -/
theorem setOf_isRegular_isConnexive_isPostComplete :
    {L : Set Fm | IsRegular L ∧ IsConnexive L ∧ IsPostComplete L} =
      {regularPCLogic .bot, regularPCLogic .conj} := by
  ext L
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hR, hC, hPC⟩
    rcases mem_range_regularPCLogic_iff.mpr ⟨hR, hPC⟩ with ⟨x, rfl⟩
    exact isConnexive_regularPCLogic_iff.mp hC |>.imp
      (congrArg regularPCLogic) (congrArg regularPCLogic)
  · rintro (rfl | rfl)
    · exact ⟨isRegular_regularPCLogic .bot, isConnexive_regularPCLogic_iff.mpr (Or.inl rfl),
        (isRegular_and_isPostComplete_regularPCLogic .bot).2⟩
    · exact ⟨isRegular_regularPCLogic .conj, isConnexive_regularPCLogic_iff.mpr (Or.inr rfl),
        (isRegular_and_isPostComplete_regularPCLogic .conj).2⟩

private noncomputable def equivRegularConnexivePostComplete :
    {x : RegularPCIndex // x.IsConnexiveIndex} ≃
      {L : Set Fm // IsRegular L ∧ IsConnexive L ∧ IsPostComplete L} where
  toFun x := ⟨regularPCLogic x.1, isRegular_regularPCLogic x.1,
    isConnexive_regularPCLogic_iff.mpr x.2,
    (isRegular_and_isPostComplete_regularPCLogic x.1).2⟩
  invFun L :=
    let hex := mem_range_regularPCLogic_iff.mpr ⟨L.2.1, L.2.2.2⟩
    ⟨Classical.choose hex,
      isConnexive_regularPCLogic_iff.mp ((Classical.choose_spec hex).symm ▸ L.2.2.1)⟩
  left_inv x := Subtype.ext (regularPCLogic_injective (Classical.choose_spec
    (mem_range_regularPCLogic_iff.mpr
      ⟨isRegular_regularPCLogic x.1, (isRegular_and_isPostComplete_regularPCLogic x.1).2⟩)))
  right_inv L := Subtype.ext (Classical.choose_spec
    (mem_range_regularPCLogic_iff.mpr ⟨L.2.1, L.2.2.2⟩))

/-- There are exactly `2` Post complete regular connexive conditional logics (`Nat.card`). -/
theorem card_regular_connexive_postComplete :
    Nat.card {L : Set Fm // IsRegular L ∧ IsConnexive L ∧ IsPostComplete L} = 2 := by
  rw [← Nat.card_congr equivRegularConnexivePostComplete, Nat.card_eq_fintype_card]
  decide

/-- There are exactly `2` Post complete regular connexive conditional logics (`Cardinal.mk`). -/
theorem cardinal_regular_connexive_postComplete :
    Cardinal.mk {L : Set Fm // IsRegular L ∧ IsConnexive L ∧ IsPostComplete L} = 2 := by
  rw [← Cardinal.mk_congr equivRegularConnexivePostComplete, Cardinal.mk_fintype]
  have hc : Fintype.card {x : RegularPCIndex // x.IsConnexiveIndex} = 2 := by decide
  rw [hc]
  norm_cast

/-! ### `(x)`-consistency, the 2-world `Bool` counterexample, and repaired embeddings -/

private theorem conj_regularSetList_imp_bot_of_not_isConsistentSet {L : Set Fm}
    (hC : IsCondLogic L) {x : RegularPCIndex} (hInc : ¬ IsConsistentSet L (regularSet x)) :
    (CondFormula.conjList (regularSetList x)).imp .bot ∈ L := by
  rw [isConsistentSet_iff, not_not, derives_iff] at hInc
  obtain ⟨l, hl, himp⟩ := hInc
  refine hC.mem_of_tautology_imp₁ (CondFormula.isTautology_iff.mpr fun v c ↦ ?_) himp
  simp only [CondFormula.boolEval_imp, CondFormula.boolEval_bot, CondFormula.boolEval_conjList]
  cases hall : (regularSetList x).all (fun φ ↦ φ.boolEval v c) with
  | false => cases l.all (fun φ ↦ φ.boolEval v c) <;> rfl
  | true =>
    have hsub : l.all (fun φ ↦ φ.boolEval v c) = true := by
      rw [List.all_eq_true] at hall ⊢
      intro γ hγ
      exact hall γ ((mem_regularSet_iff_mem_regularSetList x γ).mp (hl γ hγ))
    rw [hsub]
    rfl

/-- Every consistent regular conditional logic `L` is `L`-consistent with at least one of the
nine closed conditional sets `regularSet x` (`L + (x)` is consistent). -/
theorem exists_regularSet_isConsistentSet {L : Set Fm} (hL : IsRegular L)
    (hCons : IsConsistentLogic L) : ∃ x : RegularPCIndex, IsConsistentSet L (regularSet x) := by
  by_contra! hAllInc
  have hC := hL.isCondLogic
  have hBA := hL.isSemiregular.boxright_bot_imp_boxright_top .top
  have hDC := hL.isSemiregular.boxright_bot_imp_boxright_top .bot
  let prems : List Fm :=
    [(CondFormula.top.boxright .bot).imp (CondFormula.top.boxright .top),
     (CondFormula.bot.boxright .bot).imp (CondFormula.bot.boxright .top),
     (CondFormula.conjList (regularSetList .top)).imp .bot,
     (CondFormula.conjList (regularSetList .disj)).imp .bot,
     (CondFormula.conjList (regularSetList .ant)).imp .bot,
     (CondFormula.conjList (regularSetList .imp)).imp .bot,
     (CondFormula.conjList (regularSetList .con)).imp .bot,
     (CondFormula.conjList (regularSetList .conj)).imp .bot,
     (CondFormula.conjList (regularSetList .nant)).imp .bot,
     (CondFormula.conjList (regularSetList .nconj)).imp .bot,
     (CondFormula.conjList (regularSetList .bot)).imp .bot]
  have hmem : ∀ α ∈ prems, α ∈ L := by
    intro α hα
    simp only [prems, List.mem_cons, List.not_mem_nil, or_false] at hα
    rcases hα with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hBA
    · exact hDC
    all_goals exact conj_regularSetList_imp_bot_of_not_isConsistentSet hC (hAllInc _)
  have hbot : CondFormula.bot ∈ L := by
    refine hC.of_boolEval_imp (l := prems) (fun v c hall ↦ ?_) hmem
    simp only [prems, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      regularSetList, CondFormula.conjList_cons, CondFormula.conjList_nil,
      CondFormula.boolEval_imp, CondFormula.boolEval_and, CondFormula.boolEval_neg,
      CondFormula.boolEval_boxright, CondFormula.boolEval_top, CondFormula.boolEval_bot] at hall
    cases h₁ : c .top .top <;> cases h₂ : c .top .bot <;>
      cases h₃ : c .bot .top <;> cases h₄ : c .bot .bot <;>
      simp [h₁, h₂, h₃, h₄] at hall
  exact isConsistentLogic_iff.mp hCons hbot

/-- Every consistent normal conditional logic `L` is `L`-consistent with at least one of the
four normal closed sets `regularSet x` (`x.IsNormalIndex`). -/
theorem exists_normal_regularSet_isConsistentSet {L : Set Fm} (hL : IsNormal L)
    (hCons : IsConsistentLogic L) :
    ∃ x : RegularPCIndex, x.IsNormalIndex ∧ IsConsistentSet L (regularSet x) := by
  by_contra! hAllInc
  have hC := hL.isCondLogic
  have hCNTop : CondFormula.top.boxright .top ∈ L := by simpa [axiomCN_def] using hL.cn .top
  have hCNBot : CondFormula.bot.boxright .top ∈ L := by simpa [axiomCN_def] using hL.cn .bot
  let prems : List Fm :=
    [CondFormula.top.boxright .top,
     CondFormula.bot.boxright .top,
     (CondFormula.conjList (regularSetList .top)).imp .bot,
     (CondFormula.conjList (regularSetList .disj)).imp .bot,
     (CondFormula.conjList (regularSetList .imp)).imp .bot,
     (CondFormula.conjList (regularSetList .con)).imp .bot]
  have hmem : ∀ α ∈ prems, α ∈ L := by
    intro α hα
    simp only [prems, List.mem_cons, List.not_mem_nil, or_false] at hα
    rcases hα with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hCNTop
    · exact hCNBot
    · exact conj_regularSetList_imp_bot_of_not_isConsistentSet hC
        (hAllInc .top (Or.inl rfl))
    · exact conj_regularSetList_imp_bot_of_not_isConsistentSet hC
        (hAllInc .disj (Or.inr (Or.inl rfl)))
    · exact conj_regularSetList_imp_bot_of_not_isConsistentSet hC
        (hAllInc .imp (Or.inr (Or.inr (Or.inl rfl))))
    · exact conj_regularSetList_imp_bot_of_not_isConsistentSet hC
        (hAllInc .con (Or.inr (Or.inr (Or.inr rfl))))
  have hbot : CondFormula.bot ∈ L := by
    refine hC.of_boolEval_imp (l := prems) (fun v c hall ↦ ?_) hmem
    simp only [prems, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      regularSetList, CondFormula.conjList_cons, CondFormula.conjList_nil,
      CondFormula.boolEval_imp, CondFormula.boolEval_and, CondFormula.boolEval_neg,
      CondFormula.boolEval_boxright, CondFormula.boolEval_top, CondFormula.boolEval_bot] at hall
    cases h₁ : c .top .top <;> cases h₂ : c .top .bot <;>
      cases h₃ : c .bot .top <;> cases h₄ : c .bot .bot <;>
      simp [h₁, h₂, h₃, h₄] at hall
  exact isConsistentLogic_iff.mp hCons hbot

/-- Two-world proposition selection frame on `Bool` whose normal logic is not contained in any of
the nine Post complete regular conditional logics. -/
noncomputable def counterPropFrame : PropSelectionFrame.{0} where
  World := Bool
  nonempty_world := ⟨true⟩
  select w X := by
    classical
    exact if X = Set.univ then (if w then ∅ else {true})
      else if X = {true} then Set.univ
      else ∅

private theorem truthSet_top_boxright_bot_counterPropFrame
    (M : PropSelectionModel counterPropFrame) :
    M.truthSet (CondFormula.top.boxright .bot) = {true} := by
  ext w
  rw [PropSelectionModel.mem_truthSet_iff, PropSelectionModel.satisfies_boxright,
    PropSelectionModel.truthSet_top, PropSelectionModel.truthSet_bot]
  dsimp only [counterPropFrame]
  split_ifs with h₁ hw
  · subst hw
    exact iff_of_true (Set.empty_subset _) (Set.mem_singleton true)
  · cases w
    · exact iff_of_false (fun h ↦ h (Set.mem_singleton true))
        (fun h ↦ Bool.noConfusion (Set.mem_singleton_iff.mp h))
    · exact False.elim (hw rfl)
  · exact False.elim (h₁ rfl)
  · exact False.elim (h₁ rfl)

private theorem neg_boxright_bot_mem_counterPropFrame_logic :
    ((CondFormula.top.boxright .bot).boxright .bot).neg ∈ counterPropFrame.logic := by
  rw [PropSelectionFrame.mem_logic_iff, PropSelectionFrame.validates_iff]
  intro M
  rw [PropSelectionModel.validates_iff]
  intro w
  rw [PropSelectionModel.satisfies_neg, PropSelectionModel.satisfies_boxright,
    truthSet_top_boxright_bot_counterPropFrame, PropSelectionModel.truthSet_bot]
  have hne : ({true} : Set Bool) ≠ Set.univ := by
    intro h
    have hf : false ∈ ({true} : Set Bool) := h ▸ trivial
    simp at hf
  dsimp only [counterPropFrame]
  split_ifs with h₁ _ h₂
  · exact False.elim (hne h₁)
  · exact False.elim (hne h₁)
  · intro hsub
    exact hsub (Set.mem_univ true)
  · exact False.elim (h₂ rfl)

private theorem neg_boxright_self_mem_counterPropFrame_logic :
    ((CondFormula.top.boxright .bot).neg.boxright (CondFormula.top.boxright .bot)) ∈
      counterPropFrame.logic := by
  rw [PropSelectionFrame.mem_logic_iff, PropSelectionFrame.validates_iff]
  intro M
  rw [PropSelectionModel.validates_iff]
  intro w
  rw [PropSelectionModel.satisfies_boxright, PropSelectionModel.truthSet_neg,
    truthSet_top_boxright_bot_counterPropFrame]
  have hne₁ : ({true} : Set Bool)ᶜ ≠ Set.univ := by
    intro h
    have ht : true ∈ ({true} : Set Bool)ᶜ := h ▸ trivial
    simp at ht
  have hne₂ : ({true} : Set Bool)ᶜ ≠ {true} := by
    intro h
    have ht : true ∈ ({true} : Set Bool)ᶜ := h.symm ▸ Set.mem_singleton true
    simp at ht
  dsimp only [counterPropFrame]
  split_ifs with h₁ _ h₂
  · exact False.elim (hne₁ h₁)
  · exact False.elim (hne₁ h₁)
  · exact False.elim (hne₂ h₂)
  · exact Set.empty_subset _

/-- The normal logic `counterPropFrame.logic` is not contained in `regularPCLogic x` for any
`x : RegularPCIndex`. -/
theorem not_counterPropFrame_logic_subset_regularPCLogic (x : RegularPCIndex) :
    ¬ (counterPropFrame.logic ⊆ regularPCLogic x) := by
  intro hSub
  have hN : x.IsNormalIndex := by
    rw [← isNormal_regularPCLogic_iff]
    exact isNormal_iff.mpr ⟨isRegular_regularPCLogic x,
      fun φ ↦ hSub (counterPropFrame.isNormal_logic.cn φ)⟩
  rcases hN with rfl | rfl | rfl | rfl
  · have h := hSub neg_boxright_bot_mem_counterPropFrame_logic
    rw [mem_regularPCLogic_iff_isTautology_regularTrans, CondFormula.isTautology_iff] at h
    have hf := h (fun _ ↦ false) (fun _ _ ↦ false)
    simp [regularRHS] at hf
  · have h := hSub neg_boxright_bot_mem_counterPropFrame_logic
    rw [mem_regularPCLogic_iff_isTautology_regularTrans, CondFormula.isTautology_iff] at h
    have hf := h (fun _ ↦ false) (fun _ _ ↦ false)
    simp [regularRHS] at hf
  · have h := hSub neg_boxright_bot_mem_counterPropFrame_logic
    rw [mem_regularPCLogic_iff_isTautology_regularTrans, CondFormula.isTautology_iff] at h
    have hf := h (fun _ ↦ false) (fun _ _ ↦ false)
    simp [regularRHS] at hf
  · have h := hSub neg_boxright_self_mem_counterPropFrame_logic
    rw [mem_regularPCLogic_iff_isTautology_regularTrans, CondFormula.isTautology_iff] at h
    have hf := h (fun _ ↦ false) (fun _ _ ↦ false)
    simp [regularRHS] at hf

/-- There exists a consistent normal (and hence regular) conditional logic not contained in any of
the nine Post complete regular conditional logics. -/
theorem exists_consistent_normal_not_subset_regularPCLogic :
    ∃ L : Set Fm, IsNormal L ∧ IsRegular L ∧ IsConsistentLogic L ∧
      ∀ x : RegularPCIndex, ¬ (L ⊆ regularPCLogic x) :=
  ⟨counterPropFrame.logic, counterPropFrame.isNormal_logic,
    counterPropFrame.isNormal_logic.isRegular, counterPropFrame.isConsistentLogic_logic,
    not_counterPropFrame_logic_subset_regularPCLogic⟩

/-- There exists a coatom in the normal extension lattice `NExt(CK)` whose underlying logic is not
Post complete in `Ext(CK)`. -/
theorem exists_coatom_nExt_not_isPostComplete :
    ∃ K : NExt logicCK, IsCoatom K ∧ ¬ IsPostComplete K.carrier := by
  obtain ⟨M, hSub, hMN, hMCons, hMMax⟩ :=
    exists_maximal_normal counterPropFrame.isNormal_logic counterPropFrame.isConsistentLogic_logic
  refine ⟨⟨M, hMN, logicCK_subset hMN⟩, (NExt.isCoatom_iff _).mpr ⟨hMCons, hMMax⟩, fun hPC ↦ ?_⟩
  rcases mem_range_regularPCLogic_iff.mpr ⟨hMN.isRegular, hPC⟩ with ⟨x, hMx⟩
  exact not_counterPropFrame_logic_subset_regularPCLogic x (hMx ▸ hSub)

/-- Repaired regular embedding theorem: a regular conditional logic `L` is contained in at least
one of the nine Post complete regular logics whenever `regJoin L (regularSet x)` is consistent for
some `x`. -/
theorem subset_regularPCLogic_of_exists_consistent_regJoin {L : Set Fm} (hL : IsRegular L)
    (hExt : ∃ x : RegularPCIndex, IsConsistentLogic (regJoin L (regularSet x))) :
    ∃ x : RegularPCIndex, L ⊆ regularPCLogic x := by
  obtain ⟨x, hCons⟩ := hExt
  obtain ⟨M, hKM, hMPC⟩ :=
    exists_postComplete_extension (isRegular_regJoin L (regularSet x)).isCondLogic hCons
  let K₀ := regJoin logicCR (regularSet x)
  have hK₀Reg : IsRegular K₀ := isRegular_regJoin logicCR (regularSet x)
  have hK₀Comp : ∀ φ ∈ fmBot, φ ∈ K₀ ∨ φ.neg ∈ K₀ :=
    complete_on_fmBot_of_regularSet_subset hK₀Reg (subset_regJoin_right _ _)
  have hK₀SubK : K₀ ⊆ regJoin L (regularSet x) :=
    regJoin_minimal (isRegular_regJoin L (regularSet x))
      ((logicCR_subset hL).trans (subset_regJoin_left _ _))
      (subset_regJoin_right _ _)
  have hK₀SubX : K₀ ⊆ regularPCLogic x :=
    regJoin_minimal (isRegular_regularPCLogic x)
      (logicCR_subset (isRegular_regularPCLogic x)) (regularSet_subset_regularPCLogic x)
  have hEq : M = regularPCLogic x :=
    eq_of_postComplete_of_complete_on_fmBot hK₀Reg.isCondLogic hK₀Comp
      hMPC (hK₀SubK.trans hKM) (isRegular_and_isPostComplete_regularPCLogic x).2 hK₀SubX
  exact ⟨x, (subset_regJoin_left L (regularSet x)).trans (hEq ▸ hKM)⟩

/-- Exact criterion for embeddability of a regular logic into one of the nine Post complete
regular conditional logics. -/
theorem exists_subset_regularPCLogic_iff {L : Set Fm} (hL : IsRegular L) :
    (∃ x : RegularPCIndex, L ⊆ regularPCLogic x) ↔
      ∃ x : RegularPCIndex, IsConsistentLogic (regJoin L (regularSet x)) := by
  constructor
  · rintro ⟨x, hSub⟩
    refine ⟨x, isConsistentLogic_iff.mpr fun hbot ↦ ?_⟩
    have hJoinSub : regJoin L (regularSet x) ⊆ regularPCLogic x :=
      regJoin_minimal (isRegular_regularPCLogic x) hSub (regularSet_subset_regularPCLogic x)
    exact isConsistentLogic_iff.mp
      (isRegular_and_isPostComplete_regularPCLogic x).2.isConsistentLogic (hJoinSub hbot)
  · exact subset_regularPCLogic_of_exists_consistent_regJoin hL

/-- Repaired normal embedding corollary: a normal conditional logic `L` is contained in one of
the four Post complete normal logics whenever `regJoin L (regularSet x)` is consistent for some
`x`. -/
theorem subset_normal_regularPCLogic_of_exists_consistent_regJoin {L : Set Fm} (hL : IsNormal L)
    (hExt : ∃ x : RegularPCIndex, IsConsistentLogic (regJoin L (regularSet x))) :
    ∃ x : RegularPCIndex, x.IsNormalIndex ∧ L ⊆ regularPCLogic x := by
  obtain ⟨x, hSub⟩ := subset_regularPCLogic_of_exists_consistent_regJoin hL.isRegular hExt
  have hNx : IsNormal (regularPCLogic x) :=
    isNormal_iff.mpr ⟨isRegular_regularPCLogic x, fun φ ↦ hSub (hL.cn φ)⟩
  exact ⟨x, isNormal_regularPCLogic_iff.mp hNx, hSub⟩

/-- Exact criterion for embeddability of a normal logic into one of the four Post complete normal
conditional logics. -/
theorem exists_subset_normal_regularPCLogic_iff {L : Set Fm} (hL : IsNormal L) :
    (∃ x : RegularPCIndex, x.IsNormalIndex ∧ L ⊆ regularPCLogic x) ↔
      ∃ x : RegularPCIndex, x.IsNormalIndex ∧ IsConsistentLogic (regJoin L (regularSet x)) := by
  constructor
  · rintro ⟨x, hx, hSub⟩
    refine ⟨x, hx, isConsistentLogic_iff.mpr fun hbot ↦ ?_⟩
    have hJoinSub : regJoin L (regularSet x) ⊆ regularPCLogic x :=
      regJoin_minimal (isRegular_regularPCLogic x) hSub (regularSet_subset_regularPCLogic x)
    exact isConsistentLogic_iff.mp
      (isRegular_and_isPostComplete_regularPCLogic x).2.isConsistentLogic (hJoinSub hbot)
  · rintro ⟨x, -, hCons⟩
    exact subset_normal_regularPCLogic_of_exists_consistent_regJoin hL ⟨x, hCons⟩

/-! ### Single-point neighborhood and proposition selection frames -/

private noncomputable def singleRegNbhd (x : RegularPCIndex)
    (X : Set PUnit.{1}) : Set (Set PUnit.{1}) := by
  classical
  exact match x with
    | .top => {Set.univ, ∅}
    | .disj => if PUnit.unit ∉ X then {Set.univ} else {Set.univ, ∅}
    | .ant => if PUnit.unit ∉ X then ∅ else {Set.univ, ∅}
    | .imp => if PUnit.unit ∈ X then {Set.univ} else {Set.univ, ∅}
    | .con => {Set.univ}
    | .conj => if PUnit.unit ∈ X then {Set.univ} else ∅
    | .nant => if PUnit.unit ∈ X then ∅ else {Set.univ, ∅}
    | .nconj => if PUnit.unit ∉ X then {Set.univ} else ∅
    | .bot => ∅

/-- Single-point neighborhood frame on `PUnit` characterizing `regularPCLogic x`. -/
noncomputable def singleRegNbhdFrame (x : RegularPCIndex) : CondNeighborhoodFrame.{0} where
  World := PUnit.{1}
  nonempty_world := ⟨PUnit.unit⟩
  nbhd _ X := singleRegNbhd x X

private theorem set_punit_mem_univ_empty (Y : Set PUnit.{1}) :
    Y ∈ ({Set.univ, ∅} : Set (Set PUnit.{1})) := by
  by_cases h : PUnit.unit ∈ Y
  · left; ext ⟨⟩; simp [h]
  · right; ext ⟨⟩; simp [h]

@[simp] private theorem punit_empty_eq_univ_iff :
    ((∅ : Set PUnit.{1}) = Set.univ) ↔ False :=
  iff_false_intro fun h ↦ (h ▸ trivial : PUnit.unit ∈ (∅ : Set PUnit.{1}))

private theorem satisfies_regularRHS_nbhd {F : CondNeighborhoodFrame.{0}}
    (M : CondNeighborhoodModel F) (w : F.World) (x : RegularPCIndex) (φ ψ : Fm) :
    M.satisfies w (regularRHS x φ ψ) ↔
      match x with
      | .top => True
      | .disj => M.satisfies w φ ∨ M.satisfies w ψ
      | .ant => M.satisfies w φ
      | .imp => M.satisfies w φ → M.satisfies w ψ
      | .con => M.satisfies w ψ
      | .conj => M.satisfies w φ ∧ M.satisfies w ψ
      | .nant => ¬ M.satisfies w φ
      | .nconj => ¬ M.satisfies w φ ∧ M.satisfies w ψ
      | .bot => False := by
  cases x <;> simp [regularRHS]

private theorem satisfies_regularRHS_prop {F : PropSelectionFrame.{0}}
    (M : PropSelectionModel F) (w : F.World) (x : RegularPCIndex) (φ ψ : Fm) :
    M.satisfies w (regularRHS x φ ψ) ↔
      match x with
      | .top => True
      | .disj => M.satisfies w φ ∨ M.satisfies w ψ
      | .ant => M.satisfies w φ
      | .imp => M.satisfies w φ → M.satisfies w ψ
      | .con => M.satisfies w ψ
      | .conj => M.satisfies w φ ∧ M.satisfies w ψ
      | .nant => ¬ M.satisfies w φ
      | .nconj => ¬ M.satisfies w φ ∧ M.satisfies w ψ
      | .bot => False := by
  cases x <;> simp [regularRHS]

/-- Every `singleRegNbhdFrame x` is a regular neighborhood frame. -/
theorem isRegular_singleRegNbhdFrame (x : RegularPCIndex) : (singleRegNbhdFrame x).IsRegular := by
  rw [CondNeighborhoodFrame.isRegular_iff, CondNeighborhoodFrame.satisfiesCM_iff,
    CondNeighborhoodFrame.satisfiesCC_iff]
  have hEmpty : (∀ X Y : Set PUnit.{1}, X ∩ Y ∈ (∅ : Set (Set PUnit.{1})) →
      X ∈ (∅ : Set (Set PUnit.{1})) ∧ Y ∈ (∅ : Set (Set PUnit.{1}))) ∧
      (∀ X Y : Set PUnit.{1}, X ∈ (∅ : Set (Set PUnit.{1})) →
        Y ∈ (∅ : Set (Set PUnit.{1})) → X ∩ Y ∈ (∅ : Set (Set PUnit.{1}))) :=
    ⟨fun _ _ h ↦ False.elim h, fun _ _ h _ ↦ False.elim h⟩
  have hUniv : (∀ X Y : Set PUnit.{1}, X ∩ Y ∈ ({Set.univ} : Set (Set PUnit.{1})) →
      X ∈ ({Set.univ} : Set (Set PUnit.{1})) ∧ Y ∈ ({Set.univ} : Set (Set PUnit.{1}))) ∧
      (∀ X Y : Set PUnit.{1}, X ∈ ({Set.univ} : Set (Set PUnit.{1})) →
        Y ∈ ({Set.univ} : Set (Set PUnit.{1})) → X ∩ Y ∈ ({Set.univ} : Set (Set PUnit.{1}))) := by
    refine ⟨fun X Y h ↦ ?_, fun X Y hX hY ↦ ?_⟩
    · simp only [Set.mem_singleton_iff] at h ⊢
      exact ⟨Set.eq_univ_of_univ_subset (h ▸ Set.inter_subset_left),
        Set.eq_univ_of_univ_subset (h ▸ Set.inter_subset_right)⟩
    · simp only [Set.mem_singleton_iff] at hX hY ⊢
      simp [hX, hY]
  have hBoth : (∀ X Y : Set PUnit.{1}, X ∩ Y ∈ ({Set.univ, ∅} : Set (Set PUnit.{1})) →
      X ∈ ({Set.univ, ∅} : Set (Set PUnit.{1})) ∧ Y ∈ ({Set.univ, ∅} : Set (Set PUnit.{1}))) ∧
      (∀ X Y : Set PUnit.{1}, X ∈ ({Set.univ, ∅} : Set (Set PUnit.{1})) →
        Y ∈ ({Set.univ, ∅} : Set (Set PUnit.{1})) →
          X ∩ Y ∈ ({Set.univ, ∅} : Set (Set PUnit.{1}))) :=
    ⟨fun X Y _ ↦ ⟨set_punit_mem_univ_empty X, set_punit_mem_univ_empty Y⟩,
      fun X Y _ _ ↦ set_punit_mem_univ_empty (X ∩ Y)⟩
  refine ⟨fun _ X Y Z ↦ ?_, fun _ X Y Z ↦ ?_⟩
  · cases x <;> dsimp only [singleRegNbhdFrame, singleRegNbhd] <;> try split_ifs
    all_goals
      first
      | exact hEmpty.1 X Y
      | exact hUniv.1 X Y
      | exact hBoth.1 X Y
  · cases x <;> dsimp only [singleRegNbhdFrame, singleRegNbhd] <;> try split_ifs
    all_goals
      first
      | exact hEmpty.2 X Y
      | exact hUniv.2 X Y
      | exact hBoth.2 X Y

/-- The logic of `singleRegNbhdFrame x` equals `regularPCLogic x`. -/
theorem logic_singleRegNbhdFrame (x : RegularPCIndex) :
    (singleRegNbhdFrame x).logic = regularPCLogic x := by
  have hPC := (isRegular_and_isPostComplete_regularPCLogic x).2
  have hFReg := (singleRegNbhdFrame x).isRegular_logic (isRegular_singleRegNbhdFrame x)
  symm
  refine hPC.eq_of_isConsistentLogic hFReg.isCondLogic
    (singleRegNbhdFrame x).isConsistentLogic_logic ?_
  refine regJoin_minimal hFReg (logicCR_subset hFReg) ?_
  rintro _ ⟨φ, ψ, rfl⟩
  rw [CondNeighborhoodFrame.mem_logic_iff, CondNeighborhoodFrame.validates_iff]
  intro M
  rw [CondNeighborhoodModel.validates_iff]
  intro w
  rw [regularAxiom_def, CondNeighborhoodModel.satisfies_iff,
    CondNeighborhoodModel.satisfies_boxright, satisfies_regularRHS_nbhd]
  have hall : ∀ u : (singleRegNbhdFrame x).World, u = w := fun u ↦ by
    rcases u with ⟨⟩; rcases w with ⟨⟩; rfl
  have hts_true {θ : Fm} (hθ : M.satisfies w θ) : M.truthSet θ = Set.univ :=
    Set.eq_univ_of_forall fun u ↦ CondNeighborhoodModel.mem_truthSet_iff.mpr (hall u ▸ hθ)
  have hts_false {θ : Fm} (hθ : ¬ M.satisfies w θ) : M.truthSet θ = ∅ :=
    Set.eq_empty_of_forall_notMem fun u hu ↦
      hθ (hall u ▸ CondNeighborhoodModel.mem_truthSet_iff.mp hu)
  by_cases hφ : M.satisfies w φ <;> by_cases hψ : M.satisfies w ψ
  · rw [hts_true hφ, hts_true hψ]; simp only [hφ, hψ]
    clear hts_true hts_false hφ hψ M hall; rcases w with ⟨⟩
    change (Set.univ : Set PUnit.{1}) ∈ singleRegNbhd x (Set.univ : Set PUnit.{1}) ↔ _
    cases x <;> simp [singleRegNbhd]
  · rw [hts_true hφ, hts_false hψ]; simp only [hφ, hψ]
    clear hts_true hts_false hφ hψ M hall; rcases w with ⟨⟩
    change (∅ : Set PUnit.{1}) ∈ singleRegNbhd x (Set.univ : Set PUnit.{1}) ↔ _
    cases x <;> simp [singleRegNbhd]
  · rw [hts_false hφ, hts_true hψ]; simp only [hφ, hψ]
    clear hts_true hts_false hφ hψ M hall; rcases w with ⟨⟩
    change (Set.univ : Set PUnit.{1}) ∈ singleRegNbhd x (∅ : Set PUnit.{1}) ↔ _
    cases x <;> simp [singleRegNbhd]
  · rw [hts_false hφ, hts_false hψ]; simp only [hφ, hψ]
    clear hts_true hts_false hφ hψ M hall; rcases w with ⟨⟩
    change (∅ : Set PUnit.{1}) ∈ singleRegNbhd x (∅ : Set PUnit.{1}) ↔ _
    cases x <;> simp [singleRegNbhd]

private noncomputable def singlePropSelect (x : RegularPCIndex)
    (X : Set PUnit.{1}) : Set PUnit.{1} := by
  classical
  exact match x with
    | .top => ∅
    | .disj => if PUnit.unit ∈ X then ∅ else Set.univ
    | .imp => if PUnit.unit ∈ X then Set.univ else ∅
    | .con => Set.univ
    | _ => ∅

/-- Single-point proposition selection frame on `PUnit` characterizing the four Post complete
normal conditional logics. -/
noncomputable def singlePropFrame (x : RegularPCIndex) : PropSelectionFrame.{0} where
  World := PUnit.{1}
  nonempty_world := ⟨PUnit.unit⟩
  select _ X := singlePropSelect x X

/-- For each of the four normal indices, `(singlePropFrame x).logic = regularPCLogic x`. -/
theorem logic_singlePropFrame {x : RegularPCIndex} (hx : x.IsNormalIndex) :
    (singlePropFrame x).logic = regularPCLogic x := by
  have hPC := (isRegular_and_isPostComplete_regularPCLogic x).2
  have hFNorm := (singlePropFrame x).isNormal_logic
  symm
  refine hPC.eq_of_isConsistentLogic hFNorm.isCondLogic
    (singlePropFrame x).isConsistentLogic_logic ?_
  refine regJoin_minimal hFNorm.isRegular (logicCR_subset hFNorm.isRegular) ?_
  rintro _ ⟨φ, ψ, rfl⟩
  rw [PropSelectionFrame.mem_logic_iff, PropSelectionFrame.validates_iff]
  intro M
  rw [PropSelectionModel.validates_iff]
  intro w
  rw [regularAxiom_def, PropSelectionModel.satisfies_iff,
    PropSelectionModel.satisfies_boxright, satisfies_regularRHS_prop]
  have hall : ∀ u : (singlePropFrame x).World, u = w := fun u ↦ by
    rcases u with ⟨⟩; rcases w with ⟨⟩; rfl
  have hts_true {θ : Fm} (hθ : M.satisfies w θ) : M.truthSet θ = Set.univ :=
    Set.eq_univ_of_forall fun u ↦ PropSelectionModel.mem_truthSet_iff.mpr (hall u ▸ hθ)
  have hts_false {θ : Fm} (hθ : ¬ M.satisfies w θ) : M.truthSet θ = ∅ :=
    Set.eq_empty_of_forall_notMem fun u hu ↦
      hθ (hall u ▸ PropSelectionModel.mem_truthSet_iff.mp hu)
  by_cases hφ : M.satisfies w φ <;> by_cases hψ : M.satisfies w ψ
  · rw [hts_true hφ, hts_true hψ]; simp only [hφ, hψ]
    clear hts_true hts_false hφ hψ M hall; rcases w with ⟨⟩
    change singlePropSelect x (Set.univ : Set PUnit.{1}) ⊆ (Set.univ : Set PUnit.{1}) ↔ _
    rcases hx with rfl | rfl | rfl | rfl <;> simp [singlePropSelect]
  · rw [hts_true hφ, hts_false hψ]; simp only [hφ, hψ]
    clear hts_true hts_false hφ hψ M hall; rcases w with ⟨⟩
    change singlePropSelect x (Set.univ : Set PUnit.{1}) ⊆ (∅ : Set PUnit.{1}) ↔ _
    rcases hx with rfl | rfl | rfl | rfl <;> simp [singlePropSelect]
  · rw [hts_false hφ, hts_true hψ]; simp only [hφ, hψ]
    clear hts_true hts_false hφ hψ M hall; rcases w with ⟨⟩
    change singlePropSelect x (∅ : Set PUnit.{1}) ⊆ (Set.univ : Set PUnit.{1}) ↔ _
    rcases hx with rfl | rfl | rfl | rfl <;> simp [singlePropSelect]
  · rw [hts_false hφ, hts_false hψ]; simp only [hφ, hψ]
    clear hts_true hts_false hφ hψ M hall; rcases w with ⟨⟩
    change singlePropSelect x (∅ : Set PUnit.{1}) ⊆ (∅ : Set PUnit.{1}) ↔ _
    rcases hx with rfl | rfl | rfl | rfl <;> simp [singlePropSelect]

/-- Repaired neighborhood frame corollary: any regular conditional logic `L` admitting a
consistent `regJoin L (regularSet x)` has a regular neighborhood frame validating `L`. -/
theorem exists_regular_neighborhoodFrame_of_exists_consistent_regJoin {L : Set Fm}
    (hL : IsRegular L)
    (hExt : ∃ x : RegularPCIndex, IsConsistentLogic (regJoin L (regularSet x))) :
    ∃ F : CondNeighborhoodFrame.{0}, F.IsRegular ∧ L ⊆ F.logic := by
  obtain ⟨x, hSub⟩ := subset_regularPCLogic_of_exists_consistent_regJoin hL hExt
  exact ⟨singleRegNbhdFrame x, isRegular_singleRegNbhdFrame x,
    (logic_singleRegNbhdFrame x).symm ▸ hSub⟩

/-- Repaired proposition selection frame corollary: any normal conditional logic `L` admitting a
consistent `regJoin L (regularSet x)` has a proposition selection frame validating `L`. -/
theorem exists_propSelectionFrame_of_exists_consistent_regJoin {L : Set Fm} (hL : IsNormal L)
    (hExt : ∃ x : RegularPCIndex, IsConsistentLogic (regJoin L (regularSet x))) :
    ∃ F : PropSelectionFrame.{0}, L ⊆ F.logic := by
  obtain ⟨x, hx, hSub⟩ := subset_normal_regularPCLogic_of_exists_consistent_regJoin hL hExt
  exact ⟨singlePropFrame x, (logic_singlePropFrame hx).symm ▸ hSub⟩

end Papers.arxiv_2607_21320
