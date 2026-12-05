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

public import PaperLib.Logic.NeighborhoodModal.Syntax
public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2607_21320.Semantics
import Mathlib.Order.WellFounded
import Mathlib.Order.Zorn

/-!
# Seminormal Frame Incompleteness and Neighborhood/Selection Frame Counterexamples

This module formalizes Appendix A.1 (`\label{Subsection:An incompleteness theorem in seminormal
conditional logic}`, `main.tex` lines 820–958) of Giuliano Rosella and Yale Weiss, *Post
Completeness in Conditional Logic* (`arXiv:2607.21320v1`), adapting Thomason's bimodal tense
incompleteness construction to seminormal conditional logic, together with the regular and normal
conditional logic counterexample `logicCKThom` (`main.tex` lines 532–587).

## Source correspondence

* Tense conditional axiom schemas (`main.tex` lines 825–856, 893–898):
  `\label{Axiom:T1}` (`axiomT1`), `\label{Axiom:T2}` (`axiomT2`),
  `\label{Axiom:linear}` (`axiomLIN`), `\label{Axiom:Seriality}` (`axiomCD`),
  `\label{Axiom:LOB}` (`axiomLOB`), `\label{Axiom:McK}` (`axiomMcK`), the seminormal logics
  `logicCt` (`Ct`) and `logicCtMcK` (`Ct ⊞ McK`), and `□_⊥ φ → □_⊥ □_⊥ φ ∈ logicCt`
  (`box_bot_four_mem_logicCt`).
* Tense formula selection frames (`main.tex` lines 858–890): `FormulaSelectionFrame.ltTop`,
  `FormulaSelectionFrame.ltBot`, `\label{Prop:T1}` (`FormulaSelectionFrame.PropTf`),
  `\label{Prop:C4}` (`FormulaSelectionFrame.Prop4f`), `\label{Prop:linear}`
  (`FormulaSelectionFrame.PropLINf`), `\label{Prop:Seriality}` (`FormulaSelectionFrame.PropCDf`),
  `\label{Prop:LOB}` (`FormulaSelectionFrame.PropLOBf`), and `FormulaSelectionFrame.IsTenseFrame`.
* `\label{Lemma:CtCorrespondence}` (`main.tex` lines 900–906): `isTenseFrame_of_logicCt_subset`.
* Cofinal splitting and `\label{Lemma:NoMcK}` (`main.tex` lines 908–918): `IsCofinal`,
  `exists_cofinal_compl_cofinal`, and `not_validates_axiomMcK_of_isTenseFrame`.
* `\label{Theorem:NoFramesforCt}` (`main.tex` lines 920–926):
  `not_logicCtMcK_subset_formulaSelectionFrame_logic`.
* Bimodal language `FmThom`, `logicThom`, finite-cofinite model on `(ℕ, <)`, translation
  `thomTrans` (`μ`), and `\label{Lemma:CtMcKinseyConsistent}` (`main.tex` lines 928–947):
  `FmThom`, `thomAxiomSet`, `logicThom`, `isNormalLogic_logicThom`, `not_bot_mem_logicThom`,
  `thomTrans`, `thomTrans_mem_logicThom_of_mem_logicCtMcK`, and `isConsistentLogic_logicCtMcK`.
* Appendix A.1 Corollary (`main.tex` lines 949–957): `IsFormulaFrameIncomplete` and
  `isFormulaFrameIncomplete_logicCtMcK`.

## Axioms and errata

All statements and proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

Source discrepancies: The unamended statements of `\label{Corollary:RegularFrames}` and
`\label{Corollary:NormalFrames}` (`main.tex` lines 532–587) assert that every consistent regular
conditional logic has a neighborhood frame and every consistent normal conditional logic has a
proposition selection frame; their proofs deduce `L ⊆ L(F)` from `L ∩ Fm^⊥ ⊆ L(F)` for a
one-world frame `F`, which holds on the variable-free fragment `Fm^⊥` (`main.tex` lines 536–586)
but does not lift to open formulas. The final section constructs `logicCKThom := CK ⊕ {T1, T2,
LIN, CD, LÖB, McK}` and proves that it is a consistent normal (hence regular) conditional logic
admitting neither any neighborhood frame nor any proposition selection frame
(`not_logicCKThom_subset_neighborhoodFrame_logic`,
`not_logicCKThom_subset_propSelectionFrame_logic`,
`exists_consistent_regular_no_neighborhoodFrame`,
`exists_consistent_normal_no_propSelectionFrame`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2607_21320

universe u

/-! ### 1. Tense conditional schemas, `Ct`, and `Ct ⊞ McK` -/

/-- Tense interaction schema `T1`: `φ → □_⊤ ◇_⊥ φ`. -/
def axiomT1 (φ : Fm) : Fm := φ.imp (CondFormula.top.box (CondFormula.bot.dia φ))
theorem axiomT1_def (φ : Fm) :
    axiomT1 φ = φ.imp (CondFormula.top.box (CondFormula.bot.dia φ)) := by rfl
@[simp] theorem subst_axiomT1 (σ : PropVar → Fm) (φ : Fm) :
    (axiomT1 φ).subst σ = axiomT1 (φ.subst σ) := by simp [axiomT1_def]
/-- Tense interaction schema `T2`: `φ → □_⊥ ◇_⊤ φ`. -/
def axiomT2 (φ : Fm) : Fm := φ.imp (CondFormula.bot.box (CondFormula.top.dia φ))
theorem axiomT2_def (φ : Fm) :
    axiomT2 φ = φ.imp (CondFormula.bot.box (CondFormula.top.dia φ)) := by rfl
@[simp] theorem subst_axiomT2 (σ : PropVar → Fm) (φ : Fm) :
    (axiomT2 φ).subst σ = axiomT2 (φ.subst σ) := by simp [axiomT2_def]
/-- Forward linearity schema `LIN`:
`(◇_⊤ φ ∧ ◇_⊤ ψ) → (◇_⊤ (φ ∧ ψ) ∨ ◇_⊤ (φ ∧ ◇_⊤ ψ) ∨ ◇_⊤ (ψ ∧ ◇_⊤ φ))`. -/
def axiomLIN (φ ψ : Fm) : Fm :=
  ((CondFormula.top.dia φ).and (CondFormula.top.dia ψ)).imp
    (((CondFormula.top.dia (φ.and ψ)).or
      (CondFormula.top.dia (φ.and (CondFormula.top.dia ψ)))).or
      (CondFormula.top.dia (ψ.and (CondFormula.top.dia φ))))
theorem axiomLIN_def (φ ψ : Fm) :
    axiomLIN φ ψ =
      ((CondFormula.top.dia φ).and (CondFormula.top.dia ψ)).imp
        (((CondFormula.top.dia (φ.and ψ)).or
          (CondFormula.top.dia (φ.and (CondFormula.top.dia ψ)))).or
          (CondFormula.top.dia (ψ.and (CondFormula.top.dia φ)))) := by rfl
@[simp] theorem subst_axiomLIN (σ : PropVar → Fm) (φ ψ : Fm) :
    (axiomLIN φ ψ).subst σ = axiomLIN (φ.subst σ) (ψ.subst σ) := by simp [axiomLIN_def]
/-- Forward seriality schema `CD`: `□_⊤ φ → ◇_⊤ φ`. -/
def axiomCD (φ : Fm) : Fm := (CondFormula.top.box φ).imp (CondFormula.top.dia φ)
theorem axiomCD_def (φ : Fm) :
    axiomCD φ = (CondFormula.top.box φ).imp (CondFormula.top.dia φ) := by rfl
@[simp] theorem subst_axiomCD (σ : PropVar → Fm) (φ : Fm) :
    (axiomCD φ).subst σ = axiomCD (φ.subst σ) := by simp [axiomCD_def]
/-- Backward Löb schema `LÖB`: `□_⊥ (□_⊥ φ → φ) → □_⊥ φ`. -/
def axiomLOB (φ : Fm) : Fm :=
  (CondFormula.bot.box ((CondFormula.bot.box φ).imp φ)).imp (CondFormula.bot.box φ)
theorem axiomLOB_def (φ : Fm) :
    axiomLOB φ =
      (CondFormula.bot.box ((CondFormula.bot.box φ).imp φ)).imp (CondFormula.bot.box φ) := by rfl
@[simp] theorem subst_axiomLOB (σ : PropVar → Fm) (φ : Fm) :
    (axiomLOB φ).subst σ = axiomLOB (φ.subst σ) := by simp [axiomLOB_def]
/-- Forward McKinsey schema `McK`: `□_⊤ ◇_⊤ φ → ◇_⊤ □_⊤ φ`. -/
def axiomMcK (φ : Fm) : Fm :=
  (CondFormula.top.box (CondFormula.top.dia φ)).imp (CondFormula.top.dia (CondFormula.top.box φ))
theorem axiomMcK_def (φ : Fm) :
    axiomMcK φ =
      (CondFormula.top.box (CondFormula.top.dia φ)).imp
        (CondFormula.top.dia (CondFormula.top.box φ)) := by rfl
@[simp] theorem subst_axiomMcK (σ : PropVar → Fm) (φ : Fm) :
    (axiomMcK φ).subst σ = axiomMcK (φ.subst σ) := by simp [axiomMcK_def]

/-- Set of all instances of the five tense conditional schemas `T1`, `T2`, `LIN`, `CD`, `LÖB`. -/
def ctAxiomSet : Set Fm :=
  {θ : Fm | (∃ φ, θ = axiomT1 φ) ∨ (∃ φ, θ = axiomT2 φ) ∨
    (∃ φ ψ, θ = axiomLIN φ ψ) ∨ (∃ φ, θ = axiomCD φ) ∨ (∃ φ, θ = axiomLOB φ)}
theorem ctAxiomSet_def :
    ctAxiomSet =
      {θ : Fm | (∃ φ, θ = axiomT1 φ) ∨ (∃ φ, θ = axiomT2 φ) ∨
        (∃ φ ψ, θ = axiomLIN φ ψ) ∨ (∃ φ, θ = axiomCD φ) ∨ (∃ φ, θ = axiomLOB φ)} := by rfl
@[simp] theorem mem_ctAxiomSet_iff {θ : Fm} :
    θ ∈ ctAxiomSet ↔
      (∃ φ, θ = axiomT1 φ) ∨ (∃ φ, θ = axiomT2 φ) ∨
        (∃ φ ψ, θ = axiomLIN φ ψ) ∨ (∃ φ, θ = axiomCD φ) ∨ (∃ φ, θ = axiomLOB φ) := by rfl

theorem axiomT1_mem_ctAxiomSet (φ : Fm) : axiomT1 φ ∈ ctAxiomSet := Or.inl ⟨φ, rfl⟩
theorem axiomT2_mem_ctAxiomSet (φ : Fm) : axiomT2 φ ∈ ctAxiomSet := Or.inr (Or.inl ⟨φ, rfl⟩)
theorem axiomLIN_mem_ctAxiomSet (φ ψ : Fm) : axiomLIN φ ψ ∈ ctAxiomSet :=
  Or.inr (Or.inr (Or.inl ⟨φ, ψ, rfl⟩))
theorem axiomCD_mem_ctAxiomSet (φ : Fm) : axiomCD φ ∈ ctAxiomSet :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨φ, rfl⟩)))
theorem axiomLOB_mem_ctAxiomSet (φ : Fm) : axiomLOB φ ∈ ctAxiomSet :=
  Or.inr (Or.inr (Or.inr (Or.inr ⟨φ, rfl⟩)))

/-- Smallest seminormal conditional logic `Ct = Ck ⊞ {T1, T2, LIN, CD, LÖB}`. -/
def logicCt : Set Fm := semiregJoin logicCk ctAxiomSet
theorem logicCt_def : logicCt = semiregJoin logicCk ctAxiomSet := by rfl

/-- `logicCt` is a seminormal conditional logic. -/
theorem isSeminormal_logicCt : IsSeminormal logicCt :=
  isSeminormal_semiregJoin isSeminormal_logicCk ctAxiomSet
theorem isSemiregular_logicCt : IsSemiregular logicCt := isSeminormal_logicCt.isSemiregular
theorem isCondLogic_logicCt : IsCondLogic logicCt := isSeminormal_logicCt.isCondLogic
theorem logicCk_subset_logicCt : logicCk ⊆ logicCt := subset_semiregJoin_left logicCk ctAxiomSet
theorem ctAxiomSet_subset_logicCt : ctAxiomSet ⊆ logicCt := subset_semiregJoin_right _ _
theorem axiomT1_mem_logicCt (φ : Fm) : axiomT1 φ ∈ logicCt :=
  ctAxiomSet_subset_logicCt (axiomT1_mem_ctAxiomSet φ)
theorem axiomT2_mem_logicCt (φ : Fm) : axiomT2 φ ∈ logicCt :=
  ctAxiomSet_subset_logicCt (axiomT2_mem_ctAxiomSet φ)
theorem axiomLIN_mem_logicCt (φ ψ : Fm) : axiomLIN φ ψ ∈ logicCt :=
  ctAxiomSet_subset_logicCt (axiomLIN_mem_ctAxiomSet φ ψ)
theorem axiomCD_mem_logicCt (φ : Fm) : axiomCD φ ∈ logicCt :=
  ctAxiomSet_subset_logicCt (axiomCD_mem_ctAxiomSet φ)
theorem axiomLOB_mem_logicCt (φ : Fm) : axiomLOB φ ∈ logicCt :=
  ctAxiomSet_subset_logicCt (axiomLOB_mem_ctAxiomSet φ)

/-- Set of all instances of the forward McKinsey schema `McK`. -/
def mckAxiomSet : Set Fm := {θ : Fm | ∃ φ, θ = axiomMcK φ}
theorem mckAxiomSet_def : mckAxiomSet = {θ : Fm | ∃ φ, θ = axiomMcK φ} := by rfl
@[simp] theorem mem_mckAxiomSet_iff {θ : Fm} : θ ∈ mckAxiomSet ↔ ∃ φ, θ = axiomMcK φ := by rfl
theorem axiomMcK_mem_mckAxiomSet (φ : Fm) : axiomMcK φ ∈ mckAxiomSet := ⟨φ, rfl⟩

/-- The seminormal conditional logic `Ct ⊞ McK`. -/
def logicCtMcK : Set Fm := semiregJoin logicCt mckAxiomSet
theorem logicCtMcK_def : logicCtMcK = semiregJoin logicCt mckAxiomSet := by rfl

/-- `logicCtMcK` is a seminormal conditional logic. -/
theorem isSeminormal_logicCtMcK : IsSeminormal logicCtMcK :=
  isSeminormal_semiregJoin isSeminormal_logicCt mckAxiomSet
theorem isSemiregular_logicCtMcK : IsSemiregular logicCtMcK := isSeminormal_logicCtMcK.isSemiregular
theorem isCondLogic_logicCtMcK : IsCondLogic logicCtMcK := isSeminormal_logicCtMcK.isCondLogic
theorem logicCt_subset_logicCtMcK : logicCt ⊆ logicCtMcK := subset_semiregJoin_left _ _
theorem mckAxiomSet_subset_logicCtMcK : mckAxiomSet ⊆ logicCtMcK := subset_semiregJoin_right _ _
theorem axiomMcK_mem_logicCtMcK (φ : Fm) : axiomMcK φ ∈ logicCtMcK :=
  mckAxiomSet_subset_logicCtMcK (axiomMcK_mem_mckAxiomSet φ)

/-- Explicit generator presentation of `logicCtMcK` as a semiregular closure. -/
theorem logicCtMcK_eq_semiregClosure :
    logicCtMcK =
      semiregClosure ({φ : Fm | ∃ α, φ = axiomCN α} ∪ ctAxiomSet ∪ mckAxiomSet) := by
  let S : Set Fm := {φ : Fm | ∃ α, φ = axiomCN α} ∪ ctAxiomSet ∪ mckAxiomSet
  apply Set.Subset.antisymm
  · have hSemi : IsSeminormal (semiregClosure S) :=
      isSeminormal_iff.mpr ⟨isSemiregular_semiregClosure S,
        fun α ↦ subset_semiregClosure S (Or.inl (Or.inl ⟨α, rfl⟩))⟩
    have hCt : logicCt ⊆ semiregClosure S :=
      semiregJoin_minimal (isSemiregular_semiregClosure S) (logicCk_subset hSemi)
        (fun _ h ↦ subset_semiregClosure S (Or.inl (Or.inr h)))
    exact semiregJoin_minimal (isSemiregular_semiregClosure S) hCt
      (fun _ h ↦ subset_semiregClosure S (Or.inr h))
  · refine semiregClosure_minimal isSemiregular_logicCtMcK ?_
    rintro θ ((⟨α, rfl⟩ | hct) | hmck)
    · exact isSeminormal_logicCtMcK.cn α
    · exact logicCt_subset_logicCtMcK (ctAxiomSet_subset_logicCt hct)
    · exact mckAxiomSet_subset_logicCtMcK hmck

/-- Transitivity `□_⊥ φ → □_⊥ □_⊥ φ` is derivable in `logicCt` from `LÖB` via `φ ∧ □_⊥ φ`. -/
theorem box_bot_four_mem_logicCt (φ : Fm) :
    (CondFormula.bot.box φ).imp (CondFormula.bot.box (CondFormula.bot.box φ)) ∈ logicCt := by
  let ψ : Fm := φ.and (CondFormula.bot.box φ)
  have hcm : axiomCM .bot φ (CondFormula.bot.box φ) ∈ logicCt :=
    isSemiregular_logicCt.cm .bot φ (CondFormula.bot.box φ)
  have h₁ : φ.imp ((CondFormula.bot.box ψ).imp ψ) ∈ logicCt := by
    refine isCondLogic_logicCt.mem_of_tautology_imp₁
      (CondFormula.isTautology_iff.mpr fun v c ↦ ?_) hcm
    rw [axiomCM_def]; simp only [ψ, CondFormula.box_def, CondFormula.boolEval_imp,
      CondFormula.boolEval_and, CondFormula.boolEval_boxright]
    cases φ.boolEval v c <;> cases c .bot (φ.and (CondFormula.bot.boxright φ)) <;>
      cases c .bot φ <;> cases c .bot (CondFormula.bot.boxright φ) <;> rfl
  have h₂ : (CondFormula.bot.box φ).imp (CondFormula.bot.box ((CondFormula.bot.box ψ).imp ψ)) ∈
      logicCt := by
    rw [CondFormula.box_def, CondFormula.box_def]
    exact isSemiregular_logicCt.boxright_imp_of_imp h₁
  have h₄ :
      (CondFormula.bot.box ψ).imp (CondFormula.bot.box (CondFormula.bot.box φ)) ∈ logicCt := by
    refine isCondLogic_logicCt.mem_of_tautology_imp₁
      (CondFormula.isTautology_iff.mpr fun v c ↦ ?_) hcm
    rw [axiomCM_def]; simp only [ψ, CondFormula.box_def, CondFormula.boolEval_imp,
      CondFormula.boolEval_and, CondFormula.boolEval_boxright]
    cases c .bot (φ.and (CondFormula.bot.boxright φ)) <;>
      cases c .bot φ <;> cases c .bot (CondFormula.bot.boxright φ) <;> rfl
  exact isCondLogic_logicCt.imp_trans h₂
    (isCondLogic_logicCt.imp_trans (axiomLOB_mem_logicCt ψ) h₄)

/-! ### 2. Tense formula selection frames and `Ct` correspondence -/

namespace FormulaSelectionFrame

/-- Forward accessibility relation `x <_⊤ y` (`y ∈ f(x, ⊤)`) on a formula selection frame. -/
def ltTop (F : FormulaSelectionFrame.{u}) (x y : F.World) : Prop := y ∈ F.select x .top
theorem ltTop_def (F : FormulaSelectionFrame.{u}) (x y : F.World) :
    F.ltTop x y = (y ∈ F.select x .top) := by rfl
theorem ltTop_iff {F : FormulaSelectionFrame.{u}} {x y : F.World} :
    F.ltTop x y ↔ y ∈ F.select x .top := by rfl
/-- Backward accessibility relation `x <_⊥ y` (`y ∈ f(x, ⊥)`) on a formula selection frame. -/
def ltBot (F : FormulaSelectionFrame.{u}) (x y : F.World) : Prop := y ∈ F.select x .bot
theorem ltBot_def (F : FormulaSelectionFrame.{u}) (x y : F.World) :
    F.ltBot x y = (y ∈ F.select x .bot) := by rfl
theorem ltBot_iff {F : FormulaSelectionFrame.{u}} {x y : F.World} :
    F.ltBot x y ↔ y ∈ F.select x .bot := by rfl
/-- Frame condition `Tf`: `x <_⊤ y` iff `y <_⊥ x`. -/
def PropTf (F : FormulaSelectionFrame.{u}) : Prop := ∀ x y : F.World, F.ltTop x y ↔ F.ltBot y x
theorem propTf_def (F : FormulaSelectionFrame.{u}) :
    F.PropTf = ∀ x y : F.World, F.ltTop x y ↔ F.ltBot y x := by rfl
@[simp] theorem propTf_iff {F : FormulaSelectionFrame.{u}} :
    F.PropTf ↔ ∀ x y : F.World, F.ltTop x y ↔ F.ltBot y x := by rfl
/-- Frame condition `4f`: transitivity of `<_⊤`. -/
def Prop4f (F : FormulaSelectionFrame.{u}) : Prop :=
  ∀ x y z : F.World, F.ltTop x y → F.ltTop y z → F.ltTop x z
theorem prop4f_def (F : FormulaSelectionFrame.{u}) :
    F.Prop4f = ∀ x y z : F.World, F.ltTop x y → F.ltTop y z → F.ltTop x z := by rfl
@[simp] theorem prop4f_iff {F : FormulaSelectionFrame.{u}} :
    F.Prop4f ↔ ∀ x y z : F.World, F.ltTop x y → F.ltTop y z → F.ltTop x z := by rfl
/-- Frame condition `LINf`: forward linearity of `<_⊤`. -/
def PropLINf (F : FormulaSelectionFrame.{u}) : Prop :=
  ∀ x y z : F.World, F.ltTop x y → F.ltTop x z → F.ltTop y z ∨ F.ltTop z y ∨ y = z
theorem propLINf_def (F : FormulaSelectionFrame.{u}) :
    F.PropLINf =
      ∀ x y z : F.World, F.ltTop x y → F.ltTop x z → F.ltTop y z ∨ F.ltTop z y ∨ y = z := by rfl
@[simp] theorem propLINf_iff {F : FormulaSelectionFrame.{u}} :
    F.PropLINf ↔
      ∀ x y z : F.World, F.ltTop x y → F.ltTop x z → F.ltTop y z ∨ F.ltTop z y ∨ y = z := by rfl
/-- Frame condition `CDf`: seriality of `<_⊤`. -/
def PropCDf (F : FormulaSelectionFrame.{u}) : Prop := ∀ w : F.World, ∃ u : F.World, F.ltTop w u
theorem propCDf_def (F : FormulaSelectionFrame.{u}) :
    F.PropCDf = ∀ w : F.World, ∃ u : F.World, F.ltTop w u := by rfl
@[simp] theorem propCDf_iff {F : FormulaSelectionFrame.{u}} :
    F.PropCDf ↔ ∀ w : F.World, ∃ u : F.World, F.ltTop w u := by rfl
/-- Frame condition `LÖBf`: converse well-foundedness of `<_⊥`. -/
def PropLOBf (F : FormulaSelectionFrame.{u}) : Prop :=
  ∀ S : Set F.World, S.Nonempty → ∃ w ∈ S, ∀ u ∈ S, ¬ F.ltBot w u
theorem propLOBf_def (F : FormulaSelectionFrame.{u}) :
    F.PropLOBf = ∀ S : Set F.World, S.Nonempty → ∃ w ∈ S, ∀ u ∈ S, ¬ F.ltBot w u := by rfl
@[simp] theorem propLOBf_iff {F : FormulaSelectionFrame.{u}} :
    F.PropLOBf ↔ ∀ S : Set F.World, S.Nonempty → ∃ w ∈ S, ∀ u ∈ S, ¬ F.ltBot w u := by rfl
/-- A tense frame is a formula selection frame satisfying `Tf`, `4f`, `LINf`, `CDf`, and `LÖBf`. -/
def IsTenseFrame (F : FormulaSelectionFrame.{u}) : Prop :=
  F.PropTf ∧ F.Prop4f ∧ F.PropLINf ∧ F.PropCDf ∧ F.PropLOBf
theorem isTenseFrame_def (F : FormulaSelectionFrame.{u}) :
    F.IsTenseFrame = (F.PropTf ∧ F.Prop4f ∧ F.PropLINf ∧ F.PropCDf ∧ F.PropLOBf) := by rfl
@[simp] theorem isTenseFrame_iff {F : FormulaSelectionFrame.{u}} :
    F.IsTenseFrame ↔ F.PropTf ∧ F.Prop4f ∧ F.PropLINf ∧ F.PropCDf ∧ F.PropLOBf := by rfl

end FormulaSelectionFrame

private theorem selValidates_at {F : FormulaSelectionFrame.{u}} {φ : Fm}
    (h : F.Validates φ) (M : FormulaSelectionModel F) (w : F.World) : M.satisfies w φ :=
  FormulaSelectionModel.validates_iff.mp (FormulaSelectionFrame.validates_iff.mp h M) w

/-- Any formula selection frame validating `T1` and `T2` on a propositional variable satisfies
`Tf`. -/
theorem FormulaSelectionFrame.propTf_of_validates_axiomT1_axiomT2 {F : FormulaSelectionFrame.{u}}
    (hT1 : F.Validates (axiomT1 (.var 0))) (hT2 : F.Validates (axiomT2 (.var 0))) : F.PropTf := by
  intro x y; constructor
  · intro hxy
    have hsat := selValidates_at hT1 ⟨fun _ ↦ {x}⟩ x
    rw [axiomT1_def] at hsat
    simp only [FormulaSelectionModel.satisfies_imp, FormulaSelectionModel.satisfies_var,
      FormulaSelectionModel.satisfies_box, FormulaSelectionModel.truthSet_dia,
      Set.mem_singleton_iff, true_implies] at hsat
    obtain ⟨_, hu, rfl⟩ := hsat (F.ltTop_iff.mp hxy)
    exact F.ltBot_iff.mpr hu
  · intro hyx
    have hsat := selValidates_at hT2 ⟨fun _ ↦ {y}⟩ y
    rw [axiomT2_def] at hsat
    simp only [FormulaSelectionModel.satisfies_imp, FormulaSelectionModel.satisfies_var,
      FormulaSelectionModel.satisfies_box, FormulaSelectionModel.truthSet_dia,
      Set.mem_singleton_iff, true_implies] at hsat
    obtain ⟨_, hu, rfl⟩ := hsat (F.ltBot_iff.mp hyx)
    exact F.ltTop_iff.mpr hu

/-- Any formula selection frame validating `LIN` on distinct variables satisfies `LINf`. -/
theorem FormulaSelectionFrame.propLINf_of_validates_axiomLIN {F : FormulaSelectionFrame.{u}}
    (hLIN : F.Validates (axiomLIN (.var 0) (.var 1))) : F.PropLINf := by
  intro x y z hxy hxz
  have hsat := selValidates_at hLIN ⟨fun p ↦ if p = 0 then {y} else {z}⟩ x
  rw [axiomLIN_def] at hsat
  simp only [FormulaSelectionModel.satisfies_imp, FormulaSelectionModel.satisfies_and,
    FormulaSelectionModel.satisfies_or, FormulaSelectionModel.satisfies_dia,
    FormulaSelectionModel.satisfies_var] at hsat
  rcases hsat ⟨⟨y, F.ltTop_iff.mp hxy, rfl⟩, ⟨z, F.ltTop_iff.mp hxz, rfl⟩⟩ with
    (⟨_, _, rfl, huz⟩ | ⟨_, _, rfl, _, hv, hvz⟩) | ⟨_, _, huz, _, hv, rfl⟩
  · exact Or.inr (Or.inr huz)
  · subst hvz; exact Or.inl (F.ltTop_iff.mpr hv)
  · subst huz; exact Or.inr (Or.inl (F.ltTop_iff.mpr hv))

/-- Any formula selection frame validating `CD` on a propositional variable satisfies `CDf`. -/
theorem FormulaSelectionFrame.propCDf_of_validates_axiomCD {F : FormulaSelectionFrame.{u}}
    (hCD : F.Validates (axiomCD (.var 0))) : F.PropCDf := by
  intro w; by_contra hno; push Not at hno
  have hsat := selValidates_at hCD ⟨fun _ ↦ ∅⟩ w
  rw [axiomCD_def] at hsat
  simp only [FormulaSelectionModel.satisfies_imp, FormulaSelectionModel.satisfies_box,
    FormulaSelectionModel.satisfies_dia, FormulaSelectionModel.truthSet_var,
    FormulaSelectionModel.satisfies_var] at hsat
  obtain ⟨_, _, hmem⟩ := hsat (fun u hu ↦ False.elim (hno u (F.ltTop_iff.mpr hu)))
  exact hmem

/-- Any formula selection frame validating `LÖB` on a propositional variable satisfies `LÖBf`. -/
theorem FormulaSelectionFrame.propLOBf_of_validates_axiomLOB {F : FormulaSelectionFrame.{u}}
    (hLOB : F.Validates (axiomLOB (.var 0))) : F.PropLOBf := by
  intro S ⟨w₀, hw₀⟩; by_contra hno; push Not at hno
  let M : FormulaSelectionModel F := ⟨fun _ ↦ Sᶜ⟩
  have hstep : ∀ w : F.World, M.satisfies w ((CondFormula.bot.box (.var 0)).imp (.var 0)) := by
    intro w
    simp only [FormulaSelectionModel.satisfies_imp, FormulaSelectionModel.satisfies_box,
      FormulaSelectionModel.truthSet_var, FormulaSelectionModel.satisfies_var, M]
    intro hsub hwS
    obtain ⟨u, huS, hwu⟩ := hno w hwS
    exact hsub (F.ltBot_iff.mp hwu) huS
  have hsat := selValidates_at hLOB M w₀
  rw [axiomLOB_def] at hsat
  simp only [FormulaSelectionModel.satisfies_imp, FormulaSelectionModel.satisfies_box,
    FormulaSelectionModel.truthSet_var, M] at hsat
  obtain ⟨u, huS, hw₀u⟩ := hno w₀ hw₀
  exact hsat (fun v _ ↦ FormulaSelectionModel.mem_truthSet_iff.mpr (hstep v))
    (F.ltBot_iff.mp hw₀u) huS

/-- On any formula selection frame satisfying `Tf`, validating `LÖB` implies `4f`. -/
theorem FormulaSelectionFrame.prop4f_of_propTf_of_validates_axiomLOB
    {F : FormulaSelectionFrame.{u}}
    (hTf : F.PropTf) (hLOB : F.Validates (axiomLOB (.var 0))) : F.Prop4f := by
  intro x y z hxy hyz
  have hyx : F.ltBot y x := (F.propTf_iff.mp hTf x y).mp hxy
  have hzy : F.ltBot z y := (F.propTf_iff.mp hTf y z).mp hyz
  let V₀ : Set F.World := {u : F.World | F.ltBot z u ∧ ∀ v, F.ltBot u v → F.ltBot z v}
  have hsat := selValidates_at hLOB ⟨fun _ ↦ V₀⟩ z
  rw [axiomLOB_def] at hsat
  simp only [FormulaSelectionModel.satisfies_imp, FormulaSelectionModel.satisfies_box,
    FormulaSelectionModel.truthSet_imp, FormulaSelectionModel.truthSet_box,
    FormulaSelectionModel.truthSet_var] at hsat
  have hpre : F.select z .bot ⊆ {w : F.World | F.select w .bot ⊆ V₀}ᶜ ∪ V₀ := fun u hzu ↦ by
    by_cases hsub : F.select u .bot ⊆ V₀
    · exact Or.inr ⟨F.ltBot_iff.mpr hzu, fun v huv ↦ (hsub (F.ltBot_iff.mp huv)).1⟩
    · exact Or.inl hsub
  exact (F.propTf_iff.mp hTf x z).mpr ((hsat hpre (F.ltBot_iff.mp hzy)).2 x hyx)

/-- Any formula selection frame validating the variable instances of `T1`, `T2`, `LIN`, `CD`, and
`LÖB` is a tense frame. -/
theorem FormulaSelectionFrame.isTenseFrame_of_validates_axioms {F : FormulaSelectionFrame.{u}}
    (hT1 : F.Validates (axiomT1 (.var 0))) (hT2 : F.Validates (axiomT2 (.var 0)))
    (hLIN : F.Validates (axiomLIN (.var 0) (.var 1))) (hCD : F.Validates (axiomCD (.var 0)))
    (hLOB : F.Validates (axiomLOB (.var 0))) : F.IsTenseFrame := by
  have hTf := F.propTf_of_validates_axiomT1_axiomT2 hT1 hT2
  exact ⟨hTf, F.prop4f_of_propTf_of_validates_axiomLOB hTf hLOB,
    F.propLINf_of_validates_axiomLIN hLIN, F.propCDf_of_validates_axiomCD hCD,
    F.propLOBf_of_validates_axiomLOB hLOB⟩

/-- Any formula selection frame whose logic contains `logicCt` is a tense frame. -/
theorem isTenseFrame_of_logicCt_subset {F : FormulaSelectionFrame.{u}}
    (hCt : logicCt ⊆ F.logic) : F.IsTenseFrame :=
  F.isTenseFrame_of_validates_axioms
    (F.mem_logic_iff.mp (hCt (axiomT1_mem_logicCt (.var 0))))
    (F.mem_logic_iff.mp (hCt (axiomT2_mem_logicCt (.var 0))))
    (F.mem_logic_iff.mp (hCt (axiomLIN_mem_logicCt (.var 0) (.var 1))))
    (F.mem_logic_iff.mp (hCt (axiomCD_mem_logicCt (.var 0))))
    (F.mem_logic_iff.mp (hCt (axiomLOB_mem_logicCt (.var 0))))

/-- In any tense frame, the forward relation `<_⊤` is irreflexive. -/
theorem FormulaSelectionFrame.IsTenseFrame.ltTop_irrefl {F : FormulaSelectionFrame.{u}}
    (hT : F.IsTenseFrame) (x : F.World) : ¬ F.ltTop x x := by
  intro hxx
  obtain ⟨w, hw, hno⟩ := (F.propLOBf_iff.mp hT.2.2.2.2) {x} ⟨x, Set.mem_singleton x⟩
  rw [Set.mem_singleton_iff] at hw
  exact hno x (Set.mem_singleton x) (hw ▸ (F.propTf_iff.mp hT.1 x x).mp hxx)

/-! ### 3. Cofinal splitting, failure of `McK` on tense frames, and absence of frames -/

/-- A subset `T` of `S` is cofinal in `(S, r)` if `T ⊆ S` and every element of `S` has an
`r`-successor in `T`. -/
def IsCofinal {α : Type u} (r : α → α → Prop) (S T : Set α) : Prop :=
  T ⊆ S ∧ ∀ s ∈ S, ∃ t ∈ T, r s t
theorem isCofinal_def {α : Type u} (r : α → α → Prop) (S T : Set α) :
    IsCofinal r S T = (T ⊆ S ∧ ∀ s ∈ S, ∃ t ∈ T, r s t) := by rfl
@[simp] theorem isCofinal_iff {α : Type u} {r : α → α → Prop} {S T : Set α} :
    IsCofinal r S T ↔ T ⊆ S ∧ ∀ s ∈ S, ∃ t ∈ T, r s t := Iff.rfl

/-- Every strict linear order `(S, r)` without maximal elements admits `T ⊆ S` such that both `T`
and `S \ T` are cofinal in `S`. -/
theorem exists_cofinal_compl_cofinal {α : Type u} (r : α → α → Prop) (S : Set α)
    (hirrefl : ∀ x ∈ S, ¬ r x x)
    (htrans : ∀ {x y z}, x ∈ S → y ∈ S → z ∈ S → r x y → r y z → r x z)
    (htrich : ∀ {x y}, x ∈ S → y ∈ S → r x y ∨ r y x ∨ x = y)
    (hnomax : ∀ s ∈ S, ∃ t ∈ S, r s t) :
    ∃ T : Set α, T ⊆ S ∧ IsCofinal r S T ∧ IsCofinal r S (S \ T) := by
  classical
  let WFSub := {C : Set α // C ⊆ S ∧ WellFounded (fun a b : C ↦ r a.1 b.1)}
  let InitSeg : WFSub → WFSub → Prop :=
    fun C₁ C₂ ↦ C₁.1 ⊆ C₂.1 ∧ ∀ x ∈ C₁.1, ∀ y ∈ C₂.1, r y x → y ∈ C₁.1
  have hInitTrans : ∀ {A B D : WFSub}, InitSeg A B → InitSeg B D → InitSeg A D :=
    fun ⟨hAB, hsegAB⟩ ⟨hBD, hsegBD⟩ ↦
      ⟨hAB.trans hBD, fun x hx y hy hryx ↦ hsegAB x hx y (hsegBD x (hAB hx) y hy hryx) hryx⟩
  have hChainBounded :
      ∀ c : Set WFSub, IsChain InitSeg c → ∃ ub : WFSub, ∀ A ∈ c, InitSeg A ub := by
    intro c hc
    let U : Set α := ⋃ A ∈ c, A.1
    have hUS : U ⊆ S := fun x hx ↦ by
      rcases Set.mem_iUnion₂.mp hx with ⟨A, _, hxA⟩; exact A.2.1 hxA
    have hAccLift : ∀ (A : WFSub) (hA : A ∈ c) (x : A.1),
        Acc (fun a b : U ↦ r a.1 b.1) ⟨x.1, Set.mem_biUnion hA x.2⟩ := by
      intro A hA x
      induction x using A.2.2.induction with
      | h x ih =>
        refine Acc.intro _ fun z hrzx ↦ ?_
        rcases Set.mem_iUnion₂.mp z.2 with ⟨B, hB, hzB⟩
        have hzA : z.1 ∈ A.1 := by
          rcases eq_or_ne A B with rfl | hne
          · exact hzB
          · exact (hc hA hB hne).elim (fun hAB ↦ hAB.2 x.1 x.2 z.1 hzB hrzx) (fun hBA ↦ hBA.1 hzB)
        exact ih ⟨z.1, hzA⟩ hrzx
    have hUWF : WellFounded (fun a b : U ↦ r a.1 b.1) := ⟨fun z ↦ by
      rcases Set.mem_iUnion₂.mp z.2 with ⟨A, hA, hzA⟩; exact hAccLift A hA ⟨z.1, hzA⟩⟩
    refine ⟨⟨U, hUS, hUWF⟩, fun A hA ↦ ⟨Set.subset_biUnion_of_mem hA, fun x hx y hy hryx ↦ ?_⟩⟩
    rcases Set.mem_iUnion₂.mp hy with ⟨B, hB, hyB⟩
    rcases eq_or_ne A B with rfl | hne
    · exact hyB
    · exact (hc hA hB hne).elim (fun hAB ↦ hAB.2 x hx y hyB hryx) (fun hBA ↦ hBA.1 hyB)
  obtain ⟨M, hMmax⟩ := exists_maximal_of_chains_bounded hChainBounded hInitTrans
  let C : Set α := M.1
  have hCS : C ⊆ S := M.2.1
  have hCWF : WellFounded (fun a b : C ↦ r a.1 b.1) := M.2.2
  have hCofC : ∀ s ∈ S, ∃ c ∈ C, r s c := by
    intro s hs; by_contra hno; push Not at hno
    obtain ⟨s', hs'S, hrss'⟩ := hnomax s hs
    have hlt_s' : ∀ c ∈ C, r c s' := fun c hcC ↦ by
      rcases htrich hs (hCS hcC) with hrsc | hrcs | rfl
      · exact False.elim (hno c hcC hrsc)
      · exact htrans (hCS hcC) hs hs'S hrcs hrss'
      · exact hrss'
    let C' : Set α := insert s' C
    have hC'S : C' ⊆ S := Set.insert_subset hs'S hCS
    have hAccC :
        ∀ c : C, Acc (fun a b : C' ↦ r a.1 b.1) ⟨c.1, Set.mem_insert_of_mem s' c.2⟩ := by
      intro c
      induction c using hCWF.induction with
      | h c ih =>
        refine Acc.intro _ fun z hrzc ↦ ?_
        rcases Set.mem_insert_iff.mp z.2 with hzs' | hzC
        · have hrs'c : r s' c.1 := by rwa [hzs'] at hrzc
          exact False.elim (hirrefl s' hs'S (htrans hs'S (hCS c.2) hs'S hrs'c (hlt_s' c.1 c.2)))
        · exact ih ⟨z.1, hzC⟩ hrzc
    have hC'WF : WellFounded (fun a b : C' ↦ r a.1 b.1) := ⟨fun z ↦ by
      rcases Set.mem_insert_iff.mp z.2 with hzs' | hzC
      · refine Acc.intro _ fun y hryz ↦ ?_
        rcases Set.mem_insert_iff.mp y.2 with hys' | hyC
        · have hrs's' : r s' s' := by rwa [hys', hzs'] at hryz
          exact False.elim (hirrefl s' hs'S hrs's')
        · exact hAccC ⟨y.1, hyC⟩
      · exact hAccC ⟨z.1, hzC⟩⟩
    have hInit : InitSeg M ⟨C', hC'S, hC'WF⟩ := ⟨Set.subset_insert s' C, fun x hx y hy hryx ↦ by
      rcases Set.mem_insert_iff.mp hy with rfl | hyC
      · exact False.elim (hirrefl y hs'S (htrans hs'S (hCS hx) hs'S hryx (hlt_s' x hx)))
      · exact hyC⟩
    exact hno s' ((hMmax ⟨C', hC'S, hC'WF⟩ hInit).1 (Set.mem_insert s' C)) hrss'
  have hUpperNonempty : ∀ c : C, ({d : C | r c.1 d.1}).Nonempty := fun c ↦ by
    obtain ⟨s', hs'S, hrcs'⟩ := hnomax c.1 (hCS c.2)
    obtain ⟨d, hdC, hrs'd⟩ := hCofC s' hs'S
    exact ⟨⟨d, hdC⟩, htrans (hCS c.2) hs'S (hCS hdC) hrcs' hrs'd⟩
  let succ : C → C := fun c ↦ hCWF.min {d : C | r c.1 d.1} (hUpperNonempty c)
  have hlt_succ : ∀ c : C, r c.1 (succ c).1 := fun c ↦
    hCWF.min_mem {d : C | r c.1 d.1} (hUpperNonempty c)
  let IsPred : C → C → Prop := fun d c ↦ r d.1 c.1 ∧ ∀ e : C, r d.1 e.1 → e = c ∨ r c.1 e.1
  have hPredNoLt : ∀ {a b c : C}, IsPred a c → IsPred b c → ¬ r a.1 b.1 :=
    fun {a b c} ha hb hrab ↦
      (ha.2 b hrab).elim (fun heq ↦ hirrefl c.1 (hCS c.2) (heq ▸ hb.1))
        (fun hrcb ↦ hirrefl c.1 (hCS c.2) (htrans (hCS c.2) (hCS b.2) (hCS c.2) hrcb hb.1))
  have hPredUnique : ∀ {d₁ d₂ c : C}, IsPred d₁ c → IsPred d₂ c → d₁ = d₂ :=
    fun {d₁ d₂ _} hd₁ hd₂ ↦
      (htrich (hCS d₁.2) (hCS d₂.2)).elim (fun h ↦ (hPredNoLt hd₁ hd₂ h).elim) fun h ↦
        h.elim (fun h' ↦ (hPredNoLt hd₂ hd₁ h').elim) Subtype.ext
  have hIsPred_succ : ∀ c : C, IsPred c (succ c) := fun c ↦ ⟨hlt_succ c, fun e hce ↦ by
    have hnot : ¬ r e.1 (succ c).1 := hCWF.not_lt_min {d : C | r c.1 d.1} hce
    rcases htrich (hCS e.2) (hCS (succ c).2) with h₁ | h₂ | h₃
    · exact False.elim (hnot h₁)
    · exact Or.inr h₂
    · exact Or.inl (Subtype.ext h₃)⟩
  let step : ∀ c : C, (∀ d : C, r d.1 c.1 → Bool) → Bool := fun c rec ↦
    if h : ∃ d : C, IsPred d c then !(rec (Classical.choose h) (Classical.choose_spec h).1)
    else false
  let parity : C → Bool := hCWF.fix step
  have hparity_succ : ∀ c : C, parity (succ c) = !(parity c) := by
    intro c
    have hfix : parity (succ c) = step (succ c) (fun y _ ↦ parity y) :=
      WellFounded.fix_eq hCWF step (succ c)
    rw [hfix]; dsimp only [step]; split_ifs with h
    · exact congrArg Bool.not
        (congrArg parity (hPredUnique (Classical.choose_spec h) (hIsPred_succ c)))
    · exact False.elim (h ⟨c, hIsPred_succ c⟩)
  let T : Set α := {x : α | ∃ hx : x ∈ C, parity ⟨x, hx⟩ = true}
  have hTS : T ⊆ S := fun _ ⟨hxC, _⟩ ↦ hCS hxC
  have hmemT : ∀ c : C, c.1 ∈ T ↔ parity c = true := fun ⟨_, hx⟩ ↦
    ⟨fun ⟨_, hp⟩ ↦ hp, fun hp ↦ ⟨hx, hp⟩⟩
  refine ⟨T, hTS, ⟨hTS, fun s hs ↦ ?_⟩, ⟨Set.sdiff_subset, fun s hs ↦ ?_⟩⟩
  · obtain ⟨c₀, hc₀, hrsc₀⟩ := hCofC s hs
    let c : C := ⟨c₀, hc₀⟩
    cases hpc : parity c
    · exact ⟨(succ c).1, (hmemT (succ c)).mpr (by rw [hparity_succ, hpc]; rfl),
        htrans hs (hCS c.2) (hCS (succ c).2) hrsc₀ (hlt_succ c)⟩
    · exact ⟨c.1, (hmemT c).mpr hpc, hrsc₀⟩
  · obtain ⟨c₀, hc₀, hrsc₀⟩ := hCofC s hs
    let c : C := ⟨c₀, hc₀⟩
    cases hpc : parity c
    · exact ⟨c.1, ⟨hCS c.2, by rw [hmemT, hpc]; decide⟩, hrsc₀⟩
    · exact ⟨(succ c).1, ⟨hCS (succ c).2, by rw [hmemT, hparity_succ, hpc]; decide⟩,
        htrans hs (hCS c.2) (hCS (succ c).2) hrsc₀ (hlt_succ c)⟩

/-- No tense frame validates `axiomMcK (.var 0)`. -/
theorem not_validates_axiomMcK_of_isTenseFrame {F : FormulaSelectionFrame.{u}}
    (hT : F.IsTenseFrame) : ¬ F.Validates (axiomMcK (.var 0)) := by
  obtain ⟨w⟩ := F.nonempty_world
  let S : Set F.World := {x : F.World | F.ltTop w x}
  have hnomax : ∀ s ∈ S, ∃ t ∈ S, F.ltTop s t := fun s hs ↦ by
    obtain ⟨t, hst⟩ := F.propCDf_iff.mp hT.2.2.2.1 s
    exact ⟨t, F.prop4f_iff.mp hT.2.1 w s t hs hst, hst⟩
  obtain ⟨T, _, hCofT, hCofCompl⟩ :=
    exists_cofinal_compl_cofinal F.ltTop S (fun x _ ↦ hT.ltTop_irrefl x)
      (fun _ _ _ hxy hyz ↦ F.prop4f_iff.mp hT.2.1 _ _ _ hxy hyz)
      (fun hx hy ↦ F.propLINf_iff.mp hT.2.2.1 w _ _ hx hy) hnomax
  intro hVal
  have hsat := selValidates_at hVal ⟨fun _ ↦ T⟩ w
  rw [axiomMcK_def] at hsat
  simp only [FormulaSelectionModel.satisfies_imp, FormulaSelectionModel.satisfies_box,
    FormulaSelectionModel.satisfies_dia, FormulaSelectionModel.truthSet_dia,
    FormulaSelectionModel.satisfies_var, FormulaSelectionModel.truthSet_var] at hsat
  have hAnt : F.select w .top ⊆ {u : F.World | ∃ v ∈ F.select u .top, v ∈ T} := fun x hwx ↦ by
    obtain ⟨w₁, hw₁T, hxw₁⟩ := hCofT.2 x (F.ltTop_iff.mpr hwx)
    exact ⟨w₁, F.ltTop_iff.mp hxw₁, hw₁T⟩
  obtain ⟨x, hwx, hxBox⟩ := hsat hAnt
  obtain ⟨w₂, hw₂Diff, hxw₂⟩ := hCofCompl.2 x (F.ltTop_iff.mpr hwx)
  exact hw₂Diff.2 (hxBox (F.ltTop_iff.mp hxw₂))

/-- No formula selection frame validates all theorems of `logicCtMcK` (`Ct ⊞ McK`). -/
theorem not_logicCtMcK_subset_formulaSelectionFrame_logic (F : FormulaSelectionFrame.{u}) :
    ¬ (logicCtMcK ⊆ F.logic) := fun hSub ↦
  not_validates_axiomMcK_of_isTenseFrame
    (isTenseFrame_of_logicCt_subset (logicCt_subset_logicCtMcK.trans hSub))
    (F.mem_logic_iff.mp (hSub (axiomMcK_mem_logicCtMcK (.var 0))))

/-! ### 4. Thomason's bimodal logic `Thom`, finite-cofinite `(ℕ, <)` algebra, and consistency -/

/-- Formulas of Thomason's bimodal tense language `L^Thom`, represented as canonical multimodal
formulas over `Bool` (`true` for forward necessity `G`, `false` for backward necessity `H`) and
`PropVar`. -/
abbrev FmThom : Type := MultiModal.Formula Bool PropVar

/-- Forward necessity `G φ` (`□_true φ`) in `FmThom`. -/
abbrev thomBoxG (φ : FmThom) : FmThom := .box true φ
/-- Backward necessity `H φ` (`□_false φ`) in `FmThom`. -/
abbrev thomBoxH (φ : FmThom) : FmThom := .box false φ
/-- Forward possibility `F φ` (`◇_true φ`) in `FmThom`. -/
abbrev thomDiaG (φ : FmThom) : FmThom := .dia true φ
/-- Backward possibility `P φ` (`◇_false φ`) in `FmThom`. -/
abbrev thomDiaH (φ : FmThom) : FmThom := .dia false φ

/-- Bimodal tense schema `T1`: `φ → G(Pφ)`. -/
def thomAxiomT1 (φ : FmThom) : FmThom := φ.imp (thomBoxG (thomDiaH φ))
theorem thomAxiomT1_def (φ : FmThom) : thomAxiomT1 φ = φ.imp (thomBoxG (thomDiaH φ)) := by rfl
/-- Bimodal tense schema `T2`: `φ → H(Fφ)`. -/
def thomAxiomT2 (φ : FmThom) : FmThom := φ.imp (thomBoxH (thomDiaG φ))
theorem thomAxiomT2_def (φ : FmThom) : thomAxiomT2 φ = φ.imp (thomBoxH (thomDiaG φ)) := by rfl
/-- Bimodal forward linearity schema `LIN`. -/
def thomAxiomLIN (φ ψ : FmThom) : FmThom :=
  ((thomDiaG φ).and (thomDiaG ψ)).imp (((thomDiaG (φ.and ψ)).or
    (thomDiaG (φ.and (thomDiaG ψ)))).or (thomDiaG (ψ.and (thomDiaG φ))))
theorem thomAxiomLIN_def (φ ψ : FmThom) :
    thomAxiomLIN φ ψ = ((thomDiaG φ).and (thomDiaG ψ)).imp (((thomDiaG (φ.and ψ)).or
      (thomDiaG (φ.and (thomDiaG ψ)))).or (thomDiaG (ψ.and (thomDiaG φ)))) := by rfl
/-- Bimodal forward seriality schema `CD`: `Gφ → Fφ`. -/
def thomAxiomCD (φ : FmThom) : FmThom := (thomBoxG φ).imp (thomDiaG φ)
theorem thomAxiomCD_def (φ : FmThom) : thomAxiomCD φ = (thomBoxG φ).imp (thomDiaG φ) := by rfl
/-- Bimodal backward Löb schema `LÖB`: `H(Hφ → φ) → Hφ`. -/
def thomAxiomLOB (φ : FmThom) : FmThom := (thomBoxH ((thomBoxH φ).imp φ)).imp (thomBoxH φ)
theorem thomAxiomLOB_def (φ : FmThom) :
    thomAxiomLOB φ = (thomBoxH ((thomBoxH φ).imp φ)).imp (thomBoxH φ) := by rfl
/-- Bimodal forward McKinsey schema `McK`: `G(Fφ) → F(Gφ)`. -/
def thomAxiomMcK (φ : FmThom) : FmThom := (thomBoxG (thomDiaG φ)).imp (thomDiaG (thomBoxG φ))
theorem thomAxiomMcK_def (φ : FmThom) :
    thomAxiomMcK φ = (thomBoxG (thomDiaG φ)).imp (thomDiaG (thomBoxG φ)) := by rfl

/-- Specific tense and McKinsey axiom instances generating `logicThom`. -/
def thomAxiomSet : Set FmThom :=
  {θ : FmThom | (∃ φ, θ = thomAxiomT1 φ) ∨ (∃ φ, θ = thomAxiomT2 φ) ∨
    (∃ φ ψ, θ = thomAxiomLIN φ ψ) ∨ (∃ φ, θ = thomAxiomCD φ) ∨
    (∃ φ, θ = thomAxiomLOB φ) ∨ (∃ φ, θ = thomAxiomMcK φ)}
theorem thomAxiomSet_def :
    thomAxiomSet = {θ : FmThom | (∃ φ, θ = thomAxiomT1 φ) ∨ (∃ φ, θ = thomAxiomT2 φ) ∨
      (∃ φ ψ, θ = thomAxiomLIN φ ψ) ∨ (∃ φ, θ = thomAxiomCD φ) ∨
      (∃ φ, θ = thomAxiomLOB φ) ∨ (∃ φ, θ = thomAxiomMcK φ)} := by rfl
@[simp] theorem mem_thomAxiomSet_iff {θ : FmThom} :
    θ ∈ thomAxiomSet ↔ (∃ φ, θ = thomAxiomT1 φ) ∨ (∃ φ, θ = thomAxiomT2 φ) ∨
      (∃ φ ψ, θ = thomAxiomLIN φ ψ) ∨ (∃ φ, θ = thomAxiomCD φ) ∨
      (∃ φ, θ = thomAxiomLOB φ) ∨ (∃ φ, θ = thomAxiomMcK φ) := by rfl

/-- Thomason's bimodal tense logic `Thom`: smallest normal bimodal logic containing
`thomAxiomSet`. -/
def logicThom : Set FmThom := MultiModal.normalLogicClosure thomAxiomSet
theorem logicThom_def : logicThom = MultiModal.normalLogicClosure thomAxiomSet := by rfl

/-- `logicThom` is a normal bimodal logic. -/
theorem isNormalLogic_logicThom : MultiModal.IsNormalLogic logicThom :=
  MultiModal.isNormalLogic_normalLogicClosure thomAxiomSet
theorem thomAxiomSet_subset_logicThom : thomAxiomSet ⊆ logicThom :=
  MultiModal.subset_normalLogicClosure thomAxiomSet
theorem logicThom_minimal {L : Set FmThom} (hL : MultiModal.IsNormalLogic L)
    (hSub : thomAxiomSet ⊆ L) : logicThom ⊆ L :=
  MultiModal.normalLogicClosure_minimal hSub hL

/-- A subset of `ℕ` is finite-or-cofinite if either it or its complement is finite. -/
def IsFinCofin (X : Set ℕ) : Prop := X.Finite ∨ Xᶜ.Finite
theorem isFinCofin_def (X : Set ℕ) : IsFinCofin X = (X.Finite ∨ Xᶜ.Finite) := by rfl
@[simp] theorem isFinCofin_iff {X : Set ℕ} : IsFinCofin X ↔ X.Finite ∨ Xᶜ.Finite := by rfl
/-- Forward strict-order necessity operator on `(ℕ, <)`. -/
def boxGNat (X : Set ℕ) : Set ℕ := {n : ℕ | ∀ m : ℕ, n < m → m ∈ X}
theorem boxGNat_def (X : Set ℕ) : boxGNat X = {n : ℕ | ∀ m : ℕ, n < m → m ∈ X} := by rfl
@[simp] theorem mem_boxGNat_iff {X : Set ℕ} {n : ℕ} :
    n ∈ boxGNat X ↔ ∀ m : ℕ, n < m → m ∈ X := by rfl
/-- Backward strict-order necessity operator on `(ℕ, <)`. -/
def boxHNat (X : Set ℕ) : Set ℕ := {n : ℕ | ∀ m : ℕ, m < n → m ∈ X}
theorem boxHNat_def (X : Set ℕ) : boxHNat X = {n : ℕ | ∀ m : ℕ, m < n → m ∈ X} := by rfl
@[simp] theorem mem_boxHNat_iff {X : Set ℕ} {n : ℕ} :
    n ∈ boxHNat X ↔ ∀ m : ℕ, m < n → m ∈ X := by rfl

private theorem mem_compl_boxGNat_compl_iff {X : Set ℕ} {n : ℕ} :
    n ∈ (boxGNat Xᶜ)ᶜ ↔ ∃ m : ℕ, n < m ∧ m ∈ X := by simp [mem_boxGNat_iff]
private theorem mem_compl_boxHNat_compl_iff {X : Set ℕ} {n : ℕ} :
    n ∈ (boxHNat Xᶜ)ᶜ ↔ ∃ m : ℕ, m < n ∧ m ∈ X := by simp [mem_boxHNat_iff]

private theorem exists_lt_of_finite_nat {X : Set ℕ} (hX : X.Finite) :
    ∃ M : ℕ, ∀ x ∈ X, x < M := by
  classical obtain ⟨s, hs⟩ := hX.exists_finset
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ x ∈ s, x < M :=
    Finset.induction_on s ⟨0, by simp⟩ fun {a _} _ ⟨M, hM⟩ ↦ ⟨max (a + 1) M, fun x hx ↦
      (Finset.mem_insert.mp hx).elim
        (fun h ↦ by subst h; exact Nat.lt_of_lt_of_le (Nat.lt_add_one x) (Nat.le_max_left _ _))
        (fun hxt ↦ Nat.lt_of_lt_of_le (hM x hxt) (Nat.le_max_right _ _))⟩
  exact ⟨M, fun x hx ↦ hM x ((hs x).mpr hx)⟩

/-- `IsFinCofin` contains the empty set. -/
theorem isFinCofin_empty : IsFinCofin ∅ := Or.inl Set.finite_empty
/-- `IsFinCofin` is closed under complementation. -/
theorem IsFinCofin.compl {X : Set ℕ} (hX : IsFinCofin X) : IsFinCofin Xᶜ :=
  hX.elim (fun hfin ↦ Or.inr (by rwa [compl_compl])) Or.inl
/-- `IsFinCofin` is closed under binary union. -/
theorem IsFinCofin.union {X Y : Set ℕ} (hX : IsFinCofin X) (hY : IsFinCofin Y) :
    IsFinCofin (X ∪ Y) := by
  rcases hX with hXfin | hXcofin
  · exact hY.elim (fun hYfin ↦ Or.inl (hXfin.union hYfin)) fun hYcofin ↦
      Or.inr (hYcofin.subset (by rw [Set.compl_union]; exact Set.inter_subset_right))
  · exact Or.inr (hXcofin.subset (by rw [Set.compl_union]; exact Set.inter_subset_left))
/-- `IsFinCofin` is closed under binary intersection. -/
theorem IsFinCofin.inter {X Y : Set ℕ} (hX : IsFinCofin X) (hY : IsFinCofin Y) :
    IsFinCofin (X ∩ Y) := by
  rw [← compl_compl (X ∩ Y), Set.compl_inter]; exact (hX.compl.union hY.compl).compl

/-- `IsFinCofin` is closed under `boxGNat`. -/
theorem IsFinCofin.boxGNat_mem {X : Set ℕ} (hX : IsFinCofin X) : IsFinCofin (boxGNat X) := by
  rcases hX with hfin | hcofin
  · obtain ⟨M, hM⟩ := exists_lt_of_finite_nat hfin
    have hemp : boxGNat X = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun n hall ↦
      Nat.not_lt.mpr (Nat.le_trans (Nat.le_max_right n M) (Nat.le_succ _))
        (hM _ (hall (max n M + 1) (Nat.lt_succ_of_le (Nat.le_max_left n M))))
    rw [hemp]; exact Or.inl Set.finite_empty
  · obtain ⟨M, hM⟩ := exists_lt_of_finite_nat hcofin
    refine Or.inr ((Set.toFinite {n : ℕ | n < M}).subset fun n hn ↦ ?_)
    by_contra hge; exact hn fun m hnm ↦ not_not.mp fun hmX ↦
      Nat.not_lt.mpr (Nat.le_trans (Nat.not_lt.mp hge) (Nat.le_of_lt hnm)) (hM m hmX)

/-- For every subset `X` of `ℕ`, `boxHNat X` belongs to `IsFinCofin`. -/
theorem isFinCofin_boxHNat (X : Set ℕ) : IsFinCofin (boxHNat X) := by
  by_cases huniv : X = Set.univ
  · subst huniv; have heq : boxHNat Set.univ = Set.univ := by ext n; simp
    rw [heq]; exact Or.inr (by simp)
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, k ∉ X := by
      by_contra hall; push Not at hall; exact huniv (Set.eq_univ_of_forall hall)
    exact Or.inl ((Set.toFinite {n : ℕ | n ≤ k}).subset fun n hn ↦
      not_lt.mp fun hgt ↦ hk (hn k hgt))

private theorem nat_valid_T1 (X : Set ℕ) : X ⊆ boxGNat (boxHNat Xᶜ)ᶜ :=
  fun n hn _ hnm ↦ mem_compl_boxHNat_compl_iff.mpr ⟨n, hnm, hn⟩
private theorem nat_valid_T2 (X : Set ℕ) : X ⊆ boxHNat (boxGNat Xᶜ)ᶜ :=
  fun n hn _ hmn ↦ mem_compl_boxGNat_compl_iff.mpr ⟨n, hmn, hn⟩
private theorem nat_valid_LIN (X Y : Set ℕ) :
    (boxGNat Xᶜ)ᶜ ∩ (boxGNat Yᶜ)ᶜ ⊆ ((boxGNat (X ∩ Y)ᶜ)ᶜ ∪
      (boxGNat (X ∩ (boxGNat Yᶜ)ᶜ)ᶜ)ᶜ) ∪ (boxGNat (Y ∩ (boxGNat Xᶜ)ᶜ)ᶜ)ᶜ := by
  rintro n ⟨hnX, hnY⟩
  obtain ⟨m₁, hnm₁, hm₁X⟩ := mem_compl_boxGNat_compl_iff.mp hnX
  obtain ⟨m₂, hnm₂, hm₂Y⟩ := mem_compl_boxGNat_compl_iff.mp hnY
  rcases lt_trichotomy m₁ m₂ with h₁₂ | rfl | h₂₁
  · exact Or.inl (Or.inr (mem_compl_boxGNat_compl_iff.mpr
      ⟨m₁, hnm₁, hm₁X, mem_compl_boxGNat_compl_iff.mpr ⟨m₂, h₁₂, hm₂Y⟩⟩))
  · exact Or.inl (Or.inl (mem_compl_boxGNat_compl_iff.mpr ⟨m₁, hnm₁, hm₁X, hm₂Y⟩))
  · exact Or.inr (mem_compl_boxGNat_compl_iff.mpr
      ⟨m₂, hnm₂, hm₂Y, mem_compl_boxGNat_compl_iff.mpr ⟨m₁, h₂₁, hm₁X⟩⟩)
private theorem nat_valid_CD (X : Set ℕ) : boxGNat X ⊆ (boxGNat Xᶜ)ᶜ :=
  fun n hn ↦ mem_compl_boxGNat_compl_iff.mpr
    ⟨n + 1, Nat.lt_succ_self n, hn (n + 1) (Nat.lt_succ_self n)⟩
private theorem nat_valid_LOB (X : Set ℕ) : boxHNat ((boxHNat X)ᶜ ∪ X) ⊆ boxHNat X := by
  intro n hn; have hind : ∀ k : ℕ, k ≤ n → k ∈ boxHNat X := fun k ↦
    Nat.strong_induction_on k fun _ ih hjn m hmj ↦ (hn m (lt_of_lt_of_le hmj hjn)).resolve_left
      (not_not.mpr (ih m hmj (Nat.le_of_lt (lt_of_lt_of_le hmj hjn))))
  exact hind n (Nat.le_refl n)
private theorem nat_valid_McK {X : Set ℕ} (hX : IsFinCofin X) :
    boxGNat (boxGNat Xᶜ)ᶜ ⊆ (boxGNat (boxGNat X)ᶜ)ᶜ := by
  rcases hX with hfin | hcofin
  · obtain ⟨M, hM⟩ := exists_lt_of_finite_nat hfin
    intro n hn
    obtain ⟨k, hmk, hkX⟩ := mem_compl_boxGNat_compl_iff.mp
      (hn (max n M + 1) (Nat.lt_succ_of_le (Nat.le_max_left n M)))
    exact False.elim (Nat.lt_asymm (hM k hkX)
      (Nat.lt_trans (Nat.lt_succ_of_le (Nat.le_max_right n M)) hmk))
  · obtain ⟨M, hM⟩ := exists_lt_of_finite_nat hcofin
    exact fun n _ ↦ mem_compl_boxGNat_compl_iff.mpr
      ⟨max n M + 1, Nat.lt_succ_of_le (Nat.le_max_left n M), fun k hmk ↦ not_not.mp fun hkX ↦
        Nat.lt_asymm (hM k hkX) (Nat.lt_trans (Nat.lt_succ_of_le (Nat.le_max_right n M)) hmk)⟩

/-- Semantic evaluation of bimodal `FmThom` formulas over `(ℕ, <)`. -/
def evalThomNat (V : PropVar → Set ℕ) : FmThom → Set ℕ
  | .bot => ∅
  | .var p => V p
  | .neg φ => (evalThomNat V φ)ᶜ
  | .and φ ψ => evalThomNat V φ ∩ evalThomNat V ψ
  | .box true φ => boxGNat (evalThomNat V φ)
  | .box false φ => boxHNat (evalThomNat V φ)

section EvalThomNat
variable (V : PropVar → Set ℕ)
@[simp] theorem evalThomNat_bot : evalThomNat V .bot = ∅ := by rfl
@[simp] theorem evalThomNat_var (p : PropVar) : evalThomNat V (.var p) = V p := by rfl
@[simp] theorem evalThomNat_neg (φ : FmThom) : evalThomNat V φ.neg = (evalThomNat V φ)ᶜ := by rfl
@[simp] theorem evalThomNat_and (φ ψ : FmThom) :
    evalThomNat V (φ.and ψ) = evalThomNat V φ ∩ evalThomNat V ψ := by rfl
@[simp] theorem evalThomNat_box_true (φ : FmThom) :
    evalThomNat V (.box true φ) = boxGNat (evalThomNat V φ) := by rfl
@[simp] theorem evalThomNat_box_false (φ : FmThom) :
    evalThomNat V (.box false φ) = boxHNat (evalThomNat V φ) := by rfl
@[simp] theorem evalThomNat_or (φ ψ : FmThom) :
    evalThomNat V (φ.or ψ) = evalThomNat V φ ∪ evalThomNat V ψ := by
  rw [MultiModal.Formula.or_def]; simp
@[simp] theorem evalThomNat_imp (φ ψ : FmThom) :
    evalThomNat V (φ.imp ψ) = (evalThomNat V φ)ᶜ ∪ evalThomNat V ψ := by
  rw [MultiModal.Formula.imp_def]; simp
@[simp] theorem evalThomNat_thomDiaG (φ : FmThom) :
    evalThomNat V (thomDiaG φ) = (boxGNat (evalThomNat V φ)ᶜ)ᶜ := by
  dsimp [thomDiaG]; rw [MultiModal.Formula.dia_def]; rfl
@[simp] theorem evalThomNat_thomDiaH (φ : FmThom) :
    evalThomNat V (thomDiaH φ) = (boxHNat (evalThomNat V φ)ᶜ)ᶜ := by
  dsimp [thomDiaH]; rw [MultiModal.Formula.dia_def]; rfl
end EvalThomNat

private theorem evalThomNat_subst (V : PropVar → Set ℕ) (σ : PropVar → FmThom) (φ : FmThom) :
    evalThomNat V (φ.subst σ) = evalThomNat (fun p ↦ evalThomNat V (σ p)) φ := by
  induction φ with
  | bot | var _ => simp | neg _ ih => simp [ih] | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | box b _ ih => cases b <;> simp [ih]

private theorem isFinCofin_evalThomNat {V : PropVar → Set ℕ} (hV : ∀ p, IsFinCofin (V p))
    (φ : FmThom) : IsFinCofin (evalThomNat V φ) := by
  induction φ with
  | bot => exact isFinCofin_empty | var p => exact hV p | neg _ ih => exact ih.compl
  | and _ _ ih₁ ih₂ => exact ih₁.inter ih₂
  | box b ψ ih => cases b <;> [exact isFinCofin_boxHNat (evalThomNat V ψ); exact ih.boxGNat_mem]

private theorem evalThomNat_eq_univ_of_isPropositionalTautology (V : PropVar → Set ℕ) {φ : FmThom}
    (hφ : φ.IsPropositionalTautology) : evalThomNat V φ = Set.univ := by
  refine Set.eq_univ_of_forall fun n ↦ ?_
  let v : FmThom → Prop := fun ψ ↦ n ∈ evalThomNat V ψ
  have heval : ∀ ψ : FmThom, ψ.propEval v ↔ n ∈ evalThomNat V ψ := fun ψ ↦ by
    induction ψ with
    | bot => simp | var _ | box _ _ => rfl | neg _ ih => simp [ih]
    | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  exact (heval φ).mp (MultiModal.Formula.isPropositionalTautology_iff.mp hφ v)

private theorem imp_eq_univ_of_subset {α : Type*} {A B : Set α} (h : A ⊆ B) :
    Aᶜ ∪ B = Set.univ :=
  Set.eq_univ_of_forall fun x ↦ (Classical.em (x ∈ A)).elim (fun hx ↦ Or.inr (h hx)) Or.inl

/-- Thomason's bimodal logic `logicThom` is consistent (`bot ∉ logicThom`). -/
theorem not_bot_mem_logicThom : MultiModal.Formula.bot ∉ logicThom := by
  let L_fc : Set FmThom :=
    {φ : FmThom | ∀ V : PropVar → Set ℕ, (∀ p, IsFinCofin (V p)) → evalThomNat V φ = Set.univ}
  have hNorm : MultiModal.IsNormalLogic L_fc :=
    { taut := fun _ hφ V _ ↦ evalThomNat_eq_univ_of_isPropositionalTautology V hφ
      k_axiom := fun i φ ψ V _ ↦ by
        let A := evalThomNat V φ; rw [MultiModal.Formula.axiomK_def]
        cases i <;> simp only [evalThomNat_imp, evalThomNat_box_false, evalThomNat_box_true]
        · exact imp_eq_univ_of_subset fun n h₁ ↦ (Classical.em (n ∈ boxHNat A)).elim
            (fun h₂ ↦ Or.inr fun m hmn ↦ (h₁ m hmn).resolve_left (not_not.mpr (h₂ m hmn))) Or.inl
        · exact imp_eq_univ_of_subset fun n h₁ ↦ (Classical.em (n ∈ boxGNat A)).elim
            (fun h₂ ↦ Or.inr fun m hnm ↦ (h₁ m hnm).resolve_left (not_not.mpr (h₂ m hnm))) Or.inl
      mp := fun hφ himp V hV ↦ by
        have h₂ := himp V hV; rw [evalThomNat_imp, hφ V hV, Set.compl_univ, Set.empty_union] at h₂
        exact h₂
      nec := fun i _ hφ V hV ↦ by cases i <;> (ext n; simp [hφ V hV])
      subst_closed := fun hφ σ V hV ↦ by
        rw [evalThomNat_subst]
        exact hφ (fun p ↦ evalThomNat V (σ p)) (fun p ↦ isFinCofin_evalThomNat hV (σ p)) }
  have hSub : thomAxiomSet ⊆ L_fc := by
    rintro θ (⟨φ, rfl⟩ | ⟨φ, rfl⟩ | ⟨φ, ψ, rfl⟩ | ⟨φ, rfl⟩ | ⟨φ, rfl⟩ | ⟨φ, rfl⟩) V hV
    · simp only [thomAxiomT1_def, evalThomNat_imp, evalThomNat_box_true, evalThomNat_thomDiaH]
      exact imp_eq_univ_of_subset (nat_valid_T1 _)
    · simp only [thomAxiomT2_def, evalThomNat_imp, evalThomNat_box_false, evalThomNat_thomDiaG]
      exact imp_eq_univ_of_subset (nat_valid_T2 _)
    · simp only [thomAxiomLIN_def, evalThomNat_imp, evalThomNat_and, evalThomNat_or,
        evalThomNat_thomDiaG]; exact imp_eq_univ_of_subset (nat_valid_LIN _ _)
    · simp only [thomAxiomCD_def, evalThomNat_imp, evalThomNat_box_true, evalThomNat_thomDiaG]
      exact imp_eq_univ_of_subset (nat_valid_CD _)
    · simp only [thomAxiomLOB_def, evalThomNat_imp, evalThomNat_box_false]
      exact imp_eq_univ_of_subset (nat_valid_LOB _)
    · simp only [thomAxiomMcK_def, evalThomNat_imp, evalThomNat_box_true, evalThomNat_thomDiaG]
      exact imp_eq_univ_of_subset (nat_valid_McK (isFinCofin_evalThomNat hV φ))
  intro hbot; have hempty : (∅ : Set ℕ) = Set.univ :=
    logicThom_minimal hNorm hSub hbot (fun _ ↦ ∅) (fun _ ↦ isFinCofin_empty)
  exact absurd (hempty ▸ Set.mem_univ 0) (Set.notMem_empty (0 : ℕ))

/-- Syntactic translation `μ : Fm → FmThom` sending `⊤ ⊞ ψ` to `G(ψ^μ)` and every other
conditional `φ ⊞ ψ` (`φ ≠ ⊤`) to `H(ψ^μ)`. -/
def thomTrans : Fm → FmThom
  | .var p => .var p | .bot => .bot | .neg φ => .neg (thomTrans φ)
  | .or φ ψ => (thomTrans φ).or (thomTrans ψ)
  | .boxright φ ψ => if φ = .top then thomBoxG (thomTrans ψ) else thomBoxH (thomTrans ψ)

@[simp] theorem thomTrans_var (p : PropVar) : thomTrans (.var p) = .var p := by rfl
@[simp] theorem thomTrans_bot : thomTrans .bot = .bot := by rfl
@[simp] theorem thomTrans_neg (φ : Fm) : thomTrans φ.neg = (thomTrans φ).neg := by rfl
@[simp] theorem thomTrans_or (φ ψ : Fm) :
    thomTrans (φ.or ψ) = (thomTrans φ).or (thomTrans ψ) := by rfl
theorem thomTrans_boxright (φ ψ : Fm) : thomTrans (φ.boxright ψ) =
    if φ = .top then thomBoxG (thomTrans ψ) else thomBoxH (thomTrans ψ) := by rfl
@[simp] theorem thomTrans_top : thomTrans .top = .top := by
  simp [CondFormula.top_def, MultiModal.Formula.top_def]
@[simp] theorem thomTrans_top_box (ψ : Fm) :
    thomTrans (CondFormula.top.box ψ) = thomBoxG (thomTrans ψ) := by
  simp [CondFormula.box_def, thomTrans_boxright]
@[simp] theorem thomTrans_bot_box (ψ : Fm) :
    thomTrans (CondFormula.bot.box ψ) = thomBoxH (thomTrans ψ) := by
  simp [CondFormula.box_def, thomTrans_boxright]
@[simp] theorem thomTrans_top_dia (ψ : Fm) :
    thomTrans (CondFormula.top.dia ψ) = thomDiaG (thomTrans ψ) := by
  dsimp [thomDiaG]; rw [CondFormula.dia_def, thomTrans_neg, ← CondFormula.box_def,
    thomTrans_top_box, thomTrans_neg, MultiModal.Formula.dia_def]
@[simp] theorem thomTrans_bot_dia (ψ : Fm) :
    thomTrans (CondFormula.bot.dia ψ) = thomDiaH (thomTrans ψ) := by
  dsimp [thomDiaH]; rw [CondFormula.dia_def, thomTrans_neg, ← CondFormula.box_def,
    thomTrans_bot_box, thomTrans_neg, MultiModal.Formula.dia_def]

private theorem thomTrans_boxright_eq_box (α β : Fm) :
    thomTrans (α.boxright β) = .box (decide (α = .top)) (thomTrans β) := by
  rw [thomTrans_boxright]; by_cases h : α = .top <;> simp [h]
private theorem propEval_thomTrans_imp (v : FmThom → Prop) (φ ψ : Fm) :
    (thomTrans (φ.imp ψ)).propEval v ↔ ((thomTrans φ).propEval v → (thomTrans ψ).propEval v) := by
  classical simp [CondFormula.imp_def, imp_iff_not_or]
private theorem propEval_thomTrans_and (v : FmThom → Prop) (φ ψ : Fm) :
    (thomTrans (φ.and ψ)).propEval v ↔ ((thomTrans φ).propEval v ∧ (thomTrans ψ).propEval v) := by
  classical simp [CondFormula.and_def, not_or]
private theorem propEval_thomTrans_iff (v : FmThom → Prop) (φ ψ : Fm) :
    (thomTrans (φ.iff ψ)).propEval v ↔ ((thomTrans φ).propEval v ↔ (thomTrans ψ).propEval v) := by
  simp [CondFormula.iff_def, propEval_thomTrans_and, propEval_thomTrans_imp,
    iff_iff_implies_and_implies]

private theorem isPropositionalTautology_thomTrans {φ : Fm} (hφ : φ.IsTautology) :
    (thomTrans φ).IsPropositionalTautology := by
  classical
  refine MultiModal.Formula.isPropositionalTautology_iff.mpr fun v ↦ ?_
  let vB : PropVar → Bool := fun p ↦ decide (v (.var p))
  let cB : Fm → Fm → Bool := fun α β ↦ decide ((thomTrans (α.boxright β)).propEval v)
  have heval : ∀ ψ : Fm, ψ.boolEval vB cB = decide ((thomTrans ψ).propEval v) := fun ψ ↦ by
    induction ψ with
    | var _ => simp [vB] | bot => simp | neg _ ih => simp [ih] | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
    | boxright _ _ _ _ => simp [cB]
  exact of_decide_eq_true (heval φ ▸ CondFormula.isTautology_iff.mp hφ vB cB)

private theorem logicThom_taut {φ : FmThom} (h : ∀ v : FmThom → Prop, φ.propEval v) :
    φ ∈ logicThom :=
  isNormalLogic_logicThom.taut φ (MultiModal.Formula.isPropositionalTautology_iff.mpr h)
private theorem logicThom_taut₁ {α φ : FmThom}
    (ht : ∀ v : FmThom → Prop, α.propEval v → φ.propEval v) (hα : α ∈ logicThom) :
    φ ∈ logicThom :=
  isNormalLogic_logicThom.mp hα
    (logicThom_taut fun v ↦ (MultiModal.Formula.propEval_imp v α φ).mpr (ht v))
private theorem logicThom_taut₂ {α β φ : FmThom}
    (ht : ∀ v : FmThom → Prop, α.propEval v → β.propEval v → φ.propEval v)
    (hα : α ∈ logicThom) (hβ : β ∈ logicThom) : φ ∈ logicThom :=
  isNormalLogic_logicThom.mp hβ (isNormalLogic_logicThom.mp hα
    (logicThom_taut fun v ↦ by simp only [MultiModal.Formula.propEval_imp]; exact ht v))
private theorem logicThom_and_imp (φ ψ : Fm) :
    ((thomTrans φ).and (thomTrans ψ)).imp (thomTrans (φ.and ψ)) ∈ logicThom :=
  logicThom_taut fun v ↦ by simp [propEval_thomTrans_and]

/-- Every theorem of `logicCtMcK` translates via `thomTrans` into a theorem of `logicThom`. -/
theorem thomTrans_mem_logicThom_of_mem_logicCtMcK {φ : Fm} (hφ : φ ∈ logicCtMcK) :
    thomTrans φ ∈ logicThom := by
  have hN := isNormalLogic_logicThom
  rw [logicCtMcK_eq_semiregClosure] at hφ
  refine semiregClosure_ind_subst (P := fun θ ↦ thomTrans θ ∈ logicThom)
    ?_ (fun _ ht ↦ hN.taut _ (isPropositionalTautology_thomTrans ht)) ?_ ?_
    (fun h₁ h₂ ↦ logicThom_taut₂ (fun v ha hi ↦ (propEval_thomTrans_imp v _ _).mp hi ha) h₁ h₂)
    ?_ hφ
  · rintro ψ ((⟨α, rfl⟩ | hct) | ⟨α, rfl⟩) σ
    · rw [subst_axiomCN, axiomCN_def, thomTrans_boxright_eq_box, thomTrans_top]
      exact hN.nec _ (logicThom_taut fun v ↦ by simp)
    · rcases hct with ⟨α, rfl⟩ | ⟨α, rfl⟩ | ⟨α, β, rfl⟩ | ⟨α, rfl⟩ | ⟨α, rfl⟩
      · rw [subst_axiomT1]
        refine logicThom_taut₁ (fun v h ↦ ?_)
          (thomAxiomSet_subset_logicThom (Or.inl ⟨thomTrans (α.subst σ), rfl⟩))
        simp only [thomAxiomT1_def, axiomT1_def, MultiModal.Formula.propEval_imp,
          propEval_thomTrans_imp, thomTrans_top_box, thomTrans_bot_dia] at h ⊢; exact h
      · rw [subst_axiomT2]
        refine logicThom_taut₁ (fun v h ↦ ?_)
          (thomAxiomSet_subset_logicThom (Or.inr (Or.inl ⟨thomTrans (α.subst σ), rfl⟩)))
        simp only [thomAxiomT2_def, axiomT2_def, MultiModal.Formula.propEval_imp,
          propEval_thomTrans_imp, thomTrans_bot_box, thomTrans_top_dia] at h ⊢; exact h
      · rw [subst_axiomLIN]; let φ' := α.subst σ; let ψ' := β.subst σ
        have hax : thomAxiomLIN (thomTrans φ') (thomTrans ψ') ∈ logicThom :=
          thomAxiomSet_subset_logicThom (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
        have hd₁ := hN.mem_dia_mono true (logicThom_and_imp φ' ψ')
        have hd₂ := hN.mem_dia_mono true (thomTrans_top_dia ψ' ▸ logicThom_and_imp φ' _)
        have hd₃ := hN.mem_dia_mono true (thomTrans_top_dia φ' ▸ logicThom_and_imp ψ' _)
        exact hN.mp hd₃ (hN.mp hd₂ (hN.mp hd₁ (hN.mp hax (logicThom_taut fun v ↦ by
          simp only [thomAxiomLIN_def, axiomLIN_def, MultiModal.Formula.propEval_imp,
            MultiModal.Formula.propEval_and, MultiModal.Formula.propEval_or,
            propEval_thomTrans_imp, propEval_thomTrans_and, thomTrans_or, thomTrans_top_dia]
          rintro hlin h₁ h₂ h₃ h
          exact (hlin h).elim (fun g ↦ g.elim (Or.inl ∘ Or.inl ∘ h₁) (Or.inl ∘ Or.inr ∘ h₂))
            (Or.inr ∘ h₃)))))
      · rw [subst_axiomCD]
        refine logicThom_taut₁ (fun v h ↦ ?_) (thomAxiomSet_subset_logicThom
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨thomTrans (α.subst σ), rfl⟩)))))
        simp only [thomAxiomCD_def, axiomCD_def, MultiModal.Formula.propEval_imp,
          propEval_thomTrans_imp, thomTrans_top_box, thomTrans_top_dia] at h ⊢; exact h
      · rw [subst_axiomLOB]; let φ' := α.subst σ
        have hm := hN.mem_box_mono false (logicThom_taut
          (φ := (thomTrans ((CondFormula.bot.box φ').imp φ')).imp
            ((thomBoxH (thomTrans φ')).imp (thomTrans φ')))
          fun v ↦ by simp [propEval_thomTrans_imp])
        have hax : thomAxiomLOB (thomTrans φ') ∈ logicThom :=
          thomAxiomSet_subset_logicThom (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))))
        refine logicThom_taut₂ (fun v hm' hl ↦ ?_) hm hax
        simp only [thomAxiomLOB_def, axiomLOB_def, MultiModal.Formula.propEval_imp,
          propEval_thomTrans_imp, thomTrans_bot_box] at hm' hl ⊢; exact fun h ↦ hl (hm' h)
    · rw [subst_axiomMcK]
      refine logicThom_taut₁ (fun v h ↦ ?_) (thomAxiomSet_subset_logicThom
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨thomTrans (α.subst σ), rfl⟩))))))
      simp only [thomAxiomMcK_def, axiomMcK_def, MultiModal.Formula.propEval_imp,
        propEval_thomTrans_imp, thomTrans_top_box, thomTrans_top_dia] at h ⊢; exact h
  · intro α β γ; let i := decide (α = .top)
    refine logicThom_taut₁ (fun v h ↦ ?_) (hN.mem_imp_trans
      (hN.mem_box_mono i (logicThom_taut (φ := (thomTrans (β.and γ)).imp
        ((thomTrans β).and (thomTrans γ))) fun v ↦ by simp [propEval_thomTrans_and]))
      (hN.mem_iff_left (hN.mem_box_and_iff i (thomTrans β) (thomTrans γ))))
    simp only [axiomCM_def, propEval_thomTrans_imp, propEval_thomTrans_and,
      thomTrans_boxright_eq_box, MultiModal.Formula.propEval_imp,
      MultiModal.Formula.propEval_and] at h ⊢; exact h
  · intro α β γ; let i := decide (α = .top)
    refine logicThom_taut₁ (fun v h ↦ ?_) (hN.mem_imp_trans
      (hN.mem_iff_right (hN.mem_box_and_iff i (thomTrans β) (thomTrans γ)))
      (hN.mem_box_mono i (logicThom_and_imp β γ)))
    simp only [axiomCC_def, propEval_thomTrans_imp, propEval_thomTrans_and,
      thomTrans_boxright_eq_box, MultiModal.Formula.propEval_imp,
      MultiModal.Formula.propEval_and] at h ⊢; exact h
  · intro α β θ hiff; let i := decide (θ = .top)
    have h' : (thomTrans α).iff (thomTrans β) ∈ logicThom :=
      logicThom_taut₁ (fun v h ↦ (MultiModal.Formula.propEval_iff _ _ _).mpr
        ((propEval_thomTrans_iff v α β).mp h)) hiff
    refine logicThom_taut₂ (fun v ha hb ↦ ?_)
      (hN.mem_box_mono i (hN.mem_iff_left h')) (hN.mem_box_mono i (hN.mem_iff_right h'))
    simp only [propEval_thomTrans_iff, thomTrans_boxright_eq_box,
      MultiModal.Formula.propEval_imp] at ha hb ⊢; exact ⟨ha, hb⟩

/-- The seminormal conditional logic `logicCtMcK` (`Ct ⊞ McK`) is consistent. -/
theorem isConsistentLogic_logicCtMcK : IsConsistentLogic logicCtMcK :=
  isConsistentLogic_iff.mpr fun hbot ↦
    not_bot_mem_logicThom (thomTrans_mem_logicThom_of_mem_logicCtMcK hbot)

/-- Formula-selection frame incompleteness of a conditional logic `L`: for no class `C` of formula
selection frames does `L = L(C)`. -/
def IsFormulaFrameIncomplete (L : Set Fm) : Prop :=
  ∀ C : Set FormulaSelectionFrame.{u}, L ≠ formulaClassLogic C
theorem isFormulaFrameIncomplete_def (L : Set Fm) :
    IsFormulaFrameIncomplete.{u} L =
      ∀ C : Set FormulaSelectionFrame.{u}, L ≠ formulaClassLogic C := by rfl
@[simp] theorem isFormulaFrameIncomplete_iff {L : Set Fm} :
    IsFormulaFrameIncomplete.{u} L ↔
      ∀ C : Set FormulaSelectionFrame.{u}, L ≠ formulaClassLogic C := by rfl

/-- The consistent seminormal conditional logic `logicCtMcK` (`Ct ⊞ McK`) is incomplete with
respect to formula selection frames. -/
theorem isFormulaFrameIncomplete_logicCtMcK : IsFormulaFrameIncomplete.{u} logicCtMcK := by
  intro C hEq
  by_cases hC : C.Nonempty
  · obtain ⟨F, hF⟩ := hC
    refine not_logicCtMcK_subset_formulaSelectionFrame_logic F fun φ hφ ↦ ?_
    rw [hEq, mem_formulaClassLogic_iff, formulaClassValidates_iff] at hφ
    exact F.mem_logic_iff.mpr (hφ F hF)
  · rw [Set.not_nonempty_iff_eq_empty] at hC
    have hbotC : CondFormula.bot ∈ formulaClassLogic C := by
      rw [hC, mem_formulaClassLogic_iff, formulaClassValidates_iff]; intro _ hF; cases hF
    exact isConsistentLogic_iff.mp isConsistentLogic_logicCtMcK (hEq ▸ hbotC)

/-! ### 5. Counterexample `logicCKThom` for regular neighborhood and normal selection frames -/

/-- The normal conditional logic `CK ⊕ {T1, T2, LIN, CD, LÖB, McK}`. -/
def logicCKThom : Set Fm := regJoin logicCK (ctAxiomSet ∪ mckAxiomSet)
theorem logicCKThom_def : logicCKThom = regJoin logicCK (ctAxiomSet ∪ mckAxiomSet) := by rfl

/-- `logicCKThom` is a normal conditional logic. -/
theorem isNormal_logicCKThom : IsNormal logicCKThom :=
  isNormal_regJoin isNormal_logicCK (ctAxiomSet ∪ mckAxiomSet)
/-- `logicCKThom` is a regular conditional logic. -/
theorem isRegular_logicCKThom : IsRegular logicCKThom := isNormal_logicCKThom.isRegular
theorem isSeminormal_logicCKThom : IsSeminormal logicCKThom := isNormal_logicCKThom.isSeminormal
theorem isCondLogic_logicCKThom : IsCondLogic logicCKThom := isNormal_logicCKThom.isCondLogic

private def condSet (P : Prop) (A B : Set ℕ) : Set ℕ := {n : ℕ | (P ∧ n ∈ A) ∨ (¬ P ∧ n ∈ B)}
private theorem condSet_pos {P : Prop} (hP : P) (A B : Set ℕ) : condSet P A B = A := by
  ext n; simp [condSet, hP]
private theorem condSet_neg {P : Prop} (hP : ¬ P) (A B : Set ℕ) : condSet P A B = B := by
  ext n; simp [condSet, hP]

/-- Semantic evaluation of conditional formulas on the finite-cofinite general frame over `(ℕ, <)`,
sending `φ ⊞ ψ` to `boxGNat [ψ]` when `[φ] = Set.univ` and to `boxHNat [ψ]` otherwise. -/
def evalFinCofin (V : PropVar → Set ℕ) : Fm → Set ℕ
  | .var p => V p
  | .bot => ∅
  | .neg φ => (evalFinCofin V φ)ᶜ
  | .or φ ψ => evalFinCofin V φ ∪ evalFinCofin V ψ
  | .boxright φ ψ =>
      condSet (evalFinCofin V φ = Set.univ) (boxGNat (evalFinCofin V ψ))
        (boxHNat (evalFinCofin V ψ))

@[simp] private theorem evalFinCofin_var (V : PropVar → Set ℕ) (p : PropVar) :
    evalFinCofin V (.var p) = V p := by rfl
@[simp] private theorem evalFinCofin_bot (V : PropVar → Set ℕ) : evalFinCofin V .bot = ∅ := by rfl
@[simp] private theorem evalFinCofin_neg (V : PropVar → Set ℕ) (φ : Fm) :
    evalFinCofin V φ.neg = (evalFinCofin V φ)ᶜ := by rfl
@[simp] private theorem evalFinCofin_or (V : PropVar → Set ℕ) (φ ψ : Fm) :
    evalFinCofin V (φ.or ψ) = evalFinCofin V φ ∪ evalFinCofin V ψ := by rfl
private theorem evalFinCofin_boxright (V : PropVar → Set ℕ) (φ ψ : Fm) :
    evalFinCofin V (φ.boxright ψ) =
      condSet (evalFinCofin V φ = Set.univ) (boxGNat (evalFinCofin V ψ))
        (boxHNat (evalFinCofin V ψ)) := by rfl
private theorem evalFinCofin_boxright_pos {V : PropVar → Set ℕ} {φ : Fm}
    (h : evalFinCofin V φ = Set.univ) (ψ : Fm) :
    evalFinCofin V (φ.boxright ψ) = boxGNat (evalFinCofin V ψ) := condSet_pos h _ _
private theorem evalFinCofin_boxright_neg {V : PropVar → Set ℕ} {φ : Fm}
    (h : evalFinCofin V φ ≠ Set.univ) (ψ : Fm) :
    evalFinCofin V (φ.boxright ψ) = boxHNat (evalFinCofin V ψ) := condSet_neg h _ _
@[simp] private theorem evalFinCofin_top (V : PropVar → Set ℕ) :
    evalFinCofin V .top = Set.univ := by rw [CondFormula.top_def]; simp
@[simp] private theorem evalFinCofin_imp (V : PropVar → Set ℕ) (φ ψ : Fm) :
    evalFinCofin V (φ.imp ψ) = (evalFinCofin V φ)ᶜ ∪ evalFinCofin V ψ := by
  rw [CondFormula.imp_def]; rfl
@[simp] private theorem evalFinCofin_and (V : PropVar → Set ℕ) (φ ψ : Fm) :
    evalFinCofin V (φ.and ψ) = evalFinCofin V φ ∩ evalFinCofin V ψ := by
  rw [CondFormula.and_def]; ext n
  by_cases h₁ : n ∈ evalFinCofin V φ <;> by_cases h₂ : n ∈ evalFinCofin V ψ <;> simp [h₁, h₂]
@[simp] private theorem evalFinCofin_top_box (V : PropVar → Set ℕ) (ψ : Fm) :
    evalFinCofin V (CondFormula.top.box ψ) = boxGNat (evalFinCofin V ψ) := by
  rw [CondFormula.box_def, evalFinCofin_boxright_pos (evalFinCofin_top V)]
@[simp] private theorem evalFinCofin_bot_box (V : PropVar → Set ℕ) (ψ : Fm) :
    evalFinCofin V (CondFormula.bot.box ψ) = boxHNat (evalFinCofin V ψ) := by
  have hne : evalFinCofin V .bot ≠ Set.univ := fun h ↦ by
    rw [evalFinCofin_bot] at h; exact absurd (h ▸ Set.mem_univ 0) (Set.notMem_empty (0 : ℕ))
  rw [CondFormula.box_def, evalFinCofin_boxright_neg hne]
@[simp] private theorem evalFinCofin_top_dia (V : PropVar → Set ℕ) (ψ : Fm) :
    evalFinCofin V (CondFormula.top.dia ψ) = (boxGNat (evalFinCofin V ψ)ᶜ)ᶜ := by
  rw [CondFormula.dia_def, evalFinCofin_neg, ← CondFormula.box_def, evalFinCofin_top_box,
    evalFinCofin_neg]
@[simp] private theorem evalFinCofin_bot_dia (V : PropVar → Set ℕ) (ψ : Fm) :
    evalFinCofin V (CondFormula.bot.dia ψ) = (boxHNat (evalFinCofin V ψ)ᶜ)ᶜ := by
  rw [CondFormula.dia_def, evalFinCofin_neg, ← CondFormula.box_def, evalFinCofin_bot_box,
    evalFinCofin_neg]

private theorem evalFinCofin_subst (V : PropVar → Set ℕ) (σ : PropVar → Fm) (φ : Fm) :
    evalFinCofin V (φ.subst σ) = evalFinCofin (fun p ↦ evalFinCofin V (σ p)) φ := by
  induction φ with
  | var _ | bot => simp
  | neg _ ih => simp [ih]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | boxright _ _ ih₁ ih₂ =>
    rw [CondFormula.subst_boxright, evalFinCofin_boxright, evalFinCofin_boxright, ih₁, ih₂]

private theorem isFinCofin_evalFinCofin {V : PropVar → Set ℕ} (hV : ∀ p, IsFinCofin (V p))
    (φ : Fm) : IsFinCofin (evalFinCofin V φ) := by
  induction φ with
  | var p => exact hV p
  | bot => exact isFinCofin_empty
  | neg _ ih => exact ih.compl
  | or _ _ ih₁ ih₂ => exact ih₁.union ih₂
  | boxright α β _ ihβ =>
    by_cases h : evalFinCofin V α = Set.univ
    · rw [evalFinCofin_boxright_pos h]; exact ihβ.boxGNat_mem
    · rw [evalFinCofin_boxright_neg h]; exact isFinCofin_boxHNat (evalFinCofin V β)

private theorem evalFinCofin_eq_univ_of_isTautology (V : PropVar → Set ℕ) {φ : Fm}
    (hφ : φ.IsTautology) : evalFinCofin V φ = Set.univ := by
  classical
  refine Set.eq_univ_of_forall fun n ↦ ?_
  let v : PropVar → Bool := fun p ↦ decide (n ∈ V p)
  let c : Fm → Fm → Bool := fun α β ↦ decide (n ∈ evalFinCofin V (α.boxright β))
  have heval : ∀ ψ : Fm, ψ.boolEval v c = decide (n ∈ evalFinCofin V ψ) := fun ψ ↦ by
    induction ψ with
    | var _ => simp [v]
    | bot => simp
    | neg _ ih => simp [ih]
    | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
    | boxright _ _ _ _ => simp [c]
  exact of_decide_eq_true (heval φ ▸ CondFormula.isTautology_iff.mp hφ v c)

private theorem set_eq_of_iff_univ {α : Type*} {A B : Set α}
    (h : (Aᶜ ∪ B) ∩ (Bᶜ ∪ A) = Set.univ) : A = B := by
  ext x; have hx : x ∈ (Aᶜ ∪ B) ∩ (Bᶜ ∪ A) := h ▸ Set.mem_univ x
  exact ⟨fun hxA ↦ hx.1.resolve_left (not_not.mpr hxA),
    fun hxB ↦ hx.2.resolve_left (not_not.mpr hxB)⟩

private theorem iff_self_eq_univ {α : Type*} (A : Set α) : (Aᶜ ∪ A) ∩ (Aᶜ ∪ A) = Set.univ :=
  Set.eq_univ_of_forall fun x ↦
    (Classical.em (x ∈ A)).elim (fun hx ↦ ⟨Or.inr hx, Or.inr hx⟩) fun hx ↦ ⟨Or.inl hx, Or.inl hx⟩

/-- The normal and regular conditional logic `logicCKThom` is consistent. -/
theorem isConsistentLogic_logicCKThom : IsConsistentLogic logicCKThom := by
  let L_fc : Set Fm :=
    {φ : Fm | ∀ V : PropVar → Set ℕ, (∀ p, IsFinCofin (V p)) → evalFinCofin V φ = Set.univ}
  have hNormal : IsNormal L_fc := by
    rw [isNormal_iff, isRegular_iff, isSemiregular_iff, isCondLogic_iff, closedRCEC_iff,
      closedRCEA_iff]
    refine ⟨⟨⟨⟨fun _ hφ V _ ↦ evalFinCofin_eq_univ_of_isTautology V hφ, ?_, ?_⟩,
      ?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · intro φ ψ hφ himp V hV; have h₂ := himp V hV
      rw [evalFinCofin_imp, hφ V hV, Set.compl_univ, Set.empty_union] at h₂; exact h₂
    · intro φ σ hφ V hV; rw [evalFinCofin_subst]
      exact hφ (fun p ↦ evalFinCofin V (σ p)) (fun p ↦ isFinCofin_evalFinCofin hV (σ p))
    · intro φ ψ θ V _; rw [axiomCM_def, evalFinCofin_imp, evalFinCofin_and]
      by_cases h : evalFinCofin V φ = Set.univ
      · rw [evalFinCofin_boxright_pos h, evalFinCofin_boxright_pos h,
          evalFinCofin_boxright_pos h, evalFinCofin_and]
        exact imp_eq_univ_of_subset fun _ hn ↦ ⟨fun m hnm ↦ (hn m hnm).1, fun m hnm ↦ (hn m hnm).2⟩
      · rw [evalFinCofin_boxright_neg h, evalFinCofin_boxright_neg h,
          evalFinCofin_boxright_neg h, evalFinCofin_and]
        exact imp_eq_univ_of_subset fun _ hn ↦ ⟨fun m hmn ↦ (hn m hmn).1, fun m hmn ↦ (hn m hmn).2⟩
    · intro φ ψ θ V _; rw [axiomCC_def, evalFinCofin_imp, evalFinCofin_and]
      by_cases h : evalFinCofin V φ = Set.univ
      · rw [evalFinCofin_boxright_pos h, evalFinCofin_boxright_pos h,
          evalFinCofin_boxright_pos h, evalFinCofin_and]
        exact imp_eq_univ_of_subset fun _ ⟨h₁, h₂⟩ m hnm ↦ ⟨h₁ m hnm, h₂ m hnm⟩
      · rw [evalFinCofin_boxright_neg h, evalFinCofin_boxright_neg h,
          evalFinCofin_boxright_neg h, evalFinCofin_and]
        exact imp_eq_univ_of_subset fun _ ⟨h₁, h₂⟩ m hmn ↦ ⟨h₁ m hmn, h₂ m hmn⟩
    · intro φ ψ θ hiff V hV; have hu := hiff V hV
      rw [CondFormula.iff_def, evalFinCofin_and, evalFinCofin_imp, evalFinCofin_imp] at hu ⊢
      rw [evalFinCofin_boxright, evalFinCofin_boxright, set_eq_of_iff_univ hu]
      exact iff_self_eq_univ _
    · intro φ ψ θ hiff V hV; have hu := hiff V hV
      rw [CondFormula.iff_def, evalFinCofin_and, evalFinCofin_imp, evalFinCofin_imp] at hu ⊢
      rw [evalFinCofin_boxright, evalFinCofin_boxright, set_eq_of_iff_univ hu]
      exact iff_self_eq_univ _
    · intro φ V _; rw [axiomCN_def]
      by_cases h : evalFinCofin V φ = Set.univ <;>
        [rw [evalFinCofin_boxright_pos h]; rw [evalFinCofin_boxright_neg h]] <;>
        (rw [evalFinCofin_top]; ext n; simp)
  have hSub : ctAxiomSet ∪ mckAxiomSet ⊆ L_fc := by
    rintro θ (hct | ⟨φ, rfl⟩) V hV
    · rcases hct with ⟨φ, rfl⟩ | ⟨φ, rfl⟩ | ⟨φ, ψ, rfl⟩ | ⟨φ, rfl⟩ | ⟨φ, rfl⟩
      · simp only [axiomT1_def, evalFinCofin_imp, evalFinCofin_top_box, evalFinCofin_bot_dia]
        exact imp_eq_univ_of_subset (nat_valid_T1 _)
      · simp only [axiomT2_def, evalFinCofin_imp, evalFinCofin_bot_box, evalFinCofin_top_dia]
        exact imp_eq_univ_of_subset (nat_valid_T2 _)
      · simp only [axiomLIN_def, evalFinCofin_imp, evalFinCofin_and, evalFinCofin_or,
          evalFinCofin_top_dia]
        exact imp_eq_univ_of_subset (nat_valid_LIN _ _)
      · simp only [axiomCD_def, evalFinCofin_imp, evalFinCofin_top_box, evalFinCofin_top_dia]
        exact imp_eq_univ_of_subset (nat_valid_CD _)
      · simp only [axiomLOB_def, evalFinCofin_imp, evalFinCofin_bot_box]
        exact imp_eq_univ_of_subset (nat_valid_LOB _)
    · simp only [axiomMcK_def, evalFinCofin_imp, evalFinCofin_top_box, evalFinCofin_top_dia]
      exact imp_eq_univ_of_subset (nat_valid_McK (isFinCofin_evalFinCofin hV φ))
  refine isConsistentLogic_iff.mpr fun hbot ↦ ?_
  have hempty : (∅ : Set ℕ) = Set.univ :=
    regJoin_minimal hNormal.isRegular (logicCK_subset hNormal) hSub hbot
      (fun _ ↦ ∅) (fun _ ↦ isFinCofin_empty)
  exact absurd (hempty ▸ Set.mem_univ 0) (Set.notMem_empty (0 : ℕ))

private def isTopBotModal : Fm → Bool
  | .var _ | .bot => true
  | .neg φ => isTopBotModal φ
  | .or φ ψ => isTopBotModal φ && isTopBotModal ψ
  | .boxright φ ψ => (decide (φ = .top) || decide (φ = .bot)) && isTopBotModal ψ

private theorem nbhdValidates_at {F : CondNeighborhoodFrame.{u}} {φ : Fm}
    (h : φ ∈ F.logic) (M : CondNeighborhoodModel F) (w : F.World) : M.satisfies w φ :=
  CondNeighborhoodModel.validates_iff.mp
    (CondNeighborhoodFrame.validates_iff.mp (F.mem_logic_iff.mp h) M) w

/-- No conditional neighborhood frame (even without assuming regularity or normality of the frame)
has a logic containing `logicCKThom`. -/
theorem not_logicCKThom_subset_neighborhoodFrame_logic (F : CondNeighborhoodFrame.{u}) :
    ¬ (logicCKThom ⊆ F.logic) := by
  intro hSub
  have hCK : logicCK ⊆ F.logic := (subset_regJoin_left logicCK _).trans hSub
  have hAx : ctAxiomSet ∪ mckAxiomSet ⊆ F.logic := (subset_regJoin_right logicCK _).trans hSub
  let boxTop : Set F.World → Set F.World := fun X ↦ {w : F.World | X ∈ F.nbhd w Set.univ}
  let diaTop : Set F.World → Set F.World := fun X ↦ {w : F.World | Xᶜ ∉ F.nbhd w Set.univ}
  let boxBot : Set F.World → Set F.World := fun X ↦ {w : F.World | X ∈ F.nbhd w ∅}
  let diaBot : Set F.World → Set F.World := fun X ↦ {w : F.World | Xᶜ ∉ F.nbhd w ∅}
  have hMonoNbhd : ∀ (θ : Fm) {X Y : Set F.World}, X ⊆ Y → ∀ w : F.World,
      X ∈ F.nbhd w ((⟨fun p ↦ if p = 0 then X else Y⟩ : CondNeighborhoodModel F).truthSet θ) →
      Y ∈ F.nbhd w ((⟨fun p ↦ if p = 0 then X else Y⟩ : CondNeighborhoodModel F).truthSet θ) := by
    intro θ X Y hXY w hw
    let M : CondNeighborhoodModel F := ⟨fun p ↦ if p = 0 then X else Y⟩
    have hsat := nbhdValidates_at (hCK (isSemiregular_logicCK.cm θ (.var 0) (.var 1))) M w
    rw [axiomCM_def] at hsat
    simp only [CondNeighborhoodModel.satisfies_imp, CondNeighborhoodModel.satisfies_boxright,
      CondNeighborhoodModel.satisfies_and, CondNeighborhoodModel.truthSet_and,
      CondNeighborhoodModel.truthSet_var] at hsat
    have h0 : M.val 0 = X := by simp [M]
    have h1 : M.val 1 = Y := by simp [M]
    rw [h0, h1, Set.inter_eq_left.mpr hXY] at hsat
    exact (hsat hw).2
  have hMonoBoxTop : ∀ {X Y : Set F.World}, X ⊆ Y → boxTop X ⊆ boxTop Y := fun hXY w hw ↦ by
    have h := hMonoNbhd .top hXY w; rw [CondNeighborhoodModel.truthSet_top] at h; exact h hw
  have hMonoBoxBot : ∀ {X Y : Set F.World}, X ⊆ Y → boxBot X ⊆ boxBot Y := fun hXY w hw ↦ by
    have h := hMonoNbhd .bot hXY w; rw [CondNeighborhoodModel.truthSet_bot] at h; exact h hw
  have hMonoDiaTop : ∀ {X Y : Set F.World}, X ⊆ Y → diaTop X ⊆ diaTop Y :=
    fun hXY _ hw hYc ↦ hw (hMonoBoxTop (Set.compl_subset_compl.mpr hXY) hYc)
  have hMonoDiaBot : ∀ {X Y : Set F.World}, X ⊆ Y → diaBot X ⊆ diaBot Y :=
    fun hXY _ hw hYc ↦ hw (hMonoBoxBot (Set.compl_subset_compl.mpr hXY) hYc)
  have hUnitT1 : ∀ X : Set F.World, X ⊆ boxTop (diaBot X) := fun X w hw ↦ by
    have hsat := nbhdValidates_at (hAx (Or.inl (axiomT1_mem_ctAxiomSet (.var 0)))) ⟨fun _ ↦ X⟩ w
    rw [axiomT1_def] at hsat
    simp only [CondNeighborhoodModel.satisfies_imp, CondNeighborhoodModel.satisfies_box,
      CondNeighborhoodModel.truthSet_dia, CondNeighborhoodModel.truthSet_top,
      CondNeighborhoodModel.truthSet_bot, CondNeighborhoodModel.satisfies_var,
      CondNeighborhoodModel.truthSet_var] at hsat
    exact hsat hw
  have hUnitT2 : ∀ X : Set F.World, X ⊆ boxBot (diaTop X) := fun X w hw ↦ by
    have hsat := nbhdValidates_at (hAx (Or.inl (axiomT2_mem_ctAxiomSet (.var 0)))) ⟨fun _ ↦ X⟩ w
    rw [axiomT2_def] at hsat
    simp only [CondNeighborhoodModel.satisfies_imp, CondNeighborhoodModel.satisfies_box,
      CondNeighborhoodModel.truthSet_dia, CondNeighborhoodModel.truthSet_top,
      CondNeighborhoodModel.truthSet_bot, CondNeighborhoodModel.satisfies_var,
      CondNeighborhoodModel.truthSet_var] at hsat
    exact hsat hw
  have hCounitTop : ∀ Y : Set F.World, diaBot (boxTop Y) ⊆ Y := fun Y w hw ↦ by
    by_contra hwY; have heq : diaTop Yᶜ = (boxTop Y)ᶜ := by ext u; simp [diaTop, boxTop]
    exact hw (heq ▸ hUnitT2 Yᶜ hwY)
  have hCounitBot : ∀ Y : Set F.World, diaTop (boxBot Y) ⊆ Y := fun Y w hw ↦ by
    by_contra hwY; have heq : diaBot Yᶜ = (boxBot Y)ᶜ := by ext u; simp [diaBot, boxBot]
    exact hw (heq ▸ hUnitT1 Yᶜ hwY)
  have hNbhdTop : ∀ (w : F.World) (Y : Set F.World), Y ∈ F.nbhd w Set.univ ↔ diaBot {w} ⊆ Y :=
    fun w Y ↦ ⟨fun hY ↦ (hMonoDiaBot (Set.singleton_subset_iff.mpr hY)).trans (hCounitTop Y),
      fun hsub ↦ ((hUnitT1 {w}).trans (hMonoBoxTop hsub)) (Set.mem_singleton w)⟩
  have hNbhdBot : ∀ (w : F.World) (Y : Set F.World), Y ∈ F.nbhd w ∅ ↔ diaTop {w} ⊆ Y :=
    fun w Y ↦ ⟨fun hY ↦ (hMonoDiaTop (Set.singleton_subset_iff.mpr hY)).trans (hCounitBot Y),
      fun hsub ↦ ((hUnitT2 {w}).trans (hMonoBoxBot hsub)) (Set.mem_singleton w)⟩
  let F_sel : FormulaSelectionFrame.{u} :=
    ⟨F.World, F.nonempty_world, fun w φ ↦ if φ = .top then diaBot {w} else diaTop {w}⟩
  have hAgree : ∀ (V : PropVar → Set F.World) {φ : Fm}, isTopBotModal φ = true →
      (⟨V⟩ : CondNeighborhoodModel F).truthSet φ =
        (⟨V⟩ : FormulaSelectionModel F_sel).truthSet φ := by
    intro V φ hφ
    induction φ with
    | var _ | bot => simp
    | neg _ ih => simp [ih hφ]
    | or _ _ ih₁ ih₂ =>
      simp only [isTopBotModal, Bool.and_eq_true] at hφ; simp [ih₁ hφ.1, ih₂ hφ.2]
    | boxright _ _ _ ihβ =>
      simp only [isTopBotModal, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hφ
      rcases hφ with ⟨rfl | rfl, hβ⟩
      · simp only [CondNeighborhoodModel.truthSet_boxright, CondNeighborhoodModel.truthSet_top,
          FormulaSelectionModel.truthSet_boxright, ihβ hβ, F_sel, ite_true]
        ext w; exact hNbhdTop w _
      · simp only [CondNeighborhoodModel.truthSet_boxright, CondNeighborhoodModel.truthSet_bot,
          FormulaSelectionModel.truthSet_boxright, ihβ hβ, F_sel,
          ite_eq_right_iff.mpr (fun h ↦ (CondFormula.bot_ne_top h).elim)]
        ext w; exact hNbhdBot w _
  have hTransfer : ∀ {φ : Fm}, isTopBotModal φ = true → φ ∈ F.logic → F_sel.Validates φ := by
    intro φ hmod hmem; rw [FormulaSelectionFrame.validates_iff]; intro M
    rw [FormulaSelectionModel.validates_iff_truthSet_eq_univ, ← hAgree M.val hmod,
      ← CondNeighborhoodModel.validates_iff_truthSet_eq_univ]
    exact CondNeighborhoodFrame.validates_iff.mp (F.mem_logic_iff.mp hmem) ⟨M.val⟩
  have hTense : F_sel.IsTenseFrame :=
    F_sel.isTenseFrame_of_validates_axioms
      (hTransfer (by simp [axiomT1_def, CondFormula.imp_def, CondFormula.box_def,
        CondFormula.dia_def, isTopBotModal]) (hAx (Or.inl (axiomT1_mem_ctAxiomSet (.var 0)))))
      (hTransfer (by simp [axiomT2_def, CondFormula.imp_def, CondFormula.box_def,
        CondFormula.dia_def, isTopBotModal]) (hAx (Or.inl (axiomT2_mem_ctAxiomSet (.var 0)))))
      (hTransfer (by simp [axiomLIN_def, CondFormula.imp_def, CondFormula.and_def,
        CondFormula.dia_def, isTopBotModal])
        (hAx (Or.inl (axiomLIN_mem_ctAxiomSet (.var 0) (.var 1)))))
      (hTransfer (by simp [axiomCD_def, CondFormula.imp_def, CondFormula.box_def,
        CondFormula.dia_def, isTopBotModal]) (hAx (Or.inl (axiomCD_mem_ctAxiomSet (.var 0)))))
      (hTransfer (by simp [axiomLOB_def, CondFormula.imp_def, CondFormula.box_def,
        isTopBotModal]) (hAx (Or.inl (axiomLOB_mem_ctAxiomSet (.var 0)))))
  exact not_validates_axiomMcK_of_isTenseFrame hTense
    (hTransfer (by simp [axiomMcK_def, CondFormula.imp_def, CondFormula.box_def,
      CondFormula.dia_def, isTopBotModal]) (hAx (Or.inr (axiomMcK_mem_mckAxiomSet (.var 0)))))

/-- No proposition selection frame has a logic containing `logicCKThom`. -/
theorem not_logicCKThom_subset_propSelectionFrame_logic (F : PropSelectionFrame.{u}) :
    ¬ (logicCKThom ⊆ F.logic) := fun hSub ↦
  not_logicCKThom_subset_neighborhoodFrame_logic F.toNeighborhoodFrame
    (F.logic_toNeighborhoodFrame.symm ▸ hSub)

/-- Counterexample to the unamended global neighborhood-frame claim for regular conditional logics:
there exists a consistent regular conditional logic `L` such that no conditional neighborhood frame
validates `L`. -/
theorem exists_consistent_regular_no_neighborhoodFrame :
    ∃ L : Set Fm, IsRegular L ∧ IsConsistentLogic L ∧
      ∀ F : CondNeighborhoodFrame.{u}, ¬ (L ⊆ F.logic) :=
  ⟨logicCKThom, isRegular_logicCKThom, isConsistentLogic_logicCKThom,
    not_logicCKThom_subset_neighborhoodFrame_logic⟩

/-- Counterexample to the unamended global proposition-selection-frame claim for normal conditional
logics: there exists a consistent normal conditional logic `L` such that no proposition selection
frame validates `L`. -/
theorem exists_consistent_normal_no_propSelectionFrame :
    ∃ L : Set Fm, IsNormal L ∧ IsConsistentLogic L ∧
      ∀ F : PropSelectionFrame.{u}, ¬ (L ⊆ F.logic) :=
  ⟨logicCKThom, isNormal_logicCKThom, isConsistentLogic_logicCKThom,
    not_logicCKThom_subset_propSelectionFrame_logic⟩

end Papers.arxiv_2607_21320
