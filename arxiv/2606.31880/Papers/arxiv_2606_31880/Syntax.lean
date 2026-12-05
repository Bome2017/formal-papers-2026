module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
John Harding and Ilya Shapirovsky, "On Modal Logics of Connectedness in Metric Spaces",
arXiv:2606.31880, https://arxiv.org/abs/2606.31880, EPTCS 447 (2026), pp. 484-499,
doi:10.4204/EPTCS.447.27. Original paper copyright (c) 2026 John Harding and Ilya Shapirovsky,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Order.Bounds.Defs

/-!
# Polymodal Syntax, Relational Semantics, and Normal Polymodal Logics (`arXiv:2606.31880`)

Foundational polymodal syntax, relational Kripke semantics, and normal polymodal deduction for
John Harding and Ilya Shapirovsky, *On Modal Logics of Connectedness in Metric Spaces*
(`arXiv:2606.31880`):

- Polymodal syntax `PolyFormula ι P` with primitive $\bot$, $\to$, and $\Diamond_i$, derived
  connectives and dual boxes $\Box_i \varphi := \neg \Diamond_i \neg \varphi$, substitutions
  (`PolyFormula.subst`, `PolyFormula.substSingle`), modality renaming (`PolyFormula.mapMod`),
  subformula closure (`PolyFormula.subformulaSet`, `IsSubClosed`), modal-index support
  (`PolyFormula.modalIndices`), and iterated diamonds (`PolyFormula.diaList`).
- Relational semantics (`Satisfies`, `ValidInModel`, `ValidOnFrame`, `ValidSetOnFrame`,
  `SatisfiableOnFrame`, `relComp`, `relConv`, `relList`, `IsPMorphism`).
- Classical tautologies (`IsTautology`), normal polymodal deduction (`Derives`, `NormalLogicGen`,
  `logicAdd`, `IsNormalLogic`, `Consistent`), derived modal laws (`dia_mono`, `box_mono`,
  `dia_or`, `dia_bot`, `diaList_mono`), `soundness_of_validOnFrame`, and `derives_mapMod`.

## Main declarations

- `PolyFormula`, `PolyFormula.neg`, `PolyFormula.top`, `PolyFormula.or`, `PolyFormula.and`,
  `PolyFormula.iff`, `PolyFormula.box`, `PolyFormula.subst`, `PolyFormula.substSingle`,
  `PolyFormula.mapMod`, `PolyFormula.subformulaSet`, `IsSubClosed`, `PolyFormula.modalIndices`,
  `PolyFormula.diaList`.
- `Satisfies`, `ValidInModel`, `ValidOnFrame`, `ValidSetOnFrame`, `SatisfiableOnFrame`,
  `relComp`, `relConv`, `relList`, `satisfies_diaList_iff`, `IsPMorphism`,
  `IsPMorphism.satisfies_iff`, `IsPMorphism.validOnFrame_of_surjective`.
- `IsTautology`, `Derives`, `NormalLogicGen`, `logicAdd`, `IsNormalLogic`, `Consistent`,
  `dia_mono`, `box_mono`, `dia_or`, `dia_bot`, `diaList_mono`, `soundness_of_validOnFrame`,
  `derives_mapMod`.

## Source correspondence

- `sections/2-AxAndMod.tex`:
  `\label{sec:syn-mod-conn}` (`PolyFormula`, `logicAdd`, `PolyFormula.diaList`,
  `NormalLogicGen`, `IsNormalLogic`).

## Formalization Notes

None.
-/

@[expose] public section

namespace MetricModalLogic

section PolymodalSyntax

/-- Formulas of polymodal propositional logic over modality index type `ι` and propositional
variable type `P`, built from variables, $\bot$, $\to$, and $\Diamond_i$. -/
inductive PolyFormula (ι : Type*) (P : Type*) : Type _ where
  /-- Propositional variable $p \in P$. -/
  | var (p : P) : PolyFormula ι P
  /-- Falsum $\bot$. -/
  | bot : PolyFormula ι P
  /-- Material implication $\varphi \to \psi$. -/
  | imp (φ ψ : PolyFormula ι P) : PolyFormula ι P
  /-- Indexed possibility modality $\Diamond_i \varphi$. -/
  | dia (i : ι) (φ : PolyFormula ι P) : PolyFormula ι P
  deriving DecidableEq

namespace PolyFormula

/-- Default formula $\bot$ in `PolyFormula`. -/
instance instInhabited (ι P : Type*) : Inhabited (PolyFormula ι P) := ⟨.bot⟩

/-- `PolyFormula` is nontrivial ($\bot \to \bot \neq \bot$). -/
instance instNontrivial (ι P : Type*) : Nontrivial (PolyFormula ι P) :=
  ⟨⟨.imp .bot .bot, .bot, by rintro ⟨⟩⟩⟩

variable {ι ι₁ ι₂ ι₃ P : Type*}

/-- Classical negation $\neg \varphi := \varphi \to \bot$. -/
def neg (φ : PolyFormula ι P) : PolyFormula ι P := .imp φ .bot
lemma neg_def (φ : PolyFormula ι P) : φ.neg = .imp φ .bot := rfl

/-- Verum $\top := \bot \to \bot$. -/
def top {ι P : Type*} : PolyFormula ι P := .imp .bot .bot
lemma top_def : (.top : PolyFormula ι P) = .imp .bot .bot := rfl

/-- Disjunction $\varphi \lor \psi := \neg \varphi \to \psi$. -/
def or (φ ψ : PolyFormula ι P) : PolyFormula ι P := φ.neg.imp ψ
lemma or_def (φ ψ : PolyFormula ι P) : φ.or ψ = φ.neg.imp ψ := rfl

/-- Conjunction $\varphi \land \psi := \neg (\varphi \to \neg \psi)$. -/
def and (φ ψ : PolyFormula ι P) : PolyFormula ι P := (φ.imp ψ.neg).neg
lemma and_def (φ ψ : PolyFormula ι P) : φ.and ψ = (φ.imp ψ.neg).neg := rfl

/-- Biconditional $\varphi \leftrightarrow \psi := (\varphi \to \psi) \land (\psi \to \varphi)$. -/
def iff (φ ψ : PolyFormula ι P) : PolyFormula ι P := (φ.imp ψ).and (ψ.imp φ)
lemma iff_def (φ ψ : PolyFormula ι P) : φ.iff ψ = (φ.imp ψ).and (ψ.imp φ) := rfl

/-- Dual necessity modality $\Box_i \varphi := \neg \Diamond_i \neg \varphi$. -/
def box (i : ι) (φ : PolyFormula ι P) : PolyFormula ι P := (PolyFormula.dia i φ.neg).neg
lemma box_def (i : ι) (φ : PolyFormula ι P) :
    PolyFormula.box i φ = (PolyFormula.dia i φ.neg).neg := rfl

/-- Simultaneous propositional variable substitution $\varphi[p \mapsto \sigma(p)]$. -/
def subst (σ : P → PolyFormula ι P) : PolyFormula ι P → PolyFormula ι P
  | .var p => σ p | .bot => .bot
  | .imp φ ψ => .imp (subst σ φ) (subst σ ψ) | .dia i φ => .dia i (subst σ φ)

lemma subst_def (σ : P → PolyFormula ι P) (φ : PolyFormula ι P) :
    φ.subst σ = match φ with
      | .var p => σ p | .bot => .bot
      | .imp ψ χ => .imp (ψ.subst σ) (χ.subst σ) | .dia i ψ => .dia i (ψ.subst σ) := by
  cases φ <;> rfl

section SubstSimp
variable {σ : P → PolyFormula ι P}
@[simp, grind =] theorem subst_var (p : P) : (var p).subst σ = σ p := rfl
@[simp, grind =] theorem subst_bot : (bot : PolyFormula ι P).subst σ = .bot := rfl
@[simp, grind =] theorem subst_imp (φ ψ : PolyFormula ι P) :
    (imp φ ψ).subst σ = .imp (φ.subst σ) (ψ.subst σ) := rfl
@[simp, grind =] theorem subst_dia (i : ι) (φ : PolyFormula ι P) :
    (dia i φ).subst σ = .dia i (φ.subst σ) := rfl
@[simp, grind =] theorem subst_neg (φ : PolyFormula ι P) :
    φ.neg.subst σ = (φ.subst σ).neg := rfl
@[simp, grind =] theorem subst_top : (top : PolyFormula ι P).subst σ = .top := rfl
@[simp, grind =] theorem subst_or (φ ψ : PolyFormula ι P) :
    (φ.or ψ).subst σ = (φ.subst σ).or (ψ.subst σ) := rfl
@[simp, grind =] theorem subst_and (φ ψ : PolyFormula ι P) :
    (φ.and ψ).subst σ = (φ.subst σ).and (ψ.subst σ) := rfl
@[simp, grind =] theorem subst_iff (φ ψ : PolyFormula ι P) :
    (φ.iff ψ).subst σ = (φ.subst σ).iff (ψ.subst σ) := rfl
@[simp, grind =] theorem subst_box (i : ι) (φ : PolyFormula ι P) :
    (box i φ).subst σ = .box i (φ.subst σ) := rfl
end SubstSimp
@[simp, grind =] theorem subst_var_id (φ : PolyFormula ι P) :
    φ.subst PolyFormula.var = φ := by induction φ <;> simp_all
@[simp, grind =] theorem subst_comp (σ τ : P → PolyFormula ι P) (φ : PolyFormula ι P) :
    (φ.subst σ).subst τ = φ.subst (fun p ↦ (σ p).subst τ) := by induction φ <;> simp_all

/-- Single-variable substitution $\varphi[p \mapsto \gamma]$. -/
noncomputable def substSingle (φ : PolyFormula ι P) (p : P)
    (γ : PolyFormula ι P) : PolyFormula ι P :=
  φ.subst (fun q ↦ by classical exact if q = p then γ else .var q)

lemma substSingle_def (φ : PolyFormula ι P) (p : P) (γ : PolyFormula ι P) :
    φ.substSingle p γ = φ.subst (fun q ↦ by classical exact if q = p then γ else .var q) := rfl

section SubstSingleSimp
variable {p : P} {γ : PolyFormula ι P}
@[simp, grind =] theorem substSingle_var_self : (var p).substSingle p γ = γ := by
  classical simp [substSingle_def]
@[simp] theorem substSingle_var_ne {q : P} (h : q ≠ p) : (var q).substSingle p γ = .var q := by
  classical simp [substSingle_def, h]
@[simp, grind =] theorem substSingle_bot : (bot : PolyFormula ι P).substSingle p γ = .bot := rfl
@[simp, grind =] theorem substSingle_imp (φ ψ : PolyFormula ι P) :
    (imp φ ψ).substSingle p γ = .imp (φ.substSingle p γ) (ψ.substSingle p γ) := rfl
@[simp, grind =] theorem substSingle_dia (i : ι) (φ : PolyFormula ι P) :
    (dia i φ).substSingle p γ = .dia i (φ.substSingle p γ) := rfl
@[simp, grind =] theorem substSingle_neg (φ : PolyFormula ι P) :
    φ.neg.substSingle p γ = (φ.substSingle p γ).neg := rfl
@[simp, grind =] theorem substSingle_top : (top : PolyFormula ι P).substSingle p γ = .top := rfl
@[simp, grind =] theorem substSingle_or (φ ψ : PolyFormula ι P) :
    (φ.or ψ).substSingle p γ = (φ.substSingle p γ).or (ψ.substSingle p γ) := rfl
@[simp, grind =] theorem substSingle_and (φ ψ : PolyFormula ι P) :
    (φ.and ψ).substSingle p γ = (φ.substSingle p γ).and (ψ.substSingle p γ) := rfl
@[simp, grind =] theorem substSingle_iff (φ ψ : PolyFormula ι P) :
    (φ.iff ψ).substSingle p γ = (φ.substSingle p γ).iff (ψ.substSingle p γ) := rfl
@[simp, grind =] theorem substSingle_box (i : ι) (φ : PolyFormula ι P) :
    (box i φ).substSingle p γ = .box i (φ.substSingle p γ) := rfl
@[simp] theorem substSingle_self (φ : PolyFormula ι P) : φ.substSingle p (.var p) = φ := by
  induction φ with | var q => by_cases h : q = p <;> simp [h] | _ => simp_all
end SubstSingleSimp

/-- Functorial renaming of modality indices along $f : \iota_1 \to \iota_2$. -/
def mapMod (f : ι₁ → ι₂) : PolyFormula ι₁ P → PolyFormula ι₂ P
  | .var p => .var p | .bot => .bot
  | .imp φ ψ => .imp (mapMod f φ) (mapMod f ψ) | .dia i φ => .dia (f i) (mapMod f φ)

lemma mapMod_def (f : ι₁ → ι₂) (φ : PolyFormula ι₁ P) :
    φ.mapMod f = match φ with
      | .var p => .var p | .bot => .bot
      | .imp ψ χ => .imp (ψ.mapMod f) (χ.mapMod f) | .dia i ψ => .dia (f i) (ψ.mapMod f) := by
  cases φ <;> rfl

section MapModSimp
variable {f : ι₁ → ι₂}
@[simp, grind =] theorem mapMod_var (p : P) : (var p).mapMod f = .var p := rfl
@[simp, grind =] theorem mapMod_bot : (bot : PolyFormula ι₁ P).mapMod f = .bot := rfl
@[simp, grind =] theorem mapMod_imp (φ ψ : PolyFormula ι₁ P) :
    (imp φ ψ).mapMod f = .imp (φ.mapMod f) (ψ.mapMod f) := rfl
@[simp, grind =] theorem mapMod_dia (i : ι₁) (φ : PolyFormula ι₁ P) :
    (dia i φ).mapMod f = .dia (f i) (φ.mapMod f) := rfl
@[simp, grind =] theorem mapMod_neg (φ : PolyFormula ι₁ P) :
    φ.neg.mapMod f = (φ.mapMod f).neg := rfl
@[simp, grind =] theorem mapMod_top : (top : PolyFormula ι₁ P).mapMod f = .top := rfl
@[simp, grind =] theorem mapMod_or (φ ψ : PolyFormula ι₁ P) :
    (φ.or ψ).mapMod f = (φ.mapMod f).or (ψ.mapMod f) := rfl
@[simp, grind =] theorem mapMod_and (φ ψ : PolyFormula ι₁ P) :
    (φ.and ψ).mapMod f = (φ.mapMod f).and (ψ.mapMod f) := rfl
@[simp, grind =] theorem mapMod_iff (φ ψ : PolyFormula ι₁ P) :
    (φ.iff ψ).mapMod f = (φ.mapMod f).iff (ψ.mapMod f) := rfl
@[simp, grind =] theorem mapMod_box (i : ι₁) (φ : PolyFormula ι₁ P) :
    (box i φ).mapMod f = .box (f i) (φ.mapMod f) := rfl
end MapModSimp
@[simp, grind =] theorem mapMod_id (φ : PolyFormula ι P) : φ.mapMod id = φ := by
  induction φ <;> simp_all
@[simp, grind =] theorem mapMod_comp (f : ι₁ → ι₂) (g : ι₂ → ι₃) (φ : PolyFormula ι₁ P) :
    (φ.mapMod f).mapMod g = φ.mapMod (g ∘ f) := by induction φ <;> simp_all

/-- An injective modality-index map induces an injective map on formulas. -/
theorem mapMod_injective {f : ι₁ → ι₂} (hf : Function.Injective f) :
    Function.Injective (mapMod (P := P) f) := by
  intro φ ψ hEq
  induction φ generalizing ψ with
  | var _ | bot => cases ψ <;> simp_all
  | imp _ _ ih₁ ih₂ =>
    cases ψ with
    | imp _ _ =>
      simp only [mapMod_imp, imp.injEq] at hEq
      exact congrArg₂ imp (ih₁ hEq.1) (ih₂ hEq.2)
    | _ => simp at hEq
  | dia _ _ ih =>
    cases ψ with
    | dia _ _ =>
      simp only [mapMod_dia, dia.injEq] at hEq; exact congrArg₂ dia (hf hEq.1) (ih hEq.2)
    | _ => simp at hEq

/-- Modality-index renaming distributes over propositional substitution. -/
theorem mapMod_subst (f : ι₁ → ι₂) (σ : P → PolyFormula ι₁ P) (φ : PolyFormula ι₁ P) :
    (φ.subst σ).mapMod f = (φ.mapMod f).subst (fun p ↦ (σ p).mapMod f) := by
  induction φ <;> simp_all

/-- Set of all subformulas of a formula $\varphi$. -/
def subformulaSet : PolyFormula ι P → Set (PolyFormula ι P)
  | .var p => {.var p} | .bot => {.bot}
  | .imp φ ψ => insert (.imp φ ψ) (subformulaSet φ ∪ subformulaSet ψ)
  | .dia i φ => insert (.dia i φ) (subformulaSet φ)

lemma subformulaSet_def (φ : PolyFormula ι P) :
    φ.subformulaSet = match φ with
      | .var p => {.var p} | .bot => {.bot}
      | .imp ψ χ => insert (.imp ψ χ) (ψ.subformulaSet ∪ χ.subformulaSet)
      | .dia i ψ => insert (.dia i ψ) ψ.subformulaSet := by cases φ <;> rfl

@[simp, grind =] theorem subformulaSet_var (p : P) :
    (var p : PolyFormula ι P).subformulaSet = {.var p} := rfl
@[simp, grind =] theorem subformulaSet_bot :
    (bot : PolyFormula ι P).subformulaSet = {.bot} := rfl
@[simp, grind =] theorem subformulaSet_imp (φ ψ : PolyFormula ι P) :
    (imp φ ψ).subformulaSet = insert (.imp φ ψ) (φ.subformulaSet ∪ ψ.subformulaSet) := rfl
@[simp, grind =] theorem subformulaSet_dia (i : ι) (φ : PolyFormula ι P) :
    (dia i φ).subformulaSet = insert (.dia i φ) φ.subformulaSet := rfl

/-- Every formula belongs to its own subformula set. -/
theorem self_mem_subformulaSet (φ : PolyFormula ι P) : φ ∈ φ.subformulaSet := by cases φ <;> simp

/-- The subformula set of any formula is finite. -/
theorem finite_subformulaSet (φ : PolyFormula ι P) : φ.subformulaSet.Finite := by
  induction φ with
  | var _ | bot => simp
  | imp _ _ ih₁ ih₂ => exact (ih₁.union ih₂).insert _
  | dia _ _ ih => exact ih.insert _

/-- Set of modality indices occurring in a formula $\varphi$. -/
def modalIndices : PolyFormula ι P → Set ι
  | .var _ => ∅ | .bot => ∅
  | .imp φ ψ => modalIndices φ ∪ modalIndices ψ | .dia i φ => insert i (modalIndices φ)

lemma modalIndices_def (φ : PolyFormula ι P) :
    φ.modalIndices = match φ with
      | .var _ => ∅ | .bot => ∅
      | .imp ψ χ => ψ.modalIndices ∪ χ.modalIndices
      | .dia i ψ => insert i ψ.modalIndices := by cases φ <;> rfl

@[simp, grind =] theorem modalIndices_var (p : P) :
    (var p : PolyFormula ι P).modalIndices = ∅ := rfl
@[simp, grind =] theorem modalIndices_bot : (bot : PolyFormula ι P).modalIndices = ∅ := rfl
@[simp, grind =] theorem modalIndices_imp (φ ψ : PolyFormula ι P) :
    (imp φ ψ).modalIndices = φ.modalIndices ∪ ψ.modalIndices := rfl
@[simp, grind =] theorem modalIndices_dia (i : ι) (φ : PolyFormula ι P) :
    (dia i φ).modalIndices = insert i φ.modalIndices := rfl
@[simp, grind =] theorem modalIndices_neg (φ : PolyFormula ι P) :
    φ.neg.modalIndices = φ.modalIndices := by simp [neg_def]
@[simp, grind =] theorem modalIndices_top : (top : PolyFormula ι P).modalIndices = ∅ := by
  simp [top_def]
@[simp, grind =] theorem modalIndices_or (φ ψ : PolyFormula ι P) :
    (φ.or ψ).modalIndices = φ.modalIndices ∪ ψ.modalIndices := by simp [or_def]
@[simp, grind =] theorem modalIndices_and (φ ψ : PolyFormula ι P) :
    (φ.and ψ).modalIndices = φ.modalIndices ∪ ψ.modalIndices := by simp [and_def]
@[simp, grind =] theorem modalIndices_iff (φ ψ : PolyFormula ι P) :
    (φ.iff ψ).modalIndices = φ.modalIndices ∪ ψ.modalIndices := by simp [iff_def, Set.union_comm]
@[simp, grind =] theorem modalIndices_box (i : ι) (φ : PolyFormula ι P) :
    (box i φ).modalIndices = insert i φ.modalIndices := by simp [box_def]

/-- Every formula uses only finitely many modality indices. -/
theorem finite_modalIndices (φ : PolyFormula ι P) : φ.modalIndices.Finite := by
  induction φ with
  | var _ | bot => simp
  | imp _ _ ih₁ ih₂ => exact ih₁.union ih₂
  | dia _ _ ih => exact ih.insert _

@[simp, grind =] theorem modalIndices_mapMod (f : ι₁ → ι₂) (φ : PolyFormula ι₁ P) :
    (φ.mapMod f).modalIndices = f '' φ.modalIndices := by
  induction φ with
  | var _ | bot => simp
  | imp _ _ ih₁ ih₂ => simp [Set.image_union, ih₁, ih₂]
  | dia _ _ ih => simp [Set.image_insert_eq, ih]

/-- Iterated diamond prefix $\Diamond_{i_1} \cdots \Diamond_{i_m} \varphi$. -/
def diaList : List ι → PolyFormula ι P → PolyFormula ι P
  | [], φ => φ | i :: l, φ => .dia i (diaList l φ)

lemma diaList_def (l : List ι) (φ : PolyFormula ι P) :
    diaList l φ = match l with | [] => φ | i :: tl => .dia i (diaList tl φ) := by
  cases l <;> rfl

@[simp, grind =] theorem diaList_nil (φ : PolyFormula ι P) :
    diaList ([] : List ι) φ = φ := rfl
@[simp, grind =] theorem diaList_cons (i : ι) (l : List ι) (φ : PolyFormula ι P) :
    diaList (i :: l) φ = .dia i (diaList l φ) := rfl
@[simp, grind =] theorem diaList_append (l₁ l₂ : List ι) (φ : PolyFormula ι P) :
    diaList (l₁ ++ l₂) φ = diaList l₁ (diaList l₂ φ) := by
  induction l₁ with | nil => rfl | cons i l₁ ih => simp [ih]
@[simp, grind =] theorem subst_diaList (σ : P → PolyFormula ι P) (l : List ι)
    (φ : PolyFormula ι P) : (diaList l φ).subst σ = diaList l (φ.subst σ) := by
  induction l with | nil => rfl | cons i l ih => simp [ih]
@[simp, grind =] theorem mapMod_diaList (f : ι₁ → ι₂) (l : List ι₁) (φ : PolyFormula ι₁ P) :
    (diaList l φ).mapMod f = diaList (l.map f) (φ.mapMod f) := by
  induction l with | nil => rfl | cons i l ih => simp [ih]
@[simp, grind =] theorem modalIndices_diaList (l : List ι) (φ : PolyFormula ι P) :
    (diaList l φ).modalIndices = {i | i ∈ l} ∪ φ.modalIndices := by
  induction l with | nil => simp | cons i l ih => ext j; simp [ih, or_assoc]

end PolyFormula

section SubformulaClosure

variable {ι P : Type*}

/-- A set of formulas $\Gamma$ is subformula-closed ($\mathrm{Sub}$-closed) if every subformula of
any member of $\Gamma$ belongs to $\Gamma$. -/
def IsSubClosed (Γ : Set (PolyFormula ι P)) : Prop := ∀ ⦃φ⦄, φ ∈ Γ → φ.subformulaSet ⊆ Γ
lemma isSubClosed_def (Γ : Set (PolyFormula ι P)) :
    IsSubClosed Γ = (∀ ⦃φ⦄, φ ∈ Γ → φ.subformulaSet ⊆ Γ) := rfl
@[simp, grind =] theorem isSubClosed_iff {Γ : Set (PolyFormula ι P)} :
    IsSubClosed Γ ↔ ∀ ⦃φ⦄, φ ∈ Γ → φ.subformulaSet ⊆ Γ := Iff.rfl

/-- The subformula set of any formula is subformula-closed. -/
theorem isSubClosed_subformulaSet (φ : PolyFormula ι P) : IsSubClosed φ.subformulaSet := by
  induction φ with
  | var _ | bot =>
    intro ψ hψ χ hχ
    simp only [PolyFormula.subformulaSet_var, PolyFormula.subformulaSet_bot,
      Set.mem_singleton_iff] at hψ
    subst hψ; exact hχ
  | imp _ _ ih₁ ih₂ =>
    intro ψ hψ χ hχ
    simp only [PolyFormula.subformulaSet_imp, Set.mem_insert_iff, Set.mem_union] at hψ
    rcases hψ with rfl | h₁ | h₂
    · exact hχ
    · exact Set.mem_insert_of_mem _ (Or.inl (ih₁ h₁ hχ))
    · exact Set.mem_insert_of_mem _ (Or.inr (ih₂ h₂ hχ))
  | dia _ _ ih =>
    intro ψ hψ χ hχ
    simp only [PolyFormula.subformulaSet_dia, Set.mem_insert_iff] at hψ
    rcases hψ with rfl | h₁
    · exact hχ
    · exact Set.mem_insert_of_mem _ (ih h₁ hχ)

/-- If $\varphi \to \psi$ lies in a subformula-closed set $\Gamma$, then $\varphi \in \Gamma$. -/
theorem IsSubClosed.imp_left {Γ : Set (PolyFormula ι P)} (hΓ : IsSubClosed Γ)
    {φ ψ : PolyFormula ι P} (h : .imp φ ψ ∈ Γ) : φ ∈ Γ :=
  hΓ h (by simp [φ.self_mem_subformulaSet])

/-- If $\varphi \to \psi$ lies in a subformula-closed set $\Gamma$, then $\psi \in \Gamma$. -/
theorem IsSubClosed.imp_right {Γ : Set (PolyFormula ι P)} (hΓ : IsSubClosed Γ)
    {φ ψ : PolyFormula ι P} (h : .imp φ ψ ∈ Γ) : ψ ∈ Γ :=
  hΓ h (by simp [ψ.self_mem_subformulaSet])

/-- If $\Diamond_i \varphi$ lies in a subformula-closed set $\Gamma$, then $\varphi \in \Gamma$. -/
theorem IsSubClosed.dia {Γ : Set (PolyFormula ι P)} (hΓ : IsSubClosed Γ)
    {i : ι} {φ : PolyFormula ι P} (h : .dia i φ ∈ Γ) : φ ∈ Γ :=
  hΓ h (by simp [φ.self_mem_subformulaSet])

/-- If $\neg \varphi$ lies in a subformula-closed set $\Gamma$, then $\varphi \in \Gamma$. -/
theorem IsSubClosed.neg {Γ : Set (PolyFormula ι P)} (hΓ : IsSubClosed Γ)
    {φ : PolyFormula ι P} (h : φ.neg ∈ Γ) : φ ∈ Γ := hΓ.imp_left h

/-- If $\Box_i \varphi$ lies in a subformula-closed set $\Gamma$, then $\Diamond_i \neg \varphi \in
\Gamma$. -/
theorem IsSubClosed.dia_neg_of_box {Γ : Set (PolyFormula ι P)} (hΓ : IsSubClosed Γ)
    {i : ι} {φ : PolyFormula ι P} (h : PolyFormula.box i φ ∈ Γ) : .dia i φ.neg ∈ Γ :=
  hΓ.neg h

/-- If $\Box_i \varphi$ lies in a subformula-closed set $\Gamma$, then $\varphi \in \Gamma$. -/
theorem IsSubClosed.box {Γ : Set (PolyFormula ι P)} (hΓ : IsSubClosed Γ)
    {i : ι} {φ : PolyFormula ι P} (h : PolyFormula.box i φ ∈ Γ) : φ ∈ Γ :=
  hΓ.neg (hΓ.dia (hΓ.dia_neg_of_box h))

/-- Unions of subformula-closed sets are subformula-closed. -/
theorem isSubClosed_union {Γ₁ Γ₂ : Set (PolyFormula ι P)}
    (h₁ : IsSubClosed Γ₁) (h₂ : IsSubClosed Γ₂) : IsSubClosed (Γ₁ ∪ Γ₂) := by
  intro φ hφ
  rcases hφ with hφ₁ | hφ₂
  · exact (h₁ hφ₁).trans Set.subset_union_left
  · exact (h₂ hφ₂).trans Set.subset_union_right

/-- Arbitrary unions of subformula-closed sets are subformula-closed. -/
theorem isSubClosed_iUnion {κ : Sort*} {Γ : κ → Set (PolyFormula ι P)}
    (h : ∀ k, IsSubClosed (Γ k)) : IsSubClosed (⋃ k, Γ k) := by
  intro φ hφ
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hφ
  exact (h k hk).trans (Set.subset_iUnion Γ k)

end SubformulaClosure

end PolymodalSyntax

section RelationalSemantics

variable {ι ι₁ ι₂ P W W₁ W₂ W₃ : Type*}

/-- Tarskian satisfaction relation $(W, R, V), w \models \varphi$ in a polymodal Kripke model. -/
def Satisfies (R : ι → W → W → Prop) (V : P → Set W) (w : W) : PolyFormula ι P → Prop
  | .var p => w ∈ V p | .bot => False
  | .imp φ ψ => Satisfies R V w φ → Satisfies R V w ψ
  | .dia i φ => ∃ v, R i w v ∧ Satisfies R V v φ

lemma satisfies_def (R : ι → W → W → Prop) (V : P → Set W) (w : W) (φ : PolyFormula ι P) :
    Satisfies R V w φ = match φ with
      | .var p => w ∈ V p | .bot => False
      | .imp ψ χ => Satisfies R V w ψ → Satisfies R V w χ
      | .dia i ψ => ∃ v, R i w v ∧ Satisfies R V v ψ := by cases φ <;> rfl

section SatisfiesSimp
variable {R : ι → W → W → Prop} {V : P → Set W} {w : W}
@[simp, grind =] theorem satisfies_var (p : P) : Satisfies R V w (.var p) ↔ w ∈ V p := Iff.rfl
@[simp, grind =] theorem satisfies_bot : Satisfies R V w (.bot : PolyFormula ι P) ↔ False := Iff.rfl
@[simp, grind =] theorem satisfies_imp (φ ψ : PolyFormula ι P) :
    Satisfies R V w (.imp φ ψ) ↔ (Satisfies R V w φ → Satisfies R V w ψ) := Iff.rfl
@[simp, grind =] theorem satisfies_dia (i : ι) (φ : PolyFormula ι P) :
    Satisfies R V w (.dia i φ) ↔ ∃ v, R i w v ∧ Satisfies R V v φ := Iff.rfl
@[simp, grind =] theorem satisfies_neg (φ : PolyFormula ι P) :
    Satisfies R V w φ.neg ↔ ¬ Satisfies R V w φ := Iff.rfl
@[simp, grind =] theorem satisfies_top :
    Satisfies R V w (.top : PolyFormula ι P) ↔ True := by simp [PolyFormula.top_def]
@[simp, grind =] theorem satisfies_or (φ ψ : PolyFormula ι P) :
    Satisfies R V w (φ.or ψ) ↔ Satisfies R V w φ ∨ Satisfies R V w ψ := by
  classical simp [PolyFormula.or_def, imp_iff_not_or]
@[simp, grind =] theorem satisfies_and (φ ψ : PolyFormula ι P) :
    Satisfies R V w (φ.and ψ) ↔ Satisfies R V w φ ∧ Satisfies R V w ψ := by
  classical simp [PolyFormula.and_def]
@[simp, grind =] theorem satisfies_iff (φ ψ : PolyFormula ι P) :
    Satisfies R V w (φ.iff ψ) ↔ (Satisfies R V w φ ↔ Satisfies R V w ψ) := by
  simp [PolyFormula.iff_def, iff_iff_implies_and_implies]
@[simp, grind =] theorem satisfies_box (i : ι) (φ : PolyFormula ι P) :
    Satisfies R V w (.box i φ) ↔ ∀ v, R i w v → Satisfies R V v φ := by
  classical simp [PolyFormula.box_def]
end SatisfiesSimp

/-- Satisfaction of a substituted formula equals satisfaction under the induced valuation. -/
theorem satisfies_subst (R : ι → W → W → Prop) (V : P → Set W) (w : W)
    (σ : P → PolyFormula ι P) (φ : PolyFormula ι P) :
    Satisfies R V w (φ.subst σ) ↔ Satisfies R (fun p ↦ {u | Satisfies R V u (σ p)}) w φ := by
  induction φ generalizing w with
  | var _ | bot => simp
  | imp φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | dia i φ ih =>
    simp only [PolyFormula.subst_dia, satisfies_dia]
    exact exists_congr fun v ↦ and_congr_right fun _ ↦ ih v

/-- Satisfaction under modality renaming `f` coincides with satisfaction along `fun i ↦ R (f i)`.
-/
theorem satisfies_mapMod (f : ι₁ → ι₂) (R : ι₂ → W → W → Prop) (V : P → Set W) (w : W)
    (φ : PolyFormula ι₁ P) : Satisfies R V w (φ.mapMod f) ↔ Satisfies (fun i ↦ R (f i)) V w φ := by
  induction φ generalizing w with
  | var _ | bot => simp
  | imp φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | dia i φ ih =>
    simp only [PolyFormula.mapMod_dia, satisfies_dia]
    exact exists_congr fun v ↦ and_congr_right fun _ ↦ ih v

/-- Two Kripke frames agreeing on `φ.modalIndices` agree on `Satisfies` for `φ`. -/
theorem satisfies_congr_modalIndices {R₁ R₂ : ι → W → W → Prop} {φ : PolyFormula ι P}
    (hR : ∀ i ∈ φ.modalIndices, R₁ i = R₂ i) (V : P → Set W) (w : W) :
    Satisfies R₁ V w φ ↔ Satisfies R₂ V w φ := by
  induction φ generalizing w with
  | var _ | bot => simp
  | imp φ ψ ih₁ ih₂ =>
    simp [ih₁ (fun i hi ↦ hR i (Or.inl hi)), ih₂ (fun i hi ↦ hR i (Or.inr hi))]
  | dia i φ ih =>
    have hi : R₁ i = R₂ i := hR i (Set.mem_insert i _)
    simp only [satisfies_dia, hi]
    exact exists_congr fun v ↦ and_congr_right fun _ ↦
      ih (fun j hj ↦ hR j (Set.mem_insert_of_mem i hj)) v

/-- Model validity $(W, R, V) \models \varphi$: $\varphi$ holds at every world $w \in W$. -/
def ValidInModel (R : ι → W → W → Prop) (V : P → Set W) (φ : PolyFormula ι P) : Prop :=
  ∀ w, Satisfies R V w φ
lemma validInModel_def (R : ι → W → W → Prop) (V : P → Set W) (φ : PolyFormula ι P) :
    ValidInModel R V φ = ∀ w, Satisfies R V w φ := rfl
@[simp, grind =] theorem validInModel_iff {R : ι → W → W → Prop} {V : P → Set W}
    {φ : PolyFormula ι P} : ValidInModel R V φ ↔ ∀ w, Satisfies R V w φ := Iff.rfl

/-- Frame validity $(W, R) \models \varphi$: $\varphi$ holds in every model over $(W, R)$. -/
def ValidOnFrame (R : ι → W → W → Prop) (φ : PolyFormula ι P) : Prop := ∀ V, ValidInModel R V φ
lemma validOnFrame_def (R : ι → W → W → Prop) (φ : PolyFormula ι P) :
    ValidOnFrame R φ = ∀ V, ValidInModel R V φ := rfl
@[simp, grind =] theorem validOnFrame_iff {R : ι → W → W → Prop} {φ : PolyFormula ι P} :
    ValidOnFrame R φ ↔ ∀ V w, Satisfies R V w φ := Iff.rfl

/-- Frame validity of a set of formulas $L$ on a frame $(W, R)$. -/
def ValidSetOnFrame (R : ι → W → W → Prop) (L : Set (PolyFormula ι P)) : Prop :=
  ∀ φ ∈ L, ValidOnFrame R φ
lemma validSetOnFrame_def (R : ι → W → W → Prop) (L : Set (PolyFormula ι P)) :
    ValidSetOnFrame R L = ∀ φ ∈ L, ValidOnFrame R φ := rfl
@[simp, grind =] theorem validSetOnFrame_iff {R : ι → W → W → Prop} {L : Set (PolyFormula ι P)} :
    ValidSetOnFrame R L ↔ ∀ φ ∈ L, ValidOnFrame R φ := Iff.rfl

/-- Satisfiability of a formula $\varphi$ on a frame $(W, R)$ in some model and world. -/
def SatisfiableOnFrame (R : ι → W → W → Prop) (φ : PolyFormula ι P) : Prop :=
  ∃ V w, Satisfies R V w φ
lemma satisfiableOnFrame_def (R : ι → W → W → Prop) (φ : PolyFormula ι P) :
    SatisfiableOnFrame R φ = ∃ V w, Satisfies R V w φ := rfl
@[simp, grind =] theorem satisfiableOnFrame_iff {R : ι → W → W → Prop} {φ : PolyFormula ι P} :
    SatisfiableOnFrame R φ ↔ ∃ V w, Satisfies R V w φ := Iff.rfl

/-- Relational composition $R \circ S$ on $W$. -/
def relComp (R S : W → W → Prop) : W → W → Prop := fun x y ↦ ∃ z, R x z ∧ S z y
lemma relComp_def (R S : W → W → Prop) : relComp R S = fun x y ↦ ∃ z, R x z ∧ S z y := rfl
@[simp, grind =] theorem relComp_iff {R S : W → W → Prop} {x y : W} :
    relComp R S x y ↔ ∃ z, R x z ∧ S z y := Iff.rfl

/-- Relational converse $R^{-1}$ on $W$. -/
def relConv (R : W → W → Prop) : W → W → Prop := fun x y ↦ R y x
lemma relConv_def (R : W → W → Prop) : relConv R = fun x y ↦ R y x := rfl
@[simp, grind =] theorem relConv_iff {R : W → W → Prop} {x y : W} :
    relConv R x y ↔ R y x := Iff.rfl

/-- Composition of accessibility relations along a list of modality indices (`Eq` on `[]`). -/
def relList (R : ι → W → W → Prop) : List ι → W → W → Prop
  | [] => Eq | i :: l => relComp (R i) (relList R l)
lemma relList_def (R : ι → W → W → Prop) (l : List ι) :
    relList R l = match l with | [] => Eq | i :: tl => relComp (R i) (relList R tl) := by
  cases l <;> rfl
@[simp, grind =] theorem relList_nil (R : ι → W → W → Prop) : relList R [] = Eq := rfl
@[simp, grind =] theorem relList_cons (R : ι → W → W → Prop) (i : ι) (l : List ι) :
    relList R (i :: l) = relComp (R i) (relList R l) := rfl

/-- Relational list composition commutes with list concatenation. -/
@[simp, grind =] theorem relList_append (R : ι → W → W → Prop) (l₁ l₂ : List ι) :
    relList R (l₁ ++ l₂) = relComp (relList R l₁) (relList R l₂) := by
  induction l₁ with
  | nil => funext x y; apply propext; simp
  | cons i l₁ ih =>
    funext x y; apply propext
    simp only [List.cons_append, relList_cons, relComp_iff, ih]
    exact ⟨fun ⟨z, hz, u, hu, hy⟩ ↦ ⟨u, ⟨z, hz, hu⟩, hy⟩,
      fun ⟨u, ⟨z, hz, hu⟩, hy⟩ ↦ ⟨z, hz, u, hu, hy⟩⟩

/-- Satisfaction of `PolyFormula.diaList l φ` reduces to `relList R l`-reachability of `φ`. -/
@[simp, grind =] theorem satisfies_diaList_iff {R : ι → W → W → Prop} {V : P → Set W} {w : W}
    (l : List ι) (φ : PolyFormula ι P) :
    Satisfies R V w (PolyFormula.diaList l φ) ↔ ∃ v, relList R l w v ∧ Satisfies R V v φ := by
  induction l generalizing w with
  | nil => simp
  | cons i l ih =>
    simp only [PolyFormula.diaList_cons, satisfies_dia, ih, relList_cons, relComp_iff]
    exact ⟨fun ⟨z, hz, v, hv, hsat⟩ ↦ ⟨v, ⟨z, hz, hv⟩, hsat⟩,
      fun ⟨v, ⟨z, hz, hv⟩, hsat⟩ ↦ ⟨z, hz, v, hv, hsat⟩⟩

/-- Polymodal $p$-morphism $f : (W_1, R_1) \to (W_2, R_2)$ (forth and back for all $i$). -/
def IsPMorphism (R₁ : ι → W₁ → W₁ → Prop) (R₂ : ι → W₂ → W₂ → Prop) (f : W₁ → W₂) : Prop :=
  (∀ i w v, R₁ i w v → R₂ i (f w) (f v)) ∧ (∀ i w u, R₂ i (f w) u → ∃ v, R₁ i w v ∧ f v = u)
lemma isPMorphism_def (R₁ : ι → W₁ → W₁ → Prop) (R₂ : ι → W₂ → W₂ → Prop) (f : W₁ → W₂) :
    IsPMorphism R₁ R₂ f = ((∀ i w v, R₁ i w v → R₂ i (f w) (f v)) ∧
      (∀ i w u, R₂ i (f w) u → ∃ v, R₁ i w v ∧ f v = u)) := rfl
@[simp, grind =] theorem isPMorphism_iff {R₁ : ι → W₁ → W₁ → Prop} {R₂ : ι → W₂ → W₂ → Prop}
    {f : W₁ → W₂} : IsPMorphism R₁ R₂ f ↔ (∀ i w v, R₁ i w v → R₂ i (f w) (f v)) ∧
      (∀ i w u, R₂ i (f w) u → ∃ v, R₁ i w v ∧ f v = u) := Iff.rfl
lemma IsPMorphism.forth {R₁ : ι → W₁ → W₁ → Prop} {R₂ : ι → W₂ → W₂ → Prop} {f : W₁ → W₂}
    (hf : IsPMorphism R₁ R₂ f) {i : ι} {w v : W₁} (h : R₁ i w v) : R₂ i (f w) (f v) := hf.1 i w v h
lemma IsPMorphism.back {R₁ : ι → W₁ → W₁ → Prop} {R₂ : ι → W₂ → W₂ → Prop} {f : W₁ → W₂}
    (hf : IsPMorphism R₁ R₂ f) {i : ι} {w : W₁} {u : W₂} (h : R₂ i (f w) u) :
    ∃ v, R₁ i w v ∧ f v = u := hf.2 i w u h

/-- The identity map is a $p$-morphism on every polymodal frame. -/
theorem isPMorphism_id (R : ι → W → W → Prop) : IsPMorphism R R id :=
  ⟨fun _ _ _ h ↦ h, fun _ _ u h ↦ ⟨u, h, rfl⟩⟩

/-- Composition of polymodal $p$-morphisms. -/
theorem IsPMorphism.comp {R₁ : ι → W₁ → W₁ → Prop} {R₂ : ι → W₂ → W₂ → Prop}
    {R₃ : ι → W₃ → W₃ → Prop} {f : W₁ → W₂} {g : W₂ → W₃}
    (hg : IsPMorphism R₂ R₃ g) (hf : IsPMorphism R₁ R₂ f) : IsPMorphism R₁ R₃ (g ∘ f) := by
  refine ⟨fun i w v h ↦ hg.forth (hf.forth h), fun i w u h ↦ ?_⟩
  obtain ⟨y, hy, rfl⟩ := hg.back h; obtain ⟨v, hv, rfl⟩ := hf.back hy; exact ⟨v, hv, rfl⟩

/-- Polymodal $p$-morphism invariance of formula satisfaction under pulled-back valuations. -/
theorem IsPMorphism.satisfies_iff {R₁ : ι → W₁ → W₁ → Prop} {R₂ : ι → W₂ → W₂ → Prop}
    {f : W₁ → W₂} (hf : IsPMorphism R₁ R₂ f) (V : P → Set W₂) (w : W₁)
    (φ : PolyFormula ι P) : Satisfies R₁ (fun p ↦ f ⁻¹' V p) w φ ↔ Satisfies R₂ V (f w) φ := by
  induction φ generalizing w with
  | var _ | bot => simp
  | imp φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | dia i φ ih =>
    constructor
    · rintro ⟨v, hv, hsat⟩; exact ⟨f v, hf.forth hv, (ih v).mp hsat⟩
    · rintro ⟨u, hu, hsat⟩; obtain ⟨v, hv, rfl⟩ := hf.back hu; exact ⟨v, hv, (ih v).mpr hsat⟩

/-- Surjective polymodal $p$-morphisms preserve frame validity. -/
theorem IsPMorphism.validOnFrame_of_surjective {R₁ : ι → W₁ → W₁ → Prop}
    {R₂ : ι → W₂ → W₂ → Prop} {f : W₁ → W₂} (hf : IsPMorphism R₁ R₂ f)
    (hsurj : Function.Surjective f) {φ : PolyFormula ι P}
    (hvalid : ValidOnFrame R₁ φ) : ValidOnFrame R₂ φ := by
  intro V u; obtain ⟨w, rfl⟩ := hsurj u
  exact (hf.satisfies_iff V w φ).mp (hvalid (fun p ↦ f ⁻¹' V p) w)

end RelationalSemantics

section NormalPolymodalLogics

variable {ι ι₁ ι₂ P W : Type*}

/-- Classical propositional tautology predicate. -/
def IsTautology (φ : PolyFormula ι P) : Prop :=
  ∀ (v : PolyFormula ι P → Bool),
    v .bot = false → (∀ ψ χ, v (.imp ψ χ) = (!(v ψ) || v χ)) → v φ = true
lemma isTautology_def (φ : PolyFormula ι P) :
    IsTautology φ = ∀ (v : PolyFormula ι P → Bool),
      v .bot = false → (∀ ψ χ, v (.imp ψ χ) = (!(v ψ) || v χ)) → v φ = true := rfl
@[simp, grind =] theorem isTautology_iff {φ : PolyFormula ι P} :
    IsTautology φ ↔ ∀ (v : PolyFormula ι P → Bool),
      v .bot = false → (∀ ψ χ, v (.imp ψ χ) = (!(v ψ) || v χ)) → v φ = true := Iff.rfl

/-- Substitution instances of propositional tautologies are propositional tautologies. -/
theorem IsTautology.subst {φ : PolyFormula ι P} (h : IsTautology φ)
    (σ : P → PolyFormula ι P) : IsTautology (φ.subst σ) := fun v hbot himp ↦
  h (fun ψ ↦ v (ψ.subst σ)) hbot (fun ψ χ ↦ himp (ψ.subst σ) (χ.subst σ))

/-- Modality-index renamings of propositional tautologies are propositional tautologies. -/
theorem IsTautology.mapMod {φ : PolyFormula ι₁ P} (h : IsTautology φ)
    (f : ι₁ → ι₂) : IsTautology (φ.mapMod f) := fun v hbot himp ↦
  h (fun ψ ↦ v (ψ.mapMod f)) hbot (fun ψ χ ↦ himp (ψ.mapMod f) (χ.mapMod f))

/-- Every propositional tautology is satisfied at every world of every Kripke model. -/
theorem IsTautology.satisfies {φ : PolyFormula ι P} (h : IsTautology φ)
    (R : ι → W → W → Prop) (V : P → Set W) (w : W) : Satisfies R V w φ := by
  classical
  let v : PolyFormula ι P → Bool := fun ψ ↦ decide (Satisfies R V w ψ)
  have hvbot : v .bot = false := by simp [v]
  have hvimp : ∀ ψ χ, v (.imp ψ χ) = (!(v ψ) || v χ) := fun ψ χ ↦ by
    by_cases hψ : Satisfies R V w ψ <;> by_cases hχ : Satisfies R V w χ <;> simp [v, hψ, hχ]
  simpa [v] using h v hvbot hvimp

/-- Hilbert-style derivability `Derives Ax φ` in the smallest normal polymodal logic generated by
`Ax`, including `modalK`, `nec`, `subst_rule`, and `dia_neg_neg` for primitive $\Diamond$. -/
inductive Derives {ι P : Type*} (Ax : Set (PolyFormula ι P)) : PolyFormula ι P → Prop where
  /-- Axiom rule from `Ax`. -/
  | ax {φ} : φ ∈ Ax → Derives Ax φ
  /-- Propositional tautology axiom schema. -/
  | taut {φ} : IsTautology φ → Derives Ax φ
  /-- Normal distribution axiom $K$ for modality index $i$. -/
  | modalK (i : ι) (φ ψ : PolyFormula ι P) :
      Derives Ax (PolyFormula.imp (.box i (.imp φ ψ)) ((PolyFormula.box i φ).imp (.box i ψ)))
  /-- Modus ponens rule. -/
  | mp {φ ψ} : Derives Ax (.imp φ ψ) → Derives Ax φ → Derives Ax ψ
  /-- Necessitation rule for modality index $i$. -/
  | nec (i : ι) {φ} : Derives Ax φ → Derives Ax (.box i φ)
  /-- Uniform propositional substitution rule. -/
  | subst_rule {φ} (σ : P → PolyFormula ι P) : Derives Ax φ → Derives Ax (φ.subst σ)
  /-- Double-negation congruence under primitive $\Diamond_i$, yielding $\Diamond$/$\Box$ duality.
  -/
  | dia_neg_neg (i : ι) (φ : PolyFormula ι P) :
      Derives Ax ((PolyFormula.dia i φ).iff (.dia i φ.neg.neg))

/-- The normal polymodal logic generated by an axiom set `Ax`. -/
def NormalLogicGen (Ax : Set (PolyFormula ι P)) : Set (PolyFormula ι P) := {φ | Derives Ax φ}
lemma normalLogicGen_def (Ax : Set (PolyFormula ι P)) :
    NormalLogicGen Ax = {φ | Derives Ax φ} := rfl
@[simp, grind =] theorem mem_normalLogicGen_iff {Ax : Set (PolyFormula ι P)}
    {φ : PolyFormula ι P} : φ ∈ NormalLogicGen Ax ↔ Derives Ax φ := Iff.rfl

/-- Extension $L + \varphi$ of a set of formulas $L$ by a formula $\varphi$. -/
def logicAdd (L : Set (PolyFormula ι P)) (φ : PolyFormula ι P) : Set (PolyFormula ι P) :=
  NormalLogicGen (L ∪ {φ})
lemma logicAdd_def (L : Set (PolyFormula ι P)) (φ : PolyFormula ι P) :
    logicAdd L φ = NormalLogicGen (L ∪ {φ}) := rfl
@[simp, grind =] theorem mem_logicAdd_iff {L : Set (PolyFormula ι P)} {φ ψ : PolyFormula ι P} :
    ψ ∈ logicAdd L φ ↔ Derives (L ∪ {φ}) ψ := Iff.rfl

/-- Predicate characterizing normal polymodal logics. -/
def IsNormalLogic (L : Set (PolyFormula ι P)) : Prop :=
  (∀ φ, IsTautology φ → φ ∈ L) ∧
    (∀ i φ ψ, PolyFormula.imp (.box i (.imp φ ψ)) ((PolyFormula.box i φ).imp (.box i ψ)) ∈ L) ∧
    (∀ φ ψ, (.imp φ ψ) ∈ L → φ ∈ L → ψ ∈ L) ∧
    (∀ i φ, φ ∈ L → (.box i φ) ∈ L) ∧
    (∀ φ (σ : P → PolyFormula ι P), φ ∈ L → φ.subst σ ∈ L) ∧
    (∀ i φ, ((PolyFormula.dia i φ).iff (.dia i φ.neg.neg)) ∈ L)

lemma isNormalLogic_def (L : Set (PolyFormula ι P)) :
    IsNormalLogic L =
      ((∀ φ, IsTautology φ → φ ∈ L) ∧
        (∀ i φ ψ, PolyFormula.imp (.box i (.imp φ ψ))
          ((PolyFormula.box i φ).imp (.box i ψ)) ∈ L) ∧
        (∀ φ ψ, (.imp φ ψ) ∈ L → φ ∈ L → ψ ∈ L) ∧
        (∀ i φ, φ ∈ L → (.box i φ) ∈ L) ∧
        (∀ φ (σ : P → PolyFormula ι P), φ ∈ L → φ.subst σ ∈ L) ∧
        (∀ i φ, ((PolyFormula.dia i φ).iff (.dia i φ.neg.neg)) ∈ L)) := rfl

/-- `NormalLogicGen Ax` is always a normal polymodal logic. -/
theorem isNormalLogic_normalLogicGen (Ax : Set (PolyFormula ι P)) :
    IsNormalLogic (NormalLogicGen Ax) :=
  ⟨fun _ h ↦ Derives.taut h, fun i φ ψ ↦ Derives.modalK i φ ψ,
   fun _ _ h₁ h₂ ↦ Derives.mp h₁ h₂, fun i _ h ↦ Derives.nec i h,
   fun _ σ h ↦ Derives.subst_rule σ h, fun i φ ↦ Derives.dia_neg_neg i φ⟩

/-- Every axiom in `Ax` belongs to `NormalLogicGen Ax`. -/
theorem subset_normalLogicGen (Ax : Set (PolyFormula ι P)) : Ax ⊆ NormalLogicGen Ax :=
  fun _ h ↦ Derives.ax h

/-- `NormalLogicGen Ax` is contained in every normal logic containing `Ax`. -/
theorem normalLogicGen_minimal {Ax L : Set (PolyFormula ι P)} (hL : IsNormalLogic L)
    (hAx : Ax ⊆ L) : NormalLogicGen Ax ⊆ L := by
  intro φ hφ
  induction hφ with
  | ax h => exact hAx h
  | taut h => exact hL.1 _ h
  | modalK i φ ψ => exact hL.2.1 i φ ψ
  | mp _ _ ih₁ ih₂ => exact hL.2.2.1 _ _ ih₁ ih₂
  | nec i _ ih => exact hL.2.2.2.1 i _ ih
  | subst_rule σ _ ih => exact hL.2.2.2.2.1 _ σ ih
  | dia_neg_neg i φ => exact hL.2.2.2.2.2 i φ

/-- Characterization of `NormalLogicGen Ax` as the least normal logic containing `Ax`. -/
theorem isLeast_normalLogicGen (Ax : Set (PolyFormula ι P)) :
    IsLeast {L : Set (PolyFormula ι P) | IsNormalLogic L ∧ Ax ⊆ L} (NormalLogicGen Ax) :=
  ⟨⟨isNormalLogic_normalLogicGen Ax, subset_normalLogicGen Ax⟩,
   fun _ hL ↦ normalLogicGen_minimal hL.1 hL.2⟩

/-- `NormalLogicGen` is monotone with respect to axiom inclusion. -/
theorem normalLogicGen_mono {Ax₁ Ax₂ : Set (PolyFormula ι P)} (h : Ax₁ ⊆ Ax₂) :
    NormalLogicGen Ax₁ ⊆ NormalLogicGen Ax₂ :=
  normalLogicGen_minimal (isNormalLogic_normalLogicGen Ax₂) (h.trans (subset_normalLogicGen Ax₂))

/-- `NormalLogicGen` is idempotent. -/
theorem normalLogicGen_idem (Ax : Set (PolyFormula ι P)) :
    NormalLogicGen (NormalLogicGen Ax) = NormalLogicGen Ax :=
  Set.Subset.antisymm (normalLogicGen_minimal (isNormalLogic_normalLogicGen Ax) Set.Subset.rfl)
    (subset_normalLogicGen (NormalLogicGen Ax))

/-- Base logic inclusion into `logicAdd L φ`. -/
theorem subset_logicAdd (L : Set (PolyFormula ι P)) (φ : PolyFormula ι P) :
    L ⊆ logicAdd L φ := Set.subset_union_left.trans (subset_normalLogicGen (L ∪ {φ}))

/-- Added formula membership in `logicAdd L φ`. -/
theorem mem_logicAdd_self (L : Set (PolyFormula ι P)) (φ : PolyFormula ι P) :
    φ ∈ logicAdd L φ := subset_normalLogicGen (L ∪ {φ}) (Set.mem_union_right L rfl)

/-- Derived transitivity of implication in `Derives`. -/
theorem imp_trans {Ax : Set (PolyFormula ι P)} {φ ψ χ : PolyFormula ι P}
    (h₁ : Derives Ax (.imp φ ψ)) (h₂ : Derives Ax (.imp ψ χ)) : Derives Ax (.imp φ χ) :=
  Derives.mp (Derives.mp (Derives.taut (fun v _ himp ↦ by
    simp only [himp]; cases v φ <;> cases v ψ <;> cases v χ <;> rfl)) h₁) h₂

/-- Derived modus tollens in `Derives`. -/
theorem modus_tollens {Ax : Set (PolyFormula ι P)} {φ ψ : PolyFormula ι P}
    (h : Derives Ax (.imp φ ψ)) : Derives Ax (.imp ψ.neg φ.neg) :=
  Derives.mp (Derives.taut (fun v hbot himp ↦ by
    simp only [PolyFormula.neg_def, himp, hbot]; cases v φ <;> cases v ψ <;> rfl)) h

/-- Derived contraposition in `Derives`. -/
theorem contrapose {Ax : Set (PolyFormula ι P)} {φ ψ : PolyFormula ι P}
    (h : Derives Ax (.imp φ.neg ψ.neg)) : Derives Ax (.imp ψ φ) :=
  Derives.mp (Derives.taut (fun v hbot himp ↦ by
    simp only [PolyFormula.neg_def, himp, hbot]; cases v φ <;> cases v ψ <;> rfl)) h

/-- Derived conjunction introduction in `Derives`. -/
theorem and_intro {Ax : Set (PolyFormula ι P)} {φ ψ : PolyFormula ι P}
    (h₁ : Derives Ax φ) (h₂ : Derives Ax ψ) : Derives Ax (φ.and ψ) :=
  Derives.mp (Derives.mp (Derives.taut (fun v hbot himp ↦ by
    simp only [PolyFormula.and_def, PolyFormula.neg_def, himp, hbot]
    cases v φ <;> cases v ψ <;> rfl)) h₁) h₂

/-- Derived left conjunction elimination in `Derives`. -/
theorem and_left {Ax : Set (PolyFormula ι P)} {φ ψ : PolyFormula ι P}
    (h : Derives Ax (φ.and ψ)) : Derives Ax φ :=
  Derives.mp (Derives.taut (fun v hbot himp ↦ by
    simp only [PolyFormula.and_def, PolyFormula.neg_def, himp, hbot]
    cases v φ <;> cases v ψ <;> rfl)) h

/-- Derived right conjunction elimination in `Derives`. -/
theorem and_right {Ax : Set (PolyFormula ι P)} {φ ψ : PolyFormula ι P}
    (h : Derives Ax (φ.and ψ)) : Derives Ax ψ :=
  Derives.mp (Derives.taut (fun v hbot himp ↦ by
    simp only [PolyFormula.and_def, PolyFormula.neg_def, himp, hbot]
    cases v φ <;> cases v ψ <;> rfl)) h

/-- Derived monotonicity of $\Box_i$ in `Derives`. -/
theorem box_mono {Ax : Set (PolyFormula ι P)} (i : ι) {φ ψ : PolyFormula ι P}
    (h : Derives Ax (.imp φ ψ)) : Derives Ax (.imp (.box i φ) (.box i ψ)) :=
  Derives.mp (Derives.modalK i φ ψ) (Derives.nec i h)

/-- Derived monotonicity of $\Diamond_i$ in `Derives`. -/
theorem dia_mono {Ax : Set (PolyFormula ι P)} (i : ι) {φ ψ : PolyFormula ι P}
    (h : Derives Ax (.imp φ ψ)) : Derives Ax (.imp (.dia i φ) (.dia i ψ)) := by
  have h1 : Derives Ax (.imp (.box i ψ.neg) (.box i φ.neg)) := box_mono i (modus_tollens h)
  have h2 : Derives Ax (.imp (.dia i φ.neg.neg) (.dia i ψ.neg.neg)) := by
    simpa only [PolyFormula.box_def] using contrapose h1
  exact imp_trans (imp_trans (and_left (Derives.dia_neg_neg i φ)) h2)
    (and_right (Derives.dia_neg_neg i ψ))

/-- Derived falsum annihilation $\neg \Diamond_i \bot$ in `Derives`. -/
theorem dia_bot (Ax : Set (PolyFormula ι P)) (i : ι) :
    Derives Ax (PolyFormula.dia i .bot).neg := by
  have hbot : Derives Ax (.bot : PolyFormula ι P).neg := Derives.taut (fun v hbot himp ↦ by
    simp [PolyFormula.neg_def, himp, hbot])
  have hmt : Derives Ax (.imp (.box i (.bot : PolyFormula ι P).neg)
      (PolyFormula.dia i .bot).neg) := by
    simpa only [PolyFormula.box_def] using modus_tollens (and_left (Derives.dia_neg_neg i .bot))
  exact Derives.mp hmt (Derives.nec i hbot)

private lemma isTautology_or_elim {a a' b b' : PolyFormula ι P} :
    IsTautology (PolyFormula.imp (.imp a a')
      (.imp (.imp b b') (.imp (a.or b) (a'.or b')))) := by
  intro v hbot himp
  simp only [PolyFormula.or_def, PolyFormula.neg_def, himp, hbot]
  cases v a <;> cases v a' <;> cases v b <;> cases v b' <;> rfl

private lemma isTautology_or_inl {a b : PolyFormula ι P} : IsTautology (a.imp (a.or b)) := by
  intro v hbot himp
  simp only [PolyFormula.or_def, PolyFormula.neg_def, himp, hbot]; cases v a <;> cases v b <;> rfl

private lemma isTautology_or_inr {a b : PolyFormula ι P} : IsTautology (b.imp (a.or b)) := by
  intro v hbot himp
  simp only [PolyFormula.or_def, PolyFormula.neg_def, himp, hbot]; cases v a <;> cases v b <;> rfl

private lemma isTautology_or_rec {a b c : PolyFormula ι P} :
    IsTautology (PolyFormula.imp (.imp a c) (.imp (.imp b c) (.imp (a.or b) c))) := by
  intro v hbot himp
  simp only [PolyFormula.or_def, PolyFormula.neg_def, himp, hbot]
  cases v a <;> cases v b <;> cases v c <;> rfl

private lemma isTautology_neg_imp_or {a b c : PolyFormula ι P} :
    IsTautology (PolyFormula.imp (.imp a.neg (.imp b.neg c.neg)) (.imp c (a.or b))) := by
  intro v hbot himp
  simp only [PolyFormula.or_def, PolyFormula.neg_def, himp, hbot]
  cases v a <;> cases v b <;> cases v c <;> rfl

/-- Derived distributivity $\Diamond_i (\varphi \lor \psi) \leftrightarrow (\Diamond_i \varphi \lor
\Diamond_i \psi)$ in `Derives`. -/
theorem dia_or (Ax : Set (PolyFormula ι P)) (i : ι) (φ ψ : PolyFormula ι P) :
    Derives Ax ((PolyFormula.dia i (φ.or ψ)).iff ((PolyFormula.dia i φ).or (.dia i ψ))) := by
  have hbwd : Derives Ax (.imp ((PolyFormula.dia i φ).or (.dia i ψ)) (.dia i (φ.or ψ))) :=
    Derives.mp (Derives.mp (Derives.taut isTautology_or_rec)
      (dia_mono i (Derives.taut isTautology_or_inl)))
      (dia_mono i (Derives.taut isTautology_or_inr))
  have hbox12 : Derives Ax (.imp (.box i φ.neg) (.imp (.box i ψ.neg) (.box i (φ.or ψ).neg))) :=
    imp_trans (Derives.mp (Derives.modalK i φ.neg (ψ.neg.imp (φ.or ψ).neg))
      (Derives.nec i (Derives.taut (fun v hbot himp ↦ by
        simp only [PolyFormula.or_def, PolyFormula.neg_def, himp, hbot]
        cases v φ <;> cases v ψ <;> rfl))))
      (Derives.modalK i ψ.neg (φ.or ψ).neg)
  have hnn_imp : Derives Ax (.imp (.dia i (φ.or ψ).neg.neg)
      ((PolyFormula.dia i φ.neg.neg).or (.dia i ψ.neg.neg))) := by
    have hbox12' : Derives Ax (.imp (PolyFormula.dia i φ.neg.neg).neg
        (.imp (PolyFormula.dia i ψ.neg.neg).neg (PolyFormula.dia i (φ.or ψ).neg.neg).neg)) := by
      simpa only [PolyFormula.box_def] using hbox12
    exact Derives.mp (Derives.taut isTautology_neg_imp_or) hbox12'
  have hfwd_or : Derives Ax (.imp ((PolyFormula.dia i φ.neg.neg).or (.dia i ψ.neg.neg))
      ((PolyFormula.dia i φ).or (.dia i ψ))) :=
    Derives.mp (Derives.mp (Derives.taut isTautology_or_elim)
      (and_right (Derives.dia_neg_neg i φ))) (and_right (Derives.dia_neg_neg i ψ))
  exact and_intro (imp_trans (imp_trans (and_left (Derives.dia_neg_neg i (φ.or ψ))) hnn_imp)
    hfwd_or) hbwd

/-- Derived monotonicity of iterated diamond prefixes `PolyFormula.diaList` in `Derives`. -/
theorem diaList_mono {Ax : Set (PolyFormula ι P)} (l : List ι) {φ ψ : PolyFormula ι P}
    (h : Derives Ax (.imp φ ψ)) :
    Derives Ax (.imp (PolyFormula.diaList l φ) (PolyFormula.diaList l ψ)) := by
  induction l with | nil => exact h | cons i l ih => exact dia_mono i ih

/-- Soundness of `Derives` with respect to Kripke frame validity. -/
theorem soundness_of_validOnFrame {Ax : Set (PolyFormula ι P)} {R : ι → W → W → Prop}
    (hAx : ValidSetOnFrame R Ax) {φ : PolyFormula ι P} (hder : Derives Ax φ) :
    ValidOnFrame R φ := by
  induction hder with
  | ax h => exact hAx _ h
  | taut h => exact fun V w ↦ h.satisfies R V w
  | modalK i φ ψ =>
    intro V w; simp only [satisfies_imp, satisfies_box]; exact fun h1 h2 v hv ↦ h1 v hv (h2 v hv)
  | mp _ _ ih₁ ih₂ => intro V w; exact ih₁ V w (ih₂ V w)
  | nec i _ ih => intro V w; simp only [satisfies_box]; exact fun v _ ↦ ih V v
  | subst_rule σ _ ih =>
    intro V w
    exact (satisfies_subst R V w σ _).mpr (ih (fun p ↦ {u | Satisfies R V u (σ p)}) w)
  | dia_neg_neg i φ => intro V w; simp

/-- Functoriality of derivability along modality-index maps `f : ι₁ → ι₂`. -/
theorem derives_mapMod {f : ι₁ → ι₂} {Ax₁ : Set (PolyFormula ι₁ P)}
    {Ax₂ : Set (PolyFormula ι₂ P)} (hAx : Ax₁.image (PolyFormula.mapMod f) ⊆ Ax₂)
    {φ : PolyFormula ι₁ P} (hder : Derives Ax₁ φ) : Derives Ax₂ (φ.mapMod f) := by
  induction hder with
  | ax h => exact Derives.ax (hAx (Set.mem_image_of_mem _ h))
  | taut h => exact Derives.taut (h.mapMod f)
  | modalK i φ ψ => exact Derives.modalK (f i) (φ.mapMod f) (ψ.mapMod f)
  | mp _ _ ih₁ ih₂ => exact Derives.mp ih₁ ih₂
  | nec i _ ih => exact Derives.nec (f i) ih
  | subst_rule σ _ ih =>
    rw [PolyFormula.mapMod_subst]; exact Derives.subst_rule (fun p ↦ (σ p).mapMod f) ih
  | dia_neg_neg i φ => exact Derives.dia_neg_neg (f i) (φ.mapMod f)

/-- Consistency of $\varphi$ with respect to `Ax`: $\neg \mathrm{Derives}\ \mathrm{Ax}\ (\neg
\varphi)$. -/
def Consistent (Ax : Set (PolyFormula ι P)) (φ : PolyFormula ι P) : Prop := ¬ Derives Ax φ.neg
lemma consistent_def (Ax : Set (PolyFormula ι P)) (φ : PolyFormula ι P) :
    Consistent Ax φ = ¬ Derives Ax φ.neg := rfl
@[simp, grind =] theorem consistent_iff {Ax : Set (PolyFormula ι P)} {φ : PolyFormula ι P} :
    Consistent Ax φ ↔ ¬ Derives Ax φ.neg := Iff.rfl

/-- Every formula satisfiable on a frame validating `Ax` is `Ax`-consistent. -/
theorem consistent_of_satisfiableOnFrame {Ax : Set (PolyFormula ι P)} {R : ι → W → W → Prop}
    (hAx : ValidSetOnFrame R Ax) {φ : PolyFormula ι P}
    (hsat : SatisfiableOnFrame R φ) : Consistent Ax φ := by
  intro hneg; obtain ⟨V, w, hw⟩ := hsat; exact (soundness_of_validOnFrame hAx hneg V w) hw

end NormalPolymodalLogics

end MetricModalLogic
