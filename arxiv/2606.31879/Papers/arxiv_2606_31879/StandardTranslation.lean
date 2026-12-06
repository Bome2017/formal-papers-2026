module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jim de Groot, João Marcos, Rodrigo
   Stefanes, "Intuitionistic K is a Bisimulation-Invariant Fragment of Intuitionistic
   First-Order Logic", arXiv:2606.31879 (arXiv:2606.31879v1),
   https://arxiv.org/abs/2606.31879v1, DOI: https://doi.org/10.4204/EPTCS.447.26. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Modal.StandardTranslation
public import Papers.arxiv_2606_31879.Birelational
public import Papers.arxiv_2606_31879.Defs

import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# Intuitionistic Modal Logic `IK`, Standard Translation, and Induced Birelational Models

This module formalizes Section 3 (`AiML.tex:320-448`) of Jim de Groot, João
Marcos, and Rodrigo Stefanes, *"Intuitionistic K is a Bisimulation-Invariant Fragment of
Intuitionistic First-Order Logic"* (`arXiv:2606.31879v1`, EPTCS 447, 2026, pp. 464–483), under
standard Lean axioms: countability of `FirstOrder.Language.kripkeLanguage K`, atomic constructors
`propAtom` and `accAtom`, recursive standard translations `standardTranslationWith`,
`standardTranslation`, and `standardTranslationSet`, logic `IK` (`IKTheorems`), modal forcing in
`IL`-structures (`ILStructure.ModalForces`), persistence (`birelational_persistence`), induced
birelational models (`InducedWorld`, `ILStructure.inducedBirel`), and satisfaction equivalence
(`ILStructure.forcesAt1_standardTranslation_iff_inducedBirel`).

## Main declarations

- `Papers.arxiv_2606_31879.countable_symbols_kripkeLanguage`,
  `Papers.arxiv_2606_31879.instCountableSymbolsKripkeLanguage`
- `Papers.arxiv_2606_31879.propAtom`, `Papers.arxiv_2606_31879.accAtom`
- `Papers.arxiv_2606_31879.standardTranslationWith`,
  `Papers.arxiv_2606_31879.standardTranslation`,
  `Papers.arxiv_2606_31879.standardTranslationSet`
- `Papers.arxiv_2606_31879.IKTheorems`, `Papers.arxiv_2606_31879.ILStructure.ModalForces`,
  `Papers.arxiv_2606_31879.birelational_persistence`
- `Papers.arxiv_2606_31879.InducedWorld`, `Papers.arxiv_2606_31879.ILStructure.inducedBirel`,
  `Papers.arxiv_2606_31879.ILStructure.forcesAt1_standardTranslation_iff_inducedBirel`

## Source correspondence

- `AiML.tex` (`arXiv:2606.31879v1`):
  - Signature & translation (`AiML.tex:324-355`): `countable_symbols_kripkeLanguage`, `propAtom`,
    `accAtom`, `freshVar`, `standardTranslationWith`, `standardTranslation`,
    `standardTranslationSet`, `freeVars_standardTranslation_subset`.
  - `IK`, modal forcing, and Lemma 3.4 (`AiML.tex:358-422`): `IKTheorems`,
    `ILStructure.ModalForces`, `birelational_persistence`.
  - Induced birelational model and Lemma 3.6 (`AiML.tex:426-447`):
    `InducedWorld`, `ILStructure.inducedRel`, `ILStructure.inducedVal`,
    `ILStructure.instIsBirelationalFrameInduced`, `ILStructure.inducedBirel`,
    `ILStructure.forcesAt1_standardTranslationWith_iff_inducedBirel`,
    `ILStructure.forcesAt1_standardTranslation_iff_inducedBirel`,
    `ILStructure.modalForces_iff_inducedBirel`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_31879

open FirstOrder FirstOrder.Language PaperLib.FirstOrder.Language

attribute [local instance] BirelationalStructure.isBirelationalFrame
universe u z z₁ z₂ w d p

/-! ### Modal Correspondence Signature and Atomic Formula Constructors -/

section Signature

variable {K : Type u} {Var : Type z} {Q : Type p} {W : Type w} [PartialOrder W] {D : Type d}

/-- When `K` is countable, `kripkeLanguage K` has countably many symbols. -/
theorem countable_symbols_kripkeLanguage (K : Type u) [Countable K] :
    Countable (kripkeLanguage K).Symbols := by
  have hfun : ∀ n : ℕ, Countable ((kripkeLanguage K).Functions n) := fun n ↦ by
    rw [kripkeLanguage_functions]; infer_instance
  have hrel : ∀ n : ℕ, Countable ((kripkeLanguage K).Relations n) := fun
    | 0 => by
      have h0 : (kripkeLanguage K).Relations 0 = PEmpty.{u + 1} := by rw [kripkeLanguage_def]; rfl
      rw [h0]; infer_instance
    | 1 => by rw [kripkeLanguage_relations_one]; infer_instance
    | 2 => by rw [kripkeLanguage_relations_two]; infer_instance
    | m + 3 => by
      have hm : (kripkeLanguage K).Relations (m + 3) = PEmpty.{u + 1} := by
        rw [kripkeLanguage_def]; rfl
      rw [hm]; infer_instance
  exact inferInstanceAs
    (Countable ((Σ n, (kripkeLanguage K).Functions n) ⊕ (Σ n, (kripkeLanguage K).Relations n)))

/-- Scoped countability instance for `(kripkeLanguage K).Symbols` over a countable `K`. -/
scoped instance instCountableSymbolsKripkeLanguage [Countable K] :
    Countable (kripkeLanguage K).Symbols :=
  countable_symbols_kripkeLanguage K

/-- Unary atomic formula $P(t)$ in `IFOLFormula (kripkeLanguage K) Var`. -/
def propAtom (P : K) (t : IFOLTerm (kripkeLanguage K) Var) :
    IFOLFormula (kripkeLanguage K) Var :=
  .atom (kripkePropRel P) (fun _ ↦ t)

lemma propAtom_def (P : K) (t : IFOLTerm (kripkeLanguage K) Var) :
    propAtom P t = .atom (kripkePropRel P) (fun _ ↦ t) := by rfl

@[simp, grind =]
theorem propAtom_inj {P₁ P₂ : K} {t₁ t₂ : IFOLTerm (kripkeLanguage K) Var} :
    propAtom P₁ t₁ = propAtom P₂ t₂ ↔ P₁ = P₂ ∧ t₁ = t₂ := by
  rw [propAtom_def, propAtom_def, IFOLFormula.atom.injEq]
  exact ⟨fun ⟨_, hP, ht⟩ ↦ ⟨eq_of_heq hP, congrFun (eq_of_heq ht) 0⟩,
    fun ⟨h₁, h₂⟩ ↦ h₁ ▸ h₂ ▸ ⟨rfl, HEq.rfl, HEq.rfl⟩⟩

@[simp, grind =]
theorem freeVars_propAtom (P : K) (t : IFOLTerm (kripkeLanguage K) Var) :
    (propAtom P t).freeVars = IFOLFormula.termVars t := by ext y; simp [propAtom_def]

@[simp, grind =]
theorem forces_propAtom (M : ILStructure (kripkeLanguage K) W D) (w : W) (ρ : Var → D)
    (P : K) (t : IFOLTerm (kripkeLanguage K) Var) :
    M.Forces w ρ (propAtom P t) ↔
      (fun _ : Fin 1 ↦ M.evalTerm ρ t) ∈ M.relMap w (kripkePropRel P) := by
  rw [propAtom_def, M.forces_atom]

/-- Lifting `propAtom P t` along `(kripkeLanguage K)[[Q]]`. -/
theorem liftWithParams_propAtom (Q : Type p) (P : K) (t : IFOLTerm (kripkeLanguage K) Var) :
    (propAtom P t).liftWithParams Q =
      .atom (((kripkeLanguage K).lhomWithConstants Q).onRelation (kripkePropRel P))
        (fun _ ↦ IFOLFormula.liftTermWithParams Q t) := by
  rw [propAtom_def, IFOLFormula.liftWithParams_atom]

/-- Forcing a parameter-substituted lifted `propAtom` in `M.withParams param`. -/
theorem forces_withParams_substVarToParam_liftWithParams_propAtom
    (M : ILStructure (kripkeLanguage K) W D) (param : Q → D) (w : W) (ρ : Var → D)
    (x : Var) (a : Q) (P : K) (t : IFOLTerm (kripkeLanguage K) Var) :
    (M.withParams param).Forces w ρ (((propAtom P t).liftWithParams Q).substVarToParam x a) ↔
      (fun _ : Fin 1 ↦ M.evalTerm (ILStructure.updateAssign ρ x (param a)) t) ∈
        M.relMap w (kripkePropRel P) := by
  let _ := M.relMap
  simp

/-- Binary accessibility atomic formula $R(t_1, t_2)$ in `IFOLFormula (kripkeLanguage K) Var`. -/
def accAtom (t₁ t₂ : IFOLTerm (kripkeLanguage K) Var) : IFOLFormula (kripkeLanguage K) Var :=
  .atom (kripkeAccRel K) (Fin.cons t₁ (fun _ ↦ t₂))

lemma accAtom_def (t₁ t₂ : IFOLTerm (kripkeLanguage K) Var) :
    accAtom t₁ t₂ = .atom (kripkeAccRel K) (Fin.cons t₁ (fun _ ↦ t₂)) := by rfl

@[simp, grind =]
theorem accAtom_inj {t₁ t₂ s₁ s₂ : IFOLTerm (kripkeLanguage K) Var} :
    accAtom t₁ t₂ = accAtom s₁ s₂ ↔ t₁ = s₁ ∧ t₂ = s₂ := by
  rw [accAtom_def, accAtom_def, IFOLFormula.atom.injEq]
  refine ⟨fun ⟨_, _, ht⟩ ↦ ?_, fun ⟨h₁, h₂⟩ ↦ h₁ ▸ h₂ ▸ ⟨rfl, HEq.rfl, HEq.rfl⟩⟩
  have hfn :
      (@Fin.cons 1 (fun _ ↦ IFOLTerm (kripkeLanguage K) Var) t₁ (fun _ ↦ t₂)) =
        (@Fin.cons 1 (fun _ ↦ IFOLTerm (kripkeLanguage K) Var) s₁ (fun _ ↦ s₂)) := eq_of_heq ht
  exact ⟨by simpa using congrFun hfn 0, by simpa using congrFun hfn 1⟩

@[simp, grind =]
theorem freeVars_accAtom (t₁ t₂ : IFOLTerm (kripkeLanguage K) Var) :
    (accAtom t₁ t₂).freeVars = IFOLFormula.termVars t₁ ∪ IFOLFormula.termVars t₂ := by
  ext y
  simp only [accAtom_def, IFOLFormula.freeVars_atom, Set.mem_iUnion, Set.mem_union,
    Fin.exists_fin_two, Fin.cons_zero, Fin.cons_one]

@[simp, grind =]
theorem forces_accAtom (M : ILStructure (kripkeLanguage K) W D) (w : W) (ρ : Var → D)
    (t₁ t₂ : IFOLTerm (kripkeLanguage K) Var) :
    M.Forces w ρ (accAtom t₁ t₂) ↔
      Fin.cons (M.evalTerm ρ t₁) (fun _ ↦ M.evalTerm ρ t₂) ∈ M.relMap w (kripkeAccRel K) := by
  rw [accAtom_def, ILStructure.forces_atom,
    show (fun j : Fin 2 ↦
        M.evalTerm ρ (@Fin.cons 1 (fun _ ↦ IFOLTerm (kripkeLanguage K) Var) t₁ (fun _ ↦ t₂) j)) =
      Fin.cons (M.evalTerm ρ t₁) (fun _ ↦ M.evalTerm ρ t₂) from
      funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)]

/-- Lifting `accAtom t₁ t₂` along `(kripkeLanguage K)[[Q]]`. -/
theorem liftWithParams_accAtom (Q : Type p) (t₁ t₂ : IFOLTerm (kripkeLanguage K) Var) :
    (accAtom t₁ t₂).liftWithParams Q =
      .atom (((kripkeLanguage K).lhomWithConstants Q).onRelation (kripkeAccRel K))
        (Fin.cons (IFOLFormula.liftTermWithParams Q t₁)
          (fun _ ↦ IFOLFormula.liftTermWithParams Q t₂)) := by
  rw [accAtom_def, IFOLFormula.liftWithParams_atom]
  exact congrArg _ (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))

/-- Forcing a parameter-substituted lifted `accAtom` in `M.withParams param`. -/
theorem forces_withParams_substVarToParam_liftWithParams_accAtom
    (M : ILStructure (kripkeLanguage K) W D) (param : Q → D) (w : W) (ρ : Var → D)
    (x : Var) (a : Q) (t₁ t₂ : IFOLTerm (kripkeLanguage K) Var) :
    (M.withParams param).Forces w ρ (((accAtom t₁ t₂).liftWithParams Q).substVarToParam x a) ↔
      Fin.cons (M.evalTerm (ILStructure.updateAssign ρ x (param a)) t₁)
        (fun _ ↦ M.evalTerm (ILStructure.updateAssign ρ x (param a)) t₂) ∈
        M.relMap w (kripkeAccRel K) := by
  let _ := M.relMap
  simp

end Signature

/-! ### Standard Translation of Intuitionistic Modal Formulas -/

section StandardTranslation

variable {K : Type u} {Var : Type z}

/-- Canonical fresh variable selector choosing some `y : Var` distinct from `x`. -/
noncomputable def freshVar [Nontrivial Var] (x : Var) : Var :=
  Classical.choose (exists_ne x)

lemma freshVar_def [Nontrivial Var] (x : Var) : freshVar x = Classical.choose (exists_ne x) := by
  rfl

@[simp] theorem freshVar_ne [Nontrivial Var] (x : Var) : freshVar x ≠ x :=
  Classical.choose_spec (exists_ne x)

@[simp] theorem ne_freshVar [Nontrivial Var] (x : Var) : x ≠ freshVar x := (freshVar_ne x).symm

/-- Recursive standard translation $\mathrm{st}(x, \varphi)$ parameterized by an explicit
fresh-variable function `fresh : Var → Var`. -/
def standardTranslationWith (fresh : Var → Var) (x : Var) :
    IntModalFormula K → IFOLFormula (kripkeLanguage K) Var
  | .var P => propAtom P (.inl x)
  | .bot => .bot
  | .and φ ψ => .and (standardTranslationWith fresh x φ) (standardTranslationWith fresh x ψ)
  | .or φ ψ => .or (standardTranslationWith fresh x φ) (standardTranslationWith fresh x ψ)
  | .imp φ ψ => .imp (standardTranslationWith fresh x φ) (standardTranslationWith fresh x ψ)
  | .box φ =>
      let y := fresh x
      .all y (.imp (accAtom (.inl x) (.inl y)) (standardTranslationWith fresh y φ))
  | .dia φ =>
      let y := fresh x
      .ex y (.and (accAtom (.inl x) (.inl y)) (standardTranslationWith fresh y φ))

lemma standardTranslationWith_def (fresh : Var → Var) (x : Var) (φ : IntModalFormula K) :
    standardTranslationWith fresh x φ = match φ with
      | .var P => propAtom P (.inl x)
      | .bot => .bot
      | .and ψ χ => .and (standardTranslationWith fresh x ψ) (standardTranslationWith fresh x χ)
      | .or ψ χ => .or (standardTranslationWith fresh x ψ) (standardTranslationWith fresh x χ)
      | .imp ψ χ => .imp (standardTranslationWith fresh x ψ) (standardTranslationWith fresh x χ)
      | .box ψ =>
          let y := fresh x
          .all y (.imp (accAtom (.inl x) (.inl y)) (standardTranslationWith fresh y ψ))
      | .dia ψ =>
          let y := fresh x
          .ex y (.and (accAtom (.inl x) (.inl y)) (standardTranslationWith fresh y ψ)) := by
  cases φ <;> rfl

@[simp, grind =] theorem standardTranslationWith_var (fresh : Var → Var) (x : Var) (P : K) :
    standardTranslationWith fresh x (.var P : IntModalFormula K) = propAtom P (.inl x) := by rfl
@[simp, grind =] theorem standardTranslationWith_bot (fresh : Var → Var) (x : Var) :
    standardTranslationWith fresh x (.bot : IntModalFormula K) = .bot := by rfl
@[simp, grind =] theorem standardTranslationWith_and (fresh : Var → Var) (x : Var)
    (φ ψ : IntModalFormula K) :
    standardTranslationWith fresh x (φ.and ψ) =
      .and (standardTranslationWith fresh x φ) (standardTranslationWith fresh x ψ) := by rfl
@[simp, grind =] theorem standardTranslationWith_or (fresh : Var → Var) (x : Var)
    (φ ψ : IntModalFormula K) :
    standardTranslationWith fresh x (φ.or ψ) =
      .or (standardTranslationWith fresh x φ) (standardTranslationWith fresh x ψ) := by rfl
@[simp, grind =] theorem standardTranslationWith_imp (fresh : Var → Var) (x : Var)
    (φ ψ : IntModalFormula K) :
    standardTranslationWith fresh x (φ.imp ψ) =
      .imp (standardTranslationWith fresh x φ) (standardTranslationWith fresh x ψ) := by rfl
@[simp, grind =] theorem standardTranslationWith_box (fresh : Var → Var) (x : Var)
    (φ : IntModalFormula K) :
    standardTranslationWith fresh x φ.box =
      .all (fresh x) (.imp (accAtom (.inl x) (.inl (fresh x)))
        (standardTranslationWith fresh (fresh x) φ)) := by rfl
@[simp, grind =] theorem standardTranslationWith_dia (fresh : Var → Var) (x : Var)
    (φ : IntModalFormula K) :
    standardTranslationWith fresh x φ.dia =
      .ex (fresh x) (.and (accAtom (.inl x) (.inl (fresh x)))
        (standardTranslationWith fresh (fresh x) φ)) := by rfl
@[simp, grind =] theorem standardTranslationWith_top (fresh : Var → Var) (x : Var) :
    standardTranslationWith fresh x (.top : IntModalFormula K) = .top := by
  rw [IntModalFormula.top_def, standardTranslationWith_imp, standardTranslationWith_bot,
    IFOLFormula.top_def]
@[simp, grind =] theorem standardTranslationWith_neg (fresh : Var → Var) (x : Var)
    (φ : IntModalFormula K) :
    standardTranslationWith fresh x φ.neg = (standardTranslationWith fresh x φ).neg := by
  rw [IntModalFormula.neg_def, standardTranslationWith_imp, standardTranslationWith_bot,
    IFOLFormula.neg_def]
@[simp, grind =] theorem standardTranslationWith_iff (fresh : Var → Var) (x : Var)
    (φ ψ : IntModalFormula K) :
    standardTranslationWith fresh x (φ.iff ψ) =
      (standardTranslationWith fresh x φ).iff (standardTranslationWith fresh x ψ) := by
  rw [IntModalFormula.iff_def, IFOLFormula.iff_def]; simp
@[simp, grind =] theorem standardTranslationWith_conjList (fresh : Var → Var) (x : Var)
    (l : List (IntModalFormula K)) :
    standardTranslationWith fresh x (.conjList l) =
      .conjList (l.map (standardTranslationWith fresh x)) := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]
@[simp, grind =] theorem standardTranslationWith_disjList (fresh : Var → Var) (x : Var)
    (l : List (IntModalFormula K)) :
    standardTranslationWith fresh x (.disjList l) =
      .disjList (l.map (standardTranslationWith fresh x)) := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]

/-- Standard translation $\mathrm{st}(x, \varphi)$ of `φ : IntModalFormula K` into
`IFOLFormula (kripkeLanguage K) Var` using `freshVar`. -/
noncomputable def standardTranslation [Nontrivial Var] (x : Var) (φ : IntModalFormula K) :
    IFOLFormula (kripkeLanguage K) Var :=
  standardTranslationWith freshVar x φ

lemma standardTranslation_def [Nontrivial Var] (x : Var) (φ : IntModalFormula K) :
    standardTranslation x φ = standardTranslationWith freshVar x φ := by rfl

@[simp, grind =] theorem standardTranslation_var [Nontrivial Var] (x : Var) (P : K) :
    standardTranslation x (.var P : IntModalFormula K) = propAtom P (.inl x) := by rfl
@[simp, grind =] theorem standardTranslation_bot [Nontrivial Var] (x : Var) :
    standardTranslation x (.bot : IntModalFormula K) = .bot := by rfl
@[simp, grind =] theorem standardTranslation_and [Nontrivial Var] (x : Var)
    (φ ψ : IntModalFormula K) :
    standardTranslation x (φ.and ψ) =
      .and (standardTranslation x φ) (standardTranslation x ψ) := by rfl
@[simp, grind =] theorem standardTranslation_or [Nontrivial Var] (x : Var)
    (φ ψ : IntModalFormula K) :
    standardTranslation x (φ.or ψ) =
      .or (standardTranslation x φ) (standardTranslation x ψ) := by rfl
@[simp, grind =] theorem standardTranslation_imp [Nontrivial Var] (x : Var)
    (φ ψ : IntModalFormula K) :
    standardTranslation x (φ.imp ψ) =
      .imp (standardTranslation x φ) (standardTranslation x ψ) := by rfl
@[simp, grind =] theorem standardTranslation_box [Nontrivial Var] (x : Var)
    (φ : IntModalFormula K) :
    standardTranslation x φ.box =
      .all (freshVar x) (.imp (accAtom (.inl x) (.inl (freshVar x)))
        (standardTranslation (freshVar x) φ)) := by rfl
@[simp, grind =] theorem standardTranslation_dia [Nontrivial Var] (x : Var)
    (φ : IntModalFormula K) :
    standardTranslation x φ.dia =
      .ex (freshVar x) (.and (accAtom (.inl x) (.inl (freshVar x)))
        (standardTranslation (freshVar x) φ)) := by rfl
@[simp, grind =] theorem standardTranslation_top [Nontrivial Var] (x : Var) :
    standardTranslation x (.top : IntModalFormula K) = .top :=
  standardTranslationWith_top freshVar x
@[simp, grind =] theorem standardTranslation_neg [Nontrivial Var] (x : Var)
    (φ : IntModalFormula K) :
    standardTranslation x φ.neg = (standardTranslation x φ).neg :=
  standardTranslationWith_neg freshVar x φ
@[simp, grind =] theorem standardTranslation_iff [Nontrivial Var] (x : Var)
    (φ ψ : IntModalFormula K) :
    standardTranslation x (φ.iff ψ) =
      (standardTranslation x φ).iff (standardTranslation x ψ) :=
  standardTranslationWith_iff freshVar x φ ψ
@[simp, grind =] theorem standardTranslation_conjList [Nontrivial Var] (x : Var)
    (l : List (IntModalFormula K)) :
    standardTranslation x (.conjList l) = .conjList (l.map (standardTranslation x)) :=
  standardTranslationWith_conjList freshVar x l
@[simp, grind =] theorem standardTranslation_disjList [Nontrivial Var] (x : Var)
    (l : List (IntModalFormula K)) :
    standardTranslation x (.disjList l) = .disjList (l.map (standardTranslation x)) :=
  standardTranslationWith_disjList freshVar x l

private def decodeModal : IFOLFormula (kripkeLanguage K) Var → Option (IntModalFormula K)
  | @IFOLFormula.atom _ _ 1 P _ => some (.var P)
  | .bot => some .bot
  | .and φ ψ => (decodeModal φ).bind fun a ↦ (decodeModal ψ).map (.and a)
  | .or φ ψ => (decodeModal φ).bind fun a ↦ (decodeModal ψ).map (.or a)
  | .imp φ ψ => (decodeModal φ).bind fun a ↦ (decodeModal ψ).map (.imp a)
  | .all _ (.imp _ φ) => (decodeModal φ).map .box
  | .ex _ (.and _ φ) => (decodeModal φ).map .dia
  | _ => none

private theorem decodeModal_standardTranslationWith (fresh : Var → Var) (x : Var)
    (φ : IntModalFormula K) : decodeModal (standardTranslationWith fresh x φ) = some φ := by
  induction φ generalizing x with
  | var _ | bot => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    dsimp only [standardTranslationWith, decodeModal]; rw [ih₁ x, ih₂ x]; rfl
  | box _ ih | dia _ ih =>
    dsimp only [standardTranslationWith, decodeModal]; rw [ih (fresh x)]; rfl

/-- `standardTranslationWith fresh x` is injective on `IntModalFormula K`. -/
theorem standardTranslationWith_injective (fresh : Var → Var) (x : Var) :
    Function.Injective (standardTranslationWith (K := K) fresh x) := fun φ ψ h ↦
  Option.some.inj (by
    rw [← decodeModal_standardTranslationWith fresh x φ, h, decodeModal_standardTranslationWith])

/-- `standardTranslation x` is injective on `IntModalFormula K`. -/
theorem standardTranslation_injective [Nontrivial Var] (x : Var) :
    Function.Injective (standardTranslation (K := K) x) :=
  standardTranslationWith_injective freshVar x

@[simp, grind =] theorem standardTranslationWith_inj {fresh : Var → Var} {x : Var}
    {φ ψ : IntModalFormula K} :
    standardTranslationWith fresh x φ = standardTranslationWith fresh x ψ ↔ φ = ψ :=
  (standardTranslationWith_injective fresh x).eq_iff

@[simp, grind =] theorem standardTranslation_inj [Nontrivial Var] {x : Var}
    {φ ψ : IntModalFormula K} :
    standardTranslation x φ = standardTranslation x ψ ↔ φ = ψ :=
  (standardTranslation_injective x).eq_iff

/-- Setwise standard translation $\mathrm{st}(x, \Phi) = \{\mathrm{st}(x, \varphi) \mid
\varphi \in \Phi\}$. -/
noncomputable def standardTranslationSet [Nontrivial Var] (x : Var)
    (Φ : Set (IntModalFormula K)) : Set (IFOLFormula (kripkeLanguage K) Var) :=
  standardTranslation x '' Φ

lemma standardTranslationSet_def [Nontrivial Var] (x : Var) (Φ : Set (IntModalFormula K)) :
    standardTranslationSet x Φ = standardTranslation x '' Φ := by rfl

@[simp, grind =] theorem mem_standardTranslationSet_iff [Nontrivial Var] {x : Var}
    {Φ : Set (IntModalFormula K)} {ψ : IFOLFormula (kripkeLanguage K) Var} :
    ψ ∈ standardTranslationSet x Φ ↔ ∃ φ ∈ Φ, standardTranslation x φ = ψ := by rfl

theorem standardTranslation_mem_standardTranslationSet_iff [Nontrivial Var] {x : Var}
    {Φ : Set (IntModalFormula K)} {φ : IntModalFormula K} :
    standardTranslation x φ ∈ standardTranslationSet x Φ ↔ φ ∈ Φ := by simp

@[simp, grind =] theorem standardTranslationSet_empty [Nontrivial Var] (x : Var) :
    standardTranslationSet (K := K) x ∅ = ∅ := by rw [standardTranslationSet_def, Set.image_empty]

@[simp, grind =] theorem standardTranslationSet_singleton [Nontrivial Var] (x : Var)
    (φ : IntModalFormula K) :
    standardTranslationSet x {φ} = {standardTranslation x φ} := by
  rw [standardTranslationSet_def, Set.image_singleton]

@[simp, grind =] theorem standardTranslationSet_insert [Nontrivial Var] (x : Var)
    (φ : IntModalFormula K) (Φ : Set (IntModalFormula K)) :
    standardTranslationSet x (insert φ Φ) =
      insert (standardTranslation x φ) (standardTranslationSet x Φ) := by
  rw [standardTranslationSet_def, standardTranslationSet_def, Set.image_insert_eq]

@[simp, grind =] theorem standardTranslationSet_union [Nontrivial Var] (x : Var)
    (Φ Ψ : Set (IntModalFormula K)) :
    standardTranslationSet x (Φ ∪ Ψ) =
      standardTranslationSet x Φ ∪ standardTranslationSet x Ψ := by
  rw [standardTranslationSet_def, standardTranslationSet_def, standardTranslationSet_def,
    Set.image_union]

theorem standardTranslationSet_mono [Nontrivial Var] {x : Var} {Φ Ψ : Set (IntModalFormula K)}
    (h : Φ ⊆ Ψ) : standardTranslationSet x Φ ⊆ standardTranslationSet x Ψ := by
  rw [standardTranslationSet_def, standardTranslationSet_def]; exact Set.image_mono h

/-- The setwise standard translation of a finite modal formula set is finite. -/
theorem Finite.standardTranslationSet [Nontrivial Var] {x : Var} {Φ : Set (IntModalFormula K)}
    (hΦ : Φ.Finite) : (standardTranslationSet x Φ).Finite := by
  rw [standardTranslationSet_def]; exact hΦ.image (standardTranslation x)

@[simp, grind =] theorem finite_standardTranslationSet_iff [Nontrivial Var] {x : Var}
    {Φ : Set (IntModalFormula K)} :
    (standardTranslationSet x Φ).Finite ↔ Φ.Finite := by
  rw [standardTranslationSet_def]
  exact Set.finite_image_iff (standardTranslation_injective x).injOn

/-- Every free variable of `standardTranslationWith fresh x φ` equals `x`. -/
theorem freeVars_standardTranslationWith_subset (fresh : Var → Var) (x : Var)
    (φ : IntModalFormula K) : (standardTranslationWith fresh x φ).freeVars ⊆ {x} := by
  induction φ generalizing x with
  | var P => rw [standardTranslationWith_var, freeVars_propAtom, IFOLFormula.termVars_inl]
  | bot => simp
  | and _ _ ih₁ ih₂ =>
    rw [standardTranslationWith_and, IFOLFormula.freeVars_and, Set.union_subset_iff]
    exact ⟨ih₁ x, ih₂ x⟩
  | or _ _ ih₁ ih₂ =>
    rw [standardTranslationWith_or, IFOLFormula.freeVars_or, Set.union_subset_iff]
    exact ⟨ih₁ x, ih₂ x⟩
  | imp _ _ ih₁ ih₂ =>
    rw [standardTranslationWith_imp, IFOLFormula.freeVars_imp, Set.union_subset_iff]
    exact ⟨ih₁ x, ih₂ x⟩
  | box φ ih | dia φ ih =>
    intro z hz
    simp only [standardTranslationWith_box, standardTranslationWith_dia, IFOLFormula.freeVars_all,
      IFOLFormula.freeVars_ex, IFOLFormula.freeVars_imp, IFOLFormula.freeVars_and,
      freeVars_accAtom, IFOLFormula.termVars_inl, Set.mem_sdiff, Set.mem_union,
      Set.mem_singleton_iff] at hz
    rcases hz with ⟨(rfl | rfl) | hzφ, hzne⟩
    · exact Set.mem_singleton z
    · exact False.elim (hzne rfl)
    · exact False.elim (hzne (Set.mem_singleton_iff.mp (ih (fresh x) hzφ)))

/-- Every free variable of `standardTranslation x φ` equals `x`. -/
theorem freeVars_standardTranslation_subset [Nontrivial Var] (x : Var)
    (φ : IntModalFormula K) : (standardTranslation x φ).freeVars ⊆ {x} := by
  rw [standardTranslation_def]; exact freeVars_standardTranslationWith_subset freshVar x φ

end StandardTranslation

/-! ### Logic `IK`, Modal Forcing in `\IL`-Structures, and Birelational Persistence -/

/-- Semantic theorem set of intuitionistic modal logic $\mathsf{IK}$, consisting of all modal
formulas `φ` whose standard translation `standardTranslation x φ` is forced at every world and
assignment of every `\IL`-structure over `kripkeLanguage K`. -/
def IKTheorems.{u', z', w'} {K : Type u'} {Var : Type z'} [Nontrivial Var] (x : Var) :
    Set (IntModalFormula K) :=
  {φ : IntModalFormula K |
    ∀ ⦃W D : Type (max u' z' w')⦄ [PartialOrder W]
      (M : ILStructure (kripkeLanguage K) W D) (u : W) (ρ : Var → D),
      M.Forces u ρ (standardTranslation x φ)}

lemma ikTheorems_def {K : Type u} {Var : Type z} [Nontrivial Var] (x : Var) :
    IKTheorems.{u, z, w} (K := K) x =
      {φ : IntModalFormula K |
        ∀ ⦃W D : Type (max u z w)⦄ [PartialOrder W]
          (M : ILStructure (kripkeLanguage K) W D) (u : W) (ρ : Var → D),
          M.Forces u ρ (standardTranslation x φ)} := by rfl

@[simp, grind =] theorem mem_ikTheorems_iff {K : Type u} {Var : Type z} [Nontrivial Var] {x : Var}
    {φ : IntModalFormula K} :
    φ ∈ IKTheorems.{u, z, w} x ↔
      ∀ ⦃W D : Type (max u z w)⦄ [PartialOrder W]
        (M : ILStructure (kripkeLanguage K) W D) (u : W) (ρ : Var → D),
        M.Forces u ρ (standardTranslation x φ) := by rfl

/-- Modal forcing $\mathfrak{M}, w, d \Vdash \varphi$ in an `\IL`-structure `M` over
`kripkeLanguage K`, defined as $\mathfrak{M}, w \Vdash^{[x := d]} \mathrm{st}(x, \varphi)$. -/
noncomputable def ILStructure.ModalForces {K : Type u} {Var : Type z} [Nontrivial Var]
    {W : Type w} [PartialOrder W] {D : Type d}
    (M : ILStructure (kripkeLanguage K) W D) (w : W) (d : D) (x : Var)
    (φ : IntModalFormula K) : Prop :=
  M.ForcesAt1 w x d (standardTranslation x φ)

lemma ILStructure.modalForces_def {K : Type u} {Var : Type z} [Nontrivial Var]
    {W : Type w} [PartialOrder W] {D : Type d}
    (M : ILStructure (kripkeLanguage K) W D) (w : W) (d : D) (x : Var)
    (φ : IntModalFormula K) :
    M.ModalForces w d x φ = M.ForcesAt1 w x d (standardTranslation x φ) := by rfl

/-- Persistence of intuitionistic modal forcing on birelational models: if `w ≤ v` and
`B.Forces w φ`, then `B.Forces v φ`. -/
theorem birelational_persistence {W : Type w} [PartialOrder W] {K : Type u}
    (B : BirelationalStructure W K) {w v : W} (hwv : w ≤ v) (φ : IntModalFormula K)
    (h : B.Forces w φ) : B.Forces v φ := by
  let _ := B.val
  exact h.mono hwv

/-! ### Induced Birelational Model $\mathfrak{B}_{\mathfrak{M}}$ and Satisfaction Equivalence -/

/-- World carrier $W^\bullet = \{(w, d) \mid w \in W \text{ and } d \in D_w\}$ of the induced
birelational model $\mathfrak{B}_{\mathfrak{M}}$ of an `\IL`-structure `M`. -/
@[ext] structure InducedWorld {K : Type u} {W : Type w} [PartialOrder W] {D : Type d}
    (M : ILStructure (kripkeLanguage K) W D) : Type (max w d) where
  /-- Underlying Kripke world $w \in W$. -/
  world : W
  /-- Individual $d \in D_w$. -/
  elem : D
  /-- Proof that `elem` belongs to `M.dom world`. -/
  elem_mem : elem ∈ M.dom world

namespace InducedWorld
section Order
variable {K : Type u} {W : Type w} [PartialOrder W] {D : Type d}
  {M : ILStructure (kripkeLanguage K) W D}

/-- Every `\IL`-structure `M` has a nonempty induced world set `InducedWorld M`. -/
instance instNonempty (M : ILStructure (kripkeLanguage K) W D) : Nonempty (InducedWorld M) := by
  obtain ⟨w⟩ := M.nonempty_worlds; obtain ⟨d, hd⟩ := M.dom_nonempty w; exact ⟨⟨w, d, hd⟩⟩

/-- Induced partial order $(w, d) \le^\bullet (w', d') \iff w \le w' \land d = d'$. -/
instance instPartialOrder : PartialOrder (InducedWorld M) where
  le p q := p.world ≤ q.world ∧ p.elem = q.elem
  le_refl _ := ⟨le_rfl, rfl⟩
  le_trans _ _ _ hpq hqr := ⟨hpq.1.trans hqr.1, hpq.2.trans hqr.2⟩
  le_antisymm _ _ hpq hqp := InducedWorld.ext (le_antisymm hpq.1 hqp.1) hpq.2

@[simp, grind =] theorem le_iff {p q : InducedWorld M} :
    p ≤ q ↔ p.world ≤ q.world ∧ p.elem = q.elem := by rfl
theorem mk_le_mk_iff {w₁ w₂ : W} {d₁ d₂ : D} {h₁ : d₁ ∈ M.dom w₁} {h₂ : d₂ ∈ M.dom w₂} :
    (⟨w₁, d₁, h₁⟩ : InducedWorld M) ≤ ⟨w₂, d₂, h₂⟩ ↔ w₁ ≤ w₂ ∧ d₁ = d₂ := by rfl

/-- Characterization of the principal upset $\uparrow p = \mathrm{Set.Ici}\; p$. -/
theorem mem_Ici_iff {p q : InducedWorld M} :
    q ∈ Set.Ici p ↔ p.world ≤ q.world ∧ p.elem = q.elem := by rfl
end Order
end InducedWorld

namespace ILStructure
section InducedBirelational
variable {K : Type u} {Var : Type z} {W : Type w} [PartialOrder W] {D : Type d}

/-- Induced modal accessibility relation $R^\bullet$ on `InducedWorld M`. -/
def inducedRel (M : ILStructure (kripkeLanguage K) W D) :
    SetRel (InducedWorld M) (InducedWorld M) :=
  {pq | pq.1.world = pq.2.world ∧
    Fin.cons pq.1.elem (fun _ ↦ pq.2.elem) ∈ M.relMap pq.1.world (kripkeAccRel K)}

lemma inducedRel_def (M : ILStructure (kripkeLanguage K) W D) :
    M.inducedRel = {pq | pq.1.world = pq.2.world ∧
      Fin.cons pq.1.elem (fun _ ↦ pq.2.elem) ∈ M.relMap pq.1.world (kripkeAccRel K)} := by rfl

@[simp, grind =] theorem mem_inducedRel_iff {M : ILStructure (kripkeLanguage K) W D}
    {p q : InducedWorld M} :
    (p, q) ∈ M.inducedRel ↔
      p.world = q.world ∧
        Fin.cons p.elem (fun _ ↦ q.elem) ∈ M.relMap p.world (kripkeAccRel K) := by rfl

/-- `(InducedWorld M, M.inducedRel)` forms a birelational frame. -/
instance instIsBirelationalFrameInduced (M : ILStructure (kripkeLanguage K) W D) :
    IsBirelationalFrame (InducedWorld M) M.inducedRel where
  forth_le_rel p v u hpv hpu := by
    rcases hpv with ⟨hpv_w, hpv_d⟩; rcases hpu with ⟨hpu_w, hpu_rel⟩
    have huv_w : u.world ≤ v.world := hpu_w ▸ hpv_w
    refine ⟨⟨v.world, u.elem, M.dom_mono huv_w u.elem_mem⟩, ⟨rfl, ?_⟩, huv_w, rfl⟩
    simpa [← hpv_d] using M.relMap_mono hpv_w (kripkeAccRel K) hpu_rel
  back_rel_le p u v hpu huv := by
    rcases hpu with ⟨hpu_w, hpu_rel⟩; rcases huv with ⟨huv_w, huv_d⟩
    have hpv_w : p.world ≤ v.world := hpu_w.trans_le huv_w
    refine ⟨⟨v.world, p.elem, M.dom_mono hpv_w p.elem_mem⟩, ⟨hpv_w, rfl⟩, rfl, ?_⟩
    simpa [← huv_d] using M.relMap_mono hpv_w (kripkeAccRel K) hpu_rel

/-- Induced persistent valuation $V^\bullet(P) = \{(w, d) \mid d \in \mathscr{I}_w(P)\}$. -/
def inducedVal (M : ILStructure (kripkeLanguage K) W D) (P : K) : UpperSet (InducedWorld M) where
  carrier := {p | (fun _ : Fin 1 ↦ p.elem) ∈ M.relMap p.world (kripkePropRel P)}
  upper' _ _ hpq hp := by
    rcases hpq with ⟨hw, hd⟩; simpa [hd] using M.relMap_mono hw (kripkePropRel P) hp

lemma inducedVal_coe (M : ILStructure (kripkeLanguage K) W D) (P : K) :
    (M.inducedVal P : Set (InducedWorld M)) =
      {p | (fun _ : Fin 1 ↦ p.elem) ∈ M.relMap p.world (kripkePropRel P)} := by rfl

@[simp, grind =] theorem mem_inducedVal_iff {M : ILStructure (kripkeLanguage K) W D} {P : K}
    {p : InducedWorld M} :
    p ∈ M.inducedVal P ↔ (fun _ : Fin 1 ↦ p.elem) ∈ M.relMap p.world (kripkePropRel P) := by rfl

/-- Induced birelational model $\mathfrak{B}_{\mathfrak{M}} = (W^\bullet, \le^\bullet, R^\bullet,
V^\bullet)$ associated with `M`. -/
def inducedBirel (M : ILStructure (kripkeLanguage K) W D) :
    BirelationalStructure (InducedWorld M) K :=
  { rel := M.inducedRel, isBirelationalFrame := inferInstance, val := M.inducedVal }

lemma inducedBirel_def (M : ILStructure (kripkeLanguage K) W D) :
    M.inducedBirel =
      { rel := M.inducedRel, isBirelationalFrame := inferInstance, val := M.inducedVal } := by rfl

@[simp, grind =] theorem inducedBirel_rel (M : ILStructure (kripkeLanguage K) W D) :
    M.inducedBirel.rel = M.inducedRel := by rfl
@[simp, grind =] theorem inducedBirel_val (M : ILStructure (kripkeLanguage K) W D) :
    M.inducedBirel.val = M.inducedVal := by rfl

/-- Direct accessibility successors $R^\bullet[p]$ in `M.inducedBirel`. -/
theorem mem_relSucc_inducedBirel_iff {M : ILStructure (kripkeLanguage K) W D}
    {p q : InducedWorld M} :
    q ∈ M.inducedBirel.relSucc p ↔
      q.world = p.world ∧
        Fin.cons p.elem (fun _ ↦ q.elem) ∈ M.relMap p.world (kripkeAccRel K) := by
  simp [eq_comm]

/-- Upward-composed accessibility successors $R^\bullet_\uparrow[p]$ in `M.inducedBirel`. -/
theorem mem_relUpSucc_inducedBirel_iff {M : ILStructure (kripkeLanguage K) W D}
    {p q : InducedWorld M} :
    q ∈ M.inducedBirel.relUpSucc p ↔
      p.world ≤ q.world ∧
        Fin.cons p.elem (fun _ ↦ q.elem) ∈ M.relMap q.world (kripkeAccRel K) := by
  rw [BirelationalStructure.mem_relUpSucc_iff]
  refine ⟨?_, fun ⟨hpq, hrel⟩ ↦
    ⟨⟨q.world, p.elem, M.dom_mono hpq p.elem_mem⟩, ⟨hpq, rfl⟩, rfl, hrel⟩⟩
  rintro ⟨v, ⟨hpv_w, hpv_d⟩, ⟨hvq_w, hvq_rel⟩⟩
  refine ⟨hvq_w ▸ hpv_w, ?_⟩
  rw [← hvq_w]
  simpa [← hpv_d] using hvq_rel

/-- Satisfaction equivalence between `standardTranslationWith fresh x φ` in `M` (for any
`fresh : Var → Var` with `∀ z, fresh z ≠ z`) and modal forcing in `M.inducedBirel`. -/
theorem forcesAt1_standardTranslationWith_iff_inducedBirel
    (M : ILStructure (kripkeLanguage K) W D) {fresh : Var → Var}
    (hfresh : ∀ z, fresh z ≠ z) {w : W} {d : D} (hd : d ∈ M.dom w) (x : Var)
    (φ : IntModalFormula K) :
    M.ForcesAt1 w x d (standardTranslationWith fresh x φ) ↔
      M.inducedBirel.Forces ⟨w, d, hd⟩ φ := by
  induction φ generalizing w d x with
  | var P =>
    rw [standardTranslationWith_var, forcesAt1_eq_forces_const, forces_propAtom, evalTerm_inl]
    simp
  | bot => simp
  | and ψ χ ih₁ ih₂ =>
    rw [standardTranslationWith_and, forcesAt1_eq_forces_const, forces_and,
      ← forcesAt1_eq_forces_const (x := x), ← forcesAt1_eq_forces_const (x := x),
      BirelationalStructure.forces_and, ih₁ hd x, ih₂ hd x]
  | or ψ χ ih₁ ih₂ =>
    rw [standardTranslationWith_or, forcesAt1_eq_forces_const, forces_or,
      ← forcesAt1_eq_forces_const (x := x), ← forcesAt1_eq_forces_const (x := x),
      BirelationalStructure.forces_or, ih₁ hd x, ih₂ hd x]
  | imp ψ χ ih₁ ih₂ =>
    simp only [standardTranslationWith_imp, forcesAt1_eq_forces_const, forces_imp,
      BirelationalStructure.forces_imp]
    refine ⟨fun h v hv hψ ↦ ?_, fun h w' hw' hψ ↦ ?_⟩
    · rcases v with ⟨w', d', hd'⟩
      rcases InducedWorld.le_iff.mp hv with ⟨hw', rfl⟩
      exact (ih₂ hd' x).mp (by simpa using h hw' (by simpa using (ih₁ hd' x).mpr hψ))
    · have hd' : d ∈ M.dom w' := M.dom_mono hw' hd
      simpa using (ih₂ hd' x).mpr
        (h (v := ⟨w', d, hd'⟩) ⟨hw', rfl⟩ ((ih₁ hd' x).mp (by simpa using hψ)))
  | box ψ ih =>
    have hyx : x ≠ fresh x := (hfresh x).symm
    simp only [standardTranslationWith_box, forcesAt1_eq_forces_const, forces_all, forces_imp,
      forces_accAtom, evalTerm_inl, updateAssign_of_ne _ _ hyx, updateAssign_self,
      BirelationalStructure.forces_box, inducedBirel_rel, mem_inducedRel_iff]
    refine ⟨fun h v u hv hvu ↦ ?_, fun h w' hw' e he w'' hw'' hrel ↦ ?_⟩
    · rcases v with ⟨w', d₁, hd₁⟩
      rcases u with ⟨w₂, e, he⟩
      rcases InducedWorld.le_iff.mp hv with ⟨hw', rfl⟩
      rcases hvu with ⟨hw_eq, hrel⟩
      subst hw_eq
      exact (ih he (fresh x)).mp ((forces_eq_forcesAt1_of_freeVars_subset
        (freeVars_standardTranslationWith_subset fresh (fresh x) ψ)
        (updateAssign_self _ _ _)).mp (h hw' e he le_rfl hrel))
    · have hw_w'' : w ≤ w'' := hw'.trans hw''
      have he'' : e ∈ M.dom w'' := M.dom_mono hw'' he
      exact (forces_eq_forcesAt1_of_freeVars_subset
        (freeVars_standardTranslationWith_subset fresh (fresh x) ψ)
        (updateAssign_self _ _ _)).mpr ((ih he'' (fresh x)).mpr
          (h (v := ⟨w'', d, M.dom_mono hw_w'' hd⟩) (u := ⟨w'', e, he''⟩) ⟨hw_w'', rfl⟩
            ⟨rfl, hrel⟩))
  | dia ψ ih =>
    have hyx : x ≠ fresh x := (hfresh x).symm
    simp only [standardTranslationWith_dia, forcesAt1_eq_forces_const, forces_ex, forces_and,
      forces_accAtom, evalTerm_inl, updateAssign_of_ne _ _ hyx, updateAssign_self,
      BirelationalStructure.forces_dia, inducedBirel_rel, mem_inducedRel_iff]
    refine ⟨fun ⟨e, he, hrel, hψ⟩ ↦ ⟨⟨w, e, he⟩, ⟨rfl, hrel⟩, (ih he (fresh x)).mp
      ((forces_eq_forcesAt1_of_freeVars_subset
        (freeVars_standardTranslationWith_subset fresh (fresh x) ψ)
        (updateAssign_self _ _ _)).mp hψ)⟩, ?_⟩
    rintro ⟨⟨w', e, he⟩, ⟨hw_eq, hrel⟩, hψ⟩
    subst hw_eq
    exact ⟨e, he, hrel, (forces_eq_forcesAt1_of_freeVars_subset
      (freeVars_standardTranslationWith_subset fresh (fresh x) ψ)
      (updateAssign_self _ _ _)).mpr ((ih he (fresh x)).mpr hψ)⟩

/-- Satisfaction equivalence between `standardTranslation x φ` at `(w, d)` in `M`
(`d ∈ M.dom w`) and modal forcing at `⟨w, d, hd⟩` in `M.inducedBirel`. -/
theorem forcesAt1_standardTranslation_iff_inducedBirel [Nontrivial Var]
    (M : ILStructure (kripkeLanguage K) W D) {w : W} {d : D} (hd : d ∈ M.dom w)
    (x : Var) (φ : IntModalFormula K) :
    M.ForcesAt1 w x d (standardTranslation x φ) ↔ M.inducedBirel.Forces ⟨w, d, hd⟩ φ := by
  rw [standardTranslation_def]
  exact M.forcesAt1_standardTranslationWith_iff_inducedBirel freshVar_ne hd x φ

/-- Satisfaction equivalence between `M.ModalForces w d x φ` (`d ∈ M.dom w`) and modal forcing
in `M.inducedBirel`. -/
theorem modalForces_iff_inducedBirel [Nontrivial Var]
    (M : ILStructure (kripkeLanguage K) W D) {w : W} {d : D} (hd : d ∈ M.dom w)
    (x : Var) (φ : IntModalFormula K) :
    M.ModalForces w d x φ ↔ M.inducedBirel.Forces ⟨w, d, hd⟩ φ := by
  rw [modalForces_def]
  exact M.forcesAt1_standardTranslation_iff_inducedBirel hd x φ

/-- Forcing `standardTranslation x φ` under any assignment `ρ` with `ρ x ∈ M.dom w` coincides
with modal forcing at `⟨w, ρ x, hρ⟩` in `M.inducedBirel`. -/
theorem forces_standardTranslation_iff_inducedBirel [Nontrivial Var]
    (M : ILStructure (kripkeLanguage K) W D) {w : W} {ρ : Var → D} (x : Var)
    (hρ : ρ x ∈ M.dom w) (φ : IntModalFormula K) :
    M.Forces w ρ (standardTranslation x φ) ↔ M.inducedBirel.Forces ⟨w, ρ x, hρ⟩ φ := by
  rw [forces_eq_forcesAt1_of_freeVars_subset (freeVars_standardTranslation_subset x φ) rfl,
    M.forcesAt1_standardTranslation_iff_inducedBirel hρ x φ]

/-- Independence of `M.ForcesAt1 w x d (standardTranslationWith fresh x φ)` from the variable
carrier, free variable `x`, and fresh-variable map `fresh` when `d ∈ M.dom w`. -/
theorem forcesAt1_standardTranslationWith_congr {Var₁ : Type z₁} {Var₂ : Type z₂}
    (M : ILStructure (kripkeLanguage K) W D) {fresh₁ : Var₁ → Var₁} {fresh₂ : Var₂ → Var₂}
    (hfresh₁ : ∀ z, fresh₁ z ≠ z) (hfresh₂ : ∀ z, fresh₂ z ≠ z)
    {w : W} {d : D} (hd : d ∈ M.dom w) (x₁ : Var₁) (x₂ : Var₂) (φ : IntModalFormula K) :
    M.ForcesAt1 w x₁ d (standardTranslationWith fresh₁ x₁ φ) ↔
      M.ForcesAt1 w x₂ d (standardTranslationWith fresh₂ x₂ φ) := by
  rw [M.forcesAt1_standardTranslationWith_iff_inducedBirel hfresh₁ hd x₁ φ,
    M.forcesAt1_standardTranslationWith_iff_inducedBirel hfresh₂ hd x₂ φ]

/-- Independence of `M.ForcesAt1 w x d (standardTranslation x φ)` from the variable carrier and
free variable `x` when `d ∈ M.dom w`. -/
theorem forcesAt1_standardTranslation_congr_var {Var₁ : Type z₁} {Var₂ : Type z₂}
    [Nontrivial Var₁] [Nontrivial Var₂]
    (M : ILStructure (kripkeLanguage K) W D) {w : W} {d : D} (hd : d ∈ M.dom w)
    (x₁ : Var₁) (x₂ : Var₂) (φ : IntModalFormula K) :
    M.ForcesAt1 w x₁ d (standardTranslation x₁ φ) ↔
      M.ForcesAt1 w x₂ d (standardTranslation x₂ φ) := by
  rw [standardTranslation_def, standardTranslation_def]
  exact M.forcesAt1_standardTranslationWith_congr freshVar_ne freshVar_ne hd x₁ x₂ φ

/-- One-variable separation of setwise standard translations at `(w, d)` (`d ∈ M.dom w`) in `M`
coincides with modal consecution separation at `⟨w, d, hd⟩` in `M.inducedBirel`. -/
theorem separatesAt1_standardTranslationSet_iff_inducedBirel [Nontrivial Var]
    (M : ILStructure (kripkeLanguage K) W D) {w : W} {d : D} (hd : d ∈ M.dom w)
    (x : Var) (Φ Ψ : Set (IntModalFormula K)) :
    M.SeparatesAt1 w x d (standardTranslationSet x Φ) (standardTranslationSet x Ψ) ↔
      M.inducedBirel.Separates ⟨w, d, hd⟩ Φ Ψ := by
  simp only [separatesAt1_iff, mem_standardTranslationSet_iff, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, BirelationalStructure.separates_iff]
  exact ⟨fun ⟨_, hΦ, hΨ⟩ ↦
      ⟨fun φ hφ ↦ (M.forcesAt1_standardTranslation_iff_inducedBirel hd x φ).mp (hΦ φ hφ),
       fun ψ hψ h ↦ hΨ ψ hψ ((M.forcesAt1_standardTranslation_iff_inducedBirel hd x ψ).mpr h)⟩,
    fun ⟨hΦ, hΨ⟩ ↦
      ⟨hd, fun φ hφ ↦ (M.forcesAt1_standardTranslation_iff_inducedBirel hd x φ).mpr (hΦ φ hφ),
       fun ψ hψ h ↦ hΨ ψ hψ ((M.forcesAt1_standardTranslation_iff_inducedBirel hd x ψ).mp h)⟩⟩

end InducedBirelational

end ILStructure

end Papers.arxiv_2606_31879
