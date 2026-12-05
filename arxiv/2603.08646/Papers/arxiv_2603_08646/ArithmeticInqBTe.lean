module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juha Kontinen, Ivano Ciardelli, "On the
   Expressive Power of Inquisitive Team Logic and Inquisitive First-Order Logic",
   arXiv:2603.08646, https://arxiv.org/abs/2603.08646, DOI:
   https://doi.org/10.4204/EPTCS.447.31. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_08646.Semantics
public import PaperLib.ModelTheory.Arithmetic.RobinsonSemiring
public import TauCeti.Computability.Hierarchy.Basic

import PaperLib.ModelTheory.Arithmetic.GodelIncompleteness
import Mathlib.Computability.Primrec.List
import TauCeti.Computability.Hierarchy.One

/-!
# Categorical Arithmetic Characterization and Non-Arithmetical Validities of `InqBT + [x]`

This module formalizes Corollary 3 of Section 3 of Kontinen and Ciardelli (`arXiv:2603.08646`):
embedding bounded first-order formulas (`classicalOfBoundedFormula`), the categorical arithmetic
sentence `arithCharSentence` (`paMinusClassical` conjoined with `finitePredecessorsSentence`), an
injective Gödel numbering `encodeInqBTeArith`, arithmetical-hierarchy definability over `ℕ`, and
`corollary3_non_arithmetical_validities` via `not_exists_truth_formula`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `classicalOfBoundedFormula`, `classicalAndList`, `paMinusAxiomsList`, `paMinusClassical`,
  `finitePredecessorsSentence`, `arithCharSentence`, `arithCharSentence_freeVars`,
  `arithCharSentence_categoricity`.
- `encodeArithTerm`, `encodeArithAtom`, `encodeInqBTeArith`, `encodeInqBTeArith_injective`.
- `isSigma_definable_in_arithmetic`, `corollary3_non_arithmetical_validities`.

## Source correspondence

Corresponds to `Kontinen_Ciardelli.tex`, Section 3:
- Corollary 3 (lines 315–319): `paMinusClassical`, `finitePredecessorsSentence`,
  `arithCharSentence`, `arithCharSentence_categoricity`, `encodeInqBTeArith`,
  `isSigma_definable_in_arithmetic`, `corollary3_non_arithmetical_validities`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_08646

open FirstOrder FirstOrder.Language

universe u v w z

/-! ### 1. Embedding First-Order Bounded Formulas into `ClassicalFormula L ℕ` -/

/-- Translates a bounded formula `L.BoundedFormula Empty k` into `ClassicalFormula L ℕ`, assigning
bound index `i : Fin k` to natural variable `i.val : ℕ`. -/
def classicalOfBoundedFormula {L : Language.{u, v}} :
    ∀ {k : ℕ}, L.BoundedFormula Empty k → ClassicalFormula L ℕ
  | _, .falsum => .bot
  | _, .equal t₁ t₂ =>
    .atom (.equal (t₁.relabel (Sum.elim Empty.elim Fin.val))
      (t₂.relabel (Sum.elim Empty.elim Fin.val)))
  | _, .rel R ts =>
    .atom (.rel R fun i ↦ (ts i).relabel (Sum.elim Empty.elim Fin.val))
  | _, .imp φ ψ => .imp (classicalOfBoundedFormula φ) (classicalOfBoundedFormula ψ)
  | k, .all φ => .all k (classicalOfBoundedFormula φ)

private lemma termVars_relabel_finVal_subset {L : Language.{u, v}} {k : ℕ}
    (t : L.Term (Empty ⊕ Fin k)) :
    termVars (t.relabel (Sum.elim Empty.elim Fin.val)) ⊆ { i : ℕ | i < k } := by
  induction t with
  | var x =>
    rcases x with e | i
    · exact e.elim
    · simp only [Term.relabel, Sum.elim_inr, termVars_var, Set.singleton_subset_iff,
        Set.mem_ofPred_eq]; exact i.isLt
  | func _ _ ih => simp only [Term.relabel, termVars_func]; exact Set.iUnion_subset ih

theorem classicalOfBoundedFormula_freeVars_subset {L : Language.{u, v}} :
    ∀ {k : ℕ} (φ : L.BoundedFormula Empty k),
      (classicalOfBoundedFormula φ).freeVars ⊆ { i : ℕ | i < k }
  | _, .falsum => Set.empty_subset _
  | _, .equal t₁ t₂ => by
    simp only [classicalOfBoundedFormula, ClassicalFormula.freeVars_atom, Atom.freeVars_equal]
    exact Set.union_subset (termVars_relabel_finVal_subset t₁) (termVars_relabel_finVal_subset t₂)
  | _, .rel _ ts => by
    simp only [classicalOfBoundedFormula, ClassicalFormula.freeVars_atom, Atom.freeVars_rel]
    exact Set.iUnion_subset fun i ↦ termVars_relabel_finVal_subset (ts i)
  | _, .imp φ ψ => by
    simp only [classicalOfBoundedFormula, ClassicalFormula.freeVars_imp]
    exact Set.union_subset (classicalOfBoundedFormula_freeVars_subset φ)
      (classicalOfBoundedFormula_freeVars_subset ψ)
  | k, .all φ => fun v hv ↦ by
    simp only [classicalOfBoundedFormula, ClassicalFormula.freeVars_all, Set.mem_sdiff,
      Set.mem_singleton_iff] at hv
    exact Nat.lt_of_le_of_ne
      (Nat.lt_succ_iff.mp (classicalOfBoundedFormula_freeVars_subset φ hv.1)) hv.2

theorem classicalOfBoundedFormula_sentence_freeVars {L : Language.{u, v}} (σ : L.Sentence) :
    (classicalOfBoundedFormula σ).freeVars = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hv ↦
    Nat.not_lt_zero _ (classicalOfBoundedFormula_freeVars_subset σ hv)

private lemma realize_relabel_finVal {L : Language.{u, v}} {M : Type z} [L.Structure M]
    {k : ℕ} (t : L.Term (Empty ⊕ Fin k)) (g : ℕ → M) :
    (t.relabel (Sum.elim Empty.elim Fin.val)).realize g =
      t.realize (Sum.elim Empty.elim fun i : Fin k ↦ g i.val) := by
  rw [Term.realize_relabel]; congr 1; ext (e | i) <;> first | exact e.elim | rfl

theorem realize_classicalOfBoundedFormula {L : Language.{u, v}} {M : Type z} [L.Structure M] :
    ∀ {k : ℕ} (φ : L.BoundedFormula Empty k) (g : ℕ → M),
      (classicalOfBoundedFormula φ).Realize g ↔
        φ.Realize Empty.elim (fun i : Fin k ↦ g i.val)
  | _, .falsum, _ => Iff.rfl
  | _, .equal t₁ t₂, g => by
    simp only [classicalOfBoundedFormula, ClassicalFormula.realize_atom,
      Atom.realize_equal, BoundedFormula.Realize, realize_relabel_finVal]
  | _, .rel R ts, g => by
    simp only [classicalOfBoundedFormula, ClassicalFormula.realize_atom,
      Atom.realize_rel, BoundedFormula.Realize]
    exact iff_of_eq (congrArg (Structure.RelMap R) (funext fun i ↦ realize_relabel_finVal (ts i) g))
  | _, .imp φ ψ, g => by simp only [classicalOfBoundedFormula, ClassicalFormula.realize_imp,
      BoundedFormula.realize_imp, realize_classicalOfBoundedFormula φ g,
      realize_classicalOfBoundedFormula ψ g]
  | k, .all φ, g => by
    simp only [classicalOfBoundedFormula, ClassicalFormula.realize_all, BoundedFormula.realize_all]
    refine forall_congr' fun a ↦ (realize_classicalOfBoundedFormula φ (Function.update g k a)).trans
      (iff_of_eq (congrArg (φ.Realize Empty.elim) (funext <| Fin.lastCases (by simp)
        (fun i ↦ by simp [Function.update_of_ne i.isLt.ne]))))

theorem realize_classicalOfBoundedFormula_sentence {L : Language.{u, v}} {M : Type z}
    [L.Structure M] (σ : L.Sentence) (g : ℕ → M) :
    (classicalOfBoundedFormula σ).Realize g ↔ M ⊨ σ := by
  rw [realize_classicalOfBoundedFormula σ g]
  simp only [Sentence.Realize, Formula.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
    Subsingleton.elim (default : Fin 0 → M) (fun i : Fin 0 ↦ g i.val)]

theorem satisfies_classicalOfBoundedFormula_sentence {L : Language.{u, v}} {M : Type z}
    [Nonempty M] [L.Structure M] (σ : L.Sentence) :
    Satisfies M (classicalOfBoundedFormula σ).toInqBTe ↔ M ⊨ σ := by
  let g₀ : FirstOrder.Assignment ℕ M := fun _ ↦ Classical.arbitrary M
  have hSent : (classicalOfBoundedFormula σ).toInqBTe.freeVars = ∅ := by
    simp [classicalOfBoundedFormula_sentence_freeVars]
  rw [satisfies_iff_supports_of_nonempty hSent (Set.singleton_nonempty g₀),
    supports_singleton_classical_iff, realize_classicalOfBoundedFormula_sentence]

/-! ### 2. Categorical Characterization of Standard Arithmetic in `InqBTe` -/

/-- Conjunction of a list of classical formulas (`¬⊥` on the empty list). -/
def classicalAndList {L : Language.{u, v}} {V : Type w} :
    List (ClassicalFormula L V) → ClassicalFormula L V
  | [] => .neg .bot
  | [φ] => φ
  | φ :: ψ :: rest => .and φ (classicalAndList (ψ :: rest))

private lemma freeVars_classicalAndList_eq_empty {L : Language.{u, v}} {V : Type w}
    {φs : List (ClassicalFormula L V)} (h : ∀ φ ∈ φs, φ.freeVars = ∅) :
    (classicalAndList φs).freeVars = ∅ := by
  induction φs with
  | nil => change (ClassicalFormula.imp .bot .bot : ClassicalFormula L V).freeVars = ∅; simp
  | cons φ rest ih => cases rest with
    | nil => exact h φ List.mem_cons_self
    | cons _ _ =>
      simp only [classicalAndList, ClassicalFormula.freeVars_and]
      rw [h φ List.mem_cons_self, ih (fun α hα ↦ h α (List.mem_cons_of_mem φ hα)), Set.empty_union]

private lemma realize_classicalAndList {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    {M : Type z} [L.Structure M] (g : V → M) (φs : List (ClassicalFormula L V)) :
    (classicalAndList φs).Realize g ↔ ∀ φ ∈ φs, φ.Realize g := by
  induction φs with
  | nil => simp [classicalAndList]
  | cons φ rest ih => cases rest with
    | nil => simp [classicalAndList]
    | cons _ _ =>
      simp only [classicalAndList, ClassicalFormula.realize_and, ih, List.mem_cons]
      exact ⟨fun ⟨h₁, h₂⟩ α hα ↦ hα.elim (fun h ↦ h ▸ h₁) (h₂ α),
        fun h ↦ ⟨h φ (Or.inl rfl), fun α hmem ↦ h α (Or.inr hmem)⟩⟩

open FirstOrder.Arithmetic in
/-- Explicit finite list of the first-order axioms in `FirstOrder.Arithmetic.paMinusTheory`. -/
def paMinusAxiomsList : List Language.arithmetic.Sentence :=
  let r : Language.arithmetic.Relations 2 := leSymb
  [ r.total, r.antisymmetric, r.reflexive, r.transitive, addAssocSentence, addCommSentence,
    addZeroSentence, mulAssocSentence, mulCommSentence, mulOneSentence, mulZeroSentence,
    leftDistribSentence, zeroNeOneSentence, addLtAddRightSentence, mulLtMulRightPosSentence,
    leIffExistsAddSentence, discreteArithSentence ]

private lemma mem_paMinusAxiomsList_iff (σ : Language.arithmetic.Sentence) :
    σ ∈ paMinusAxiomsList ↔ σ ∈ FirstOrder.Arithmetic.paMinusTheory := by
  rw [FirstOrder.Arithmetic.paMinusTheory_def]
  simp only [paMinusAxiomsList, Language.linearOrderTheory, Language.partialOrderTheory,
    Language.preorderTheory, List.mem_cons, List.not_mem_nil, or_false, Set.mem_union,
    Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

/-- Single classical formula conjoining all axioms of `paMinusTheory`. -/
def paMinusClassical : ClassicalFormula Language.arithmetic ℕ :=
  classicalAndList (paMinusAxiomsList.map classicalOfBoundedFormula)
lemma paMinusClassical_def :
    paMinusClassical = classicalAndList (paMinusAxiomsList.map classicalOfBoundedFormula) := rfl
theorem paMinusClassical_freeVars : paMinusClassical.freeVars = ∅ := by
  refine freeVars_classicalAndList_eq_empty fun φ hφ ↦ ?_
  rcases List.mem_map.mp hφ with ⟨σ, _, rfl⟩; exact classicalOfBoundedFormula_sentence_freeVars σ

theorem satisfies_paMinusClassical_iff (M : Type z) [Nonempty M]
    [Language.arithmetic.Structure M] :
    Satisfies M paMinusClassical.toInqBTe ↔ M ⊨ FirstOrder.Arithmetic.paMinusTheory := by
  let g₀ : FirstOrder.Assignment ℕ M := fun _ ↦ Classical.arbitrary M
  have hSent : paMinusClassical.toInqBTe.freeVars = ∅ := by simp [paMinusClassical_freeVars]
  rw [satisfies_iff_supports_of_nonempty hSent (Set.singleton_nonempty g₀),
    supports_singleton_classical_iff, paMinusClassical_def, realize_classicalAndList,
    Language.Theory.model_iff]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact ⟨fun h σ hσ ↦ (realize_classicalOfBoundedFormula_sentence σ g₀).mp
      (h σ ((mem_paMinusAxiomsList_iff σ).mpr hσ)),
    fun h σ hσ ↦ (realize_classicalOfBoundedFormula_sentence σ g₀).mpr
      (h σ ((mem_paMinusAxiomsList_iff σ).mp hσ))⟩

private def leAtomArith (a b : ℕ) : InqBTeFormula Language.arithmetic ℕ :=
  .atom (.rel (leSymb : Language.arithmetic.Relations 2) ![.var a, .var b])
private def neAtomArith (a b : ℕ) : InqBTeFormula Language.arithmetic ℕ :=
  InqBTeFormula.neg (.atom (.equal (.var a) (.var b)))
private def finitePredAnt : InqBTeFormula Language.arithmetic ℕ :=
  .and (leAtomArith 1 0) (.and (leAtomArith 2 0)
    (.and (InqBTFormula.depAtom [1] 2 5).toInqBTe
      (.and (InqBTFormula.depAtom [2] 1 5).toInqBTe
        (.exInq 3 (.and (leAtomArith 3 0) (neAtomArith 3 2))))))
private def finitePredCons : InqBTeFormula Language.arithmetic ℕ :=
  .exInq 4 (.and (leAtomArith 4 0) (neAtomArith 4 1))

/-- `InqBTe` sentence asserting that every element `z` has only finitely many predecessors
`≤ z`. -/
def finitePredecessorsSentence : InqBTeFormula Language.arithmetic ℕ :=
  let leA (a b : ℕ) : InqBTeFormula Language.arithmetic ℕ :=
    .atom (.rel (leSymb : Language.arithmetic.Relations 2) ![.var a, .var b])
  let neA (a b : ℕ) : InqBTeFormula Language.arithmetic ℕ :=
    InqBTeFormula.neg (.atom (.equal (.var a) (.var b)))
  .allConst 0 (.allRange 1 (.allRange 2 (.imp
    (.and (leA 1 0) (.and (leA 2 0) (.and (InqBTFormula.depAtom [1] 2 5).toInqBTe
      (.and (InqBTFormula.depAtom [2] 1 5).toInqBTe (.exInq 3 (.and (leA 3 0) (neA 3 2)))))))
    (.exInq 4 (.and (leA 4 0) (neA 4 1))))))

private lemma finitePredecessorsSentence_eq :
    finitePredecessorsSentence =
      .allConst 0 (.allRange 1 (.allRange 2 (.imp finitePredAnt finitePredCons))) := rfl

private lemma freeVars_leAtomArith (a b : ℕ) : (leAtomArith a b).freeVars = {a, b} := by
  ext v; simp [leAtomArith, Fin.exists_fin_two]

private lemma freeVars_neAtomArith (a b : ℕ) : (neAtomArith a b).freeVars = {a, b} := by
  change (InqBTeFormula.imp (.atom (.equal (Term.var a) (Term.var b))) .bot :
    InqBTeFormula Language.arithmetic ℕ).freeVars = {a, b}
  ext v; simp [or_comm]

private lemma freeVars_depAtom_pair_sub {a b z : ℕ} (hzb : z ≠ b) :
    (InqBTFormula.depAtom (L := Language.arithmetic) [a] b z).freeVars ⊆ {a, b} := by
  intro w hw
  change w ∈ (InqBTFormula.imp
    (InqBTFormula.allConst z (.orI (.atom (.equal (.var z) (.var a)))
      (.imp (.atom (.equal (.var z) (.var a))) .bot)))
    (InqBTFormula.allConst z (.orI (.atom (.equal (.var z) (.var b)))
      (.imp (.atom (.equal (.var z) (.var b))) .bot)))).freeVars at hw
  simp only [InqBTFormula.freeVars_imp, InqBTFormula.freeVars_allConst, InqBTFormula.freeVars_orI,
    InqBTFormula.freeVars_atom, Atom.freeVars_equal, termVars_var, InqBTFormula.freeVars_bot,
    Set.union_empty, Set.union_self, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff] at hw
  rcases hw with ⟨rfl | rfl, hz⟩ | ⟨rfl | rfl, hz⟩ <;> simp_all

private lemma finitePredAnt_freeVars_subset : finitePredAnt.freeVars ⊆ {0, 1, 2} := by
  intro v hv
  have h12 := freeVars_depAtom_pair_sub (a := 1) (b := 2) (z := 5) (by decide)
  have h21 := freeVars_depAtom_pair_sub (a := 2) (b := 1) (z := 5) (by decide)
  simp only [finitePredAnt, InqBTeFormula.freeVars_and, InqBTeFormula.freeVars_toInqBTe,
    InqBTeFormula.freeVars_exInq, freeVars_leAtomArith, freeVars_neAtomArith, Set.mem_union,
    Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with (rfl | rfl) | (rfl | rfl) | h | h | ⟨(rfl | rfl) | (rfl | rfl), h3⟩ <;>
    first | exact False.elim (h3 rfl) | (rcases h12 h with rfl | rfl <;> simp) |
      (rcases h21 h with rfl | rfl <;> simp) | simp

private lemma finitePredCons_freeVars_subset : finitePredCons.freeVars ⊆ {0, 1} := by
  intro v hv
  simp only [finitePredCons, InqBTeFormula.freeVars_exInq, InqBTeFormula.freeVars_and,
    freeVars_leAtomArith, freeVars_neAtomArith, Set.mem_sdiff, Set.mem_union,
    Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with ⟨(rfl | rfl) | (rfl | rfl), h4⟩ <;> first | exact False.elim (h4 rfl) | simp

theorem finitePredecessorsSentence_freeVars : finitePredecessorsSentence.freeVars = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun v hv ↦ ?_
  simp only [finitePredecessorsSentence_eq, InqBTeFormula.freeVars_allConst,
    InqBTeFormula.freeVars_allRange, InqBTeFormula.freeVars_imp, Set.mem_sdiff, Set.mem_union,
    Set.mem_singleton_iff] at hv
  rcases hv with ⟨⟨⟨h | h, h2⟩, h1⟩, h0⟩
  · have := finitePredAnt_freeVars_subset h; simp_all
  · have := finitePredCons_freeVars_subset h; simp_all

/-- Single `InqBTe` sentence characterizing standard arithmetic `(ℕ, 0, 1, +, *, ≤)` up to
isomorphism. -/
def arithCharSentence : InqBTeFormula Language.arithmetic ℕ :=
  .and paMinusClassical.toInqBTe finitePredecessorsSentence
lemma arithCharSentence_def :
    arithCharSentence = .and paMinusClassical.toInqBTe finitePredecessorsSentence := rfl
theorem arithCharSentence_freeVars : arithCharSentence.freeVars = ∅ := by
  simp [arithCharSentence_def, paMinusClassical_freeVars, finitePredecessorsSentence_freeVars]

private lemma supports_leAtomArith_iff {M : Type z} [Language.arithmetic.Structure M]
    (Y : FirstOrder.Team ℕ M) (a b : ℕ) :
    Supports M Y (leAtomArith a b) ↔
      ∀ g ∈ Y, Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![g a, g b] := by
  simp only [leAtomArith, supports_atom, Atom.realize_rel]
  refine forall₂_congr fun g _ ↦ iff_of_eq (congrArg (Structure.RelMap leSymb) ?_)
  ext i; fin_cases i <;> rfl

private lemma supports_neAtomArith_iff {M : Type z} [Language.arithmetic.Structure M]
    (Y : FirstOrder.Team ℕ M) (a b : ℕ) :
    Supports M Y (neAtomArith a b) ↔ ∀ g ∈ Y, g a ≠ g b := by
  change Supports M Y (InqBTeFormula.imp (.atom (.equal (Term.var a) (Term.var b))) .bot :
    InqBTeFormula Language.arithmetic ℕ) ↔ _
  simp only [supports_imp, supports_atom, Atom.realize_equal, Term.realize_var, supports_bot]
  exact ⟨fun h g hg heq ↦ Set.singleton_ne_empty g
      (h {g} (Set.singleton_subset_iff.mpr hg) (by simpa using heq)),
    fun h W hW hWeq ↦ Set.eq_empty_of_forall_notMem fun g hgW ↦ h g (hW hgW) (hWeq g hgW)⟩

private lemma supports_exInq_pred_iff {M : Type z} [Language.arithmetic.Structure M]
    {Y : FirstOrder.Team ℕ M} (hY : Y.Nonempty) {c : M} (hc : ∀ g ∈ Y, g 0 = c)
    {w k : ℕ} (hw0 : w ≠ 0) (hwk : w ≠ k) :
    Supports M Y (.exInq w (.and (leAtomArith w 0) (neAtomArith w k))) ↔
      ∃ d : M, Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![d, c] ∧
        ∀ g ∈ Y, d ≠ g k := by
  simp only [supports_exInq, supports_and, supports_leAtomArith_iff, supports_neAtomArith_iff,
    mem_teamUpdateConst_iff, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine exists_congr fun d ↦ ?_
  have h1 : (∀ g ∈ Y, Structure.RelMap (leSymb : Language.arithmetic.Relations 2)
      ![Function.update g w d w, Function.update g w d 0]) ↔
      Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![d, c] :=
    ⟨fun h ↦ let ⟨g₀, hg₀⟩ := hY; by
        have h0 := h g₀ hg₀
        rwa [Function.update_self, Function.update_of_ne hw0.symm, hc g₀ hg₀] at h0,
      fun h g hg ↦ by rwa [Function.update_self, Function.update_of_ne hw0.symm, hc g hg]⟩
  have h2 : (∀ g ∈ Y, Function.update g w d w ≠ Function.update g w d k) ↔ ∀ g ∈ Y, d ≠ g k :=
    forall₂_congr fun g _ ↦ by rw [Function.update_self, Function.update_of_ne hwk.symm]
  rw [h1, h2]

private lemma supports_depAtom_pair_iff {M : Type z} [Language.arithmetic.Structure M]
    (Y : FirstOrder.Team ℕ M) {x y z : ℕ} (hzx : z ≠ x) (hzy : z ≠ y) :
    Supports M Y (InqBTFormula.depAtom (L := Language.arithmetic) [x] y z).toInqBTe ↔
      ∀ g₁ ∈ Y, ∀ g₂ ∈ Y, g₁ x = g₂ x → g₁ y = g₂ y := by
  rw [← supportsBT_def, supports_depAtom_iff_modelsDep Language.arithmetic Y [x] y (by simpa) hzy]
  change (∀ s ∈ Y, ∀ s' ∈ Y, FirstOrder.evalTuple s [x] = FirstOrder.evalTuple s' [x] →
    FirstOrder.evalTuple s [y] = FirstOrder.evalTuple s' [y]) ↔ _
  simp only [FirstOrder.evalTuple_eq_iff, List.mem_singleton, forall_eq]

private lemma satisfies_and_iff {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    {M : Type z} [L.Structure M] (φ ψ : InqBTeFormula L V) :
    Satisfies M (.and φ ψ) ↔ Satisfies M φ ∧ Satisfies M ψ :=
  ⟨fun h ↦ ⟨fun X hX ↦ (h X hX).1, fun X hX ↦ (h X hX).2⟩,
    fun ⟨h₁, h₂⟩ X hX ↦ ⟨h₁ X hX, h₂ X hX⟩⟩

private lemma finite_Iic_of_equiv_nat {M : Type z} [Language.arithmetic.Structure M]
    (e : M ≃[Language.arithmetic] ℕ) (c : M) :
    Finite { m : M | Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![m, c] } :=
  Finite.of_injective
    (fun m : { m : M | Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![m, c] } ↦
      (⟨e m.1, by simpa [Function.comp_def] using
        (e.map_rel (leSymb : Language.arithmetic.Relations 2) ![m.1, c]).mpr m.2⟩ : Set.Iic (e c)))
    (fun _ _ hab ↦ Subtype.ext (e.injective (congrArg Subtype.val hab)))

/-- **Categoricity of `arithCharSentence`**: a nonempty `Language.arithmetic`-structure satisfies
`arithCharSentence` if and only if it is isomorphic to the standard model `ℕ`. -/
theorem arithCharSentence_categoricity (M : Type z) [Nonempty M]
    [Language.arithmetic.Structure M] :
    Satisfies M arithCharSentence ↔ Nonempty (M ≃[Language.arithmetic] ℕ) := by
  rw [arithCharSentence_def, satisfies_and_iff, satisfies_paMinusClassical_iff]
  constructor
  · rintro ⟨hpa, hfp⟩
    let _ : M ⊨ FirstOrder.Arithmetic.paMinusTheory := hpa
    suffices hsurj : Function.Surjective (FirstOrder.Arithmetic.standardEmbedding M) from
      ⟨((FirstOrder.Arithmetic.nonempty_equiv_nat_iff_surjective_standardEmbedding M).mpr
        hsurj).some.symm⟩
    by_contra hns
    obtain ⟨c, hc⟩ : ∃ c : M, c ∉ Set.range (FirstOrder.Arithmetic.standardEmbedding M) := by
      simpa [Function.Surjective] using hns
    let _ := FirstOrder.Arithmetic.commSemiringOfPaMinus M
    let _ := FirstOrder.Arithmetic.linearOrderOfPaMinus M
    let _ := FirstOrder.Arithmetic.compatibleArithmeticOfPaMinus M
    have hlt : ∀ n : ℕ, FirstOrder.Arithmetic.standardEmbedding M n < c :=
      FirstOrder.Arithmetic.standardEmbedding_lt_of_notMem_range hc
    classical
    let f : M → M := fun a ↦
      if hEx : ∃ n : ℕ, FirstOrder.Arithmetic.standardEmbedding M n = a then
        FirstOrder.Arithmetic.standardEmbedding M (hEx.choose + 1)
      else a
    have hf_inj : Function.Injective f := fun a₁ a₂ ha ↦ by
      dsimp only [f] at ha; split_ifs at ha with h₁ h₂ h₂
      · exact h₁.choose_spec.symm.trans ((congrArg (FirstOrder.Arithmetic.standardEmbedding M)
          (Nat.succ.inj ((FirstOrder.Arithmetic.standardEmbedding M).injective ha))).trans
          h₂.choose_spec)
      · exact False.elim (h₂ ⟨h₁.choose + 1, ha⟩)
      · exact False.elim (h₁ ⟨h₂.choose + 1, ha.symm⟩)
      · exact ha
    have hf_le : ∀ a : M, a ≤ c → f a ≤ c := fun a hac ↦ by
      dsimp only [f]; split_ifs with hEx <;> first | exact (hlt (hEx.choose + 1)).le | exact hac
    let R : Set (M × M) := { p : M × M | p.1 ≤ c ∧ p.2 = f p.1 }
    let g₀ : FirstOrder.Assignment ℕ M := fun _ ↦ Classical.arbitrary M
    let Y : FirstOrder.Team ℕ M :=
      (fun p : M × M ↦
        Function.update (Function.update (Function.update g₀ 0 c) 1 p.1) 2 p.2) '' R
    have hYXc : Y ⊆ teamUpdateUniv (teamUpdateUniv (teamUpdateConst {g₀} 0 c) 1) 2 := by
      rintro _ ⟨⟨a, b⟩, _, rfl⟩
      exact mem_teamUpdateUniv_iff.mpr ⟨_, mem_teamUpdateUniv_iff.mpr
        ⟨_, (mem_teamUpdateConst_iff).mpr ⟨g₀, rfl, rfl⟩, a, rfl⟩, b, rfl⟩
    have hYc : ∀ g ∈ Y, g 0 = c := by rintro _ ⟨⟨a, b⟩, _, rfl⟩; simp
    have hYrel : teamRel Y 1 2 = R := by
      ext ⟨a, b⟩; simp only [mem_teamRel_iff, Y, Set.mem_image, Prod.exists]
      exact ⟨fun ⟨_, ⟨a', b', hab', rfl⟩, ha, hb⟩ ↦ by
          simp only [Function.update_of_ne (by decide : (1 : ℕ) ≠ 2),
            Function.update_self] at ha hb
          exact ha ▸ hb ▸ hab',
        fun hab ↦ ⟨_, ⟨a, b, hab, rfl⟩, by simp, by simp⟩⟩
    have hR : ∀ g ∈ Y, g 1 ≤ c ∧ g 2 = f (g 1) :=
      fun g hg ↦ show (g 1, g 2) ∈ R from hYrel ▸ ⟨g, hg, rfl, rfl⟩
    have hYne : Y.Nonempty := ⟨_, ⟨(FirstOrder.Arithmetic.standardEmbedding M 0,
      f (FirstOrder.Arithmetic.standardEmbedding M 0)), ⟨(hlt 0).le, rfl⟩, rfl⟩⟩
    have h1 : Supports M Y (leAtomArith 1 0) := (supports_leAtomArith_iff Y 1 0).mpr fun g hg ↦
      by rw [hYc g hg, relMap_leSymb]; exact (hR g hg).1
    have h2 : Supports M Y (leAtomArith 2 0) := (supports_leAtomArith_iff Y 2 0).mpr fun g hg ↦
      by rw [hYc g hg, relMap_leSymb]; exact (hR g hg).2 ▸ hf_le (g 1) (hR g hg).1
    have h3 : Supports M Y (InqBTFormula.depAtom [1] 2 5).toInqBTe :=
      (supports_depAtom_pair_iff Y (by decide) (by decide)).mpr fun g₁ hg₁ g₂ hg₂ h12 ↦
        (hR g₁ hg₁).2.trans ((congrArg f h12).trans (hR g₂ hg₂).2.symm)
    have h4 : Supports M Y (InqBTFormula.depAtom [2] 1 5).toInqBTe :=
      (supports_depAtom_pair_iff Y (by decide) (by decide)).mpr fun g₁ hg₁ g₂ hg₂ h21 ↦
        hf_inj ((hR g₁ hg₁).2.symm.trans (h21.trans (hR g₂ hg₂).2))
    have h5 : Supports M Y (.exInq 3 (.and (leAtomArith 3 0) (neAtomArith 3 2))) := by
      rw [supports_exInq_pred_iff hYne hYc (by decide) (by decide)]
      refine ⟨FirstOrder.Arithmetic.standardEmbedding M 0,
        by rw [relMap_leSymb]; exact (hlt 0).le, fun g hg heq ↦ ?_⟩
      have hf0 : f (g 1) = FirstOrder.Arithmetic.standardEmbedding M 0 :=
        (hR g hg).2.symm.trans heq.symm
      dsimp only [f] at hf0; split_ifs at hf0 with hEx
      · exact Nat.succ_ne_zero _ ((FirstOrder.Arithmetic.standardEmbedding M).injective hf0)
      · exact hEx ⟨0, hf0.symm⟩
    have hImp := hfp {g₀} (Set.singleton_nonempty g₀)
    rw [finitePredecessorsSentence_eq, supports_allConst] at hImp
    have hImpC := hImp c; rw [supports_allRange, supports_allRange, supports_imp] at hImpC
    have hCons := hImpC Y hYXc ⟨h1, h2, h3, h4, h5⟩
    rw [finitePredCons, supports_exInq_pred_iff hYne hYc (by decide) (by decide)] at hCons
    rcases hCons with ⟨d, hdc, hdne⟩
    have hdc' : d ≤ c := by rw [relMap_leSymb] at hdc; exact hdc
    obtain ⟨g, hgY, hgx, _⟩ : (d, f d) ∈ teamRel Y 1 2 := hYrel ▸ ⟨hdc', rfl⟩
    exact hdne g hgY hgx.symm
  · rintro ⟨e⟩
    refine ⟨(Language.Theory.model_iff FirstOrder.Arithmetic.paMinusTheory).mpr fun σ hσ ↦
        (StrongHomClass.realize_sentence e.symm σ).mp
          (Language.Theory.realize_sentence_of_mem FirstOrder.Arithmetic.paMinusTheory hσ),
      fun X _ ↦ ?_⟩
    rw [finitePredecessorsSentence_eq, supports_allConst]; intro c
    rw [supports_allRange, supports_allRange, supports_imp]; intro Y hYX ⟨_, h2, _, h4, h5⟩
    rcases Y.eq_empty_or_nonempty with rfl | hYne; · exact supports_empty M finitePredCons
    have hYc : ∀ g ∈ Y, g 0 = c := fun g hg ↦ by
      obtain ⟨_, hg', _, rfl⟩ := mem_teamUpdateUniv_iff.mp (hYX hg)
      obtain ⟨_, hg'', _, rfl⟩ := mem_teamUpdateUniv_iff.mp hg'
      obtain ⟨_, _, rfl⟩ := mem_teamUpdateConst_iff.mp hg''; simp
    rw [supports_leAtomArith_iff] at h2
    rw [supports_depAtom_pair_iff Y (by decide) (by decide)] at h4
    rw [supports_exInq_pred_iff hYne hYc (by decide) (by decide)] at h5
    rcases h5 with ⟨b₀, hb₀c, hb₀ne⟩
    let Ic := { m : M | Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![m, c] }
    let _ : Finite Ic := finite_Iic_of_equiv_nat e c
    by_contra hnotcons
    rw [finitePredCons, supports_exInq_pred_iff hYne hYc (by decide) (by decide)] at hnotcons
    push Not at hnotcons
    have htot : ∀ d : Ic, ∃ b : Ic, ∃ g ∈ Y, g 1 = d.1 ∧ g 2 = b.1 := fun ⟨d, hdc⟩ ↦ by
      obtain ⟨g, hgY, hgd⟩ := hnotcons d hdc; have hg2c := h2 g hgY; rw [hYc g hgY] at hg2c
      exact ⟨⟨g 2, hg2c⟩, g, hgY, hgd.symm, rfl⟩
    classical
    let f : Ic → Ic := fun d ↦ (htot d).choose
    have hf_inj : Function.Injective f := fun d₁ d₂ hd ↦ by
      obtain ⟨g₁, hg₁, hd₁, hb₁⟩ := (htot d₁).choose_spec
      obtain ⟨g₂, hg₂, hd₂, hb₂⟩ := (htot d₂).choose_spec
      exact Subtype.ext (hd₁ ▸ hd₂ ▸
        h4 g₁ hg₁ g₂ hg₂ (hb₁.trans ((congrArg Subtype.val hd).trans hb₂.symm)))
    obtain ⟨d, hd⟩ := Finite.surjective_of_injective hf_inj ⟨b₀, hb₀c⟩
    obtain ⟨g, hgY, _, hgb⟩ := (htot d).choose_spec; dsimp only [f] at hd; rw [hd] at hgb
    exact hb₀ne g hgY hgb.symm

/-! ### 3. Gödel Coding, Arithmetical Hierarchy Definability, and Non-Arithmetical Validities -/

/-- Explicit Cantor-pairing Gödel numbering of `Language.arithmetic.Term ℕ`. -/
def encodeArithTerm : Language.arithmetic.Term ℕ → ℕ
  | .var x => Nat.pair 0 x
  | .func (.inl .zero) _ => Nat.pair 1 0
  | .func (.inl .one) _ => Nat.pair 2 0
  | .func (.inl .add) ts => Nat.pair 3 (Nat.pair (encodeArithTerm (ts 0)) (encodeArithTerm (ts 1)))
  | .func (.inl .mul) ts => Nat.pair 4 (Nat.pair (encodeArithTerm (ts 0)) (encodeArithTerm (ts 1)))
  | .func (.inr f) _ => f.elim

theorem encodeArithTerm_injective : Function.Injective encodeArithTerm := by
  intro t₁; induction t₁ with
  | var _ =>
    rintro (_ | ⟨f₂ | f₂, _⟩) h
    · simpa [encodeArithTerm] using h
    · cases f₂ <;> simp [encodeArithTerm] at h
    · exact f₂.elim
  | func f₁ _ ih =>
    rcases f₁ with f₁ | f₁; swap; · exact f₁.elim
    rintro (_ | ⟨f₂ | f₂, _⟩) h
    · cases f₁ <;> simp [encodeArithTerm] at h
    · cases f₁ <;> cases f₂ <;> simp only [encodeArithTerm, Nat.pair_eq_pair] at h
      all_goals try exact False.elim (by omega)
      · exact congrArg _ (funext fun i : Fin 0 ↦ i.elim0)
      · exact congrArg _ (funext fun i : Fin 0 ↦ i.elim0)
      · exact congrArg _ (funext (Fin.forall_fin_two.mpr ⟨ih 0 h.2.1, ih 1 h.2.2⟩))
      · exact congrArg _ (funext (Fin.forall_fin_two.mpr ⟨ih 0 h.2.1, ih 1 h.2.2⟩))
    · exact f₂.elim

private lemma encodeArithTerm_relabel_eq_encodeTerm {k : ℕ}
    (t : Language.arithmetic.Term (Empty ⊕ Fin k)) :
    encodeArithTerm (t.relabel (Sum.elim Empty.elim Fin.val)) =
      FirstOrder.Arithmetic.encodeTerm t := by
  induction t with
  | var x => rcases x with e | _ <;> first | exact e.elim | rfl
  | func f ts ih =>
    rcases f with f | f; swap; · exact f.elim
    cases f with
    | zero | one => rfl
    | add | mul =>
      change Nat.pair _ (Nat.pair (encodeArithTerm ((ts 0).relabel _))
          (encodeArithTerm ((ts 1).relabel _))) =
        Nat.pair _ (Nat.pair (FirstOrder.Arithmetic.encodeTerm (ts 0))
          (FirstOrder.Arithmetic.encodeTerm (ts 1)))
      rw [ih 0, ih 1]

/-- Explicit Cantor-pairing Gödel numbering of `Atom Language.arithmetic ℕ`. -/
def encodeArithAtom : Atom Language.arithmetic ℕ → ℕ
  | .equal t₁ t₂ => Nat.pair 0 (Nat.pair (encodeArithTerm t₁) (encodeArithTerm t₂))
  | .rel (.inl r) _ => r.elim
  | .rel (.inr .le) ts => Nat.pair 1 (Nat.pair (encodeArithTerm (ts 0)) (encodeArithTerm (ts 1)))

theorem encodeArithAtom_injective : Function.Injective encodeArithAtom := by
  rintro (⟨_, _⟩ | ⟨r₁ | r₁, _⟩) (⟨_, _⟩ | ⟨r₂ | r₂, _⟩) h
  all_goals try exact r₁.elim
  all_goals try exact r₂.elim
  · simp only [encodeArithAtom, Nat.pair_eq_pair, true_and] at h
    rw [encodeArithTerm_injective h.1, encodeArithTerm_injective h.2]
  · cases r₂; simp [encodeArithAtom] at h
  · cases r₁; simp [encodeArithAtom] at h
  · cases r₁; cases r₂; simp only [encodeArithAtom, Nat.pair_eq_pair, true_and] at h
    exact congrArg _ (funext (Fin.forall_fin_two.mpr
      ⟨encodeArithTerm_injective h.1, encodeArithTerm_injective h.2⟩))

/-- Explicit Cantor-pairing Gödel numbering of `InqBTeFormula Language.arithmetic ℕ`. -/
def encodeInqBTeArith : InqBTeFormula Language.arithmetic ℕ → ℕ
  | .atom a => Nat.pair 0 (encodeArithAtom a)
  | .bot => Nat.pair 1 0
  | .and φ ψ => Nat.pair 2 (Nat.pair (encodeInqBTeArith φ) (encodeInqBTeArith ψ))
  | .orI φ ψ => Nat.pair 3 (Nat.pair (encodeInqBTeArith φ) (encodeInqBTeArith ψ))
  | .imp φ ψ => Nat.pair 4 (Nat.pair (encodeInqBTeArith φ) (encodeInqBTeArith ψ))
  | .allConst x φ => Nat.pair 5 (Nat.pair x (encodeInqBTeArith φ))
  | .exInq x φ => Nat.pair 6 (Nat.pair x (encodeInqBTeArith φ))
  | .allRange x φ => Nat.pair 7 (Nat.pair x (encodeInqBTeArith φ))

theorem encodeInqBTeArith_injective : Function.Injective encodeInqBTeArith := by
  intro φ₁; induction φ₁ with
  | atom _ =>
    intro φ₂ h; cases φ₂ <;> simp only [encodeInqBTeArith, Nat.pair_eq_pair] at h
    all_goals first | exact congrArg InqBTeFormula.atom (encodeArithAtom_injective h.2) |
      exact False.elim (by omega)
  | bot =>
    intro φ₂ h; cases φ₂ <;> simp only [encodeInqBTeArith, Nat.pair_eq_pair] at h
    all_goals first | rfl | exact False.elim (by omega)
  | and _ _ ih₁ ih₂ | orI _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    intro φ₂ h; cases φ₂ <;> simp only [encodeInqBTeArith, Nat.pair_eq_pair] at h
    all_goals first | exact False.elim (by omega) | rw [ih₁ h.2.1, ih₂ h.2.2]
  | allConst _ _ ih | exInq _ _ ih | allRange _ _ ih =>
    intro φ₂ h; cases φ₂ <;> simp only [encodeInqBTeArith, Nat.pair_eq_pair] at h
    all_goals first | exact False.elim (by omega) | rw [h.2.1, ih h.2.2]

private lemma lt_pair_of_three_le {t b : ℕ} (ht : 3 ≤ t) : b < Nat.pair t b := by
  rw [Nat.pair]; split_ifs with h
  · have hlt : b * 1 < b * b := Nat.mul_lt_mul_of_pos_left (by omega) (by omega); omega
  · nlinarith
private lemma unpair_fst_lt_pair_three (b : ℕ) : b.unpair.1 < Nat.pair 3 b :=
  lt_of_le_of_lt (Nat.unpair_left_le b) (lt_pair_of_three_le (by omega))
private lemma unpair_snd_lt_pair_three (b : ℕ) : b.unpair.2 < Nat.pair 3 b :=
  lt_of_le_of_lt (Nat.unpair_right_le b) (lt_pair_of_three_le (by omega))

private def transCodeAux (c k : ℕ) : ℕ :=
  if h3 : c.unpair.1 = 3 then
    have hlt1 : c.unpair.2.unpair.1 < c :=
      (unpair_fst_lt_pair_three c.unpair.2).trans_eq (h3 ▸ Nat.pair_unpair c)
    have hlt2 : c.unpair.2.unpair.2 < c :=
      (unpair_snd_lt_pair_three c.unpair.2).trans_eq (h3 ▸ Nat.pair_unpair c)
    Nat.pair 4
      (Nat.pair (transCodeAux c.unpair.2.unpair.1 k) (transCodeAux c.unpair.2.unpair.2 k))
  else if h4 : c.unpair.1 = 4 then
    have hlt : c.unpair.2 < c := (lt_pair_of_three_le (by omega)).trans_eq (h4 ▸ Nat.pair_unpair c)
    Nat.pair 5 (Nat.pair k (transCodeAux c.unpair.2 (k + 1)))
  else if c.unpair.1 = 0 then Nat.pair 1 0
  else if c.unpair.1 = 1 then Nat.pair 0 (Nat.pair 0 c.unpair.2)
  else if c.unpair.1 = 2 then Nat.pair 0 (Nat.pair 1 c.unpair.2) else 0
termination_by c

private lemma transCodeAux_eq (c k : ℕ) :
    transCodeAux c k =
      if c.unpair.1 = 3 then Nat.pair 4 (Nat.pair
        (transCodeAux c.unpair.2.unpair.1 k) (transCodeAux c.unpair.2.unpair.2 k))
      else if c.unpair.1 = 4 then Nat.pair 5 (Nat.pair k (transCodeAux c.unpair.2 (k + 1)))
      else if c.unpair.1 = 0 then Nat.pair 1 0
      else if c.unpair.1 = 1 then Nat.pair 0 (Nat.pair 0 c.unpair.2)
      else if c.unpair.1 = 2 then Nat.pair 0 (Nat.pair 1 c.unpair.2) else 0 := by
  rw [transCodeAux]
  by_cases h3 : c.unpair.1 = 3 <;> simp only [h3, ↓reduceDIte, ↓reduceIte]
  by_cases h4 : c.unpair.1 = 4 <;> simp only [h4, ↓reduceDIte, ↓reduceIte]

private lemma primrec_transCodeAux : Primrec (fun p : ℕ × ℕ ↦ transCodeAux p.1 p.2) := by
  let l : ℕ × ℕ → List (ℕ × ℕ) := fun p ↦
    if p.1.unpair.1 = 3 then [(p.1.unpair.2.unpair.1, p.2), (p.1.unpair.2.unpair.2, p.2)]
    else if p.1.unpair.1 = 4 then [(p.1.unpair.2, p.2 + 1)] else []
  let g : ℕ × ℕ → List ℕ → Option ℕ := fun p vals ↦ some (
    if p.1.unpair.1 = 3 then Nat.pair 4 (Nat.pair (vals.getD 0 0) (vals.getD 1 0))
    else if p.1.unpair.1 = 4 then Nat.pair 5 (Nat.pair p.2 (vals.getD 0 0))
    else if p.1.unpair.1 = 0 then Nat.pair 1 0
    else if p.1.unpair.1 = 1 then Nat.pair 0 (Nat.pair 0 p.1.unpair.2)
    else if p.1.unpair.1 = 2 then Nat.pair 0 (Nat.pair 1 p.1.unpair.2) else 0)
  have htag : Primrec (fun p : ℕ × ℕ ↦ p.1.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)
  have hbody : Primrec (fun p : ℕ × ℕ ↦ p.1.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)
  have hl : Primrec l := Primrec.ite (Primrec.eq.comp htag (Primrec.const 3))
    (Primrec.list_cons.comp ((Primrec.fst.comp (Primrec.unpair.comp hbody)).pair Primrec.snd)
      (Primrec.list_cons.comp ((Primrec.snd.comp (Primrec.unpair.comp hbody)).pair Primrec.snd)
        (Primrec.const [])))
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 4))
      (Primrec.list_cons.comp (hbody.pair (Primrec.succ.comp Primrec.snd)) (Primrec.const []))
      (Primrec.const []))
  have hg : Primrec₂ g := by
    refine Primrec.option_some.comp ?_
    have htag2 : Primrec (fun q : (ℕ × ℕ) × List ℕ ↦ q.1.1.unpair.1) := htag.comp Primrec.fst
    have hbody2 : Primrec (fun q : (ℕ × ℕ) × List ℕ ↦ q.1.1.unpair.2) := hbody.comp Primrec.fst
    have hv0 : Primrec (fun q : (ℕ × ℕ) × List ℕ ↦ q.2.getD 0 0) :=
      (Primrec.list_getD (0 : ℕ)).comp Primrec.snd (Primrec.const 0)
    have hv1 : Primrec (fun q : (ℕ × ℕ) × List ℕ ↦ q.2.getD 1 0) :=
      (Primrec.list_getD (0 : ℕ)).comp Primrec.snd (Primrec.const 1)
    exact Primrec.ite (Primrec.eq.comp htag2 (Primrec.const 3))
        (Primrec₂.natPair.comp (Primrec.const 4) (Primrec₂.natPair.comp hv0 hv1)) <|
      Primrec.ite (Primrec.eq.comp htag2 (Primrec.const 4)) (Primrec₂.natPair.comp
        (Primrec.const 5) (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) hv0)) <|
      Primrec.ite (Primrec.eq.comp htag2 (Primrec.const 0)) (Primrec.const (Nat.pair 1 0)) <|
      Primrec.ite (Primrec.eq.comp htag2 (Primrec.const 1)) (Primrec₂.natPair.comp
        (Primrec.const 0) (Primrec₂.natPair.comp (Primrec.const 0) hbody2)) <|
      Primrec.ite (Primrec.eq.comp htag2 (Primrec.const 2)) (Primrec₂.natPair.comp
        (Primrec.const 0) (Primrec₂.natPair.comp (Primrec.const 1) hbody2)) (Primrec.const 0)
  refine Primrec.nat_omega_rec' (fun p : ℕ × ℕ ↦ transCodeAux p.1 p.2) Primrec.fst hl hg ?_ ?_
  · intro ⟨c, k⟩ p' hp'; dsimp only [l] at hp'; split_ifs at hp' with h3 h4
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl
      · exact (unpair_fst_lt_pair_three c.unpair.2).trans_eq (h3 ▸ Nat.pair_unpair c)
      · exact (unpair_snd_lt_pair_three c.unpair.2).trans_eq (h3 ▸ Nat.pair_unpair c)
    · rw [List.mem_singleton] at hp'; subst hp'
      exact (lt_pair_of_three_le (by decide : 3 ≤ 4)).trans_eq (h4 ▸ Nat.pair_unpair c)
    · simp at hp'
  · intro ⟨c, k⟩; rw [transCodeAux_eq]; dsimp only [g, l]; split_ifs <;> simp

private lemma transCodeAux_tag (t b k : ℕ) (ht3 : t ≠ 3) (ht4 : t ≠ 4) :
    transCodeAux (Nat.pair t b) k =
      if t = 0 then Nat.pair 1 0 else if t = 1 then Nat.pair 0 (Nat.pair 0 b)
      else if t = 2 then Nat.pair 0 (Nat.pair 1 b) else 0 := by
  rw [transCodeAux_eq, Nat.unpair_pair]; simp only [ht3, ht4, ↓reduceIte]

private lemma transCodeAux_encodeBoundedFormula :
    ∀ {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty k),
      transCodeAux (FirstOrder.Arithmetic.encodeBoundedFormula φ) k =
        encodeInqBTeArith (classicalOfBoundedFormula φ).toInqBTe
  | _, .falsum => by
    rw [show FirstOrder.Arithmetic.encodeBoundedFormula
      (.falsum : Language.arithmetic.BoundedFormula Empty _) = Nat.pair 0 0 from rfl,
      transCodeAux_tag 0 0 _ (by decide) (by decide)]
    simp [classicalOfBoundedFormula, encodeInqBTeArith]
  | _, .equal t₁ t₂ => by
    rw [show FirstOrder.Arithmetic.encodeBoundedFormula (.equal t₁ t₂) = Nat.pair 1 (Nat.pair
      (FirstOrder.Arithmetic.encodeTerm t₁) (FirstOrder.Arithmetic.encodeTerm t₂)) from rfl,
      transCodeAux_tag 1 _ _ (by decide) (by decide)]
    simp only [(by decide : (1 : ℕ) ≠ 0), ↓reduceIte]
    change Nat.pair 0 (Nat.pair 0 _) =
      Nat.pair 0 (Nat.pair 0 (Nat.pair (encodeArithTerm _) (encodeArithTerm _)))
    rw [encodeArithTerm_relabel_eq_encodeTerm, encodeArithTerm_relabel_eq_encodeTerm]
  | _, .rel (.inl r) _ => r.elim
  | _, .rel (.inr .le) ts => by
    rw [show FirstOrder.Arithmetic.encodeBoundedFormula (.rel (.inr .le) ts) = Nat.pair 2
      (Nat.pair (FirstOrder.Arithmetic.encodeTerm (ts 0))
        (FirstOrder.Arithmetic.encodeTerm (ts 1))) from rfl,
      transCodeAux_tag 2 _ _ (by decide) (by decide)]
    simp only [(by decide : (2 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 1), ↓reduceIte]
    change Nat.pair 0 (Nat.pair 1 _) =
      Nat.pair 0 (Nat.pair 1 (Nat.pair (encodeArithTerm _) (encodeArithTerm _)))
    rw [encodeArithTerm_relabel_eq_encodeTerm, encodeArithTerm_relabel_eq_encodeTerm]
  | _, .imp φ₁ φ₂ => by
    rw [show FirstOrder.Arithmetic.encodeBoundedFormula (.imp φ₁ φ₂) = Nat.pair 3 (Nat.pair
      (FirstOrder.Arithmetic.encodeBoundedFormula φ₁)
      (FirstOrder.Arithmetic.encodeBoundedFormula φ₂)) from rfl,
      transCodeAux_eq, Nat.unpair_pair, Nat.unpair_pair]
    simp only [↓reduceIte]
    rw [transCodeAux_encodeBoundedFormula φ₁, transCodeAux_encodeBoundedFormula φ₂]; rfl
  | _, .all φ => by
    rw [show FirstOrder.Arithmetic.encodeBoundedFormula (.all φ) =
      Nat.pair 4 (FirstOrder.Arithmetic.encodeBoundedFormula φ) from rfl,
      transCodeAux_eq, Nat.unpair_pair]
    simp only [(by decide : (4 : ℕ) ≠ 3), ↓reduceIte]
    rw [transCodeAux_encodeBoundedFormula φ]; rfl

private def transSentenceCode (c : ℕ) : ℕ :=
  Nat.pair 4 (Nat.pair (encodeInqBTeArith arithCharSentence) (transCodeAux c 0))
private lemma primrec_transSentenceCode : Primrec transSentenceCode :=
  Primrec₂.natPair.comp (Primrec.const 4)
    (Primrec₂.natPair.comp (Primrec.const (encodeInqBTeArith arithCharSentence))
      (primrec_transCodeAux.comp (Primrec.id.pair (Primrec.const 0))))
private lemma transSentenceCode_encodeSentence (σ : Language.arithmetic.Sentence) :
    transSentenceCode (FirstOrder.Arithmetic.encodeSentence σ) =
      encodeInqBTeArith (.imp arithCharSentence (classicalOfBoundedFormula σ).toInqBTe) := by
  simp only [transSentenceCode, FirstOrder.Arithmetic.encodeSentence_def, encodeInqBTeArith,
    transCodeAux_encodeBoundedFormula]

/-- Every predicate `p : ℕ → Prop` in `TauCeti.ArithmeticalHierarchy.IsSigma ∅ n` is definable
over `ℕ` by a unary formula in `Language.arithmetic`. -/
theorem isSigma_definable_in_arithmetic :
    ∀ (n : ℕ) (p : ℕ → Prop), TauCeti.ArithmeticalHierarchy.IsSigma ∅ n p →
      ∃ φ : Language.arithmetic.BoundedFormula Empty 1,
        ∀ m : ℕ, φ.Realize Empty.elim ![m] ↔ p m := by
  intro n; induction n with
  | zero =>
    intro p hp
    obtain ⟨φ, _, hφ⟩ := FirstOrder.Arithmetic.exists_isOrderSigma1_of_rePred
      (TauCeti.ArithmeticalHierarchy.isSigma_one_empty_iff_rePred.mp hp.one_of_zero)
    exact ⟨φ, hφ⟩
  | succ n ih =>
    intro p hp
    obtain ⟨q, hq, hpq⟩ := TauCeti.ArithmeticalHierarchy.isSigma_succ_iff.mp hp
    have hq' : TauCeti.ArithmeticalHierarchy.IsSigma ∅ n (fun z : ℕ ↦ ¬ q z.unpair) :=
      TauCeti.ArithmeticalHierarchy.isSigma_not_iff.mpr (hq.preimage ComputableIn.unpair)
    obtain ⟨ψ, hψ⟩ := ih _ hq'
    refine ⟨∃' ∃' (FirstOrder.Arithmetic.pairFormula.substBound ![&0, &1, &2] ⊓
      (∼ψ).substBound ![&2]), fun m ↦ ?_⟩
    have h1 (y z : ℕ) : (fun i : Fin 3 ↦ (![(&0 : Language.arithmetic.Term (Empty ⊕ Fin 3)),
        &1, &2] i).realize (Sum.elim Empty.elim (Fin.snoc (Fin.snoc ![m] y) z))) = ![m, y, z] :=
      by ext i; fin_cases i <;> rfl
    have h2 (y z : ℕ) : (fun i : Fin 1 ↦ (![(&2 : Language.arithmetic.Term (Empty ⊕ Fin 3))]
        i).realize (Sum.elim Empty.elim (Fin.snoc (Fin.snoc ![m] y) z))) = ![z] :=
      by ext i; fin_cases i; rfl
    simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      FirstOrder.Language.BoundedFormula.realize_substBound, h1, h2,
      FirstOrder.Arithmetic.realize_pairFormula_iff, BoundedFormula.realize_not, hψ, hpq]
    exact ⟨fun ⟨y, z, hpair, hnq⟩ ↦ ⟨y, by
        have hqzy := Classical.not_not.mp hnq; rwa [← hpair, Nat.unpair_pair] at hqzy⟩,
      fun ⟨y, hqy⟩ ↦ ⟨y, Nat.pair m y, rfl, fun hnot ↦ hnot (by simpa using hqy)⟩⟩

private lemma isValid_imp_iff_forall_satisfies {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    {φ ψ : InqBTeFormula L V} (hφ : φ.freeVars = ∅) (hψ : ψ.freeVars = ∅) :
    IsValid.{u, v, w, 0} (.imp φ ψ) ↔
      ∀ (M : Type) [Nonempty M] [L.Structure M], Satisfies M φ → Satisfies M ψ := by
  refine ⟨fun hVal M _ _ hMφ ↦ ?_, fun hSat M _ _ X Y _ hYφ ↦ ?_⟩
  · let g₀ : FirstOrder.Assignment V M := fun _ ↦ Classical.arbitrary M
    exact (satisfies_iff_supports_of_nonempty hψ (Set.singleton_nonempty g₀)).mpr
      (hVal M {g₀} {g₀} Set.Subset.rfl (hMφ {g₀} (Set.singleton_nonempty g₀)))
  · rcases Y.eq_empty_or_nonempty with rfl | hYne; · exact supports_empty M ψ
    exact hSat M ((satisfies_iff_supports_of_nonempty hφ hYne).mpr hYφ) Y hYne

private lemma isValid_arithChar_imp_iff (σ : Language.arithmetic.Sentence) :
    IsValid.{0, 0, 0, 0} (.imp arithCharSentence (classicalOfBoundedFormula σ).toInqBTe) ↔
      ℕ ⊨ σ := by
  have hSentσ : (classicalOfBoundedFormula σ).toInqBTe.freeVars = ∅ := by
    simp [classicalOfBoundedFormula_sentence_freeVars]
  rw [isValid_imp_iff_forall_satisfies arithCharSentence_freeVars hSentσ]
  refine ⟨fun h ↦ (satisfies_classicalOfBoundedFormula_sentence σ).mp (h ℕ
      ((arithCharSentence_categoricity ℕ).mpr ⟨Language.Equiv.refl Language.arithmetic ℕ⟩)),
    fun hNat M _ _ hMChar ↦ ?_⟩
  obtain ⟨e⟩ := (arithCharSentence_categoricity M).mp hMChar
  rw [satisfies_classicalOfBoundedFormula_sentence]
  exact (StrongHomClass.realize_sentence e.symm σ).mp hNat

/-- The set of Gödel codes of valid `InqBTe` sentences over `Language.arithmetic` does not belong
to any level of the arithmetical hierarchy. -/
theorem corollary3_non_arithmetical_validities :
    ¬ ∃ n : ℕ, TauCeti.ArithmeticalHierarchy.IsSigma ∅ n
      (fun c ↦ ∃ φ : InqBTeFormula Language.arithmetic ℕ,
        encodeInqBTeArith φ = c ∧ IsValid.{0, 0, 0, 0} φ) := by
  rintro ⟨n, hn⟩
  have hPre := hn.preimage (primrec_transSentenceCode.computableIn (O := {Set.oracle ∅}))
  obtain ⟨τ, hτ⟩ := isSigma_definable_in_arithmetic n _ hPre
  refine FirstOrder.Arithmetic.not_exists_truth_formula ⟨τ, fun σ ↦ ?_⟩
  rw [hτ (FirstOrder.Arithmetic.encodeSentence σ), transSentenceCode_encodeSentence,
    ← isValid_arithChar_imp_iff σ]
  exact ⟨fun ⟨_, hEq, hVal⟩ ↦ encodeInqBTeArith_injective hEq ▸ hVal,
    fun hVal ↦ ⟨.imp arithCharSentence (classicalOfBoundedFormula σ).toInqBTe, rfl, hVal⟩⟩

end Papers.arxiv_2603_08646
