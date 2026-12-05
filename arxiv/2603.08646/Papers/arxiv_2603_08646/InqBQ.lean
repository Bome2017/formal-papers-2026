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
public import PaperLib.ModelTheory.MultiSorted.Syntax

/-!
# Inquisitive First-Order Logic (`InqBQ`) and Two-Sorted Relational Encoding

This module formalizes the first part of Section 4 of Kontinen and
Ciardelli (`arXiv:2603.08646`):

1. **First-order information models and `InqBQ` semantics**: `InqBQModel`, world-relative term
   evaluation `inqBQTermRealize`, the eight-clause support relation `InqBQSupports`, sentence
   satisfaction `InqBQSatisfies`, persistency (`InqBQSupports.anti`), the empty-state property
   (`inqBQSupports_empty`), locality (`inqBQSupports_congr`), flatness and Tarskian agreement on
   the classical fragment (`inqBQSupports_singleton_classical_iff`, `inqBQIsFlat_classical`,
   `inqBQSupports_classical_iff`, `inqBQSatisfies_classicalSentence_iff`), and characterizations
   of `?α`, value questions `λt`, and term dependence `=(t₁, t₂)`.
2. **Two-sorted relational encoding**: the two-sorted signature `twoSortedLang L` over
   `InqSort` (`world` and `elem`) built from `TwoSortedFunc` and `TwoSortedRel`, the structure
   encoding `InqBQModel.toMSStructure`, universe lifting `InqBQModel.ulift`, and the three
   signature-translation equivalences (`P(a)`, `?P(a)`, `∃i x P(x)`).

Proposition 5 and Theorem 4 (together with the `k = q^2` quantifier-rank bound counterexample and
sharp repair) are formalized in `Papers.arxiv_2603_08646.InqBQTheorem4`.

## Main declarations

- `InqBQModel`, `inqBQTermRealize`, `InqBQSupports`, `InqBQSatisfies`.
- `InqBQSupports.anti`, `inqBQSupports_empty`, `inqBQSupports_congr`,
  `inqBQSupports_singleton_classical_iff`, `inqBQIsFlat_classical`, `inqBQSupports_classical_iff`,
  `inqBQSatisfies_classicalSentence_iff`, `inqBQDepTerm`, `inqBQSupports_depTerm_iff`.
- `InqSort`, `worldElemProfile`, `TwoSortedFunc`, `TwoSortedRel`, `twoSortedLang`,
  `InqBQModel.carrier`, `InqBQModel.toMSStructure`, `InqBQModel.ulift`.
- `inqBQ_table_atom_iff`, `inqBQ_table_qmark_iff`, `inqBQ_table_exInq_iff`.

## Source correspondence

Corresponds to `Kontinen_Ciardelli.tex`, Section 4, lines 408–448:
- Basic notions (lines 408–424): `InqBQModel`, `inqBQTermRealize`, `InqBQSupports`,
  `InqBQSatisfies`, `InqBQSupports.anti`, `inqBQSupports_empty`, `inqBQSupports_classical_iff`.
- Relational encoding and translation table (lines 426–448): `InqSort`, `TwoSortedFunc`,
  `TwoSortedRel`, `twoSortedLang`, `InqBQModel.toMSStructure`, `inqBQ_table_atom_iff`,
  `inqBQ_table_qmark_iff`, `inqBQ_table_exInq_iff`.

## Formalization Notes

See `Papers/arxiv_2603_08646/InqBQTheorem4.lean` for the `k = q^2` bound counterexample.
-/

@[expose] public section

namespace Papers.arxiv_2603_08646

open FirstOrder FirstOrder.Language FirstOrder.MSLanguage

universe u v w w₁ w₂

/-! ### 1. First-Order Information Models and `InqBQ` Semantics -/

/-- A first-order information model `M = (W, D, I)` over a language `L`, consisting of a
nonempty set of worlds `W`, a nonempty domain of individuals `D`, and a world-relative
`L`-structure `interp w` on `D` for each world `w ∈ W`. -/
structure InqBQModel (L : Language.{u, v}) : Type (max u v (w₁ + 1)) where
  /-- Set of possible worlds. -/
  W : Type w₁
  /-- Common domain of individuals across all worlds. -/
  D : Type w₁
  /-- Nonemptiness of the world domain `W`. -/
  nonemptyW : Nonempty W := by infer_instance
  /-- Nonemptiness of the individual domain `D`. -/
  nonemptyD : Nonempty D := by infer_instance
  /-- World-relative `L`-structure `M_w = (D, I_w)` for each world `w : W`. -/
  interp : W → L.Structure D

instance instNonemptyInqBQModelW {L : Language.{u, v}} (M : InqBQModel.{u, v, w₁} L) :
    Nonempty M.W := M.nonemptyW

instance instNonemptyInqBQModelD {L : Language.{u, v}} (M : InqBQModel.{u, v, w₁} L) :
    Nonempty M.D := M.nonemptyD

/-- World-relative term denotation `[t]_w^g` in an information model `M`. -/
def inqBQTermRealize {L : Language.{u, v}} {V : Type w} (M : InqBQModel.{u, v, w₁} L)
    (w : M.W) (g : V → M.D) : L.Term V → M.D
  | .var x => g x
  | .func f ts =>
    let _ := M.interp w
    Structure.funMap f (fun i ↦ inqBQTermRealize M w g (ts i))

@[simp, grind =] lemma inqBQTermRealize_var {L : Language.{u, v}} {V : Type w}
    (M : InqBQModel.{u, v, w₁} L) (w : M.W) (g : V → M.D) (x : V) :
    inqBQTermRealize M w g (.var x) = g x := rfl

@[simp, grind =] lemma inqBQTermRealize_func {L : Language.{u, v}} {V : Type w}
    (M : InqBQModel.{u, v, w₁} L) (w : M.W) (g : V → M.D) {n : ℕ}
    (f : L.Functions n) (ts : Fin n → L.Term V) :
    inqBQTermRealize M w g (.func f ts) =
      @Structure.funMap L M.D (M.interp w) n f (fun i ↦ inqBQTermRealize M w g (ts i)) := rfl

/-- `inqBQTermRealize` agrees with Mathlib's `Term.realize` in `M.interp w`. -/
lemma inqBQTermRealize_eq_termRealize {L : Language.{u, v}} {V : Type w}
    (M : InqBQModel.{u, v, w₁} L) (w : M.W) (g : V → M.D) (t : L.Term V) :
    inqBQTermRealize M w g t = @Term.realize L M.D (M.interp w) V g t := by
  let _ := M.interp w
  induction t with
  | var _ => rfl
  | func f ts ih =>
    simp only [inqBQTermRealize_func, Term.realize_func]
    congr 1; funext i; exact ih i

/-- World-relative term realization depends only on `g` restricted to `termVars t`. -/
theorem inqBQTermRealize_congr {L : Language.{u, v}} {V : Type w}
    (M : InqBQModel.{u, v, w₁} L) (w : M.W) {g₁ g₂ : V → M.D} (t : L.Term V)
    (h : ∀ x ∈ termVars t, g₁ x = g₂ x) :
    inqBQTermRealize M w g₁ t = inqBQTermRealize M w g₂ t := by
  rw [inqBQTermRealize_eq_termRealize, inqBQTermRealize_eq_termRealize]
  let _ := M.interp w
  exact realize_term_congr t h

/-- Support relation `M, s ⊨_g φ` for `InqBQ` over an information model `M`, an information
state `s ⊆ M.W`, and an assignment `g : V → M.D`. -/
def InqBQSupports {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (M : InqBQModel.{u, v, w₁} L) (s : Set M.W) (g : V → M.D) :
    InqBTFormula L V → Prop
  | .atom (.equal t₁ t₂) =>
      ∀ w ∈ s, inqBQTermRealize M w g t₁ = inqBQTermRealize M w g t₂
  | .atom (.rel R ts) =>
      ∀ w ∈ s, @Structure.RelMap L M.D (M.interp w) _ R
        (fun i ↦ inqBQTermRealize M w g (ts i))
  | .bot => s = ∅
  | .and φ ψ => InqBQSupports M s g φ ∧ InqBQSupports M s g ψ
  | .orI φ ψ => InqBQSupports M s g φ ∨ InqBQSupports M s g ψ
  | .imp φ ψ => ∀ t ⊆ s, InqBQSupports M t g φ → InqBQSupports M t g ψ
  | .allConst x φ => ∀ d : M.D, InqBQSupports M s (Function.update g x d) φ
  | .exInq x φ => ∃ d : M.D, InqBQSupports M s (Function.update g x d) φ

@[simp, grind =] lemma inqBQSupports_atom_equal {L : Language.{u, v}} {V : Type w}
    [DecidableEq V] (M : InqBQModel.{u, v, w₁} L) (s : Set M.W) (g : V → M.D)
    (t₁ t₂ : L.Term V) :
    InqBQSupports M s g (.atom (.equal t₁ t₂)) ↔
      ∀ w ∈ s, inqBQTermRealize M w g t₁ = inqBQTermRealize M w g t₂ := Iff.rfl

@[simp, grind =] lemma inqBQSupports_atom_rel {L : Language.{u, v}} {V : Type w}
    [DecidableEq V] (M : InqBQModel.{u, v, w₁} L) (s : Set M.W) (g : V → M.D)
    {n : ℕ} (R : L.Relations n) (ts : Fin n → L.Term V) :
    InqBQSupports M s g (.atom (.rel R ts)) ↔
      ∀ w ∈ s, @Structure.RelMap L M.D (M.interp w) n R
        (fun i ↦ inqBQTermRealize M w g (ts i)) := Iff.rfl

lemma inqBQSupports_atom_iff {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (M : InqBQModel.{u, v, w₁} L) (s : Set M.W) (g : V → M.D) (a : Atom L V) :
    InqBQSupports M s g (.atom a) ↔
      ∀ w ∈ s, @Atom.Realize L V M.D (M.interp w) g a := by
  cases a with
  | equal t₁ t₂ =>
    rw [inqBQSupports_atom_equal]
    refine forall₂_congr fun w _ ↦ ?_
    let _ := M.interp w
    rw [Atom.realize_equal, inqBQTermRealize_eq_termRealize, inqBQTermRealize_eq_termRealize]
  | rel R ts =>
    rw [inqBQSupports_atom_rel]
    refine forall₂_congr fun w _ ↦ ?_
    let _ := M.interp w
    rw [Atom.realize_rel]
    exact iff_of_eq (congrArg (Structure.RelMap R)
      (funext fun i ↦ inqBQTermRealize_eq_termRealize M w g (ts i)))

@[simp, grind =] lemma inqBQSupports_bot {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (M : InqBQModel.{u, v, w₁} L) (s : Set M.W) (g : V → M.D) :
    InqBQSupports M s g (.bot : InqBTFormula L V) ↔ s = ∅ := Iff.rfl

@[simp, grind =] lemma inqBQSupports_and {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (M : InqBQModel.{u, v, w₁} L) (s : Set M.W) (g : V → M.D) (φ ψ : InqBTFormula L V) :
    InqBQSupports M s g (.and φ ψ) ↔
      InqBQSupports M s g φ ∧ InqBQSupports M s g ψ := Iff.rfl

@[simp, grind =] lemma inqBQSupports_orI {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (M : InqBQModel.{u, v, w₁} L) (s : Set M.W) (g : V → M.D) (φ ψ : InqBTFormula L V) :
    InqBQSupports M s g (.orI φ ψ) ↔
      InqBQSupports M s g φ ∨ InqBQSupports M s g ψ := Iff.rfl

@[simp, grind =] lemma inqBQSupports_imp {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (M : InqBQModel.{u, v, w₁} L) (s : Set M.W) (g : V → M.D) (φ ψ : InqBTFormula L V) :
    InqBQSupports M s g (.imp φ ψ) ↔
      ∀ t ⊆ s, InqBQSupports M t g φ → InqBQSupports M t g ψ := Iff.rfl

@[simp, grind =] lemma inqBQSupports_allConst {L : Language.{u, v}} {V : Type w}
    [DecidableEq V] (M : InqBQModel.{u, v, w₁} L) (s : Set M.W) (g : V → M.D)
    (x : V) (φ : InqBTFormula L V) :
    InqBQSupports M s g (.allConst x φ) ↔
      ∀ d : M.D, InqBQSupports M s (Function.update g x d) φ := Iff.rfl

@[simp, grind =] lemma inqBQSupports_exInq {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (M : InqBQModel.{u, v, w₁} L) (s : Set M.W) (g : V → M.D)
    (x : V) (φ : InqBTFormula L V) :
    InqBQSupports M s g (.exInq x φ) ↔
      ∃ d : M.D, InqBQSupports M s (Function.update g x d) φ := Iff.rfl

/-- Satisfaction `M ⊨_g φ` in `InqBQ`: support at the full world state `Set.univ`. -/
def InqBQSatisfies {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (M : InqBQModel.{u, v, w₁} L) (g : V → M.D) (φ : InqBTFormula L V) : Prop :=
  InqBQSupports M Set.univ g φ

lemma inqBQSatisfies_def {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (M : InqBQModel.{u, v, w₁} L) (g : V → M.D) (φ : InqBTFormula L V) :
    InqBQSatisfies M g φ = InqBQSupports M Set.univ g φ := rfl

/-- Support in `InqBQ` depends only on assignment values at free variables of `φ`. -/
theorem inqBQSupports_congr {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (M : InqBQModel.{u, v, w₁} L) (s : Set M.W) {g₁ g₂ : V → M.D} (φ : InqBTFormula L V)
    (h : ∀ x ∈ φ.freeVars, g₁ x = g₂ x) :
    InqBQSupports M s g₁ φ ↔ InqBQSupports M s g₂ φ := by
  induction φ generalizing s g₁ g₂ with
  | atom a =>
    rw [inqBQSupports_atom_iff, inqBQSupports_atom_iff]
    refine forall₂_congr fun w _ ↦ ?_
    let _ := M.interp w
    exact a.realize_congr h
  | bot => exact Iff.rfl
  | and _ _ ih₁ ih₂ =>
    rw [InqBTFormula.freeVars_and] at h
    exact and_congr (ih₁ s fun x hx ↦ h x (Set.mem_union_left _ hx))
      (ih₂ s fun x hx ↦ h x (Set.mem_union_right _ hx))
  | orI _ _ ih₁ ih₂ =>
    rw [InqBTFormula.freeVars_orI] at h
    exact or_congr (ih₁ s fun x hx ↦ h x (Set.mem_union_left _ hx))
      (ih₂ s fun x hx ↦ h x (Set.mem_union_right _ hx))
  | imp _ _ ih₁ ih₂ =>
    rw [InqBTFormula.freeVars_imp] at h
    simp only [inqBQSupports_imp]
    refine forall₂_congr fun t _ ↦ imp_congr
      (ih₁ t fun x hx ↦ h x (Set.mem_union_left _ hx))
      (ih₂ t fun x hx ↦ h x (Set.mem_union_right _ hx))
  | allConst x φ ih =>
    rw [InqBTFormula.freeVars_allConst] at h
    simp only [inqBQSupports_allConst]
    refine forall_congr' fun d ↦ ih s fun y hy ↦ ?_
    by_cases hyx : y = x
    · subst hyx; simp
    · simp only [Function.update_of_ne hyx]; exact h y ⟨hy, hyx⟩
  | exInq x φ ih =>
    rw [InqBTFormula.freeVars_exInq] at h
    simp only [inqBQSupports_exInq]
    refine exists_congr fun d ↦ ih s fun y hy ↦ ?_
    by_cases hyx : y = x
    · subst hyx; simp
    · simp only [Function.update_of_ne hyx]; exact h y ⟨hy, hyx⟩

/-- For a sentence (`φ.freeVars = ∅`), `InqBQSatisfies M g φ` is independent of `g`. -/
theorem inqBQSatisfies_congr_of_sentence {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (M : InqBQModel.{u, v, w₁} L) {φ : InqBTFormula L V} (hSent : φ.freeVars = ∅)
    (g₁ g₂ : V → M.D) : InqBQSatisfies M g₁ φ ↔ InqBQSatisfies M g₂ φ :=
  inqBQSupports_congr M Set.univ φ fun x hx ↦ False.elim (Set.notMem_empty x (hSent ▸ hx))

/-- Persistency in `InqBQ`: support is downward closed under substates `t ⊆ s`. -/
theorem InqBQSupports.anti {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    {M : InqBQModel.{u, v, w₁} L} {s t : Set M.W} {g : V → M.D} {φ : InqBTFormula L V}
    (h : InqBQSupports M s g φ) (hts : t ⊆ s) : InqBQSupports M t g φ := by
  induction φ generalizing s t g with
  | atom a =>
    rw [inqBQSupports_atom_iff] at h ⊢
    exact fun w hw ↦ h w (hts hw)
  | bot => exact Set.subset_empty_iff.mp (h ▸ hts)
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1 hts, ih₂ h.2 hts⟩
  | orI _ _ ih₁ ih₂ => exact h.elim (fun h₁ ↦ Or.inl (ih₁ h₁ hts)) (fun h₂ ↦ Or.inr (ih₂ h₂ hts))
  | imp _ _ _ _ => exact fun u hut hu ↦ h u (hut.trans hts) hu
  | allConst _ _ ih => exact fun d ↦ ih (h d) hts
  | exInq _ _ ih => rcases h with ⟨d, hd⟩; exact ⟨d, ih hd hts⟩

/-- Empty-state property in `InqBQ`: every formula is supported at the empty state `∅`. -/
@[simp] theorem inqBQSupports_empty {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (M : InqBQModel.{u, v, w₁} L) (g : V → M.D) (φ : InqBTFormula L V) :
    InqBQSupports M ∅ g φ := by
  induction φ generalizing g with
  | atom a => rw [inqBQSupports_atom_iff]; exact fun _ h ↦ False.elim h
  | bot => rfl
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ g, ih₂ g⟩
  | orI _ _ ih₁ _ => exact Or.inl (ih₁ g)
  | imp _ _ _ ih₂ => exact fun _ ht _ ↦ (Set.subset_empty_iff.mp ht).symm ▸ ih₂ g
  | allConst _ _ ih => exact fun _ ↦ ih _
  | exInq _ _ ih =>
    rcases M.nonemptyD with ⟨d⟩
    exact ⟨d, ih _⟩

/-- Support of syntactic negation `¬φ` in `InqBQ`: no nonempty substate supports `φ`. -/
lemma inqBQSupports_neg_iff {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (M : InqBQModel.{u, v, w₁} L) (s : Set M.W) (g : V → M.D) (φ : InqBTFormula L V) :
    InqBQSupports M s g φ.neg ↔ ∀ t ⊆ s, InqBQSupports M t g φ → t = ∅ := Iff.rfl

/-- Flatness predicate for `InqBQ` formulas: support at `s` reduces to singleton states `{w}`. -/
def InqBQIsFlat {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (φ : InqBTFormula L V) : Prop :=
  ∀ (M : InqBQModel.{u, v, w₁} L) (s : Set M.W) (g : V → M.D),
    InqBQSupports M s g φ ↔ ∀ w ∈ s, InqBQSupports M {w} g φ

/-- On singleton states `{w}`, support in `InqBQ` for a classical formula coincides with Tarskian
truth in `M.interp w`. -/
theorem inqBQSupports_singleton_classical_iff {L : Language.{u, v}} {V : Type w}
    [DecidableEq V] (M : InqBQModel.{u, v, w₁} L) (w : M.W) (g : V → M.D)
    (φ : ClassicalFormula L V) :
    InqBQSupports M {w} g φ.toInqBT ↔
      @ClassicalFormula.Realize L V _ M.D (M.interp w) g φ := by
  let _ := M.interp w
  induction φ generalizing g with
  | atom a =>
    rw [ClassicalFormula.toInqBT_atom, inqBQSupports_atom_iff, ClassicalFormula.realize_atom]
    simp only [Set.mem_singleton_iff, forall_eq]
  | bot =>
    rw [ClassicalFormula.toInqBT_bot, inqBQSupports_bot, ClassicalFormula.realize_bot]
    exact ⟨fun h ↦ Set.singleton_ne_empty w h, False.elim⟩
  | and φ ψ ih₁ ih₂ =>
    rw [ClassicalFormula.toInqBT_and, inqBQSupports_and, ClassicalFormula.realize_and]
    exact and_congr (ih₁ g) (ih₂ g)
  | imp φ ψ ih₁ ih₂ =>
    rw [ClassicalFormula.toInqBT_imp, inqBQSupports_imp, ClassicalFormula.realize_imp]
    constructor
    · intro h hφ
      exact (ih₂ g).mp (h {w} Set.Subset.rfl ((ih₁ g).mpr hφ))
    · intro h t ht htφ
      rcases Set.subset_singleton_iff_eq.mp ht with rfl | rfl
      · exact inqBQSupports_empty M g _
      · exact (ih₂ g).mpr (h ((ih₁ g).mp htφ))
  | all x φ ih =>
    rw [ClassicalFormula.toInqBT_all, inqBQSupports_allConst, ClassicalFormula.realize_all]
    exact forall_congr' fun d ↦ ih (Function.update g x d)

/-- Every classical formula is flat in `InqBQ`. -/
theorem inqBQIsFlat_classical {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (φ : ClassicalFormula L V) : InqBQIsFlat.{u, v, w, w₁} φ.toInqBT := by
  intro M s g
  induction φ generalizing s g with
  | atom a =>
    rw [ClassicalFormula.toInqBT_atom, inqBQSupports_atom_iff]
    simp only [inqBQSupports_atom_iff, Set.mem_singleton_iff, forall_eq]
  | bot =>
    simp only [ClassicalFormula.toInqBT_bot, inqBQSupports_bot, Set.singleton_ne_empty, imp_false]
    exact ⟨fun h w hw ↦ by subst h; exact False.elim hw, fun h ↦ Set.eq_empty_of_forall_notMem h⟩
  | and φ ψ ih₁ ih₂ =>
    simp only [ClassicalFormula.toInqBT_and, inqBQSupports_and]
    rw [ih₁ s g, ih₂ s g]
    exact ⟨fun ⟨h₁, h₂⟩ w hw ↦ ⟨h₁ w hw, h₂ w hw⟩,
      fun h ↦ ⟨fun w hw ↦ (h w hw).1, fun w hw ↦ (h w hw).2⟩⟩
  | imp φ ψ ih₁ ih₂ =>
    simp only [ClassicalFormula.toInqBT_imp, inqBQSupports_imp]
    constructor
    · intro h w hw t htw htφ
      exact h t (htw.trans (Set.singleton_subset_iff.mpr hw)) htφ
    · intro h t hts htφ
      rw [ih₂ t g]
      intro w hw
      exact h w (hts hw) {w} Set.Subset.rfl ((ih₁ t g).mp htφ w hw)
  | all x φ ih =>
    simp only [ClassicalFormula.toInqBT_all, inqBQSupports_allConst]
    refine ⟨fun h w hw d ↦ ?_, fun h d ↦ ?_⟩
    · exact (ih s (Function.update g x d)).mp (h d) w hw
    · exact (ih s (Function.update g x d)).mpr fun w hw ↦ h w hw d

/-- For classical formulas, `InqBQ` support at state `s` coincides with Tarskian truth in
`M.interp w` for every world `w ∈ s`. -/
theorem inqBQSupports_classical_iff {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (M : InqBQModel.{u, v, w₁} L) (s : Set M.W) (g : V → M.D)
    (φ : ClassicalFormula L V) :
    InqBQSupports M s g φ.toInqBT ↔
      ∀ w ∈ s, @ClassicalFormula.Realize L V _ M.D (M.interp w) g φ := by
  rw [inqBQIsFlat_classical φ M s g]
  exact forall₂_congr fun w _ ↦ inqBQSupports_singleton_classical_iff M w g φ

/-- For a classical formula, `InqBQ` satisfaction coincides with Tarskian satisfaction of
`φ.toFOFormula` in every world structure `M.interp w`. -/
theorem inqBQSatisfies_classicalSentence_iff {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (M : InqBQModel.{u, v, w₁} L) (g : V → M.D) (φ : ClassicalFormula L V) :
    InqBQSatisfies M g φ.toInqBT ↔
      ∀ w : M.W, @Formula.Realize L M.D (M.interp w) V φ.toFOFormula g := by
  rw [inqBQSatisfies_def, inqBQSupports_classical_iff]
  refine ⟨fun h w ↦ ?_, fun h w _ ↦ ?_⟩
  · let _ := M.interp w
    exact (φ.realize_toFOFormula g).mpr (h w trivial)
  · let _ := M.interp w
    exact (φ.realize_toFOFormula g).mp (h w)

/-- Support of `?α` for a classical formula `α` in `InqBQ`: `α` takes the same truth value at
every world `w ∈ s`. -/
theorem inqBQSupports_qmark_classical_iff {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (M : InqBQModel.{u, v, w₁} L) (s : Set M.W) (g : V → M.D) (α : ClassicalFormula L V) :
    InqBQSupports M s g (InqBTFormula.qmark α.toInqBT) ↔
      (∀ w ∈ s, @ClassicalFormula.Realize L V _ M.D (M.interp w) g α) ∨
        (∀ w ∈ s, ¬ @ClassicalFormula.Realize L V _ M.D (M.interp w) g α) := by
  change InqBQSupports M s g (.orI α.toInqBT (.imp α.toInqBT .bot)) ↔ _
  simp only [inqBQSupports_orI, inqBQSupports_imp, inqBQSupports_bot,
    inqBQSupports_classical_iff]
  refine or_congr_right ⟨fun h w hw hα ↦ ?_, fun h t hts ht ↦ ?_⟩
  · exact Set.singleton_ne_empty w (h {w} (Set.singleton_subset_iff.mpr hw)
      (fun w' hw' ↦ (Set.mem_singleton_iff.mp hw').symm ▸ hα))
  · exact Set.eq_empty_of_forall_notMem fun w hw ↦ h w (hts hw) (ht w hw)

/-- Support of a value question `λt := ∀x ?(x = t)` when `x ∉ termVars t`: `[t]_w^g` is
constant across all worlds `w ∈ s`. -/
theorem inqBQSupports_valueQuestion_iff {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (M : InqBQModel.{u, v, w₁} L) (s : Set M.W) (g : V → M.D) (t : L.Term V) {x : V}
    (hx : x ∉ termVars t) :
    InqBQSupports M s g (InqBTFormula.valueQuestion t x) ↔
      ∀ w ∈ s, ∀ w' ∈ s, inqBQTermRealize M w g t = inqBQTermRealize M w' g t := by
  let eqAtom : ClassicalFormula L V := .atom (.equal (.var x) t)
  change InqBQSupports M s g (.allConst x (InqBTFormula.qmark eqAtom.toInqBT)) ↔ _
  simp only [inqBQSupports_allConst, inqBQSupports_qmark_classical_iff]
  have hreal : ∀ (w : M.W) (d : M.D),
      @ClassicalFormula.Realize L V _ M.D (M.interp w) (Function.update g x d) eqAtom ↔
        d = inqBQTermRealize M w g t := by
    intro w d
    let _ := M.interp w
    change @Term.realize L M.D (M.interp w) V (Function.update g x d) (.var x) =
      @Term.realize L M.D (M.interp w) V (Function.update g x d) t ↔ _
    rw [Term.realize_var, Function.update_self, ← inqBQTermRealize_eq_termRealize]
    refine iff_of_eq (congrArg (d = ·) (inqBQTermRealize_congr M w t fun v hv ↦ ?_))
    exact Function.update_of_ne (fun hvx : v = x ↦ hx (hvx ▸ hv)) d g
  simp only [hreal]
  constructor
  · intro h w hw w' hw'
    rcases h (inqBQTermRealize M w g t) with h₁ | h₂
    · exact h₁ w' hw'
    · exact False.elim (h₂ w hw rfl)
  · intro h d
    rcases s.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
    · exact Or.inl fun _ hw ↦ False.elim hw
    · by_cases hd : d = inqBQTermRealize M w₀ g t
      · exact Or.inl fun w hw ↦ hd.trans (h w₀ hw₀ w hw)
      · exact Or.inr fun w hw hdw ↦ hd (hdw.trans (h w hw w₀ hw₀))

/-- Term-level dependence formula `=(t₁, t₂) := λt₁ → λt₂`. -/
def inqBQDepTerm {L : Language.{u, v}} {V : Type w} (t₁ t₂ : L.Term V) (x : V) :
    InqBTFormula L V :=
  .imp (InqBTFormula.valueQuestion t₁ x) (InqBTFormula.valueQuestion t₂ x)

/-- Support of `=(t₁, t₂)` in `InqBQ` characterizes functional dependence `[t₁]_w^g ↦ [t₂]_w^g`
across worlds `w ∈ s`. -/
theorem inqBQSupports_depTerm_iff {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (M : InqBQModel.{u, v, w₁} L) (s : Set M.W) (g : V → M.D) (t₁ t₂ : L.Term V) {x : V}
    (hx₁ : x ∉ termVars t₁) (hx₂ : x ∉ termVars t₂) :
    InqBQSupports M s g (inqBQDepTerm t₁ t₂ x) ↔
      ∀ w₁ ∈ s, ∀ w₂ ∈ s,
        inqBQTermRealize M w₁ g t₁ = inqBQTermRealize M w₂ g t₁ →
          inqBQTermRealize M w₁ g t₂ = inqBQTermRealize M w₂ g t₂ := by
  change InqBQSupports M s g (.imp (InqBTFormula.valueQuestion t₁ x)
    (InqBTFormula.valueQuestion t₂ x)) ↔ _
  rw [inqBQSupports_imp]
  simp only [inqBQSupports_valueQuestion_iff M _ g t₁ hx₁,
    inqBQSupports_valueQuestion_iff M _ g t₂ hx₂]
  constructor
  · intro h w₁ hw₁ w₂ hw₂ ht₁
    refine h {w₁, w₂} (Set.pair_subset hw₁ hw₂) (fun a ha b hb ↦ ?_) w₁
      (Set.mem_insert _ _) w₂ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · exact ht₁
    · exact ht₁.symm
    · rfl
  · intro h u hus hu w₁ hw₁ w₂ hw₂
    exact h w₁ (hus hw₁) w₂ (hus hw₂) (hu w₁ hw₁ w₂ hw₂)

/-! ### 2. Two-Sorted Relational Encoding -/

/-- The two sorts of the relational encoding of an `InqBQ` model: `world` (`w`) and
`elem` (`e`). -/
inductive InqSort : Type
  | world
  | elem
  deriving DecidableEq

/-- Argument sort profile `(world, elem, …, elem)` of length `n + 1` for translated symbols. -/
def worldElemProfile (n : ℕ) : Fin (n + 1) → InqSort :=
  Fin.cases .world (fun _ ↦ .elem)

@[simp, grind =] lemma worldElemProfile_zero (n : ℕ) :
    worldElemProfile n 0 = .world := rfl

@[simp, grind =] lemma worldElemProfile_succ (n : ℕ) (i : Fin n) :
    worldElemProfile n i.succ = .elem := rfl

/-- Function symbols of the two-sorted signature `Σ*`: each `n`-ary function symbol `f` of `L`
yields an `(n + 1)`-ary function symbol `lift f` of profile `(world, elem, …, elem) → elem`. -/
inductive TwoSortedFunc (L : Language.{u, v}) :
    (m : ℕ) → (Fin m → InqSort) → InqSort → Type u
  | lift {n : ℕ} (f : L.Functions n) :
      TwoSortedFunc L (n + 1) (worldElemProfile n) .elem

/-- Relation symbols of the two-sorted signature `Σ*`: each `n`-ary relation symbol `R` of `L`
yields an `(n + 1)`-ary relation symbol `lift R` of profile `(world, elem, …, elem)`. -/
inductive TwoSortedRel (L : Language.{u, v}) :
    (m : ℕ) → (Fin m → InqSort) → Type v
  | lift {n : ℕ} (R : L.Relations n) :
      TwoSortedRel L (n + 1) (worldElemProfile n)

/-- Two-sorted signature `Σ*` associated to a single-sorted signature `Σ = L`. -/
def twoSortedLang (L : Language.{u, v}) : FirstOrder.MSLanguage.{u, v, 0} InqSort where
  Functions := TwoSortedFunc L
  Relations := TwoSortedRel L

/-- Sort-indexed carrier family `(W, D)` associated to an information model `M`. -/
def InqBQModel.carrier {L : Language.{u, v}} (M : InqBQModel.{u, v, w₁} L) : InqSort → Type w₁
  | .world => M.W
  | .elem => M.D

@[simp, grind =] lemma InqBQModel.carrier_world {L : Language.{u, v}}
    (M : InqBQModel.{u, v, w₁} L) : M.carrier .world = M.W := rfl

@[simp, grind =] lemma InqBQModel.carrier_elem {L : Language.{u, v}}
    (M : InqBQModel.{u, v, w₁} L) : M.carrier .elem = M.D := rfl

/-- Two-sorted structure `M* = (W, D, I*)` encoding `M = (W, D, I)`. -/
@[instance_reducible]
def InqBQModel.toMSStructure {L : Language.{u, v}} (M : InqBQModel.{u, v, w₁} L) :
    (twoSortedLang L).MSStructure M.carrier where
  funMap
    | .lift f, x => @Structure.funMap L M.D (M.interp (x 0)) _ f (fun i ↦ x i.succ)
  relMap
    | .lift R => { x | @Structure.RelMap L M.D (M.interp (x 0)) _ R (fun i ↦ x i.succ) }

@[instance_reducible]
instance InqBQModel.instMSStructureCarrier {L : Language.{u, v}}
    (M : InqBQModel.{u, v, w₁} L) : (twoSortedLang L).MSStructure M.carrier :=
  M.toMSStructure

@[simp, grind =] lemma InqBQModel.toMSStructure_funMap {L : Language.{u, v}}
    (M : InqBQModel.{u, v, w₁} L) {n : ℕ} (f : L.Functions n)
    (x : ∀ i : Fin (n + 1), M.carrier (worldElemProfile n i)) :
    MSStructure.funMap (L := twoSortedLang L) (M := M.carrier) (TwoSortedFunc.lift f) x =
      @Structure.funMap L M.D (M.interp (x 0)) n f (fun i ↦ x i.succ) := rfl

@[simp, grind =] lemma InqBQModel.toMSStructure_relMap {L : Language.{u, v}}
    (M : InqBQModel.{u, v, w₁} L) {n : ℕ} (R : L.Relations n)
    (x : ∀ i : Fin (n + 1), M.carrier (worldElemProfile n i)) :
    x ∈ MSStructure.relMap (L := twoSortedLang L) (M := M.carrier) (TwoSortedRel.lift R) ↔
      @Structure.RelMap L M.D (M.interp (x 0)) n R (fun i ↦ x i.succ) := Iff.rfl

/-- Universe lift of an information model `M` to `max w₁ w₂`. -/
def InqBQModel.ulift.{u', v', w₁', w₂'} {L : Language.{u', v'}} (M : InqBQModel.{u', v', w₁'} L) :
    InqBQModel.{u', v', max w₁' w₂'} L where
  W := ULift.{w₂'} M.W
  D := ULift.{w₂'} M.D
  nonemptyW := ⟨ULift.up (Classical.arbitrary M.W)⟩
  nonemptyD := ⟨ULift.up (Classical.arbitrary M.D)⟩
  interp w :=
    { funMap := fun f xs ↦
        ULift.up (@Structure.funMap L M.D (M.interp w.down) _ f (fun i ↦ (xs i).down))
      RelMap := fun R xs ↦
        @Structure.RelMap L M.D (M.interp w.down) _ R (fun i ↦ (xs i).down) }

/-- Isomorphism `M.carrier ≃[twoSortedLang L] M.ulift.carrier` preserving all two-sorted
sentences. -/
def InqBQModel.uliftEquiv.{u', v', w₁', w₂'} {L : Language.{u', v'}}
    (M : InqBQModel.{u', v', w₁'} L) :
    M.carrier ≃[twoSortedLang L] (InqBQModel.ulift.{u', v', w₁', w₂'} M).carrier where
  toEquiv
    | .world => Equiv.ulift.symm
    | .elem => Equiv.ulift.symm
  map_fun' := by
    intro m σ s f x
    cases f with
    | lift f₀ => rfl
  map_rel' := by
    intro m σ R x
    cases R with
    | lift R₀ => rfl

/-- Universe lifting preserves satisfaction of every two-sorted sentence. -/
theorem InqBQModel.ulift_realize_sentence_iff.{u', v', w₁', w₂'} {L : Language.{u', v'}}
    (M : InqBQModel.{u', v', w₁'} L) (φ : (twoSortedLang L).MSSentence) :
    (InqBQModel.ulift.{u', v', w₁', w₂'} M).carrier ⊨ φ ↔ M.carrier ⊨ φ :=
  ((InqBQModel.uliftEquiv.{u', v', w₁', w₂'} M).realize_sentence φ).symm

/-! ### 3. Translation Table Equivalences (`P(a)`, `?P(a)`, `∃i x P(x)`) -/

/-- `InqBQ` sentence `P(a)`. -/
def inqBQTableAtom {L : Language.{u, v}} {V : Type w} (P : L.Relations 1)
    (a : L.Functions 0) : InqBTFormula L V :=
  .atom (.rel P ![.func a Fin.elim0])

/-- `InqBQ` sentence `?P(a)`. -/
def inqBQTableQmark {L : Language.{u, v}} {V : Type w} (P : L.Relations 1)
    (a : L.Functions 0) : InqBTFormula L V :=
  .qmark (inqBQTableAtom P a)

/-- `InqBQ` sentence `∃i x P(x)`. -/
def inqBQTableExInq {L : Language.{u, v}} {V : Type w} (P : L.Relations 1) (x : V) :
    InqBTFormula L V :=
  .exInq x (.atom (.rel P ![.var x]))

/-- Single world-sorted argument tuple for lifted `0`-ary (constant) symbols. -/
def worldArg1 {L : Language.{u, v}} {α : InqSort → Type w} {Γ : List InqSort}
    (t : (twoSortedLang L).MSTerm (fun s ↦ α s ⊕ BVar Γ s) .world) :
    ∀ i : Fin 1,
      (twoSortedLang L).MSTerm (fun s ↦ α s ⊕ BVar Γ s) (worldElemProfile 0 i) :=
  Fin.cases (motive := fun i ↦
    (twoSortedLang L).MSTerm (fun s ↦ α s ⊕ BVar Γ s) (worldElemProfile 0 i))
    t (fun j ↦ j.elim0)

/-- Two-sorted argument tuple `(w, e)` for lifted unary symbols. -/
def worldElemArg2 {L : Language.{u, v}} {α : InqSort → Type w} {Γ : List InqSort}
    (tw : (twoSortedLang L).MSTerm (fun s ↦ α s ⊕ BVar Γ s) .world)
    (te : (twoSortedLang L).MSTerm (fun s ↦ α s ⊕ BVar Γ s) .elem) :
    ∀ i : Fin 2,
      (twoSortedLang L).MSTerm (fun s ↦ α s ⊕ BVar Γ s) (worldElemProfile 1 i) :=
  Fin.cases (motive := fun i ↦
    (twoSortedLang L).MSTerm (fun s ↦ α s ⊕ BVar Γ s) (worldElemProfile 1 i))
    tw (fun _ ↦ te)

@[simp, grind =] lemma worldArg1_zero {L : Language.{u, v}} {α : InqSort → Type w}
    {Γ : List InqSort} (t : (twoSortedLang L).MSTerm (fun s ↦ α s ⊕ BVar Γ s) .world) :
    worldArg1 t 0 = t := rfl

@[simp, grind =] lemma worldElemArg2_zero {L : Language.{u, v}} {α : InqSort → Type w}
    {Γ : List InqSort} (tw : (twoSortedLang L).MSTerm (fun s ↦ α s ⊕ BVar Γ s) .world)
    (te : (twoSortedLang L).MSTerm (fun s ↦ α s ⊕ BVar Γ s) .elem) :
    worldElemArg2 tw te 0 = tw := rfl

@[simp, grind =] lemma worldElemArg2_succ {L : Language.{u, v}} {α : InqSort → Type w}
    {Γ : List InqSort} (tw : (twoSortedLang L).MSTerm (fun s ↦ α s ⊕ BVar Γ s) .world)
    (te : (twoSortedLang L).MSTerm (fun s ↦ α s ⊕ BVar Γ s) .elem) (i : Fin 1) :
    worldElemArg2 tw te i.succ = te := rfl

/-- Atomic formula `P*(w, a*(w))` in the two-sorted signature. -/
def msAtomPa {L : Language.{u, v}} (P : L.Relations 1) (a : L.Functions 0) :
    (twoSortedLang L).MSBoundedFormula (fun _ ↦ Empty) [.world] :=
  .rel (TwoSortedRel.lift P)
    (worldElemArg2 (.var (.inr .zero))
      (.func (TwoSortedFunc.lift a) (worldArg1 (.var (.inr .zero)))))

/-- Two-sorted sentence `∀ w : world, P*(w, a*(w))`. -/
def msTableAtom {L : Language.{u, v}} (P : L.Relations 1) (a : L.Functions 0) :
    (twoSortedLang L).MSSentence :=
  (msAtomPa P a).all .world

/-- Two-sorted sentence `(∀ w : world, P*(w, a*(w))) ∨ (∀ w : world, ¬ P*(w, a*(w)))`. -/
def msTableQmark {L : Language.{u, v}} (P : L.Relations 1) (a : L.Functions 0) :
    (twoSortedLang L).MSSentence :=
  ((msAtomPa P a).all .world) ⊔ ((∼(msAtomPa P a)).all .world)

/-- Two-sorted sentence `∃ x : elem, ∀ w : world, P*(w, x)`. -/
def msTableExInq {L : Language.{u, v}} (P : L.Relations 1) :
    (twoSortedLang L).MSSentence :=
  MSBoundedFormula.ex .elem
    (MSBoundedFormula.all .world
      (.rel (TwoSortedRel.lift P)
        (worldElemArg2 (.var (.inr .zero)) (.var (.inr (.succ .zero))))))

private lemma msAtomPa_realize {L : Language.{u, v}} (M : InqBQModel.{u, v, w₁} L)
    (P : L.Relations 1) (a : L.Functions 0) (w : M.W) :
    (msAtomPa P a).Realize (M := M.carrier) (fun _ ↦ Empty.elim)
      (BVar.cons (M := M.carrier) (w : M.carrier .world) BVar.elimNil) ↔
      @Structure.RelMap L M.D (M.interp w) 1 P
        ![@Structure.funMap L M.D (M.interp w) 0 a Fin.elim0] := by
  refine iff_of_eq (congrArg (@Structure.RelMap L M.D (M.interp w) 1 P) ?_)
  funext i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  exact congrArg (@Structure.funMap L M.D (M.interp w) 0 a) (funext fun j ↦ j.elim0)

/-- First translation table equivalence: `M ⊨ P(a)` iff `M* ⊨ ∀ w, P*(w, a*(w))`. -/
theorem inqBQ_table_atom_iff {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (M : InqBQModel.{u, v, w₁} L) (g : V → M.D) (P : L.Relations 1) (a : L.Functions 0) :
    InqBQSatisfies M g (inqBQTableAtom P a) ↔ M.carrier ⊨ msTableAtom P a := by
  simp only [InqBQSatisfies, inqBQTableAtom, inqBQSupports_atom_rel, Set.mem_univ, forall_true_left,
    msTableAtom, MSSentence.realize_iff, MSBoundedFormula.realize_all]
  refine forall_congr' fun w ↦ ?_
  rw [msAtomPa_realize]
  refine iff_of_eq (congrArg (@Structure.RelMap L M.D (M.interp w) 1 P) ?_)
  funext i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  simp only [Matrix.cons_val_zero, inqBQTermRealize_func]
  congr 1; funext j; exact j.elim0

/-- Second translation table equivalence: `M ⊨ ?P(a)` iff
`M* ⊨ (∀ w, P*(w, a*(w))) ∨ (∀ w, ¬ P*(w, a*(w)))`. -/
theorem inqBQ_table_qmark_iff {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (M : InqBQModel.{u, v, w₁} L) (g : V → M.D) (P : L.Relations 1) (a : L.Functions 0) :
    InqBQSatisfies M g (inqBQTableQmark P a) ↔ M.carrier ⊨ msTableQmark P a := by
  change InqBQSupports M Set.univ g (.orI (inqBQTableAtom P a) (.imp (inqBQTableAtom P a) .bot)) ↔ _
  simp only [inqBQSupports_orI, inqBQSupports_imp, inqBQSupports_bot, inqBQTableAtom,
    inqBQSupports_atom_rel, msTableQmark, MSSentence.realize_iff, MSBoundedFormula.realize_sup,
    MSBoundedFormula.realize_all, MSBoundedFormula.realize_not]
  have hreal : ∀ (w : M.W),
      (msAtomPa P a).Realize (M := M.carrier) (fun _ ↦ Empty.elim)
        (BVar.cons (M := M.carrier) w BVar.elimNil) ↔
        @Structure.RelMap L M.D (M.interp w) 1 P
          (fun i : Fin 1 ↦ inqBQTermRealize M w g (![Term.func a Fin.elim0] i)) := by
    intro w
    rw [msAtomPa_realize]
    refine iff_of_eq (congrArg (@Structure.RelMap L M.D (M.interp w) 1 P) ?_)
    funext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp only [Matrix.cons_val_zero, inqBQTermRealize_func]
    congr 1; funext j; exact j.elim0
  refine or_congr ?_ ?_
  · refine forall_congr' fun w ↦ ?_
    simp only [Set.mem_univ, forall_true_left]
    exact (hreal w).symm
  · constructor
    · intro h w hP
      refine Set.singleton_ne_empty w (h {w} (Set.subset_univ _) fun w' hw' ↦ ?_)
      rw [Set.mem_singleton_iff.mp hw']
      exact (hreal w).mp hP
    · intro h t _ ht
      refine Set.eq_empty_of_forall_notMem fun w hw ↦ h w ?_
      exact (hreal w).mpr (ht w hw)

/-- Third translation table equivalence: `M ⊨ ∃i x P(x)` iff `M* ⊨ ∃ x ∀ w P*(w, x)`. -/
theorem inqBQ_table_exInq_iff {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (M : InqBQModel.{u, v, w₁} L) (g : V → M.D) (P : L.Relations 1) (x : V) :
    InqBQSatisfies M g (inqBQTableExInq P x) ↔ M.carrier ⊨ msTableExInq P := by
  simp only [InqBQSatisfies, inqBQTableExInq, inqBQSupports_exInq, inqBQSupports_atom_rel,
    Set.mem_univ, forall_true_left, msTableExInq, MSSentence.realize_iff,
    MSBoundedFormula.realize_ex, MSBoundedFormula.realize_all]
  refine exists_congr fun d ↦ forall_congr' fun w ↦ ?_
  refine Iff.of_eq (congrArg (@Structure.RelMap L M.D (M.interp w) 1 P) ?_)
  funext i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  simp only [Matrix.cons_val_zero, inqBQTermRealize_var, Function.update_self]
  rfl

end Papers.arxiv_2603_08646
