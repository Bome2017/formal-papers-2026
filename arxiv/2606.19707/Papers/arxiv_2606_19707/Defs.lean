module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges,
   "Axiomatic Justification in Constructive Morse Set Theory", arXiv:2606.19707 (v1),
   https://arxiv.org/abs/2606.19707. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2606_19707.MorseClasses

/-!
# CMST Justification Theory Definitions, Axioms, and Basic Theorems

Object-language formulas, justification sets, dependent domains, the justification axioms, and the
foundational theorems of Constructive Morse Set Theory (CMST) justification theory, built over
`Papers.arxiv_2606_19707.MorseClasses`, formalizing §§4.0–4.3 and §§4.4.1–4.4.21 of Douglas S.
Bridges, *Axiomatic Justification in Constructive Morse Set Theory* (`arXiv:2606.19707v1`, under
standard Lean axioms).

## Main declarations

* **Object-language formulas (`CMSTFormula`)**: `CMSTFormula`, `CMSTFormula.neg`,
  `CMSTFormula.iff`, `CMSTFormula.Holds` with `@[simp, grind =]` evaluation lemmas.
* **Justification sets and dependent domains (`ZFClass`)**: `ZFClass.justSet`,
  `ZFClass.depDomain`.
* **Justification axioms (`ZFClass`)**: `ZFClass.IsPreJustification`, `ZFClass.IsJustification`,
  `ZFClass.holds_of_jst`, `ZFClass.holds_iff_holds_of_jst`,
  `ZFClass.isJustification_iff_all_axioms`.
* **Foundational theorems (`ZFClass`)**: `ZFClass.cmem_justSet_iff`,
  `ZFClass.justSet_cmem_univ`, `ZFClass.holds_iff_exists_cmem_justSet`,
  `ZFClass.not_holds_iff_justSet_eq_empty`, `ZFClass.justSet_bot`,
  `ZFClass.justSet_neg_eq_empty_of_holds`, `ZFClass.cmem_justSet_neg_iff`,
  `ZFClass.not_holds_iff_jst_empty_neg`, `ZFClass.jst_empty_neg_iff_justSet_neg_eq_one`,
  `ZFClass.not_holds_iff_justSet_neg_eq_one`, `ZFClass.not_not_holds_of_justSet_neg_eq_empty`,
  `ZFClass.justSet_neg_neg_eq_one_of_holds`, `ZFClass.cmem_justSet_imp_neg_neg_iff`,
  `ZFClass.jst_morsePair_conj_iff`, `ZFClass.jst_morsePair_disj_iff`,
  `ZFClass.justSet_imp_eq_mapsClass`, `ZFClass.justSet_imp_eq_onClass_inter_toClass`,
  `ZFClass.isRelation_depDomain`, `ZFClass.morsePair_cmem_depDomain_iff`, `ZFClass.dmn_depDomain`,
  `ZFClass.cmem_univ_iff_depDomain_cmem_univ`, `ZFClass.jst_ball_iff_onClass_and_forall_mem`,
  `ZFClass.jst_ball_iff_onClass_and_forall_jst`, `ZFClass.jst_ball_const_iff`,
  `ZFClass.jst_bex_const_iff`, `ZFClass.jst_ball_bex_iff`.

## Source correspondence

* `arXiv_Axiomatic_justification_theory_180626.tex`:
  `\subsection{4.0 \ \ Orienting definition}`, `\subsection{4.1 \ \ Definitions}` (items 1–3),
  `\subsection{4.2 \ \ Definitional axioms for justification theory}` (items 5–7),
  `\subsection{4.3 \ \ Axioms for justification theory}` (axioms 1–10), and
  `\subsection{4.4\ Theorems}` items 1–21.

-/

@[expose] public section

open scoped ZFClass

namespace Papers.arxiv_2606_19707

universe u

/-! ### Object-language CMST formulas and truth semantics -/

/-- Object-language formulas of Constructive Morse Set Theory over `ZFClass.{u}`, with higher-order
restricted quantification over classes. -/
inductive CMSTFormula : Type (u + 1)
  /-- Falsum (`0` / `⊥`). -/
  | bot : CMSTFormula
  /-- Class membership `x ∈ A`. -/
  | mem (x A : ZFClass.{u}) : CMSTFormula
  /-- Class equality `A = B`. -/
  | eq (A B : ZFClass.{u}) : CMSTFormula
  /-- Conjunction `p ∧ q`. -/
  | conj (p q : CMSTFormula) : CMSTFormula
  /-- Disjunction `p ∨ q`. -/
  | disj (p q : CMSTFormula) : CMSTFormula
  /-- Implication `p → q`. -/
  | imp (p q : CMSTFormula) : CMSTFormula
  /-- Restricted universal quantification `⋀ x ∈ A, u x`. -/
  | ball (A : ZFClass.{u}) (u : ZFClass.{u} → CMSTFormula) : CMSTFormula
  /-- Restricted existential quantification `⋁ x ∈ A, u x`. -/
  | bex (A : ZFClass.{u}) (u : ZFClass.{u} → CMSTFormula) : CMSTFormula

namespace CMSTFormula

/-- Negation `¬ p` defined as `p → ⊥`. -/
def neg (p : CMSTFormula.{u}) : CMSTFormula.{u} :=
  p.imp .bot

theorem neg_def (p : CMSTFormula.{u}) : p.neg = p.imp .bot := rfl

/-- Biconditional `p ↔ q` defined as `(p → q) ∧ (q → p)`. -/
def iff (p q : CMSTFormula.{u}) : CMSTFormula.{u} :=
  (p.imp q).conj (q.imp p)

theorem iff_def (p q : CMSTFormula.{u}) : p.iff q = (p.imp q).conj (q.imp p) := rfl

/-- Truth interpretation of a `CMSTFormula` in `ZFClass.{u}`. -/
def Holds : CMSTFormula.{u} → Prop
  | .bot => False
  | .mem x A => x ᶜ∈ A
  | .eq A B => A = B
  | .conj p q => p.Holds ∧ q.Holds
  | .disj p q => p.Holds ∨ q.Holds
  | .imp p q => p.Holds → q.Holds
  | .ball A u => ∀ x : ZFClass.{u}, x ᶜ∈ A → (u x).Holds
  | .bex A u => ∃ x : ZFClass.{u}, x ᶜ∈ A ∧ (u x).Holds

@[simp, grind =]
theorem holds_bot : (bot : CMSTFormula.{u}).Holds ↔ False :=
  Iff.rfl

@[simp, grind =]
theorem holds_mem {x A : ZFClass.{u}} : (mem x A).Holds ↔ x ᶜ∈ A :=
  Iff.rfl

@[simp, grind =]
theorem holds_eq {A B : ZFClass.{u}} : (eq A B).Holds ↔ A = B :=
  Iff.rfl

@[simp, grind =]
theorem holds_conj {p q : CMSTFormula.{u}} : (p.conj q).Holds ↔ p.Holds ∧ q.Holds :=
  Iff.rfl

@[simp, grind =]
theorem holds_disj {p q : CMSTFormula.{u}} : (p.disj q).Holds ↔ p.Holds ∨ q.Holds :=
  Iff.rfl

@[simp, grind =]
theorem holds_imp {p q : CMSTFormula.{u}} : (p.imp q).Holds ↔ (p.Holds → q.Holds) :=
  Iff.rfl

@[simp, grind =]
theorem holds_ball {A : ZFClass.{u}} {u : ZFClass.{u} → CMSTFormula.{u}} :
    (ball A u).Holds ↔ ∀ x : ZFClass.{u}, x ᶜ∈ A → (u x).Holds :=
  Iff.rfl

@[simp, grind =]
theorem holds_bex {A : ZFClass.{u}} {u : ZFClass.{u} → CMSTFormula.{u}} :
    (bex A u).Holds ↔ ∃ x : ZFClass.{u}, x ᶜ∈ A ∧ (u x).Holds :=
  Iff.rfl

@[simp, grind =]
theorem holds_neg {p : CMSTFormula.{u}} : p.neg.Holds ↔ ¬ p.Holds :=
  Iff.rfl

@[simp, grind =]
theorem holds_iff {p q : CMSTFormula.{u}} : (p.iff q).Holds ↔ (p.Holds ↔ q.Holds) := by
  rw [iff_def, holds_conj, holds_imp, holds_imp]
  exact iff_iff_implies_and_implies.symm

end CMSTFormula

namespace ZFClass

open _root_.ZFClass

@[simp, grind =]
theorem cmem_inter_iff {F A B : ZFClass.{u}} : F ᶜ∈ A ∩ B ↔ F ᶜ∈ A ∧ F ᶜ∈ B := by
  refine ⟨fun ⟨x, hx, hxA, hxB⟩ ↦ ⟨⟨x, hx, hxA⟩, ⟨x, hx, hxB⟩⟩, ?_⟩
  rintro ⟨⟨x, hx, hxA⟩, ⟨y, hy, hyB⟩⟩
  obtain rfl := SetLike.coe_injective (hx.trans hy.symm)
  exact ⟨x, hx, hxA, hyB⟩

/-! ### Justification sets and dependent domains -/

/-- The justification set `J p = {X ∈ .univ | jst X p}` of all set-sized justifications of `p`. -/
def justSet (jst : ZFClass.{u} → CMSTFormula.{u} → Prop) (p : CMSTFormula.{u}) : ZFClass.{u} :=
  classify (fun X ↦ jst X p)

theorem justSet_def (jst : ZFClass.{u} → CMSTFormula.{u} → Prop) (p : CMSTFormula.{u}) :
    justSet jst p = classify (fun X ↦ jst X p) := rfl

theorem mem_justSet_iff {jst : ZFClass.{u} → CMSTFormula.{u} → Prop}
    {x : ZFSet.{u}} {p : CMSTFormula.{u}} :
    x ∈ justSet jst p ↔ jst ↑x p :=
  mem_classify_iff

theorem cmem_justSet_iff_univ_and_jst {jst : ZFClass.{u} → CMSTFormula.{u} → Prop}
    {P : ZFClass.{u}} {p : CMSTFormula.{u}} :
    P ᶜ∈ justSet jst p ↔ P ᶜ∈ .univ ∧ jst P p :=
  cmem_classify_iff

/-- The dependent domain `dd A = {(x, y) | x ∈ A ∧ jst y (x ∈ A)}` pairing elements of `A` with
justifications of their membership in `A`. -/
def depDomain (jst : ZFClass.{u} → CMSTFormula.{u} → Prop) (A : ZFClass.{u}) : ZFClass.{u} :=
  classify2 (fun x y ↦ x ᶜ∈ A ∧ jst y (.mem x A))

theorem depDomain_def (jst : ZFClass.{u} → CMSTFormula.{u} → Prop) (A : ZFClass.{u}) :
    depDomain jst A = classify2 (fun x y ↦ x ᶜ∈ A ∧ jst y (.mem x A)) := rfl

theorem cmem_depDomain_iff {jst : ZFClass.{u} → CMSTFormula.{u} → Prop} {t A : ZFClass.{u}} :
    t ᶜ∈ depDomain jst A ↔ IsOrderedPair t ∧ crd1 t ᶜ∈ A ∧ jst (crd2 t) (.mem (crd1 t) A) :=
  cmem_classify2_iff

/-- For any justification predicate `jst`, `depDomain jst A` is a relation. -/
theorem isRelation_depDomain {jst : ZFClass.{u} → CMSTFormula.{u} → Prop} (A : ZFClass.{u}) :
    IsRelation (depDomain jst A) := by
  rw [depDomain_def]
  exact isRelation_classify2 _

/-! ### Axioms for justification theory -/

/-- Core BHK-style axioms for a justification relation `jst P p` prior to unique self-checking of
justification membership. -/
class IsPreJustification (jst : ZFClass.{u} → CMSTFormula.{u} → Prop) : Prop where
  /-- Soundness and completeness of justification existence with respect to truth. -/
  holds_iff_exists_jst (p : CMSTFormula.{u}) : p.Holds ↔ ∃ P : ZFClass.{u}, jst P p
  /-- Every justification belongs to the universal class `.univ`. -/
  cmem_univ_of_jst {P : ZFClass.{u}} {p : CMSTFormula.{u}} : jst P p → P ᶜ∈ .univ
  /-- BHK clause for conjunction. -/
  jst_conj_iff (P : ZFClass.{u}) (p q : CMSTFormula.{u}) :
    jst P (p.conj q) ↔ IsOrderedPair P ∧ jst (crd1 P) p ∧ jst (crd2 P) q
  /-- BHK clause for disjunction. -/
  jst_disj_iff (P : ZFClass.{u}) (p q : CMSTFormula.{u}) :
    jst P (p.disj q) ↔
      IsOrderedPair P ∧
        ((crd1 P = ∅ ∧ jst (crd2 P) p) ∨ (crd1 P = one ∧ jst (crd2 P) q))
  /-- BHK clause for implication. -/
  jst_imp_iff (F : ZFClass.{u}) (p q : CMSTFormula.{u}) :
    jst F (p.imp q) ↔ IsOnTo (justSet jst p) (justSet jst q) F
  /-- BHK clause for restricted universal quantification over a set-sized domain. -/
  jst_ball_iff {A : ZFClass.{u}} (hA : A ᶜ∈ .univ) (F : ZFClass.{u})
      (u : ZFClass.{u} → CMSTFormula.{u}) :
    jst F (.ball A u) ↔
      IsOn (depDomain jst A) F ∧
        ∀ t : ZFClass.{u}, t ᶜ∈ depDomain jst A → jst (morseApp F t) (u (crd1 t))
  /-- BHK clause for restricted existential quantification over a set-sized domain. -/
  jst_bex_iff {A : ZFClass.{u}} (hA : A ᶜ∈ .univ) (T : ZFClass.{u})
      (u : ZFClass.{u} → CMSTFormula.{u}) :
    jst T (.bex A u) ↔
      IsOrderedTriple T ∧ jst (crd2 T) (.mem (crd1 T) A) ∧ jst (crd3 T) (u (crd1 T))

/-- Full axiomatic justification theory extending `IsPreJustification` with unique verification of
membership in a justification set. -/
class IsJustification (jst : ZFClass.{u} → CMSTFormula.{u} → Prop) : Prop
    extends IsPreJustification jst where
  /-- Every member of a justification set has a unique justification certifying its membership. -/
  existsUnique_jst_mem_justSet {x : ZFClass.{u}} {p : CMSTFormula.{u}} :
    x ᶜ∈ justSet jst p → ∃! P : ZFClass.{u}, jst P (.mem x (justSet jst p))

section PreJustification

variable {jst : ZFClass.{u} → CMSTFormula.{u} → Prop} [IsPreJustification jst]

/-- If `P` justifies `p`, then `p` holds. -/
theorem holds_of_jst {P : ZFClass.{u}} {p : CMSTFormula.{u}} (h : jst P p) : p.Holds :=
  (IsPreJustification.holds_iff_exists_jst p).mpr ⟨P, h⟩

/-- If a single class `P` justifies both `p` and `q`, then `p` and `q` are equivalent. -/
theorem holds_iff_holds_of_jst {P : ZFClass.{u}} {p q : CMSTFormula.{u}}
    (h : jst P p ∧ jst P q) : p.Holds ↔ q.Holds :=
  ⟨fun _ ↦ holds_of_jst h.2, fun _ ↦ holds_of_jst h.1⟩

/-! ### Foundational consequences of the justification axioms -/

@[simp, grind =]
theorem cmem_justSet_iff {P : ZFClass.{u}} {p : CMSTFormula.{u}} :
    P ᶜ∈ justSet jst p ↔ jst P p := by
  rw [cmem_justSet_iff_univ_and_jst]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨IsPreJustification.cmem_univ_of_jst h, h⟩⟩

@[simp high]
theorem justSet_cmem_univ (p : CMSTFormula.{u}) : justSet jst p ᶜ∈ .univ := by
  have himp : (p.imp p).Holds := fun h ↦ h
  obtain ⟨F, hF⟩ := (IsPreJustification.holds_iff_exists_jst (jst := jst) (p.imp p)).mp himp
  have hFu : F ᶜ∈ .univ := IsPreJustification.cmem_univ_of_jst hF
  have hon : IsOnTo (justSet jst p) (justSet jst p) F :=
    (IsPreJustification.jst_imp_iff (jst := jst) F p p).mp hF
  rw [isOnTo_def] at hon
  rw [← hon.2.1]
  exact hon.1.dmn_cmem_univ hFu

/-- A formula holds if and only if its justification set has a class member. -/
theorem holds_iff_exists_cmem_justSet {p : CMSTFormula.{u}} :
    p.Holds ↔ ∃ P : ZFClass.{u}, P ᶜ∈ justSet jst p :=
  (IsPreJustification.holds_iff_exists_jst (jst := jst) p).trans
    (exists_congr fun _ ↦ cmem_justSet_iff.symm)

/-- A formula fails to hold if and only if its justification set is empty. -/
theorem not_holds_iff_justSet_eq_empty {p : CMSTFormula.{u}} :
    ¬ p.Holds ↔ justSet jst p = ∅ := by
  rw [holds_iff_exists_cmem_justSet (jst := jst), not_exists, eq_empty_iff_forall_notCMem]

@[simp]
theorem justSet_bot : justSet jst .bot = ∅ :=
  not_holds_iff_justSet_eq_empty.mp (by simp)

/-- If `p` holds, then the justification set of `p.neg` is empty. -/
theorem justSet_neg_eq_empty_of_holds {p : CMSTFormula.{u}} (hp : p.Holds) :
    justSet jst p.neg = ∅ :=
  not_holds_iff_justSet_eq_empty.mp (fun h ↦ h hp)

/-- Characterization of membership in `justSet jst p.neg`. -/
theorem cmem_justSet_neg_iff {f : ZFClass.{u}} {p : CMSTFormula.{u}} :
    f ᶜ∈ justSet jst p.neg ↔ ¬ p.Holds ∧ f = ∅ := by
  rw [cmem_justSet_iff, CMSTFormula.neg_def, IsPreJustification.jst_imp_iff (jst := jst),
    justSet_bot, isOnTo_empty_right_iff, not_holds_iff_justSet_eq_empty (jst := jst)]

/-- `p` fails to hold if and only if `∅` justifies `p.neg`. -/
theorem not_holds_iff_jst_empty_neg {p : CMSTFormula.{u}} :
    ¬ p.Holds ↔ jst ∅ p.neg := by
  rw [← cmem_justSet_iff (jst := jst), cmem_justSet_neg_iff]
  simp

/-- `∅` justifies `p.neg` if and only if `justSet jst p.neg = one`. -/
theorem jst_empty_neg_iff_justSet_neg_eq_one {p : CMSTFormula.{u}} :
    jst ∅ p.neg ↔ justSet jst p.neg = one := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hnp : ¬ p.Holds := not_holds_iff_jst_empty_neg.mpr h
    refine eq_one_iff_forall_cmem.mpr fun X ↦ ?_
    rw [cmem_justSet_neg_iff]
    exact ⟨fun hX ↦ hX.2, fun hX ↦ ⟨hnp, hX⟩⟩
  · rw [← cmem_justSet_iff (jst := jst), h]
    exact empty_cmem_one

/-- `p` fails to hold if and only if `justSet jst p.neg = one`. -/
theorem not_holds_iff_justSet_neg_eq_one {p : CMSTFormula.{u}} :
    ¬ p.Holds ↔ justSet jst p.neg = one :=
  not_holds_iff_jst_empty_neg.trans jst_empty_neg_iff_justSet_neg_eq_one

/-- If `justSet jst p.neg = ∅`, then `¬ ¬ p.Holds`. -/
theorem not_not_holds_of_justSet_neg_eq_empty {p : CMSTFormula.{u}}
    (h : justSet jst p.neg = ∅) : ¬ ¬ p.Holds := by
  intro hnp
  have h1 : justSet jst p.neg = one := not_holds_iff_justSet_neg_eq_one.mp hnp
  rw [h] at h1
  exact empty_ne_one h1

/-- If `p` holds, then `justSet jst p.neg.neg = one`. -/
theorem justSet_neg_neg_eq_one_of_holds {p : CMSTFormula.{u}} (hp : p.Holds) :
    justSet jst p.neg.neg = one :=
  not_holds_iff_justSet_neg_eq_one.mp (not_not.mpr hp)

/-- Explicit description of justifications of double-negation introduction `p → ¬ ¬ p`. -/
theorem cmem_justSet_imp_neg_neg_iff {f : ZFClass.{u}} {p : CMSTFormula.{u}} :
    f ᶜ∈ justSet jst (p.imp p.neg.neg) ↔ f = morseLambda (justSet jst p) (fun _ ↦ ∅) := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · rw [cmem_justSet_iff, IsPreJustification.jst_imp_iff (jst := jst)] at hf
    have hg : IsOn (justSet jst p) (morseLambda (justSet jst p) (fun _ ↦ ∅)) :=
      isOn_morseLambda_of_forall_cmem_univ fun _ _ ↦ empty_cmem_univ
    rw [isOnTo_def] at hf
    rw [isOn_def] at hg
    refine hf.1.ext hg.1 (hf.2.1.trans hg.2.symm) fun x hx ↦ ?_
    have hxJ : x ᶜ∈ justSet jst p := hf.2.1 ▸ hx
    have hp : p.Holds := holds_of_jst (cmem_justSet_iff.mp hxJ)
    have hfx : morseApp f x ᶜ∈ justSet jst p.neg.neg :=
      IsOnTo.morseApp_cmem ⟨hf.1, hf.2⟩ hxJ
    rw [justSet_neg_neg_eq_one_of_holds hp, cmem_one_iff] at hfx
    rw [hfx, morseApp_morseLambda hxJ empty_cmem_univ]
  · rintro rfl
    rw [cmem_justSet_iff, IsPreJustification.jst_imp_iff (jst := jst)]
    refine isOnTo_morseLambda fun x hx ↦ ?_
    have hp : p.Holds := holds_of_jst (cmem_justSet_iff.mp hx)
    rw [justSet_neg_neg_eq_one_of_holds hp]
    exact empty_cmem_one

/-- Unconditional characterization of ordered-pair justifications for conjunctions. -/
theorem jst_morsePair_conj_iff {x y : ZFClass.{u}} {p q : CMSTFormula.{u}} :
    jst (morsePair x y) (p.conj q) ↔ jst x p ∧ jst y q := by
  rw [IsPreJustification.jst_conj_iff (jst := jst)]
  refine ⟨?_, ?_⟩
  · rintro ⟨hpair, h1, h2⟩
    obtain ⟨hx, hy⟩ := isOrderedPair_morsePair_iff.mp hpair
    rw [crd1_morsePair hx hy] at h1
    rw [crd2_morsePair hx hy] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have hx : x ᶜ∈ .univ := IsPreJustification.cmem_univ_of_jst h1
    have hy : y ᶜ∈ .univ := IsPreJustification.cmem_univ_of_jst h2
    refine ⟨isOrderedPair_morsePair_iff.mpr ⟨hx, hy⟩, ?_, ?_⟩
    · rwa [crd1_morsePair hx hy]
    · rwa [crd2_morsePair hx hy]

/-- Unconditional characterization of ordered-pair justifications for disjunctions. -/
theorem jst_morsePair_disj_iff {m x : ZFClass.{u}} {p q : CMSTFormula.{u}} :
    jst (morsePair m x) (p.disj q) ↔ (m = ∅ ∧ jst x p) ∨ (m = one ∧ jst x q) := by
  rw [IsPreJustification.jst_disj_iff (jst := jst)]
  refine ⟨?_, ?_⟩
  · rintro ⟨hpair, hdisj⟩
    obtain ⟨hm, hx⟩ := isOrderedPair_morsePair_iff.mp hpair
    rwa [crd1_morsePair hm hx, crd2_morsePair hm hx] at hdisj
  · rintro (⟨rfl, hp⟩ | ⟨rfl, hq⟩)
    · have hx : x ᶜ∈ .univ := IsPreJustification.cmem_univ_of_jst hp
      refine ⟨isOrderedPair_morsePair_iff.mpr ⟨empty_cmem_univ, hx⟩, Or.inl ⟨?_, ?_⟩⟩
      · exact crd1_morsePair empty_cmem_univ hx
      · rwa [crd2_morsePair empty_cmem_univ hx]
    · have hx : x ᶜ∈ .univ := IsPreJustification.cmem_univ_of_jst hq
      refine ⟨isOrderedPair_morsePair_iff.mpr ⟨one_cmem_univ, hx⟩, Or.inr ⟨?_, ?_⟩⟩
      · exact crd1_morsePair one_cmem_univ hx
      · rwa [crd2_morsePair one_cmem_univ hx]

/-- The justification set of `p → q` equals `mapsClass (justSet jst p) (justSet jst q)`. -/
theorem justSet_imp_eq_mapsClass (p q : CMSTFormula.{u}) :
    justSet jst (p.imp q) = mapsClass (justSet jst p) (justSet jst q) := by
  refine eq_iff_forall_cmem.mpr fun F ↦ ?_
  rw [cmem_justSet_iff, IsPreJustification.jst_imp_iff (jst := jst),
    cmem_mapsClass_iff_isOnTo_of_cmem_univ (justSet_cmem_univ p)]

/-- The justification set of `p → q` equals `onClass (justSet jst p) ∩ toClass (justSet jst q)`. -/
theorem justSet_imp_eq_onClass_inter_toClass (p q : CMSTFormula.{u}) :
    justSet jst (p.imp q) = onClass (justSet jst p) ∩ toClass (justSet jst q) :=
  (justSet_imp_eq_mapsClass p q).trans (mapsClass_eq_onClass_inter_toClass _ _)

@[simp]
theorem morsePair_cmem_depDomain_iff {x P A : ZFClass.{u}} :
    morsePair x P ᶜ∈ depDomain jst A ↔ x ᶜ∈ A ∧ jst P (.mem x A) := by
  rw [depDomain_def, morsePair_cmem_classify2_iff]
  refine ⟨fun ⟨_, _, hx, hP⟩ ↦ ⟨hx, hP⟩, fun ⟨hx, hP⟩ ↦ ?_⟩
  exact ⟨cmem_univ_of_cmem hx, IsPreJustification.cmem_univ_of_jst hP, hx, hP⟩

@[simp]
theorem dmn_depDomain (A : ZFClass.{u}) : dmn (depDomain jst A) = A := by
  refine eq_iff_forall_cmem.mpr fun x ↦ ?_
  rw [cmem_dmn_iff]
  refine ⟨fun ⟨_, hy⟩ ↦ (morsePair_cmem_depDomain_iff.mp hy).1, fun hx ↦ ?_⟩
  obtain ⟨P, hP⟩ := (IsPreJustification.holds_iff_exists_jst (jst := jst) (.mem x A)).mp hx
  exact ⟨P, morsePair_cmem_depDomain_iff.mpr ⟨hx, hP⟩⟩

/-- A class `A` belongs to `.univ` if and only if its dependent domain `depDomain jst A` belongs to
`.univ`. -/
theorem cmem_univ_iff_depDomain_cmem_univ {A : ZFClass.{u}} :
    A ᶜ∈ .univ ↔ depDomain jst A ᶜ∈ .univ := by
  refine ⟨fun hA ↦ ?_, fun hdu ↦ ?_⟩
  · have hball : (CMSTFormula.ball A (fun x ↦ .mem x A)).Holds := fun _ hx ↦ hx
    obtain ⟨F, hF⟩ := (IsPreJustification.holds_iff_exists_jst (jst := jst) _).mp hball
    have hFu : F ᶜ∈ .univ := IsPreJustification.cmem_univ_of_jst hF
    have hon : IsOn (depDomain jst A) F := ((IsPreJustification.jst_ball_iff hA F _).mp hF).1
    rw [isOn_def] at hon
    rw [← hon.2]
    exact hon.1.dmn_cmem_univ hFu
  · rw [← dmn_depDomain (jst := jst) A]
    exact (isRelation_depDomain A).dmn_cmem_univ hdu

/-- Expanded characterization of justification of a restricted universal quantification in terms of
`onClass` and pointwise pair evaluation. -/
theorem jst_ball_iff_onClass_and_forall_mem {A F : ZFClass.{u}}
    {u : ZFClass.{u} → CMSTFormula.{u}} (hA : A ᶜ∈ .univ) :
    jst F (.ball A u) ↔
      F ᶜ∈ onClass (depDomain jst A) ∧
        ∀ x Y : ZFClass.{u},
          (x ᶜ∈ A ∧ jst Y (.mem x A)) → jst (morseApp F (morsePair x Y)) (u x) := by
  rw [IsPreJustification.jst_ball_iff (jst := jst) hA,
    cmem_onClass_iff_isOn_of_cmem_univ (cmem_univ_iff_depDomain_cmem_univ.mp hA)]
  refine and_congr_right fun _ ↦ ⟨fun h x Y ⟨hx, hY⟩ ↦ ?_, fun h t ht ↦ ?_⟩
  · have hxU : x ᶜ∈ .univ := cmem_univ_of_cmem hx
    have hYU : Y ᶜ∈ .univ := IsPreJustification.cmem_univ_of_jst hY
    have ht_eq := h (morsePair x Y) (morsePair_cmem_depDomain_iff.mpr ⟨hx, hY⟩)
    rwa [crd1_morsePair hxU hYU] at ht_eq
  · obtain ⟨hpair, h1, h2⟩ := cmem_depDomain_iff.mp ht
    have hres := h (crd1 t) (crd2 t) ⟨h1, h2⟩
    rwa [← hpair.eq_morsePair] at hres

/-- Simplified characterization of justification of a restricted universal quantification dropping
the redundant `x ᶜ∈ A` hypothesis from the pointwise clause. -/
theorem jst_ball_iff_onClass_and_forall_jst {A F : ZFClass.{u}}
    {u : ZFClass.{u} → CMSTFormula.{u}} (hA : A ᶜ∈ .univ) :
    jst F (.ball A u) ↔
      F ᶜ∈ onClass (depDomain jst A) ∧
        ∀ x Y : ZFClass.{u}, jst Y (.mem x A) → jst (morseApp F (morsePair x Y)) (u x) := by
  rw [jst_ball_iff_onClass_and_forall_mem (jst := jst) hA]
  refine and_congr_right fun _ ↦ ?_
  exact forall₂_congr fun x Y ↦ ⟨fun h hY ↦ h ⟨holds_of_jst hY, hY⟩, fun h ⟨_, hY⟩ ↦ h hY⟩

/-- Characterization of justification of a constant restricted universal quantification
`⋀ x ∈ A, y`. -/
theorem jst_ball_const_iff {A F : ZFClass.{u}} {y : CMSTFormula.{u}} (hA : A ᶜ∈ .univ) :
    jst F (.ball A (fun _ ↦ y)) ↔
      F ᶜ∈ onClass (depDomain jst A) ∩ toClass (justSet jst y) := by
  rw [IsPreJustification.jst_ball_iff (jst := jst) hA, ← mapsClass_eq_onClass_inter_toClass,
    cmem_mapsClass_iff_isOnTo_of_cmem_univ (cmem_univ_iff_depDomain_cmem_univ.mp hA),
    isOnTo_def, isOn_def, and_assoc]
  refine and_congr_right fun hF ↦ and_congr_right fun hdmn ↦ ⟨fun h ↦ ?_, fun h t ht ↦ ?_⟩
  · refine subset_iff_forall_cmem.mpr fun z hz ↦ ?_
    obtain ⟨t, ht⟩ := cmem_rng_iff.mp hz
    have htd : t ᶜ∈ depDomain jst A := hdmn ▸ cmem_dmn_iff.mpr ⟨z, ht⟩
    have hze : z = morseApp F t := (hF.eq_morseApp_of_morsePair_cmem ht).symm
    rw [hze, cmem_justSet_iff]
    exact h t htd
  · rw [← cmem_justSet_iff (jst := jst)]
    exact subset_iff_forall_cmem.mp h (morseApp F t) (hF.morseApp_cmem_rng (hdmn.symm ▸ ht))

/-- Specialization of the existential justification clause to a constant formula. -/
theorem jst_bex_const_iff {A T : ZFClass.{u}} {y : CMSTFormula.{u}} (hA : A ᶜ∈ .univ) :
    jst T (.bex A (fun _ ↦ y)) ↔
      IsOrderedTriple T ∧ jst (crd2 T) (.mem (crd1 T) A) ∧ jst (crd3 T) y :=
  IsPreJustification.jst_bex_iff hA T (fun _ ↦ y)

/-- Characterization of justification of a nested quantifier formula `⋀ x ∈ A, ⋁ y ∈ B, u' x y`. -/
theorem jst_ball_bex_iff {A B F : ZFClass.{u}}
    {u' : ZFClass.{u} → ZFClass.{u} → CMSTFormula.{u}} (hA : A ᶜ∈ .univ) (hB : B ᶜ∈ .univ) :
    jst F (.ball A (fun x ↦ .bex B (u' x))) ↔
      F ᶜ∈ onClass (depDomain jst A) ∧
        ∀ t : ZFClass.{u}, t ᶜ∈ depDomain jst A →
          IsOrderedTriple (morseApp F t) ∧
            jst (crd2 (morseApp F t)) (.mem (crd1 (morseApp F t)) B) ∧
            jst (crd3 (morseApp F t)) (u' (crd1 t) (crd1 (morseApp F t))) := by
  rw [IsPreJustification.jst_ball_iff (jst := jst) hA,
    cmem_onClass_iff_isOn_of_cmem_univ (cmem_univ_iff_depDomain_cmem_univ.mp hA)]
  refine and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ ?_
  exact IsPreJustification.jst_bex_iff hB (morseApp F t) (u' (crd1 t))

end PreJustification

/-- Equivalence between `IsJustification jst` and the full conjunction of the ten justification
axioms. -/
theorem isJustification_iff_all_axioms (jst : ZFClass.{u} → CMSTFormula.{u} → Prop) :
    IsJustification jst ↔
      (∀ p : CMSTFormula.{u}, p.Holds ↔ ∃ P : ZFClass.{u}, jst P p) ∧
      (∀ P : ZFClass.{u}, ∀ p : CMSTFormula.{u}, jst P p → P ᶜ∈ .univ) ∧
      (∀ p : CMSTFormula.{u}, justSet jst p ᶜ∈ .univ) ∧
      (∀ P : ZFClass.{u}, ∀ p q : CMSTFormula.{u},
        jst P p ∧ jst P q → (p.Holds ↔ q.Holds)) ∧
      (∀ P : ZFClass.{u}, ∀ p q : CMSTFormula.{u},
        jst P (p.conj q) ↔ IsOrderedPair P ∧ jst (crd1 P) p ∧ jst (crd2 P) q) ∧
      (∀ P : ZFClass.{u}, ∀ p q : CMSTFormula.{u},
        jst P (p.disj q) ↔
          IsOrderedPair P ∧
            ((crd1 P = ∅ ∧ jst (crd2 P) p) ∨ (crd1 P = one ∧ jst (crd2 P) q))) ∧
      (∀ F : ZFClass.{u}, ∀ p q : CMSTFormula.{u},
        jst F (p.imp q) ↔ IsOnTo (justSet jst p) (justSet jst q) F) ∧
      (∀ A : ZFClass.{u}, A ᶜ∈ .univ → ∀ F : ZFClass.{u},
        ∀ u : ZFClass.{u} → CMSTFormula.{u},
          jst F (.ball A u) ↔
            IsOn (depDomain jst A) F ∧
              ∀ t : ZFClass.{u}, t ᶜ∈ depDomain jst A → jst (morseApp F t) (u (crd1 t))) ∧
      (∀ A : ZFClass.{u}, A ᶜ∈ .univ → ∀ T : ZFClass.{u},
        ∀ u : ZFClass.{u} → CMSTFormula.{u},
          jst T (.bex A u) ↔
            IsOrderedTriple T ∧
              jst (crd2 T) (.mem (crd1 T) A) ∧ jst (crd3 T) (u (crd1 T))) ∧
      (∀ x : ZFClass.{u}, ∀ p : CMSTFormula.{u},
        x ᶜ∈ justSet jst p → ∃! P : ZFClass.{u}, jst P (.mem x (justSet jst p))) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact ⟨IsPreJustification.holds_iff_exists_jst,
      @IsPreJustification.cmem_univ_of_jst jst h.toIsPreJustification,
      @justSet_cmem_univ jst h.toIsPreJustification,
      fun _ _ _ hpq ↦ @holds_iff_holds_of_jst jst h.toIsPreJustification _ _ _ hpq,
      IsPreJustification.jst_conj_iff,
      IsPreJustification.jst_disj_iff,
      IsPreJustification.jst_imp_iff,
      fun _ hA F u ↦ @IsPreJustification.jst_ball_iff jst h.toIsPreJustification _ hA F u,
      fun _ hA T u ↦ @IsPreJustification.jst_bex_iff jst h.toIsPreJustification _ hA T u,
      fun _ _ hx ↦ @IsJustification.existsUnique_jst_mem_justSet jst h _ _ hx⟩
  · rcases h with ⟨h1, h2, _, _, h5, h6, h7, h8, h9, h10⟩
    exact {
      toIsPreJustification := ⟨h1, @h2, h5, h6, h7, @h8, @h9⟩
      existsUnique_jst_mem_justSet := @h10
    }

end ZFClass

end Papers.arxiv_2606_19707
