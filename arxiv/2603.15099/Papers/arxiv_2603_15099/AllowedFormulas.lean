module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Laštovička, "Completeness of Relational
   Algebra via Cylindric Algebra", arXiv:2603.15099 (v1), https://arxiv.org/abs/2603.15099.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Relation
public import Papers.arxiv_2603_15099.SyntaxSemantics

/-!
# Equality/Coequality Relations, Active-Domain Generators, and Allowed Formulas

Formalizes Section 5 of Jan Laštovička, *Completeness of Relational Algebra via Cylindric
Algebra* (`arXiv:2603.15099v1`) under standard Lean axioms: syntactic variable equality and
coequality relations `eq(φ)` and `coeq(φ)`, diagonal containment of valuation sets, positive and
negative formulas, equivalence closures `cl_E`, active-domain variable sets `gen₀(φ)` and
`cogen₀(φ)`, projection containment in powers of the active domain `A(M)`, quantifier safety,
and Gelder–Topor allowed formulas.

## Main declarations
- `Formula.eqRel`, `Formula.coeqRel`: syntactic equality and coequality equivalence relations on
  variables `X` induced by a formula `φ`.
- `Formula.equivalence_eqRel`, `Formula.equivalence_coeqRel`, `eqvGen_restrict_ne_iff`,
  `Formula.eqRel_exists_iff`, `Formula.coeqRel_exists_iff`: equivalence-relation structure and
  characterization of existentially restricted closures.
- `Formula.eval_subset_diagSet_of_eqRel`, `Formula.compl_eval_subset_diagSet_of_coeqRel`:
  soundness of syntactic equality and coequality with respect to diagonal sets `D_{xy}`.
- `Formula.isPosBool`, `Formula.IsPositive`, `Formula.IsNegative`,
  `Formula.coeqRel_eq_of_isPositive`, `Formula.eqRel_eq_of_isNegative`: positive and negative
  formulas and triviality of their dual variable relations.
- `equivClosureSet`, `Formula.gen₀`, `Formula.cogen₀`: variable-set closure under a binary
  relation and active-domain generator/cogenerator variable sets.
- `tuplePow`, `imliEmbed_valProj_inter_subset`, `imliEmbed_tuplePow_union`,
  `valProj_equivClosureSet_subset_tuplePow`, `valProj_cylOpSet_of_disjoint`,
  `valProj_compl_cylOpSet_subset`: projection and cylindrification containment lemmas.
- `Formula.valProj_gen₀_subset_activeDomain`,
  `Formula.valProj_cogen₀_compl_subset_activeDomain`: active-domain containment of projections of
  `‖φ‖_M` and `(‖φ‖_M)ᶜ` onto `gen₀(φ)` and `cogen₀(φ)`.
- `Formula.IsQuantifierSafe`, `Formula.IsAllowed`: quantifier-safe and allowed first-order
  formulas.
-/

public section

namespace Papers.arxiv_2603_15099

/-! ### Section 5: Equality and coequality of variables (`text.tex:445-462`) -/

/-- Equivalence closure of the restriction of an equivalence relation `E` to `(X \ {x})²` agrees
with `E` on distinct pairs away from `x` and collapses to equality on `x`. -/
theorem eqvGen_restrict_ne_iff {X : Type*} {E : X → X → Prop} (hE : Equivalence E)
    {x u v : X} :
    Relation.EqvGen (fun a b ↦ a ≠ x ∧ b ≠ x ∧ E a b) u v ↔
      u = v ∨ (u ≠ x ∧ v ≠ x ∧ E u v) := by
  constructor
  · intro huv
    induction huv with
    | rel a b hab => exact Or.inr hab
    | refl a => exact Or.inl rfl
    | symm a b _ ih =>
      rcases ih with rfl | ⟨ha, hb, hab⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hb, ha, hE.symm hab⟩
    | trans a b c _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | ⟨ha, hb, hab⟩
      · exact ih₂
      · rcases ih₂ with rfl | ⟨_, hc, hbc⟩
        · exact Or.inr ⟨ha, hb, hab⟩
        · exact Or.inr ⟨ha, hc, hE.trans hab hbc⟩
  · rintro (rfl | hab)
    · exact Relation.EqvGen.refl u
    · exact Relation.EqvGen.rel u v hab

private theorem eqvGen_singleton_iff {X : Type*} {x₁ x₂ u v : X} :
    Relation.EqvGen (fun a b ↦ a = x₁ ∧ b = x₂) u v ↔
      u = v ∨ (u = x₁ ∧ v = x₂) ∨ (u = x₂ ∧ v = x₁) := by
  constructor
  · intro huv
    induction huv with
    | rel a b hab => exact Or.inr (Or.inl hab)
    | refl a => exact Or.inl rfl
    | symm a b _ ih =>
      rcases ih with rfl | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨hb, ha⟩)
      · exact Or.inr (Or.inl ⟨hb, ha⟩)
    | trans a b c _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ih₂
      · rcases ih₂ with rfl | ⟨hb', hc⟩ | ⟨_, hc⟩
        · exact Or.inr (Or.inl ⟨ha, hb⟩)
        · exact Or.inl (ha.trans (hb'.symm.trans (hb.trans hc.symm)))
        · exact Or.inl (ha.trans hc.symm)
      · rcases ih₂ with rfl | ⟨_, hc⟩ | ⟨hb', hc⟩
        · exact Or.inr (Or.inr ⟨ha, hb⟩)
        · exact Or.inl (ha.trans hc.symm)
        · exact Or.inl (ha.trans (hb'.symm.trans (hb.trans hc.symm)))
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Relation.EqvGen.refl u
    · exact Relation.EqvGen.rel u v ⟨rfl, rfl⟩
    · exact Relation.EqvGen.symm v u (Relation.EqvGen.rel v u ⟨rfl, rfl⟩)

private theorem eqvGen_pred_of_ne {X : Type*} {r : X → X → Prop} {P : X → Prop}
    (hr : ∀ a b, r a b → a ≠ b → P a ∧ P b) {u v : X}
    (huv : Relation.EqvGen r u v) : u ≠ v → P u ∧ P v := by
  have haux : u = v ∨ (P u ∧ P v) := by
    induction huv with
    | rel a b hab =>
      by_cases heq : a = b
      · exact Or.inl heq
      · exact Or.inr (hr a b hab heq)
    | refl a => exact Or.inl rfl
    | symm a b _ ih =>
      rcases ih with rfl | ⟨ha, hb⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hb, ha⟩
    | trans a b c _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | ⟨ha, hb⟩
      · exact ih₂
      · rcases ih₂ with rfl | ⟨_, hc⟩
        · exact Or.inr ⟨ha, hb⟩
        · exact Or.inr ⟨ha, hc⟩
  exact fun hne ↦ haux.resolve_left hne

private theorem eqvGen_eq_of_imp_eq {X : Type*} {r : X → X → Prop}
    (hr : ∀ a b, r a b → a = b) : Relation.EqvGen r = Eq := by
  funext a b
  apply propext
  constructor
  · intro hab
    induction hab with
    | rel u v huv => exact hr u v huv
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · rintro rfl
    exact Relation.EqvGen.refl a

private theorem eq_is_equivalence {X : Type*} : Equivalence (@Eq X) :=
  ⟨Eq.refl, Eq.symm, Eq.trans⟩

namespace Formula

variable {R : Type*} {δ : R → ℕ} {X : Type*}

private def eqCoeqRel : Formula R δ X → (X → X → Prop) × (X → X → Prop)
  | verum => (Eq, Eq)
  | rel _ _ => (Eq, Eq)
  | eq x₁ x₂ => (Relation.EqvGen (fun a b ↦ a = x₁ ∧ b = x₂), Eq)
  | not φ => ((eqCoeqRel φ).2, (eqCoeqRel φ).1)
  | and φ ψ =>
    (Relation.EqvGen (fun a b ↦ (eqCoeqRel φ).1 a b ∨ (eqCoeqRel ψ).1 a b),
     fun a b ↦ (eqCoeqRel φ).2 a b ∧ (eqCoeqRel ψ).2 a b)
  | or φ ψ =>
    (fun a b ↦ (eqCoeqRel φ).1 a b ∧ (eqCoeqRel ψ).1 a b,
     Relation.EqvGen (fun a b ↦ (eqCoeqRel φ).2 a b ∨ (eqCoeqRel ψ).2 a b))
  | exists_ x φ =>
    (Relation.EqvGen (fun a b ↦ a ≠ x ∧ b ≠ x ∧ (eqCoeqRel φ).1 a b),
     Relation.EqvGen (fun a b ↦ a ≠ x ∧ b ≠ x ∧ (eqCoeqRel φ).2 a b))

/-- Syntactic equality relation `eq(φ)` on variables `X` induced by a formula `φ`. -/
def eqRel (φ : Formula R δ X) : X → X → Prop := (eqCoeqRel φ).1

/-- Syntactic coequality relation `coeq(φ)` on variables `X` induced by a formula `φ`. -/
def coeqRel (φ : Formula R δ X) : X → X → Prop := (eqCoeqRel φ).2

@[simp] theorem eqRel_verum : eqRel (verum : Formula R δ X) = Eq := by rfl
@[simp] theorem coeqRel_verum : coeqRel (verum : Formula R δ X) = Eq := by rfl

@[simp] theorem eqRel_rel (r : R) (args : Fin (δ r) → X) : eqRel (rel r args) = Eq := by rfl
@[simp] theorem coeqRel_rel (r : R) (args : Fin (δ r) → X) : coeqRel (rel r args) = Eq := by rfl

@[simp] theorem eqRel_eq (x₁ x₂ : X) :
    eqRel (eq (R := R) (δ := δ) x₁ x₂) = Relation.EqvGen (fun a b ↦ a = x₁ ∧ b = x₂) := by rfl

@[simp] theorem coeqRel_eq (x₁ x₂ : X) : coeqRel (eq (R := R) (δ := δ) x₁ x₂) = Eq := by rfl

@[simp] theorem eqRel_not (φ : Formula R δ X) : eqRel (not φ) = coeqRel φ := by rfl
@[simp] theorem coeqRel_not (φ : Formula R δ X) : coeqRel (not φ) = eqRel φ := by rfl

@[simp] theorem eqRel_and (φ ψ : Formula R δ X) :
    eqRel (and φ ψ) = Relation.EqvGen (fun a b ↦ eqRel φ a b ∨ eqRel ψ a b) := by rfl

@[simp] theorem coeqRel_and (φ ψ : Formula R δ X) :
    coeqRel (and φ ψ) = fun a b ↦ coeqRel φ a b ∧ coeqRel ψ a b := by rfl

@[simp] theorem eqRel_or (φ ψ : Formula R δ X) :
    eqRel (or φ ψ) = fun a b ↦ eqRel φ a b ∧ eqRel ψ a b := by rfl

@[simp] theorem coeqRel_or (φ ψ : Formula R δ X) :
    coeqRel (or φ ψ) = Relation.EqvGen (fun a b ↦ coeqRel φ a b ∨ coeqRel ψ a b) := by rfl

@[simp] theorem eqRel_exists_ (x : X) (φ : Formula R δ X) :
    eqRel (exists_ x φ) = Relation.EqvGen (fun a b ↦ a ≠ x ∧ b ≠ x ∧ eqRel φ a b) := by rfl

@[simp] theorem coeqRel_exists_ (x : X) (φ : Formula R δ X) :
    coeqRel (exists_ x φ) = Relation.EqvGen (fun a b ↦ a ≠ x ∧ b ≠ x ∧ coeqRel φ a b) := by rfl

/-- Syntactic equality of `φ ∨ ψ` coincides with that of the De Morgan encoding `¬(¬φ ∧ ¬ψ)`. -/
theorem eqRel_or_eq_not_and_not (φ ψ : Formula R δ X) :
    eqRel (or φ ψ) = eqRel (not (and (not φ) (not ψ))) := by rfl

/-- Syntactic coequality of `φ ∨ ψ` coincides with that of `¬(¬φ ∧ ¬ψ)`. -/
theorem coeqRel_or_eq_not_and_not (φ ψ : Formula R δ X) :
    coeqRel (or φ ψ) = coeqRel (not (and (not φ) (not ψ))) := by rfl

/-- Explicit pair characterization of `eqRel (x₁ ≈ x₂)`. -/
theorem eqRel_eq_iff {x₁ x₂ u v : X} :
    (eq (R := R) (δ := δ) x₁ x₂).eqRel u v ↔
      u = v ∨ (u = x₁ ∧ v = x₂) ∨ (u = x₂ ∧ v = x₁) :=
  eqvGen_singleton_iff

private theorem equivalence_eqRel_and_coeqRel (φ : Formula R δ X) :
    Equivalence φ.eqRel ∧ Equivalence φ.coeqRel := by
  induction φ with
  | verum => exact ⟨eq_is_equivalence, eq_is_equivalence⟩
  | rel _ _ => exact ⟨eq_is_equivalence, eq_is_equivalence⟩
  | eq x₁ x₂ => exact ⟨Relation.EqvGen.is_equivalence _, eq_is_equivalence⟩
  | not _ ih => exact ⟨ih.2, ih.1⟩
  | and _ _ ih₁ ih₂ =>
    refine ⟨Relation.EqvGen.is_equivalence _, ?_⟩
    exact ⟨fun a ↦ ⟨ih₁.2.refl a, ih₂.2.refl a⟩,
      fun h ↦ ⟨ih₁.2.symm h.1, ih₂.2.symm h.2⟩,
      fun h h' ↦ ⟨ih₁.2.trans h.1 h'.1, ih₂.2.trans h.2 h'.2⟩⟩
  | or _ _ ih₁ ih₂ =>
    refine ⟨?_, Relation.EqvGen.is_equivalence _⟩
    exact ⟨fun a ↦ ⟨ih₁.1.refl a, ih₂.1.refl a⟩,
      fun h ↦ ⟨ih₁.1.symm h.1, ih₂.1.symm h.2⟩,
      fun h h' ↦ ⟨ih₁.1.trans h.1 h'.1, ih₂.1.trans h.2 h'.2⟩⟩
  | exists_ _ _ _ =>
    exact ⟨Relation.EqvGen.is_equivalence _, Relation.EqvGen.is_equivalence _⟩

/-- For every formula `φ`, `φ.eqRel` is an equivalence relation on `X`. -/
theorem equivalence_eqRel (φ : Formula R δ X) : Equivalence φ.eqRel :=
  (equivalence_eqRel_and_coeqRel φ).1

/-- For every formula `φ`, `φ.coeqRel` is an equivalence relation on `X`. -/
theorem equivalence_coeqRel (φ : Formula R δ X) : Equivalence φ.coeqRel :=
  (equivalence_eqRel_and_coeqRel φ).2

/-- Reflexivity of `φ.eqRel`. -/
@[simp] theorem eqRel_refl (φ : Formula R δ X) (x : X) : φ.eqRel x x :=
  (equivalence_eqRel φ).refl x

/-- Symmetry of `φ.eqRel`. -/
theorem eqRel_symm {φ : Formula R δ X} {x y : X} (h : φ.eqRel x y) : φ.eqRel y x :=
  (equivalence_eqRel φ).symm h

/-- Transitivity of `φ.eqRel`. -/
theorem eqRel_trans {φ : Formula R δ X} {x y z : X}
    (h₁ : φ.eqRel x y) (h₂ : φ.eqRel y z) : φ.eqRel x z :=
  (equivalence_eqRel φ).trans h₁ h₂

/-- Reflexivity of `φ.coeqRel`. -/
@[simp] theorem coeqRel_refl (φ : Formula R δ X) (x : X) : φ.coeqRel x x :=
  (equivalence_coeqRel φ).refl x

/-- Symmetry of `φ.coeqRel`. -/
theorem coeqRel_symm {φ : Formula R δ X} {x y : X} (h : φ.coeqRel x y) : φ.coeqRel y x :=
  (equivalence_coeqRel φ).symm h

/-- Transitivity of `φ.coeqRel`. -/
theorem coeqRel_trans {φ : Formula R δ X} {x y z : X}
    (h₁ : φ.coeqRel x y) (h₂ : φ.coeqRel y z) : φ.coeqRel x z :=
  (equivalence_coeqRel φ).trans h₁ h₂

/-- Sharp characterization of `eqRel` on an existentially quantified formula `(∃x)φ`. -/
theorem eqRel_exists_iff {x : X} {φ : Formula R δ X} {u v : X} :
    (exists_ x φ).eqRel u v ↔ u = v ∨ (u ≠ x ∧ v ≠ x ∧ φ.eqRel u v) :=
  eqvGen_restrict_ne_iff (equivalence_eqRel φ)

/-- Sharp characterization of `coeqRel` on an existentially quantified formula `(∃x)φ`. -/
theorem coeqRel_exists_iff {x : X} {φ : Formula R δ X} {u v : X} :
    (exists_ x φ).coeqRel u v ↔ u = v ∨ (u ≠ x ∧ v ≠ x ∧ φ.coeqRel u v) :=
  eqvGen_restrict_ne_iff (equivalence_coeqRel φ)

private theorem eqCoeqRel_mem_fv_of_ne [DecidableEq X] (φ : Formula R δ X) :
    (∀ {x y : X}, φ.eqRel x y → x ≠ y → x ∈ φ.fv ∧ y ∈ φ.fv) ∧
    (∀ {x y : X}, φ.coeqRel x y → x ≠ y → x ∈ φ.fv ∧ y ∈ φ.fv) := by
  induction φ with
  | verum =>
    exact ⟨fun h hne ↦ (hne h).elim, fun h hne ↦ (hne h).elim⟩
  | rel _ _ =>
    exact ⟨fun h hne ↦ (hne h).elim, fun h hne ↦ (hne h).elim⟩
  | eq x₁ x₂ =>
    refine ⟨fun h hne ↦ eqvGen_pred_of_ne ?_ h hne, fun h hne ↦ (hne h).elim⟩
    rintro a b ⟨rfl, rfl⟩ _
    simp
  | not _ ih =>
    simp only [fv_not]
    exact ⟨fun h hne ↦ ih.2 h hne, fun h hne ↦ ih.1 h hne⟩
  | and φ ψ ih₁ ih₂ =>
    simp only [fv_and]
    refine ⟨fun h hne ↦ eqvGen_pred_of_ne ?_ h hne, fun h hne ↦ ?_⟩
    · rintro a b (hab | hab) hab_ne
      · obtain ⟨ha, hb⟩ := ih₁.1 hab hab_ne
        exact ⟨Finset.mem_union_left _ ha, Finset.mem_union_left _ hb⟩
      · obtain ⟨ha, hb⟩ := ih₂.1 hab hab_ne
        exact ⟨Finset.mem_union_right _ ha, Finset.mem_union_right _ hb⟩
    · obtain ⟨hx, hy⟩ := ih₁.2 h.1 hne
      exact ⟨Finset.mem_union_left _ hx, Finset.mem_union_left _ hy⟩
  | or φ ψ ih₁ ih₂ =>
    simp only [fv_or]
    refine ⟨fun h hne ↦ ?_, fun h hne ↦ eqvGen_pred_of_ne ?_ h hne⟩
    · obtain ⟨hx, hy⟩ := ih₁.1 h.1 hne
      exact ⟨Finset.mem_union_left _ hx, Finset.mem_union_left _ hy⟩
    · rintro a b (hab | hab) hab_ne
      · obtain ⟨ha, hb⟩ := ih₁.2 hab hab_ne
        exact ⟨Finset.mem_union_left _ ha, Finset.mem_union_left _ hb⟩
      · obtain ⟨ha, hb⟩ := ih₂.2 hab hab_ne
        exact ⟨Finset.mem_union_right _ ha, Finset.mem_union_right _ hb⟩
  | exists_ z φ ih =>
    simp only [fv_exists_]
    refine ⟨fun h hne ↦ ?_, fun h hne ↦ ?_⟩
    · obtain ⟨hxz, hyz, hrel⟩ := (eqRel_exists_iff.mp h).resolve_left hne
      obtain ⟨hx, hy⟩ := ih.1 hrel hne
      exact ⟨Finset.mem_erase.mpr ⟨hxz, hx⟩, Finset.mem_erase.mpr ⟨hyz, hy⟩⟩
    · obtain ⟨hxz, hyz, hrel⟩ := (coeqRel_exists_iff.mp h).resolve_left hne
      obtain ⟨hx, hy⟩ := ih.2 hrel hne
      exact ⟨Finset.mem_erase.mpr ⟨hxz, hx⟩, Finset.mem_erase.mpr ⟨hyz, hy⟩⟩

/-- Any two distinct variables related by `φ.eqRel` belong to `FV(φ)`. -/
theorem eqRel_mem_fv_of_ne [DecidableEq X] {φ : Formula R δ X} {x y : X}
    (h : φ.eqRel x y) (hxy : x ≠ y) : x ∈ φ.fv ∧ y ∈ φ.fv :=
  (eqCoeqRel_mem_fv_of_ne φ).1 h hxy

/-- Any two distinct variables related by `φ.coeqRel` belong to `FV(φ)`. -/
theorem coeqRel_mem_fv_of_ne [DecidableEq X] {φ : Formula R δ X} {x y : X}
    (h : φ.coeqRel x y) (hxy : x ≠ y) : x ∈ φ.fv ∧ y ∈ φ.fv :=
  (eqCoeqRel_mem_fv_of_ne φ).2 h hxy

/-! ### Diagonal containment for `eqRel` and `coeqRel` (`lem:eq_coeq`, `text.tex:464-490`) -/

private theorem subset_diagSet_of_eqvGen {M : Type*} {V : Set (Valuation X M)}
    {r : X → X → Prop} (hr : ∀ a b, r a b → V ⊆ diagSet a b) {x y : X}
    (hxy : Relation.EqvGen r x y) : V ⊆ diagSet x y := by
  induction hxy with
  | rel a b hab => exact hr a b hab
  | refl a =>
    rw [diagSet_self]
    exact Set.subset_univ V
  | symm a b _ ih =>
    rwa [diagSet_comm]
  | trans a b c _ _ ih₁ ih₂ =>
    exact (Set.subset_inter ih₁ ih₂).trans diagSet_inter_subset

private theorem eval_and_compl_subset_diagSet {M : Type*} (st : DBStructure R δ M)
    (φ : Formula R δ X) :
    (∀ {x y : X}, φ.eqRel x y → eval st φ ⊆ diagSet x y) ∧
    (∀ {x y : X}, φ.coeqRel x y → (eval st φ)ᶜ ⊆ diagSet x y) := by
  induction φ with
  | verum =>
    refine ⟨?_, ?_⟩ <;>
    · rintro x _ rfl
      rw [diagSet_self]
      exact Set.subset_univ _
  | rel _ _ =>
    refine ⟨?_, ?_⟩ <;>
    · rintro x _ rfl
      rw [diagSet_self]
      exact Set.subset_univ _
  | eq x₁ x₂ =>
    simp only [eval_eq]
    refine ⟨fun h ↦ subset_diagSet_of_eqvGen ?_ h, ?_⟩
    · rintro a b ⟨rfl, rfl⟩
      exact Set.Subset.rfl
    · rintro x _ rfl
      rw [diagSet_self]
      exact Set.subset_univ _
  | not φ ih =>
    simp only [eval_not, compl_compl]
    exact ⟨fun h ↦ ih.2 h, fun h ↦ ih.1 h⟩
  | and φ ψ ih₁ ih₂ =>
    simp only [eval_and, Set.compl_inter]
    refine ⟨fun h ↦ subset_diagSet_of_eqvGen ?_ h,
      fun h ↦ Set.union_subset (ih₁.2 h.1) (ih₂.2 h.2)⟩
    rintro a b (hab | hab)
    · exact Set.inter_subset_left.trans (ih₁.1 hab)
    · exact Set.inter_subset_right.trans (ih₂.1 hab)
  | or φ ψ ih₁ ih₂ =>
    simp only [eval_or, Set.compl_union]
    refine ⟨fun h ↦ Set.union_subset (ih₁.1 h.1) (ih₂.1 h.2),
      fun h ↦ subset_diagSet_of_eqvGen ?_ h⟩
    rintro a b (hab | hab)
    · exact Set.inter_subset_left.trans (ih₁.2 hab)
    · exact Set.inter_subset_right.trans (ih₂.2 hab)
  | exists_ z φ ih =>
    simp only [eval_exists_]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases eqRel_exists_iff.mp h with rfl | ⟨hxz, hyz, hrel⟩
      · rw [diagSet_self]
        exact Set.subset_univ _
      · exact (cylOp_mono z (ih.1 hrel)).trans (cylOp_diagSet_of_ne hxz.symm hyz.symm).le
    · rcases coeqRel_exists_iff.mp h with rfl | ⟨_, _, hrel⟩
      · rw [diagSet_self]
        exact Set.subset_univ _
      · exact (compl_cylOp_subset z (eval st φ)).trans (ih.2 hrel)

/-- If `(x, y) ∈ eq(φ)`, then every valuation satisfying `φ` identifies `x` and `y`. -/
theorem eval_subset_diagSet_of_eqRel {M : Type*} {st : DBStructure R δ M}
    {φ : Formula R δ X} {x y : X} (h : φ.eqRel x y) :
    eval st φ ⊆ diagSet x y :=
  (eval_and_compl_subset_diagSet st φ).1 h

/-- If `(x, y) ∈ coeq(φ)`, then every valuation refuting `φ` identifies `x` and `y`. -/
theorem compl_eval_subset_diagSet_of_coeqRel {M : Type*} {st : DBStructure R δ M}
    {φ : Formula R δ X} {x y : X} (h : φ.coeqRel x y) :
    (eval st φ)ᶜ ⊆ diagSet x y :=
  (eval_and_compl_subset_diagSet st φ).2 h

/-! ### Positive and negative formulas (`lem:pos_neg_coeq_eq`, `text.tex:492-505`) -/

/-- Boolean syntactic positivity test on formulas, treating `φ ∨ ψ` as `¬(¬φ ∧ ¬ψ)`. -/
def isPosBool : Formula R δ X → Bool
  | verum => true
  | rel _ _ => true
  | eq _ _ => true
  | not φ => !φ.isPosBool
  | and φ ψ => φ.isPosBool || ψ.isPosBool
  | or φ ψ => φ.isPosBool && ψ.isPosBool
  | exists_ _ φ => φ.isPosBool

@[simp] theorem isPosBool_verum : (verum : Formula R δ X).isPosBool = true := by rfl
@[simp] theorem isPosBool_rel (r : R) (args : Fin (δ r) → X) : (rel r args).isPosBool = true := by
  rfl
@[simp] theorem isPosBool_eq (x₁ x₂ : X) : (eq (R := R) (δ := δ) x₁ x₂).isPosBool = true := by rfl
@[simp] theorem isPosBool_not (φ : Formula R δ X) : (not φ).isPosBool = !φ.isPosBool := by rfl
@[simp] theorem isPosBool_and (φ ψ : Formula R δ X) :
    (and φ ψ).isPosBool = (φ.isPosBool || ψ.isPosBool) := by rfl
@[simp] theorem isPosBool_or (φ ψ : Formula R δ X) :
    (or φ ψ).isPosBool = (φ.isPosBool && ψ.isPosBool) := by rfl
@[simp] theorem isPosBool_exists_ (x : X) (φ : Formula R δ X) :
    (exists_ x φ).isPosBool = φ.isPosBool := by rfl

/-- Syntactically positive formulas: atoms are positive, negation flips positivity, existential
quantification preserves positivity, conjunction is positive if either conjunct is positive, and
disjunction is positive if both disjuncts are positive. -/
def IsPositive (φ : Formula R δ X) : Prop := φ.isPosBool = true

/-- Syntactically negative formulas are those formulas that are not positive. -/
def IsNegative (φ : Formula R δ X) : Prop := φ.isPosBool = false

@[simp] theorem isPositive_verum : (verum : Formula R δ X).IsPositive := by rfl
@[simp] theorem isPositive_rel (r : R) (args : Fin (δ r) → X) : (rel r args).IsPositive := by rfl
@[simp] theorem isPositive_eq (x₁ x₂ : X) : (eq (R := R) (δ := δ) x₁ x₂).IsPositive := by rfl

@[simp] theorem isPositive_not_iff {φ : Formula R δ X} :
    (not φ).IsPositive ↔ ¬ φ.IsPositive := by
  simp [IsPositive]

@[simp] theorem isPositive_and_iff {φ ψ : Formula R δ X} :
    (and φ ψ).IsPositive ↔ φ.IsPositive ∨ ψ.IsPositive := by
  simp [IsPositive]

@[simp] theorem isPositive_or_iff {φ ψ : Formula R δ X} :
    (or φ ψ).IsPositive ↔ φ.IsPositive ∧ ψ.IsPositive := by
  simp [IsPositive]

@[simp] theorem isPositive_exists_iff {x : X} {φ : Formula R δ X} :
    (exists_ x φ).IsPositive ↔ φ.IsPositive := by rfl

@[simp] theorem isNegative_iff_not_isPositive {φ : Formula R δ X} :
    φ.IsNegative ↔ ¬ φ.IsPositive := by
  simp [IsNegative, IsPositive]

/-- A formula is positive if and only if it is not negative. -/
theorem isPositive_iff_not_isNegative {φ : Formula R δ X} :
    φ.IsPositive ↔ ¬ φ.IsNegative := by
  simp [IsNegative, IsPositive]

/-- Every formula is either positive or negative. -/
theorem isPositive_or_isNegative (φ : Formula R δ X) : φ.IsPositive ∨ φ.IsNegative := by
  cases h : φ.isPosBool
  · exact Or.inr h
  · exact Or.inl h

/-- Negation of a formula is negative if and only if the formula is positive. -/
theorem isNegative_not_iff {φ : Formula R δ X} :
    (not φ).IsNegative ↔ φ.IsPositive := by
  simp

/-- Conjunction is negative if and only if both conjuncts are negative. -/
theorem isNegative_and_iff {φ ψ : Formula R δ X} :
    (and φ ψ).IsNegative ↔ φ.IsNegative ∧ ψ.IsNegative := by
  simp [not_or]

/-- Disjunction is negative if and only if at least one disjunct is negative. -/
theorem isNegative_or_iff {φ ψ : Formula R δ X} :
    (or φ ψ).IsNegative ↔ φ.IsNegative ∨ ψ.IsNegative := by
  simp only [isNegative_iff_not_isPositive, isPositive_or_iff, Classical.not_and_iff_not_or_not]

/-- Existential quantification is negative if and only if the matrix is negative. -/
theorem isNegative_exists_iff {x : X} {φ : Formula R δ X} :
    (exists_ x φ).IsNegative ↔ φ.IsNegative := by
  simp

private theorem coeqRel_pos_and_eqRel_neg (φ : Formula R δ X) :
    (φ.IsPositive → φ.coeqRel = Eq) ∧ (φ.IsNegative → φ.eqRel = Eq) := by
  induction φ with
  | verum => exact ⟨fun _ ↦ rfl, fun h ↦ by simp at h⟩
  | rel _ _ => exact ⟨fun _ ↦ rfl, fun h ↦ by simp at h⟩
  | eq _ _ => exact ⟨fun _ ↦ rfl, fun h ↦ by simp at h⟩
  | not φ ih =>
    refine ⟨fun h ↦ ih.2 (isNegative_iff_not_isPositive.mpr (isPositive_not_iff.mp h)),
      fun h ↦ ih.1 (isNegative_not_iff.mp h)⟩
  | and φ ψ ih₁ ih₂ =>
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases isPositive_and_iff.mp h with hφ | hψ
      · funext a b
        apply propext
        simp only [coeqRel_and, ih₁.1 hφ]
        exact ⟨fun hab ↦ hab.1, fun hab ↦ ⟨hab, hab ▸ ψ.coeqRel_refl a⟩⟩
      · funext a b
        apply propext
        simp only [coeqRel_and, ih₂.1 hψ]
        exact ⟨fun hab ↦ hab.2, fun hab ↦ ⟨hab ▸ φ.coeqRel_refl a, hab⟩⟩
    · obtain ⟨hφ, hψ⟩ := isNegative_and_iff.mp h
      simp only [eqRel_and, ih₁.2 hφ, ih₂.2 hψ]
      exact eqvGen_eq_of_imp_eq fun _ _ hab ↦ hab.elim id id
  | or φ ψ ih₁ ih₂ =>
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨hφ, hψ⟩ := isPositive_or_iff.mp h
      simp only [coeqRel_or, ih₁.1 hφ, ih₂.1 hψ]
      exact eqvGen_eq_of_imp_eq fun _ _ hab ↦ hab.elim id id
    · rcases isNegative_or_iff.mp h with hφ | hψ
      · funext a b
        apply propext
        simp only [eqRel_or, ih₁.2 hφ]
        exact ⟨fun hab ↦ hab.1, fun hab ↦ ⟨hab, hab ▸ ψ.eqRel_refl a⟩⟩
      · funext a b
        apply propext
        simp only [eqRel_or, ih₂.2 hψ]
        exact ⟨fun hab ↦ hab.2, fun hab ↦ ⟨hab ▸ φ.eqRel_refl a, hab⟩⟩
  | exists_ x φ ih =>
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simp only [coeqRel_exists_, ih.1 (isPositive_exists_iff.mp h)]
      exact eqvGen_eq_of_imp_eq fun _ _ hab ↦ hab.2.2
    · simp only [eqRel_exists_, ih.2 (isNegative_exists_iff.mp h)]
      exact eqvGen_eq_of_imp_eq fun _ _ hab ↦ hab.2.2

/-- For every positive formula `φ`, `coeq(φ)` is the identity relation on `X`. -/
theorem coeqRel_eq_of_isPositive {φ : Formula R δ X} (h : φ.IsPositive) : φ.coeqRel = Eq :=
  (coeqRel_pos_and_eqRel_neg φ).1 h

/-- For every negative formula `φ`, `eq(φ)` is the identity relation on `X`. -/
theorem eqRel_eq_of_isNegative {φ : Formula R δ X} (h : φ.IsNegative) : φ.eqRel = Eq :=
  (coeqRel_pos_and_eqRel_neg φ).2 h

end Formula

/-! ### Equivalence closure `cl_E`, `gen₀`, and `cogen₀` (`text.tex:509-527`) -/

/-- Closure `cl_E(Y) = {y ∈ X | ∃ x ∈ Y, E x y}` of a finite variable set `Y` under a binary
relation `E` on a finite variable universe `X`. -/
noncomputable def equivClosureSet {X : Type*} [Fintype X] (E : X → X → Prop)
    (Y : Finset X) : Finset X := by
  classical
  exact Finset.univ.filter fun y ↦ ∃ x ∈ Y, E x y

@[simp] theorem mem_equivClosureSet {X : Type*} [Fintype X] {E : X → X → Prop}
    {Y : Finset X} {y : X} :
    y ∈ equivClosureSet E Y ↔ ∃ x ∈ Y, E x y := by
  classical
  simp [equivClosureSet]

/-- Any reflexive relation `E` satisfies `Y ⊆ cl_E(Y)`. -/
theorem subset_equivClosureSet {X : Type*} [Fintype X] {E : X → X → Prop}
    (hRefl : ∀ x, E x x) (Y : Finset X) : Y ⊆ equivClosureSet E Y :=
  fun y hy ↦ mem_equivClosureSet.mpr ⟨y, hy, hRefl y⟩

@[simp] theorem equivClosureSet_empty {X : Type*} [Fintype X] (E : X → X → Prop) :
    equivClosureSet E ∅ = ∅ := by
  ext y
  simp

@[simp] theorem equivClosureSet_eq_self {X : Type*} [Fintype X] (Y : Finset X) :
    equivClosureSet Eq Y = Y := by
  ext y
  simp

/-- Monotonicity of `equivClosureSet` in the variable set `Y`. -/
theorem equivClosureSet_mono_set {X : Type*} [Fintype X] (E : X → X → Prop)
    {Y₁ Y₂ : Finset X} (h : Y₁ ⊆ Y₂) :
    equivClosureSet E Y₁ ⊆ equivClosureSet E Y₂ := by
  intro y hy
  obtain ⟨x, hx, hxy⟩ := mem_equivClosureSet.mp hy
  exact mem_equivClosureSet.mpr ⟨x, h hx, hxy⟩

/-- Monotonicity of `equivClosureSet` in the relation `E`. -/
theorem equivClosureSet_mono_rel {X : Type*} [Fintype X] {E₁ E₂ : X → X → Prop}
    (h : ∀ x y, E₁ x y → E₂ x y) (Y : Finset X) :
    equivClosureSet E₁ Y ⊆ equivClosureSet E₂ Y := by
  intro y hy
  obtain ⟨x, hx, hxy⟩ := mem_equivClosureSet.mp hy
  exact mem_equivClosureSet.mpr ⟨x, hx, h x y hxy⟩

/-- Idempotence of `equivClosureSet` under an equivalence relation `E`. -/
theorem equivClosureSet_idem {X : Type*} [Fintype X] {E : X → X → Prop}
    (hE : Equivalence E) (Y : Finset X) :
    equivClosureSet E (equivClosureSet E Y) = equivClosureSet E Y := by
  refine Finset.Subset.antisymm (fun z hz ↦ ?_) (subset_equivClosureSet hE.refl _)
  obtain ⟨y, hy, hyz⟩ := mem_equivClosureSet.mp hz
  obtain ⟨x, hx, hxy⟩ := mem_equivClosureSet.mp hy
  exact mem_equivClosureSet.mpr ⟨x, hx, hE.trans hxy hyz⟩

namespace Formula

section GenZero

variable {R : Type*} {δ : R → ℕ} {X : Type*} [Fintype X] [DecidableEq X]

private noncomputable def genCogen₀ : Formula R δ X → Finset X × Finset X
  | verum => (∅, ∅)
  | rel _ args => (Finset.univ.image args, ∅)
  | eq _ _ => (∅, ∅)
  | not φ => ((genCogen₀ φ).2, (genCogen₀ φ).1)
  | and φ ψ =>
    (equivClosureSet (and φ ψ).eqRel ((genCogen₀ φ).1 ∪ (genCogen₀ ψ).1),
     (genCogen₀ φ).2 ∩ (genCogen₀ ψ).2)
  | or φ ψ =>
    ((genCogen₀ φ).1 ∩ (genCogen₀ ψ).1,
     equivClosureSet (or φ ψ).coeqRel ((genCogen₀ φ).2 ∪ (genCogen₀ ψ).2))
  | exists_ x φ => (((genCogen₀ φ).1).erase x, ((genCogen₀ φ).2).erase x)

/-- Active-domain generator variable set `gen₀(φ)` of a formula `φ`. -/
noncomputable def gen₀ (φ : Formula R δ X) : Finset X := (genCogen₀ φ).1

/-- Active-domain cogenerator variable set `cogen₀(φ)` of a formula `φ`. -/
noncomputable def cogen₀ (φ : Formula R δ X) : Finset X := (genCogen₀ φ).2

@[simp] theorem gen₀_verum : gen₀ (verum : Formula R δ X) = ∅ := by rfl
@[simp] theorem cogen₀_verum : cogen₀ (verum : Formula R δ X) = ∅ := by rfl

@[simp] theorem gen₀_rel (r : R) (args : Fin (δ r) → X) :
    gen₀ (rel r args) = Finset.univ.image args := by rfl

@[simp] theorem cogen₀_rel (r : R) (args : Fin (δ r) → X) :
    cogen₀ (rel r args) = ∅ := by rfl

@[simp] theorem gen₀_eq (x₁ x₂ : X) : gen₀ (eq (R := R) (δ := δ) x₁ x₂) = ∅ := by rfl
@[simp] theorem cogen₀_eq (x₁ x₂ : X) : cogen₀ (eq (R := R) (δ := δ) x₁ x₂) = ∅ := by rfl

@[simp] theorem gen₀_not (φ : Formula R δ X) : gen₀ (not φ) = cogen₀ φ := by rfl
@[simp] theorem cogen₀_not (φ : Formula R δ X) : cogen₀ (not φ) = gen₀ φ := by rfl

@[simp] theorem gen₀_and (φ ψ : Formula R δ X) :
    gen₀ (and φ ψ) = equivClosureSet (and φ ψ).eqRel (gen₀ φ ∪ gen₀ ψ) := by rfl

@[simp] theorem cogen₀_and (φ ψ : Formula R δ X) :
    cogen₀ (and φ ψ) = cogen₀ φ ∩ cogen₀ ψ := by rfl

@[simp] theorem gen₀_or (φ ψ : Formula R δ X) :
    gen₀ (or φ ψ) = gen₀ φ ∩ gen₀ ψ := by rfl

@[simp] theorem cogen₀_or (φ ψ : Formula R δ X) :
    cogen₀ (or φ ψ) = equivClosureSet (or φ ψ).coeqRel (cogen₀ φ ∪ cogen₀ ψ) := by rfl

@[simp] theorem gen₀_exists_ (x : X) (φ : Formula R δ X) :
    gen₀ (exists_ x φ) = (gen₀ φ).erase x := by rfl

@[simp] theorem cogen₀_exists_ (x : X) (φ : Formula R δ X) :
    cogen₀ (exists_ x φ) = (cogen₀ φ).erase x := by rfl

/-- Generator variable set of `φ ∨ ψ` agrees with that of `¬(¬φ ∧ ¬ψ)`. -/
theorem gen₀_or_eq_not_and_not (φ ψ : Formula R δ X) :
    gen₀ (or φ ψ) = gen₀ (not (and (not φ) (not ψ))) := by rfl

/-- Cogenerator variable set of `φ ∨ ψ` agrees with that of `¬(¬φ ∧ ¬ψ)`. -/
theorem cogen₀_or_eq_not_and_not (φ ψ : Formula R δ X) :
    cogen₀ (or φ ψ) = cogen₀ (not (and (not φ) (not ψ))) := by rfl

private theorem gen₀_and_cogen₀_subset_fv (φ : Formula R δ X) :
    φ.gen₀ ⊆ φ.fv ∧ φ.cogen₀ ⊆ φ.fv := by
  induction φ with
  | verum =>
    simp only [gen₀_verum, cogen₀_verum]
    exact ⟨Finset.empty_subset _, Finset.empty_subset _⟩
  | rel r args =>
    simp only [gen₀_rel, cogen₀_rel, fv_rel]
    exact ⟨Finset.Subset.rfl, Finset.empty_subset _⟩
  | eq _ _ =>
    simp only [gen₀_eq, cogen₀_eq]
    exact ⟨Finset.empty_subset _, Finset.empty_subset _⟩
  | not _ ih =>
    simp only [gen₀_not, cogen₀_not, fv_not]
    exact ⟨ih.2, ih.1⟩
  | and φ ψ ih₁ ih₂ =>
    simp only [gen₀_and, cogen₀_and]
    refine ⟨fun y hy ↦ ?_, ?_⟩
    · obtain ⟨x, hx, hxy⟩ := mem_equivClosureSet.mp hy
      have hxfv : x ∈ (and φ ψ).fv := by
        rw [fv_and]
        exact Finset.union_subset_union ih₁.1 ih₂.1 hx
      by_cases heq : x = y
      · exact heq ▸ hxfv
      · exact (eqRel_mem_fv_of_ne hxy heq).2
    · rw [fv_and]
      exact Finset.inter_subset_left.trans (ih₁.2.trans Finset.subset_union_left)
  | or φ ψ ih₁ ih₂ =>
    simp only [gen₀_or, cogen₀_or]
    refine ⟨?_, fun y hy ↦ ?_⟩
    · rw [fv_or]
      exact Finset.inter_subset_left.trans (ih₁.1.trans Finset.subset_union_left)
    · obtain ⟨x, hx, hxy⟩ := mem_equivClosureSet.mp hy
      have hxfv : x ∈ (or φ ψ).fv := by
        rw [fv_or]
        exact Finset.union_subset_union ih₁.2 ih₂.2 hx
      by_cases heq : x = y
      · exact heq ▸ hxfv
      · exact (coeqRel_mem_fv_of_ne hxy heq).2
  | exists_ x _ ih =>
    simp only [gen₀_exists_, cogen₀_exists_, fv_exists_]
    exact ⟨Finset.erase_subset_erase x ih.1, Finset.erase_subset_erase x ih.2⟩

/-- Every variable in `gen₀(φ)` is a free variable of `φ`. -/
theorem gen₀_subset_fv (φ : Formula R δ X) : φ.gen₀ ⊆ φ.fv :=
  (gen₀_and_cogen₀_subset_fv φ).1

/-- Every variable in `cogen₀(φ)` is a free variable of `φ`. -/
theorem cogen₀_subset_fv (φ : Formula R δ X) : φ.cogen₀ ⊆ φ.fv :=
  (gen₀_and_cogen₀_subset_fv φ).2

private theorem cogen₀_pos_and_gen₀_neg (φ : Formula R δ X) :
    (φ.IsPositive → φ.cogen₀ = ∅) ∧ (φ.IsNegative → φ.gen₀ = ∅) := by
  induction φ with
  | verum => exact ⟨fun _ ↦ by simp, fun h ↦ by simp at h⟩
  | rel _ _ => exact ⟨fun _ ↦ by simp, fun h ↦ by simp at h⟩
  | eq _ _ => exact ⟨fun _ ↦ by simp, fun h ↦ by simp at h⟩
  | not φ ih =>
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [cogen₀_not]
      exact ih.2 (isNegative_iff_not_isPositive.mpr (isPositive_not_iff.mp h))
    · rw [gen₀_not]
      exact ih.1 (isNegative_not_iff.mp h)
  | and φ ψ ih₁ ih₂ =>
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases isPositive_and_iff.mp h with hφ | hψ
      · simp [ih₁.1 hφ]
      · simp [ih₂.1 hψ]
    · obtain ⟨hφ, hψ⟩ := isNegative_and_iff.mp h
      simp [ih₁.2 hφ, ih₂.2 hψ]
  | or φ ψ ih₁ ih₂ =>
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨hφ, hψ⟩ := isPositive_or_iff.mp h
      simp [ih₁.1 hφ, ih₂.1 hψ]
    · rcases isNegative_or_iff.mp h with hφ | hψ
      · simp [ih₁.2 hφ]
      · simp [ih₂.2 hψ]
  | exists_ x φ ih =>
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simp [ih.1 (isPositive_exists_iff.mp h)]
    · simp [ih.2 (isNegative_exists_iff.mp h)]

/-- For every positive formula `φ`, `cogen₀(φ)` is empty. -/
theorem cogen₀_eq_empty_of_isPositive {φ : Formula R δ X} (h : φ.IsPositive) :
    φ.cogen₀ = ∅ :=
  (cogen₀_pos_and_gen₀_neg φ).1 h

/-- For every negative formula `φ`, `gen₀(φ)` is empty. -/
theorem gen₀_eq_empty_of_isNegative {φ : Formula R δ X} (h : φ.IsNegative) :
    φ.gen₀ = ∅ :=
  (cogen₀_pos_and_gen₀_neg φ).2 h

end GenZero

end Formula

/-! ### Projection lemmas and active-domain containment (`text.tex:532-637`) -/

/-- Cartesian power `N^S` of a subset `N ⊆ M` indexed by a finite variable set `S`. -/
def tuplePow {X M : Type*} (S : Finset X) (N : Set M) : Set (S → M) :=
  {t | ∀ x : S, t x ∈ N}

@[simp] theorem mem_tuplePow {X M : Type*} {S : Finset X} {N : Set M} {t : S → M} :
    t ∈ tuplePow S N ↔ ∀ x : S, t x ∈ N := by rfl

@[simp] theorem tuplePow_empty {X M : Type*} (N : Set M) :
    tuplePow (∅ : Finset X) N = Set.univ :=
  Set.eq_univ_of_forall fun _ x ↦ (Finset.notMem_empty x.1 x.2).elim

/-- Monotonicity of `Database.valProj` with respect to valuation-set inclusion. -/
theorem valProj_mono {X M : Type*} (Y : Finset X) {V₁ V₂ : Set (Valuation X M)}
    (h : V₁ ⊆ V₂) : Database.valProj Y V₁ ⊆ Database.valProj Y V₂ := by
  intro t ht
  obtain ⟨v, hv, htv⟩ := Database.mem_valProj.mp ht
  exact Database.mem_valProj.mpr ⟨v, h hv, htv⟩

/-- Projection `Database.valProj` distributes over union of valuation sets. -/
theorem valProj_union {X M : Type*} (Y : Finset X) (V₁ V₂ : Set (Valuation X M)) :
    Database.valProj Y (V₁ ∪ V₂) = Database.valProj Y V₁ ∪ Database.valProj Y V₂ := by
  ext t
  simp only [Database.mem_valProj, Set.mem_union]
  constructor
  · rintro ⟨v, hv | hv, htv⟩
    · exact Or.inl ⟨v, hv, htv⟩
    · exact Or.inr ⟨v, hv, htv⟩
  · rintro (⟨v, hv, htv⟩ | ⟨v, hv, htv⟩)
    · exact ⟨v, Or.inl hv, htv⟩
    · exact ⟨v, Or.inr hv, htv⟩

private theorem imliEmbed_valProj_subset_iff {X M : Type*} {S : Finset X}
    {V : Set (Valuation X M)} {T : Set (S → M)} :
    imliEmbed (Database.valProj S V) ⊆ imliEmbed T ↔ Database.valProj S V ⊆ T := by
  constructor
  · intro h t ht
    obtain ⟨v, hv, rfl⟩ := Database.mem_valProj.mp ht
    exact mem_imliEmbed.mp (h (mem_imliEmbed.mpr (Database.mem_valProj.mpr ⟨v, hv, rfl⟩)))
  · intro h v hv
    exact mem_imliEmbed.mpr (h (mem_imliEmbed.mp hv))

private theorem valProj_subset_tuplePow_of_subset {X M : Type*} {Y' Y : Finset X}
    {V : Set (Valuation X M)} {N : Set M} (hY : Y' ⊆ Y)
    (h : Database.valProj Y V ⊆ tuplePow Y N) :
    Database.valProj Y' V ⊆ tuplePow Y' N := by
  intro t' ht' x
  obtain ⟨v, hv, rfl⟩ := Database.mem_valProj.mp ht'
  have hvY : tupleRestrictUniv (S := Y) v ∈ tuplePow Y N :=
    h (Database.mem_valProj.mpr ⟨v, hv, rfl⟩)
  simpa using hvY ⟨x.1, hY x.2⟩

/-- Embedding of the projection onto `X₁ ∪ X₂` of `V₁ ∩ V₂` is contained in the intersection
of the embeddings of the individual projections `π_{X₁}(V₁)` and `π_{X₂}(V₂)`. -/
theorem imliEmbed_valProj_inter_subset {X M : Type*} [DecidableEq X]
    (X₁ X₂ : Finset X) (V₁ V₂ : Set (Valuation X M)) :
    imliEmbed (Database.valProj (X₁ ∪ X₂) (V₁ ∩ V₂)) ⊆
      imliEmbed (Database.valProj X₁ V₁) ∩ imliEmbed (Database.valProj X₂ V₂) := by
  intro v hv
  obtain ⟨v', ⟨hv₁, hv₂⟩, hv'⟩ := Database.mem_valProj.mp (mem_imliEmbed.mp hv)
  refine ⟨mem_imliEmbed.mpr (Database.mem_valProj.mpr ⟨v', hv₁, ?_⟩),
    mem_imliEmbed.mpr (Database.mem_valProj.mpr ⟨v', hv₂, ?_⟩)⟩
  · ext ⟨x, hx⟩
    simpa using congrFun hv' ⟨x, Finset.mem_union_left _ hx⟩
  · ext ⟨x, hx⟩
    simpa using congrFun hv' ⟨x, Finset.mem_union_right _ hx⟩

/-- Embedding of `N^{X₁ ∪ X₂}` equals the intersection `ε(N^{X₁}) ∩ ε(N^{X₂})`. -/
theorem imliEmbed_tuplePow_union {X M : Type*} [DecidableEq X]
    (X₁ X₂ : Finset X) (N : Set M) :
    imliEmbed (tuplePow (X₁ ∪ X₂) N) =
      imliEmbed (tuplePow X₁ N) ∩ imliEmbed (tuplePow X₂ N) := by
  ext v
  simp only [mem_imliEmbed, mem_tuplePow, tupleRestrictUniv_apply, Set.mem_inter_iff]
  constructor
  · intro h
    exact ⟨fun ⟨x, hx⟩ ↦ h ⟨x, Finset.mem_union_left _ hx⟩,
      fun ⟨x, hx⟩ ↦ h ⟨x, Finset.mem_union_right _ hx⟩⟩
  · rintro ⟨h₁, h₂⟩ ⟨x, hx⟩
    rcases Finset.mem_union.mp hx with hx₁ | hx₂
    · exact h₁ ⟨x, hx₁⟩
    · exact h₂ ⟨x, hx₂⟩

/-- If `π_Y(‖φ‖_M) ⊆ N^Y`, then `π_{cl_{eq(φ)}(Y)}(‖φ‖_M) ⊆ N^{cl_{eq(φ)}(Y)}`. -/
theorem valProj_equivClosureSet_subset_tuplePow
    {R : Type*} {δ : R → ℕ} {X M : Type*} [Fintype X]
    {st : DBStructure R δ M} {φ : Formula R δ X} {Y : Finset X} {N : Set M}
    (h : Database.valProj Y (Formula.eval st φ) ⊆ tuplePow Y N) :
    Database.valProj (equivClosureSet φ.eqRel Y) (Formula.eval st φ) ⊆
      tuplePow (equivClosureSet φ.eqRel Y) N := by
  intro t ht ⟨x, hx⟩
  obtain ⟨v, hv, rfl⟩ := Database.mem_valProj.mp ht
  obtain ⟨y, hy, hyx⟩ := mem_equivClosureSet.mp hx
  have hvy : v y ∈ N := by
    simpa using h (Database.mem_valProj.mpr ⟨v, hv, rfl⟩) ⟨y, hy⟩
  have heq : v y = v x := mem_diagSet.mp (Formula.eval_subset_diagSet_of_eqRel hyx hv)
  simpa [heq] using hvy

/-- Dual containment for `coeq(φ)` on `(‖φ‖_M)ᶜ`: if `π_Y((‖φ‖_M)ᶜ) ⊆ N^Y`, then the
projection onto `cl_{coeq(φ)}(Y)` is contained in `N^{cl_{coeq(φ)}(Y)}`. -/
theorem valProj_equivClosureSet_compl_subset_tuplePow
    {R : Type*} {δ : R → ℕ} {X M : Type*} [Fintype X]
    {st : DBStructure R δ M} {φ : Formula R δ X} {Y : Finset X} {N : Set M}
    (h : Database.valProj Y (Formula.eval st φ)ᶜ ⊆ tuplePow Y N) :
    Database.valProj (equivClosureSet φ.coeqRel Y) (Formula.eval st φ)ᶜ ⊆
      tuplePow (equivClosureSet φ.coeqRel Y) N := by
  have h' : Database.valProj Y (Formula.eval st (Formula.not φ)) ⊆ tuplePow Y N := by
    rwa [Formula.eval_not]
  have hcl := valProj_equivClosureSet_subset_tuplePow h'
  rwa [Formula.eqRel_not, Formula.eval_not] at hcl

/-- Projection onto `Y` absorbs cylindrification `C_x` whenever `x ∉ Y`. -/
theorem valProj_cylOp_of_notMem {X M : Type*} {x : X} {Y : Finset X} (hx : x ∉ Y)
    (V : Set (Valuation X M)) :
    Database.valProj Y (cylOp x V) = Database.valProj Y V := by
  refine Set.Subset.antisymm ?_ (valProj_mono Y (subset_cylOp x V))
  intro t ht
  obtain ⟨v, hv, rfl⟩ := Database.mem_valProj.mp ht
  obtain ⟨u, hu, huv⟩ := mem_cylOp.mp hv
  refine Database.mem_valProj.mpr ⟨u, hu, ?_⟩
  ext ⟨y, hy⟩
  simpa using huv y fun hyx ↦ hx (hyx ▸ hy)

/-- Projection onto `Y` of `(C_x(V))ᶜ` is contained in `π_Y(Vᶜ)`. -/
theorem valProj_compl_cylOp_subset {X M : Type*} (x : X) (Y : Finset X)
    (V : Set (Valuation X M)) :
    Database.valProj Y (cylOp x V)ᶜ ⊆ Database.valProj Y Vᶜ :=
  valProj_mono Y (compl_cylOp_subset x V)

/-- Projection onto `Y` absorbs block cylindrification `C_S` whenever `Disjoint S Y`. -/
theorem valProj_cylOpSet_of_disjoint {X M : Type*} [LinearOrder X]
    {S Y : Finset X} (hSY : Disjoint S Y) (V : Set (Valuation X M)) :
    Database.valProj Y (cylOpSet S V) = Database.valProj Y V := by
  refine Set.Subset.antisymm ?_ (valProj_mono Y (subset_cylOpSet S V))
  intro t ht
  obtain ⟨v, hv, rfl⟩ := Database.mem_valProj.mp ht
  obtain ⟨u, hu, huv⟩ := mem_cylOpSet_iff.mp hv
  refine Database.mem_valProj.mpr ⟨u, hu, ?_⟩
  ext ⟨y, hy⟩
  simpa using agreeOutsideSet_iff.mp huv y (Finset.disjoint_right.mp hSY hy)

/-- Projection onto `Y` of `(C_S(V))ᶜ` is contained in `π_Y(Vᶜ)`. -/
theorem valProj_compl_cylOpSet_subset {X M : Type*} [LinearOrder X]
    (S Y : Finset X) (V : Set (Valuation X M)) :
    Database.valProj Y (cylOpSet S V)ᶜ ⊆ Database.valProj Y Vᶜ :=
  valProj_mono Y (Set.compl_subset_compl.mpr (subset_cylOpSet S V))

namespace Formula

section ActiveDomain

variable {R : Type*} {δ : R → ℕ} {X U : Type*}

private theorem valProj_gen₀_and_cogen₀_subset_activeDomain
    [Fintype R] [Fintype X] [DecidableEq X]
    (db : Database R δ U) (φ : Formula R δ X) :
    Database.valProj φ.gen₀ (eval db.toStructure φ) ⊆
        tuplePow φ.gen₀ {m : db.dom | m.1 ∈ db.activeDomain} ∧
      Database.valProj φ.cogen₀ (eval db.toStructure φ)ᶜ ⊆
        tuplePow φ.cogen₀ {m : db.dom | m.1 ∈ db.activeDomain} := by
  set A : Set db.dom := {m : db.dom | m.1 ∈ db.activeDomain}
  induction φ with
  | verum =>
    rw [gen₀_verum, cogen₀_verum, tuplePow_empty]
    exact ⟨Set.subset_univ _, Set.subset_univ _⟩
  | rel r args =>
    refine ⟨?_, ?_⟩
    · intro t ht ⟨x, hx⟩
      obtain ⟨v, hv, rfl⟩ := Database.mem_valProj.mp ht
      have hmem : x ∈ Finset.univ.image args := by rwa [← gen₀_rel]
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
      have hv_interp : (fun j ↦ (v (args j)).1) ∈ db.interp r := by
        simpa [eval_rel] using hv
      simp only [tupleRestrictUniv_apply]
      exact (Database.mem_activeDomain_iff db).mpr ⟨r, fun j ↦ (v (args j)).1, hv_interp, i, rfl⟩
    · rw [cogen₀_rel, tuplePow_empty]
      exact Set.subset_univ _
  | eq x₁ x₂ =>
    rw [gen₀_eq, cogen₀_eq, tuplePow_empty]
    exact ⟨Set.subset_univ _, Set.subset_univ _⟩
  | not φ ih =>
    rw [gen₀_not, cogen₀_not, eval_not, compl_compl]
    exact ⟨ih.2, ih.1⟩
  | and φ ψ ih₁ ih₂ =>
    refine ⟨?_, ?_⟩
    · have hunion : Database.valProj (φ.gen₀ ∪ ψ.gen₀) (eval db.toStructure (and φ ψ)) ⊆
          tuplePow (φ.gen₀ ∪ ψ.gen₀) A := by
        rw [← imliEmbed_valProj_subset_iff, eval_and, imliEmbed_tuplePow_union]
        exact (imliEmbed_valProj_inter_subset φ.gen₀ ψ.gen₀ _ _).trans
          (Set.inter_subset_inter
            (imliEmbed_valProj_subset_iff.mpr ih₁.1)
            (imliEmbed_valProj_subset_iff.mpr ih₂.1))
      rw [gen₀_and]
      exact valProj_equivClosureSet_subset_tuplePow hunion
    · rw [cogen₀_and, eval_and, Set.compl_inter, valProj_union]
      exact Set.union_subset
        (valProj_subset_tuplePow_of_subset Finset.inter_subset_left ih₁.2)
        (valProj_subset_tuplePow_of_subset Finset.inter_subset_right ih₂.2)
  | or φ ψ ih₁ ih₂ =>
    refine ⟨?_, ?_⟩
    · rw [gen₀_or, eval_or, valProj_union]
      exact Set.union_subset
        (valProj_subset_tuplePow_of_subset Finset.inter_subset_left ih₁.1)
        (valProj_subset_tuplePow_of_subset Finset.inter_subset_right ih₂.1)
    · have hunion : Database.valProj (φ.cogen₀ ∪ ψ.cogen₀) (eval db.toStructure (or φ ψ))ᶜ ⊆
          tuplePow (φ.cogen₀ ∪ ψ.cogen₀) A := by
        rw [← imliEmbed_valProj_subset_iff, eval_or, Set.compl_union, imliEmbed_tuplePow_union]
        exact (imliEmbed_valProj_inter_subset φ.cogen₀ ψ.cogen₀ _ _).trans
          (Set.inter_subset_inter
            (imliEmbed_valProj_subset_iff.mpr ih₁.2)
            (imliEmbed_valProj_subset_iff.mpr ih₂.2))
      rw [cogen₀_or]
      exact valProj_equivClosureSet_compl_subset_tuplePow hunion
  | exists_ x φ ih =>
    refine ⟨?_, ?_⟩
    · rw [gen₀_exists_, eval_exists_, valProj_cylOp_of_notMem (Finset.notMem_erase x φ.gen₀)]
      exact valProj_subset_tuplePow_of_subset (Finset.erase_subset x φ.gen₀) ih.1
    · rw [cogen₀_exists_, eval_exists_]
      exact (valProj_compl_cylOp_subset x (φ.cogen₀.erase x) _).trans
        (valProj_subset_tuplePow_of_subset (Finset.erase_subset x φ.cogen₀) ih.2)

/-- For every database `M` and formula `φ`, the projection `π_{gen₀(φ)}(‖φ‖_M)` takes values
entirely in the active domain `A(M)`. -/
theorem valProj_gen₀_subset_activeDomain
    [Fintype R] [Fintype X] [DecidableEq X]
    (db : Database R δ U) (φ : Formula R δ X) :
    Database.valProj φ.gen₀ (eval db.toStructure φ) ⊆
      tuplePow φ.gen₀ {m : db.dom | m.1 ∈ db.activeDomain} :=
  (valProj_gen₀_and_cogen₀_subset_activeDomain db φ).1

/-- For every database `M` and formula `φ`, the projection `π_{cogen₀(φ)}((‖φ‖_M)ᶜ)` takes
values entirely in the active domain `A(M)`. -/
theorem valProj_cogen₀_compl_subset_activeDomain
    [Fintype R] [Fintype X] [DecidableEq X]
    (db : Database R δ U) (φ : Formula R δ X) :
    Database.valProj φ.cogen₀ (eval db.toStructure φ)ᶜ ⊆
      tuplePow φ.cogen₀ {m : db.dom | m.1 ∈ db.activeDomain} :=
  (valProj_gen₀_and_cogen₀_subset_activeDomain db φ).2

/-- Ambient-universe active-domain containment of `π_{gen₀(φ)}(‖φ‖_M)` lifted via `db.liftRel`. -/
theorem liftRel_valProj_gen₀_subset_activeDomain
    [Fintype R] [Fintype X] [DecidableEq X]
    (db : Database R δ U) (φ : Formula R δ X) :
    db.liftRel (Database.valProj φ.gen₀ (eval db.toStructure φ)) ⊆
      tuplePow φ.gen₀ (db.activeDomain : Set U) := by
  intro t ht x
  obtain ⟨t₀, ht₀, rfl⟩ := (Database.mem_liftRel db).mp ht
  exact valProj_gen₀_subset_activeDomain db φ ht₀ x

/-- Ambient-universe active-domain containment of `π_{cogen₀(φ)}((‖φ‖_M)ᶜ)` via `db.liftRel`. -/
theorem liftRel_valProj_cogen₀_compl_subset_activeDomain
    [Fintype R] [Fintype X] [DecidableEq X]
    (db : Database R δ U) (φ : Formula R δ X) :
    db.liftRel (Database.valProj φ.cogen₀ (eval db.toStructure φ)ᶜ) ⊆
      tuplePow φ.cogen₀ (db.activeDomain : Set U) := by
  intro t ht x
  obtain ⟨t₀, ht₀, rfl⟩ := (Database.mem_liftRel db).mp ht
  exact valProj_cogen₀_compl_subset_activeDomain db φ ht₀ x

end ActiveDomain

/-! ### Quantifier safety and Gelder–Topor allowed formulas (`text.tex:639-641`) -/

section Allowed

variable {R : Type*} {δ : R → ℕ} {X U : Type*} [Fintype X] [DecidableEq X]

/-- Every existentially quantified subformula `(∃x)ψ` of `φ` satisfies `x ∈ gen₀(ψ)`. -/
def IsQuantifierSafe : Formula R δ X → Prop
  | verum => True
  | rel _ _ => True
  | eq _ _ => True
  | not φ => φ.IsQuantifierSafe
  | and φ ψ => φ.IsQuantifierSafe ∧ ψ.IsQuantifierSafe
  | or φ ψ => φ.IsQuantifierSafe ∧ ψ.IsQuantifierSafe
  | exists_ x φ => x ∈ φ.gen₀ ∧ φ.IsQuantifierSafe

@[simp] theorem isQuantifierSafe_verum : (verum : Formula R δ X).IsQuantifierSafe := by trivial

@[simp] theorem isQuantifierSafe_rel (r : R) (args : Fin (δ r) → X) :
    (rel r args).IsQuantifierSafe := by trivial

@[simp] theorem isQuantifierSafe_eq (x₁ x₂ : X) :
    (eq (R := R) (δ := δ) x₁ x₂).IsQuantifierSafe := by trivial

@[simp] theorem isQuantifierSafe_not_iff {φ : Formula R δ X} :
    (not φ).IsQuantifierSafe ↔ φ.IsQuantifierSafe := by rfl

@[simp] theorem isQuantifierSafe_and_iff {φ ψ : Formula R δ X} :
    (and φ ψ).IsQuantifierSafe ↔ φ.IsQuantifierSafe ∧ ψ.IsQuantifierSafe := by rfl

@[simp] theorem isQuantifierSafe_or_iff {φ ψ : Formula R δ X} :
    (or φ ψ).IsQuantifierSafe ↔ φ.IsQuantifierSafe ∧ ψ.IsQuantifierSafe := by rfl

@[simp] theorem isQuantifierSafe_exists_iff {x : X} {φ : Formula R δ X} :
    (exists_ x φ).IsQuantifierSafe ↔ x ∈ φ.gen₀ ∧ φ.IsQuantifierSafe := by rfl

/-- Any formula with non-empty `gen₀` is positive. -/
theorem isPositive_of_mem_gen₀ {x : X} {φ : Formula R δ X} (hx : x ∈ φ.gen₀) :
    φ.IsPositive := by
  rcases isPositive_or_isNegative φ with hpos | hneg
  · exact hpos
  · rw [gen₀_eq_empty_of_isNegative hneg] at hx
    exact (Finset.notMem_empty x hx).elim

/-- If `(∃x)φ` is quantifier-safe, then `φ` is positive (since `x ∈ gen₀(φ)` precludes `φ`
being negative). -/
theorem not_isNegative_of_exists_quantifierSafe {x : X} {φ : Formula R δ X}
    (h : (exists_ x φ).IsQuantifierSafe) : φ.IsPositive :=
  isPositive_of_mem_gen₀ h.1

/-- Gelder–Topor allowed formulas: `FV(φ) = gen₀(φ)` and every existential subformula `(∃x)ψ`
satisfies `x ∈ gen₀(ψ)`. -/
def IsAllowed (φ : Formula R δ X) : Prop :=
  φ.fv = φ.gen₀ ∧ φ.IsQuantifierSafe

@[simp] theorem isAllowed_iff {φ : Formula R δ X} :
    φ.IsAllowed ↔ φ.fv = φ.gen₀ ∧ φ.IsQuantifierSafe := by rfl

/-- Since `gen₀(φ) ⊆ FV(φ)` always holds, `φ` is allowed if and only if `FV(φ) ⊆ gen₀(φ)` and
`φ` is quantifier-safe. -/
theorem isAllowed_iff_fv_subset_gen₀ {φ : Formula R δ X} :
    φ.IsAllowed ↔ φ.fv ⊆ φ.gen₀ ∧ φ.IsQuantifierSafe := by
  rw [isAllowed_iff, Finset.Subset.antisymm_iff, and_iff_left (gen₀_subset_fv φ)]

/-- The tautology `1` is an allowed formula. -/
theorem isAllowed_verum : (verum : Formula R δ X).IsAllowed := by
  simp

/-- Every relational atom `r(x₁, …, xₙ)` is an allowed formula. -/
theorem isAllowed_rel (r : R) (args : Fin (δ r) → X) : (rel r args).IsAllowed := by
  simp

/-- For any allowed formula `φ`, `π_{FV(φ)}(‖φ‖_M)` takes values in the active domain `A(M)`. -/
theorem valProj_fv_subset_activeDomain_of_isAllowed [Fintype R]
    (db : Database R δ U) {φ : Formula R δ X} (hφ : φ.IsAllowed) :
    Database.valProj φ.fv (eval db.toStructure φ) ⊆
      tuplePow φ.fv {m : db.dom | m.1 ∈ db.activeDomain} := by
  rw [hφ.1]
  exact valProj_gen₀_subset_activeDomain db φ

/-- Ambient-universe active-domain containment of `π_{FV(φ)}(‖φ‖_M)` for allowed formulas. -/
theorem liftRel_valProj_fv_subset_activeDomain_of_isAllowed [Fintype R]
    (db : Database R δ U) {φ : Formula R δ X} (hφ : φ.IsAllowed) :
    db.liftRel (Database.valProj φ.fv (eval db.toStructure φ)) ⊆
      tuplePow φ.fv (db.activeDomain : Set U) := by
  rw [hφ.1]
  exact liftRel_valProj_gen₀_subset_activeDomain db φ

end Allowed

end Formula

end Papers.arxiv_2603_15099
