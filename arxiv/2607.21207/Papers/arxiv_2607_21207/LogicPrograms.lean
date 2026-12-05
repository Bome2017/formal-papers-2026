module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangyu Guo, Ajay Bansal, "CaVE: A
   Constraint Storage Approach to Handling Integrity Constraints", arXiv:2607.21207,
   https://arxiv.org/abs/2607.21207, DOI: https://doi.org/10.4204/EPTCS.450.32. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Image
public import Mathlib.Order.FixedPoints
import Mathlib.Data.Set.Lattice.Order

/-!
# Logic Programs, Stable Model Semantics, and Integrity Constraints

Formalization of Section 1 (the Alice–Bob travel planning example) and Section 2 (Preliminaries,
Definitions 2.1–2.6) of Xiangyu Guo and Ajay Bansal, *"CaVE: A Constraint Storage Approach to
Handling Integrity Constraints"* (`arXiv:2607.21207`, `main.tex`).

## Main definitions

- `DefiniteClause` (`def:definite-program-clause`, `main.tex:128–133`): definite program clauses
  `A ← B₁, …, Bₙ`.
- `DefiniteProgram` (`def:definite-program`, `main.tex:136–139`): finite sets of definite clauses,
  with monotone immediate consequence operator `immediateConsequence` and Tarski least Herbrand
  model `leastModel`.
- `NormalClause` (`def:normal-program-clause`, `main.tex:142–146`) and `NormalProgram`
  (`def:normal-program`, `main.tex:148–151`): normal logic programs with Gelfond–Lifschitz reduct
  `reduct` and stable model semantics `IsStableModel`.
- `IntegrityConstraint` (`def:constraint-rule`, `main.tex:154–159`): headless clauses
  `⊥ ← B₁, …, Bₙ, not Bₙ₊₁, …, not Bₘ` with `Violated`, `Satisfied`, and
  `IsConstrainedStableModel`.
- `IntegrityConstraint.toAlternateClause` and `withAlternateConstraints`
  (`def:alter-constraint-rule`, `main.tex:169–173`): the `fail ← body, not fail` translation.

## Main results

- `isStableModel_of_isConstrainedStableModel`: integrity constraints only eliminate stable models.
- `isStableModel_withAlternateConstraints_iff`: exact equivalence between headless integrity
  constraints (Definition 2.5) and alternate `fail`-loop clauses (Definition 2.6) whenever `fail`
  is not the head of any clause in the base program.
- `isStableModel_withFreshFail_iff`: unconditional equivalence on `Option α` with `none` as fresh
  `fail`.
- `alternateConstraints_fail_not_fresh_counterexample`: sharpness witness showing the freshness
  hypothesis on `fail` is necessary.
- `travelProgram_isStableModel_iff` and `travelProgram_with_constraint_isStableModel_iff`:
  verification of the Section 1 Alice–Bob example (`main.tex:63–85`).
-/

public section

namespace Papers.arxiv_2607_21207

universe u

/-! ### Definite programs (Definitions 2.1 and 2.2) -/

/-- A definite program clause `head ← B₁, …, Bₙ` over atom type `α`
(Definition 2.1, `def:definite-program-clause`, `main.tex:128–133`). -/
@[ext]
structure DefiniteClause (α : Type u) where
  /-- The consequent atom `A`. -/
  head : α
  /-- The conjunction of body atoms `B₁, …, Bₙ`. -/
  body : List α
  deriving DecidableEq

/-- A definite program is a finite set of definite program clauses
(Definition 2.2, `def:definite-program`, `main.tex:136–139`). -/
abbrev DefiniteProgram (α : Type u) : Type u := Finset (DefiniteClause α)

/-- A set of atoms `I` is a Herbrand model of a set of definite clauses `P` if every clause whose
body holds in `I` has its head in `I`. -/
def IsDefiniteModel {α : Type u} (P : Set (DefiniteClause α)) (I : Set α) : Prop :=
  ∀ c ∈ P, (∀ b ∈ c.body, b ∈ I) → c.head ∈ I

/-- Characterization of `IsDefiniteModel`. -/
theorem isDefiniteModel_iff {α : Type u} {P : Set (DefiniteClause α)} {I : Set α} :
    IsDefiniteModel P I ↔ ∀ c ∈ P, (∀ b ∈ c.body, b ∈ I) → c.head ∈ I :=
  Iff.rfl

/-- The van Emden–Kowalski immediate consequence operator `T_P` on Herbrand interpretations for a
set of definite clauses `P`. -/
def immediateConsequence {α : Type u} (P : Set (DefiniteClause α)) : Set α →o Set α where
  toFun I := {a | ∃ c ∈ P, c.head = a ∧ ∀ b ∈ c.body, b ∈ I}
  monotone' _ _ hIJ _ := by
    rintro ⟨c, hc, hhead, hbody⟩
    exact ⟨c, hc, hhead, fun b hb ↦ hIJ (hbody b hb)⟩

/-- Membership in `immediateConsequence P I`. -/
theorem mem_immediateConsequence_iff {α : Type u} {P : Set (DefiniteClause α)}
    {I : Set α} {a : α} :
    a ∈ immediateConsequence P I ↔ ∃ c ∈ P, c.head = a ∧ ∀ b ∈ c.body, b ∈ I :=
  Iff.rfl

/-- `I` is a Herbrand model of `P` iff `T_P(I) ⊆ I`. -/
theorem isDefiniteModel_iff_immediateConsequence_le {α : Type u}
    {P : Set (DefiniteClause α)} {I : Set α} :
    IsDefiniteModel P I ↔ immediateConsequence P I ≤ I := by
  constructor
  · rintro h a ⟨c, hc, rfl, hbody⟩
    exact h c hc hbody
  · intro h c hc hbody
    exact h ⟨c, hc, rfl, hbody⟩

/-- Monotonicity of `immediateConsequence` with respect to clause inclusion. -/
theorem immediateConsequence_mono_clauses {α : Type u}
    {P Q : Set (DefiniteClause α)} (hPQ : P ⊆ Q) (I : Set α) :
    immediateConsequence P I ⊆ immediateConsequence Q I := by
  rintro a ⟨c, hc, rfl, hbody⟩
  exact ⟨c, hPQ hc, rfl, hbody⟩

/-- The least Herbrand model of a set of definite clauses `P`, defined via Tarski's least fixed
point `OrderHom.lfp` of `immediateConsequence P`. -/
def leastModel {α : Type u} (P : Set (DefiniteClause α)) : Set α :=
  OrderHom.lfp (immediateConsequence P)

/-- `leastModel P` is a fixed point of `immediateConsequence P`. -/
theorem immediateConsequence_leastModel {α : Type u} (P : Set (DefiniteClause α)) :
    immediateConsequence P (leastModel P) = leastModel P :=
  OrderHom.map_lfp (immediateConsequence P)

/-- `leastModel P` is a Herbrand model of `P`. -/
theorem leastModel_isDefiniteModel {α : Type u} (P : Set (DefiniteClause α)) :
    IsDefiniteModel P (leastModel P) := by
  rw [isDefiniteModel_iff_immediateConsequence_le, immediateConsequence_leastModel]

/-- `leastModel P` is contained in every Herbrand model of `P`. -/
theorem leastModel_le_of_isDefiniteModel {α : Type u} {P : Set (DefiniteClause α)}
    {I : Set α} (hI : IsDefiniteModel P I) :
    leastModel P ⊆ I :=
  OrderHom.lfp_le (immediateConsequence P)
    (isDefiniteModel_iff_immediateConsequence_le.mp hI)

/-- Monotonicity of `leastModel` with respect to clause inclusion. -/
theorem leastModel_mono {α : Type u} {P Q : Set (DefiniteClause α)} (hPQ : P ⊆ Q) :
    leastModel P ⊆ leastModel Q := by
  apply leastModel_le_of_isDefiniteModel
  intro c hc hbody
  exact leastModel_isDefiniteModel Q c (hPQ hc) hbody

/-- Every atom in `leastModel P` is the head of some clause in `P`. -/
theorem exists_clause_head_of_mem_leastModel {α : Type u} {P : Set (DefiniteClause α)}
    {a : α} (ha : a ∈ leastModel P) :
    ∃ c ∈ P, c.head = a := by
  rw [← immediateConsequence_leastModel P] at ha
  rcases ha with ⟨c, hc, rfl, _⟩
  exact ⟨c, hc, rfl⟩

/-- `leastModel P` for a finite definite program `P : DefiniteProgram α`. -/
def DefiniteProgram.leastModel {α : Type u} (P : DefiniteProgram α) : Set α :=
  Papers.arxiv_2607_21207.leastModel (P : Set (DefiniteClause α))

/-! ### Normal programs and stable model semantics (Definitions 2.3 and 2.4) -/

/-- A normal program clause `head ← B₁, …, Bₙ, not Bₙ₊₁, …, not Bₘ`
(Definition 2.3, `def:normal-program-clause`, `main.tex:142–146`). -/
@[ext]
structure NormalClause (α : Type u) where
  /-- The head atom `A`. -/
  head : α
  /-- Positive body atoms `B₁, …, Bₙ`. -/
  posBody : List α
  /-- Negated body atoms `Bₙ₊₁, …, Bₘ`. -/
  negBody : List α
  deriving DecidableEq

/-- Embed a definite program clause into a normal program clause with empty negative body. -/
def DefiniteClause.toNormal {α : Type u} (c : DefiniteClause α) : NormalClause α where
  head := c.head
  posBody := c.body
  negBody := []

/-- Drop the negative body of a normal clause to obtain its positive definite part. -/
def NormalClause.toDefinite {α : Type u} (c : NormalClause α) : DefiniteClause α where
  head := c.head
  body := c.posBody

/-- The head of `c.toDefinite` is `c.head`. -/
@[simp]
theorem NormalClause.toDefinite_head {α : Type u} (c : NormalClause α) :
    c.toDefinite.head = c.head := by rfl

/-- The body of `c.toDefinite` is `c.posBody`. -/
@[simp]
theorem NormalClause.toDefinite_body {α : Type u} (c : NormalClause α) :
    c.toDefinite.body = c.posBody := by rfl

/-- A normal program is a finite set of normal program clauses
(Definition 2.4, `def:normal-program`, `main.tex:148–151`). -/
abbrev NormalProgram (α : Type u) : Type u := Finset (NormalClause α)

/-- The Gelfond–Lifschitz reduct `P^M` of a normal program `P` relative to a candidate Herbrand
interpretation `M : Set α` (Gelfond & Lifschitz 1988, cited at `main.tex:60`). -/
def reduct {α : Type u} (P : NormalProgram α) (M : Set α) : Set (DefiniteClause α) :=
  {d | ∃ c ∈ P, (∀ b ∈ c.negBody, b ∉ M) ∧ d = c.toDefinite}

/-- Membership in the Gelfond–Lifschitz reduct `reduct P M`. -/
theorem mem_reduct_iff {α : Type u} {P : NormalProgram α} {M : Set α}
    {d : DefiniteClause α} :
    d ∈ reduct P M ↔ ∃ c ∈ P, (∀ b ∈ c.negBody, b ∉ M) ∧ d = c.toDefinite :=
  Iff.rfl

/-- `M` is a stable model (answer set) of a normal program `P` iff `M = leastModel (reduct P M)`
(Gelfond & Lifschitz 1988, `main.tex:60`). -/
def IsStableModel {α : Type u} (P : NormalProgram α) (M : Set α) : Prop :=
  M = leastModel (reduct P M)

/-- Characterization of `IsStableModel` as `M = leastModel (reduct P M)`. -/
theorem isStableModel_iff {α : Type u} {P : NormalProgram α} {M : Set α} :
    IsStableModel P M ↔ M = leastModel (reduct P M) :=
  Iff.rfl

/-- Membership in `leastModel (reduct P M)` via a firing normal clause in `P`. -/
theorem mem_leastModel_of_reduct {α : Type u} {P : NormalProgram α} {M : Set α}
    {c : NormalClause α} (hc : c ∈ P) (hneg : ∀ b ∈ c.negBody, b ∉ M)
    (hpos : ∀ b ∈ c.posBody, b ∈ leastModel (reduct P M)) :
    c.head ∈ leastModel (reduct P M) :=
  leastModel_isDefiniteModel (reduct P M) c.toDefinite ⟨c, hc, hneg, rfl⟩ hpos

/-- Characterization of `IsDefiniteModel (reduct P M) I` directly in terms of clauses of `P`. -/
theorem isDefiniteModel_reduct_iff {α : Type u} {P : NormalProgram α} {M I : Set α} :
    IsDefiniteModel (reduct P M) I ↔
      ∀ c ∈ P, (∀ b ∈ c.negBody, b ∉ M) → (∀ b ∈ c.posBody, b ∈ I) → c.head ∈ I := by
  constructor
  · intro h c hc hneg hpos
    exact h c.toDefinite ⟨c, hc, hneg, rfl⟩ hpos
  · rintro h d ⟨c, hc, hneg, rfl⟩ hpos
    exact h c hc hneg hpos

/-- `M` is a stable model of `P` whenever `M` is a model of `reduct P M` and every element of `M`
belongs to `leastModel (reduct P M)`. -/
theorem isStableModel_of_subset_leastModel_and_isDefiniteModel {α : Type u}
    {P : NormalProgram α} {M : Set α}
    (hsub : M ⊆ leastModel (reduct P M)) (hmod : IsDefiniteModel (reduct P M) M) :
    IsStableModel P M :=
  Set.Subset.antisymm hsub (leastModel_le_of_isDefiniteModel hmod)

/-- Every stable model of `P` satisfies every clause in `P`. -/
theorem IsStableModel.satisfies_clause {α : Type u} {P : NormalProgram α} {M : Set α}
    (hM : IsStableModel P M) {c : NormalClause α} (hc : c ∈ P)
    (hpos : ∀ b ∈ c.posBody, b ∈ M) (hneg : ∀ b ∈ c.negBody, b ∉ M) :
    c.head ∈ M := by
  have hd : c.toDefinite ∈ reduct P M := ⟨c, hc, hneg, rfl⟩
  have hEq : M = leastModel (reduct P M) := hM
  rw [hEq]
  exact leastModel_isDefiniteModel (reduct P M) c.toDefinite hd
    (fun b hb ↦ hEq ▸ hpos b hb)

/-- Every atom in a stable model `M` of `P` is supported by a firing clause in `P`. -/
theorem IsStableModel.exists_support {α : Type u} {P : NormalProgram α} {M : Set α}
    (hM : IsStableModel P M) {a : α} (ha : a ∈ M) :
    ∃ c ∈ P, c.head = a ∧ (∀ b ∈ c.posBody, b ∈ M) ∧ (∀ b ∈ c.negBody, b ∉ M) := by
  have h1 : a ∈ immediateConsequence (reduct P M) M := by
    have ha' : a ∈ leastModel (reduct P M) := by rwa [← hM]
    rw [← immediateConsequence_leastModel (reduct P M), ← hM] at ha'
    exact ha'
  rcases h1 with ⟨d, ⟨c, hc, hneg, rfl⟩, hhead, hpos⟩
  exact ⟨c, hc, hhead, hpos, hneg⟩

/-- If no clause in `P` has head `a`, then `a` cannot belong to any stable model of `P`. -/
theorem IsStableModel.not_mem_of_forall_head_ne {α : Type u} {P : NormalProgram α}
    {M : Set α} (hM : IsStableModel P M) {a : α} (hhead : ∀ c ∈ P, c.head ≠ a) :
    a ∉ M := by
  intro ha
  rcases hM.exists_support ha with ⟨c, hc, rfl, _, _⟩
  exact hhead c hc rfl

/-- Monotonicity of the reduct with respect to the normal program. -/
theorem reduct_mono {α : Type u} {P Q : NormalProgram α} (hPQ : P ⊆ Q) (M : Set α) :
    reduct P M ⊆ reduct Q M := by
  rintro d ⟨c, hc, hneg, rfl⟩
  exact ⟨c, hPQ hc, hneg, rfl⟩

/-- Every definite program (viewed as a normal program) has `P.leastModel` as its unique stable
model. -/
theorem isStableModel_of_definite {α : Type u} [DecidableEq α] (P : DefiniteProgram α)
    (M : Set α) :
    IsStableModel (P.image DefiniteClause.toNormal) M ↔ M = P.leastModel := by
  have hred : reduct (P.image DefiniteClause.toNormal) M = (P : Set (DefiniteClause α)) := by
    ext d
    simp only [mem_reduct_iff, Finset.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨c, ⟨d', hd', rfl⟩, _, rfl⟩
      exact hd'
    · intro hd
      exact ⟨d.toNormal, ⟨d, hd, rfl⟩, by simp [DefiniteClause.toNormal], rfl⟩
  rw [isStableModel_iff, hred, DefiniteProgram.leastModel]

/-! ### Integrity constraints and alternate `fail`-loop representation (Definitions 2.5 and 2.6) -/

/-- A headless integrity constraint `⊥ ← B₁, …, Bₙ, not Bₙ₊₁, …, not Bₘ`
(Definition 2.5, `def:constraint-rule`, `main.tex:154–159`). -/
@[ext]
structure IntegrityConstraint (α : Type u) where
  /-- Positive body atoms `B₁, …, Bₙ`. -/
  posBody : List α
  /-- Negated body atoms `Bₙ₊₁, …, Bₘ`. -/
  negBody : List α
  deriving DecidableEq

/-- An integrity constraint is violated by `M` iff all positive body literals hold in `M` and all
negative body literals do not hold in `M` (`main.tex:162–166`). -/
def IntegrityConstraint.Violated {α : Type u} (c : IntegrityConstraint α) (M : Set α) : Prop :=
  (∀ b ∈ c.posBody, b ∈ M) ∧ (∀ b ∈ c.negBody, b ∉ M)

/-- Semantic characterization of `IntegrityConstraint.Violated`. -/
theorem IntegrityConstraint.violated_iff {α : Type u} (c : IntegrityConstraint α) (M : Set α) :
    c.Violated M ↔ (∀ b ∈ c.posBody, b ∈ M) ∧ (∀ b ∈ c.negBody, b ∉ M) :=
  Iff.rfl

/-- An integrity constraint is satisfied by `M` iff it is not violated by `M`
(`main.tex:167–168`). -/
def IntegrityConstraint.Satisfied {α : Type u} (c : IntegrityConstraint α) (M : Set α) : Prop :=
  ¬ c.Violated M

/-- `IntegrityConstraint.Satisfied` is the negation of `IntegrityConstraint.Violated`. -/
theorem IntegrityConstraint.satisfied_iff_not_violated {α : Type u} (c : IntegrityConstraint α)
    (M : Set α) :
    c.Satisfied M ↔ ¬ c.Violated M :=
  Iff.rfl

/-- Characterization of `IntegrityConstraint.Satisfied` (`main.tex:167–168`): some body literal is
false in `M`. -/
theorem IntegrityConstraint.satisfied_iff {α : Type u} (c : IntegrityConstraint α)
    (M : Set α) :
    c.Satisfied M ↔ (∃ b ∈ c.posBody, b ∉ M) ∨ (∃ b ∈ c.negBody, b ∈ M) := by
  unfold Satisfied Violated
  classical
  simp only [not_and_or, not_forall, Classical.not_not, exists_prop]

/-- `M` is a stable model of a normal program `P` subject to a finite set of integrity constraints
`C` iff `M` is a stable model of `P` that satisfies every constraint in `C`. -/
def IsConstrainedStableModel {α : Type u} (P : NormalProgram α)
    (C : Finset (IntegrityConstraint α)) (M : Set α) : Prop :=
  IsStableModel P M ∧ ∀ c ∈ C, c.Satisfied M

/-- Characterization of `IsConstrainedStableModel`. -/
theorem isConstrainedStableModel_iff {α : Type u} {P : NormalProgram α}
    {C : Finset (IntegrityConstraint α)} {M : Set α} :
    IsConstrainedStableModel P C M ↔ IsStableModel P M ∧ ∀ c ∈ C, c.Satisfied M :=
  Iff.rfl

/-- Integrity constraints only eliminate stable models (`main.tex:370`). -/
theorem isStableModel_of_isConstrainedStableModel {α : Type u} {P : NormalProgram α}
    {C : Finset (IntegrityConstraint α)} {M : Set α}
    (hM : IsConstrainedStableModel P C M) :
    IsStableModel P M :=
  hM.1

/-- Adding further integrity constraints shrinks the set of constrained stable models. -/
theorem isConstrainedStableModel_anti {α : Type u} {P : NormalProgram α}
    {C₁ C₂ : Finset (IntegrityConstraint α)} (hC : C₁ ⊆ C₂) {M : Set α}
    (hM : IsConstrainedStableModel P C₂ M) :
    IsConstrainedStableModel P C₁ M :=
  ⟨hM.1, fun c hc ↦ hM.2 c (hC hc)⟩

/-- Convert a headless integrity constraint `⊥ ← body` into its alternate odd-negative-loop clause
`fail ← body, not fail` (Definition 2.6, `def:alter-constraint-rule`, `main.tex:169–173`). -/
def IntegrityConstraint.toAlternateClause {α : Type u} (fail : α)
    (c : IntegrityConstraint α) : NormalClause α where
  head := fail
  posBody := c.posBody
  negBody := fail :: c.negBody

/-- Augment a normal program `P` with the alternate `fail`-loop clauses for all constraints in `C`
(Definition 2.6, `main.tex:169–175`). -/
def withAlternateConstraints {α : Type u} [DecidableEq α] (fail : α) (P : NormalProgram α)
    (C : Finset (IntegrityConstraint α)) : NormalProgram α :=
  P ∪ C.image (IntegrityConstraint.toAlternateClause fail)

/-- Exact equivalence of Definition 2.5 and Definition 2.6 (`main.tex:174`): provided `fail` does
not occur as the head of any clause in `P`, the stable models of `withAlternateConstraints fail P C`
coincide with the constrained stable models of `(P, C)`. -/
theorem isStableModel_withAlternateConstraints_iff {α : Type u} [DecidableEq α]
    {fail : α} {P : NormalProgram α} (hfresh : ∀ r ∈ P, r.head ≠ fail)
    (C : Finset (IntegrityConstraint α)) (M : Set α) :
    IsStableModel (withAlternateConstraints fail P C) M ↔
      IsConstrainedStableModel P C M := by
  have hPsub : P ⊆ withAlternateConstraints fail P C := Finset.subset_union_left
  constructor
  · intro hM
    -- Step 1: `fail ∉ M`, because `fail ∈ M` deletes all alternate clauses from the reduct.
    have hfail : fail ∉ M := by
      intro hmem
      have hred : reduct (withAlternateConstraints fail P C) M = reduct P M := by
        apply Set.Subset.antisymm _ (reduct_mono hPsub M)
        rintro d ⟨r, hr, hneg, rfl⟩
        rw [withAlternateConstraints, Finset.mem_union] at hr
        rcases hr with hrP | hrC
        · exact ⟨r, hrP, hneg, rfl⟩
        · rw [Finset.mem_image] at hrC
          rcases hrC with ⟨c, _, rfl⟩
          exact absurd hmem (hneg fail (by simp [IntegrityConstraint.toAlternateClause]))
      have hfail_in : fail ∈ leastModel (reduct P M) := by
        rw [← hred, ← hM]
        exact hmem
      rcases exists_clause_head_of_mem_leastModel hfail_in with ⟨d, ⟨r, hr, _, rfl⟩, hhead⟩
      exact hfresh r hr hhead
    -- Step 2: Every constraint in `C` is satisfied by `M`.
    have hsat : ∀ c ∈ C, c.Satisfied M := by
      intro c hc hviol
      have hr : c.toAlternateClause fail ∈ withAlternateConstraints fail P C := by
        rw [withAlternateConstraints, Finset.mem_union, Finset.mem_image]
        exact Or.inr ⟨c, hc, rfl⟩
      have hneg : ∀ b ∈ (c.toAlternateClause fail).negBody, b ∉ M := by
        intro b hb
        simp only [IntegrityConstraint.toAlternateClause, List.mem_cons] at hb
        rcases hb with rfl | hb'
        · exact hfail
        · exact hviol.2 b hb'
      exact hfail (hM.satisfies_clause hr hviol.1 hneg)
    -- Step 3: `leastModel (reduct P M) = M`.
    have hstable : IsStableModel P M := by
      rw [isStableModel_iff]
      apply Set.Subset.antisymm
      · -- Show `leastModel (reduct P M)` is a model of the enlarged reduct.
        have hmod : IsDefiniteModel (reduct (withAlternateConstraints fail P C) M)
            (leastModel (reduct P M)) := by
          intro d hd hbody
          rcases hd with ⟨r, hr, hneg, rfl⟩
          rw [withAlternateConstraints, Finset.mem_union] at hr
          rcases hr with hrP | hrC
          · exact leastModel_isDefiniteModel (reduct P M) r.toDefinite ⟨r, hrP, hneg, rfl⟩ hbody
          · rw [Finset.mem_image] at hrC
            rcases hrC with ⟨c, hc, rfl⟩
            have hsub : leastModel (reduct P M) ⊆ M :=
              (leastModel_mono (reduct_mono hPsub M)).trans hM.symm.subset
            have hposM : ∀ b ∈ c.posBody, b ∈ M := fun b hb ↦ hsub (hbody b hb)
            have hnegM : ∀ b ∈ c.negBody, b ∉ M := fun b hb ↦
              hneg b (List.mem_cons_of_mem fail hb)
            exact absurd ⟨hposM, hnegM⟩ (hsat c hc)
        have hle := leastModel_le_of_isDefiniteModel hmod
        rwa [← hM] at hle
      · exact (leastModel_mono (reduct_mono hPsub M)).trans hM.symm.subset
    exact ⟨hstable, hsat⟩
  · rintro ⟨hstable, hsat⟩
    rw [isStableModel_iff]
    apply Set.Subset.antisymm
    · exact hstable.subset.trans (leastModel_mono (reduct_mono hPsub M))
    · apply leastModel_le_of_isDefiniteModel
      intro d hd hbody
      rcases hd with ⟨r, hr, hneg, rfl⟩
      rw [withAlternateConstraints, Finset.mem_union] at hr
      rcases hr with hrP | hrC
      · exact hstable.satisfies_clause hrP hbody hneg
      · rw [Finset.mem_image] at hrC
        rcases hrC with ⟨c, hc, rfl⟩
        have hnegM : ∀ b ∈ c.negBody, b ∉ M := fun b hb ↦
          hneg b (List.mem_cons_of_mem fail hb)
        exact absurd ⟨hbody, hnegM⟩ (hsat c hc)

/-- Lift a normal clause over `α` to `Option α`, reserving `none` as a fresh `fail` atom. -/
def NormalClause.liftOption {α : Type u} (c : NormalClause α) : NormalClause (Option α) where
  head := some c.head
  posBody := c.posBody.map some
  negBody := c.negBody.map some

/-- Lift an integrity constraint over `α` to `Option α`. -/
def IntegrityConstraint.liftOption {α : Type u} (c : IntegrityConstraint α) :
    IntegrityConstraint (Option α) where
  posBody := c.posBody.map some
  negBody := c.negBody.map some

/-- Unconditional equivalence of Definitions 2.5 and 2.6 on `Option α` where `none` serves as a
guaranteed-fresh `fail` atom. -/
theorem isStableModel_withFreshFail_iff {α : Type u} [DecidableEq α]
    (P : NormalProgram α) (C : Finset (IntegrityConstraint α)) (M : Set α) :
    IsStableModel
      (withAlternateConstraints none (P.image NormalClause.liftOption)
        (C.image IntegrityConstraint.liftOption)) (some '' M) ↔
      IsConstrainedStableModel P C M := by
  have hfresh : ∀ r ∈ P.image NormalClause.liftOption, r.head ≠ (none : Option α) := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨c, _, rfl⟩
    simp [NormalClause.liftOption]
  rw [isStableModel_withAlternateConstraints_iff hfresh]
  have hsat : (∀ c ∈ C.image IntegrityConstraint.liftOption, c.Satisfied (some '' M)) ↔
      (∀ c ∈ C, c.Satisfied M) := by
    constructor
    · intro h c hc hviol
      apply h c.liftOption (Finset.mem_image_of_mem _ hc)
      refine ⟨?_, ?_⟩
      · intro b hb
        rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
        exact ⟨a, hviol.1 a ha, rfl⟩
      · intro b hb hmem
        rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
        rcases hmem with ⟨a', ha', heq⟩
        exact hviol.2 a ha (Option.some.inj heq ▸ ha')
    · intro h c' hc' hviol
      rcases Finset.mem_image.mp hc' with ⟨c, hc, rfl⟩
      apply h c hc
      refine ⟨?_, ?_⟩
      · intro a ha
        rcases hviol.1 (some a) (List.mem_map_of_mem ha) with ⟨a', ha', heq⟩
        exact Option.some.inj heq ▸ ha'
      · intro a ha haM
        exact hviol.2 (some a) (List.mem_map_of_mem ha) ⟨a, haM, rfl⟩
  have hst : IsStableModel (P.image NormalClause.liftOption) (some '' M) ↔
      IsStableModel P M := by
    have hlfp : leastModel (reduct (P.image NormalClause.liftOption) (some '' M)) =
        some '' leastModel (reduct P M) := by
      apply Set.Subset.antisymm
      · apply leastModel_le_of_isDefiniteModel
        intro d hd hbody
        rcases hd with ⟨r, hr, hneg, rfl⟩
        rcases Finset.mem_image.mp hr with ⟨c, hc, rfl⟩
        refine ⟨c.head, ?_, rfl⟩
        apply leastModel_isDefiniteModel (reduct P M) c.toDefinite
        · refine ⟨c, hc, ?_, rfl⟩
          intro b hb hbM
          exact hneg (some b) (List.mem_map_of_mem hb) ⟨b, hbM, rfl⟩
        · intro b hb
          rcases hbody (some b) (List.mem_map_of_mem hb) with ⟨b', hb', heq⟩
          exact Option.some.inj heq ▸ hb'
      · rintro _ ⟨a, ha, rfl⟩
        have hsub : leastModel (reduct P M) ⊆
            some ⁻¹' leastModel (reduct (P.image NormalClause.liftOption) (some '' M)) := by
          apply leastModel_le_of_isDefiniteModel
          intro d hd hbody
          rcases hd with ⟨c, hc, hneg, rfl⟩
          change some c.head ∈ leastModel (reduct (P.image NormalClause.liftOption) (some '' M))
          apply leastModel_isDefiniteModel _ c.liftOption.toDefinite
          · refine ⟨c.liftOption, Finset.mem_image_of_mem _ hc, ?_, rfl⟩
            intro b hb hmem
            rcases List.mem_map.mp hb with ⟨x, hx, rfl⟩
            rcases hmem with ⟨x', hx', heq⟩
            exact hneg x hx (Option.some.inj heq ▸ hx')
          · intro b hb
            rcases List.mem_map.mp hb with ⟨x, hx, rfl⟩
            exact hbody x hx
        exact hsub ha
    simp only [isStableModel_iff, hlfp, Set.image_eq_image (Option.some_injective α)]
  exact and_congr hst hsat

/-- Sharpness witness for `isStableModel_withAlternateConstraints_iff`: if `fail` is already a
derived fact in `P`, then the alternate `fail ← not fail` translation loses the contradiction and
retains `{fail}` as a spurious stable model, whereas the headless constraint `⊥ ←` has no stable
model. -/
theorem alternateConstraints_fail_not_fresh_counterexample :
    let P : NormalProgram Unit := {⟨(), [], []⟩}
    let C : Finset (IntegrityConstraint Unit) := {⟨[], []⟩}
    IsStableModel (withAlternateConstraints () P C) Set.univ ∧
      ¬ IsConstrainedStableModel P C Set.univ := by
  intro P C
  refine ⟨?_, ?_⟩
  · rw [isStableModel_iff]
    apply Set.Subset.antisymm
    · intro x _
      have hd : (⟨(), []⟩ : DefiniteClause Unit) ∈
          reduct (withAlternateConstraints () P C) Set.univ := by
        refine ⟨⟨(), [], []⟩, ?_, by simp, rfl⟩
        simp [withAlternateConstraints, P]
      exact leastModel_isDefiniteModel _ ⟨(), []⟩ hd (by simp)
    · exact Set.subset_univ _
  · intro h
    exact h.2 ⟨[], []⟩ (by simp [C]) ⟨by simp, by simp⟩

/-! ### Section 1 example: Alice and Bob travel planning (`main.tex:63–85`) -/

/-- Atoms for the Section 1 travel planning example (`main.tex:63–85`). -/
inductive TravelAtom : Type where
  | alice
  | bob
  | fail
  deriving DecidableEq

/-- The Section 1 travel program: `alice :- not bob. bob :- not alice.` (`main.tex:64–65`). -/
def travelProgram : NormalProgram TravelAtom :=
  {⟨.alice, [], [.bob]⟩, ⟨.bob, [], [.alice]⟩}

/-- The headless integrity constraint `:- alice.` (`main.tex:83`). -/
def travelConstraint : Finset (IntegrityConstraint TravelAtom) :=
  {⟨[.alice], []⟩}

/-- The Section 1 travel program has exactly two stable models: `{alice}` and `{bob}`
(`main.tex:70`). -/
theorem travelProgram_isStableModel_iff (M : Set TravelAtom) :
    IsStableModel travelProgram M ↔ M = {.alice} ∨ M = {.bob} := by
  constructor
  · intro hM
    have hfail : TravelAtom.fail ∉ M :=
      hM.not_mem_of_forall_head_ne (by decide)
    have h_ab : TravelAtom.alice ∈ M ↔ TravelAtom.bob ∉ M := by
      constructor
      · intro ha hb
        rcases hM.exists_support ha with ⟨c, hc, hhead, _, hneg⟩
        simp only [travelProgram, Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact hneg .bob (by simp) hb
        · cases hhead
      · intro hnb
        exact hM.satisfies_clause (c := ⟨.alice, [], [.bob]⟩)
          (by simp [travelProgram]) (by simp) (by simpa using hnb)
    have h_ba : TravelAtom.bob ∈ M ↔ TravelAtom.alice ∉ M := by
      constructor
      · intro hb ha
        exact (h_ab.mp ha) hb
      · intro hna
        exact hM.satisfies_clause (c := ⟨.bob, [], [.alice]⟩)
          (by simp [travelProgram]) (by simp) (by simpa using hna)
    by_cases ha : TravelAtom.alice ∈ M
    · left
      ext x
      cases x with
      | alice => simp [ha]
      | bob => simp [h_ab.mp ha]
      | fail => simp [hfail]
    · right
      have hb : TravelAtom.bob ∈ M := h_ba.mpr ha
      ext x
      cases x with
      | alice => simp [ha]
      | bob => simp [hb]
      | fail => simp [hfail]
  · rintro (rfl | rfl)
    · rw [isStableModel_iff]
      apply Set.Subset.antisymm
      · rintro x hx
        rcases Set.mem_singleton_iff.mp hx with rfl
        exact leastModel_isDefiniteModel (reduct travelProgram {TravelAtom.alice})
          ⟨TravelAtom.alice, []⟩
          ⟨⟨TravelAtom.alice, [], [TravelAtom.bob]⟩, by simp [travelProgram], by simp, rfl⟩
          (by simp)
      · apply leastModel_le_of_isDefiniteModel
        rintro d ⟨c, hc, hneg, rfl⟩ _
        simp only [travelProgram, Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · simp [NormalClause.toDefinite]
        · exact absurd rfl (hneg TravelAtom.alice (by simp))
    · rw [isStableModel_iff]
      apply Set.Subset.antisymm
      · rintro x hx
        rcases Set.mem_singleton_iff.mp hx with rfl
        exact leastModel_isDefiniteModel (reduct travelProgram {TravelAtom.bob})
          ⟨TravelAtom.bob, []⟩
          ⟨⟨TravelAtom.bob, [], [TravelAtom.alice]⟩, by simp [travelProgram], by simp, rfl⟩
          (by simp)
      · apply leastModel_le_of_isDefiniteModel
        rintro d ⟨c, hc, hneg, rfl⟩ _
        simp only [travelProgram, Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact absurd rfl (hneg TravelAtom.bob (by simp))
        · simp [NormalClause.toDefinite]

/-- Adding `:- alice.` to `travelProgram` leaves `{bob}` as the unique stable model
(`main.tex:83–85`). -/
theorem travelProgram_with_constraint_isStableModel_iff (M : Set TravelAtom) :
    IsConstrainedStableModel travelProgram travelConstraint M ↔ M = {.bob} := by
  simp only [IsConstrainedStableModel, travelProgram_isStableModel_iff, travelConstraint,
    Finset.mem_singleton, forall_eq, IntegrityConstraint.Satisfied, IntegrityConstraint.Violated]
  constructor
  · rintro ⟨rfl | rfl, hsat⟩
    · exfalso
      exact hsat ⟨by simp, by simp⟩
    · rfl
  · rintro rfl
    refine ⟨Or.inr rfl, ?_⟩
    rintro ⟨h, _⟩
    have := h .alice (by simp)
    simp at this

/-- Adding the alternate integrity constraint `fail :- alice, not fail.` (`main.tex:78`) yields the
exact same unique stable model `{bob}`. -/
theorem travelProgram_with_alternate_isStableModel_iff (M : Set TravelAtom) :
    IsStableModel (withAlternateConstraints .fail travelProgram travelConstraint) M ↔
      M = {.bob} := by
  rw [isStableModel_withAlternateConstraints_iff (by decide),
    travelProgram_with_constraint_isStableModel_iff]

end Papers.arxiv_2607_21207

end
