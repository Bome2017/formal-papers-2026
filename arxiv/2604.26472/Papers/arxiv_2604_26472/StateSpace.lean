module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Pasechnyuk-Vilensky,
   "Order-Sensitive Sequential Interventions on Ideal Lattices", arXiv:2604.26472,
   https://arxiv.org/abs/2604.26472. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Extension.LinearExtension
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.SetLike.Fintype
public import Mathlib.Order.Antichain
public import Mathlib.Order.UpperLower.CompleteLattice
public import Mathlib.Order.UpperLower.Principal
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Order.Extension.Linear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Ideal-Lattice State Space, Admissible Paths, and Linear Extensions

This module formalizes Section 2 and Appendix A (combinatorial preliminaries) of
Dmitry Pasechnyuk-Vilensky, *Order-Sensitive Sequential Interventions on Ideal Lattices*
(`arXiv:2604.26472`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2604.26472».predSet`, `Papers.«arxiv-2604.26472».admissibleAdditions`,
  `Papers.«arxiv-2604.26472».insertAdmissible`, `Papers.«arxiv-2604.26472».AdmissibleEdge`:
  strict predecessor sets $\mathrm{Pred}(a)$, admissible additions $\mathcal{A}(I)$, single-step
  ideal insertion $I \cup \{a\}$, and admissible edges $(I, a)$ in the ideal lattice `LowerSet S`.
- `Papers.«arxiv-2604.26472».lowerSetUnion`, `Papers.«arxiv-2604.26472».booleanInterval_eq`,
  `Papers.«arxiv-2604.26472».booleanIntervalOrderIso`: the Boolean interval characterization
  $[I, I \cup A] = \{I \cup B : B \subseteq A\} \simeq_{\mathrm{o}} \mathcal{P}(A)$ for any
  antichain $A \subseteq \mathcal{A}(I)$.
- `Papers.«arxiv-2604.26472».LinearExt`, `Papers.«arxiv-2604.26472».exists_linearExt`: linear
  extensions $\tau$ of a finite prerequisite poset $P = (S, \preceq)$ and their existence.
- `Papers.«arxiv-2604.26472».AdmissiblePath`, `Papers.«arxiv-2604.26472».AdmissiblePath.Bounded`,
  `Papers.«arxiv-2604.26472».AdmissiblePath.BoundedFrom`: admissible paths $\Gamma(I, J)$,
  length-bounded paths $\Gamma_H(I, J)$, and horizon-bounded paths $\Gamma_H(I)$.
- `Papers.«arxiv-2604.26472».referencePath`: reference paths $\rho_{I,J}$ sorted by $<_\tau$ and
  proof of admissibility.
- `Papers.«arxiv-2604.26472».EdgeField`, `Papers.«arxiv-2604.26472».pathValuation`: edge fields
  and edge-additive path valuations $V_g(\gamma)$.
- `Papers.«arxiv-2604.26472».admissiblePathEquivLinearExt`: canonical bijection between
  $\Gamma(I, J)$ and linear extensions (`Equiv.IsLinearExtension`) of the induced subposet
  $J \setminus I$.
- `Papers.«arxiv-2604.26472».boolProdLinearExt`,
  `Papers.«arxiv-2604.26472».boolProd_distinct_paths_witness`: concrete non-degenerate witnesses
  on the four-element diamond poset `Bool × Bool`.

## Source correspondence

- `nipsreal.tex`:
  - Section `\label{sec:state-space}`:
    - Definition (Ideals): represented by Mathlib's `LowerSet S`.
    - Definition (Admissible additions): `predSet`, `admissibleAdditions`, `insertAdmissible`,
      `AdmissibleEdge`.
    - Definition (Admissible paths): `AdmissiblePath`, `AdmissiblePath.Bounded`.
    - Definition (Reference paths): `referencePath`.
    - Definition (Edge fields and path valuations), `\label{eq:path-valuation}`:
      `EdgeField`, `pathValuation`.
  - Appendix `\label{app:comb}`:
    - Lemma `\label{lem:boolean-interval-app}`: `lowerSetUnion`, `booleanInterval_eq`,
      `booleanIntervalOrderIso`.
    - Lemma `\label{lem:ref-path-admissible}`: `referencePath` (field `admissible`).
    - Lemma `\label{lem:linext-app}`: `admissiblePathEquivLinearExt`.

-/

@[expose] public section

namespace Papers.arxiv_2604_26472

/-! ### Predecessors, Admissible Additions, and Admissible Edges -/

section AdmissibleAdditions

variable {S : Type*} [PartialOrder S]

/-- Strict predecessor set $\mathrm{Pred}(a) := \{u \in S : u < a\}$ of an element `a`. -/
def predSet (a : S) : Set S :=
  Set.Iio a

/-- Definitional unfolding of `predSet`. -/
lemma predSet_def (a : S) : predSet a = Set.Iio a :=
  rfl

@[simp, grind =]
lemma mem_predSet_iff (a u : S) : u ∈ predSet a ↔ u < a :=
  Iff.rfl

/-- The set $\mathcal{A}(I) := \{a \in S \setminus I : \mathrm{Pred}(a) \subseteq I\}$ of
admissible additions above a lower set `I`. -/
def admissibleAdditions (I : LowerSet S) : Set S :=
  {a : S | a ∉ I ∧ predSet a ⊆ (I : Set S)}

/-- Definitional unfolding of `admissibleAdditions`. -/
lemma admissibleAdditions_def (I : LowerSet S) :
    admissibleAdditions I = {a : S | a ∉ I ∧ predSet a ⊆ (I : Set S)} :=
  rfl

@[simp, grind =]
lemma mem_admissibleAdditions_iff (I : LowerSet S) (a : S) :
    a ∈ admissibleAdditions I ↔ a ∉ I ∧ ∀ u : S, u < a → u ∈ I :=
  Iff.rfl

lemma mem_admissibleAdditions_iff_subset (I : LowerSet S) (a : S) :
    a ∈ admissibleAdditions I ↔ a ∉ I ∧ predSet a ⊆ (I : Set S) :=
  Iff.rfl

/-- Every set of admissible additions above `I` is an antichain in `S`. -/
lemma isAntichain_admissibleAdditions (I : LowerSet S) :
    IsAntichain (· ≤ ·) (admissibleAdditions I) := by
  intro u hu v hv hne hle
  have hlt : u < v := lt_of_le_of_ne hle hne
  exact hu.1 (hv.2 hlt)

/-- Finite set of admissible additions above a lower set `I` in a finite poset `S`. -/
noncomputable def admissibleAdditionsFinset [Fintype S] (I : LowerSet S) : Finset S :=
  let _ : DecidablePred (· ∈ admissibleAdditions I) := Classical.decPred _
  Finset.univ.filter (· ∈ admissibleAdditions I)

@[simp, grind =]
lemma mem_admissibleAdditionsFinset_iff [Fintype S] (I : LowerSet S) (a : S) :
    a ∈ admissibleAdditionsFinset I ↔ a ∈ admissibleAdditions I := by
  classical
  simp [admissibleAdditionsFinset]

/-- Adjoining an admissible addition `a ∈ admissibleAdditions I` to a lower set `I` produces the
lower set `I ∪ {a}`. -/
def insertAdmissible (I : LowerSet S) (a : S) (ha : a ∈ admissibleAdditions I) : LowerSet S where
  carrier := insert a (I : Set S)
  lower' b c hbc hc := by
    rcases hc with rfl | hcI
    · rcases eq_or_lt_of_le hbc with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr (ha.2 hlt)
    · exact Or.inr (I.lower hbc hcI)

/-- Definitional unfolding of `insertAdmissible`. -/
lemma insertAdmissible_def (I : LowerSet S) (a : S) (ha : a ∈ admissibleAdditions I) :
    insertAdmissible I a ha =
      ⟨insert a (I : Set S), fun _ _ hbc hc ↦ by
        rcases hc with rfl | hcI
        · rcases eq_or_lt_of_le hbc with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr (ha.2 hlt)
        · exact Or.inr (I.lower hbc hcI)⟩ :=
  rfl

@[simp, grind =]
lemma coe_insertAdmissible (I : LowerSet S) (a : S) (ha : a ∈ admissibleAdditions I) :
    ((insertAdmissible I a ha : LowerSet S) : Set S) = insert a (I : Set S) :=
  rfl

@[simp, grind =]
lemma mem_insertAdmissible_iff (I : LowerSet S) (a : S) (ha : a ∈ admissibleAdditions I)
    (x : S) : x ∈ insertAdmissible I a ha ↔ x = a ∨ x ∈ I :=
  Iff.rfl

lemma le_insertAdmissible (I : LowerSet S) (a : S) (ha : a ∈ admissibleAdditions I) :
    I ≤ insertAdmissible I a ha :=
  Set.subset_insert a (I : Set S)

lemma lt_insertAdmissible (I : LowerSet S) (a : S) (ha : a ∈ admissibleAdditions I) :
    I < insertAdmissible I a ha :=
  lt_of_le_of_ne (le_insertAdmissible I a ha) fun h ↦
    ha.1 (h.symm ▸ (mem_insertAdmissible_iff I a ha a).mpr (Or.inl rfl))

/-- Inserting an admissible addition `a` into `I` yields a covering step `I ⋖ I ∪ {a}` in
`LowerSet S`. -/
theorem insertAdmissible_covBy (I : LowerSet S) (a : S) (ha : a ∈ admissibleAdditions I) :
    I ⋖ insertAdmissible I a ha := by
  refine ⟨lt_insertAdmissible I a ha, fun K hIK hKI ↦ ?_⟩
  by_cases haK : a ∈ K
  · refine hKI.ne (le_antisymm hKI.le fun x hx ↦ ?_)
    rcases (mem_insertAdmissible_iff I a ha x).mp hx with rfl | hxI
    · exact haK
    · exact hIK.le hxI
  · refine hIK.ne (le_antisymm hIK.le fun x hxK ↦ ?_)
    rcases (mem_insertAdmissible_iff I a ha x).mp (hKI.le hxK) with rfl | hxI
    · exact (haK hxK).elim
    · exact hxI

/-- Joining `I` with the principal lower set `LowerSet.Iic a` equals `insertAdmissible I a ha`
whenever `a ∈ admissibleAdditions I`. -/
lemma insertAdmissible_eq_sup_Iic (I : LowerSet S) (a : S) (ha : a ∈ admissibleAdditions I) :
    insertAdmissible I a ha = I ⊔ LowerSet.Iic a := by
  ext x
  change (x = a ∨ x ∈ I) ↔ (x ∈ I ∨ x ≤ a)
  refine ⟨?_, ?_⟩
  · rintro (rfl | hxI)
    · exact Or.inr le_rfl
    · exact Or.inl hxI
  · rintro (hxI | hxa)
    · exact Or.inr hxI
    · rcases eq_or_lt_of_le hxa with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr (ha.2 hlt)

/-- Distinct admissible additions above `I` remain admissible after inserting one of them. -/
lemma mem_admissibleAdditions_insertAdmissible {I : LowerSet S} {u v : S}
    (hu : u ∈ admissibleAdditions I) (hv : v ∈ admissibleAdditions I) (huv : u ≠ v) :
    v ∈ admissibleAdditions (insertAdmissible I u hu) := by
  refine ⟨?_, fun w hwv ↦ Or.inr (hv.2 hwv)⟩
  rintro (rfl | hvI)
  · exact huv rfl
  · exact hv.1 hvI

end AdmissibleAdditions

/-- An admissible edge `(I, a)` in the ideal lattice `LowerSet S`, where
`a ∈ admissibleAdditions I`. -/
@[ext]
structure AdmissibleEdge (S : Type*) [PartialOrder S] where
  /-- Base ideal `I`. -/
  base : LowerSet S
  /-- Admissible addition `a`. -/
  act : S
  /-- Admissibility witness `a ∈ admissibleAdditions base`. -/
  mem_admissible : act ∈ admissibleAdditions base

section AdmissibleEdge

variable {S : Type*} [PartialOrder S]

/-- Target ideal `I ∪ {a}` of an admissible edge `(I, a)`. -/
def AdmissibleEdge.target (e : AdmissibleEdge S) : LowerSet S :=
  insertAdmissible e.base e.act e.mem_admissible

/-- Definitional unfolding of `AdmissibleEdge.target`. -/
lemma AdmissibleEdge.target_def (e : AdmissibleEdge S) :
    e.target = insertAdmissible e.base e.act e.mem_admissible :=
  rfl

@[simp, grind =]
lemma AdmissibleEdge.coe_target (e : AdmissibleEdge S) :
    ((e.target : LowerSet S) : Set S) = insert e.act (e.base : Set S) :=
  rfl

@[simp, grind =]
lemma AdmissibleEdge.mem_target_iff (e : AdmissibleEdge S) (x : S) :
    x ∈ e.target ↔ x = e.act ∨ x ∈ e.base :=
  Iff.rfl

lemma AdmissibleEdge.base_lt_target (e : AdmissibleEdge S) : e.base < e.target :=
  lt_insertAdmissible e.base e.act e.mem_admissible

lemma AdmissibleEdge.base_covBy_target (e : AdmissibleEdge S) : e.base ⋖ e.target :=
  insertAdmissible_covBy e.base e.act e.mem_admissible

instance AdmissibleEdge.instFinite [Finite S] : Finite (AdmissibleEdge S) :=
  Finite.of_injective (fun e ↦ (e.base, e.act)) fun _ _ h ↦
    AdmissibleEdge.ext (congr_arg Prod.fst h) (congr_arg Prod.snd h)

noncomputable instance AdmissibleEdge.instFintype [Fintype S] : Fintype (AdmissibleEdge S) :=
  Fintype.ofFinite _

end AdmissibleEdge

/-! ### Boolean Interval Lemma -/

section BooleanInterval

variable {S : Type*} [PartialOrder S]

/-- For an ideal `I` and any subset `B ⊆ A ⊆ admissibleAdditions I`, the union `I ∪ B` is a lower
set. -/
lemma lowerSetUnion_isLowerSet (I : LowerSet S) {A B : Set S}
    (hA : A ⊆ admissibleAdditions I) (hB : B ⊆ A) :
    IsLowerSet ((I : Set S) ∪ B) := by
  intro b c hbc hc
  rcases hc with hcI | hcB
  · exact Or.inl (I.lower hbc hcI)
  · rcases eq_or_lt_of_le hbc with rfl | hlt
    · exact Or.inr hcB
    · exact Or.inl ((hA (hB hcB)).2 hlt)

/-- The lower set `I ∪ B` formed by adjoining a subset `B ⊆ A ⊆ admissibleAdditions I` to `I`. -/
def lowerSetUnion (I : LowerSet S) {A : Set S} (hA : A ⊆ admissibleAdditions I)
    {B : Set S} (hB : B ⊆ A) : LowerSet S where
  carrier := (I : Set S) ∪ B
  lower' := lowerSetUnion_isLowerSet I hA hB

/-- Definitional unfolding of `lowerSetUnion`. -/
lemma lowerSetUnion_def (I : LowerSet S) {A : Set S} (hA : A ⊆ admissibleAdditions I)
    {B : Set S} (hB : B ⊆ A) :
    lowerSetUnion I hA hB = ⟨(I : Set S) ∪ B, lowerSetUnion_isLowerSet I hA hB⟩ :=
  rfl

@[simp, grind =]
lemma coe_lowerSetUnion (I : LowerSet S) {A : Set S} (hA : A ⊆ admissibleAdditions I)
    {B : Set S} (hB : B ⊆ A) :
    ((lowerSetUnion I hA hB : LowerSet S) : Set S) = (I : Set S) ∪ B :=
  rfl

@[simp, grind =]
lemma mem_lowerSetUnion_iff (I : LowerSet S) {A : Set S} (hA : A ⊆ admissibleAdditions I)
    {B : Set S} (hB : B ⊆ A) (x : S) :
    x ∈ lowerSetUnion I hA hB ↔ x ∈ I ∨ x ∈ B :=
  Iff.rfl

lemma le_lowerSetUnion (I : LowerSet S) {A : Set S} (hA : A ⊆ admissibleAdditions I)
    {B : Set S} (hB : B ⊆ A) :
    I ≤ lowerSetUnion I hA hB :=
  Set.subset_union_left

lemma lowerSetUnion_le_top (I : LowerSet S) {A : Set S} (hA : A ⊆ admissibleAdditions I)
    {B : Set S} (hB : B ⊆ A) :
    lowerSetUnion I hA hB ≤ lowerSetUnion I hA Set.Subset.rfl :=
  Set.union_subset_union_right (I : Set S) hB

lemma lowerSetUnion_le_iff (I : LowerSet S) {A : Set S} (hA : A ⊆ admissibleAdditions I)
    {B₁ B₂ : Set S} (hB₁ : B₁ ⊆ A) (hB₂ : B₂ ⊆ A) :
    lowerSetUnion I hA hB₁ ≤ lowerSetUnion I hA hB₂ ↔ B₁ ⊆ B₂ := by
  refine ⟨fun h x hx₁ ↦ ?_, fun h ↦ Set.union_subset_union_right (I : Set S) h⟩
  have hmem : x ∈ lowerSetUnion I hA hB₂ := h (Or.inr hx₁)
  rcases hmem with hxI | hx₂
  · exact ((hA (hB₁ hx₁)).1 hxI).elim
  · exact hx₂

/-- Interval characterization: for any lower set `I` and `A ⊆ admissibleAdditions I` (note `A` is
automatically an antichain by `isAntichain_admissibleAdditions`), the interval `[I, I ∪ A]` in
`LowerSet S` consists precisely of the lower sets `I ∪ B` for `B ⊆ A`. -/
theorem booleanInterval_eq (I : LowerSet S) {A : Set S} (hA : A ⊆ admissibleAdditions I) :
    Set.Icc I (lowerSetUnion I hA Set.Subset.rfl) =
      {K : LowerSet S | ∃ (B : Set S) (hB : B ⊆ A), K = lowerSetUnion I hA hB} := by
  ext K
  refine ⟨fun ⟨hIK, hKIA⟩ ↦ ?_, ?_⟩
  · refine ⟨(K : Set S) \ (I : Set S), ?_, ?_⟩
    · intro x ⟨hxK, hxI⟩
      rcases hKIA hxK with hxI' | hxA
      · exact (hxI hxI').elim
      · exact hxA
    · ext x
      refine ⟨fun hxK ↦ ?_, ?_⟩
      · by_cases hxI : x ∈ I
        · exact Or.inl hxI
        · exact Or.inr ⟨hxK, hxI⟩
      · rintro (hxI | ⟨hxK, _⟩)
        · exact hIK hxI
        · exact hxK
  · rintro ⟨B, hB, rfl⟩
    exact ⟨le_lowerSetUnion I hA hB, lowerSetUnion_le_top I hA hB⟩

/-- Canonical order isomorphism between the interval `[I, I ∪ A]` in `LowerSet S` and the Boolean
lattice `Set A` for any `A ⊆ admissibleAdditions I` (in particular, any antichain `A ⊆ A(I)`). -/
def booleanIntervalOrderIso (I : LowerSet S) {A : Set S} (hA : A ⊆ admissibleAdditions I) :
    Set.Icc I (lowerSetUnion I hA Set.Subset.rfl) ≃o Set A where
  toFun K := {x : A | (x : S) ∈ K.1}
  invFun B :=
    ⟨lowerSetUnion I hA (Subtype.coe_image_subset A B),
      le_lowerSetUnion I hA _, lowerSetUnion_le_top I hA _⟩
  left_inv K := by
    ext x
    change (x ∈ I ∨ ∃ y : A, (y : S) ∈ K.1 ∧ (y : S) = x) ↔ x ∈ K.1
    refine ⟨?_, fun hxK ↦ ?_⟩
    · rintro (hxI | ⟨y, hyK, rfl⟩)
      · exact K.2.1 hxI
      · exact hyK
    · by_cases hxI : x ∈ I
      · exact Or.inl hxI
      · rcases K.2.2 hxK with hxI' | hxA
        · exact (hxI hxI').elim
        · exact Or.inr ⟨⟨x, hxA⟩, hxK, rfl⟩
  right_inv B := by
    ext x
    change (x : S) ∈ I ∨ (x : S) ∈ Subtype.val '' B ↔ x ∈ B
    refine ⟨?_, fun hxB ↦ Or.inr ⟨x, hxB, rfl⟩⟩
    rintro (hxI | ⟨y, hyB, hyx⟩)
    · exact ((hA x.2).1 hxI).elim
    · exact Subtype.ext hyx ▸ hyB
  map_rel_iff' {K₁ K₂} := by
    refine ⟨fun h x hx₁ ↦ ?_, fun h x hx₁ ↦ h hx₁⟩
    by_cases hxI : x ∈ I
    · exact K₂.2.1 hxI
    · rcases K₁.2.2 hx₁ with hxI' | hxA
      · exact (hxI hxI').elim
      · exact h (a := ⟨x, hxA⟩) hx₁

@[simp, grind =]
lemma booleanIntervalOrderIso_apply (I : LowerSet S) {A : Set S}
    (hA : A ⊆ admissibleAdditions I)
    (K : Set.Icc I (lowerSetUnion I hA Set.Subset.rfl)) :
    booleanIntervalOrderIso I hA K = {x : A | (x : S) ∈ K.1} :=
  rfl

@[simp, grind =]
lemma coe_booleanIntervalOrderIso_symm_apply (I : LowerSet S) {A : Set S}
    (hA : A ⊆ admissibleAdditions I) (B : Set A) :
    ((booleanIntervalOrderIso I hA).symm B : LowerSet S) =
      lowerSetUnion I hA (Subtype.coe_image_subset A B) :=
  rfl

/-- Finset version of the Boolean interval order isomorphism `[I, I ∪ A] ≃o Finset A` when `A` is
finite. -/
noncomputable def booleanIntervalOrderIsoFinset (I : LowerSet S) {A : Set S}
    (hA : A ⊆ admissibleAdditions I) [Fintype A] :
    Set.Icc I (lowerSetUnion I hA Set.Subset.rfl) ≃o Finset A :=
  (booleanIntervalOrderIso I hA).trans
    { toFun := fun B ↦
        let _ : DecidablePred (· ∈ B) := Classical.decPred _
        Finset.univ.filter (· ∈ B)
      invFun := fun F ↦ (F : Set A)
      left_inv := fun B ↦ by
        classical
        ext x
        simp
      right_inv := fun F ↦ by
        classical
        ext x
        simp
      map_rel_iff' := fun {B₁ B₂} ↦ by
        classical
        simp [Finset.subset_iff, Set.subset_def] }

end BooleanInterval

/-! ### Linear Extensions of the Prerequisite Poset -/

section LinearExt

/-- A fixed linear extension $\tau = (s_1, \dots, s_{|S|})$ of a finite partial order `S`,
represented by an enumeration `toEquiv : Fin (Fintype.card S) ≃ S` whose inverse is monotone. -/
@[ext]
structure LinearExt (S : Type*) [PartialOrder S] [Fintype S] where
  /-- Enumeration `s_1, ..., s_{|S|}` of `S` in increasing `τ`-order. -/
  toEquiv : Fin (Fintype.card S) ≃ S
  /-- Monotonicity of `toEquiv.symm`: `u ≤ v` in `S` implies `toEquiv.symm u ≤ toEquiv.symm v`. -/
  mono_symm : Monotone toEquiv.symm

variable {S : Type*} [PartialOrder S] [Fintype S]

/-- Weak comparison `u ≤_τ v` induced by a linear extension `τ`. -/
def LinearExt.le (τ : LinearExt S) (u v : S) : Prop :=
  τ.toEquiv.symm u ≤ τ.toEquiv.symm v

/-- Strict comparison `u <_τ v` induced by a linear extension `τ`. -/
def LinearExt.lt (τ : LinearExt S) (u v : S) : Prop :=
  τ.toEquiv.symm u < τ.toEquiv.symm v

lemma LinearExt.le_def (τ : LinearExt S) (u v : S) :
    τ.le u v ↔ τ.toEquiv.symm u ≤ τ.toEquiv.symm v :=
  Iff.rfl

lemma LinearExt.lt_def (τ : LinearExt S) (u v : S) :
    τ.lt u v ↔ τ.toEquiv.symm u < τ.toEquiv.symm v :=
  Iff.rfl

instance LinearExt.instDecidableRelLe (τ : LinearExt S) : DecidableRel τ.le :=
  fun u v ↦ inferInstanceAs (Decidable (τ.toEquiv.symm u ≤ τ.toEquiv.symm v))

instance LinearExt.instDecidableRelLt (τ : LinearExt S) : DecidableRel τ.lt :=
  fun u v ↦ inferInstanceAs (Decidable (τ.toEquiv.symm u < τ.toEquiv.symm v))

instance LinearExt.instIsTransLe (τ : LinearExt S) : IsTrans S τ.le where
  trans _ _ _ := le_trans

instance LinearExt.instAntisymmLe (τ : LinearExt S) : Std.Antisymm τ.le where
  antisymm _ _ h₁ h₂ := τ.toEquiv.symm.injective (le_antisymm h₁ h₂)

instance LinearExt.instTotalLe (τ : LinearExt S) : Std.Total τ.le where
  total u v := le_total (τ.toEquiv.symm u) (τ.toEquiv.symm v)

instance LinearExt.instIsStrictOrderLt (τ : LinearExt S) : IsStrictOrder S τ.lt where
  irrefl _ := lt_irrefl _
  trans _ _ _ := lt_trans

instance LinearExt.instTrichotomousLt (τ : LinearExt S) : Std.Trichotomous τ.lt where
  trichotomous u v := by
    intro h₁ h₂
    exact (lt_trichotomy (τ.toEquiv.symm u) (τ.toEquiv.symm v)).elim
      (fun h ↦ (h₁ h).elim)
      (fun h ↦ h.elim (fun h' ↦ τ.toEquiv.symm.injective h') (fun h' ↦ (h₂ h').elim))

lemma LinearExt.le_of_le (τ : LinearExt S) {u v : S} (h : u ≤ v) : τ.le u v :=
  τ.mono_symm h

lemma LinearExt.lt_of_lt (τ : LinearExt S) {u v : S} (h : u < v) : τ.lt u v :=
  lt_of_le_of_ne (τ.mono_symm h.le) fun heq ↦ h.ne (τ.toEquiv.symm.injective heq)

lemma LinearExt.lt_iff_le_and_ne (τ : LinearExt S) {u v : S} :
    τ.lt u v ↔ τ.le u v ∧ u ≠ v := by
  refine ⟨fun h ↦ ⟨h.le, fun heq ↦ h.ne (congr_arg τ.toEquiv.symm heq)⟩, ?_⟩
  rintro ⟨hle, hne⟩
  exact lt_of_le_of_ne hle fun heq ↦ hne (τ.toEquiv.symm.injective heq)

lemma LinearExt.not_le_of_lt (τ : LinearExt S) {u v : S} (h : τ.lt u v) : ¬ v ≤ u :=
  fun hvu ↦ not_le_of_gt h (τ.le_of_le hvu)

end LinearExt

/-- Szpilrajn extension for finite posets: every finite partial order `S` admits a linear
extension `τ : LinearExt S`. -/
theorem exists_linearExt (S : Type*) [PartialOrder S] [Fintype S] : Nonempty (LinearExt S) := by
  let _ : Fintype (LinearExtension S) := ‹Fintype S›
  let iso : Fin (Fintype.card S) ≃o LinearExtension S :=
    Fintype.orderIsoFinOfCardEq (LinearExtension S) rfl
  refine ⟨{ toEquiv := iso.toEquiv, mono_symm := fun u v huv ↦ ?_ }⟩
  exact iso.symm.monotone (toLinearExtension.monotone huv)

/-! ### Admissible Paths and Bounded Path Classes -/

section AdmissiblePath

variable {S : Type*} [PartialOrder S]

/-- Step ideal obtained by joining `I` with `LowerSet.Iic a`; coincides with
`insertAdmissible I a ha` when `a ∈ admissibleAdditions I`. -/
def stepIdeal (I : LowerSet S) (a : S) : LowerSet S :=
  I ⊔ LowerSet.Iic a

lemma stepIdeal_def (I : LowerSet S) (a : S) : stepIdeal I a = I ⊔ LowerSet.Iic a :=
  rfl

lemma stepIdeal_eq_insertAdmissible (I : LowerSet S) (a : S) (ha : a ∈ admissibleAdditions I) :
    stepIdeal I a = insertAdmissible I a ha :=
  (insertAdmissible_eq_sup_Iic I a ha).symm

/-- Terminal ideal reached after executing a list of step actions `as` starting from `I`. -/
def walkIdeal (I : LowerSet S) (as : List S) : LowerSet S :=
  as.foldl stepIdeal I

@[simp, grind =]
lemma walkIdeal_nil (I : LowerSet S) : walkIdeal I [] = I :=
  rfl

@[simp, grind =]
lemma walkIdeal_cons (I : LowerSet S) (a : S) (as : List S) :
    walkIdeal I (a :: as) = walkIdeal (stepIdeal I a) as :=
  rfl

lemma walkIdeal_append (I : LowerSet S) (as bs : List S) :
    walkIdeal I (as ++ bs) = walkIdeal (walkIdeal I as) bs := by
  induction as generalizing I with
  | nil => rfl
  | cons a as ih => simp [ih]

lemma le_walkIdeal (I : LowerSet S) (as : List S) : I ≤ walkIdeal I as := by
  induction as generalizing I with
  | nil => exact le_rfl
  | cons a as ih => exact le_trans le_sup_left (ih (stepIdeal I a))

/-- Recursive admissibility predicate for an action list `as` starting at ideal `I`. -/
def IsAdmissibleFrom (I : LowerSet S) : List S → Prop
  | [] => True
  | a :: as => a ∈ admissibleAdditions I ∧ IsAdmissibleFrom (stepIdeal I a) as

@[simp, grind =]
lemma isAdmissibleFrom_nil (I : LowerSet S) : IsAdmissibleFrom I [] ↔ True :=
  Iff.rfl

@[simp, grind =]
lemma isAdmissibleFrom_cons (I : LowerSet S) (a : S) (as : List S) :
    IsAdmissibleFrom I (a :: as) ↔
      a ∈ admissibleAdditions I ∧ IsAdmissibleFrom (stepIdeal I a) as :=
  Iff.rfl

lemma isAdmissibleFrom_append (I : LowerSet S) (as bs : List S) :
    IsAdmissibleFrom I (as ++ bs) ↔
      IsAdmissibleFrom I as ∧ IsAdmissibleFrom (walkIdeal I as) bs := by
  induction as generalizing I with
  | nil => simp
  | cons a as ih => simp [ih, and_assoc]

lemma notMem_of_isAdmissibleFrom {I : LowerSet S} {as : List S} (h : IsAdmissibleFrom I as)
    {x : S} (hx : x ∈ as) : x ∉ I := by
  induction as generalizing I with
  | nil => cases hx
  | cons a as ih =>
    rcases h with ⟨ha, has⟩
    rcases List.mem_cons.mp hx with rfl | hx_tail
    · exact ha.1
    · intro hxI
      exact ih has hx_tail ((le_sup_left : I ≤ stepIdeal I a) hxI)

lemma mem_walkIdeal_iff_of_isAdmissibleFrom {I : LowerSet S} {as : List S}
    (h : IsAdmissibleFrom I as) (x : S) :
    x ∈ walkIdeal I as ↔ x ∈ I ∨ x ∈ as := by
  induction as generalizing I with
  | nil => simp
  | cons a as ih =>
    rcases h with ⟨ha, has⟩
    rw [walkIdeal_cons, ih has, stepIdeal_eq_insertAdmissible I a ha,
      mem_insertAdmissible_iff, List.mem_cons]
    tauto

lemma nodup_of_isAdmissibleFrom {I : LowerSet S} {as : List S} (h : IsAdmissibleFrom I as) :
    as.Nodup := by
  induction as generalizing I with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rcases h with ⟨ha, has⟩
    refine List.nodup_cons.mpr ⟨fun ha_tail ↦ ?_, ih has⟩
    have ha_mem : a ∈ stepIdeal I a := by
      rw [stepIdeal_eq_insertAdmissible I a ha, mem_insertAdmissible_iff]
      exact Or.inl rfl
    exact notMem_of_isAdmissibleFrom has ha_tail ha_mem

lemma not_le_getElem_of_isAdmissibleFrom {I : LowerSet S} {as : List S}
    (h : IsAdmissibleFrom I as) {j i : ℕ} (hi : i < as.length) (hji : j < i) :
    ¬ as[i] ≤ as[j] := by
  induction as generalizing I j i with
  | nil => simp at hi
  | cons a as ih =>
    rcases h with ⟨ha, has⟩
    cases j with
    | zero =>
      cases i with
      | zero => cases hji
      | succ i' =>
        intro hle
        have hi' : i' < as.length := Nat.lt_of_succ_lt_succ hi
        have hmem_tail : as[i']'hi' ∈ as := List.getElem_mem hi'
        have hne : as[i']'hi' ≠ a := by
          intro heq
          have ha_mem : a ∈ stepIdeal I a := by
            rw [stepIdeal_eq_insertAdmissible I a ha, mem_insertAdmissible_iff]
            exact Or.inl rfl
          exact notMem_of_isAdmissibleFrom has hmem_tail (heq ▸ ha_mem)
        have hlt : as[i']'hi' < a := lt_of_le_of_ne hle hne
        exact notMem_of_isAdmissibleFrom has hmem_tail
          ((le_sup_left : I ≤ stepIdeal I a) (ha.2 hlt))
    | succ j' =>
      cases i with
      | zero => cases hji
      | succ i' =>
        exact ih has (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hji)

/-- Intermediate states `(I_0, ..., I_L)` generated by an action list `as` starting at `I`. -/
def statesAux (I : LowerSet S) : List S → List (LowerSet S)
  | [] => [I]
  | a :: as => I :: statesAux (stepIdeal I a) as

lemma statesAux_length (I : LowerSet S) (as : List S) :
    (statesAux I as).length = as.length + 1 := by
  induction as generalizing I with
  | nil => rfl
  | cons a as ih => simp [statesAux, ih]

lemma statesAux_head? (I : LowerSet S) (as : List S) :
    (statesAux I as).head? = some I := by
  cases as <;> rfl

lemma statesAux_getLast? (I : LowerSet S) (as : List S) :
    (statesAux I as).getLast? = some (walkIdeal I as) := by
  induction as generalizing I with
  | nil => rfl
  | cons a as ih =>
    simp only [statesAux, walkIdeal_cons]
    cases hs : statesAux (stepIdeal I a) as with
    | nil =>
      have hlen := congr_arg List.length hs
      rw [statesAux_length] at hlen
      simp at hlen
    | cons b bs =>
      rw [List.getLast?_cons_cons, ← hs]
      exact ih (stepIdeal I a)

/-- Admissible edges `(I_l, a_l)` traversed along an admissible action list `as` from `I`. -/
def edgesAux (I : LowerSet S) : (as : List S) → IsAdmissibleFrom I as → List (AdmissibleEdge S)
  | [], _ => []
  | a :: as, h => ⟨I, a, h.1⟩ :: edgesAux (stepIdeal I a) as h.2

lemma edgesAux_length (I : LowerSet S) (as : List S) (h : IsAdmissibleFrom I as) :
    (edgesAux I as h).length = as.length := by
  induction as generalizing I with
  | nil => rfl
  | cons a as ih => simp [edgesAux, ih]

lemma edgesAux_map_act (I : LowerSet S) (as : List S) (h : IsAdmissibleFrom I as) :
    (edgesAux I as h).map AdmissibleEdge.act = as := by
  induction as generalizing I with
  | nil => rfl
  | cons a as ih => simp [edgesAux, ih]

private lemma edgesAux_congr {I₁ I₂ : LowerSet S} (hI : I₁ = I₂)
    (as : List S) (h₁ : IsAdmissibleFrom I₁ as) (h₂ : IsAdmissibleFrom I₂ as) :
    edgesAux I₁ as h₁ = edgesAux I₂ as h₂ := by
  subst hI
  rfl

lemma edgesAux_append (I : LowerSet S) (as bs : List S) (h : IsAdmissibleFrom I (as ++ bs)) :
    edgesAux I (as ++ bs) h =
      edgesAux I as ((isAdmissibleFrom_append I as bs).mp h).1 ++
        edgesAux (walkIdeal I as) bs ((isAdmissibleFrom_append I as bs).mp h).2 := by
  induction as generalizing I with
  | nil => rfl
  | cons a as ih => simp [edgesAux, ih]

private lemma actions_eq_of_statesAux_eq {I : LowerSet S} {as bs : List S}
    (ha : IsAdmissibleFrom I as) (hb : IsAdmissibleFrom I bs)
    (hs : statesAux I as = statesAux I bs) : as = bs := by
  induction as generalizing I bs with
  | nil =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      exfalso
      have hlen := congr_arg List.length hs
      simp [statesAux, statesAux_length] at hlen
  | cons a as ih =>
    cases bs with
    | nil =>
      exfalso
      have hlen := congr_arg List.length hs
      simp [statesAux, statesAux_length] at hlen
    | cons b bs =>
      have htail : statesAux (stepIdeal I a) as = statesAux (stepIdeal I b) bs :=
        (List.cons.inj hs).2
      have hhd :
          (statesAux (stepIdeal I a) as).head? = (statesAux (stepIdeal I b) bs).head? :=
        congr_arg List.head? htail
      rw [statesAux_head?, statesAux_head?] at hhd
      have heq_step : stepIdeal I a = stepIdeal I b := Option.some.inj hhd
      have ha_mem : a ∈ stepIdeal I b := by
        rw [← heq_step, stepIdeal_eq_insertAdmissible I a ha.1, mem_insertAdmissible_iff]
        exact Or.inl rfl
      rw [stepIdeal_eq_insertAdmissible I b hb.1, mem_insertAdmissible_iff] at ha_mem
      have hab : a = b := ha_mem.resolve_right ha.1.1
      subst hab
      congr 1
      exact ih ha.2 hb.2 htail

/-- An admissible path $\gamma = (I_0, \dots, I_L)$ from `I` to `J` in `LowerSet S`,
uniquely represented by its sequence of admissible step additions `actions : List S`. -/
@[ext]
structure AdmissiblePath (I J : LowerSet S) where
  /-- Sequence `a_0, ..., a_{L-1}` of admissible additions along the path. -/
  actions : List S
  /-- Admissibility of each step from the running ideal. -/
  admissible : IsAdmissibleFrom I actions
  /-- Terminal ideal equality `I_L = J`. -/
  end_eq : walkIdeal I actions = J

namespace AdmissiblePath

/-- Length `L` of an admissible path `γ`. -/
def length {I J : LowerSet S} (γ : AdmissiblePath I J) : ℕ :=
  γ.actions.length

/-- Sequence of intermediate lower sets `(I_0, ..., I_L)` visited by `γ`. -/
def states {I J : LowerSet S} (γ : AdmissiblePath I J) : List (LowerSet S) :=
  statesAux I γ.actions

/-- Sequence of admissible edges `(I_l, a_l)` traversed by `γ`. -/
def edges {I J : LowerSet S} (γ : AdmissiblePath I J) : List (AdmissibleEdge S) :=
  edgesAux I γ.actions γ.admissible

lemma length_def {I J : LowerSet S} (γ : AdmissiblePath I J) :
    γ.length = γ.actions.length :=
  rfl

@[simp, grind =]
lemma states_length {I J : LowerSet S} (γ : AdmissiblePath I J) :
    γ.states.length = γ.length + 1 :=
  statesAux_length I γ.actions

@[simp, grind =]
lemma states_head? {I J : LowerSet S} (γ : AdmissiblePath I J) :
    γ.states.head? = some I :=
  statesAux_head? I γ.actions

@[simp, grind =]
lemma states_getLast? {I J : LowerSet S} (γ : AdmissiblePath I J) :
    γ.states.getLast? = some J := by
  rw [states, statesAux_getLast?, γ.end_eq]

@[simp, grind =]
lemma edges_length {I J : LowerSet S} (γ : AdmissiblePath I J) :
    γ.edges.length = γ.length :=
  edgesAux_length I γ.actions γ.admissible

@[simp, grind =]
lemma edges_map_act {I J : LowerSet S} (γ : AdmissiblePath I J) :
    γ.edges.map AdmissibleEdge.act = γ.actions :=
  edgesAux_map_act I γ.actions γ.admissible

theorem eq_of_states_eq {I J : LowerSet S} {γ₁ γ₂ : AdmissiblePath I J}
    (h : γ₁.states = γ₂.states) : γ₁ = γ₂ :=
  AdmissiblePath.ext (actions_eq_of_statesAux_eq γ₁.admissible γ₂.admissible h)

lemma le {I J : LowerSet S} (γ : AdmissiblePath I J) : I ≤ J :=
  γ.end_eq ▸ le_walkIdeal I γ.actions

lemma actions_nodup {I J : LowerSet S} (γ : AdmissiblePath I J) : γ.actions.Nodup :=
  nodup_of_isAdmissibleFrom γ.admissible

@[simp, grind =]
lemma mem_actions_iff {I J : LowerSet S} (γ : AdmissiblePath I J) (x : S) :
    x ∈ γ.actions ↔ x ∈ J ∧ x ∉ I := by
  have hmem := mem_walkIdeal_iff_of_isAdmissibleFrom γ.admissible x
  rw [γ.end_eq] at hmem
  rw [hmem]
  refine ⟨fun hx ↦ ⟨Or.inr hx, notMem_of_isAdmissibleFrom γ.admissible hx⟩, ?_⟩
  rintro ⟨hxI | hx, hxnI⟩
  · exact (hxnI hxI).elim
  · exact hx

/-- The empty admissible path from `I` to `I`. -/
def nil (I : LowerSet S) : AdmissiblePath I I where
  actions := []
  admissible := trivial
  end_eq := rfl

@[simp, grind =]
lemma nil_actions (I : LowerSet S) : (nil I).actions = [] :=
  rfl

@[simp, grind =]
lemma nil_length (I : LowerSet S) : (nil I).length = 0 :=
  rfl

@[simp, grind =]
lemma nil_edges (I : LowerSet S) : (nil I).edges = [] :=
  rfl

@[simp, grind =]
lemma nil_states (I : LowerSet S) : (nil I).states = [I] :=
  rfl

/-- Single-step admissible path associated to an admissible edge `e = (I, a)`. -/
def single (e : AdmissibleEdge S) : AdmissiblePath e.base e.target where
  actions := [e.act]
  admissible := ⟨e.mem_admissible, trivial⟩
  end_eq := stepIdeal_eq_insertAdmissible e.base e.act e.mem_admissible

@[simp, grind =]
lemma single_actions (e : AdmissibleEdge S) : (single e).actions = [e.act] :=
  rfl

@[simp, grind =]
lemma single_length (e : AdmissibleEdge S) : (single e).length = 1 :=
  rfl

@[simp, grind =]
lemma single_edges (e : AdmissibleEdge S) : (single e).edges = [e] :=
  rfl

@[simp, grind =]
lemma single_states (e : AdmissibleEdge S) : (single e).states = [e.base, e.target] := by
  simp [states, statesAux, AdmissibleEdge.target_def,
    stepIdeal_eq_insertAdmissible e.base e.act e.mem_admissible]

/-- Prepending an admissible step `a ∈ admissibleAdditions I` to a path from `I ∪ {a}` to `J`. -/
def cons {I J : LowerSet S} (a : S) (ha : a ∈ admissibleAdditions I)
    (γ : AdmissiblePath (insertAdmissible I a ha) J) : AdmissiblePath I J where
  actions := a :: γ.actions
  admissible := ⟨ha, by simpa [stepIdeal_eq_insertAdmissible I a ha] using γ.admissible⟩
  end_eq := by simpa [stepIdeal_eq_insertAdmissible I a ha] using γ.end_eq

@[simp, grind =]
lemma cons_actions {I J : LowerSet S} (a : S) (ha : a ∈ admissibleAdditions I)
    (γ : AdmissiblePath (insertAdmissible I a ha) J) :
    (cons a ha γ).actions = a :: γ.actions :=
  rfl

@[simp, grind =]
lemma cons_length {I J : LowerSet S} (a : S) (ha : a ∈ admissibleAdditions I)
    (γ : AdmissiblePath (insertAdmissible I a ha) J) :
    (cons a ha γ).length = γ.length + 1 :=
  rfl

@[simp, grind =]
lemma cons_edges {I J : LowerSet S} (a : S) (ha : a ∈ admissibleAdditions I)
    (γ : AdmissiblePath (insertAdmissible I a ha) J) :
    (cons a ha γ).edges = ⟨I, a, ha⟩ :: γ.edges := by
  dsimp [edges, cons, edgesAux]
  congr 1
  exact edgesAux_congr (stepIdeal_eq_insertAdmissible I a ha) γ.actions _ γ.admissible

/-- Concatenation of admissible paths `γ₁ : AdmissiblePath I K` and `γ₂ : AdmissiblePath K J`. -/
def append {I K J : LowerSet S} (γ₁ : AdmissiblePath I K) (γ₂ : AdmissiblePath K J) :
    AdmissiblePath I J where
  actions := γ₁.actions ++ γ₂.actions
  admissible := (isAdmissibleFrom_append I γ₁.actions γ₂.actions).mpr
    ⟨γ₁.admissible, by rw [γ₁.end_eq]; exact γ₂.admissible⟩
  end_eq := by rw [walkIdeal_append, γ₁.end_eq, γ₂.end_eq]

@[simp, grind =]
lemma append_actions {I K J : LowerSet S} (γ₁ : AdmissiblePath I K)
    (γ₂ : AdmissiblePath K J) :
    (γ₁.append γ₂).actions = γ₁.actions ++ γ₂.actions :=
  rfl

@[simp, grind =]
lemma append_length {I K J : LowerSet S} (γ₁ : AdmissiblePath I K)
    (γ₂ : AdmissiblePath K J) :
    (γ₁.append γ₂).length = γ₁.length + γ₂.length :=
  List.length_append

@[simp, grind =]
lemma append_edges {I K J : LowerSet S} (γ₁ : AdmissiblePath I K)
    (γ₂ : AdmissiblePath K J) :
    (γ₁.append γ₂).edges = γ₁.edges ++ γ₂.edges := by
  dsimp [edges, append]
  rw [edgesAux_append]
  congr 1
  exact edgesAux_congr γ₁.end_eq γ₂.actions _ γ₂.admissible

/-- The set $\Gamma_H(I, J)$ of admissible paths from `I` to `J` of length at most `H`. -/
def Bounded (H : ℕ) (I J : LowerSet S) : Type _ :=
  {γ : AdmissiblePath I J // γ.length ≤ H}

/-- The set $\Gamma_H(I) := \bigcup_{J \supseteq I} \Gamma_H(I, J)$ of all admissible paths
starting from `I` of length at most `H`. -/
def BoundedFrom (H : ℕ) (I : LowerSet S) : Type _ :=
  Σ J : LowerSet S, Bounded H I J

end AdmissiblePath

end AdmissiblePath

/-! ### General List Admissibility and Reference Paths -/

section ReferencePath

variable {S : Type*} [PartialOrder S]

/-- Given `K ≤ J`, a duplicate-free list `l` exhausting `J \ K` such that no later element
precedes an earlier element in `S` is admissible from `K` and ends at `J`. -/
theorem isAdmissibleFrom_and_walkIdeal_of_list {K J : LowerSet S} (hKJ : K ≤ J)
    {l : List S} (hnodup : l.Nodup) (hord : l.Pairwise fun u v ↦ ¬ v ≤ u)
    (hmem : ∀ x : S, x ∈ l ↔ x ∈ J ∧ x ∉ K) :
    IsAdmissibleFrom K l ∧ walkIdeal K l = J := by
  induction l generalizing K with
  | nil =>
    refine ⟨trivial, le_antisymm hKJ fun x hxJ ↦ ?_⟩
    by_contra hxK
    exact (List.not_mem_nil (a := x)) ((hmem x).mpr ⟨hxJ, hxK⟩)
  | cons a rest ih =>
    have ha_pair : a ∈ J ∧ a ∉ K := (hmem a).mp List.mem_cons_self
    have ha_adm : a ∈ admissibleAdditions K := by
      refine ⟨ha_pair.2, fun u hua ↦ ?_⟩
      have huJ : u ∈ J := J.lower hua.le ha_pair.1
      by_contra huK
      rcases List.mem_cons.mp ((hmem u).mpr ⟨huJ, huK⟩) with rfl | hu_rest
      · exact hua.ne rfl
      · exact (List.pairwise_cons.mp hord).1 u hu_rest hua.le
    have hK'J : stepIdeal K a ≤ J := by
      rw [stepIdeal_eq_insertAdmissible K a ha_adm]
      intro x hx
      rcases (mem_insertAdmissible_iff K a ha_adm x).mp hx with rfl | hxK
      · exact ha_pair.1
      · exact hKJ hxK
    have hrest_mem : ∀ x : S, x ∈ rest ↔ x ∈ J ∧ x ∉ stepIdeal K a := by
      intro x
      rw [stepIdeal_eq_insertAdmissible K a ha_adm, mem_insertAdmissible_iff, not_or]
      refine ⟨fun hx ↦ ?_, fun ⟨hxJ, hne, hxK⟩ ↦ ?_⟩
      · have hxpair := (hmem x).mp (List.mem_cons_of_mem a hx)
        have hne : x ≠ a := fun heq ↦ (List.nodup_cons.mp hnodup).1 (heq ▸ hx)
        exact ⟨hxpair.1, hne, hxpair.2⟩
      · rcases List.mem_cons.mp ((hmem x).mpr ⟨hxJ, hxK⟩) with rfl | hx_rest
        · exact (hne rfl).elim
        · exact hx_rest
    obtain ⟨hrest_adm, hrest_end⟩ :=
      ih hK'J (List.nodup_cons.mp hnodup).2 (List.pairwise_cons.mp hord).2 hrest_mem
    exact ⟨⟨ha_adm, hrest_adm⟩, hrest_end⟩

variable [Fintype S]

/-- Finite set `J \ I` of elements present in `J` and absent from `I`. -/
noncomputable def sdiffFinset (I J : LowerSet S) : Finset S :=
  let _ : DecidablePred (· ∈ I) := Classical.decPred _
  let _ : DecidablePred (· ∈ J) := Classical.decPred _
  Finset.univ.filter fun x : S ↦ x ∈ J ∧ x ∉ I

@[simp, grind =]
lemma mem_sdiffFinset_iff (I J : LowerSet S) (x : S) :
    x ∈ sdiffFinset I J ↔ x ∈ J ∧ x ∉ I := by
  classical
  simp [sdiffFinset]

/-- Action list of the reference path $\rho_{I,J}$: elements of `J \ I` sorted in increasing
`<_\tau` order. -/
noncomputable def referenceActions (τ : LinearExt S) (I J : LowerSet S) : List S :=
  (sdiffFinset I J).sort τ.le

@[simp, grind =]
lemma mem_referenceActions_iff (τ : LinearExt S) (I J : LowerSet S) (x : S) :
    x ∈ referenceActions τ I J ↔ x ∈ J ∧ x ∉ I := by
  simp [referenceActions]

lemma referenceActions_nodup (τ : LinearExt S) (I J : LowerSet S) :
    (referenceActions τ I J).Nodup :=
  Finset.sort_nodup _ _

lemma referenceActions_pairwise_le (τ : LinearExt S) (I J : LowerSet S) :
    (referenceActions τ I J).Pairwise τ.le :=
  Finset.pairwise_sort _ _

private lemma pairwise_lt_of_pairwise_le_of_nodup (τ : LinearExt S) {l : List S}
    (hnd : l.Nodup) (hle : l.Pairwise τ.le) : l.Pairwise τ.lt := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a as ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha, hnd'⟩
    rcases List.pairwise_cons.mp hle with ⟨hle_a, hle'⟩
    refine List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, ih hnd' hle'⟩
    exact τ.lt_iff_le_and_ne.mpr ⟨hle_a b hb, fun heq ↦ ha (heq ▸ hb)⟩

lemma referenceActions_pairwise_lt (τ : LinearExt S) (I J : LowerSet S) :
    (referenceActions τ I J).Pairwise τ.lt :=
  pairwise_lt_of_pairwise_le_of_nodup τ
    (referenceActions_nodup τ I J) (referenceActions_pairwise_le τ I J)

lemma referenceActions_length (τ : LinearExt S) (I J : LowerSet S) :
    (referenceActions τ I J).length = (sdiffFinset I J).card :=
  Finset.length_sort _

lemma referenceActions_admissible_and_end (τ : LinearExt S) (I J : LowerSet S) (hIJ : I ≤ J) :
    IsAdmissibleFrom I (referenceActions τ I J) ∧
      walkIdeal I (referenceActions τ I J) = J := by
  refine isAdmissibleFrom_and_walkIdeal_of_list hIJ (referenceActions_nodup τ I J) ?_
    (mem_referenceActions_iff τ I J)
  exact (referenceActions_pairwise_lt τ I J).imp fun h ↦ τ.not_le_of_lt h

/-- The reference path $\rho_{I,J} \in \Gamma(I, J)$ adding the elements of `J \ I` in
increasing `<_\tau` order; simultaneously proves admissibility of $\rho_{I,J}$. -/
noncomputable def referencePath (τ : LinearExt S) (I J : LowerSet S) (hIJ : I ≤ J) :
    AdmissiblePath I J where
  actions := referenceActions τ I J
  admissible := (referenceActions_admissible_and_end τ I J hIJ).1
  end_eq := (referenceActions_admissible_and_end τ I J hIJ).2

lemma referencePath_def (τ : LinearExt S) (I J : LowerSet S) (hIJ : I ≤ J) :
    referencePath τ I J hIJ =
      ⟨referenceActions τ I J,
        (referenceActions_admissible_and_end τ I J hIJ).1,
        (referenceActions_admissible_and_end τ I J hIJ).2⟩ :=
  rfl

@[simp, grind =]
lemma referencePath_actions (τ : LinearExt S) (I J : LowerSet S) (hIJ : I ≤ J) :
    (referencePath τ I J hIJ).actions = referenceActions τ I J :=
  rfl

@[simp, grind =]
lemma referencePath_length (τ : LinearExt S) (I J : LowerSet S) (hIJ : I ≤ J) :
    (referencePath τ I J hIJ).length = (sdiffFinset I J).card :=
  referenceActions_length τ I J

@[simp, grind =]
lemma referencePath_self (τ : LinearExt S) (I : LowerSet S) :
    referencePath τ I I le_rfl = AdmissiblePath.nil I := by
  ext1
  have hempty : sdiffFinset I I = ∅ := by
    ext x
    simp
  simp [referenceActions, hempty]

lemma referencePath_actions_pairwise_lt (τ : LinearExt S) (I J : LowerSet S) (hIJ : I ≤ J) :
    (referencePath τ I J hIJ).actions.Pairwise τ.lt :=
  referenceActions_pairwise_lt τ I J

lemma referencePath_single (τ : LinearExt S) (e : AdmissibleEdge S) :
    referencePath τ e.base e.target e.base_lt_target.le = AdmissiblePath.single e := by
  ext1
  have hs : sdiffFinset e.base e.target = {e.act} := by
    ext x
    simp only [mem_sdiffFinset_iff, AdmissibleEdge.mem_target_iff, Finset.mem_singleton]
    refine ⟨fun ⟨hx, hnx⟩ ↦ hx.resolve_right hnx, ?_⟩
    rintro rfl
    exact ⟨Or.inl rfl, e.mem_admissible.1⟩
  simp [referenceActions, hs]

end ReferencePath

/-! ### Edge Fields and Path Valuations -/

section Valuation

/-- An edge field $g : \{(I, a) : I \in J(P),\ a \in \mathcal{A}(I)\} \to \mathbb{R}$. -/
abbrev EdgeField (S : Type*) [PartialOrder S] : Type _ :=
  AdmissibleEdge S → ℝ

variable {S : Type*} [PartialOrder S]

/-- The induced path valuation $V_g(\gamma) := \sum_{\ell=0}^{L-1} g(I_\ell, a_\ell)$. -/
def pathValuation (g : EdgeField S) {I J : LowerSet S} (γ : AdmissiblePath I J) : ℝ :=
  (γ.edges.map g).sum

/-- Definitional unfolding of `pathValuation`. -/
lemma pathValuation_def (g : EdgeField S) {I J : LowerSet S} (γ : AdmissiblePath I J) :
    pathValuation g γ = (γ.edges.map g).sum :=
  rfl

@[simp, grind =]
lemma pathValuation_nil (g : EdgeField S) (I : LowerSet S) :
    pathValuation g (AdmissiblePath.nil I) = 0 :=
  rfl

@[simp, grind =]
lemma pathValuation_single (g : EdgeField S) (e : AdmissibleEdge S) :
    pathValuation g (AdmissiblePath.single e) = g e := by
  simp [pathValuation]

@[simp, grind =]
lemma pathValuation_cons (g : EdgeField S) {I J : LowerSet S} (a : S)
    (ha : a ∈ admissibleAdditions I) (γ : AdmissiblePath (insertAdmissible I a ha) J) :
    pathValuation g (AdmissiblePath.cons a ha γ) = g ⟨I, a, ha⟩ + pathValuation g γ := by
  simp [pathValuation]

@[simp, grind =]
lemma pathValuation_append (g : EdgeField S) {I K J : LowerSet S}
    (γ₁ : AdmissiblePath I K) (γ₂ : AdmissiblePath K J) :
    pathValuation g (γ₁.append γ₂) = pathValuation g γ₁ + pathValuation g γ₂ := by
  simp [pathValuation, List.map_append, List.sum_append]

lemma pathValuation_add (g₁ g₂ : EdgeField S) {I J : LowerSet S} (γ : AdmissiblePath I J) :
    pathValuation (g₁ + g₂) γ = pathValuation g₁ γ + pathValuation g₂ γ := by
  change (γ.edges.map (fun e ↦ g₁ e + g₂ e)).sum =
    (γ.edges.map g₁).sum + (γ.edges.map g₂).sum
  induction γ.edges with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

lemma pathValuation_sub (g₁ g₂ : EdgeField S) {I J : LowerSet S} (γ : AdmissiblePath I J) :
    pathValuation (g₁ - g₂) γ = pathValuation g₁ γ - pathValuation g₂ γ := by
  change (γ.edges.map (fun e ↦ g₁ e - g₂ e)).sum =
    (γ.edges.map g₁).sum - (γ.edges.map g₂).sum
  induction γ.edges with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

lemma pathValuation_smul (c : ℝ) (g : EdgeField S) {I J : LowerSet S}
    (γ : AdmissiblePath I J) :
    pathValuation (c • g) γ = c * pathValuation g γ := by
  change (γ.edges.map (fun e ↦ c * g e)).sum = c * (γ.edges.map g).sum
  induction γ.edges with
  | nil => simp
  | cons e es ih => simp [ih, mul_add]

lemma pathValuation_eq_sum_fin (g : EdgeField S) {I J : LowerSet S} (γ : AdmissiblePath I J) :
    pathValuation g γ = ∑ i : Fin γ.length, g (γ.edges[i]'(by simp)) := by
  rw [pathValuation, ← Fin.sum_univ_fun_getElem]
  exact Fintype.sum_equiv (finCongr γ.edges_length)
    (fun i : Fin γ.edges.length ↦ g (γ.edges[i.1]'i.isLt))
    (fun i : Fin γ.length ↦ g (γ.edges[i.1]'(by simp)))
    fun _ ↦ rfl

end Valuation

/-! ### Linear Extension Bijection (`\Gamma(I, J)` and Linear Extensions of `J \ I`) -/

section LinearExtensionBijection

lemma LinearExt.isLinearExtension {S : Type*} [PartialOrder S] [Fintype S] (τ : LinearExt S) :
    Equiv.IsLinearExtension τ.toEquiv :=
  Equiv.isLinearExtension_iff_monotone_symm.mpr τ.mono_symm

private noncomputable def nodupListEquiv {α : Type*} {l : List α} (hl : l.Nodup) :
    Fin l.length ≃ {x : α // x ∈ l} :=
  Equiv.ofBijective (fun i ↦ ⟨l[i], List.getElem_mem i.isLt⟩)
    ⟨fun _ _ hij ↦ Fin.ext ((List.Nodup.getElem_inj_iff hl).mp (Subtype.ext_iff.mp hij)),
      fun ⟨_, hx⟩ ↦ by
        obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp hx
        exact ⟨⟨i, hi⟩, Subtype.ext hix⟩⟩

/-- Every linear extension `e : Fin m ≃ (J \ I)` induces an admissible action list from `I`
ending at `J`. -/
lemma isAdmissibleFrom_and_walkIdeal_of_linearExt {S : Type*} [PartialOrder S]
    {I J : LowerSet S} (hIJ : I ≤ J)
    {m : ℕ} (e : Fin m ≃ {x : S // x ∈ J ∧ x ∉ I}) (he : Equiv.IsLinearExtension e) :
    let as : List S := (List.finRange m).map fun i ↦ (e i).1
    IsAdmissibleFrom I as ∧ walkIdeal I as = J := by
  intro as
  have hinj : Function.Injective (fun i : Fin m ↦ (e i).1) :=
    Subtype.val_injective.comp e.injective
  have hnd : as.Nodup := (List.nodup_finRange m).map hinj
  have hord : as.Pairwise fun u v ↦ ¬ v ≤ u := by
    refine (List.pairwise_lt_finRange m).map (fun i : Fin m ↦ (e i).1) fun i j hij hle ↦ ?_
    exact not_lt_of_ge (he hle) hij
  have hmem : ∀ x : S, x ∈ as ↔ x ∈ J ∧ x ∉ I := by
    intro x
    simp only [as, List.mem_map, List.mem_finRange, true_and]
    refine ⟨?_, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
    rintro ⟨i, rfl⟩
    exact (e i).2
  exact isAdmissibleFrom_and_walkIdeal_of_list hIJ hnd hord hmem

section PathsAndFin

variable {S : Type*} [PartialOrder S]

lemma AdmissiblePath.length_eq_natCard {I J : LowerSet S} (γ : AdmissiblePath I J) :
    γ.length = Nat.card {x : S // x ∈ J ∧ x ∉ I} := by
  have heq : Fin γ.length ≃ {x : S // x ∈ J ∧ x ∉ I} :=
    (nodupListEquiv γ.actions_nodup).trans
      (Equiv.subtypeEquivRight fun x ↦ γ.mem_actions_iff x)
  rw [← Nat.card_eq_of_bijective heq heq.bijective, Nat.card_fin]

/-- Forward map sending an admissible path `γ ∈ Γ(I, J)` to a linear extension of `J \ I`. -/
noncomputable def admissiblePathToLinearExt {I J : LowerSet S} (γ : AdmissiblePath I J) :
    {e : Fin (Nat.card {x : S // x ∈ J ∧ x ∉ I}) ≃ {x : S // x ∈ J ∧ x ∉ I} //
      Equiv.IsLinearExtension e} :=
  ⟨(finCongr γ.length_eq_natCard.symm).trans
    ((Equiv.ofBijective (fun i : Fin γ.actions.length ↦ ⟨γ.actions[i], List.getElem_mem i.isLt⟩)
        ⟨fun _ _ hij ↦ Fin.ext
            ((List.Nodup.getElem_inj_iff γ.actions_nodup).mp (Subtype.ext_iff.mp hij)),
          fun ⟨_, hx⟩ ↦ by
            obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp hx
            exact ⟨⟨i, hi⟩, Subtype.ext hix⟩⟩).trans
      (Equiv.subtypeEquivRight fun x ↦ γ.mem_actions_iff x)),
   fun i j hij ↦ by
     change (finCongr γ.length_eq_natCard.symm i : Fin γ.length) ≤
       finCongr γ.length_eq_natCard.symm j
     by_contra hlt
     have hji : (finCongr γ.length_eq_natCard.symm j : ℕ) <
         (finCongr γ.length_eq_natCard.symm i : ℕ) := Nat.lt_of_not_ge hlt
     have hij' : γ.actions[(finCongr γ.length_eq_natCard.symm i).1] ≤
         γ.actions[(finCongr γ.length_eq_natCard.symm j).1] := hij
     exact not_le_getElem_of_isAdmissibleFrom γ.admissible
       (finCongr γ.length_eq_natCard.symm i).isLt hji hij'⟩

/-- Inverse map sending a linear extension of `J \ I` to an admissible path in `Γ(I, J)`. -/
noncomputable def linearExtToAdmissiblePath {I J : LowerSet S} (hIJ : I ≤ J)
    (e : {e : Fin (Nat.card {x : S // x ∈ J ∧ x ∉ I}) ≃ {x : S // x ∈ J ∧ x ∉ I} //
      Equiv.IsLinearExtension e}) : AdmissiblePath I J where
  actions := (List.finRange (Nat.card {x : S // x ∈ J ∧ x ∉ I})).map fun i ↦ (e.1 i).1
  admissible := (isAdmissibleFrom_and_walkIdeal_of_linearExt hIJ e.1 e.2).1
  end_eq := (isAdmissibleFrom_and_walkIdeal_of_linearExt hIJ e.1 e.2).2

/-- Canonical bijection between admissible paths $\Gamma(I, J)$ and linear extensions of the
induced poset on $J \setminus I$ (`{x : S // x ∈ J ∧ x ∉ I}`). -/
noncomputable def admissiblePathEquivLinearExt (I J : LowerSet S) (hIJ : I ≤ J) :
    AdmissiblePath I J ≃
      {e : Fin (Nat.card {x : S // x ∈ J ∧ x ∉ I}) ≃ {x : S // x ∈ J ∧ x ∉ I} //
        Equiv.IsLinearExtension e} where
  toFun := admissiblePathToLinearExt
  invFun := linearExtToAdmissiblePath hIJ
  left_inv γ := by
    ext1
    refine List.ext_getElem ?_ fun k hk₁ hk₂ ↦ ?_
    · dsimp only [linearExtToAdmissiblePath]
      rw [List.length_map, List.length_finRange, ← γ.length_eq_natCard, AdmissiblePath.length_def]
    · simp only [linearExtToAdmissiblePath, List.getElem_map, List.getElem_finRange]
      rfl
  right_inv e := by
    refine Subtype.ext (Equiv.ext fun i ↦ Subtype.ext ?_)
    change (linearExtToAdmissiblePath hIJ e).actions[(finCongr _ i).1]'_ = (e.1 i).1
    simp only [linearExtToAdmissiblePath, List.getElem_map, List.getElem_finRange]
    congr 2

lemma admissiblePathEquivLinearExt_apply_val (I J : LowerSet S) (hIJ : I ≤ J)
    (γ : AdmissiblePath I J) (i : Fin (Nat.card {x : S // x ∈ J ∧ x ∉ I})) :
    ((admissiblePathEquivLinearExt I J hIJ γ).1 i).1 =
      γ.actions[i.1]'(by rw [← AdmissiblePath.length_def, γ.length_eq_natCard]; exact i.isLt) :=
  rfl

lemma admissiblePathEquivLinearExt_symm_actions (I J : LowerSet S) (hIJ : I ≤ J)
    (e : {e : Fin (Nat.card {x : S // x ∈ J ∧ x ∉ I}) ≃ {x : S // x ∈ J ∧ x ∉ I} //
      Equiv.IsLinearExtension e}) :
    ((admissiblePathEquivLinearExt I J hIJ).symm e).actions =
      (List.finRange (Nat.card {x : S // x ∈ J ∧ x ∉ I})).map fun i ↦ (e.1 i).1 :=
  rfl

variable [Finite S]

instance AdmissiblePath.instFinite (I J : LowerSet S) : Finite (AdmissiblePath I J) := by
  by_cases hIJ : I ≤ J
  · exact Finite.of_equiv _ (admissiblePathEquivLinearExt I J hIJ).symm
  · have : IsEmpty (AdmissiblePath I J) := ⟨fun γ ↦ hIJ γ.le⟩
    exact inferInstance

noncomputable instance AdmissiblePath.instFintype (I J : LowerSet S) :
    Fintype (AdmissiblePath I J) :=
  Fintype.ofFinite _

instance AdmissiblePath.Bounded.instFinite (H : ℕ) (I J : LowerSet S) :
    Finite (AdmissiblePath.Bounded H I J) :=
  Subtype.finite

noncomputable instance AdmissiblePath.Bounded.instFintype (H : ℕ) (I J : LowerSet S) :
    Fintype (AdmissiblePath.Bounded H I J) :=
  Fintype.ofFinite _

instance AdmissiblePath.BoundedFrom.instFinite (H : ℕ) (I : LowerSet S) :
    Finite (AdmissiblePath.BoundedFrom H I) :=
  inferInstanceAs (Finite (Σ J : LowerSet S, AdmissiblePath.Bounded H I J))

noncomputable instance AdmissiblePath.BoundedFrom.instFintype (H : ℕ) (I : LowerSet S) :
    Fintype (AdmissiblePath.BoundedFrom H I) :=
  Fintype.ofFinite _

/-- There exists an admissible path from `I` to `J` if and only if `I ≤ J`. -/
theorem nonempty_admissiblePath_iff (I J : LowerSet S) :
    Nonempty (AdmissiblePath I J) ↔ I ≤ J := by
  refine ⟨fun ⟨γ⟩ ↦ γ.le, fun hIJ ↦ ?_⟩
  cases nonempty_fintype S
  obtain ⟨τ⟩ := exists_linearExt S
  exact ⟨referencePath τ I J hIJ⟩

end PathsAndFin

end LinearExtensionBijection

/-! ### Concrete Non-Degenerate Witnesses on `Bool × Bool` -/

section Witnesses

/-- Explicit linear extension of the four-element diamond poset `Bool × Bool`:
`(false, false) < (true, false) < (false, true) < (true, true)`. -/
def boolProdLinearExt : LinearExt (Bool × Bool) where
  toEquiv :=
    { toFun := fun
        | 0 => (false, false)
        | 1 => (true, false)
        | 2 => (false, true)
        | 3 => (true, true)
      invFun := fun
        | (false, false) => 0
        | (true, false) => 1
        | (false, true) => 2
        | (true, true) => 3
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun x ↦ by rcases x with ⟨_ | _, _ | _⟩ <;> rfl }
  mono_symm := by decide

private lemma boolProd_lt_iff {a b : Bool} : a < b ↔ a = false ∧ b = true := by
  revert a b; decide

private lemma boolProd_le_iff {a b : Bool} : a ≤ b ↔ a = false ∨ b = true := by
  revert a b; decide

private lemma boolProd_admissible_bot :
    ((false, false) : Bool × Bool) ∈ admissibleAdditions (⊥ : LowerSet (Bool × Bool)) := by
  refine ⟨LowerSet.notMem_bot, fun u hu ↦ ?_⟩
  rcases u with ⟨_ | _, _ | _⟩ <;> simp [Prod.lt_iff, boolProd_lt_iff, boolProd_le_iff] at hu

private lemma boolProd_step0_admissible (a : Bool × Bool)
    (ha : a = (true, false) ∨ a = (false, true)) :
    a ∈ admissibleAdditions
      (insertAdmissible (⊥ : LowerSet (Bool × Bool)) (false, false) boolProd_admissible_bot) := by
  rcases ha with rfl | rfl
  · refine ⟨by simp, fun u hu ↦ ?_⟩
    rcases u with ⟨_ | _, _ | _⟩ <;> simp [Prod.lt_iff, boolProd_lt_iff, boolProd_le_iff] at hu
    simp
  · refine ⟨by simp, fun u hu ↦ ?_⟩
    rcases u with ⟨_ | _, _ | _⟩ <;> simp [Prod.lt_iff, boolProd_lt_iff, boolProd_le_iff] at hu
    simp

/-- Concrete witness on `Bool × Bool`: there exist two distinct admissible paths from `⊥` to `⊤`
taking opposite intermediate branches `(true, false)` vs `(false, true)`, and a concrete edge field
assigning them distinct valuations (`0` vs `1`). -/
theorem boolProd_distinct_paths_witness :
    ∃ (γ₁ γ₂ : AdmissiblePath (⊥ : LowerSet (Bool × Bool)) ⊤)
      (g : EdgeField (Bool × Bool)),
      γ₁ ≠ γ₂ ∧ pathValuation g γ₁ = 0 ∧ pathValuation g γ₂ = 1 := by
  let I₀ : LowerSet (Bool × Bool) := ⊥
  let h₀ : (false, false) ∈ admissibleAdditions I₀ := boolProd_admissible_bot
  let I₁ : LowerSet (Bool × Bool) := insertAdmissible I₀ (false, false) h₀
  let hu : (true, false) ∈ admissibleAdditions I₁ :=
    boolProd_step0_admissible (true, false) (Or.inl rfl)
  let hv : (false, true) ∈ admissibleAdditions I₁ :=
    boolProd_step0_admissible (false, true) (Or.inr rfl)
  let Iu : LowerSet (Bool × Bool) := insertAdmissible I₁ (true, false) hu
  let Iv : LowerSet (Bool × Bool) := insertAdmissible I₁ (false, true) hv
  have huv : ((true, false) : Bool × Bool) ≠ (false, true) := by decide
  let hv_u : (false, true) ∈ admissibleAdditions Iu :=
    mem_admissibleAdditions_insertAdmissible hu hv huv
  let hu_v : (true, false) ∈ admissibleAdditions Iv :=
    mem_admissibleAdditions_insertAdmissible hv hu huv.symm
  let Iuv : LowerSet (Bool × Bool) := insertAdmissible Iu (false, true) hv_u
  let Ivu : LowerSet (Bool × Bool) := insertAdmissible Iv (true, false) hu_v
  have htop_u : (true, true) ∈ admissibleAdditions Iuv := by
    refine ⟨by simp [Iuv, Iu, I₁, I₀], fun x hx ↦ ?_⟩
    rcases x with ⟨_ | _, _ | _⟩ <;>
      simp [Prod.lt_iff, boolProd_lt_iff, boolProd_le_iff] at hx <;>
      simp [Iuv, Iu, I₁]
  have htop_v : (true, true) ∈ admissibleAdditions Ivu := by
    refine ⟨by simp [Ivu, Iv, I₁, I₀], fun x hx ↦ ?_⟩
    rcases x with ⟨_ | _, _ | _⟩ <;>
      simp [Prod.lt_iff, boolProd_lt_iff, boolProd_le_iff] at hx <;>
      simp [Ivu, Iv, I₁]
  have htop_eq_u : insertAdmissible Iuv (true, true) htop_u = ⊤ := by
    ext x
    rcases x with ⟨_ | _, _ | _⟩ <;> simp [Iuv, Iu, I₁]
  have htop_eq_v : insertAdmissible Ivu (true, true) htop_v = ⊤ := by
    ext x
    rcases x with ⟨_ | _, _ | _⟩ <;> simp [Ivu, Iv, I₁]
  let tail₁ : AdmissiblePath Iuv ⊤ :=
    ⟨[(true, true)], ⟨htop_u, trivial⟩,
      (stepIdeal_eq_insertAdmissible Iuv (true, true) htop_u).trans htop_eq_u⟩
  let tail₂ : AdmissiblePath Ivu ⊤ :=
    ⟨[(true, true)], ⟨htop_v, trivial⟩,
      (stepIdeal_eq_insertAdmissible Ivu (true, true) htop_v).trans htop_eq_v⟩
  let γ₁ : AdmissiblePath I₀ ⊤ :=
    AdmissiblePath.cons (false, false) h₀
      (AdmissiblePath.cons (true, false) hu
        (AdmissiblePath.cons (false, true) hv_u tail₁))
  let γ₂ : AdmissiblePath I₀ ⊤ :=
    AdmissiblePath.cons (false, false) h₀
      (AdmissiblePath.cons (false, true) hv
        (AdmissiblePath.cons (true, false) hu_v tail₂))
  classical
  let g : EdgeField (Bool × Bool) :=
    fun e ↦ if e.act = (false, true) ∧ (true, false) ∉ e.base then 1 else 0
  refine ⟨γ₁, γ₂, g, ?_, ?_, ?_⟩
  · intro h
    have hact := congr_arg AdmissiblePath.actions h
    simp [γ₁, γ₂] at hact
  · dsimp only [γ₁]
    rw [pathValuation_cons, pathValuation_cons, pathValuation_cons]
    have htail₁ : pathValuation g tail₁ = 0 := by
      simp [pathValuation, AdmissiblePath.edges, edgesAux, tail₁, g]
    rw [htail₁]
    simp [g]
  · dsimp only [γ₂]
    rw [pathValuation_cons, pathValuation_cons, pathValuation_cons]
    have htail₂ : pathValuation g tail₂ = 0 := by
      simp [pathValuation, AdmissiblePath.edges, edgesAux, tail₂, g]
    rw [htail₂]
    simp [g]

end Witnesses

end Papers.arxiv_2604_26472
