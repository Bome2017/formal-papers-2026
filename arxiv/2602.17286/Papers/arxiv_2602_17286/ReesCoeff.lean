module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Callum Barber, Nik Ruškuc, "Comparing
   Numbers of Diagonal Subsemigroups and Congruences for Semigroups", arXiv:2602.17286,
   https://arxiv.org/abs/2602.17286. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Logic.Relation
public import PaperLib.Combinatorics.Enumerative.SetoidBell
public import PaperLib.GroupTheory.Semigroup.ReesMatrixCongruence
public import PaperLib.GroupTheory.Semigroup.ReesQuotient
public import Papers.arxiv_2602_17286.Basic
public import Papers.arxiv_2602_17286.ReesDiag

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The DSC Coefficient for Rees Matrix Semigroups: Formulas and Bounds

Evaluation and sharp bounds for the DSC coefficient $\chi(\mathcal{M}[G; I, \Lambda; P])$ of a
finite Rees matrix semigroup, following Section 3 of Barber and Ruškuc (`arXiv:2602.17286`).

The extract identities needed here are imported from
`PaperLib.GroupTheory.Semigroup.ReesMatrixCongruence` (`extract_self_row`, `extract_self_col`,
`extract_mem_normal_symm`, `extract_mul_row`, `extract_mem_normal_mul_col`,
`extract_mem_normal_chain_row`, `extract_mem_normal_chain_col`), and the Bell-number and
reflexive-relation counts are imported from `PaperLib.Combinatorics.Enumerative.SetoidBell`.
Rational realizability is proved in `Papers.arxiv_2602_17286.ReesRealize`. All results are
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2602_17286.dscCoeff_reesMatrix_eq_card_triples`: expression of
  $\chi(\mathcal{M}[G; I, \Lambda; P])$ as the ratio of linked equivalence triples to linked
  reflexive triples.
- `Papers.arxiv_2602_17286.isLinked_iff_left_and_right`: splitting of linking into row and
  column components.
- `Papers.arxiv_2602_17286.isLinked_eqvGen_sSup_left`,
  `Papers.arxiv_2602_17286.isLinked_eqvGen_sSup_right`: preservation of linking under
  equivalence-relation generation.
- `Papers.arxiv_2602_17286.linkedEquivRow`, `Papers.arxiv_2602_17286.linkedEquivCol`,
  `Papers.arxiv_2602_17286.linkedReflRow`, `Papers.arxiv_2602_17286.linkedReflCol`,
  `Papers.arxiv_2602_17286.nonempty_linkedEquivRow`,
  `Papers.arxiv_2602_17286.nonempty_linkedEquivCol`,
  `Papers.arxiv_2602_17286.nonempty_linkedReflRow`,
  `Papers.arxiv_2602_17286.nonempty_linkedReflCol`,
  `Papers.arxiv_2602_17286.dscCoeff_reesMatrix_eq_sum_ratio`,
  `Papers.arxiv_2602_17286.dscCoeff_reesMatrix_eq_finsum_ratio`: sum-of-products formula over
  normal subgroups of `G`.
- `Papers.arxiv_2602_17286.natCard_linkedEquivRow_of_forall_extract_mem`,
  `Papers.arxiv_2602_17286.natCard_linkedEquivCol_of_forall_extract_mem`,
  `Papers.arxiv_2602_17286.natCard_linkedReflRow_of_forall_extract_mem`,
  `Papers.arxiv_2602_17286.natCard_linkedReflCol_of_forall_extract_mem`,
  `Papers.arxiv_2602_17286.natCard_linkedEquivRow_top`,
  `Papers.arxiv_2602_17286.natCard_linkedEquivCol_top`,
  `Papers.arxiv_2602_17286.natCard_linkedReflRow_top`,
  `Papers.arxiv_2602_17286.natCard_linkedReflCol_top`: full-linking counts.
- `Papers.arxiv_2602_17286.dscCoeff_rectangularBand`,
  `Papers.arxiv_2602_17286.reesMatrixToRectangularBandHom`,
  `Papers.arxiv_2602_17286.reesMatrixToRectangularBandHom_apply`,
  `Papers.arxiv_2602_17286.reesMatrixToRectangularBandHom_surjective`: DSC coefficient of a
  rectangular band $I \times \Lambda$ and the canonical surjective projection from a Rees matrix
  semigroup onto $I \times \Lambda$.
- `Papers.arxiv_2602_17286.dscCoeff_reesMatrix_of_card_row_eq_one`,
  `Papers.arxiv_2602_17286.dscCoeff_reesMatrix_of_card_col_eq_one`: degenerate index sets of
  size `1`.
- `Papers.arxiv_2602_17286.div_le_sum_div_sum`, `Papers.arxiv_2602_17286.bell_ratio_le_prod`:
  mediant and Bell-ratio submultiplicativity inequalities.
- `Papers.arxiv_2602_17286.reesMatrix_dscCoeff_bounds`: lower and upper bounds on
  $\chi(\mathcal{M}[G; I, \Lambda; P])$ for fixed finite index sets of size $> 1$.

## Source correspondence

- `Ratio.tex` (`arXiv:2602.17286`):
  - Equation `\label{form of dsc coeff for RM}`: `dscCoeff_reesMatrix_eq_card_triples`.
  - Lemma `\label{Extract Facts}`: imported from
    `PaperLib.GroupTheory.Semigroup.ReesMatrixCongruence` (`extract_self_row`,
    `extract_self_col`, `extract_mem_normal_symm`, `extract_mem_normal_chain_row`,
    `extract_mem_normal_chain_col`).
  - Lemma `\label{Linked equivalence}`: `isLinked_iff_left_and_right`.
  - Lemma `\label{gen implies linked}`: `isLinked_eqvGen_sSup_left`, `isLinked_eqvGen_sSup_right`.
  - Equation `\label{DSC coef form for Rees matrix}`: `linkedEquivRow`, `linkedEquivCol`,
    `linkedReflRow`, `linkedReflCol`, `dscCoeff_reesMatrix_eq_sum_ratio`,
    `dscCoeff_reesMatrix_eq_finsum_ratio`.
  - Equation `\label{N = G case}`, rectangular band formula, and canonical rectangular-band
    homomorphic image (Section 4, closing remarks): `natCard_linkedEquivRow_top`,
    `natCard_linkedEquivCol_top`, `natCard_linkedReflRow_top`, `natCard_linkedReflCol_top`,
    `dscCoeff_rectangularBand`, `reesMatrixToRectangularBandHom`,
    `reesMatrixToRectangularBandHom_surjective`.
  - Remark `\label{index sets have size 1 case}`: `dscCoeff_reesMatrix_of_card_row_eq_one`,
    `dscCoeff_reesMatrix_of_card_col_eq_one`.
  - Lemma `\label{elementary fraction result}`: `div_le_sum_div_sum`.
  - Lemma `\label{Bell number inequality}`: `bell_ratio_le_prod`.
  - Theorem `\label{main theorem section 3}` (Part 1, bounds): `reesMatrix_dscCoeff_bounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_17286

open Semigroup

/-! ### 1. Triple-Ratio Formula and Linking Lemmas -/

/-- The DSC coefficient of a finite Rees matrix semigroup is the ratio of the number of linked
equivalence triples to the number of linked reflexive triples. -/
theorem dscCoeff_reesMatrix_eq_card_triples {G I Λ : Type*} [Group G] [Finite G]
    [Nonempty I] [Nonempty Λ] (P : Λ → I → G) :
    dscCoeff (ReesMatrix G I Λ P) =
      (Nat.card (ReesMatrix.LinkedEquivTriple P) : ℚ) /
        (Nat.card (LinkedReflTriple P) : ℚ) := by
  rw [dscCoeff_def,
    Nat.card_congr (ReesMatrix.conEquivLinkedEquivTriple P),
    Nat.card_congr (diagSubsemigroupEquivLinkedReflTriple (isDSC_of_finite_group G) P)]

/-- A triple `(N, S, T)` is linked if and only if both `(N, S, Δ_Λ)` and `(N, Δ_I, T)` are
linked. -/
theorem isLinked_iff_left_and_right {G I Λ : Type*} [Group G] (P : Λ → I → G)
    (N : Subgroup G) (S : I → I → Prop) (T : Λ → Λ → Prop) :
    ReesMatrix.IsLinked P N S T ↔
      ReesMatrix.IsLinked P N S (· = ·) ∧ ReesMatrix.IsLinked P N (· = ·) T := by
  rw [ReesMatrix.isLinked_iff, ReesMatrix.isLinked_iff, ReesMatrix.isLinked_iff]
  constructor
  · rintro ⟨hS, hT⟩
    refine ⟨⟨hS, ?_⟩, ⟨?_, hT⟩⟩
    · rintro i j l _ rfl; rw [ReesMatrix.extract_self_col]; exact N.one_mem
    · rintro i _ l m rfl; rw [ReesMatrix.extract_self_row]; exact N.one_mem
  · rintro ⟨⟨hS, -⟩, ⟨-, hT⟩⟩; exact ⟨hS, hT⟩

/-- Generating an equivalence relation from a family of row-linked relations preserves linking
with respect to a normal subgroup `N`. -/
theorem isLinked_eqvGen_sSup_left {G I Λ : Type*} [Group G] (P : Λ → I → G)
    (N : Subgroup G) [N.Normal] (R : Set (I → I → Prop))
    (hR : ∀ S ∈ R, ReesMatrix.IsLinked P N S (· = ·)) :
    ReesMatrix.IsLinked P N (Relation.EqvGen fun i j ↦ ∃ S ∈ R, S i j) (· = ·) := by
  rw [ReesMatrix.isLinked_iff]
  refine ⟨fun i j l m hij ↦ ?_, fun i j l _ h ↦ ?_⟩
  · induction hij with
    | rel a b hab =>
      obtain ⟨S, hS, hab⟩ := hab
      exact ((ReesMatrix.isLinked_iff ..).mp (hR S hS)).1 a b l m hab
    | refl a => rw [ReesMatrix.extract_self_row]; exact N.one_mem
    | symm a b _ ih => exact (ReesMatrix.extract_mem_normal_symm ih).2.2
    | trans a b c _ _ ih1 ih2 =>
      rw [← ReesMatrix.extract_mul_row P l m a b c]; exact N.mul_mem ih1 ih2
  · rw [h, ReesMatrix.extract_self_col]; exact N.one_mem

/-- Generating an equivalence relation from a family of column-linked relations preserves linking
with respect to a normal subgroup `N`. -/
theorem isLinked_eqvGen_sSup_right {G I Λ : Type*} [Group G] (P : Λ → I → G)
    (N : Subgroup G) [N.Normal] (R : Set (Λ → Λ → Prop))
    (hR : ∀ T ∈ R, ReesMatrix.IsLinked P N (· = ·) T) :
    ReesMatrix.IsLinked P N (· = ·) (Relation.EqvGen fun l m ↦ ∃ T ∈ R, T l m) := by
  rw [ReesMatrix.isLinked_iff]
  refine ⟨fun i _ l m h ↦ ?_, fun i j l m hlm ↦ ?_⟩
  · rw [h, ReesMatrix.extract_self_row]; exact N.one_mem
  · induction hlm with
    | rel a b hab =>
      obtain ⟨T, hT, hab⟩ := hab
      exact ((ReesMatrix.isLinked_iff ..).mp (hR T hT)).2 i j a b hab
    | refl a => rw [ReesMatrix.extract_self_col]; exact N.one_mem
    | symm a b _ ih => exact (ReesMatrix.extract_mem_normal_symm ih).1
    | trans a b c _ _ ih1 ih2 => exact ReesMatrix.extract_mem_normal_mul_col ih1 ih2

/-! ### 2. Linked Row/Column Relation Sets and the Sum Formula -/

/-- The type of equivalence relations `S` on `I` such that `(N, S, Δ_Λ)` is linked. -/
abbrev linkedEquivRow {G I Λ : Type*} [Group G] (P : Λ → I → G) (N : Subgroup G) : Type _ :=
  {S : Setoid I // ReesMatrix.IsLinked P N S (· = ·)}

/-- The type of equivalence relations `T` on `Λ` such that `(N, Δ_I, T)` is linked. -/
abbrev linkedEquivCol {G I Λ : Type*} [Group G] (P : Λ → I → G) (N : Subgroup G) : Type _ :=
  {T : Setoid Λ // ReesMatrix.IsLinked P N (· = ·) T}

/-- The type of reflexive relations `S` on `I` such that `(N, S, Δ_Λ)` is linked. -/
abbrev linkedReflRow {G I Λ : Type*} [Group G] (P : Λ → I → G) (N : Subgroup G) : Type _ :=
  {S : I → I → Prop // Std.Refl S ∧ ReesMatrix.IsLinked P N S (· = ·)}

/-- The type of reflexive relations `T` on `Λ` such that `(N, Δ_I, T)` is linked. -/
abbrev linkedReflCol {G I Λ : Type*} [Group G] (P : Λ → I → G) (N : Subgroup G) : Type _ :=
  {T : Λ → Λ → Prop // Std.Refl T ∧ ReesMatrix.IsLinked P N (· = ·) T}

private theorem isLinked_eq_eq {G I Λ : Type*} [Group G] (P : Λ → I → G) (N : Subgroup G) :
    ReesMatrix.IsLinked P N (· = ·) (· = ·) :=
  (ReesMatrix.isLinked_iff ..).mpr
    ⟨fun _ _ _ _ h ↦ by subst h; rw [ReesMatrix.extract_self_row]; exact N.one_mem,
      fun _ _ _ _ h ↦ by subst h; rw [ReesMatrix.extract_self_col]; exact N.one_mem⟩

/-- The set of row-linked equivalence relations is always nonempty (it contains equality). -/
theorem nonempty_linkedEquivRow {G I Λ : Type*} [Group G] (P : Λ → I → G)
    (N : Subgroup G) : Nonempty (linkedEquivRow P N) :=
  ⟨⟨⊥, isLinked_eq_eq P N⟩⟩

/-- The set of column-linked equivalence relations is always nonempty (it contains equality). -/
theorem nonempty_linkedEquivCol {G I Λ : Type*} [Group G] (P : Λ → I → G)
    (N : Subgroup G) : Nonempty (linkedEquivCol P N) :=
  ⟨⟨⊥, isLinked_eq_eq P N⟩⟩

/-- The set of row-linked reflexive relations is always nonempty (it contains equality). -/
theorem nonempty_linkedReflRow {G I Λ : Type*} [Group G] (P : Λ → I → G)
    (N : Subgroup G) : Nonempty (linkedReflRow P N) :=
  ⟨⟨(· = ·), ⟨fun _ ↦ rfl⟩, isLinked_eq_eq P N⟩⟩

/-- The set of column-linked reflexive relations is always nonempty (it contains equality). -/
theorem nonempty_linkedReflCol {G I Λ : Type*} [Group G] (P : Λ → I → G)
    (N : Subgroup G) : Nonempty (linkedReflCol P N) :=
  ⟨⟨(· = ·), ⟨fun _ ↦ rfl⟩, isLinked_eq_eq P N⟩⟩

private theorem finite_setoid_of_finite {α : Type*} [Finite α] : Finite (Setoid α) :=
  Finite.of_injective (fun s : Setoid α ↦ (s : α → α → Prop)) fun _ _ h ↦ by
    ext x y; exact iff_of_eq (congrFun (congrFun h x) y)

private theorem finite_subgroup_of_finite {G : Type*} [Group G] [Finite G] :
    Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G ↦ (H : Set G)) SetLike.coe_injective

private def linkedEquivTripleEquivSigma {G I Λ : Type*} [Group G] (P : Λ → I → G) :
    ReesMatrix.LinkedEquivTriple P ≃
      Σ N : {N : Subgroup G // N.Normal}, linkedEquivRow P N.1 × linkedEquivCol P N.1 where
  toFun t :=
    ⟨⟨t.normal, t.isNormal⟩,
      ⟨t.rowRel, ((isLinked_iff_left_and_right P t.normal t.rowRel t.colRel).mp t.linked).1⟩,
      ⟨t.colRel, ((isLinked_iff_left_and_right P t.normal t.rowRel t.colRel).mp t.linked).2⟩⟩
  invFun p :=
    { normal := p.1.1, isNormal := p.1.2, rowRel := p.2.1.1, colRel := p.2.2.1
      linked := (isLinked_iff_left_and_right P p.1.1 p.2.1.1 p.2.2.1).mpr ⟨p.2.1.2, p.2.2.2⟩ }
  left_inv t := by cases t; rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl

private def linkedReflTripleEquivSigma {G I Λ : Type*} [Group G] (P : Λ → I → G) :
    LinkedReflTriple P ≃
      Σ N : {N : Subgroup G // N.Normal}, linkedReflRow P N.1 × linkedReflCol P N.1 where
  toFun t :=
    ⟨⟨t.normal, t.isNormal⟩,
      ⟨t.rowRel, ⟨t.rowRefl⟩,
        ((isLinked_iff_left_and_right P t.normal t.rowRel t.colRel).mp t.linked).1⟩,
      ⟨t.colRel, ⟨t.colRefl⟩,
        ((isLinked_iff_left_and_right P t.normal t.rowRel t.colRel).mp t.linked).2⟩⟩
  invFun p :=
    { normal := p.1.1, isNormal := p.1.2, rowRel := p.2.1.1, rowRefl := p.2.1.2.1.refl
      colRel := p.2.2.1, colRefl := p.2.2.2.1.refl
      linked :=
        (isLinked_iff_left_and_right P p.1.1 p.2.1.1 p.2.2.1).mpr ⟨p.2.1.2.2, p.2.2.2.2⟩ }
  left_inv t := by cases t; rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl

private theorem natCard_sigma_eq_sum {α : Type*} {β : α → Type*} [Fintype α]
    [∀ a, Finite (β a)] :
    Nat.card (Σ a : α, β a) = ∑ a : α, Nat.card (β a) := by
  let _ : ∀ a, Fintype (β a) := fun a ↦ Fintype.ofFinite (β a)
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [Nat.card_eq_fintype_card]

/-- Sum-of-products formula for the DSC coefficient of a finite Rees matrix semigroup over the
normal subgroups of `G`. -/
theorem dscCoeff_reesMatrix_eq_sum_ratio {G I Λ : Type*} [Group G] [Finite G]
    [Finite I] [Nonempty I] [Finite Λ] [Nonempty Λ] (P : Λ → I → G)
    [Fintype {N : Subgroup G // N.Normal}] :
    dscCoeff (ReesMatrix G I Λ P) =
      (∑ N : {N : Subgroup G // N.Normal},
        (Nat.card (linkedEquivRow P N.1) * Nat.card (linkedEquivCol P N.1) : ℚ)) /
      (∑ N : {N : Subgroup G // N.Normal},
        (Nat.card (linkedReflRow P N.1) * Nat.card (linkedReflCol P N.1) : ℚ)) := by
  have : Finite (Setoid I) := finite_setoid_of_finite
  have : Finite (Setoid Λ) := finite_setoid_of_finite
  rw [dscCoeff_reesMatrix_eq_card_triples,
    Nat.card_congr (linkedEquivTripleEquivSigma P),
    Nat.card_congr (linkedReflTripleEquivSigma P),
    natCard_sigma_eq_sum, natCard_sigma_eq_sum]
  simp_rw [Nat.card_prod]
  push_cast
  rfl

/-- Finsum variant of `dscCoeff_reesMatrix_eq_sum_ratio` without an explicit `Fintype` instance
on the normal subgroups of `G`. -/
theorem dscCoeff_reesMatrix_eq_finsum_ratio {G I Λ : Type*} [Group G] [Finite G]
    [Finite I] [Nonempty I] [Finite Λ] [Nonempty Λ] (P : Λ → I → G) :
    dscCoeff (ReesMatrix G I Λ P) =
      (∑ᶠ N : {N : Subgroup G // N.Normal},
        (Nat.card (linkedEquivRow P N.1) * Nat.card (linkedEquivCol P N.1) : ℚ)) /
      (∑ᶠ N : {N : Subgroup G // N.Normal},
        (Nat.card (linkedReflRow P N.1) * Nat.card (linkedReflCol P N.1) : ℚ)) := by
  have : Finite (Subgroup G) := finite_subgroup_of_finite
  let _ : Fintype {N : Subgroup G // N.Normal} := Fintype.ofFinite _
  rw [dscCoeff_reesMatrix_eq_sum_ratio, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]

/-! ### 3. Full-Linking Counts, Rectangular Bands, and Size-One Index Sets -/

/-- When every sandwich-matrix extract lies in `N`, every equivalence relation on `I` is linked,
so the count equals the Bell number `Nat.bell (Nat.card I)`. -/
theorem natCard_linkedEquivRow_of_forall_extract_mem {G I Λ : Type*} [Group G]
    [Finite I] {P : Λ → I → G} {N : Subgroup G}
    (h : ∀ l m i j, ReesMatrix.extract P l m i j ∈ N) :
    Nat.card (linkedEquivRow P N) = Nat.bell (Nat.card I) := by
  have hlink : ∀ S : Setoid I, ReesMatrix.IsLinked P N S (· = ·) := fun S ↦
    (ReesMatrix.isLinked_iff ..).mpr ⟨fun i j l m _ ↦ h l m i j, fun i j l m _ ↦ h l m i j⟩
  rw [Nat.card_congr ⟨Subtype.val, fun S ↦ ⟨S, hlink S⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    Setoid.natCard_eq_bell]

/-- When every sandwich-matrix extract lies in `N`, every equivalence relation on `Λ` is linked,
so the count equals the Bell number `Nat.bell (Nat.card Λ)`. -/
theorem natCard_linkedEquivCol_of_forall_extract_mem {G I Λ : Type*} [Group G]
    [Finite Λ] {P : Λ → I → G} {N : Subgroup G}
    (h : ∀ l m i j, ReesMatrix.extract P l m i j ∈ N) :
    Nat.card (linkedEquivCol P N) = Nat.bell (Nat.card Λ) := by
  have hlink : ∀ T : Setoid Λ, ReesMatrix.IsLinked P N (· = ·) T := fun T ↦
    (ReesMatrix.isLinked_iff ..).mpr ⟨fun i j l m _ ↦ h l m i j, fun i j l m _ ↦ h l m i j⟩
  rw [Nat.card_congr ⟨Subtype.val, fun T ↦ ⟨T, hlink T⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    Setoid.natCard_eq_bell]

/-- When every sandwich-matrix extract lies in `N`, every reflexive relation on `I` is linked,
so the count equals `2 ^ (Nat.card I ^ 2 - Nat.card I)`. -/
theorem natCard_linkedReflRow_of_forall_extract_mem {G I Λ : Type*} [Group G]
    [Finite I] {P : Λ → I → G} {N : Subgroup G}
    (h : ∀ l m i j, ReesMatrix.extract P l m i j ∈ N) :
    Nat.card (linkedReflRow P N) = 2 ^ (Nat.card I ^ 2 - Nat.card I) := by
  have hlink : ∀ S : I → I → Prop, ReesMatrix.IsLinked P N S (· = ·) := fun S ↦
    (ReesMatrix.isLinked_iff ..).mpr ⟨fun i j l m _ ↦ h l m i j, fun i j l m _ ↦ h l m i j⟩
  let e : linkedReflRow P N ≃ {S : I → I → Prop // Std.Refl S} :=
    ⟨fun S ↦ ⟨S.1, S.2.1⟩, fun S ↦ ⟨S.1, S.2, hlink S.1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e, Setoid.natCard_reflexive_eq]

/-- When every sandwich-matrix extract lies in `N`, every reflexive relation on `Λ` is linked,
so the count equals `2 ^ (Nat.card Λ ^ 2 - Nat.card Λ)`. -/
theorem natCard_linkedReflCol_of_forall_extract_mem {G I Λ : Type*} [Group G]
    [Finite Λ] {P : Λ → I → G} {N : Subgroup G}
    (h : ∀ l m i j, ReesMatrix.extract P l m i j ∈ N) :
    Nat.card (linkedReflCol P N) = 2 ^ (Nat.card Λ ^ 2 - Nat.card Λ) := by
  have hlink : ∀ T : Λ → Λ → Prop, ReesMatrix.IsLinked P N (· = ·) T := fun T ↦
    (ReesMatrix.isLinked_iff ..).mpr ⟨fun i j l m _ ↦ h l m i j, fun i j l m _ ↦ h l m i j⟩
  let e : linkedReflCol P N ≃ {T : Λ → Λ → Prop // Std.Refl T} :=
    ⟨fun T ↦ ⟨T.1, T.2.1⟩, fun T ↦ ⟨T.1, T.2, hlink T.1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e, Setoid.natCard_reflexive_eq]

/-- For the improper normal subgroup `N = ⊤`, every equivalence relation on `I` is linked. -/
theorem natCard_linkedEquivRow_top {G I Λ : Type*} [Group G] [Finite I] (P : Λ → I → G) :
    Nat.card (linkedEquivRow P ⊤) = Nat.bell (Nat.card I) :=
  natCard_linkedEquivRow_of_forall_extract_mem fun _ _ _ _ ↦ Subgroup.mem_top _

/-- For the improper normal subgroup `N = ⊤`, every equivalence relation on `Λ` is linked. -/
theorem natCard_linkedEquivCol_top {G I Λ : Type*} [Group G] [Finite Λ] (P : Λ → I → G) :
    Nat.card (linkedEquivCol P ⊤) = Nat.bell (Nat.card Λ) :=
  natCard_linkedEquivCol_of_forall_extract_mem fun _ _ _ _ ↦ Subgroup.mem_top _

/-- For the improper normal subgroup `N = ⊤`, every reflexive relation on `I` is linked. -/
theorem natCard_linkedReflRow_top {G I Λ : Type*} [Group G] [Finite I] (P : Λ → I → G) :
    Nat.card (linkedReflRow P ⊤) = 2 ^ (Nat.card I ^ 2 - Nat.card I) :=
  natCard_linkedReflRow_of_forall_extract_mem fun _ _ _ _ ↦ Subgroup.mem_top _

/-- For the improper normal subgroup `N = ⊤`, every reflexive relation on `Λ` is linked. -/
theorem natCard_linkedReflCol_top {G I Λ : Type*} [Group G] [Finite Λ] (P : Λ → I → G) :
    Nat.card (linkedReflCol P ⊤) = 2 ^ (Nat.card Λ ^ 2 - Nat.card Λ) :=
  natCard_linkedReflCol_of_forall_extract_mem fun _ _ _ _ ↦ Subgroup.mem_top _

private theorem dscCoeff_reesMatrix_of_forall_extract_mem {G I Λ : Type*} [Group G] [Finite G]
    [Finite I] [Nonempty I] [Finite Λ] [Nonempty Λ] (P : Λ → I → G)
    (hext : ∀ (N : Subgroup G) (l m : Λ) (i j : I), ReesMatrix.extract P l m i j ∈ N) :
    dscCoeff (ReesMatrix G I Λ P) =
      (Nat.bell (Nat.card I) * Nat.bell (Nat.card Λ) : ℚ) /
        (2 ^ (Nat.card I ^ 2 - Nat.card I) * 2 ^ (Nat.card Λ ^ 2 - Nat.card Λ)) := by
  have : Finite (Subgroup G) := finite_subgroup_of_finite
  let _ : Fintype {N : Subgroup G // N.Normal} := Fintype.ofFinite _
  rw [dscCoeff_reesMatrix_eq_sum_ratio]
  have hnum : ∀ N : {N : Subgroup G // N.Normal},
      (Nat.card (linkedEquivRow P N.1) * Nat.card (linkedEquivCol P N.1) : ℚ) =
        (Nat.bell (Nat.card I) * Nat.bell (Nat.card Λ) : ℚ) := fun N ↦ by
    rw [natCard_linkedEquivRow_of_forall_extract_mem (hext N.1),
      natCard_linkedEquivCol_of_forall_extract_mem (hext N.1)]
  have hden : ∀ N : {N : Subgroup G // N.Normal},
      (Nat.card (linkedReflRow P N.1) * Nat.card (linkedReflCol P N.1) : ℚ) =
        2 ^ (Nat.card I ^ 2 - Nat.card I) * 2 ^ (Nat.card Λ ^ 2 - Nat.card Λ) := fun N ↦ by
    rw [natCard_linkedReflRow_of_forall_extract_mem (hext N.1),
      natCard_linkedReflCol_of_forall_extract_mem (hext N.1)]
    push_cast; rfl
  simp_rw [hnum, hden, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpos : (0 : ℚ) < Fintype.card {N : Subgroup G // N.Normal} := by
    have : Nonempty {N : Subgroup G // N.Normal} := ⟨⟨⊤, inferInstance⟩⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  exact mul_div_mul_left _ _ (ne_of_gt hpos)

/-- The DSC coefficient of a finite rectangular band `I × Λ`. -/
theorem dscCoeff_rectangularBand {I Λ : Type*} [Finite I] [Nonempty I]
    [Finite Λ] [Nonempty Λ] :
    dscCoeff (Semigroup.LeftZeroSemigroup I × Semigroup.RightZeroSemigroup Λ) =
      (Nat.bell (Nat.card I) * Nat.bell (Nat.card Λ) : ℚ) /
        (2 ^ (Nat.card I ^ 2 - Nat.card I) * 2 ^ (Nat.card Λ ^ 2 - Nat.card Λ)) := by
  let P : Λ → I → Unit := fun _ _ ↦ ()
  let e : (Semigroup.LeftZeroSemigroup I × Semigroup.RightZeroSemigroup Λ) ≃*
      ReesMatrix Unit I Λ P :=
    { toFun := fun p ↦ ⟨p.1.val, (), p.2.val⟩
      invFun := fun x ↦ (⟨x.row⟩, ⟨x.col⟩)
      left_inv := fun ⟨⟨_⟩, ⟨_⟩⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨⟩, _⟩ ↦ rfl
      map_mul' := fun ⟨⟨_⟩, ⟨_⟩⟩ ⟨⟨_⟩, ⟨_⟩⟩ ↦ rfl }
  rw [dscCoeff_eq_of_mulEquiv e]
  exact dscCoeff_reesMatrix_of_forall_extract_mem P fun N _ _ _ _ ↦ N.one_mem

/-- Canonical projection homomorphism from a Rees matrix semigroup `ReesMatrix G I Λ P` onto
the rectangular band `LeftZeroSemigroup I × RightZeroSemigroup Λ`. -/
def reesMatrixToRectangularBandHom {G I Λ : Type*} [Semigroup G] (P : Λ → I → G) :
    ReesMatrix G I Λ P →ₙ*
      Semigroup.LeftZeroSemigroup I × Semigroup.RightZeroSemigroup Λ where
  toFun x := (⟨x.row⟩, ⟨x.col⟩)
  map_mul' _ _ := rfl

/-- Evaluation of `reesMatrixToRectangularBandHom` on an element `x`. -/
@[simp]
theorem reesMatrixToRectangularBandHom_apply {G I Λ : Type*} [Semigroup G]
    (P : Λ → I → G) (x : ReesMatrix G I Λ P) :
    reesMatrixToRectangularBandHom P x = (⟨x.row⟩, ⟨x.col⟩) := by rfl

/-- The rectangular band `I × Λ` is a homomorphic image of `ReesMatrix G I Λ P` whenever `G`
is nonempty. -/
theorem reesMatrixToRectangularBandHom_surjective {G I Λ : Type*} [Semigroup G] [Nonempty G]
    (P : Λ → I → G) :
    Function.Surjective (reesMatrixToRectangularBandHom P) := by
  rintro ⟨⟨i⟩, ⟨l⟩⟩
  obtain ⟨g⟩ := ‹Nonempty G›
  exact ⟨⟨i, g, l⟩, rfl⟩

/-- When the row index set `I` has size `1`, the DSC coefficient of `ReesMatrix G I Λ P` depends
only on the size of `Λ`. -/
theorem dscCoeff_reesMatrix_of_card_row_eq_one {G I Λ : Type*} [Group G] [Finite G]
    [Finite I] [Finite Λ] [Nonempty Λ] (hI : Nat.card I = 1) (P : Λ → I → G) :
    dscCoeff (ReesMatrix G I Λ P) =
      (Nat.bell (Nat.card Λ) : ℚ) / (2 ^ (Nat.card Λ ^ 2 - Nat.card Λ)) := by
  have : Nonempty I := (Nat.card_pos_iff.mp (by omega)).1
  have : Subsingleton I := Finite.card_le_one_iff_subsingleton.mp (by omega)
  rw [dscCoeff_reesMatrix_of_forall_extract_mem P fun N l m i j ↦ by
    rw [Subsingleton.elim i j, ReesMatrix.extract_self_row]; exact N.one_mem, hI, Nat.bell_one]
  simp

/-- When the column index set `Λ` has size `1`, the DSC coefficient of `ReesMatrix G I Λ P`
depends only on the size of `I`. -/
theorem dscCoeff_reesMatrix_of_card_col_eq_one {G I Λ : Type*} [Group G] [Finite G]
    [Finite I] [Nonempty I] [Finite Λ] (hΛ : Nat.card Λ = 1) (P : Λ → I → G) :
    dscCoeff (ReesMatrix G I Λ P) =
      (Nat.bell (Nat.card I) : ℚ) / (2 ^ (Nat.card I ^ 2 - Nat.card I)) := by
  have : Nonempty Λ := (Nat.card_pos_iff.mp (by omega)).1
  have : Subsingleton Λ := Finite.card_le_one_iff_subsingleton.mp (by omega)
  rw [dscCoeff_reesMatrix_of_forall_extract_mem P fun N l m i j ↦ by
    rw [Subsingleton.elim l m, ReesMatrix.extract_self_col]; exact N.one_mem, hΛ, Nat.bell_one]
  simp

/-! ### 4. Mediant and Bell-Ratio Inequalities -/

/-- Mediant lower bound: if a fraction `a i₀ / b i₀` is at most `a i / b i` for every `i ∈ s`,
then it is at most `(∑ i ∈ s, a i) / (∑ i ∈ s, b i)`. -/
theorem div_le_sum_div_sum {ι : Type*} (s : Finset ι) {a b : ι → ℕ} {i₀ : ι}
    (hi₀ : i₀ ∈ s) (hb : ∀ i ∈ s, 0 < b i)
    (hle : ∀ i ∈ s, (a i₀ : ℚ) / (b i₀ : ℚ) ≤ (a i : ℚ) / (b i : ℚ)) :
    (a i₀ : ℚ) / (b i₀ : ℚ) ≤ (∑ i ∈ s, (a i : ℚ)) / (∑ i ∈ s, (b i : ℚ)) := by
  have hb₀ : (0 : ℚ) < b i₀ := Nat.cast_pos.mpr (hb i₀ hi₀)
  have hsum : (0 : ℚ) < ∑ i ∈ s, (b i : ℚ) :=
    Finset.sum_pos (fun i hi ↦ Nat.cast_pos.mpr (hb i hi)) ⟨i₀, hi₀⟩
  rw [div_le_div_iff₀ hb₀ hsum, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi ↦
    (div_le_div_iff₀ hb₀ (Nat.cast_pos.mpr (hb i hi))).mp (hle i hi)

private theorem bell_ratio_add_le (s t : ℕ) :
    (Nat.bell (s + t) : ℚ) / (2 ^ ((s + t) ^ 2 - (s + t)) : ℚ) ≤
      ((Nat.bell s : ℚ) / (2 ^ (s ^ 2 - s) : ℚ)) *
        ((Nat.bell t : ℚ) / (2 ^ (t ^ 2 - t) : ℚ)) := by
  have hs : s ≤ s ^ 2 := by nlinarith
  have ht : t ≤ t ^ 2 := by nlinarith
  have hexp : (s + t) ^ 2 - (s + t) = (s ^ 2 - s) + (t ^ 2 - t) + 2 * (s * t) := by
    have h1 : s ^ 2 - s + s = s ^ 2 := Nat.sub_add_cancel hs
    have h2 : t ^ 2 - t + t = t ^ 2 := Nat.sub_add_cancel ht
    exact Nat.sub_eq_of_eq_add (by nlinarith)
  have hbellQ : (Nat.bell (s + t) : ℚ) ≤
      (Nat.bell s : ℚ) * (Nat.bell t : ℚ) * (2 : ℚ) ^ (2 * (s * t)) := by
    exact_mod_cast (Nat.bell_add_le_mul_two_pow s t).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hexp, pow_add, pow_add]
  have hden1 : (0 : ℚ) < (2 : ℚ) ^ (s ^ 2 - s) := by positivity
  have hden2 : (0 : ℚ) < (2 : ℚ) ^ (t ^ 2 - t) := by positivity
  have hden3 : (0 : ℚ) < (2 : ℚ) ^ (2 * (s * t)) := by positivity
  calc
    (Nat.bell (s + t) : ℚ) /
        ((2 : ℚ) ^ (s ^ 2 - s) * (2 : ℚ) ^ (t ^ 2 - t) * (2 : ℚ) ^ (2 * (s * t)))
      ≤ ((Nat.bell s : ℚ) * (Nat.bell t : ℚ) * (2 : ℚ) ^ (2 * (s * t))) /
          ((2 : ℚ) ^ (s ^ 2 - s) * (2 : ℚ) ^ (t ^ 2 - t) * (2 : ℚ) ^ (2 * (s * t))) :=
        div_le_div_of_nonneg_right hbellQ (by positivity)
    _ = ((Nat.bell s : ℚ) / (2 : ℚ) ^ (s ^ 2 - s)) *
          ((Nat.bell t : ℚ) / (2 : ℚ) ^ (t ^ 2 - t)) := by field_simp

/-- Submultiplicativity of the Bell-to-reflexive ratio `B(n) / 2^(n² - n)` over a partition
`n = ∑ i ∈ s, k i`. -/
theorem bell_ratio_le_prod {ι : Type*} (s : Finset ι) (k : ι → ℕ) :
    (Nat.bell (∑ i ∈ s, k i) : ℚ) / (2 ^ ((∑ i ∈ s, k i) ^ 2 - ∑ i ∈ s, k i) : ℚ) ≤
      ∏ i ∈ s, (Nat.bell (k i) : ℚ) / (2 ^ (k i ^ 2 - k i) : ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (bell_ratio_add_le (k a) (∑ i ∈ s, k i)).trans
      (mul_le_mul_of_nonneg_left ih (by positivity))

/-! ### 5. Bounds on the DSC Coefficient of a Rees Matrix Semigroup -/

private theorem ratio_ge_of_setoid {α : Type*} [Finite α] (σ : Setoid α) :
    (Nat.bell (Nat.card α) : ℚ) / (2 ^ (Nat.card α ^ 2 - Nat.card α) : ℚ) ≤
      (Nat.card {s : Setoid α // s ≤ σ} : ℚ) /
        (Nat.card {r : α → α → Prop // Std.Refl r ∧ ∀ x y, r x y → σ x y} : ℚ) := by
  have : Finite (Quotient σ) := Finite.of_surjective (Quotient.mk σ) Quotient.mk_surjective
  let _ : Fintype (Quotient σ) := Fintype.ofFinite (Quotient σ)
  have hsum : ∑ q : Quotient σ, Nat.card {x : α // Quotient.mk σ x = q} = Nat.card α := by
    let eFib : α ≃ Σ q : Quotient σ, {x : α // Quotient.mk σ x = q} :=
      ⟨fun x ↦ ⟨Quotient.mk σ x, ⟨x, rfl⟩⟩, fun p ↦ p.2.1, fun _ ↦ rfl,
        fun ⟨_, ⟨_, h⟩⟩ ↦ by subst h; rfl⟩
    rw [Nat.card_congr eFib, natCard_sigma_eq_sum]
  rw [Setoid.card_le_eq_prod_bell σ, Setoid.card_reflexive_le_eq_prod σ]
  push_cast
  rw [← Finset.prod_div_distrib]
  simpa [hsum] using bell_ratio_le_prod (Finset.univ : Finset (Quotient σ))
    (fun q ↦ Nat.card {x : α // Quotient.mk σ x = q})

private theorem linkedRow_ratio_ge {G I Λ : Type*} [Group G] [Finite I] (P : Λ → I → G)
    (N : Subgroup G) [N.Normal] :
    (Nat.bell (Nat.card I) : ℚ) / (2 ^ (Nat.card I ^ 2 - Nat.card I) : ℚ) ≤
      (Nat.card (linkedEquivRow P N) : ℚ) / (Nat.card (linkedReflRow P N) : ℚ) := by
  let σ : Setoid I :=
    ⟨Relation.EqvGen fun i j ↦ ∃ S : linkedEquivRow P N, S.1 i j,
      Relation.EqvGen.is_equivalence _⟩
  have hσ : ReesMatrix.IsLinked P N σ (· = ·) := by
    let R : Set (I → I → Prop) := {S | ∃ e : linkedEquivRow P N, S = e.1}
    have hgen := isLinked_eqvGen_sSup_left P N R (by rintro S ⟨e, rfl⟩; exact e.2)
    have heq : (fun i j ↦ ∃ S ∈ R, S i j) = (fun i j ↦ ∃ e : linkedEquivRow P N, e.1 i j) := by
      funext i j
      exact propext ⟨fun ⟨_, ⟨e, rfl⟩, h⟩ ↦ ⟨e, h⟩, fun ⟨e, h⟩ ↦ ⟨e.1, ⟨e, rfl⟩, h⟩⟩
    rw [heq] at hgen
    exact hgen
  let eEquiv : linkedEquivRow P N ≃ {S : Setoid I // S ≤ σ} :=
    ⟨fun S ↦ ⟨S.1, fun i j hij ↦ Relation.EqvGen.rel i j ⟨S, hij⟩⟩,
      fun S ↦ ⟨S.1, (ReesMatrix.isLinked_iff ..).mpr
        ⟨fun i j l m hij ↦ ((ReesMatrix.isLinked_iff ..).mp hσ).1 i j l m (S.2 hij),
          fun i j l m hlm ↦ ((ReesMatrix.isLinked_iff ..).mp hσ).2 i j l m hlm⟩⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eRefl : linkedReflRow P N ≃ {S : I → I → Prop // Std.Refl S ∧ ∀ i j, S i j → σ i j} :=
    ⟨fun S ↦ ⟨S.1, S.2.1, fun i j hij ↦ by
        let Sgen : Setoid I := ⟨Relation.EqvGen S.1, Relation.EqvGen.is_equivalence _⟩
        have hSgen : ReesMatrix.IsLinked P N Sgen (· = ·) := by
          have hgen := isLinked_eqvGen_sSup_left P N {S.1} (by rintro _ rfl; exact S.2.2)
          have heq : (fun a b ↦ ∃ T ∈ ({S.1} : Set (I → I → Prop)), T a b) = S.1 := by
            funext a b; exact propext ⟨fun ⟨_, rfl, h⟩ ↦ h, fun h ↦ ⟨S.1, rfl, h⟩⟩
          rw [heq] at hgen
          exact hgen
        exact Relation.EqvGen.rel i j ⟨⟨Sgen, hSgen⟩, Relation.EqvGen.rel i j hij⟩⟩,
      fun S ↦ ⟨S.1, S.2.1, (ReesMatrix.isLinked_iff ..).mpr
        ⟨fun i j l m hij ↦ ((ReesMatrix.isLinked_iff ..).mp hσ).1 i j l m (S.2.2 i j hij),
          fun i j l m hlm ↦ ((ReesMatrix.isLinked_iff ..).mp hσ).2 i j l m hlm⟩⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr eEquiv, Nat.card_congr eRefl]
  exact ratio_ge_of_setoid σ

private theorem linkedCol_ratio_ge {G I Λ : Type*} [Group G] [Finite Λ] (P : Λ → I → G)
    (N : Subgroup G) [N.Normal] :
    (Nat.bell (Nat.card Λ) : ℚ) / (2 ^ (Nat.card Λ ^ 2 - Nat.card Λ) : ℚ) ≤
      (Nat.card (linkedEquivCol P N) : ℚ) / (Nat.card (linkedReflCol P N) : ℚ) := by
  let τ : Setoid Λ :=
    ⟨Relation.EqvGen fun l m ↦ ∃ T : linkedEquivCol P N, T.1 l m,
      Relation.EqvGen.is_equivalence _⟩
  have hτ : ReesMatrix.IsLinked P N (· = ·) τ := by
    let R : Set (Λ → Λ → Prop) := {T | ∃ e : linkedEquivCol P N, T = e.1}
    have hgen := isLinked_eqvGen_sSup_right P N R (by rintro T ⟨e, rfl⟩; exact e.2)
    have heq : (fun l m ↦ ∃ T ∈ R, T l m) = (fun l m ↦ ∃ e : linkedEquivCol P N, e.1 l m) := by
      funext l m
      exact propext ⟨fun ⟨_, ⟨e, rfl⟩, h⟩ ↦ ⟨e, h⟩, fun ⟨e, h⟩ ↦ ⟨e.1, ⟨e, rfl⟩, h⟩⟩
    rw [heq] at hgen
    exact hgen
  let eEquiv : linkedEquivCol P N ≃ {T : Setoid Λ // T ≤ τ} :=
    ⟨fun T ↦ ⟨T.1, fun l m hlm ↦ Relation.EqvGen.rel l m ⟨T, hlm⟩⟩,
      fun T ↦ ⟨T.1, (ReesMatrix.isLinked_iff ..).mpr
        ⟨fun i j l m hij ↦ ((ReesMatrix.isLinked_iff ..).mp hτ).1 i j l m hij,
          fun i j l m hlm ↦ ((ReesMatrix.isLinked_iff ..).mp hτ).2 i j l m (T.2 hlm)⟩⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eRefl : linkedReflCol P N ≃ {T : Λ → Λ → Prop // Std.Refl T ∧ ∀ l m, T l m → τ l m} :=
    ⟨fun T ↦ ⟨T.1, T.2.1, fun l m hlm ↦ by
        let Tgen : Setoid Λ := ⟨Relation.EqvGen T.1, Relation.EqvGen.is_equivalence _⟩
        have hTgen : ReesMatrix.IsLinked P N (· = ·) Tgen := by
          have hgen := isLinked_eqvGen_sSup_right P N {T.1} (by rintro _ rfl; exact T.2.2)
          have heq : (fun a b ↦ ∃ U ∈ ({T.1} : Set (Λ → Λ → Prop)), U a b) = T.1 := by
            funext a b; exact propext ⟨fun ⟨_, rfl, h⟩ ↦ h, fun h ↦ ⟨T.1, rfl, h⟩⟩
          rw [heq] at hgen
          exact hgen
        exact Relation.EqvGen.rel l m ⟨⟨Tgen, hTgen⟩, Relation.EqvGen.rel l m hlm⟩⟩,
      fun T ↦ ⟨T.1, T.2.1, (ReesMatrix.isLinked_iff ..).mpr
        ⟨fun i j l m hij ↦ ((ReesMatrix.isLinked_iff ..).mp hτ).1 i j l m hij,
          fun i j l m hlm ↦ ((ReesMatrix.isLinked_iff ..).mp hτ).2 i j l m (T.2.2 l m hlm)⟩⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr eEquiv, Nat.card_congr eRefl]
  exact ratio_ge_of_setoid τ

private theorem reesMatrix_not_isGroupSemigroup {G I Λ : Type*} [Group G]
    [Nontrivial I] [Nonempty Λ] (P : Λ → I → G) :
    ¬ IsGroupSemigroup (ReesMatrix G I Λ P) := by
  intro h
  rw [isGroupSemigroup_def, Semigroup.isSubgroupSet_iff] at h
  obtain ⟨e, -, -, hid, -, hinv⟩ := h
  obtain ⟨i₁, i₂, hne⟩ := exists_pair_ne I
  obtain ⟨l⟩ := ‹Nonempty Λ›
  let e₁ : ReesMatrix G I Λ P := ⟨i₁, (P l i₁)⁻¹, l⟩
  let e₂ : ReesMatrix G I Λ P := ⟨i₂, (P l i₂)⁻¹, l⟩
  have he₁ : e₁ * e₁ = e₁ := by simp [e₁]
  have he₂ : e₂ * e₂ = e₂ := by simp [e₂]
  have hidem : ∀ x : ReesMatrix G I Λ P, x * x = x → x = e := fun x hx ↦ by
    obtain ⟨y, -, -, hyx⟩ := hinv x (Set.mem_univ x)
    calc
      x = e * x := (hid x (Set.mem_univ x)).1.symm
      _ = (y * x) * x := by rw [hyx]
      _ = y * (x * x) := mul_assoc y x x
      _ = y * x := by rw [hx]
      _ = e := hyx
  exact hne (congrArg ReesMatrix.row ((hidem e₁ he₁).trans (hidem e₂ he₂).symm))

/-- For finite index sets `I` and `Λ` of size strictly greater than `1`, the DSC coefficient of
any finite Rees matrix semigroup `ReesMatrix G I Λ P` lies in the half-open interval
`[B(|I|) B(|Λ|) / (2^(|I|² - |I|) 2^(|Λ|² - |Λ|)), 1)`. -/
theorem reesMatrix_dscCoeff_bounds {G I Λ : Type*} [Group G] [Finite G]
    [Finite I] [Finite Λ] (ha : 1 < Nat.card I) (hb : 1 < Nat.card Λ) (P : Λ → I → G) :
    ((Nat.bell (Nat.card I) * Nat.bell (Nat.card Λ) : ℚ) /
      ((2 ^ (Nat.card I ^ 2 - Nat.card I) * 2 ^ (Nat.card Λ ^ 2 - Nat.card Λ) : ℕ) : ℚ)) ≤
      dscCoeff (ReesMatrix G I Λ P) ∧ dscCoeff (ReesMatrix G I Λ P) < 1 := by
  have : Nonempty I := (Nat.card_pos_iff.mp (by omega)).1
  have : Nonempty Λ := (Nat.card_pos_iff.mp (by omega)).1
  have : Nontrivial I := Finite.one_lt_card_iff_nontrivial.mp ha
  constructor
  · have : Finite (Subgroup G) := finite_subgroup_of_finite
    let _ : Fintype {N : Subgroup G // N.Normal} := Fintype.ofFinite _
    rw [dscCoeff_reesMatrix_eq_sum_ratio]
    let topN : {N : Subgroup G // N.Normal} := ⟨⊤, inferInstance⟩
    let a : {N : Subgroup G // N.Normal} → ℕ :=
      fun N ↦ Nat.card (linkedEquivRow P N.1) * Nat.card (linkedEquivCol P N.1)
    let b : {N : Subgroup G // N.Normal} → ℕ :=
      fun N ↦ Nat.card (linkedReflRow P N.1) * Nat.card (linkedReflCol P N.1)
    have htop : (a topN : ℚ) / (b topN : ℚ) =
        (Nat.bell (Nat.card I) * Nat.bell (Nat.card Λ) : ℚ) /
          ((2 ^ (Nat.card I ^ 2 - Nat.card I) *
            2 ^ (Nat.card Λ ^ 2 - Nat.card Λ) : ℕ) : ℚ) := by
      simp only [a, b, topN, natCard_linkedEquivRow_top, natCard_linkedEquivCol_top,
        natCard_linkedReflRow_top, natCard_linkedReflCol_top]
      push_cast; rfl
    have hmed := div_le_sum_div_sum (Finset.univ : Finset {N : Subgroup G // N.Normal})
      (a := a) (b := b) (i₀ := topN) (Finset.mem_univ topN)
      (fun N _ ↦ by
        have := nonempty_linkedReflRow P N.1
        have := nonempty_linkedReflCol P N.1
        exact Nat.mul_pos Nat.card_pos Nat.card_pos)
      (fun N _ ↦ by
        rw [htop]
        have : N.1.Normal := N.2
        have hmul := mul_le_mul (linkedRow_ratio_ge P N.1) (linkedCol_ratio_ge P N.1)
          (by positivity) (by positivity)
        have h1 : ((Nat.bell (Nat.card I) * Nat.bell (Nat.card Λ) : ℚ) /
            ((2 ^ (Nat.card I ^ 2 - Nat.card I) *
              2 ^ (Nat.card Λ ^ 2 - Nat.card Λ) : ℕ) : ℚ)) =
            ((Nat.bell (Nat.card I) : ℚ) / (2 ^ (Nat.card I ^ 2 - Nat.card I) : ℚ)) *
            ((Nat.bell (Nat.card Λ) : ℚ) / (2 ^ (Nat.card Λ ^ 2 - Nat.card Λ) : ℚ)) := by
          push_cast; ring
        have h2 : (a N : ℚ) / (b N : ℚ) =
            ((Nat.card (linkedEquivRow P N.1) : ℚ) / (Nat.card (linkedReflRow P N.1) : ℚ)) *
            ((Nat.card (linkedEquivCol P N.1) : ℚ) / (Nat.card (linkedReflCol P N.1) : ℚ)) := by
          simp only [a, b]; push_cast; ring
        rw [h1, h2]; exact hmul)
    rw [htop] at hmed
    simpa only [a, b, Nat.cast_mul] using hmed
  · refine lt_of_le_of_ne (dscCoeff_le_one (ReesMatrix G I Λ P)) fun heq ↦ ?_
    exact reesMatrix_not_isGroupSemigroup P
      ((dscCoeff_eq_one_iff_isGroupSemigroup (S := ReesMatrix G I Λ P)).mp heq)

end Papers.arxiv_2602_17286
