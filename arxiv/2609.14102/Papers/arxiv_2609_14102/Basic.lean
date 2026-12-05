module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Warren Ericson, "On the Number of
   Distinct Topological Bases of a Finite Set of Size $N$", arXiv:2609.14102,
   https://arxiv.org/abs/2609.14102. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.AlexandrovDiscrete
public import Mathlib.Topology.Order.UpperLowerSetTopology
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Equiv.Sum

/-!
# Exact Enumeration of Topological Bases on Finite Sets

Formalizes the definitions, minimal-basis characterization, fiber decomposition, and exact
enumeration formula from Sections 1–3 (together with the empty-set exclusion note in Section 4
and the finite topology–preorder bijection in Section 5.1) of Lars Warren Ericson, *On the
Number of Distinct Topological Bases of a Finite Set of Size $N$* (`arXiv:2609.14102`).

## Main declarations

- `Papers.arxiv_2609_14102.IsBasis`: predicate stating that a family of subsets covers the
  ambient type and satisfies the local basis intersection property.
- `Papers.arxiv_2609_14102.ValidBasis`: subtype of families satisfying `IsBasis`.
- `Papers.arxiv_2609_14102.opensOf`: family of open sets of a topology.
- `Papers.arxiv_2609_14102.minimalOpen` and `Papers.arxiv_2609_14102.minimalBasis`:
  the minimal open neighborhood `nhdsKer {x}` and the canonical minimal basis `{U_x | x ∈ α}`.
- `Papers.arxiv_2609_14102.isBasis_and_generates_iff`: characterization of valid bases
  generating a given finite topology `t` as those satisfying `minimalBasis t ⊆ B ⊆ opensOf t`.
- `Papers.arxiv_2609_14102.fiberEquiv` and `Papers.arxiv_2609_14102.card_fiber`:
  equivalence between the fiber over `t` and `Set (opensOf t \ minimalBasis t)`, yielding
  cardinality `2 ^ ((opensOf t).ncard - (minimalBasis t).ncard)`.
- `Papers.arxiv_2609_14102.card_valid_bases`: exact formula summing fiber cardinalities over
  all topologies on a finite type `α`.
- `Papers.arxiv_2609_14102.two_mul_card_validBasisWithoutEmpty`: excluding `∅` from bases
  halves the total count on any finite type.
- `Papers.arxiv_2609_14102.topologicalSpaceEquivPreorder`: bijection between topologies and
  preorders on any finite type via the specialization preorder and the upper-set topology.

## Source correspondence

-  (Section 1): `IsBasis`,
  `isOpen_generateFrom_iff_exists_sUnion_subset`, `isTopologicalBasis_generateFrom`.
-  (Section 2): `ValidBasis`, `opensOf`, `opensOf_injective`.
-  (Section 3.1): `minimalOpen`, `minimalBasis`,
  `mem_minimalOpen_self`, `minimalOpen_subset_of_isOpen`, `isOpen_minimalOpen`,
  `generateFrom_minimalBasis`.
-  (Section 3.2): `Fiber`, `isBasis_and_generates_iff`.
-  (Section 3.3): `fiberEquiv`, `card_fiber`,
  `card_valid_bases_sum_fiber`, `card_valid_bases`.
-  (Section 4 empty-exclusion remark):
  `ValidBasisWithoutEmpty`, `two_mul_card_validBasisWithoutEmpty`.
-  (Section 5.1): `topologicalSpaceEquivPreorder`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_14102

open Set TopologicalSpace
open scoped BigOperators

section Definitions

variable {α : Type*}

/-- A collection of subsets `B` of `α` is a topological basis if it covers `α` and satisfies
the local intersection property. -/
def IsBasis (B : Set (Set α)) : Prop :=
  (⋃₀ B = univ) ∧
  ∀ ⦃U V⦄, U ∈ B → V ∈ B → ∀ x ∈ U ∩ V, ∃ W ∈ B, x ∈ W ∧ W ⊆ U ∩ V

@[simp]
theorem isBasis_iff {B : Set (Set α)} :
    IsBasis B ↔
      (⋃₀ B = univ) ∧
      ∀ ⦃U V⦄, U ∈ B → V ∈ B → ∀ x ∈ U ∩ V, ∃ W ∈ B, x ∈ W ∧ W ⊆ U ∩ V :=
  Iff.rfl

/-- The subtype of families of subsets of `α` that form a topological basis. -/
abbrev ValidBasis (α : Type*) :=
  { B : Set (Set α) // IsBasis B }

/-- The family of all open sets of a topology `t` on `α`. -/
def opensOf (t : TopologicalSpace α) : Set (Set α) :=
  { U | t.IsOpen U }

@[simp]
theorem mem_opensOf_iff {t : TopologicalSpace α} {U : Set α} :
    U ∈ opensOf t ↔ t.IsOpen U :=
  Iff.rfl

/-- Recovering a topology from its family of open sets is injective. -/
theorem opensOf_injective :
    Function.Injective (opensOf : TopologicalSpace α → Set (Set α)) :=
  leftInverse_generateFrom.injective

/-- Two topologies coincide if and only if they have the same collection of open sets. -/
@[simp]
theorem opensOf_eq_iff {t₁ t₂ : TopologicalSpace α} :
    opensOf t₁ = opensOf t₂ ↔ t₁ = t₂ :=
  opensOf_injective.eq_iff

/-- Scoped decidable equality on `TopologicalSpace α` induced by `opensOf_injective`. -/
noncomputable scoped instance instDecidableEqTopologicalSpace :
    DecidableEq (TopologicalSpace α) :=
  opensOf_injective.decidableEq

/-- Scoped finiteness of `TopologicalSpace α` on a finite type `α`. -/
noncomputable scoped instance instFintypeTopologicalSpace [Fintype α] :
    Fintype (TopologicalSpace α) :=
  Fintype.ofInjective opensOf opensOf_injective

/-- Decidability of `IsBasis` via classical choice. -/
noncomputable scoped instance instDecidablePredIsBasis :
    DecidablePred (IsBasis : Set (Set α) → Prop) :=
  fun _ => Classical.dec _

/-- Finiteness of the set of valid topological bases on a finite type `α`. -/
noncomputable scoped instance instFintypeValidBasis [Fintype α] :
    Fintype (ValidBasis α) :=
  Subtype.fintype _

/-- In a topological space `(α, t)`, the minimal open neighborhood (neighborhoods kernel)
of `x : α`. -/
abbrev minimalOpen (t : TopologicalSpace α) (x : α) : Set α :=
  @nhdsKer α t {x}

/-- The canonical minimal basis `M_T = { U_x | x ∈ α }` of a topology `t`. -/
def minimalBasis (t : TopologicalSpace α) : Set (Set α) :=
  range (minimalOpen t)

@[simp]
theorem mem_minimalBasis_iff {t : TopologicalSpace α} {U : Set α} :
    U ∈ minimalBasis t ↔ ∃ x : α, minimalOpen t x = U :=
  Iff.rfl

/-- Every point `x` lies in its minimal open neighborhood `minimalOpen t x`. -/
theorem mem_minimalOpen_self (t : TopologicalSpace α) (x : α) :
    x ∈ minimalOpen t x :=
  @subset_nhdsKer α t {x} x (mem_singleton x)

/-- Membership in `minimalOpen t x` is equivalent to specialization to `x`. -/
theorem mem_minimalOpen_iff_specializes (t : TopologicalSpace α) (x y : α) :
    y ∈ minimalOpen t x ↔ @Specializes α t y x :=
  @mem_nhdsKer_singleton α t y x

/-- If `U` is `t`-open and contains `x`, then `minimalOpen t x ⊆ U`. -/
theorem minimalOpen_subset_of_isOpen (t : TopologicalSpace α) {x : α} {U : Set α}
    (hU : t.IsOpen U) (hx : x ∈ U) : minimalOpen t x ⊆ U :=
  @nhdsKer_minimal α t {x} U (singleton_subset_iff.mpr hx) hU

/-- Every minimal open neighborhood is nonempty, so `∅` never belongs to `minimalBasis t`. -/
theorem empty_notMem_minimalBasis (t : TopologicalSpace α) :
    (∅ : Set α) ∉ minimalBasis t := by
  rintro ⟨x, hx⟩
  have hmem : x ∈ (∅ : Set α) := hx ▸ mem_minimalOpen_self t x
  exact notMem_empty x hmem

/-- On a finite type, `minimalOpen t x` is open because finite spaces are Alexandrov-discrete. -/
theorem isOpen_minimalOpen [Finite α] (t : TopologicalSpace α) (x : α) :
    t.IsOpen (minimalOpen t x) := by
  let _ := t
  exact isOpen_nhdsKer

/-- Every element of `minimalBasis t` is `t`-open on a finite type. -/
theorem minimalBasis_subset_opens [Finite α] (t : TopologicalSpace α) :
    minimalBasis t ⊆ opensOf t := by
  rintro _ ⟨x, rfl⟩
  exact isOpen_minimalOpen t x

/-- On a finite type, `minimalBasis t` generates `t`. -/
theorem generateFrom_minimalBasis [Finite α] (t : TopologicalSpace α) :
    generateFrom (minimalBasis t) = t := by
  ext U
  constructor
  · intro h
    let _ := t
    induction h with
    | basic s hs =>
      obtain ⟨x, rfl⟩ := hs
      exact isOpen_minimalOpen t x
    | univ => exact isOpen_univ
    | inter _ _ _ _ hs ht => exact hs.inter ht
    | sUnion S _ hS => exact isOpen_sUnion fun s hs => hS s hs
  · intro hU
    have hEq : U = ⋃₀ (minimalOpen t '' U) := by
      ext y
      constructor
      · intro hy
        exact ⟨minimalOpen t y, ⟨y, hy, rfl⟩, mem_minimalOpen_self t y⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, hy⟩
        exact minimalOpen_subset_of_isOpen t hU hx hy
    rw [hEq]
    exact GenerateOpen.sUnion _ fun V hV =>
      let ⟨x, _, hx⟩ := hV
      hx ▸ GenerateOpen.basic _ (mem_range_self x)

end Definitions

section Fibers

variable {α : Type*}

/-- Valid bases that generate the exact topology `t` (the fiber of `generateFrom` over `t`). -/
abbrev Fiber (t : TopologicalSpace α) :=
  { B : ValidBasis α // generateFrom B.1 = t }

/-- Finiteness of each fiber over a topology `t` on a finite type `α`. -/
noncomputable scoped instance instFintypeFiber [Fintype α] (t : TopologicalSpace α) :
    Fintype (Fiber t) :=
  Subtype.fintype _

/-- `IsBasis B` implies Mathlib's `IsTopologicalBasis B` for the generated topology
`generateFrom B`. -/
theorem isTopologicalBasis_generateFrom {B : Set (Set α)} (hB : IsBasis B) :
    @IsTopologicalBasis α (generateFrom B) B := by
  let _ := generateFrom B
  refine ⟨?_, hB.1, rfl⟩
  intro t₁ ht₁ t₂ ht₂ x hx
  exact hB.2 ht₁ ht₂ x hx

/-- When `IsBasis B` holds, a set is open in `generateFrom B` if and only if it is an arbitrary
union of elements of `B`. -/
theorem isOpen_generateFrom_iff_exists_sUnion_subset {B : Set (Set α)} (hB : IsBasis B)
    {U : Set α} :
    (generateFrom B).IsOpen U ↔ ∃ C ⊆ B, U = ⋃₀ C := by
  let _ := generateFrom B
  have hopen : (generateFrom B).IsOpen U ↔ ∀ x ∈ U, ∃ W ∈ B, x ∈ W ∧ W ⊆ U :=
    (isTopologicalBasis_generateFrom hB).isOpen_iff
  rw [hopen]
  constructor
  · intro h
    refine ⟨{ W ∈ B | W ⊆ U }, fun _ hW => hW.1, ?_⟩
    ext x
    simp only [mem_sUnion, mem_ofPred_eq]
    constructor
    · intro hx
      obtain ⟨W, hWB, hxW, hWU⟩ := h x hx
      exact ⟨W, ⟨hWB, hWU⟩, hxW⟩
    · rintro ⟨W, ⟨_, hWU⟩, hxW⟩
      exact hWU hxW
  · rintro ⟨C, hCB, rfl⟩ x ⟨W, hWC, hxW⟩
    exact ⟨W, hCB hWC, hxW, subset_sUnion_of_mem hWC⟩

/-- Characterization of basis fibers on a finite type: a family `B` is a valid basis generating `t`
if and only if `minimalBasis t ⊆ B ⊆ opensOf t`. -/
theorem isBasis_and_generates_iff [Finite α] (t : TopologicalSpace α) (B : Set (Set α)) :
    (IsBasis B ∧ generateFrom B = t) ↔
      (minimalBasis t ⊆ B ∧ B ⊆ opensOf t) := by
  constructor
  · rintro ⟨hB, rfl⟩
    constructor
    · rintro _ ⟨x, rfl⟩
      let _ := generateFrom B
      have hb : IsTopologicalBasis B := isTopologicalBasis_generateFrom hB
      have hx : x ∈ minimalOpen (generateFrom B) x := mem_minimalOpen_self _ x
      have hUo : IsOpen (minimalOpen (generateFrom B) x) := isOpen_minimalOpen _ x
      obtain ⟨W, hW, hxW, hWU⟩ := hb.exists_subset_of_mem_open hx hUo
      have hUW : minimalOpen (generateFrom B) x ⊆ W :=
        minimalOpen_subset_of_isOpen _ (isOpen_generateFrom_of_mem hW) hxW
      rwa [← Subset.antisymm hWU hUW]
    · intro U hU
      exact isOpen_generateFrom_of_mem hU
  · rintro ⟨h_min, h_sub⟩
    constructor
    · constructor
      · ext x
        simp only [mem_sUnion, mem_univ, iff_true]
        exact ⟨minimalOpen t x, h_min ⟨x, rfl⟩, mem_minimalOpen_self t x⟩
      · intro U V hU hV x hx
        refine ⟨minimalOpen t x, h_min ⟨x, rfl⟩, mem_minimalOpen_self t x, ?_⟩
        intro y hy
        exact ⟨minimalOpen_subset_of_isOpen t (h_sub hU) hx.1 hy,
          minimalOpen_subset_of_isOpen t (h_sub hV) hx.2 hy⟩
    · refine le_antisymm ?_ ?_
      · exact (generateFrom_anti h_min).trans (generateFrom_minimalBasis t).le
      · exact le_generateFrom_iff_subset_isOpen.2 h_sub

/-- Equivalence between `Fiber t` and the power set of redundant open sets
`opensOf t \ minimalBasis t`. -/
def fiberEquiv [Finite α] (t : TopologicalSpace α) :
    Fiber t ≃ Set { U : Set α // t.IsOpen U ∧ U ∉ minimalBasis t } where
  toFun B := { U | U.1 ∈ B.1.1 }
  invFun S :=
    let Bset : Set (Set α) := minimalBasis t ∪ (Subtype.val '' S)
    have h : IsBasis Bset ∧ generateFrom Bset = t :=
      (isBasis_and_generates_iff t Bset).2 ⟨subset_union_left, by
        intro U hU
        rcases hU with hM | hS
        · obtain ⟨x, rfl⟩ := hM
          exact isOpen_minimalOpen t x
        · obtain ⟨U', _, rfl⟩ := hS
          exact U'.2.1⟩
    ⟨⟨Bset, h.1⟩, h.2⟩
  left_inv B := by
    have hiff := (isBasis_and_generates_iff t B.1.1).1 ⟨B.1.2, B.2⟩
    refine Subtype.ext (Subtype.ext ?_)
    ext U
    constructor
    · rintro (hM | ⟨U', hU', rfl⟩)
      · exact hiff.1 hM
      · exact hU'
    · intro hU
      by_cases hM : U ∈ minimalBasis t
      · exact Or.inl hM
      · exact Or.inr ⟨⟨U, hiff.2 hU, hM⟩, hU, rfl⟩
  right_inv S := by
    ext U
    constructor
    · intro h
      rcases h with hM | ⟨U', hU', hEq⟩
      · exact (U.2.2 hM).elim
      · exact (Subtype.ext hEq : U' = U) ▸ hU'
    · intro hU
      exact Or.inr ⟨U, hU, rfl⟩

@[simp]
theorem mem_fiberEquiv_iff [Finite α] (t : TopologicalSpace α) (B : Fiber t)
    (U : { U : Set α // t.IsOpen U ∧ U ∉ minimalBasis t }) :
    U ∈ fiberEquiv t B ↔ U.1 ∈ B.1.1 :=
  Iff.rfl

@[simp]
theorem fiberEquiv_symm_val [Finite α] (t : TopologicalSpace α)
    (S : Set { U : Set α // t.IsOpen U ∧ U ∉ minimalBasis t }) :
    ((fiberEquiv t).symm S).1.1 = minimalBasis t ∪ (Subtype.val '' S) := by
  simp [fiberEquiv]

/-- Exact cardinality of a single fiber: `2 ^ (|opensOf t| - |minimalBasis t|)`. -/
theorem card_fiber [Fintype α] (t : TopologicalSpace α) :
    Fintype.card (Fiber t) =
      2 ^ ((opensOf t).ncard - (minimalBasis t).ncard) := by
  classical
  rw [Fintype.card_congr (fiberEquiv t), Fintype.card_set]
  congr 1
  rw [← Nat.card_eq_fintype_card]
  change Nat.card ↥({ U : Set α | t.IsOpen U ∧ U ∉ minimalBasis t }) = _
  rw [Nat.card_coe_set_eq,
    show { U : Set α | t.IsOpen U ∧ U ∉ minimalBasis t } = opensOf t \ minimalBasis t by
      ext U; simp [opensOf]]
  exact ncard_sdiff (minimalBasis_subset_opens t)

/-- Partition of all valid bases into fibers over topologies on `α`. -/
theorem card_valid_bases_sum_fiber [Fintype α] :
    Fintype.card (ValidBasis α) =
      ∑ τ : TopologicalSpace α, Fintype.card (Fiber τ) := by
  rw [← Fintype.card_congr
    (Equiv.sigmaFiberEquiv (fun B : ValidBasis α => generateFrom B.1))]
  rw [Fintype.card_sigma]

/-- Exact enumeration identity for valid topological bases on a finite type `α`:
`#(α) = ∑ τ : TopologicalSpace α, 2 ^ (|opensOf τ| - |minimalBasis τ|)`. -/
theorem card_valid_bases [Fintype α] :
    Fintype.card (ValidBasis α) =
      ∑ τ : TopologicalSpace α,
        2 ^ ((opensOf τ).ncard - (minimalBasis τ).ncard) := by
  rw [card_valid_bases_sum_fiber]
  exact Finset.sum_congr rfl fun τ _ => card_fiber τ

/-- Transport of `IsBasis` along an equivalence of ambient types. -/
theorem isBasis_image_equiv {β : Type*} (e : α ≃ β) {B : Set (Set α)} :
    IsBasis ((fun U => e '' U) '' B) ↔ IsBasis B := by
  constructor
  · rintro ⟨hcov, hinter⟩
    constructor
    · ext x
      have hx : e x ∈ ⋃₀ ((fun U => e '' U) '' B) := hcov ▸ mem_univ (e x)
      rcases hx with ⟨_, ⟨U, hUB, rfl⟩, y, hyU, hyx⟩
      obtain rfl := e.injective hyx
      simpa using ⟨U, hUB, hyU⟩
    · intro U V hU hV x hx
      obtain ⟨W', ⟨W, hWB, rfl⟩, hmem, hsub⟩ :=
        hinter ⟨U, hU, rfl⟩ ⟨V, hV, rfl⟩ (e x) ⟨⟨x, hx.1, rfl⟩, ⟨x, hx.2, rfl⟩⟩
      refine ⟨W, hWB, ?_, ?_⟩
      · rcases hmem with ⟨y, hyW, hyx⟩
        exact e.injective hyx ▸ hyW
      · intro y hyW
        rcases hsub ⟨y, hyW, rfl⟩ with ⟨⟨a, haU, hae⟩, ⟨b, hbV, hbe⟩⟩
        exact ⟨e.injective hae ▸ haU, e.injective hbe ▸ hbV⟩
  · rintro ⟨hcov, hinter⟩
    constructor
    · ext y
      simp only [mem_sUnion, mem_image, mem_univ, iff_true]
      have hx : e.symm y ∈ ⋃₀ B := hcov ▸ mem_univ (e.symm y)
      obtain ⟨U, hUB, hxU⟩ := hx
      exact ⟨e '' U, ⟨U, hUB, rfl⟩, e.symm y, hxU, e.apply_symm_apply y⟩
    · rintro _ _ ⟨U, hUB, rfl⟩ ⟨V, hVB, rfl⟩ y ⟨⟨x₁, hx₁U, hx₁y⟩, ⟨x₂, hx₂V, hx₂y⟩⟩
      obtain rfl : x₁ = x₂ := e.injective (hx₁y.trans hx₂y.symm)
      obtain ⟨W, hWB, hxW, hWUV⟩ := hinter hUB hVB x₁ ⟨hx₁U, hx₂V⟩
      refine ⟨e '' W, ⟨W, hWB, rfl⟩, ⟨x₁, hxW, hx₁y⟩, ?_⟩
      rintro z ⟨w, hwW, rfl⟩
      exact ⟨⟨w, (hWUV hwW).1, rfl⟩, ⟨w, (hWUV hwW).2, rfl⟩⟩

/-- Equivalent finite types have the same number of valid topological bases. -/
theorem card_valid_bases_eq_of_equiv {β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) :
    Fintype.card (ValidBasis α) = Fintype.card (ValidBasis β) := by
  refine Fintype.card_congr ?_
  refine
    { toFun := fun B =>
        ⟨(fun U => e '' U) '' B.1, (isBasis_image_equiv e).2 B.2⟩
      invFun := fun B =>
        ⟨(fun V => e.symm '' V) '' B.1, (isBasis_image_equiv e.symm).2 B.2⟩
      left_inv := fun B => by
        refine Subtype.ext ?_
        ext U
        simp only [mem_image]
        constructor
        · rintro ⟨V, ⟨W, hWB, rfl⟩, rfl⟩
          convert hWB using 1
          ext x
          simp
        · intro hUB
          refine ⟨e '' U, ⟨U, hUB, rfl⟩, ?_⟩
          ext x
          simp
      right_inv := fun B => by
        refine Subtype.ext ?_
        ext V
        simp only [mem_image]
        constructor
        · rintro ⟨U, ⟨W, hWB, rfl⟩, rfl⟩
          convert hWB using 1
          ext y
          simp
        · intro hVB
          refine ⟨e.symm '' V, ⟨V, hVB, rfl⟩, ?_⟩
          ext y
          simp }

/-- Valid bases that exclude the empty set `∅`. -/
abbrev ValidBasisWithoutEmpty (α : Type*) :=
  { B : ValidBasis α // (∅ : Set α) ∉ B.1 }

/-- Finiteness of valid bases excluding `∅` on a finite type `α`. -/
noncomputable scoped instance instFintypeValidBasisWithoutEmpty [Fintype α] :
    Fintype (ValidBasisWithoutEmpty α) :=
  let _ := Classical.decPred (fun B : ValidBasis α => (∅ : Set α) ∉ B.1)
  Subtype.fintype _

private def toggleEmpty [Finite α] (B : ValidBasis α) : ValidBasis α :=
  ⟨symmDiff B.1 {(∅ : Set α)}, by
    have hiff := (isBasis_and_generates_iff (generateFrom B.1) B.1).1 ⟨B.2, rfl⟩
    refine ((isBasis_and_generates_iff (generateFrom B.1) (symmDiff B.1 {∅})).2 ?_).1
    refine ⟨?_, ?_⟩
    · intro U hU
      rw [mem_symmDiff]
      left
      refine ⟨hiff.1 hU, ?_⟩
      rintro rfl
      exact empty_notMem_minimalBasis (generateFrom B.1) hU
    · intro U hU
      rw [mem_symmDiff] at hU
      rcases hU with ⟨hUB, _⟩ | ⟨rfl, _⟩
      · exact hiff.2 hUB
      · exact @isOpen_empty α (generateFrom B.1)⟩

private theorem toggleEmpty_toggleEmpty [Finite α] (B : ValidBasis α) :
    toggleEmpty (toggleEmpty B) = B := by
  refine Subtype.ext ?_
  ext U
  simp [toggleEmpty]

/-- Excluding `∅` from valid bases halves the count on any finite type `α`, since `∅` is open
in every topology and never belongs to `minimalBasis τ`. -/
theorem two_mul_card_validBasisWithoutEmpty [Fintype α] :
    2 * Fintype.card (ValidBasisWithoutEmpty α) = Fintype.card (ValidBasis α) := by
  classical
  let e : ValidBasisWithoutEmpty α ⊕ ValidBasisWithoutEmpty α ≃ ValidBasis α :=
    { toFun := Sum.elim Subtype.val (fun B => toggleEmpty B.1)
      invFun := fun B =>
        if h : (∅ : Set α) ∉ B.1 then
          Sum.inl ⟨B, h⟩
        else
          Sum.inr ⟨toggleEmpty B, by
            simp [toggleEmpty, mem_symmDiff, not_not.mp h]⟩
      left_inv := by
        rintro (B | B)
        · simp [B.2]
        · have hmem : (∅ : Set α) ∈ (toggleEmpty B.1).1 := by
            simp [toggleEmpty, mem_symmDiff, B.2]
          simp [hmem, toggleEmpty_toggleEmpty]
      right_inv := by
        intro B
        by_cases h : (∅ : Set α) ∉ B.1
        · simp [h]
        · simp [h, toggleEmpty_toggleEmpty] }
  rw [← Fintype.card_congr e, Fintype.card_sum, two_mul]

end Fibers

section PreorderBijection

variable {α : Type*}

/-- Two preorders on `α` coincide if and only if they have the same `≤` relation. -/
theorem preorder_ext {p₁ p₂ : Preorder α} (h : ∀ a b : α, p₁.le a b ↔ p₂.le a b) :
    p₁ = p₂ := by
  cases p₁
  cases p₂
  rename_i toLE₁ toLT₁ r₁ t₁ hlt₁ toLE₂ toLT₂ r₂ t₂ hlt₂
  cases toLE₁
  cases toLE₂
  cases toLT₁
  cases toLT₂
  rename_i le₁ le₂ lt₁ lt₂
  have hle : le₁ = le₂ := funext fun a => funext fun b => propext (h a b)
  have hlt : lt₁ = lt₂ := funext fun a => funext fun b =>
    propext (((hlt₁ a b).trans (by
      have h1 : le₁ a b ↔ le₂ a b := h a b
      have h2 : le₁ b a ↔ le₂ b a := h b a
      simp [h1, h2])).trans (hlt₂ a b).symm)
  subst hle
  subst hlt
  rfl

/-- On a finite type, topologies are in canonical bijection with preorders via the
specialization preorder and the upper-set topology. -/
def topologicalSpaceEquivPreorder [Finite α] : TopologicalSpace α ≃ Preorder α where
  toFun t := @specializationPreorder α t
  invFun p := @Topology.upperSet α p
  left_inv t := by
    refine TopologicalSpace.ext ?_
    ext U
    have hspec :
        @IsOpen α t U ↔ ∀ x y : α, @Specializes α t x y → y ∈ U → x ∈ U :=
      @isOpen_iff_forall_specializes α t Finite.toAlexandrovDiscrete U
    change (@IsUpperSet α (@specializationPreorder α t).toLE U) ↔ @IsOpen α t U
    rw [hspec]
    constructor
    · intro h x y hxy hy
      exact h (show (@specializationPreorder α t).le y x from hxy) hy
    · intro h x y hxy hx
      exact h y x hxy hx
  right_inv p := by
    refine preorder_ext fun x y => ?_
    change (@Specializes α (@Topology.upperSet α p) y x) ↔ p.le x y
    rw [@specializes_iff_forall_open α (@Topology.upperSet α p) y x]
    constructor
    · intro h
      have hU : @IsUpperSet α p.toLE { z | p.le x z } :=
        fun a b hab ha => p.le_trans x a b ha hab
      exact h { z | p.le x z } hU (p.le_refl x)
    · intro hxy U hU hx
      exact hU hxy hx

theorem topologicalSpaceEquivPreorder_apply [Finite α] (t : TopologicalSpace α) :
    topologicalSpaceEquivPreorder t = @specializationPreorder α t := by
  simp [topologicalSpaceEquivPreorder]

theorem topologicalSpaceEquivPreorder_symm_apply [Finite α] (p : Preorder α) :
    topologicalSpaceEquivPreorder.symm p = @Topology.upperSet α p := by
  simp [topologicalSpaceEquivPreorder]

@[simp]
theorem topologicalSpaceEquivPreorder_le_iff [Finite α] (t : TopologicalSpace α) (x y : α) :
    (topologicalSpaceEquivPreorder t).le x y ↔ @Specializes α t y x := by
  rw [topologicalSpaceEquivPreorder_apply]
  rfl

@[simp]
theorem isOpen_topologicalSpaceEquivPreorder_symm [Finite α] (p : Preorder α) (U : Set α) :
    (topologicalSpaceEquivPreorder.symm p).IsOpen U ↔ @IsUpperSet α p.toLE U := by
  rw [topologicalSpaceEquivPreorder_symm_apply]
  rfl

/-- Scoped finiteness of `Preorder α` on a finite type `α`. -/
noncomputable scoped instance instFintypePreorder [Fintype α] : Fintype (Preorder α) :=
  Fintype.ofEquiv (TopologicalSpace α) topologicalSpaceEquivPreorder

/-- On a finite type, the number of topologies equals the number of preorders. -/
theorem card_topologicalSpace_eq_card_preorder [Fintype α] :
    Fintype.card (TopologicalSpace α) = Fintype.card (Preorder α) :=
  Fintype.card_congr topologicalSpaceEquivPreorder

end PreorderBijection

end Papers.arxiv_2609_14102
