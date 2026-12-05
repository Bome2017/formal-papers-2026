module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxian Dong, Jianxi Mao, "Engel's Interval
   Packing Problem in the Boolean Lattice", arXiv:2607.04794, https://arxiv.org/abs/2607.04794.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_04794/README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boolean Lattice Subposets and Interval Packing Numbers

Foundational definitions and elementary bounds from Section 1 of Yuxian Dong and Jianxi Mao,
*Engel's Interval Packing Problem in the Boolean Lattice* (`arXiv:2607.04794`).

## Main declarations

- `booleanSlicePoset`: the subposet $\mathcal{P}_{\alpha; \ell, u}$ of sets of cardinality in
  $[\ell, u]$.
- `IsMaximalInterval`, `isMaximalInterval_iff_maximal_in_slice`: maximal intervals $[A, B]$ in
  $\mathcal{P}_{\alpha; \ell, u}$ with $|A| = \ell$, $|B| = u$, and $A \subseteq B$.
- `IsIntervalPacking`, `intervalPackingNum`: pairwise disjoint families of maximal intervals in
  $\mathcal{P}_{\alpha; \ell, u}$ and the interval packing number $\nu_{\alpha; \ell, u}$.
- `intervalPackingNum_le_choose`, `intervalPackingNum_compl`, `intervalPackingNum_lift_fin`:
  elementary upper bound $\nu_{n; \ell, u} \le \binom{n}{\ell}$, complementation duality, and
  ground-set lifting monotonicity.
- `mul_choose_le_choose_succ_of_intervalPackingNum_eq`,
  `le_bound_of_intervalPackingNum_eq`, `lt_sub_and_choose_le_of_bound`: necessary conditions for
  $\nu_{n; \ell, u} = \binom{n}{\ell}$.

## Source correspondence

- `Engel_s_interval_packing_problems.tex`: Section 1 (lines 68–107).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_04794

section PosetAndIntervals

variable {α : Type*}

/-- The subposet $\mathcal{P}_{\alpha; \ell, u} = \{X \subseteq \alpha : \ell \le |X| \le u\}$
of the Boolean lattice on `α`, ordered by inclusion. -/
def booleanSlicePoset (α : Type*) [Fintype α] (ℓ u : ℕ) :
    Finset (Finset α) :=
  Finset.univ.filter fun X ↦ ℓ ≤ X.card ∧ X.card ≤ u

/-- Definitional unfolding of `booleanSlicePoset`. -/
theorem booleanSlicePoset_def (α : Type*) [Fintype α] (ℓ u : ℕ) :
    booleanSlicePoset α ℓ u = Finset.univ.filter fun X ↦ ℓ ≤ X.card ∧ X.card ≤ u := by
  rfl

/-- Membership characterization for `booleanSlicePoset`. -/
@[simp]
theorem mem_booleanSlicePoset {α : Type*} [Fintype α] {ℓ u : ℕ}
    {X : Finset α} : X ∈ booleanSlicePoset α ℓ u ↔ ℓ ≤ X.card ∧ X.card ≤ u := by
  simp [booleanSlicePoset]

/-- A finite family of subsets `I : Finset (Finset α)` is a *maximal interval* in
$\mathcal{P}_{\alpha; \ell, u}$ if `I = Finset.Icc A B` for some `A ⊆ B` with `A.card = ℓ` and
`B.card = u`. -/
def IsMaximalInterval [DecidableEq α] (ℓ u : ℕ) (I : Finset (Finset α)) : Prop :=
  ∃ A B : Finset α, A ⊆ B ∧ A.card = ℓ ∧ B.card = u ∧ I = Finset.Icc A B

/-- Definitional characterization of `IsMaximalInterval`. -/
theorem isMaximalInterval_def [DecidableEq α] (ℓ u : ℕ) (I : Finset (Finset α)) :
    IsMaximalInterval ℓ u I ↔
      ∃ A B : Finset α, A ⊆ B ∧ A.card = ℓ ∧ B.card = u ∧ I = Finset.Icc A B :=
  Iff.rfl

/-- Characterization of `IsMaximalInterval`. -/
@[simp]
theorem isMaximalInterval_iff [DecidableEq α] {ℓ u : ℕ} {I : Finset (Finset α)} :
    IsMaximalInterval ℓ u I ↔
      ∃ A B : Finset α, A ⊆ B ∧ A.card = ℓ ∧ B.card = u ∧ I = Finset.Icc A B :=
  Iff.rfl

/-- Every `IsMaximalInterval ℓ u I` is nonempty. -/
theorem IsMaximalInterval.nonempty [DecidableEq α] {ℓ u : ℕ} {I : Finset (Finset α)}
    (hI : IsMaximalInterval ℓ u I) : I.Nonempty := by
  rcases hI with ⟨A, B, hAB, _, _, rfl⟩
  exact Finset.nonempty_Icc.mpr hAB

/-- Every set in `I : IsMaximalInterval ℓ u I` belongs to `booleanSlicePoset α ℓ u`. -/
theorem IsMaximalInterval.subset_booleanSlicePoset [Fintype α] [DecidableEq α] {ℓ u : ℕ}
    {I : Finset (Finset α)} (hI : IsMaximalInterval ℓ u I) :
    I ⊆ booleanSlicePoset α ℓ u := by
  rcases hI with ⟨A, B, _, hA, hB, rfl⟩
  intro X hX
  rw [Finset.mem_Icc] at hX
  exact mem_booleanSlicePoset.mpr
    ⟨hA ▸ Finset.card_le_card hX.1, hB ▸ Finset.card_le_card hX.2⟩

/-- In a nonempty interval `Finset.Icc A B`, the endpoints `A` and `B` are uniquely determined. -/
theorem eq_endpoints_of_Icc_eq [DecidableEq α] {A₁ B₁ A₂ B₂ : Finset α}
    (h₁ : A₁ ⊆ B₁) (h₂ : A₂ ⊆ B₂) (heq : Finset.Icc A₁ B₁ = Finset.Icc A₂ B₂) :
    A₁ = A₂ ∧ B₁ = B₂ := by
  have hA₁ : A₁ ∈ Finset.Icc A₂ B₂ := heq ▸ Finset.left_mem_Icc.mpr h₁
  have hA₂ : A₂ ∈ Finset.Icc A₁ B₁ := heq.symm ▸ Finset.left_mem_Icc.mpr h₂
  have hB₁ : B₁ ∈ Finset.Icc A₂ B₂ := heq ▸ Finset.right_mem_Icc.mpr h₁
  have hB₂ : B₂ ∈ Finset.Icc A₁ B₁ := heq.symm ▸ Finset.right_mem_Icc.mpr h₂
  rw [Finset.mem_Icc] at hA₁ hA₂ hB₁ hB₂
  exact ⟨Finset.Subset.antisymm hA₂.1 hA₁.1, Finset.Subset.antisymm hB₁.2 hB₂.2⟩

/-- For `ℓ ≤ u ≤ Fintype.card α`, an interval `Finset.Icc A B` with `A, B ∈ booleanSlicePoset α ℓ u`
and `A ⊆ B` is maximal among inclusion-ordered intervals in `booleanSlicePoset α ℓ u` if and only
if `A.card = ℓ` and `B.card = u`. -/
theorem isMaximalInterval_iff_maximal_in_slice [Fintype α] [DecidableEq α] {ℓ u : ℕ}
    (hlu : ℓ ≤ u) (hun : u ≤ Fintype.card α) {I : Finset (Finset α)} :
    IsMaximalInterval ℓ u I ↔
      (∃ A B : Finset α, A ∈ booleanSlicePoset α ℓ u ∧ B ∈ booleanSlicePoset α ℓ u ∧
        A ⊆ B ∧ I = Finset.Icc A B) ∧
      ∀ A' B' : Finset α, A' ∈ booleanSlicePoset α ℓ u → B' ∈ booleanSlicePoset α ℓ u →
        A' ⊆ B' → I ⊆ Finset.Icc A' B' → Finset.Icc A' B' = I := by
  constructor
  · rintro ⟨A, B, hAB, hA, hB, rfl⟩
    refine ⟨⟨A, B, mem_booleanSlicePoset.mpr ⟨hA.ge, hA.le.trans hlu⟩,
      mem_booleanSlicePoset.mpr ⟨hlu.trans hB.ge, hB.le⟩, hAB, rfl⟩, ?_⟩
    intro A' B' hA' hB' _ hsub
    rw [mem_booleanSlicePoset] at hA' hB'
    have hmemA : A ∈ Finset.Icc A' B' := hsub (Finset.left_mem_Icc.mpr hAB)
    have hmemB : B ∈ Finset.Icc A' B' := hsub (Finset.right_mem_Icc.mpr hAB)
    rw [Finset.mem_Icc] at hmemA hmemB
    have hA'A : A' = A := Finset.eq_of_subset_of_card_le hmemA.1 (by omega)
    have hBB' : B = B' := Finset.eq_of_subset_of_card_le hmemB.2 (by omega)
    subst hA'A hBB'
    rfl
  · rintro ⟨⟨A, B, hA, hB, hAB, rfl⟩, hmax⟩
    rw [mem_booleanSlicePoset] at hA hB
    have hAeq : A.card = ℓ := by
      by_contra hne
      have hlt : ℓ < A.card := Nat.lt_of_le_of_ne hA.1 (Ne.symm hne)
      have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hxA⟩ := hAne
      have heq := hmax (A.erase x) B
        (mem_booleanSlicePoset.mpr ⟨by rw [Finset.card_erase_of_mem hxA]; omega,
          Finset.card_erase_le.trans hA.2⟩)
        (mem_booleanSlicePoset.mpr hB)
        ((Finset.erase_subset x A).trans hAB)
        (Finset.Icc_subset_Icc_left (Finset.erase_subset x A))
      have hxmem : A.erase x ∈ Finset.Icc A B :=
        heq ▸ Finset.left_mem_Icc.mpr ((Finset.erase_subset x A).trans hAB)
      exact Finset.notMem_erase x A ((Finset.mem_Icc.mp hxmem).1 hxA)
    have hBeq : B.card = u := by
      by_contra hne
      have hlt : B.card < u := Nat.lt_of_le_of_ne hB.2 hne
      have hBcne : (Finset.univ \ B).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ B),
          Finset.card_univ]
        omega
      obtain ⟨x, hx⟩ := hBcne
      rw [Finset.mem_sdiff] at hx
      have heq := hmax A (insert x B)
        (mem_booleanSlicePoset.mpr hA)
        (mem_booleanSlicePoset.mpr ⟨by rw [Finset.card_insert_of_notMem hx.2]; omega,
          by rw [Finset.card_insert_of_notMem hx.2]; omega⟩)
        (hAB.trans (Finset.subset_insert x B))
        (Finset.Icc_subset_Icc_right (Finset.subset_insert x B))
      have hxmem : insert x B ∈ Finset.Icc A B :=
        heq ▸ Finset.right_mem_Icc.mpr (hAB.trans (Finset.subset_insert x B))
      exact hx.2 ((Finset.mem_Icc.mp hxmem).2 (Finset.mem_insert_self x B))
    exact ⟨A, B, hAB, hAeq, hBeq, rfl⟩

/-- The number of `(ℓ + 1)`-sets contained in a maximal interval `[A, B]` of
$\mathcal{P}_{\alpha; \ell, u}$ is `u - ℓ`. -/
theorem card_filter_card_succ_of_isMaximalInterval [DecidableEq α] {ℓ u : ℕ}
    {I : Finset (Finset α)} (hI : IsMaximalInterval ℓ u I) :
    (I.filter fun X ↦ X.card = ℓ + 1).card = u - ℓ := by
  rcases hI with ⟨A, B, hAB, hA, hB, rfl⟩
  have hsub :
      (Finset.Icc A B).filter (fun X ↦ X.card = ℓ + 1) =
        ((B \ A).powersetCard 1).image (fun S ↦ A ∪ S) := by
    ext X
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hAX, hXB⟩, hXcard⟩
      refine ⟨X \ A, ⟨Finset.sdiff_subset_sdiff hXB le_rfl, ?_⟩, ?_⟩
      · rw [Finset.card_sdiff_of_subset hAX, hXcard, hA]
        omega
      · exact Finset.union_sdiff_of_subset hAX
    · rintro ⟨S, ⟨hSsub, hScard⟩, rfl⟩
      have hdisj : Disjoint A S := Finset.disjoint_left.mpr fun x hxA hxS ↦
        (Finset.mem_sdiff.mp (hSsub hxS)).2 hxA
      refine ⟨⟨Finset.subset_union_left,
        Finset.union_subset hAB (hSsub.trans Finset.sdiff_subset)⟩, ?_⟩
      rw [Finset.card_union_of_disjoint hdisj, hA, hScard]
  rw [hsub, Finset.card_image_of_injOn]
  · rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hAB, hB, hA,
      Nat.choose_one_right]
  · intro S₁ hS₁ S₂ hS₂ hEq
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hS₁ hS₂
    have hd₁ : Disjoint A S₁ := Finset.disjoint_left.mpr fun x hxA hxS ↦
      (Finset.mem_sdiff.mp (hS₁.1 hxS)).2 hxA
    have hd₂ : Disjoint A S₂ := Finset.disjoint_left.mpr fun x hxA hxS ↦
      (Finset.mem_sdiff.mp (hS₂.1 hxS)).2 hxA
    have := congrArg (fun Z ↦ Z \ A) hEq
    simpa [Finset.union_sdiff_cancel_left hd₁, Finset.union_sdiff_cancel_left hd₂] using this

end PosetAndIntervals

section IntervalPacking

/-- A family `ℱ` of intervals is an *interval packing* in $\mathcal{P}_{\alpha; \ell, u}$ if
every member of `ℱ` is a maximal interval in $\mathcal{P}_{\alpha; \ell, u}$ and distinct
members of `ℱ` are pairwise disjoint. -/
def IsIntervalPacking {α : Type*} [DecidableEq α] (ℓ u : ℕ)
    (ℱ : Finset (Finset (Finset α))) : Prop :=
  (∀ I ∈ ℱ, IsMaximalInterval ℓ u I) ∧
    (ℱ : Set (Finset (Finset α))).PairwiseDisjoint id

/-- Definitional characterization of `IsIntervalPacking`. -/
theorem isIntervalPacking_def {α : Type*} [DecidableEq α] (ℓ u : ℕ)
    (ℱ : Finset (Finset (Finset α))) :
    IsIntervalPacking ℓ u ℱ ↔
      (∀ I ∈ ℱ, IsMaximalInterval ℓ u I) ∧
        (ℱ : Set (Finset (Finset α))).PairwiseDisjoint id :=
  Iff.rfl

/-- Characterization of `IsIntervalPacking`. -/
@[simp]
theorem isIntervalPacking_iff {α : Type*} [DecidableEq α] {ℓ u : ℕ}
    {ℱ : Finset (Finset (Finset α))} :
    IsIntervalPacking ℓ u ℱ ↔
      (∀ I ∈ ℱ, IsMaximalInterval ℓ u I) ∧
        (ℱ : Set (Finset (Finset α))).PairwiseDisjoint id :=
  Iff.rfl

/-- The empty family is an interval packing. -/
theorem isIntervalPacking_empty {α : Type*} [DecidableEq α] (ℓ u : ℕ) :
    IsIntervalPacking ℓ u (∅ : Finset (Finset (Finset α))) :=
  ⟨fun _ h ↦ False.elim (Finset.notMem_empty _ h), by simp⟩

/-- A packing of maximal intervals in $\mathcal{P}_{\alpha; \ell, u}$ has cardinality at most
$\binom{|\alpha|}{\ell}$, since distinct disjoint maximal intervals have distinct lower endpoints
of size `ℓ`. -/
theorem IsIntervalPacking.card_le_choose {α : Type*} [Fintype α] [DecidableEq α] {ℓ u : ℕ}
    {ℱ : Finset (Finset (Finset α))} (hℱ : IsIntervalPacking ℓ u ℱ) :
    ℱ.card ≤ (Fintype.card α).choose ℓ := by
  classical
  have hinj : ∃ f : ℱ → (Finset.univ : Finset α).powersetCard ℓ, Function.Injective f := by
    have hchoose : ∀ I ∈ ℱ, ∃ A : Finset α,
        A ∈ (Finset.univ : Finset α).powersetCard ℓ ∧ A ∈ I := by
      intro I hI
      rcases hℱ.1 I hI with ⟨A, B, hAB, hA, _, rfl⟩
      exact ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hA⟩,
        Finset.left_mem_Icc.mpr hAB⟩
    refine ⟨fun I ↦ ⟨(hchoose I.1 I.2).choose, (hchoose I.1 I.2).choose_spec.1⟩, ?_⟩
    intro I₁ I₂ hEq
    have hmem₁ : (hchoose I₁.1 I₁.2).choose ∈ I₁.1 := (hchoose I₁.1 I₁.2).choose_spec.2
    have hmem₂ : (hchoose I₂.1 I₂.2).choose ∈ I₂.1 := (hchoose I₂.1 I₂.2).choose_spec.2
    have hAeq : (hchoose I₁.1 I₁.2).choose = (hchoose I₂.1 I₂.2).choose :=
      congrArg Subtype.val hEq
    by_contra hne
    have hdisj := hℱ.2 I₁.2 I₂.2 (Subtype.coe_ne_coe.mpr hne)
    exact Finset.disjoint_left.mp hdisj hmem₁ (hAeq ▸ hmem₂)
  obtain ⟨f, hf⟩ := hinj
  have hcard := Fintype.card_le_of_injective f hf
  simpa [Finset.card_powersetCard, Finset.card_univ] using hcard

/-- The interval packing number $\nu_{\alpha; \ell, u}$: the maximum cardinality of a family of
pairwise disjoint maximal intervals in $\mathcal{P}_{\alpha; \ell, u}$. -/
noncomputable def intervalPackingNum (α : Type*) [DecidableEq α] (ℓ u : ℕ) : ℕ :=
  sSup (Finset.card '' {ℱ : Finset (Finset (Finset α)) | IsIntervalPacking ℓ u ℱ})

/-- Definitional unfolding of `intervalPackingNum`. -/
theorem intervalPackingNum_def (α : Type*) [DecidableEq α] (ℓ u : ℕ) :
    intervalPackingNum α ℓ u =
      sSup (Finset.card '' {ℱ : Finset (Finset (Finset α)) | IsIntervalPacking ℓ u ℱ}) := by
  rfl

private theorem nonempty_card_isIntervalPacking (α : Type*) [DecidableEq α] (ℓ u : ℕ) :
    (Finset.card '' {ℱ : Finset (Finset (Finset α)) | IsIntervalPacking ℓ u ℱ}).Nonempty :=
  ⟨0, ∅, isIntervalPacking_empty ℓ u, rfl⟩

private theorem bddAbove_card_isIntervalPacking (α : Type*) [Finite α] [DecidableEq α]
    (ℓ u : ℕ) :
    BddAbove (Finset.card '' {ℱ : Finset (Finset (Finset α)) | IsIntervalPacking ℓ u ℱ}) := by
  let _ : Fintype α := Fintype.ofFinite α
  exact ⟨(Fintype.card α).choose ℓ, by
    rintro m ⟨ℱ, hℱ, rfl⟩
    exact hℱ.card_le_choose⟩

/-- There exists an interval packing attaining `intervalPackingNum α ℓ u`. -/
theorem exists_isIntervalPacking_card_eq (α : Type*) [Finite α] [DecidableEq α] (ℓ u : ℕ) :
    ∃ ℱ : Finset (Finset (Finset α)),
      IsIntervalPacking ℓ u ℱ ∧ ℱ.card = intervalPackingNum α ℓ u :=
  Nat.sSup_mem (nonempty_card_isIntervalPacking α ℓ u)
    (bddAbove_card_isIntervalPacking α ℓ u)

/-- Any interval packing has cardinality at most `intervalPackingNum α ℓ u`. -/
theorem card_le_intervalPackingNum {α : Type*} [Finite α] [DecidableEq α] {ℓ u : ℕ}
    {ℱ : Finset (Finset (Finset α))} (hℱ : IsIntervalPacking ℓ u ℱ) :
    ℱ.card ≤ intervalPackingNum α ℓ u :=
  le_csSup (bddAbove_card_isIntervalPacking α ℓ u) ⟨ℱ, hℱ, rfl⟩

/-- Universal upper-bound principle for `intervalPackingNum`. -/
theorem intervalPackingNum_le {α : Type*} [Finite α] [DecidableEq α] {ℓ u m : ℕ}
    (h : ∀ ℱ : Finset (Finset (Finset α)), IsIntervalPacking ℓ u ℱ → ℱ.card ≤ m) :
    intervalPackingNum α ℓ u ≤ m := by
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_isIntervalPacking_card_eq α ℓ u
  exact hcard ▸ h ℱ hℱ

/-- Elementary upper bound $\nu_{\alpha; \ell, u} \le \binom{|\alpha|}{\ell}$. -/
theorem intervalPackingNum_le_choose (α : Type*) [Fintype α] [DecidableEq α] (ℓ u : ℕ) :
    intervalPackingNum α ℓ u ≤ (Fintype.card α).choose ℓ :=
  intervalPackingNum_le fun _ hℱ ↦ hℱ.card_le_choose

/-- If `u < ℓ` or `Fintype.card α < u`, no maximal intervals exist and `intervalPackingNum`
is `0`. -/
theorem intervalPackingNum_eq_zero_of_lt {α : Type*} [Fintype α] [DecidableEq α] {ℓ u : ℕ}
    (h : u < ℓ ∨ Fintype.card α < u) : intervalPackingNum α ℓ u = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine intervalPackingNum_le fun ℱ hℱ ↦ ?_
  rw [Nat.le_zero, Finset.card_eq_zero]
  ext I
  simp only [Finset.notMem_empty, iff_false]
  intro hI
  rcases hℱ.1 I hI with ⟨A, B, hAB, hA, hB, _⟩
  have hle₁ : A.card ≤ B.card := Finset.card_le_card hAB
  have hle₂ : B.card ≤ Fintype.card α := Finset.card_le_univ B
  omega

private lemma intervalPackingNum_le_of_equiv {α β : Type*} [Finite α] [DecidableEq α]
    [Finite β] [DecidableEq β] (f : α ≃ β) (ℓ u : ℕ) :
    intervalPackingNum α ℓ u ≤ intervalPackingNum β ℓ u := by
  obtain ⟨ℱ, hℱ, hc⟩ := exists_isIntervalPacking_card_eq α ℓ u
  let g : Finset α → Finset β := fun X ↦ X.map f.toEmbedding
  have hg_inj : Function.Injective g := fun X Y hXY ↦ by
    simpa [g] using congrArg (Finset.map f.symm.toEmbedding) hXY
  let G : Finset (Finset α) → Finset (Finset β) := fun I ↦ I.image g
  have hG_inj : Function.Injective G := Finset.image_injective hg_inj
  let ℱ' : Finset (Finset (Finset β)) := ℱ.image G
  have hcard : ℱ'.card = ℱ.card := Finset.card_image_of_injective ℱ hG_inj
  rw [← hc, ← hcard]
  refine card_le_intervalPackingNum ⟨?_, ?_⟩
  · intro J hJ
    rcases Finset.mem_image.mp hJ with ⟨I, hI, rfl⟩
    rcases hℱ.1 I hI with ⟨A, B, hAB, hA, hB, rfl⟩
    refine ⟨g A, g B, Finset.map_subset_map.mpr hAB, ?_, ?_, ?_⟩
    · simp [g, hA]
    · simp [g, hB]
    · ext Y
      simp only [Finset.mem_image, Finset.mem_Icc, G, g]
      constructor
      · rintro ⟨X, ⟨hAX, hXB⟩, rfl⟩
        exact ⟨Finset.map_subset_map.mpr hAX, Finset.map_subset_map.mpr hXB⟩
      · rintro ⟨hAY, hYB⟩
        refine ⟨Y.map f.symm.toEmbedding, ⟨?_, ?_⟩, ?_⟩
        · intro x hx
          have hx' : f x ∈ Y := hAY (Finset.mem_map_of_mem _ hx)
          rw [Finset.mem_map]
          exact ⟨f x, hx', by simp⟩
        · intro x hx
          rw [Finset.mem_map] at hx
          rcases hx with ⟨y, hy, rfl⟩
          have hy' := hYB hy
          rw [Finset.mem_map] at hy'
          rcases hy' with ⟨z, hz, hfz⟩
          have hzy : f.symm y = z := by
            simpa using congrArg f.symm hfz.symm
          exact hzy ▸ hz
        · ext y
          simp
  · intro J₁ hJ₁ J₂ hJ₂ hne
    rcases Finset.mem_image.mp hJ₁ with ⟨I₁, hI₁, rfl⟩
    rcases Finset.mem_image.mp hJ₂ with ⟨I₂, hI₂, rfl⟩
    have hIne : I₁ ≠ I₂ := fun h ↦ hne (congrArg G h)
    have hdisj : Disjoint I₁ I₂ := hℱ.2 hI₁ hI₂ hIne
    change Disjoint (G I₁) (G I₂)
    rw [Finset.disjoint_left]
    intro Y hY₁ hY₂
    rcases Finset.mem_image.mp hY₁ with ⟨X₁, hX₁, rfl⟩
    rcases Finset.mem_image.mp hY₂ with ⟨X₂, hX₂, hEq⟩
    have hXeq : X₁ = X₂ := hg_inj hEq.symm
    exact Finset.disjoint_left.mp hdisj hX₁ (hXeq ▸ hX₂)

/-- Transport of `intervalPackingNum` along an equivalence `α ≃ β`. -/
theorem intervalPackingNum_congr {α β : Type*} [Finite α] [DecidableEq α]
    [Finite β] [DecidableEq β] (e : α ≃ β) (ℓ u : ℕ) :
    intervalPackingNum α ℓ u = intervalPackingNum β ℓ u :=
  le_antisymm (intervalPackingNum_le_of_equiv e ℓ u)
    (intervalPackingNum_le_of_equiv e.symm ℓ u)

/-- Complementation duality: $\nu_{\alpha; \ell, u} = \nu_{\alpha; |\alpha| - u, |\alpha| - \ell}$
when $\ell \le u \le |\alpha|$. -/
theorem intervalPackingNum_compl (α : Type*) [Fintype α] [DecidableEq α] {ℓ u : ℕ}
    (hlu : ℓ ≤ u) (hun : u ≤ Fintype.card α) :
    intervalPackingNum α ℓ u =
      intervalPackingNum α (Fintype.card α - u) (Fintype.card α - ℓ) := by
  have helper : ∀ {a b : ℕ}, a ≤ b → b ≤ Fintype.card α →
      intervalPackingNum α a b ≤
        intervalPackingNum α (Fintype.card α - b) (Fintype.card α - a) := by
    intro a b hab hbn
    obtain ⟨ℱ, hℱ, hc⟩ := exists_isIntervalPacking_card_eq α a b
    let c : Finset α → Finset α := fun X ↦ Xᶜ
    have hc_inj : Function.Injective c := fun X Y hXY ↦ by
      simpa [c] using congrArg compl hXY
    let G : Finset (Finset α) → Finset (Finset α) := fun I ↦ I.image c
    have hG_inj : Function.Injective G := Finset.image_injective hc_inj
    let ℱ' : Finset (Finset (Finset α)) := ℱ.image G
    have hcard : ℱ'.card = ℱ.card := Finset.card_image_of_injective ℱ hG_inj
    rw [← hc, ← hcard]
    refine card_le_intervalPackingNum ⟨?_, ?_⟩
    · intro J hJ
      rcases Finset.mem_image.mp hJ with ⟨I, hI, rfl⟩
      rcases hℱ.1 I hI with ⟨A, B, hAB, hA, hB, rfl⟩
      refine ⟨Bᶜ, Aᶜ, Finset.compl_subset_compl.mpr hAB, ?_, ?_, ?_⟩
      · rw [Finset.card_compl, hB]
      · rw [Finset.card_compl, hA]
      · ext Y
        simp only [Finset.mem_image, Finset.mem_Icc, G, c]
        constructor
        · rintro ⟨X, ⟨hAX, hXB⟩, rfl⟩
          exact ⟨Finset.compl_subset_compl.mpr hXB, Finset.compl_subset_compl.mpr hAX⟩
        · rintro ⟨hBY, hYA⟩
          refine ⟨Yᶜ, ⟨?_, ?_⟩, compl_compl Y⟩
          · exact Finset.compl_subset_compl.mp (by simpa using hYA)
          · exact Finset.compl_subset_compl.mp (by simpa using hBY)
    · intro J₁ hJ₁ J₂ hJ₂ hne
      rcases Finset.mem_image.mp hJ₁ with ⟨I₁, hI₁, rfl⟩
      rcases Finset.mem_image.mp hJ₂ with ⟨I₂, hI₂, rfl⟩
      have hIne : I₁ ≠ I₂ := fun h ↦ hne (congrArg G h)
      have hdisj : Disjoint I₁ I₂ := hℱ.2 hI₁ hI₂ hIne
      change Disjoint (G I₁) (G I₂)
      rw [Finset.disjoint_left]
      intro Y hY₁ hY₂
      rcases Finset.mem_image.mp hY₁ with ⟨X₁, hX₁, rfl⟩
      rcases Finset.mem_image.mp hY₂ with ⟨X₂, hX₂, hEq⟩
      have hXeq : X₁ = X₂ := hc_inj hEq.symm
      exact Finset.disjoint_left.mp hdisj hX₁ (hXeq ▸ hX₂)
  refine le_antisymm (helper hlu hun) ?_
  have h1 := helper (Nat.sub_le_sub_left hlu (Fintype.card α))
    (Nat.sub_le (Fintype.card α) ℓ)
  have hℓ : Fintype.card α - (Fintype.card α - ℓ) = ℓ :=
    Nat.sub_sub_self (hlu.trans hun)
  have hu : Fintype.card α - (Fintype.card α - u) = u := Nat.sub_sub_self hun
  rwa [hℓ, hu] at h1

/-- Ground-set lifting: any interval packing in $\mathcal{P}_{\mathrm{Fin}\,N;\,\ell,\,u}$ lifts
to an interval packing in $\mathcal{P}_{\mathrm{Fin}\,n;\,\ell,\,u + (n - N)}$ for $N \le n$ by
adjoining all elements of $[n] \setminus [N]$ to every upper endpoint. -/
theorem intervalPackingNum_lift_fin {N n ℓ u : ℕ} (hNn : N ≤ n) :
    intervalPackingNum (Fin N) ℓ u ≤ intervalPackingNum (Fin n) ℓ (u + (n - N)) := by
  classical
  obtain ⟨ℱ, hℱ, hc⟩ := exists_isIntervalPacking_card_eq (Fin N) ℓ u
  let emb : Fin N ↪ Fin n := (Fin.castLEOrderEmb hNn).toEmbedding
  let tail : Finset (Fin n) := Finset.univ \ (Finset.univ : Finset (Fin N)).map emb
  have htail_card : tail.card = n - N := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_map,
      Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  have hdisj_tail : ∀ S : Finset (Fin N), Disjoint (S.map emb) tail := by
    intro S
    rw [Finset.disjoint_left]
    intro x hxS hxtail
    rw [Finset.mem_sdiff] at hxtail
    rw [Finset.mem_map] at hxS
    rcases hxS with ⟨y, _, rfl⟩
    exact hxtail.2 (Finset.mem_map_of_mem emb (Finset.mem_univ y))
  let lower (I : Finset (Finset (Fin N))) : Finset (Fin N) :=
    Finset.univ.filter fun x ↦ ∀ X ∈ I, x ∈ X
  let upper (I : Finset (Finset (Fin N))) : Finset (Fin N) :=
    I.biUnion id
  have hI_endpoints : ∀ {A B : Finset (Fin N)}, A ⊆ B →
      lower (Finset.Icc A B) = A ∧ upper (Finset.Icc A B) = B := by
    intro A B hAB
    constructor
    · ext x
      simp only [lower, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
      exact ⟨fun h ↦ h A ⟨le_rfl, hAB⟩, fun hx X hX ↦ hX.1 hx⟩
    · ext x
      simp only [upper, Finset.mem_biUnion, id_eq, Finset.mem_Icc]
      exact ⟨fun ⟨X, hX, hxX⟩ ↦ hX.2 hxX, fun hxB ↦ ⟨B, ⟨hAB, le_rfl⟩, hxB⟩⟩
  let liftI (I : Finset (Finset (Fin N))) : Finset (Finset (Fin n)) :=
    Finset.Icc ((lower I).map emb) ((upper I).map emb ∪ tail)
  have hdisj_lift : ∀ {I₁ I₂ : Finset (Finset (Fin N))},
      I₁ ∈ ℱ → I₂ ∈ ℱ → I₁ ≠ I₂ → Disjoint (liftI I₁) (liftI I₂) := by
    intro I₁ I₂ hI₁ hI₂ hne
    rcases hℱ.1 I₁ hI₁ with ⟨A₁, B₁, hAB₁, _, _, rfl⟩
    rcases hℱ.1 I₂ hI₂ with ⟨A₂, B₂, hAB₂, _, _, rfl⟩
    have hl₁ := (hI_endpoints hAB₁).1
    have hu₁ := (hI_endpoints hAB₁).2
    have hl₂ := (hI_endpoints hAB₂).1
    have hu₂ := (hI_endpoints hAB₂).2
    rw [Finset.disjoint_left]
    intro Z hZ₁ hZ₂
    simp only [liftI, hl₁, hu₁, hl₂, hu₂, Finset.mem_Icc] at hZ₁ hZ₂
    let Z₀ : Finset (Fin N) := Finset.univ.filter fun y ↦ emb y ∈ Z
    have hZ₀_mem : ∀ {A B : Finset (Fin N)},
        A.map emb ⊆ Z → Z ⊆ B.map emb ∪ tail → Z₀ ∈ Finset.Icc A B := by
      intro A B hAZ hZB
      rw [Finset.mem_Icc]
      refine ⟨fun y hyA ↦ ?_, fun y hyZ₀ ↦ ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hAZ (Finset.mem_map_of_mem emb hyA)⟩
      · have hyZ : emb y ∈ Z := (Finset.mem_filter.mp hyZ₀).2
        have hmem := hZB hyZ
        rw [Finset.mem_union] at hmem
        rcases hmem with hBmap | htail
        · rw [Finset.mem_map] at hBmap
          rcases hBmap with ⟨y', hy'B, hy'eq⟩
          exact emb.injective hy'eq ▸ hy'B
        · exfalso
          exact Finset.disjoint_left.mp (hdisj_tail Finset.univ)
            (Finset.mem_map_of_mem emb (Finset.mem_univ y)) htail
    have h₁ : Z₀ ∈ Finset.Icc A₁ B₁ := hZ₀_mem hZ₁.1 hZ₁.2
    have h₂ : Z₀ ∈ Finset.Icc A₂ B₂ := hZ₀_mem hZ₂.1 hZ₂.2
    exact Finset.disjoint_left.mp (hℱ.2 hI₁ hI₂ hne) h₁ h₂
  have hlift_inj : Set.InjOn liftI (ℱ : Set (Finset (Finset (Fin N)))) := by
    intro I₁ hI₁ I₂ hI₂ hEq
    by_contra hne
    have hdisj := hdisj_lift hI₁ hI₂ hne
    rw [hEq, Finset.disjoint_self_iff_empty] at hdisj
    rcases hℱ.1 I₂ hI₂ with ⟨A₂, B₂, hAB₂, _, _, rfl⟩
    have hl₂ := (hI_endpoints hAB₂).1
    have hu₂ := (hI_endpoints hAB₂).2
    have hne_lift : (liftI (Finset.Icc A₂ B₂)).Nonempty := by
      simp only [liftI, hl₂, hu₂, Finset.nonempty_Icc]
      exact (Finset.map_subset_map.mpr hAB₂).trans Finset.subset_union_left
    exact hne_lift.ne_empty hdisj
  let ℱ' : Finset (Finset (Finset (Fin n))) := ℱ.image liftI
  have hcard' : ℱ'.card = ℱ.card := Finset.card_image_of_injOn hlift_inj
  rw [← hc, ← hcard']
  refine card_le_intervalPackingNum ⟨?_, ?_⟩
  · intro J hJ
    rcases Finset.mem_image.mp hJ with ⟨I, hI, rfl⟩
    rcases hℱ.1 I hI with ⟨A, B, hAB, hA, hB, rfl⟩
    have hl := (hI_endpoints hAB).1
    have hu := (hI_endpoints hAB).2
    refine ⟨A.map emb, B.map emb ∪ tail,
      (Finset.map_subset_map.mpr hAB).trans Finset.subset_union_left, ?_, ?_, ?_⟩
    · simp [hA]
    · rw [Finset.card_union_of_disjoint (hdisj_tail B), Finset.card_map, hB, htail_card]
    · simp [liftI, hl, hu]
  · intro J₁ hJ₁ J₂ hJ₂ hne
    rcases Finset.mem_image.mp hJ₁ with ⟨I₁, hI₁, rfl⟩
    rcases Finset.mem_image.mp hJ₂ with ⟨I₂, hI₂, rfl⟩
    exact hdisj_lift hI₁ hI₂ (fun h ↦ hne (congrArg liftI h))

end IntervalPacking

section NecessaryConditions

/-- If $\nu_{n; \ell, u} = \binom{n}{\ell}$, then counting $(\ell + 1)$-sets inside the
$\binom{n}{\ell}$ pairwise disjoint maximal intervals yields
$(u - \ell) \binom{n}{\ell} \le \binom{n}{\ell + 1}$. -/
theorem mul_choose_le_choose_succ_of_intervalPackingNum_eq {n ℓ u : ℕ}
    (hnu : intervalPackingNum (Fin n) ℓ u = n.choose ℓ) :
    (u - ℓ) * n.choose ℓ ≤ n.choose (ℓ + 1) := by
  classical
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_isIntervalPacking_card_eq (Fin n) ℓ u
  have hℱcard : ℱ.card = n.choose ℓ := hcard.trans hnu
  let S : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard (ℓ + 1)
  have hsub : ℱ.biUnion (fun I ↦ I.filter fun X ↦ X.card = ℓ + 1) ⊆ S := by
    intro X hX
    rw [Finset.mem_biUnion] at hX
    rcases hX with ⟨I, _, hXI⟩
    rw [Finset.mem_filter] at hXI
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ X, hXI.2⟩
  have hdisj :
      (ℱ : Set (Finset (Finset (Fin n)))).PairwiseDisjoint
        (fun I ↦ I.filter fun X ↦ X.card = ℓ + 1) := by
    intro I₁ hI₁ I₂ hI₂ hne
    exact (hℱ.2 hI₁ hI₂ hne).mono (Finset.filter_subset _ I₁) (Finset.filter_subset _ I₂)
  have hsum :
      (ℱ.biUnion (fun I ↦ I.filter fun X ↦ X.card = ℓ + 1)).card =
        ∑ I ∈ ℱ, (I.filter fun X ↦ X.card = ℓ + 1).card :=
    Finset.card_biUnion hdisj
  have hconst :
      ∑ I ∈ ℱ, (I.filter fun X ↦ X.card = ℓ + 1).card = ℱ.card * (u - ℓ) := by
    calc ∑ I ∈ ℱ, (I.filter fun X ↦ X.card = ℓ + 1).card
      _ = ∑ _I ∈ ℱ, (u - ℓ) := Finset.sum_congr rfl fun I hI ↦
          card_filter_card_succ_of_isMaximalInterval (hℱ.1 I hI)
      _ = ℱ.card * (u - ℓ) := by simp
  have hle := Finset.card_le_card hsub
  rw [hsum, hconst, hℱcard, mul_comm] at hle
  simpa [S, Finset.card_powersetCard] using hle

/-- Necessary upper bound for full interval packing: if $\ell \le n$, $\ell \le u$, and
$\nu_{n; \ell, u} = \binom{n}{\ell}$, then $(\ell + 1) u \le n + \ell^2$, equivalently
$u \le (n + \ell^2)/(\ell + 1)$ over `ℝ`. -/
theorem le_bound_of_intervalPackingNum_eq {n ℓ u : ℕ} (hln : ℓ ≤ n) (hlu : ℓ ≤ u)
    (hnu : intervalPackingNum (Fin n) ℓ u = n.choose ℓ) :
    (ℓ + 1) * u ≤ n + ℓ ^ 2 ∧
      (u : ℝ) ≤ ((n : ℝ) + (ℓ : ℝ) ^ 2) / ((ℓ : ℝ) + 1) := by
  have h1 := mul_choose_le_choose_succ_of_intervalPackingNum_eq hnu
  have hpos : 0 < n.choose ℓ := Nat.choose_pos hln
  have hmul : (u - ℓ) * (ℓ + 1) * n.choose ℓ ≤ (n - ℓ) * n.choose ℓ := by
    calc (u - ℓ) * (ℓ + 1) * n.choose ℓ
      _ = ((u - ℓ) * n.choose ℓ) * (ℓ + 1) := by ring
      _ ≤ n.choose (ℓ + 1) * (ℓ + 1) := Nat.mul_le_mul_right (ℓ + 1) h1
      _ = n.choose ℓ * (n - ℓ) := Nat.choose_succ_right_eq n ℓ
      _ = (n - ℓ) * n.choose ℓ := mul_comm _ _
  have hnat : (u - ℓ) * (ℓ + 1) ≤ n - ℓ := Nat.le_of_mul_le_mul_right hmul hpos
  have hlin : (ℓ + 1) * u ≤ n + ℓ ^ 2 := by
    zify [hlu, hln] at hnat ⊢
    nlinarith
  refine ⟨hlin, ?_⟩
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (ℓ : ℝ) + 1)]
  have hlin' : u * (ℓ + 1) ≤ n + ℓ ^ 2 := by
    rw [mul_comm]
    exact hlin
  exact_mod_cast hlin'

/-- When $\ell < u$ and $(\ell + 1) u \le n + \ell^2$, we have $u \le n - \ell$ and
$\binom{n}{\ell} \le \binom{n}{u}$. -/
theorem lt_sub_and_choose_le_of_bound {n ℓ u : ℕ} (hlu : ℓ < u)
    (hb : (ℓ + 1) * u ≤ n + ℓ ^ 2) :
    u ≤ n - ℓ ∧ n.choose ℓ ≤ n.choose u := by
  have hsub : u + ℓ ≤ n := by
    have hmul : u + ℓ + ℓ ^ 2 ≤ (ℓ + 1) * u := by
      nlinarith
    omega
  have hu : u ≤ n - ℓ := by omega
  have mono : ∀ k : ℕ, ℓ ≤ k → k ≤ n / 2 → n.choose ℓ ≤ n.choose k := by
    intro k hlk hkn
    induction k with
    | zero =>
      have hℓ0 : ℓ = 0 := by omega
      subst hℓ0
      exact le_rfl
    | succ k ih =>
      rcases eq_or_lt_of_le hlk with rfl | hlt
      · exact le_rfl
      · exact (ih (by omega) (by omega)).trans
          (Nat.choose_le_succ_of_lt_half_left (by omega))
  refine ⟨hu, ?_⟩
  rcases le_or_gt u (n / 2) with hum | hum
  · exact mono u (Nat.le_of_lt hlu) hum
  · calc n.choose ℓ
      _ ≤ n.choose (n - u) := mono (n - u) (by omega) (by omega)
      _ = n.choose u := Nat.choose_symm (by omega)

end NecessaryConditions

end Papers.arxiv_2607_04794
