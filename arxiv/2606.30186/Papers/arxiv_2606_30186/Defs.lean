module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bence Csajbók, Zoltán Lóránt Nagy,
   "Small complete 3-term progression free sets in cyclic groups and vector spaces",
   arXiv:2606.30186, https://arxiv.org/abs/2606.30186. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Order.Lattice.Nat
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel

/-!
# Core Definitions for Complete 3-AP-Free and (2, -1)-Avoiding Sets

This module defines the fundamental saturation invariants and progression-avoidance predicates for
complete `3`-term progression free sets and complete `(2, -1)`-avoiding sets in abelian groups,
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_30186.DistinctThreeAPFree`: `3`-AP-freeness in the strict sense of avoiding
  three pairwise distinct elements `g`, `g + d`, `g + 2 • d` (coinciding with `ThreeAPFree` in
  groups of odd order, while faithfully capturing even-order cyclic groups where `2`-torsion pairs
  do not form three-element progressions).
* `Papers.arxiv_2606_30186.CompleteThreeAPFree`: maximal `3`-AP-free subsets of an additive
  commutative monoid or group.
* `Papers.arxiv_2606_30186.twoSubSet`, `Papers.arxiv_2606_30186.IsTwoMinusOneAvoiding`,
  `Papers.arxiv_2606_30186.CompleteTwoMinusOneAvoiding`: the restricted combination set
  `2A ∸ A = {2 • a - b | a, b ∈ A, a ≠ b}` and `(2, -1)`-avoidance / saturation.
* `Papers.arxiv_2606_30186.minCompleteThreeAPFreeCard` and
  `Papers.arxiv_2606_30186.minCompleteTwoMinusOneCard`: minimum cardinalities `a(3-AP, G)` and
  `a_{(2,-1)}(G)`.
* `Papers.arxiv_2606_30186.IsTwoMinusOneAvoiding.distinctThreeAPFree`,
  `Papers.arxiv_2606_30186.CompleteTwoMinusOneAvoiding.completeThreeAPFree`,
  `Papers.arxiv_2606_30186.two_nsmul_injective_of_odd_card`,
  `Papers.arxiv_2606_30186.two_nsmul_surjective_of_odd_card`, and
  `Papers.arxiv_2606_30186.isTwoMinusOneAvoiding_iff_distinctThreeAPFree_of_odd_card`: relations
  between `(2, -1)`-avoidance and `3`-AP-freeness.

## Source correspondence

`june_29.tex` (`arXiv:2606.30186`):
* Section 1 (`june_29.tex:67-95`): `DistinctThreeAPFree`, `CompleteThreeAPFree`, `twoSubSet`,
  `IsTwoMinusOneAvoiding`, `CompleteTwoMinusOneAvoiding`, `minCompleteThreeAPFreeCard`,
  `minCompleteTwoMinusOneCard`, and the counting lower bound
  `natCard_le_sq_of_completeTwoMinusOneAvoiding`.
* `\label{prop:relation}` (`june_29.tex:156-163`):
  `IsTwoMinusOneAvoiding.distinctThreeAPFree` (i),
  `CompleteTwoMinusOneAvoiding.completeThreeAPFree` (ii),
  `isTwoMinusOneAvoiding_iff_distinctThreeAPFree_of_odd_card` (iii).
* Section 2.1 (`june_29.tex:176-180`):
  `minCompleteThreeAPFreeCard_le_minCompleteTwoMinusOneCard`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_30186

/-! ### Distinct-element 3-AP-freeness and complete 3-AP-free sets -/

/-- A subset `A` of an additive commutative monoid avoids three-term progressions of pairwise
distinct elements if any `a, b, c ∈ A` satisfying `a + c = b + b` have at least two equal
terms. In an additive commutative group this is equivalent to containing no three pairwise
distinct elements of the form `g`, `g + d`, `g + 2 • d`. -/
def DistinctThreeAPFree {G : Type*} [AddCommMonoid G] (A : Set G) : Prop :=
  ∀ ⦃a⦄, a ∈ A → ∀ ⦃b⦄, b ∈ A → ∀ ⦃c⦄, c ∈ A → a + c = b + b → a = b ∨ b = c ∨ a = c

theorem distinctThreeAPFree_def {G : Type*} [AddCommMonoid G] (A : Set G) :
    DistinctThreeAPFree A ↔
      ∀ ⦃a⦄, a ∈ A → ∀ ⦃b⦄, b ∈ A → ∀ ⦃c⦄, c ∈ A → a + c = b + b → a = b ∨ b = c ∨ a = c := by
  rfl

theorem distinctThreeAPFree_iff {G : Type*} [AddCommMonoid G] {A : Set G} :
    DistinctThreeAPFree A ↔
      ∀ ⦃a⦄, a ∈ A → ∀ ⦃b⦄, b ∈ A → ∀ ⦃c⦄, c ∈ A → a + c = b + b → a = b ∨ b = c ∨ a = c := by
  rfl

@[simp]
theorem distinctThreeAPFree_empty {G : Type*} [AddCommMonoid G] :
    DistinctThreeAPFree (∅ : Set G) := by
  rw [distinctThreeAPFree_iff]; exact fun _ ha ↦ ha.elim

@[simp]
theorem distinctThreeAPFree_singleton {G : Type*} [AddCommMonoid G] (a : G) :
    DistinctThreeAPFree ({a} : Set G) := by
  rw [distinctThreeAPFree_iff]; rintro x rfl y rfl z rfl _; exact Or.inl rfl

/-- Monotonicity of `DistinctThreeAPFree` under set inclusion. -/
theorem DistinctThreeAPFree.mono {G : Type*} [AddCommMonoid G] {A B : Set G}
    (hAB : A ⊆ B) (hB : DistinctThreeAPFree B) : DistinctThreeAPFree A := by
  rw [distinctThreeAPFree_iff] at hB ⊢
  exact fun _ ha _ hb _ hc habc ↦ hB (hAB ha) (hAB hb) (hAB hc) habc

/-- Every `ThreeAPFree` set avoids three-distinct-element arithmetic progressions. -/
theorem distinctThreeAPFree_of_threeAPFree {G : Type*} [AddCommMonoid G] {A : Set G}
    (hA : ThreeAPFree A) : DistinctThreeAPFree A := by
  rw [distinctThreeAPFree_iff]; exact fun _ ha _ hb _ hc habc ↦ Or.inl (hA ha hb hc habc)

/-- Characterization of `DistinctThreeAPFree` in an additive group directly in terms of pairwise
distinct progressions `g`, `g + d`, `g + 2 • d`. -/
theorem distinctThreeAPFree_iff_no_distinct_prog {G : Type*} [AddCommGroup G] {A : Set G} :
    DistinctThreeAPFree A ↔
      ¬ ∃ g d : G, g ∈ A ∧ g + d ∈ A ∧ g + 2 • d ∈ A ∧
        g ≠ g + d ∧ g + d ≠ g + 2 • d ∧ g ≠ g + 2 • d := by
  rw [distinctThreeAPFree_iff]
  refine ⟨?_, fun hno a ha b hb c hc habc ↦ ?_⟩
  · rintro hA ⟨g, d, hg, hgd, hg2d, hne1, hne2, hne3⟩
    have heq : g + (g + 2 • d) = (g + d) + (g + d) := by rw [two_nsmul]; abel
    rcases hA hg hgd hg2d heq with h | h | h
    · exact hne1 h
    · exact hne2 h
    · exact hne3 h
  · by_contra hne
    push Not at hne
    rcases hne with ⟨hab, hbc, hac⟩
    have hc_eq : a + 2 • (b - a) = c := by
      rw [two_nsmul]; calc a + (b - a + (b - a)) = (b + b) - a := by abel
        _ = (a + c) - a := by rw [habc]
        _ = c := by abel
    exact hno ⟨a, b - a, ha, by simpa using hb, by simpa [hc_eq] using hc,
      by simpa using hab, by simpa [hc_eq] using hbc, by simpa [hc_eq] using hac⟩

/-- Adjoining an outside element `x ∉ A` preserves `DistinctThreeAPFree` if and only if `A` is
`DistinctThreeAPFree` and `x` is neither an endpoint `2 • a - b` nor a midpoint `2 • x = a + b`
for distinct `a, b ∈ A`. -/
theorem distinctThreeAPFree_insert {G : Type*} [AddCommGroup G] {A : Set G} {x : G}
    (hx : x ∉ A) :
    DistinctThreeAPFree (insert x A) ↔
      DistinctThreeAPFree A ∧
        (∀ a ∈ A, ∀ b ∈ A, a ≠ b → x ≠ 2 • a - b) ∧
        (∀ a ∈ A, ∀ b ∈ A, a ≠ b → 2 • x ≠ a + b) := by
  constructor
  · intro hins
    refine ⟨hins.mono (Set.subset_insert x A), ?_, ?_⟩
    · rintro a ha b hb hab rfl
      rw [distinctThreeAPFree_iff] at hins
      have hprog : (2 • a - b) + b = a + a := by
        rw [two_nsmul]
        abel
      have hxA : 2 • a - b ≠ a := fun h ↦ hx (by rwa [← h] at ha)
      have hxB : 2 • a - b ≠ b := fun h ↦ hx (by rwa [← h] at hb)
      rcases hins (Set.mem_insert _ _) (Set.mem_insert_of_mem _ ha)
          (Set.mem_insert_of_mem _ hb) hprog with h | h | h
      · exact hxA h
      · exact hab h
      · exact hxB h
    · intro a ha b hb hab hmid
      rw [distinctThreeAPFree_iff] at hins
      have hprog : a + b = x + x := by
        rw [← two_nsmul, hmid]
      have haX : a ≠ x := fun h ↦ hx (by rwa [h] at ha)
      have hbX : b ≠ x := fun h ↦ hx (by rwa [h] at hb)
      rcases hins (Set.mem_insert_of_mem _ ha) (Set.mem_insert _ _)
          (Set.mem_insert_of_mem _ hb) hprog with h | h | h
      · exact haX h
      · exact hbX h.symm
      · exact hab h
  · rintro ⟨hA, hend, hmid⟩
    rw [distinctThreeAPFree_iff] at hA ⊢
    intro u hu v hv w hw huvw
    rcases hu with rfl | hu <;> rcases hv with rfl | hv <;> rcases hw with rfl | hw
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · by_cases hvw : v = w
      · subst hvw
        exact Or.inl (add_right_cancel huvw)
      · exfalso
        apply hend v hv w hw hvw
        rw [two_nsmul]
        calc
          u = (u + w) - w := by abel
          _ = (v + v) - w := by rw [huvw]
    · exact Or.inr (Or.inl rfl)
    · by_cases huw : u = w
      · exact Or.inr (Or.inr huw)
      · exfalso
        apply hmid u hu w hw huw
        rw [two_nsmul]
        exact huvw.symm
    · by_cases huv : u = v
      · subst huv
        have hvw : w = u := add_left_cancel huvw
        exact Or.inr (Or.inl hvw.symm)
      · exfalso
        apply hend v hv u hu (Ne.symm huv)
        rw [two_nsmul]
        calc
          w = (u + w) - u := by abel
          _ = (v + v) - u := by rw [huvw]
    · exact hA hu hv hw huvw

/-- Products of `DistinctThreeAPFree` sets in additive commutative groups are
`DistinctThreeAPFree`. -/
theorem DistinctThreeAPFree.prod {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {A : Set G} {B : Set H} (hA : DistinctThreeAPFree A) (hB : DistinctThreeAPFree B) :
    DistinctThreeAPFree (A ×ˢ B) := by
  rw [distinctThreeAPFree_iff] at hA hB ⊢
  intro u hu v hv w hw huvw
  have hfst : u.1 + w.1 = v.1 + v.1 := congrArg Prod.fst huvw
  have hsnd : u.2 + w.2 = v.2 + v.2 := congrArg Prod.snd huvw
  have h1 : u.1 = w.1 := by
    rcases hA hu.1 hv.1 hw.1 hfst with h | h | h
    · rw [h] at hfst ⊢
      exact (add_left_cancel hfst).symm
    · rw [← h] at hfst ⊢
      exact add_right_cancel hfst
    · exact h
  have h2 : u.2 = w.2 := by
    rcases hB hu.2 hv.2 hw.2 hsnd with h | h | h
    · rw [h] at hsnd ⊢
      exact (add_left_cancel hsnd).symm
    · rw [← h] at hsnd ⊢
      exact add_right_cancel hsnd
    · exact h
  exact Or.inr (Or.inr (Prod.ext h1 h2))

/-- A subset `A` is complete `3`-AP-free if it avoids three-distinct-element `3`-term arithmetic
progressions and adjoining any outside point creates such a progression. -/
def CompleteThreeAPFree {G : Type*} [AddCommMonoid G] (A : Set G) : Prop :=
  DistinctThreeAPFree A ∧ ∀ x ∉ A, ¬ DistinctThreeAPFree (insert x A)

theorem completeThreeAPFree_def {G : Type*} [AddCommMonoid G] (A : Set G) :
    CompleteThreeAPFree A ↔
      DistinctThreeAPFree A ∧ ∀ x ∉ A, ¬ DistinctThreeAPFree (insert x A) := by
  rfl

theorem completeThreeAPFree_iff {G : Type*} [AddCommMonoid G] {A : Set G} :
    CompleteThreeAPFree A ↔
      DistinctThreeAPFree A ∧ ∀ x ∉ A, ¬ DistinctThreeAPFree (insert x A) := by
  rfl

/-- Every complete `3`-AP-free set avoids three-distinct-element `3`-APs. -/
theorem CompleteThreeAPFree.distinctThreeAPFree {G : Type*} [AddCommMonoid G] {A : Set G}
    (hA : CompleteThreeAPFree A) : DistinctThreeAPFree A := by
  rw [completeThreeAPFree_iff] at hA
  exact hA.1

/-- Adjoining any outside element to a complete `3`-AP-free set creates a `3`-AP. -/
theorem CompleteThreeAPFree.not_distinctThreeAPFree_insert {G : Type*} [AddCommMonoid G]
    {A : Set G} (hA : CompleteThreeAPFree A) {x : G} (hx : x ∉ A) :
    ¬ DistinctThreeAPFree (insert x A) := by
  rw [completeThreeAPFree_iff] at hA
  exact hA.2 x hx

/-! ### `(2, -1)`-avoiding and complete `(2, -1)`-avoiding sets -/

/-- For `A ⊆ G`, the restricted `(2, -1)` combination set
`{2 • a - b | a ∈ A, b ∈ A, a ≠ b}`. -/
def twoSubSet {G : Type*} [AddCommGroup G] (A : Set G) : Set G :=
  {x : G | ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ x = 2 • a - b}

theorem twoSubSet_def {G : Type*} [AddCommGroup G] (A : Set G) :
    twoSubSet A = {x : G | ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ x = 2 • a - b} := by
  rfl

@[simp, grind =]
theorem mem_twoSubSet_iff {G : Type*} [AddCommGroup G] {A : Set G} {x : G} :
    x ∈ twoSubSet A ↔ ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ x = 2 • a - b := by
  rfl

/-- Monotonicity of `twoSubSet` under set inclusion. -/
theorem twoSubSet_mono {G : Type*} [AddCommGroup G] {A B : Set G} (hAB : A ⊆ B) :
    twoSubSet A ⊆ twoSubSet B := by
  intro x hx
  rcases mem_twoSubSet_iff.mp hx with ⟨a, ha, b, hb, hab, rfl⟩
  exact mem_twoSubSet_iff.mpr ⟨a, hAB ha, b, hAB hb, hab, rfl⟩

/-- A subset `A` of an additive commutative group is `(2, -1)`-avoiding if it is disjoint from
`twoSubSet A`. -/
def IsTwoMinusOneAvoiding {G : Type*} [AddCommGroup G] (A : Set G) : Prop :=
  Disjoint A (twoSubSet A)

theorem isTwoMinusOneAvoiding_def {G : Type*} [AddCommGroup G] (A : Set G) :
    IsTwoMinusOneAvoiding A ↔ Disjoint A (twoSubSet A) := by
  rfl

theorem isTwoMinusOneAvoiding_iff {G : Type*} [AddCommGroup G] {A : Set G} :
    IsTwoMinusOneAvoiding A ↔ Disjoint A (twoSubSet A) := by
  rfl

/-- Elementwise characterization of `(2, -1)`-avoidance. -/
theorem isTwoMinusOneAvoiding_iff_forall {G : Type*} [AddCommGroup G] {A : Set G} :
    IsTwoMinusOneAvoiding A ↔ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 2 • a - b ∉ A := by
  rw [isTwoMinusOneAvoiding_iff, Set.disjoint_left]
  constructor
  · intro h a ha b hb hab hmem
    exact h hmem (mem_twoSubSet_iff.mpr ⟨a, ha, b, hb, hab, rfl⟩)
  · intro h x hx hmem
    rcases mem_twoSubSet_iff.mp hmem with ⟨a, ha, b, hb, hab, rfl⟩
    exact h a ha b hb hab hx

/-- A subset `A` of an additive commutative group is complete `(2, -1)`-avoiding if it is
`(2, -1)`-avoiding and `A ∪ twoSubSet A = Set.univ`. -/
def CompleteTwoMinusOneAvoiding {G : Type*} [AddCommGroup G] (A : Set G) : Prop :=
  IsTwoMinusOneAvoiding A ∧ A ∪ twoSubSet A = Set.univ

theorem completeTwoMinusOneAvoiding_def {G : Type*} [AddCommGroup G] (A : Set G) :
    CompleteTwoMinusOneAvoiding A ↔ IsTwoMinusOneAvoiding A ∧ A ∪ twoSubSet A = Set.univ := by
  rfl

theorem completeTwoMinusOneAvoiding_iff {G : Type*} [AddCommGroup G] {A : Set G} :
    CompleteTwoMinusOneAvoiding A ↔ Disjoint A (twoSubSet A) ∧ A ∪ twoSubSet A = Set.univ := by
  rw [completeTwoMinusOneAvoiding_def, isTwoMinusOneAvoiding_iff]

/-- Projection to `IsTwoMinusOneAvoiding` from `CompleteTwoMinusOneAvoiding`. -/
theorem CompleteTwoMinusOneAvoiding.isTwoMinusOneAvoiding {G : Type*} [AddCommGroup G]
    {A : Set G} (hA : CompleteTwoMinusOneAvoiding A) : IsTwoMinusOneAvoiding A :=
  (completeTwoMinusOneAvoiding_def A |>.mp hA).1

/-- Projection to `A ∪ twoSubSet A = Set.univ` from `CompleteTwoMinusOneAvoiding`. -/
theorem CompleteTwoMinusOneAvoiding.union_eq_univ {G : Type*} [AddCommGroup G] {A : Set G}
    (hA : CompleteTwoMinusOneAvoiding A) : A ∪ twoSubSet A = Set.univ :=
  (completeTwoMinusOneAvoiding_def A |>.mp hA).2

/-- Every outside element of a complete `(2, -1)`-avoiding set belongs to `twoSubSet A`. -/
theorem CompleteTwoMinusOneAvoiding.mem_twoSubSet_of_notMem {G : Type*} [AddCommGroup G]
    {A : Set G} (hA : CompleteTwoMinusOneAvoiding A) {x : G} (hx : x ∉ A) :
    x ∈ twoSubSet A := by
  have hmem : x ∈ A ∪ twoSubSet A := hA.union_eq_univ.symm ▸ Set.mem_univ x
  exact hmem.resolve_left hx

/-- Trivial counting bound: any finite complete `(2, -1)`-avoiding subset `A` of a finite additive
commutative group `G` satisfies `Nat.card G ≤ A.card ^ 2`. -/
theorem natCard_le_sq_of_completeTwoMinusOneAvoiding {G : Type*} [AddCommGroup G] [Finite G]
    {A : Finset G} (hA : CompleteTwoMinusOneAvoiding (A : Set G)) :
    Nat.card G ≤ A.card ^ 2 := by
  classical
  cases nonempty_fintype G
  rw [Nat.card_eq_fintype_card]
  let P : Finset (G × G) := (A ×ˢ A).filter fun p ↦ p.1 ≠ p.2
  let cov : Finset G := A ∪ P.image fun p ↦ 2 • p.1 - p.2
  have huniv : cov = Finset.univ := by
    ext x
    simp only [cov, P, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, iff_true, Prod.exists]
    by_cases hx : x ∈ A
    · exact Or.inl hx
    · right
      have hx' : x ∉ (A : Set G) := by simpa using hx
      obtain ⟨a, ha, b, hb, hab, rfl⟩ := mem_twoSubSet_iff.mp (hA.mem_twoSubSet_of_notMem hx')
      exact ⟨a, b, ⟨⟨ha, hb⟩, hab⟩, rfl⟩
  have hP_le : P.card ≤ A.card * (A.card - 1) := by
    have hdiag : (A ×ˢ A).card = P.card + ((A ×ˢ A).filter fun p ↦ p.1 = p.2).card := by
      have h := (Finset.card_filter_add_card_filter_not
        (s := A ×ˢ A) (fun p : G × G ↦ p.1 ≠ p.2)).symm
      simpa only [P, not_ne_iff] using h
    have hdiag_card : ((A ×ˢ A).filter fun p ↦ p.1 = p.2).card = A.card := by
      refine Finset.card_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h12 ↦ ?_)
        (fun a ha ↦ ⟨(a, a), ?_, rfl⟩)
      · exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      · have he1 : p₁.1 = p₁.2 := (Finset.mem_filter.mp hp₁).2
        have he2 : p₂.1 = p₂.2 := (Finset.mem_filter.mp hp₂).2
        exact Prod.ext h12 (he1.symm.trans (h12.trans he2))
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, ha⟩, rfl⟩
    rw [Finset.card_product, hdiag_card] at hdiag
    rcases hcard : A.card with _ | k
    · simp [hcard] at hdiag; omega
    · rw [hcard, Nat.mul_succ] at hdiag
      rw [Nat.add_sub_cancel]
      omega
  have hA_pos : 1 ≤ A.card := by
    by_contra h0
    have hemp : A = ∅ := Finset.card_eq_zero.mp (by omega)
    have h0mem : (0 : G) ∈ cov := huniv ▸ Finset.mem_univ 0
    simp [cov, P, hemp] at h0mem
  calc
    Fintype.card G = cov.card := by rw [huniv, Finset.card_univ]
    _ ≤ A.card + (P.image fun p ↦ 2 • p.1 - p.2).card := Finset.card_union_le _ _
    _ ≤ A.card + P.card := Nat.add_le_add_left Finset.card_image_le _
    _ ≤ A.card + A.card * (A.card - 1) := Nat.add_le_add_left hP_le _
    _ = A.card ^ 2 := by
      rcases Nat.exists_eq_add_of_le' hA_pos with ⟨k, hk⟩
      rw [hk, Nat.add_sub_cancel, sq, Nat.mul_succ, Nat.add_comm]

/-! ### Minimum cardinality invariants -/

/-- The minimum cardinality `a(3-AP, G)` of a finite complete `3`-AP-free subset of an additive
commutative group `G`. -/
noncomputable def minCompleteThreeAPFreeCard (G : Type*) [AddCommGroup G] : ℕ :=
  sInf {n : ℕ | ∃ A : Finset G, CompleteThreeAPFree (A : Set G) ∧ A.card = n}

theorem minCompleteThreeAPFreeCard_def (G : Type*) [AddCommGroup G] :
    minCompleteThreeAPFreeCard G =
      sInf {n : ℕ | ∃ A : Finset G, CompleteThreeAPFree (A : Set G) ∧ A.card = n} := by
  rfl

private theorem exists_completeThreeAPFree_superset_aux {G : Type*} [AddCommMonoid G]
    [Fintype G] :
    ∀ (k : ℕ) (A : Finset G), DistinctThreeAPFree (A : Set G) → Fintype.card G - A.card ≤ k →
      ∃ B : Finset G, A ⊆ B ∧ CompleteThreeAPFree (B : Set G)
  | 0, A, hA, hk => by
      classical
      by_cases hcomp : CompleteThreeAPFree (A : Set G)
      · exact ⟨A, Finset.Subset.rfl, hcomp⟩
      · exfalso
        rw [completeThreeAPFree_iff] at hcomp
        push Not at hcomp
        obtain ⟨x, hx, _⟩ := hcomp hA
        have hcard : A.card = Fintype.card G :=
          Nat.le_antisymm (Finset.card_le_univ A) (Nat.sub_eq_zero_iff_le.mp (Nat.le_zero.mp hk))
        have huniv : A = Finset.univ := Finset.eq_univ_of_card A hcard
        exact hx (by simp [huniv])
  | k + 1, A, hA, hk => by
      classical
      by_cases hcomp : CompleteThreeAPFree (A : Set G)
      · exact ⟨A, Finset.Subset.rfl, hcomp⟩
      · rw [completeThreeAPFree_iff] at hcomp
        push Not at hcomp
        obtain ⟨x, hx, hins⟩ := hcomp hA
        have hx' : x ∉ A := by simpa using hx
        have hA' : DistinctThreeAPFree ((insert x A : Finset G) : Set G) := by
          simpa [Finset.coe_insert] using hins
        have hk' : Fintype.card G - (insert x A).card ≤ k := by
          rw [Finset.card_insert_of_notMem hx']
          have hlt : A.card < Fintype.card G := by
            by_contra hge
            have hcard : A.card = Fintype.card G :=
              Nat.le_antisymm (Finset.card_le_univ A) (Nat.not_lt.mp hge)
            have huniv : A = Finset.univ := Finset.eq_univ_of_card A hcard
            exact hx' (by simp [huniv])
          omega
        obtain ⟨B, hAB, hB⟩ := exists_completeThreeAPFree_superset_aux k (insert x A) hA' hk'
        exact ⟨B, Finset.Subset.trans (Finset.subset_insert x A) hAB, hB⟩

/-- Every finite `3`-AP-free subset of a finite additive commutative group extends to a complete
`3`-AP-free subset. -/
theorem exists_completeThreeAPFree_superset {G : Type*} [AddCommGroup G] [Finite G]
    (A : Finset G) (hA : DistinctThreeAPFree (A : Set G)) :
    ∃ B : Finset G, A ⊆ B ∧ CompleteThreeAPFree (B : Set G) := by
  cases nonempty_fintype G
  exact exists_completeThreeAPFree_superset_aux (Fintype.card G - A.card) A hA le_rfl

/-- Every finite additive commutative group admits a complete `3`-AP-free subset. -/
theorem exists_completeThreeAPFree (G : Type*) [AddCommGroup G] [Finite G] :
    ∃ A : Finset G, CompleteThreeAPFree (A : Set G) := by
  obtain ⟨B, _, hB⟩ :=
    exists_completeThreeAPFree_superset (∅ : Finset G) (by simp)
  exact ⟨B, hB⟩

/-- Specification of `minCompleteThreeAPFreeCard`: there exists a complete `3`-AP-free subset of
`G` attaining `minCompleteThreeAPFreeCard G`. -/
theorem minCompleteThreeAPFreeCard_spec (G : Type*) [AddCommGroup G] [Finite G] :
    ∃ A : Finset G, CompleteThreeAPFree (A : Set G) ∧ A.card = minCompleteThreeAPFreeCard G := by
  rw [minCompleteThreeAPFreeCard_def]
  obtain ⟨A, hA⟩ := exists_completeThreeAPFree G
  exact Nat.sInf_mem
    (s := {n : ℕ | ∃ B : Finset G, CompleteThreeAPFree (B : Set G) ∧ B.card = n})
    ⟨A.card, A, hA, rfl⟩

/-- Every finite complete `3`-AP-free subset has cardinality at least
`minCompleteThreeAPFreeCard G`. -/
theorem minCompleteThreeAPFreeCard_le_of_completeThreeAPFree {G : Type*} [AddCommGroup G]
    {A : Finset G} (hA : CompleteThreeAPFree (A : Set G)) :
    minCompleteThreeAPFreeCard G ≤ A.card := by
  rw [minCompleteThreeAPFreeCard_def]
  exact Nat.sInf_le ⟨A, hA, rfl⟩

/-- Lower-bound principle for `minCompleteThreeAPFreeCard G`. -/
theorem le_minCompleteThreeAPFreeCard_of_forall {G : Type*} [AddCommGroup G] [Finite G] {k : ℕ}
    (h : ∀ A : Finset G, CompleteThreeAPFree (A : Set G) → k ≤ A.card) :
    k ≤ minCompleteThreeAPFreeCard G := by
  obtain ⟨A, hA, hcard⟩ := minCompleteThreeAPFreeCard_spec G
  exact hcard ▸ h A hA

/-- Every complete `3`-AP-free subset of a finite additive commutative group is nonempty, so
`1 ≤ minCompleteThreeAPFreeCard G`. -/
theorem one_le_minCompleteThreeAPFreeCard (G : Type*) [AddCommGroup G] [Finite G] :
    1 ≤ minCompleteThreeAPFreeCard G := by
  refine le_minCompleteThreeAPFreeCard_of_forall fun A hA ↦ ?_
  by_contra h0
  have hemp : A = ∅ := Finset.card_eq_zero.mp (by omega)
  have hnot := hA.not_distinctThreeAPFree_insert (x := (0 : G)) (by simp [hemp])
  simp [hemp] at hnot

/-- The minimum cardinality `a_{(2,-1)}(G)` in `ℕ∞` of a complete `(2, -1)`-avoiding subset of an
additive commutative group `G`, equal to `⊤` when no finite complete `(2, -1)`-avoiding subset
exists. -/
noncomputable def minCompleteTwoMinusOneCard (G : Type*) [AddCommGroup G] : ℕ∞ :=
  ⨅ (A : Finset G) (_ : CompleteTwoMinusOneAvoiding (A : Set G)), (A.card : ℕ∞)

theorem minCompleteTwoMinusOneCard_def (G : Type*) [AddCommGroup G] :
    minCompleteTwoMinusOneCard G =
      ⨅ (A : Finset G) (_ : CompleteTwoMinusOneAvoiding (A : Set G)), (A.card : ℕ∞) := by
  rfl

/-- Upper-bound principle for `minCompleteTwoMinusOneCard G` from an explicit complete
`(2, -1)`-avoiding subset. -/
theorem minCompleteTwoMinusOneCard_le_of_complete {G : Type*} [AddCommGroup G]
    {A : Finset G} (hA : CompleteTwoMinusOneAvoiding (A : Set G)) :
    minCompleteTwoMinusOneCard G ≤ A.card := by
  rw [minCompleteTwoMinusOneCard_def]
  exact iInf₂_le A hA

/-- `minCompleteTwoMinusOneCard G = ⊤` if and only if no finite complete `(2, -1)`-avoiding subset
of `G` exists. -/
theorem minCompleteTwoMinusOneCard_eq_top_iff (G : Type*) [AddCommGroup G] :
    minCompleteTwoMinusOneCard G = ⊤ ↔
      ∀ A : Finset G, ¬ CompleteTwoMinusOneAvoiding (A : Set G) := by
  simp [minCompleteTwoMinusOneCard_def]

/-- Lower-bound principle for `minCompleteTwoMinusOneCard G`. -/
theorem le_minCompleteTwoMinusOneCard_of_forall {G : Type*} [AddCommGroup G] {k : ℕ}
    (h : ∀ A : Finset G, CompleteTwoMinusOneAvoiding (A : Set G) → (k : ℕ∞) ≤ A.card) :
    (k : ℕ∞) ≤ minCompleteTwoMinusOneCard G := by
  rw [minCompleteTwoMinusOneCard_def]
  exact le_iInf₂ h

/-! ### Coverage characterization and relation between `(2, -1)`-avoidance and `3`-AP-freeness -/

/-- A subset `A` of an additive commutative group is complete `3`-AP-free if and only if it is
`DistinctThreeAPFree` and every outside element `x ∉ A` is covered either as an endpoint
`x = 2 • a - b` or as a midpoint `2 • x = a + b` of two distinct elements `a, b ∈ A`. -/
theorem completeThreeAPFree_iff_coverage {G : Type*} [AddCommGroup G] {A : Set G} :
    CompleteThreeAPFree A ↔
      DistinctThreeAPFree A ∧
        ∀ x ∉ A,
          (∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ x = 2 • a - b) ∨
            (∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ 2 • x = a + b) := by
  rw [completeThreeAPFree_iff]
  refine and_congr_right fun hA ↦ forall₂_congr fun x hx ↦ ?_
  rw [distinctThreeAPFree_insert hx]
  constructor
  · intro hnot
    have hnot' :
        ¬ ((∀ a ∈ A, ∀ b ∈ A, a ≠ b → x ≠ 2 • a - b) ∧
          (∀ a ∈ A, ∀ b ∈ A, a ≠ b → 2 • x ≠ a + b)) :=
      fun h ↦ hnot ⟨hA, h⟩
    rcases not_and_or.mp hnot' with h1 | h2
    · push Not at h1
      exact Or.inl h1
    · push Not at h2
      exact Or.inr h2
  · rintro (⟨a, ha, b, hb, hab, hx_eq⟩ | ⟨a, ha, b, hb, hab, hx_eq⟩) ⟨_, hend, hmid⟩
    · exact hend a ha b hb hab hx_eq
    · exact hmid a ha b hb hab hx_eq

/-- `(2, -1)`-avoidance coincides with Mathlib's `ThreeAPFree` in any additive commutative
group. -/
theorem isTwoMinusOneAvoiding_iff_threeAPFree {G : Type*} [AddCommGroup G] {A : Set G} :
    IsTwoMinusOneAvoiding A ↔ ThreeAPFree A := by
  rw [isTwoMinusOneAvoiding_iff_forall]
  constructor
  · intro h a ha b hb c hc habc
    by_contra hab
    have hc_eq : c = 2 • b - a := by
      rw [two_nsmul]
      calc
        c = (a + c) - a := by abel
        _ = (b + b) - a := by rw [habc]
    exact h b hb a ha (Ne.symm hab) (hc_eq ▸ hc)
  · intro h a ha b hb hab hmem
    have heq : b + (2 • a - b) = a + a := by
      rw [two_nsmul]
      abel
    exact hab (h hb ha hmem heq).symm

/-- Every `(2, -1)`-avoiding set satisfies Mathlib's `ThreeAPFree`. -/
theorem IsTwoMinusOneAvoiding.threeAPFree {G : Type*} [AddCommGroup G] {A : Set G}
    (hA : IsTwoMinusOneAvoiding A) : ThreeAPFree A :=
  isTwoMinusOneAvoiding_iff_threeAPFree.mp hA

/-- Every `(2, -1)`-avoiding set avoids three-distinct-element `3`-term arithmetic progressions. -/
theorem IsTwoMinusOneAvoiding.distinctThreeAPFree {G : Type*} [AddCommGroup G] {A : Set G}
    (hA : IsTwoMinusOneAvoiding A) : DistinctThreeAPFree A :=
  distinctThreeAPFree_of_threeAPFree hA.threeAPFree

/-- Every complete `(2, -1)`-avoiding set is complete `3`-AP-free. -/
theorem CompleteTwoMinusOneAvoiding.completeThreeAPFree {G : Type*} [AddCommGroup G] {A : Set G}
    (hA : CompleteTwoMinusOneAvoiding A) : CompleteThreeAPFree A := by
  rw [completeThreeAPFree_iff_coverage]
  refine ⟨hA.isTwoMinusOneAvoiding.distinctThreeAPFree, fun x hx ↦ Or.inl ?_⟩
  exact mem_twoSubSet_iff.mp (hA.mem_twoSubSet_of_notMem hx)

/-- Multiplication by `2` is injective on any finite additive commutative group of odd order. -/
theorem two_nsmul_injective_of_odd_card {G : Type*} [AddCommGroup G]
    (hodd : Odd (Nat.card G)) : Function.Injective (fun x : G ↦ 2 • x) := by
  intro x y hxy
  change 2 • x = 2 • y at hxy
  have hsub : 2 • (x - y) = 0 := by
    rw [nsmul_sub, hxy, sub_self]
  have hdvd2 : addOrderOf (x - y) ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero hsub
  have hdvdG : addOrderOf (x - y) ∣ Nat.card G := addOrderOf_dvd_natCard (x - y)
  have hodd_ord : Odd (addOrderOf (x - y)) := hodd.of_dvd_nat hdvdG
  have hord1 : addOrderOf (x - y) = 1 := by
    have hle := Nat.le_of_dvd (by decide) hdvd2
    rcases hodd_ord with ⟨m, hm⟩
    omega
  have hzero : (1 : ℕ) • (x - y) = 0 := by
    rw [← hord1]
    exact addOrderOf_nsmul_eq_zero (x - y)
  rw [one_nsmul] at hzero
  exact sub_eq_zero.mp hzero

/-- Multiplication by `2` is surjective on any finite additive commutative group of odd order. -/
theorem two_nsmul_surjective_of_odd_card {G : Type*} [AddCommGroup G] [Finite G]
    (hodd : Odd (Nat.card G)) : Function.Surjective (fun x : G ↦ 2 • x) :=
  Finite.surjective_of_injective (two_nsmul_injective_of_odd_card hodd)

/-- In a finite additive commutative group of odd order, avoiding three-distinct-element `3`-term
arithmetic progressions is equivalent to Mathlib's `ThreeAPFree`. -/
theorem distinctThreeAPFree_iff_threeAPFree_of_odd_card {G : Type*} [AddCommGroup G]
    (hodd : Odd (Nat.card G)) {A : Set G} :
    DistinctThreeAPFree A ↔ ThreeAPFree A := by
  refine ⟨fun hA a ha b hb c hc habc ↦ ?_, distinctThreeAPFree_of_threeAPFree⟩
  rw [distinctThreeAPFree_iff] at hA
  rcases hA ha hb hc habc with h | h | h
  · exact h
  · subst h
    exact add_right_cancel habc
  · subst h
    apply two_nsmul_injective_of_odd_card hodd
    simpa [two_nsmul] using habc

/-- In a finite additive commutative group of odd order, `(2, -1)`-avoidance is equivalent to
avoiding non-trivial three-distinct-element `3`-term arithmetic progressions. -/
theorem isTwoMinusOneAvoiding_iff_distinctThreeAPFree_of_odd_card {G : Type*} [AddCommGroup G]
    (hodd : Odd (Nat.card G)) {A : Set G} :
    IsTwoMinusOneAvoiding A ↔ DistinctThreeAPFree A :=
  isTwoMinusOneAvoiding_iff_threeAPFree.trans
    (distinctThreeAPFree_iff_threeAPFree_of_odd_card hodd).symm

/-- In a finite additive commutative group of odd order, `CompleteThreeAPFree` is equivalent to
maximality with respect to Mathlib's `ThreeAPFree`. -/
theorem completeThreeAPFree_iff_threeAPFree_of_odd_card {G : Type*} [AddCommGroup G]
    (hodd : Odd (Nat.card G)) {A : Set G} :
    CompleteThreeAPFree A ↔ ThreeAPFree A ∧ ∀ x ∉ A, ¬ ThreeAPFree (insert x A) := by
  simp_rw [completeThreeAPFree_iff, distinctThreeAPFree_iff_threeAPFree_of_odd_card hodd]

/-- For every additive commutative group `G`, the minimum finite complete `3`-AP-free cardinality
is bounded above by the minimum finite complete `(2, -1)`-avoiding cardinality. -/
theorem minCompleteThreeAPFreeCard_le_minCompleteTwoMinusOneCard {G : Type*} [AddCommGroup G] :
    (minCompleteThreeAPFreeCard G : ℕ∞) ≤ minCompleteTwoMinusOneCard G := by
  refine le_minCompleteTwoMinusOneCard_of_forall fun A hA ↦ ?_
  exact Nat.cast_le.mpr
    (minCompleteThreeAPFreeCard_le_of_completeThreeAPFree hA.completeThreeAPFree)

/-! ### Additive equivalence transport and decidability -/

/-- Additive equivalences commute with `twoSubSet`. -/
theorem twoSubSet_image_addEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (A : Set G) :
    twoSubSet (e '' A) = e '' twoSubSet A := by
  ext y
  simp only [mem_twoSubSet_iff, Set.mem_image]
  constructor
  · rintro ⟨a', ⟨a, ha, rfl⟩, b', ⟨b, hb, rfl⟩, hab', rfl⟩
    refine ⟨2 • a - b, ⟨a, ha, b, hb, fun h ↦ hab' (congrArg e h), rfl⟩, ?_⟩
    simp [map_sub, map_nsmul]
  · rintro ⟨x, ⟨a, ha, b, hb, hab, rfl⟩, rfl⟩
    refine ⟨e a, ⟨a, ha, rfl⟩, e b, ⟨b, hb, rfl⟩, fun h ↦ hab (e.injective h), ?_⟩
    simp [map_sub, map_nsmul]

/-- Invariance of `DistinctThreeAPFree` under additive equivalences. -/
theorem DistinctThreeAPFree.image_addEquiv {G H : Type*} [AddCommMonoid G] [AddCommMonoid H]
    (e : G ≃+ H) {A : Set G} :
    DistinctThreeAPFree (e '' A) ↔ DistinctThreeAPFree A := by
  rw [distinctThreeAPFree_iff, distinctThreeAPFree_iff]
  constructor
  · intro h a ha b hb c hc habc
    have heq : e a + e c = e b + e b := by
      rw [← map_add, ← map_add, habc]
    rcases h ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩ heq with h1 | h2 | h3
    · exact Or.inl (e.injective h1)
    · exact Or.inr (Or.inl (e.injective h2))
    · exact Or.inr (Or.inr (e.injective h3))
  · rintro h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ habc
    have heq : a + c = b + b := e.injective (by simpa [map_add] using habc)
    rcases h ha hb hc heq with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

/-- Invariance of `IsTwoMinusOneAvoiding` under additive equivalences. -/
theorem IsTwoMinusOneAvoiding.image_addEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) {A : Set G} :
    IsTwoMinusOneAvoiding (e '' A) ↔ IsTwoMinusOneAvoiding A := by
  rw [isTwoMinusOneAvoiding_iff, isTwoMinusOneAvoiding_iff, twoSubSet_image_addEquiv,
    Set.disjoint_image_iff e.injective]

/-- Invariance of `CompleteThreeAPFree` under additive equivalences. -/
theorem CompleteThreeAPFree.image_addEquiv {G H : Type*} [AddCommMonoid G] [AddCommMonoid H]
    (e : G ≃+ H) {A : Set G} :
    CompleteThreeAPFree (e '' A) ↔ CompleteThreeAPFree A := by
  rw [completeThreeAPFree_iff, completeThreeAPFree_iff, DistinctThreeAPFree.image_addEquiv]
  refine and_congr_right fun _ ↦ ⟨fun h x hx hins ↦ ?_, fun h y hy hins ↦ ?_⟩
  · refine h (e x) (fun ⟨y, hy, hyx⟩ ↦ hx (e.injective hyx ▸ hy)) ?_
    rwa [← Set.image_insert_eq, DistinctThreeAPFree.image_addEquiv]
  · refine h (e.symm y) (fun hmem ↦ hy ⟨e.symm y, hmem, e.apply_symm_apply y⟩) ?_
    have himg : e '' insert (e.symm y) A = insert y (e '' A) := by
      rw [Set.image_insert_eq, e.apply_symm_apply]
    exact (DistinctThreeAPFree.image_addEquiv e).mp (himg ▸ hins)

/-- Invariance of `CompleteTwoMinusOneAvoiding` under additive equivalences. -/
theorem CompleteTwoMinusOneAvoiding.image_addEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) {A : Set G} :
    CompleteTwoMinusOneAvoiding (e '' A) ↔ CompleteTwoMinusOneAvoiding A := by
  rw [completeTwoMinusOneAvoiding_def, completeTwoMinusOneAvoiding_def,
    IsTwoMinusOneAvoiding.image_addEquiv, twoSubSet_image_addEquiv, ← Set.image_union]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext x
    simp only [Set.mem_univ, iff_true]
    rcases h.symm ▸ Set.mem_univ (e x) with ⟨z, hz, hzx⟩
    exact e.injective hzx ▸ hz
  · rw [h, Set.image_univ_of_surjective e.surjective]

/-- Invariance of `minCompleteThreeAPFreeCard` under additive group isomorphism. -/
theorem minCompleteThreeAPFreeCard_congr {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Finite G] [Finite H] (e : G ≃+ H) :
    minCompleteThreeAPFreeCard G = minCompleteThreeAPFreeCard H := by
  apply le_antisymm
  · refine le_minCompleteThreeAPFreeCard_of_forall fun B hB ↦ ?_
    let A : Finset G := B.map e.symm.toEquiv.toEmbedding
    have hcoe : (A : Set G) = e.symm '' (B : Set H) := by ext; simp [A]
    have hA : CompleteThreeAPFree (A : Set G) := by
      rwa [hcoe, CompleteThreeAPFree.image_addEquiv]
    simpa [A] using minCompleteThreeAPFreeCard_le_of_completeThreeAPFree hA
  · refine le_minCompleteThreeAPFreeCard_of_forall fun A hA ↦ ?_
    let B : Finset H := A.map e.toEquiv.toEmbedding
    have hcoe : (B : Set H) = e '' (A : Set G) := by ext; simp [B]
    have hB : CompleteThreeAPFree (B : Set H) := by
      rwa [hcoe, CompleteThreeAPFree.image_addEquiv]
    simpa [B] using minCompleteThreeAPFreeCard_le_of_completeThreeAPFree hB

/-- Invariance of `minCompleteTwoMinusOneCard` under additive group isomorphism. -/
theorem minCompleteTwoMinusOneCard_congr {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) :
    minCompleteTwoMinusOneCard G = minCompleteTwoMinusOneCard H := by
  apply le_antisymm
  · rw [minCompleteTwoMinusOneCard_def H]
    refine le_iInf₂ fun B hB ↦ ?_
    let A : Finset G := B.map e.symm.toEquiv.toEmbedding
    have hcoe : (A : Set G) = e.symm '' (B : Set H) := by ext; simp [A]
    have hA : CompleteTwoMinusOneAvoiding (A : Set G) := by
      rwa [hcoe, CompleteTwoMinusOneAvoiding.image_addEquiv]
    simpa [A] using minCompleteTwoMinusOneCard_le_of_complete hA
  · rw [minCompleteTwoMinusOneCard_def G]
    refine le_iInf₂ fun A hA ↦ ?_
    let B : Finset H := A.map e.toEquiv.toEmbedding
    have hcoe : (B : Set H) = e '' (A : Set G) := by ext; simp [B]
    have hB : CompleteTwoMinusOneAvoiding (B : Set H) := by
      rwa [hcoe, CompleteTwoMinusOneAvoiding.image_addEquiv]
    simpa [B] using minCompleteTwoMinusOneCard_le_of_complete hB

/-- Decidability of `DistinctThreeAPFree` on finite sets. -/
scoped instance instDecidableDistinctThreeAPFree {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (A : Finset G) : Decidable (DistinctThreeAPFree (A : Set G)) :=
  decidable_of_iff
    (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + c = b + b → a = b ∨ b = c ∨ a = c)
    (by rw [distinctThreeAPFree_iff]; simp)

/-- Decidability of `CompleteThreeAPFree` on finite sets in a finite additive commutative group. -/
scoped instance instDecidableCompleteThreeAPFree {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A : Finset G) : Decidable (CompleteThreeAPFree (A : Set G)) :=
  decidable_of_iff
    (DistinctThreeAPFree (A : Set G) ∧
      ∀ x : G, x ∉ A →
        (∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ x = 2 • a - b) ∨
          (∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ 2 • x = a + b))
    (by
      rw [completeThreeAPFree_iff_coverage]
      refine and_congr_right fun _ ↦ forall_congr' ?_; simp)

/-- Decidability of `IsTwoMinusOneAvoiding` on finite sets. -/
scoped instance instDecidableIsTwoMinusOneAvoiding {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) : Decidable (IsTwoMinusOneAvoiding (A : Set G)) :=
  decidable_of_iff (∀ a ∈ A, ∀ b ∈ A, a ≠ b → 2 • a - b ∉ A)
    (by rw [isTwoMinusOneAvoiding_iff_forall]; simp)

/-- Decidability of `CompleteTwoMinusOneAvoiding` on finite sets in a finite additive commutative
group. -/
scoped instance instDecidableCompleteTwoMinusOneAvoiding {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A : Finset G) : Decidable (CompleteTwoMinusOneAvoiding (A : Set G)) :=
  decidable_of_iff
    (IsTwoMinusOneAvoiding (A : Set G) ∧
      ∀ x : G, x ∈ A ∨ ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ x = 2 • a - b)
    (by
      rw [completeTwoMinusOneAvoiding_def, Set.eq_univ_iff_forall]
      refine and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
      simp [mem_twoSubSet_iff])

end Papers.arxiv_2606_30186
