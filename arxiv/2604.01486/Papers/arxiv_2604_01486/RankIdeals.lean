module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volkan Yildiz, "Translation Monoids and
   Recursive Evaluation in Finite Binary Algebras", arXiv:2604.01486,
   https://arxiv.org/abs/2604.01486v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.ReesMatrix
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2604_01486.Defs

import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Logic.Equiv.Defs
import Papers.arxiv_2604_01486.ContextMonoid

/-!
# Rank Ideals, Minimal Ideal, and Green's J-Relation in Translation Monoids

This module formalizes the semigroup-theoretic results of Section 3 of Volkan Yildiz's
*Translation Monoids and Recursive Evaluation in Finite Binary Algebras* (`arXiv:2604.01486v1`):

1. Monotonicity of image rank under left, right, and two-sided multiplication in `Function.End A`
   and `translationMonoid A`.
2. Rank-bounded two-sided ideals `rankIdeal A r` (both as `Semigroup.IsTwoSidedIdeal` and bundled
   as `Semigroup.TwoSidedIdeal (translationMonoid A)`), forming an inclusion chain.
3. Single-`\mathcal{J}`-class structure of the minimum-rank layer `minRankIdeal A` and its
   identification with the unique minimal nonempty two-sided ideal
   `Semigroup.minimalIdeal (translationMonoid A)`.
4. Invariance of rank along Green's `\mathcal{J}`-classes.
5. Non-collapse of finite group translation monoids: every element of `translationMonoid G` is a
   bijection of rank `Fintype.card G`, `T(G)` admits no proper nonempty rank ideal, and arbitrary
   context-map depth cannot force lower rank (witnessed on `Multiplicative (ZMod 2)`).

## Main declarations

- `rank_mul_left_le`, `rank_mul_right_le`, `rank_mul_le`, `rank_coe_mul_left_le`,
  `rank_coe_mul_right_le`, `rank_coe_mul_le`.
- `isTwoSidedIdeal_rankIdeal`, `rankIdealTwoSided`, `rankIdeal_mono`, `rankIdealTwoSided_mono`.
- `greenJLE_of_rank_eq_minRank`, `greenJ_of_rank_eq_minRank`.
- `isTwoSidedIdeal_minRankIdeal`, `minRankIdealTwoSided`, `minRankIdeal_nonempty`,
  `minRankIdeal_subset_of_isTwoSidedIdeal`, `minRankIdeal_minimal`,
  `minRankIdeal_eq_minimalIdeal`.
- `rank_le_of_greenJLE`, `rank_eq_of_greenJ`, `minRankIdeal_eq_greenJClass`.
- `bijective_of_mem_translationMonoid_group`, `rank_eq_card_of_group`, `minRank_eq_card_of_group`,
  `rankIdeal_eq_empty_of_lt_card_of_group`, `rankIdeal_eq_univ_of_card_le_of_group`,
  `exists_depth_contextMap_full_rank_of_group`, `rank_contextMap_of_group`,
  `no_eventual_collapse_witness`.

## Source correspondence

- `MonoidCatalan.tex` (`arXiv:2604.01486v1`), Section 3:
  - `prop:rank-monotonicity`: `rank_mul_le`, `rank_coe_mul_le`.
  - `cor:rank-ideals`: `isTwoSidedIdeal_rankIdeal`, `rankIdealTwoSided`, `rankIdeal_mono`.
  - `prop:min-rank-single-J-class`: `greenJ_of_rank_eq_minRank`.
  - `cor:minimal-ideal`: `isTwoSidedIdeal_minRankIdeal`, `minRankIdeal_nonempty`,
    `minRankIdeal_minimal`, `minRankIdeal_eq_minimalIdeal`.
  - `prop:J-same-rank`: `rank_eq_of_greenJ`.
  - `prop:no-eventual-collapse`: `bijective_of_mem_translationMonoid_group`,
    `rank_eq_card_of_group`, `rankIdeal_eq_empty_of_lt_card_of_group`,
    `exists_depth_contextMap_full_rank_of_group`, `rank_contextMap_of_group`,
    `no_eventual_collapse_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_01486

/-! ### 1. Rank Monotonicity and Rank-Bounded Ideals -/

/-- Left multiplication cannot increase image rank in `Function.End A`. -/
theorem rank_mul_left_le {A : Type*} [Fintype A] (g f : Function.End A) :
    rank (g * f) ≤ rank f := by
  classical
  rw [rank_eq_card_image, rank_eq_card_image, endToFun_mul, ← Finset.image_image]
  exact Finset.card_image_le

/-- Right multiplication cannot increase image rank in `Function.End A`. -/
theorem rank_mul_right_le {A : Type*} [Fintype A] (f h : Function.End A) :
    rank (f * h) ≤ rank f := by
  rw [rank_eq_card_range, rank_eq_card_range, endToFun_mul]
  exact Nat.card_mono (Set.toFinite _) (Set.range_comp_subset_range _ _)

/-- Two-sided multiplication cannot increase image rank in `Function.End A`. -/
theorem rank_mul_le {A : Type*} [Fintype A] (f g h : Function.End A) :
    rank (g * f * h) ≤ rank f :=
  (rank_mul_right_le (g * f) h).trans (rank_mul_left_le g f)

/-- Left multiplication cannot increase image rank in `translationMonoid A`. -/
theorem rank_coe_mul_left_le {A : Type*} [Fintype A] [Mul A]
    (g f : translationMonoid A) : rank (g * f).1 ≤ rank f.1 :=
  rank_mul_left_le g.1 f.1

/-- Right multiplication cannot increase image rank in `translationMonoid A`. -/
theorem rank_coe_mul_right_le {A : Type*} [Fintype A] [Mul A]
    (f h : translationMonoid A) : rank (f * h).1 ≤ rank f.1 :=
  rank_mul_right_le f.1 h.1

/-- Two-sided multiplication cannot increase image rank in `translationMonoid A`. -/
theorem rank_coe_mul_le {A : Type*} [Fintype A] [Mul A]
    (f g h : translationMonoid A) : rank (g * f * h).1 ≤ rank f.1 :=
  rank_mul_le f.1 g.1 h.1

/-- The rank of any endomorphism on a finite type `A` is at most `Fintype.card A`. -/
theorem rank_le_card {A : Type*} [Fintype A] (f : Function.End A) :
    rank f ≤ Fintype.card A := by
  classical
  rw [rank_eq_card_image]
  exact Finset.card_image_le.trans (Finset.card_univ.le)

/-- Every endomorphism on a nonempty finite type has rank at least `1`. -/
theorem rank_pos_of_nonempty {A : Type*} [Fintype A] [Nonempty A] (f : Function.End A) :
    1 ≤ rank f := by
  classical
  rw [rank_eq_card_image]
  exact Finset.card_pos.mpr ⟨endToFun f (Classical.arbitrary A),
    Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

/-- For every `r : ℕ` (in particular for `1 ≤ r ≤ Fintype.card A`), `rankIdeal A r` is a
two-sided ideal of `translationMonoid A`. -/
theorem isTwoSidedIdeal_rankIdeal {A : Type*} [Fintype A] [Mul A] (r : ℕ) :
    Semigroup.IsTwoSidedIdeal (rankIdeal A r) :=
  Semigroup.isTwoSidedIdeal_iff.mpr
    ⟨fun s f hf ↦
        mem_rankIdeal_iff.mpr ((rank_coe_mul_left_le s f).trans (mem_rankIdeal_iff.mp hf)),
      fun f s hf ↦
        mem_rankIdeal_iff.mpr ((rank_coe_mul_right_le f s).trans (mem_rankIdeal_iff.mp hf))⟩

/-- The rank-bounded subset `rankIdeal A r` packaged as a `Semigroup.TwoSidedIdeal` of
`translationMonoid A`. -/
noncomputable def rankIdealTwoSided (A : Type*) [Fintype A] [Mul A] (r : ℕ) :
    Semigroup.TwoSidedIdeal (translationMonoid A) :=
  Semigroup.TwoSidedIdeal.ofSet (rankIdeal A r) (isTwoSidedIdeal_rankIdeal r)

/-- Coercion of `rankIdealTwoSided A r` to `Set (translationMonoid A)` equals `rankIdeal A r`. -/
theorem coe_rankIdealTwoSided (A : Type*) [Fintype A] [Mul A] (r : ℕ) :
    (rankIdealTwoSided A r : Set (translationMonoid A)) = rankIdeal A r := by
  unfold rankIdealTwoSided
  exact Semigroup.TwoSidedIdeal.coe_ofSet (rankIdeal A r) (isTwoSidedIdeal_rankIdeal r)

/-- Membership in `rankIdealTwoSided A r` characterizes elements of rank at most `r`. -/
@[simp]
theorem mem_rankIdealTwoSided_iff {A : Type*} [Fintype A] [Mul A] {r : ℕ}
    {f : translationMonoid A} :
    f ∈ rankIdealTwoSided A r ↔ rank f.1 ≤ r := by
  unfold rankIdealTwoSided
  rw [Semigroup.TwoSidedIdeal.mem_ofSet, mem_rankIdeal_iff]

/-- The rank ideals `rankIdeal A r` form an increasing chain in `r`. -/
theorem rankIdeal_mono {A : Type*} [Fintype A] [Mul A] {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    rankIdeal A r₁ ⊆ rankIdeal A r₂ :=
  fun _ hf ↦ mem_rankIdeal_iff.mpr ((mem_rankIdeal_iff.mp hf).trans hr)

/-- The bundled rank ideals `rankIdealTwoSided A r` form an increasing chain in `r`. -/
theorem rankIdealTwoSided_mono {A : Type*} [Fintype A] [Mul A] {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    rankIdealTwoSided A r₁ ≤ rankIdealTwoSided A r₂ :=
  fun _ hf ↦ mem_rankIdealTwoSided_iff.mpr ((mem_rankIdealTwoSided_iff.mp hf).trans hr)

/-! ### 2. Single-J-Class Structure and Minimality of the Minimum-Rank Layer -/

private lemma endToFun_pow_range_eq_of_minRank {A : Type*} [Fintype A] [Mul A]
    {g : translationMonoid A} (hg : rank g.1 = minRank A) (f : translationMonoid A) :
    Set.range (endToFun (g * f * g).1) = Set.range (endToFun g.1) := by
  have hsub : Set.range (endToFun (g * f * g).1) ⊆ Set.range (endToFun g.1) := by
    rw [mul_assoc, Submonoid.coe_mul, endToFun_mul]
    exact Set.range_comp_subset_range _ _
  have hrank : rank (g * f * g).1 = rank g.1 :=
    le_antisymm (rank_coe_mul_left_le (g * f) g) (hg ▸ minRank_le (g * f * g))
  have hcard : (Set.range (endToFun g.1)).ncard ≤ (Set.range (endToFun (g * f * g).1)).ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← rank_eq_card_range,
      ← rank_eq_card_range, hrank]
  exact Set.eq_of_subset_of_ncard_le hsub hcard (Set.toFinite _)

/-- Every element `g` attaining `minRank A` lies `≤_J`-below every element `f` of
`translationMonoid A`. -/
theorem greenJLE_of_rank_eq_minRank {A : Type*} [Fintype A] [Mul A]
    {g : translationMonoid A} (hg : rank g.1 = minRank A) (f : translationMonoid A) :
    Semigroup.GreenJLE g f := by
  let S : Set A := Set.range (endToFun g.1)
  have : Finite S := Subtype.finite
  have hrange_eq : Set.range (endToFun (g * f * g).1) = S :=
    endToFun_pow_range_eq_of_minRank hg f
  have hmap : ∀ y : S, endToFun (g * f).1 y.1 ∈ S := fun y ↦ by
    rw [Submonoid.coe_mul, endToFun_mul]
    exact Set.range_comp_subset_range _ _ ⟨y.1, rfl⟩
  let φ : S → S := fun y ↦ ⟨endToFun (g * f).1 y.1, hmap y⟩
  have hsurj : Function.Surjective φ := fun y ↦ by
    have hy : y.1 ∈ Set.range (endToFun (g * f * g).1) := hrange_eq.symm ▸ y.2
    obtain ⟨x, hx⟩ := hy
    refine ⟨⟨endToFun g.1 x, ⟨x, rfl⟩⟩, Subtype.ext ?_⟩
    change endToFun (g * f).1 (endToFun g.1 x) = y.1
    rw [← hx, Submonoid.coe_mul, Submonoid.coe_mul, endToFun_mul]
    rfl
  have hbij : Function.Bijective φ :=
    ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  let σ : Equiv.Perm S := Equiv.ofBijective φ hbij
  have hpow : ∀ (m : ℕ) (y : S),
      ((σ ^ m) y).1 = endToFun ((g * f) ^ m).1 y.1 := by
    intro m
    induction m with
    | zero =>
      intro y
      simp [endToFun_one]
    | succ m ih =>
      intro y
      rw [pow_succ, Equiv.Perm.mul_apply, pow_succ, Submonoid.coe_mul, endToFun_mul]
      exact ih (σ y)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (orderOf_pos σ).ne'
  have hfix : (g * f) ^ (k + 1) * g = g := by
    apply Subtype.ext
    funext x
    have h1 := hpow (orderOf σ) ⟨endToFun g.1 x, ⟨x, rfl⟩⟩
    rw [pow_orderOf_eq_one, Equiv.Perm.one_apply, hk] at h1
    change endToFun ((g * f) ^ (k + 1) * g).1 x = endToFun g.1 x
    rw [Submonoid.coe_mul, endToFun_mul]
    exact h1.symm
  refine Semigroup.greenJLE_monoid_iff.mpr ⟨g, (g * f) ^ k * g, ?_⟩
  rw [← mul_assoc (g * f) ((g * f) ^ k) g, ← pow_succ' (g * f) k]
  exact hfix

/-- Any two elements of `translationMonoid A` of minimum rank are `J`-related. -/
theorem greenJ_of_rank_eq_minRank {A : Type*} [Fintype A] [Mul A]
    {f g : translationMonoid A} (hf : rank f.1 = minRank A) (hg : rank g.1 = minRank A) :
    Semigroup.GreenJ f g :=
  Semigroup.greenJ_iff.mpr ⟨greenJLE_of_rank_eq_minRank hf g, greenJLE_of_rank_eq_minRank hg f⟩

/-- The minimum-rank layer `minRankIdeal A` coincides with the rank ideal `rankIdeal A (minRank A)`.
-/
theorem minRankIdeal_eq_rankIdeal_minRank (A : Type*) [Fintype A] [Mul A] :
    minRankIdeal A = rankIdeal A (minRank A) := by
  ext f
  rw [mem_minRankIdeal_iff, mem_rankIdeal_iff]
  exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (minRank_le f)⟩

/-- The minimum-rank layer `minRankIdeal A` is a two-sided ideal of `translationMonoid A`. -/
theorem isTwoSidedIdeal_minRankIdeal (A : Type*) [Fintype A] [Mul A] :
    Semigroup.IsTwoSidedIdeal (minRankIdeal A) := by
  rw [minRankIdeal_eq_rankIdeal_minRank A]
  exact isTwoSidedIdeal_rankIdeal (minRank A)

/-- The minimum-rank layer `minRankIdeal A` packaged as a `Semigroup.TwoSidedIdeal` of
`translationMonoid A`. -/
noncomputable def minRankIdealTwoSided (A : Type*) [Fintype A] [Mul A] :
    Semigroup.TwoSidedIdeal (translationMonoid A) :=
  Semigroup.TwoSidedIdeal.ofSet (minRankIdeal A) (isTwoSidedIdeal_minRankIdeal A)

/-- Coercion of `minRankIdealTwoSided A` to `Set (translationMonoid A)` equals
`minRankIdeal A`. -/
theorem coe_minRankIdealTwoSided (A : Type*) [Fintype A] [Mul A] :
    (minRankIdealTwoSided A : Set (translationMonoid A)) = minRankIdeal A := by
  unfold minRankIdealTwoSided
  exact Semigroup.TwoSidedIdeal.coe_ofSet (minRankIdeal A) (isTwoSidedIdeal_minRankIdeal A)

/-- Membership in `minRankIdealTwoSided A` characterizes elements attaining `minRank A`. -/
@[simp]
theorem mem_minRankIdealTwoSided_iff {A : Type*} [Fintype A] [Mul A]
    {f : translationMonoid A} :
    f ∈ minRankIdealTwoSided A ↔ rank f.1 = minRank A := by
  unfold minRankIdealTwoSided
  rw [Semigroup.TwoSidedIdeal.mem_ofSet, mem_minRankIdeal_iff]

/-- The minimum-rank ideal `minRankIdeal A` is nonempty. -/
theorem minRankIdeal_nonempty (A : Type*) [Fintype A] [Mul A] :
    (minRankIdeal A).Nonempty := by
  obtain ⟨f, hf⟩ := exists_rank_eq_minRank A
  exact ⟨f, mem_minRankIdeal_iff.mpr hf⟩

/-- Every nonempty two-sided ideal of `translationMonoid A` contains `minRankIdeal A`. -/
theorem minRankIdeal_subset_of_isTwoSidedIdeal {A : Type*} [Fintype A] [Mul A]
    {I : Set (translationMonoid A)} (hI : Semigroup.IsTwoSidedIdeal I) (hne : I.Nonempty) :
    minRankIdeal A ⊆ I := by
  obtain ⟨f, hf⟩ := hne
  intro g hg
  obtain ⟨u, v, huv⟩ :=
    Semigroup.greenJLE_monoid_iff.mp (greenJLE_of_rank_eq_minRank (mem_minRankIdeal_iff.mp hg) f)
  rw [← huv]
  exact hI.mul_right (hI.mul_left u hf) v

/-- `minRankIdeal A` is a minimal nonempty two-sided ideal of `translationMonoid A`. -/
theorem minRankIdeal_minimal {A : Type*} [Fintype A] [Mul A]
    {I : Set (translationMonoid A)} (hI : Semigroup.IsTwoSidedIdeal I) (hne : I.Nonempty)
    (hsub : I ⊆ minRankIdeal A) :
    I = minRankIdeal A :=
  Set.Subset.antisymm hsub (minRankIdeal_subset_of_isTwoSidedIdeal hI hne)

private lemma minimalIdeal_nonempty_of_finite {S : Type*} [Semigroup S] [Finite S]
    [Nonempty S] : (Semigroup.minimalIdeal S).Nonempty := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let leftIdeals : Finset (Finset S) :=
    Finset.univ.filter fun L : Finset S ↦ Semigroup.IsLeftIdeal S (L : Set S)
  have hne : leftIdeals.Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [Finset.coe_univ]; exact Semigroup.isLeftIdeal_univ⟩⟩
  obtain ⟨L, hLmem, hLmin⟩ := Finset.exists_min_image leftIdeals Finset.card hne
  have hL : Semigroup.IsLeftIdeal S (L : Set S) := (Finset.mem_filter.mp hLmem).2
  have hL_min : Semigroup.IsMinimalLeftIdeal S (L : Set S) := by
    refine Semigroup.isMinimalLeftIdeal_iff.mpr ⟨hL, fun J hJL hJ ↦ ?_⟩
    have hJfin : J.Finite := L.finite_toSet.subset hJL
    let Jf : Finset S := hJfin.toFinset
    have hJf_coe : (Jf : Set S) = J := hJfin.coe_toFinset
    have hJf_mem : Jf ∈ leftIdeals :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hJf_coe]; exact hJ⟩
    have hcard : L.card ≤ Jf.card := hLmin Jf hJf_mem
    have hsub : Jf ⊆ L := fun x hx ↦ by
      rw [← Finset.mem_coe, hJf_coe] at hx
      exact hJL hx
    have heq : Jf = L := Finset.eq_of_subset_of_card_le hsub hcard
    rw [← hJf_coe, heq]
  obtain ⟨x, hx⟩ := hL.nonempty
  exact ⟨x, hL_min.subset_minimalIdeal hx⟩

/-- `minRankIdeal A` equals the semigroup minimal ideal `Semigroup.minimalIdeal` of
`translationMonoid A`. -/
theorem minRankIdeal_eq_minimalIdeal (A : Type*) [Fintype A] [Mul A] :
    minRankIdeal A = Semigroup.minimalIdeal (translationMonoid A) :=
  Set.Subset.antisymm
    (minRankIdeal_subset_of_isTwoSidedIdeal Semigroup.isTwoSidedIdeal_minimalIdeal
      minimalIdeal_nonempty_of_finite)
    (Semigroup.minimalIdeal_subset_of_isTwoSidedIdeal (isTwoSidedIdeal_minRankIdeal A)
      (minRankIdeal_nonempty A))

/-! ### 3. Rank Invariance Across Green's J-Classes -/

/-- If `f ≤_J g` in `translationMonoid A`, then `rank f.1 ≤ rank g.1`. -/
theorem rank_le_of_greenJLE {A : Type*} [Fintype A] [Mul A]
    {f g : translationMonoid A} (h : Semigroup.GreenJLE f g) :
    rank f.1 ≤ rank g.1 := by
  obtain ⟨u, v, huv⟩ := Semigroup.greenJLE_monoid_iff.mp h
  rw [← huv]
  exact rank_coe_mul_le g u v

/-- Any two `J`-related elements of `translationMonoid A` have the same rank. -/
theorem rank_eq_of_greenJ {A : Type*} [Fintype A] [Mul A]
    {f g : translationMonoid A} (h : Semigroup.GreenJ f g) :
    rank f.1 = rank g.1 :=
  let ⟨hfg, hgf⟩ := Semigroup.greenJ_iff.mp h
  le_antisymm (rank_le_of_greenJLE hfg) (rank_le_of_greenJLE hgf)

/-- The minimum-rank ideal `minRankIdeal A` is a single `J`-class of `translationMonoid A`. -/
theorem minRankIdeal_eq_greenJClass {A : Type*} [Fintype A] [Mul A]
    {f : translationMonoid A} (hf : f ∈ minRankIdeal A) :
    minRankIdeal A = Semigroup.greenJClass f := by
  ext g
  rw [mem_minRankIdeal_iff, Semigroup.mem_greenJClass_iff]
  exact ⟨fun hg ↦ greenJ_of_rank_eq_minRank hg (mem_minRankIdeal_iff.mp hf),
    fun hg ↦ (rank_eq_of_greenJ hg).trans (mem_minRankIdeal_iff.mp hf)⟩

/-! ### 4. No Eventual Collapse for Finite Groups -/

/-- Every element of the translation monoid `translationMonoid G` of a group `G` acts as a
bijection on `G`. -/
theorem bijective_of_mem_translationMonoid_group {G : Type*} [Group G]
    (f : translationMonoid G) : Function.Bijective (endToFun f.1) := by
  have hclosure : ∀ g ∈ translationMonoid G, Function.Bijective (endToFun g) := by
    intro g hg
    rw [translationMonoid_def] at hg
    induction hg using Submonoid.closure_induction with
    | mem x hx =>
      rcases hx with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨a⁻¹ * y, ?_⟩⟩
        · simp only [endToFun_apply, leftTranslation_apply] at hxy
          exact mul_left_cancel hxy
        · simp only [endToFun_apply, leftTranslation_apply, mul_inv_cancel_left]
      · refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨y * a⁻¹, ?_⟩⟩
        · simp only [endToFun_apply, rightTranslation_apply] at hxy
          exact mul_right_cancel hxy
        · simp only [endToFun_apply, rightTranslation_apply, inv_mul_cancel_right]
    | one =>
      rw [endToFun_one]
      exact Function.bijective_id
    | mul g₁ g₂ _ _ ih₁ ih₂ =>
      rw [endToFun_mul]
      exact ih₁.comp ih₂
  exact hclosure f.1 f.2

/-- Every element of `translationMonoid G` for a finite group `G` has full rank `Fintype.card G`.
-/
theorem rank_eq_card_of_group {G : Type*} [Fintype G] [Group G] (f : translationMonoid G) :
    rank f.1 = Fintype.card G := by
  classical
  rw [rank_eq_card_image,
    Finset.card_image_of_injective _ (bijective_of_mem_translationMonoid_group f).injective,
    Finset.card_univ]

/-- The minimum rank of `translationMonoid G` for a finite group `G` equals `Fintype.card G`. -/
theorem minRank_eq_card_of_group (G : Type*) [Fintype G] [Group G] :
    minRank G = Fintype.card G := by
  obtain ⟨f, hf⟩ := exists_rank_eq_minRank G
  rw [← hf, rank_eq_card_of_group]

/-- For a finite group `G`, every rank ideal `rankIdeal G r` with `r < Fintype.card G` is empty.
-/
theorem rankIdeal_eq_empty_of_lt_card_of_group {G : Type*} [Fintype G] [Group G]
    {r : ℕ} (hr : r < Fintype.card G) : rankIdeal G r = ∅ := by
  ext f
  simp only [mem_rankIdeal_iff, rank_eq_card_of_group, Set.mem_empty_iff_false, iff_false]
  omega

/-- For a finite group `G`, every rank ideal `rankIdeal G r` with `Fintype.card G ≤ r` is all of
`translationMonoid G`. -/
theorem rankIdeal_eq_univ_of_card_le_of_group {G : Type*} [Fintype G] [Group G]
    {r : ℕ} (hr : Fintype.card G ≤ r) : rankIdeal G r = Set.univ := by
  ext f
  simp only [mem_rankIdeal_iff, rank_eq_card_of_group, Set.mem_univ, iff_true]
  exact hr

private def leftChainContext : ℕ → OneHoleContext
  | 0 => .hole
  | d + 1 => .leftMul .nil (leftChainContext d)

private lemma depth_leftChainContext (d : ℕ) : (leftChainContext d).depth = d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [leftChainContext, OneHoleContext.depth_leftMul, ih]

private lemma evalTree_const_one {G : Type*} [Monoid G] (s : BinaryTree Unit) :
    evalTree s (fun _ ↦ (1 : G)) = 1 := by
  induction s using BinaryTree.unitRecOn with
  | base => exact evalTree_nil _
  | ind l r ihl ihr =>
    rw [evalTree_node, ihl, ihr, one_mul]

private lemma contextMap_toSubtermPos_const_one {G : Type*} [Monoid G] :
    ∀ (ctx : OneHoleContext) (u : BinaryTree Unit)
      (a : SubtermPos.ExtVar (ctx.toSubtermPos u) → G),
      (∀ i, a i = 1) →
      ∀ x : G, contextMap (ctx.toSubtermPos u) a x = x
  | .hole, u, a, _, x => contextMap_here u a x
  | .leftMul s ctx, u, a, ha, x => by
    refine (contextMap_right s (ctx.fill u) (ctx.toSubtermPos u) a x).trans ?_
    have hs : evalTree s (fun j ↦ a (SubtermPos.leftSiblingExt _ j)) = 1 := by
      have hfun : (fun j ↦ a (SubtermPos.leftSiblingExt _ j)) = fun _ ↦ (1 : G) :=
        funext fun j ↦ ha _
      rw [hfun]
      exact evalTree_const_one s
    rw [hs, one_mul]
    exact contextMap_toSubtermPos_const_one ctx u _ (fun _ ↦ ha _) x
  | .rightMul ctx s, u, a, ha, x => by
    refine (contextMap_left (ctx.fill u) s (ctx.toSubtermPos u) a x).trans ?_
    have hs : evalTree s (fun j ↦ a (SubtermPos.rightSiblingExt _ j)) = 1 := by
      have hfun : (fun j ↦ a (SubtermPos.rightSiblingExt _ j)) = fun _ ↦ (1 : G) :=
        funext fun j ↦ ha _
      rw [hfun]
      exact evalTree_const_one s
    rw [hs, mul_one]
    exact contextMap_toSubtermPos_const_one ctx u _ (fun _ ↦ ha _) x

/-- For every finite group `G` and every depth `d : ℕ`, there exists a subterm occurrence at depth
`d` whose context map lies in `translationMonoid G` and achieves full rank `Fintype.card G`. -/
theorem exists_depth_contextMap_full_rank_of_group (G : Type*) [Fintype G] [Group G]
    (d : ℕ) :
    ∃ (n : ℕ) (_ : 1 ≤ n) (t : Bracketing n) (p : SubtermPos t.1)
      (a : SubtermPos.ExtVar p → G),
      p.depth = d ∧ (contextMap p a : Function.End G) ∈ translationMonoid G ∧
        rank (contextMap p a : Function.End G) = Fintype.card G := by
  let tTree : BinaryTree Unit := (leftChainContext d).fill .nil
  let p : SubtermPos tTree := (leftChainContext d).toSubtermPos .nil
  let a : SubtermPos.ExtVar p → G := fun _ ↦ 1
  have hctx : contextMap p a = (1 : Function.End G) := by
    funext x
    exact contextMap_toSubtermPos_const_one (leftChainContext d) .nil a (fun _ ↦ rfl) x
  have hmem : (contextMap p a : Function.End G) ∈ translationMonoid G := by
    rw [hctx]
    exact Submonoid.one_mem (translationMonoid G)
  refine ⟨tTree.numLeaves, BinaryTree.numLeaves_pos tTree, ⟨tTree, rfl⟩, p, a, ?_, hmem, ?_⟩
  · rw [OneHoleContext.depth_toSubtermPos, depth_leftChainContext]
  · exact rank_eq_card_of_group ⟨contextMap p a, hmem⟩

/-- In any finite group `G`, every subterm context map `contextMap p a` (regardless of subterm
depth) has full rank `Fintype.card G`, so no recursive level forces collapse into a proper
rank ideal. -/
theorem rank_contextMap_of_group {G : Type*} [Fintype G] [Group G]
    {t : BinaryTree Unit} (p : SubtermPos t) (a : SubtermPos.ExtVar p → G) :
    rank (contextMap p a : Function.End G) = Fintype.card G :=
  rank_eq_card_of_group ⟨contextMap p a, contextMap_mem_translationMonoid p a⟩

/-- Non-vacuity witness for the absence of eventual collapse: on the nontrivial finite group
`Multiplicative (ZMod 2)` of cardinality `2`, every depth `d : ℕ` admits a subterm context map in
`translationMonoid (Multiplicative (ZMod 2))` that avoids every proper rank ideal `rankIdeal _ r`
(`r < Fintype.card (Multiplicative (ZMod 2))`). -/
theorem no_eventual_collapse_witness :
    1 < Fintype.card (Multiplicative (ZMod 2)) ∧
      ∀ d : ℕ, ∃ (n : ℕ) (_ : 1 ≤ n) (t : Bracketing n) (p : SubtermPos t.1)
        (a : SubtermPos.ExtVar p → Multiplicative (ZMod 2))
        (hmem : (contextMap p a : Function.End (Multiplicative (ZMod 2))) ∈
          translationMonoid (Multiplicative (ZMod 2))),
        p.depth = d ∧ ∀ r < Fintype.card (Multiplicative (ZMod 2)),
          (⟨contextMap p a, hmem⟩ : translationMonoid (Multiplicative (ZMod 2))) ∉
            rankIdeal (Multiplicative (ZMod 2)) r := by
  refine ⟨by rw [Fintype.card_multiplicative, ZMod.card]; decide, fun d ↦ ?_⟩
  obtain ⟨n, hn, t, p, a, hdepth, hmem, hrank⟩ :=
    exists_depth_contextMap_full_rank_of_group (Multiplicative (ZMod 2)) d
  refine ⟨n, hn, t, p, a, hmem, hdepth, fun r hr hmem_ideal ↦ ?_⟩
  rw [mem_rankIdeal_iff] at hmem_ideal
  dsimp only at hmem_ideal
  omega

end Papers.arxiv_2604_01486
