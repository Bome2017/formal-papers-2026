module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Beerbower, Jennifer Elder, Pamela
   E. Harris, Ilana Lavene, Lucy Martinez, Adam Martinson, Molly Oldham, "Lehmer Parking
   Functions and Their Outcomes", arXiv:2603.20535, https://arxiv.org/abs/2603.20535. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_20535.Characterization
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Balanced Spaced Parenthesizations and Partial Arm-Leg Diagrams

This module formalizes Section 3.1.1 and partial arm-leg diagrams from Section 3.1.2 of Melissa
Beerbower,
Jennifer Elder, Pamela E. Harris, Ilana Lavene, Lucy Martinez, Adam Martinson, and Molly Oldham,
*Lehmer Parking Functions and Their Outcomes* (`arXiv:2603.20535v1`,
`Final_Article_August_2025.tex`), in zero-indexed coordinates on
`Fin n`. Matching pairs reside in
`Papers.arxiv_2603_20535.MatchingPairs`, and the surjectivity completion and bijection `Φ'`
reside in `Papers.arxiv_2603_20535.ArmLegBijection`.

## Main declarations

All declarations below lie in `namespace Papers.arxiv_2603_20535`:

- **Arm/leg sets** (reusing `NonIntersectingArmLegPerm` from `Characterization`):
  `permArms`, `permLegs`, `card_permArms_eq_card_permLegs`.
- **Balanced spaced parenthesizations**:
  `parenthesisDepth`, `IsBalancedSpacedParenthesis`, `BalancedSpacedParenthesis`,
  `BalancedSpacedParenthesis.depth`, `BalancedSpacedParenthesis.coe_depth`,
  `BalancedSpacedParenthesis.zero_lt_depth`, `bspSet`, `balancedSpacedParenthesisEquivBspSet`,
  `card_balancedSpacedParenthesis_eq_card_bspSet`, `zero_mem_left_of_pos`,
  `last_mem_right_of_pos`, `isBalanced_witness_fin7`, `not_isBalanced_card_witness_fin4`,
  `not_isBalanced_depth_witness_fin4`, `card_bsp_zero`.
- **Partial arm-leg diagrams**:
  `PartialArmLeg`, `PartialArmLeg.arms`, `PartialArmLeg.legs`, `PartialArmLeg.IsNonIntersecting`,
  `PartialArmLeg.ofPerm`, `PartialArmLeg.isNonIntersecting_ofPerm_iff`,
  `PartialArmLeg.parenthesisDepth_eq_card_box`, `PartialArmLeg.parenthesisDepth_nonneg`,
  `empty_partialArmLeg_ne_ofPerm`.
- **Box count, balancedness, and `Φ`**:
  `parenthesisDepth_perm_eq_card_box`, `parenthesisDepth_perm_nonneg`,
  `isBalanced_permArms_permLegs`, `armLegPhi`, `armLegPhiOfOutcome`.

## Source correspondence

Anchored to Section 3.1.1 and `\label{def:partial}` of
`Final_Article_August_2025.tex` (`arXiv:2603.20535v1`):

- Section 3.1.1 arm/leg sets: `permArms`, `permLegs`, `card_permArms_eq_card_permLegs`.
- `\label{def:bsp_n}`: `parenthesisDepth`, `IsBalancedSpacedParenthesis`,
  `BalancedSpacedParenthesis`, `BalancedSpacedParenthesis.depth`, `bspSet`,
  `balancedSpacedParenthesisEquivBspSet`.
- `\label{ex:balanced ex}`: `zero_mem_left_of_pos`, `last_mem_right_of_pos`,
  `isBalanced_witness_fin7`, `not_isBalanced_card_witness_fin4`,
  `not_isBalanced_depth_witness_fin4`, `card_bsp_zero`.
- `\label{def:partial}`: `PartialArmLeg`, `PartialArmLeg.arms`, `PartialArmLeg.legs`,
  `PartialArmLeg.IsNonIntersecting`, `PartialArmLeg.ofPerm`,
  `PartialArmLeg.isNonIntersecting_ofPerm_iff`, `PartialArmLeg.parenthesisDepth_eq_card_box`,
  `PartialArmLeg.parenthesisDepth_nonneg`, `empty_partialArmLeg_ne_ofPerm`.
- `\label{lem:d_i = leg intersections}`: `parenthesisDepth_perm_eq_card_box`,
  `parenthesisDepth_perm_nonneg`.
- `\label{lem:bsp connection}`: `isBalanced_permArms_permLegs`.
- `\label{eq:Phi}`: `armLegPhi`, `armLegPhiOfOutcome`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_20535

/-! ### Private arithmetic and order helpers on `Fin n` -/

section Helpers

private lemma rev_le_iff_rev_le {n : ℕ} {a b : Fin n} : a.rev ≤ b ↔ b.rev ≤ a :=
  ⟨fun h ↦ by simpa [Fin.rev_rev] using Fin.rev_le_rev.mpr h,
    fun h ↦ by simpa [Fin.rev_rev] using Fin.rev_le_rev.mpr h⟩

private lemma card_filter_lt_fin {n : ℕ} (i : Fin n) :
    (Finset.univ.filter fun k : Fin n ↦ k < i).card = i.1 := by
  rw [← Finset.card_range i.1]
  refine Finset.card_bij (fun k _ ↦ k.1)
    (fun _ hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, (Finset.mem_range.mp hm).trans i.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)

private lemma card_filter_rev_le_fin {n : ℕ} (i : Fin n) :
    (Finset.univ.filter fun y : Fin n ↦ i.rev ≤ y).card = i.1 + 1 := by
  have hle : (Finset.univ.filter fun k : Fin n ↦ k ≤ i).card = i.1 + 1 := by
    have hs : Finset.univ.filter (fun k : Fin n ↦ k ≤ i) =
        insert i (Finset.univ.filter fun k : Fin n ↦ k < i) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact le_iff_eq_or_lt
    rw [hs, Finset.card_insert_of_notMem (by simp), card_filter_lt_fin]
  rw [← hle]
  refine Finset.card_bij (fun y _ ↦ y.rev)
    (fun _ hy ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, rev_le_iff_rev_le.mp (Finset.mem_filter.mp hy).2⟩)
    (fun _ _ _ _ h ↦ Fin.rev_injective h)
    (fun k hk ↦ ⟨k.rev, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, rev_le_iff_rev_le.mp (by simpa [Fin.rev_rev] using
        (Finset.mem_filter.mp hk).2)⟩, Fin.rev_rev k⟩)

private lemma card_image_filter_eq {α β : Type*} [DecidableEq β] (P : Finset α) (f : α → β)
    (S : Finset β) (himg : P.image f = S) (hinj : Set.InjOn f (P : Set α))
    (p : β → Prop) [DecidablePred p] :
    (P.filter fun x ↦ p (f x)).card = (S.filter p).card :=
  Finset.card_bij (fun x _ ↦ f x)
    (fun x hx ↦ Finset.mem_filter.mpr
      ⟨himg ▸ Finset.mem_image.mpr ⟨x, (Finset.mem_filter.mp hx).1, rfl⟩,
        (Finset.mem_filter.mp hx).2⟩)
    (fun _ hx _ hy h ↦ hinj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 h)
    (fun _ hb ↦ by
      obtain ⟨x, hxP, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ (Finset.mem_filter.mp hb).1)
      exact ⟨x, Finset.mem_filter.mpr ⟨hxP, (Finset.mem_filter.mp hb).2⟩, rfl⟩)

end Helpers

/-! ### 1. Arm and leg sets of a permutation -/

section PermArmsLegs

/-- The set of arm positions `{(π i).rev | i.rev ≤ π i}` of a permutation `π : Equiv.Perm (Fin n)`,
corresponding to `{n - π_i + 1 | π_i ≥ n - i + 1}` in one-indexed coordinates. -/
@[expose]
def permArms {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  (Finset.univ.filter fun i : Fin n ↦ i.rev ≤ π i).image fun i ↦ (π i).rev

/-- Definitional unfolding of `permArms`. -/
theorem permArms_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permArms π =
      (Finset.univ.filter fun i : Fin n ↦ i.rev ≤ π i).image fun i ↦ (π i).rev := by rfl

/-- Membership characterization for `permArms`. -/
@[simp, grind =]
theorem mem_permArms {n : ℕ} {π : Equiv.Perm (Fin n)} {a : Fin n} :
    a ∈ permArms π ↔ ∃ i : Fin n, i.rev ≤ π i ∧ (π i).rev = a := by simp [permArms]

/-- The set of leg positions `{i | i.rev ≤ π i}` of a permutation `π : Equiv.Perm (Fin n)`,
corresponding to `{i | π_i ≥ n - i + 1}` in one-indexed coordinates. -/
@[expose]
def permLegs {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ i.rev ≤ π i

/-- Definitional unfolding of `permLegs`. -/
theorem permLegs_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permLegs π = Finset.univ.filter fun i : Fin n ↦ i.rev ≤ π i := by rfl

/-- Membership characterization for `permLegs`. -/
@[simp, grind =]
theorem mem_permLegs {n : ℕ} {π : Equiv.Perm (Fin n)} {i : Fin n} :
    i ∈ permLegs π ↔ i.rev ≤ π i := by simp [permLegs]

/-- A permutation `π : Equiv.Perm (Fin n)` has the same number of arms as legs. -/
theorem card_permArms_eq_card_permLegs {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (permArms π).card = (permLegs π).card :=
  Finset.card_image_of_injective _ fun _ _ h ↦ π.injective (Fin.rev_injective h)

end PermArmsLegs

/-! ### 2. Balanced spaced parenthesizations -/

section BalancedSpacedParentheses

/-- The parenthesization depth `d_i = |F ∩ [0, i]| - |L ∩ [0, i)|` at space `i : Fin n`. -/
@[expose]
def parenthesisDepth {n : ℕ} (F L : Finset (Fin n)) (i : Fin n) : ℤ :=
  ((F.filter (· ≤ i)).card : ℤ) - ((L.filter (· < i)).card : ℤ)

/-- Definitional unfolding of `parenthesisDepth`. -/
theorem parenthesisDepth_def {n : ℕ} (F L : Finset (Fin n)) (i : Fin n) :
    parenthesisDepth F L i = ((F.filter (· ≤ i)).card : ℤ) - ((L.filter (· < i)).card : ℤ) := by
  rfl

/-- A pair `(F, L)` of subsets of `Fin n` is a *balanced spaced parenthesization* of length `n`
if `F.card = L.card` and `0 < parenthesisDepth F L i` for every `i : Fin n`. -/
@[expose]
def IsBalancedSpacedParenthesis {n : ℕ} (F L : Finset (Fin n)) : Prop :=
  F.card = L.card ∧ ∀ i : Fin n, 0 < parenthesisDepth F L i

/-- Definitional unfolding of `IsBalancedSpacedParenthesis`. -/
theorem isBalancedSpacedParenthesis_def {n : ℕ} (F L : Finset (Fin n)) :
    IsBalancedSpacedParenthesis F L =
      (F.card = L.card ∧ ∀ i : Fin n, 0 < parenthesisDepth F L i) := by rfl

/-- Equivalence characterization of `IsBalancedSpacedParenthesis`. -/
theorem isBalancedSpacedParenthesis_iff {n : ℕ} {F L : Finset (Fin n)} :
    IsBalancedSpacedParenthesis F L ↔
      F.card = L.card ∧ ∀ i : Fin n, 0 < parenthesisDepth F L i := by rfl

/-- Computable decidability instance for `IsBalancedSpacedParenthesis`. -/
instance instDecidableIsBalancedSpacedParenthesis {n : ℕ} (F L : Finset (Fin n)) :
    Decidable (IsBalancedSpacedParenthesis F L) :=
  decidable_of_iff (F.card = L.card ∧ ∀ i : Fin n, 0 < parenthesisDepth F L i)
    isBalancedSpacedParenthesis_iff.symm

/-- A balanced spaced parenthesization of length `n`: opening positions `left` (`F`) and closing
positions `right` (`L`) of equal cardinality with strictly positive depth at every space. -/
@[ext]
structure BalancedSpacedParenthesis (n : ℕ) : Type where
  /-- Positions in `Fin n` preceded by an opening parenthesis `(`. -/
  left : Finset (Fin n)
  /-- Positions in `Fin n` followed by a closing parenthesis `)`. -/
  right : Finset (Fin n)
  /-- Equal numbers of opening and closing parentheses. -/
  card_eq : left.card = right.card
  /-- Strictly positive parenthesization depth at every space `i : Fin n`. -/
  depth_pos : ∀ i : Fin n, 0 < parenthesisDepth left right i
  deriving DecidableEq

/-- The natural-number parenthesization depth `|(left.filter (· ≤ i))| - |(right.filter (· < i))|`
of a balanced spaced parenthesization `b` at space `i : Fin n`. -/
@[expose]
def BalancedSpacedParenthesis.depth {n : ℕ} (b : BalancedSpacedParenthesis n) (i : Fin n) : ℕ :=
  (b.left.filter (· ≤ i)).card - (b.right.filter (· < i)).card

/-- Definitional unfolding of `BalancedSpacedParenthesis.depth`. -/
theorem BalancedSpacedParenthesis.depth_def {n : ℕ} (b : BalancedSpacedParenthesis n)
    (i : Fin n) :
    b.depth i = (b.left.filter (· ≤ i)).card - (b.right.filter (· < i)).card := by rfl

/-- Coercing `b.depth i` to `ℤ` recovers `parenthesisDepth b.left b.right i`. -/
@[simp, grind =]
theorem BalancedSpacedParenthesis.coe_depth {n : ℕ} (b : BalancedSpacedParenthesis n)
    (i : Fin n) : (b.depth i : ℤ) = parenthesisDepth b.left b.right i := by
  have hp := b.depth_pos i; rw [parenthesisDepth_def] at hp
  rw [BalancedSpacedParenthesis.depth_def, parenthesisDepth_def]; omega

/-- Every balanced spaced parenthesization has strictly positive natural-number depth at `i`. -/
theorem BalancedSpacedParenthesis.zero_lt_depth {n : ℕ} (b : BalancedSpacedParenthesis n)
    (i : Fin n) : 0 < b.depth i := by
  have hp := b.depth_pos i; rw [← b.coe_depth] at hp; exact Int.ofNat_lt.mp hp

/-- The finset of all pairs `(F, L)` forming balanced spaced parenthesizations of length `n`. -/
@[expose]
def bspSet (n : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  Finset.univ.filter fun p ↦ IsBalancedSpacedParenthesis p.1 p.2

/-- Definitional unfolding of `bspSet`. -/
theorem bspSet_def (n : ℕ) :
    bspSet n = Finset.univ.filter fun p ↦ IsBalancedSpacedParenthesis p.1 p.2 := by rfl

/-- Membership characterization for `bspSet`. -/
@[simp, grind =]
theorem mem_bspSet {n : ℕ} {p : Finset (Fin n) × Finset (Fin n)} :
    p ∈ bspSet n ↔ IsBalancedSpacedParenthesis p.1 p.2 := by simp [bspSet]

/-- Canonical equivalence between `BalancedSpacedParenthesis n` and `bspSet n`. -/
@[expose]
def balancedSpacedParenthesisEquivBspSet (n : ℕ) :
    BalancedSpacedParenthesis n ≃ bspSet n where
  toFun b := ⟨(b.left, b.right), mem_bspSet.mpr ⟨b.card_eq, b.depth_pos⟩⟩
  invFun p := let hp := mem_bspSet.mp p.2; ⟨p.1.1, p.1.2, hp.1, hp.2⟩
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext <;> rfl

/-- Underlying `(left, right)` pair of `balancedSpacedParenthesisEquivBspSet n b`. -/
@[simp]
theorem balancedSpacedParenthesisEquivBspSet_apply {n : ℕ} (b : BalancedSpacedParenthesis n) :
    (balancedSpacedParenthesisEquivBspSet n b).1 = (b.left, b.right) := by rfl

/-- Opening and closing sets of `(balancedSpacedParenthesisEquivBspSet n).symm p`. -/
@[simp]
theorem balancedSpacedParenthesisEquivBspSet_symm_apply {n : ℕ} (p : bspSet n) :
    ((balancedSpacedParenthesisEquivBspSet n).symm p).left = p.1.1 ∧
      ((balancedSpacedParenthesisEquivBspSet n).symm p).right = p.1.2 := ⟨rfl, rfl⟩

/-- `Fintype` instance for `BalancedSpacedParenthesis`. -/
instance instFintypeBalancedSpacedParenthesis (n : ℕ) : Fintype (BalancedSpacedParenthesis n) :=
  Fintype.ofEquiv (bspSet n) (balancedSpacedParenthesisEquivBspSet n).symm

/-- Cardinality of `BalancedSpacedParenthesis n` equals `(bspSet n).card`. -/
theorem card_balancedSpacedParenthesis_eq_card_bspSet (n : ℕ) :
    Fintype.card (BalancedSpacedParenthesis n) = (bspSet n).card := by
  rw [Fintype.card_congr (balancedSpacedParenthesisEquivBspSet n), Fintype.card_coe]

/-- When `0 < n`, the first space `0` is always preceded by an opening parenthesis. -/
theorem zero_mem_left_of_pos {n : ℕ} (hn : 0 < n) (b : BalancedSpacedParenthesis n) :
    ⟨0, hn⟩ ∈ b.left := by
  have hp := b.depth_pos ⟨0, hn⟩; rw [parenthesisDepth_def] at hp
  have hright : b.right.filter (· < (⟨0, hn⟩ : Fin n)) = ∅ := by
    ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
    exact fun _ ↦ Fin.le_def.mpr (Nat.zero_le x.1)
  rw [hright, Finset.card_empty, Nat.cast_zero, sub_zero] at hp
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (Int.ofNat_lt.mp hp)
  have hx0 : x = ⟨0, hn⟩ := Fin.ext (Nat.le_zero.mp (Finset.mem_filter.mp hx).2)
  exact hx0 ▸ (Finset.mem_filter.mp hx).1

/-- When `0 < n`, the last space `n - 1` is always followed by a closing parenthesis. -/
theorem last_mem_right_of_pos {n : ℕ} (hn : 0 < n) (b : BalancedSpacedParenthesis n) :
    ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ∈ b.right := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hle_last : ∀ x : Fin n, x ≤ last := fun x ↦ Nat.le_pred_of_lt x.2
  have hp := b.depth_pos last
  rw [parenthesisDepth_def, Finset.filter_true_of_mem fun x _ ↦ hle_last x, b.card_eq] at hp
  have hlt : (b.right.filter (· < last)).card < b.right.card := by omega
  obtain ⟨x, hxR, hxN⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.filter_subset _ _, fun heq ↦ by rw [heq] at hlt; exact lt_irrefl _ hlt⟩)
  have hx_ge : last ≤ x := by
    by_contra hlt'; exact hxN (Finset.mem_filter.mpr ⟨hxR, lt_of_not_ge hlt'⟩)
  change last ∈ b.right; rwa [← le_antisymm (hle_last x) hx_ge]

/-- Positive benchmark: `({0, 2, 4}, {4, 5, 6})` is balanced of length `7` with depths
`1, 1, 2, 2, 3, 2, 1`. -/
theorem isBalanced_witness_fin7 :
    IsBalancedSpacedParenthesis ({0, 2, 4} : Finset (Fin 7)) {4, 5, 6} ∧
      (List.finRange 7).map (parenthesisDepth ({0, 2, 4} : Finset (Fin 7)) {4, 5, 6}) =
        [1, 1, 2, 2, 3, 2, 1] := by decide

/-- Negative benchmark: `({0, 1, 3}, {2, 3})` fails `IsBalancedSpacedParenthesis` (`|F| ≠ |L|`). -/
theorem not_isBalanced_card_witness_fin4 :
    ¬ IsBalancedSpacedParenthesis ({0, 1, 3} : Finset (Fin 4)) {2, 3} := by decide

/-- Negative benchmark: `({0, 3}, {1, 3})` fails `IsBalancedSpacedParenthesis` (`d_2 = 0`). -/
theorem not_isBalanced_depth_witness_fin4 :
    ¬ IsBalancedSpacedParenthesis ({0, 3} : Finset (Fin 4)) {1, 3} := by decide

/-- At `n = 0`, there is a unique balanced spaced parenthesization `(∅, ∅)`. -/
theorem card_bsp_zero : Fintype.card (BalancedSpacedParenthesis 0) = 1 := by decide

end BalancedSpacedParentheses

/-! ### 3. Partial arm-leg diagrams -/

section PartialArmLegSection

/-- A *partial arm-leg diagram* on `Fin n × Fin n`: a set of coordinate points `(col, row)` at or
above the antidiagonal (`col.rev ≤ row`) with at most one entry in each column and row. -/
@[ext]
structure PartialArmLeg (n : ℕ) : Type where
  /-- Coordinate points `(col, row)` in `Fin n × Fin n` at or above the antidiagonal. -/
  points : Finset (Fin n × Fin n)
  /-- Every point `(i, y)` satisfies `i.rev ≤ y`. -/
  above_antidiag : ∀ p ∈ points, p.1.rev ≤ p.2
  /-- No two points lie in the same column. -/
  col_inj : ∀ p ∈ points, ∀ q ∈ points, p.1 = q.1 → p = q
  /-- No two points lie in the same row. -/
  row_inj : ∀ p ∈ points, ∀ q ∈ points, p.2 = q.2 → p = q
  deriving DecidableEq

/-- The set of arm positions `{p.2.rev | p ∈ τ.points}` of a partial arm-leg diagram `τ`. -/
@[expose]
def PartialArmLeg.arms {n : ℕ} (τ : PartialArmLeg n) : Finset (Fin n) :=
  τ.points.image fun p ↦ p.2.rev

/-- Definitional unfolding of `PartialArmLeg.arms`. -/
theorem PartialArmLeg.arms_def {n : ℕ} (τ : PartialArmLeg n) :
    τ.arms = τ.points.image fun p ↦ p.2.rev := by rfl

/-- Membership characterization for `PartialArmLeg.arms`. -/
@[simp, grind =]
theorem PartialArmLeg.mem_arms {n : ℕ} {τ : PartialArmLeg n} {a : Fin n} :
    a ∈ τ.arms ↔ ∃ p ∈ τ.points, p.2.rev = a := by simp [PartialArmLeg.arms]

/-- The set of leg positions `{p.1 | p ∈ τ.points}` of a partial arm-leg diagram `τ`. -/
@[expose]
def PartialArmLeg.legs {n : ℕ} (τ : PartialArmLeg n) : Finset (Fin n) :=
  τ.points.image Prod.fst

/-- Definitional unfolding of `PartialArmLeg.legs`. -/
theorem PartialArmLeg.legs_def {n : ℕ} (τ : PartialArmLeg n) :
    τ.legs = τ.points.image Prod.fst := by rfl

/-- Membership characterization for `PartialArmLeg.legs`. -/
@[simp, grind =]
theorem PartialArmLeg.mem_legs {n : ℕ} {τ : PartialArmLeg n} {i : Fin n} :
    i ∈ τ.legs ↔ ∃ p ∈ τ.points, p.1 = i := by simp [PartialArmLeg.legs]

/-- A partial arm-leg diagram `τ` is *non-intersecting* if no two points `p, q ∈ τ.points`
satisfy `p.1 < q.1`, `p.1.rev ≤ q.2`, and `q.2 < p.2`. -/
@[expose]
def PartialArmLeg.IsNonIntersecting {n : ℕ} (τ : PartialArmLeg n) : Prop :=
  ∀ p ∈ τ.points, ∀ q ∈ τ.points, p.1 < q.1 → ¬ (p.1.rev ≤ q.2 ∧ q.2 < p.2)

/-- Definitional unfolding of `PartialArmLeg.IsNonIntersecting`. -/
theorem PartialArmLeg.isNonIntersecting_def {n : ℕ} (τ : PartialArmLeg n) :
    τ.IsNonIntersecting =
      (∀ p ∈ τ.points, ∀ q ∈ τ.points, p.1 < q.1 → ¬ (p.1.rev ≤ q.2 ∧ q.2 < p.2)) := by rfl

/-- Equivalence characterization of `PartialArmLeg.IsNonIntersecting`. -/
theorem PartialArmLeg.isNonIntersecting_iff {n : ℕ} {τ : PartialArmLeg n} :
    τ.IsNonIntersecting ↔
      ∀ p ∈ τ.points, ∀ q ∈ τ.points, p.1 < q.1 → ¬ (p.1.rev ≤ q.2 ∧ q.2 < p.2) := by rfl

/-- Computable decidability instance for `PartialArmLeg.IsNonIntersecting`. -/
instance instDecidableIsNonIntersectingPartialArmLeg {n : ℕ} (τ : PartialArmLeg n) :
    Decidable τ.IsNonIntersecting :=
  decidable_of_iff
    (∀ p ∈ τ.points, ∀ q ∈ τ.points, p.1 < q.1 → ¬ (p.1.rev ≤ q.2 ∧ q.2 < p.2))
    PartialArmLeg.isNonIntersecting_iff.symm

/-- The partial arm-leg diagram formed by the peaks `{(i, π i) | i.rev ≤ π i}` of `π`. -/
@[expose]
def PartialArmLeg.ofPerm {n : ℕ} (π : Equiv.Perm (Fin n)) : PartialArmLeg n where
  points := (Finset.univ.filter fun i : Fin n ↦ i.rev ≤ π i).image fun i ↦ (i, π i)
  above_antidiag _ hp := by
    obtain ⟨_, hi, rfl⟩ := Finset.mem_image.mp hp; exact (Finset.mem_filter.mp hi).2
  col_inj _ hp _ hq h := by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hq; cases h; rfl
  row_inj _ hp _ hq h := by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hq; cases π.injective h; rfl

/-- Membership characterization for the point set of `PartialArmLeg.ofPerm π`. -/
@[simp]
theorem PartialArmLeg.mem_ofPerm_points {n : ℕ} {π : Equiv.Perm (Fin n)} {p : Fin n × Fin n} :
    p ∈ (PartialArmLeg.ofPerm π).points ↔ p.1.rev ≤ π p.1 ∧ p.2 = π p.1 := by
  simp only [PartialArmLeg.ofPerm, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, hi, h⟩ ↦ h ▸ ⟨hi, rfl⟩, fun ⟨h1, h2⟩ ↦ ⟨p.1, h1, Prod.ext rfl h2.symm⟩⟩

/-- The arms of `PartialArmLeg.ofPerm π` coincide with `permArms π`. -/
@[simp]
theorem PartialArmLeg.arms_ofPerm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (PartialArmLeg.ofPerm π).arms = permArms π := by
  ext a; simp only [PartialArmLeg.mem_arms, PartialArmLeg.mem_ofPerm_points, mem_permArms]
  exact ⟨fun ⟨p, ⟨h1, h2⟩, h3⟩ ↦ ⟨p.1, h1, h2 ▸ h3⟩,
    fun ⟨i, hi, h⟩ ↦ ⟨(i, π i), ⟨hi, rfl⟩, h⟩⟩

/-- The legs of `PartialArmLeg.ofPerm π` coincide with `permLegs π`. -/
@[simp]
theorem PartialArmLeg.legs_ofPerm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (PartialArmLeg.ofPerm π).legs = permLegs π := by
  ext i; simp only [PartialArmLeg.mem_legs, PartialArmLeg.mem_ofPerm_points, mem_permLegs]
  exact ⟨fun ⟨_, ⟨h1, _⟩, h2⟩ ↦ h2 ▸ h1, fun hi ↦ ⟨(i, π i), ⟨hi, rfl⟩, rfl⟩⟩

/-- `PartialArmLeg.ofPerm π` is non-intersecting iff `π` has a non-intersecting arm-leg
diagram (`HasNonIntersectingArmLeg π`). -/
theorem PartialArmLeg.isNonIntersecting_ofPerm_iff {n : ℕ} {π : Equiv.Perm (Fin n)} :
    (PartialArmLeg.ofPerm π).IsNonIntersecting ↔ HasNonIntersectingArmLeg π := by
  rw [hasNonIntersectingArmLeg_iff]
  constructor
  · intro h i j hij ⟨h1, h2⟩
    exact h (i, π i) (PartialArmLeg.mem_ofPerm_points.mpr ⟨h1.trans h2.le, rfl⟩)
      (j, π j) (PartialArmLeg.mem_ofPerm_points.mpr
        ⟨(Fin.rev_lt_rev.mpr hij).le.trans h1, rfl⟩) hij ⟨h1, h2⟩
  · intro h p hp q hq hpq
    rw [PartialArmLeg.mem_ofPerm_points] at hp hq; rw [hp.2, hq.2]; exact h p.1 q.1 hpq

/-- For any partial arm-leg diagram `τ`, `parenthesisDepth τ.arms τ.legs i` equals the number of
points of `τ` lying in the box `[i, n - 1] × [i.rev, n - 1]`. -/
theorem PartialArmLeg.parenthesisDepth_eq_card_box {n : ℕ} (τ : PartialArmLeg n) (i : Fin n) :
    parenthesisDepth τ.arms τ.legs i =
      ((τ.points.filter fun p ↦ i ≤ p.1 ∧ i.rev ≤ p.2).card : ℤ) := by
  have hA : (τ.points.filter fun p ↦ i.rev ≤ p.2).card = (τ.arms.filter (· ≤ i)).card := by
    have h1 := card_image_filter_eq τ.points (fun p ↦ p.2.rev) τ.arms rfl
      (fun p hp q hq h ↦ τ.row_inj p hp q hq (Fin.rev_injective h)) (· ≤ i)
    simpa only [rev_le_iff_rev_le] using h1
  have hL : (τ.points.filter fun p ↦ p.1 < i).card = (τ.legs.filter (· < i)).card :=
    card_image_filter_eq τ.points Prod.fst τ.legs rfl τ.col_inj (· < i)
  have hsplit : τ.points.filter (fun p ↦ i.rev ≤ p.2) =
      τ.points.filter (fun p ↦ p.1 < i) ∪
        τ.points.filter (fun p ↦ i ≤ p.1 ∧ i.rev ≤ p.2) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_union]
    exact ⟨fun ⟨hp, hp2⟩ ↦ (lt_or_ge p.1 i).elim (fun h ↦ Or.inl ⟨hp, h⟩)
        (fun h ↦ Or.inr ⟨hp, h, hp2⟩),
      fun h ↦ h.elim (fun ⟨hp, hlt⟩ ↦ ⟨hp, (Fin.rev_lt_rev.mpr hlt).le.trans
        (τ.above_antidiag p hp)⟩) fun ⟨hp, _, hp2⟩ ↦ ⟨hp, hp2⟩⟩
  have hdisj : Disjoint (τ.points.filter fun p ↦ p.1 < i)
      (τ.points.filter fun p ↦ i ≤ p.1 ∧ i.rev ≤ p.2) := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    exact absurd (Finset.mem_filter.mp hp1).2 (not_lt_of_ge (Finset.mem_filter.mp hp2).2.1)
  rw [parenthesisDepth_def, ← hA, ← hL, hsplit, Finset.card_union_of_disjoint hdisj]; omega

/-- For any partial arm-leg diagram `τ`, `parenthesisDepth τ.arms τ.legs i` is nonnegative. -/
theorem PartialArmLeg.parenthesisDepth_nonneg {n : ℕ} (τ : PartialArmLeg n) (i : Fin n) :
    0 ≤ parenthesisDepth τ.arms τ.legs i := by
  rw [τ.parenthesisDepth_eq_card_box]; exact Int.natCast_nonneg _

/-- For `n > 0`, the empty partial arm-leg diagram cannot equal the peak diagram of any
permutation `π : Equiv.Perm (Fin n)`. -/
theorem empty_partialArmLeg_ne_ofPerm {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n)) :
    (⟨∅, by simp, by simp, by simp⟩ : PartialArmLeg n).arms ≠ permArms π := by
  intro heq
  let top : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have htop : (π.symm top).rev ≤ π (π.symm top) := by
    rw [Equiv.apply_symm_apply]; exact Fin.le_def.mpr (Nat.le_pred_of_lt ((π.symm top).rev).2)
  have hmem : top.rev ∈ permArms π := mem_permArms.mpr ⟨π.symm top, htop, by simp⟩
  rw [← heq] at hmem; simp [PartialArmLeg.arms] at hmem

end PartialArmLegSection

/-! ### 4. Box count, balancedness, and the map `Φ` -/

section ArmLegPhi

/-- For any permutation `π : Equiv.Perm (Fin n)`, `parenthesisDepth (permArms π) (permLegs π) i`
equals the number of peaks `(k, π k)` in the box `[i, n - 1] × [i.rev, n - 1]`. -/
theorem parenthesisDepth_perm_eq_card_box {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    parenthesisDepth (permArms π) (permLegs π) i =
      ((Finset.univ.filter fun k : Fin n ↦ i ≤ k ∧ i.rev ≤ π k).card : ℤ) := by
  have hτ := (PartialArmLeg.ofPerm π).parenthesisDepth_eq_card_box i
  rw [PartialArmLeg.arms_ofPerm, PartialArmLeg.legs_ofPerm] at hτ; rw [hτ]; congr 1
  refine Finset.card_bij (fun p _ ↦ p.1)
    (fun p hp ↦ by
      rw [Finset.mem_filter, PartialArmLeg.mem_ofPerm_points] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.1, hp.1.2 ▸ hp.2.2⟩)
    (fun p hp q hq heq ↦ by
      rw [Finset.mem_filter, PartialArmLeg.mem_ofPerm_points] at hp hq
      exact Prod.ext heq (hp.1.2.trans (heq ▸ hq.1.2.symm)))
    (fun k hk ↦ by
      rw [Finset.mem_filter] at hk
      exact ⟨(k, π k), Finset.mem_filter.mpr ⟨PartialArmLeg.mem_ofPerm_points.mpr
        ⟨(Fin.rev_le_rev.mpr hk.2.1).trans hk.2.2, rfl⟩, hk.2.1, hk.2.2⟩, rfl⟩)

/-- For any permutation `π`, `parenthesisDepth (permArms π) (permLegs π) i` is nonnegative. -/
theorem parenthesisDepth_perm_nonneg {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    0 ≤ parenthesisDepth (permArms π) (permLegs π) i := by
  rw [parenthesisDepth_perm_eq_card_box]; exact Int.natCast_nonneg _

/-- For any permutation `π : Equiv.Perm (Fin n)`, `(permArms π, permLegs π)` is a balanced spaced
parenthesization. -/
theorem isBalanced_permArms_permLegs {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsBalancedSpacedParenthesis (permArms π) (permLegs π) := by
  refine ⟨card_permArms_eq_card_permLegs π, fun i ↦ ?_⟩
  rw [parenthesisDepth_perm_eq_card_box]
  let S := Finset.univ.filter fun y : Fin n ↦ i.rev ≤ y
  let T := (Finset.univ.filter fun k : Fin n ↦ k < i).image π
  have hlt : T.card < S.card := by
    rw [Finset.card_image_of_injective _ π.injective, card_filter_lt_fin, card_filter_rev_le_fin]
    omega
  obtain ⟨y, hyS, hyT⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hk_ge : i ≤ π.symm y := by
    by_contra hlt'
    exact hyT (Finset.mem_image.mpr
      ⟨π.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hlt'⟩,
        Equiv.apply_symm_apply π y⟩)
  exact Int.natCast_pos.mpr (Finset.card_pos.mpr ⟨π.symm y, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hk_ge, by simpa using (Finset.mem_filter.mp hyS).2⟩⟩)

/-- The map `Φ : NonIntersectingArmLegPerm n → BalancedSpacedParenthesis n`. -/
@[expose]
def armLegPhi {n : ℕ} (π : NonIntersectingArmLegPerm n) : BalancedSpacedParenthesis n where
  left := permArms π.1
  right := permLegs π.1
  card_eq := card_permArms_eq_card_permLegs π.1
  depth_pos := (isBalanced_permArms_permLegs π.1).2

/-- Definitional unfolding of `armLegPhi`. -/
theorem armLegPhi_def {n : ℕ} (π : NonIntersectingArmLegPerm n) :
    armLegPhi π =
      ⟨permArms π.1, permLegs π.1, card_permArms_eq_card_permLegs π.1,
        (isBalanced_permArms_permLegs π.1).2⟩ := by rfl

/-- Opening parenthesis positions of `armLegPhi π`. -/
@[simp, grind =]
theorem armLegPhi_left {n : ℕ} (π : NonIntersectingArmLegPerm n) :
    (armLegPhi π).left = permArms π.1 := by rfl

/-- Closing parenthesis positions of `armLegPhi π`. -/
@[simp, grind =]
theorem armLegPhi_right {n : ℕ} (π : NonIntersectingArmLegPerm n) :
    (armLegPhi π).right = permLegs π.1 := by rfl

/-- The map `Φ : Out(IT_n) → BSP_n` from Lehmer parking function outcomes to balanced spaced
parenthesizations, obtained by composing `lehmerOutcomesEquivNonIntersectingArmLeg` with
`armLegPhi`. -/
noncomputable def armLegPhiOfOutcome {n : ℕ}
    (π : {π : Equiv.Perm (Fin n) // π ∈ lehmerOutcomes n}) :
    BalancedSpacedParenthesis n :=
  armLegPhi (lehmerOutcomesEquivNonIntersectingArmLeg n π)

/-- Definitional unfolding of `armLegPhiOfOutcome`. -/
theorem armLegPhiOfOutcome_def {n : ℕ}
    (π : {π : Equiv.Perm (Fin n) // π ∈ lehmerOutcomes n}) :
    armLegPhiOfOutcome π = armLegPhi (lehmerOutcomesEquivNonIntersectingArmLeg n π) := by rfl

/-- Opening parenthesis positions of `armLegPhiOfOutcome π`. -/
@[simp, grind =]
theorem armLegPhiOfOutcome_left {n : ℕ}
    (π : {π : Equiv.Perm (Fin n) // π ∈ lehmerOutcomes n}) :
    (armLegPhiOfOutcome π).left = permArms π.1 := by
  rw [armLegPhiOfOutcome_def, armLegPhi_left, lehmerOutcomesEquivNonIntersectingArmLeg_apply_coe]

/-- Closing parenthesis positions of `armLegPhiOfOutcome π`. -/
@[simp, grind =]
theorem armLegPhiOfOutcome_right {n : ℕ}
    (π : {π : Equiv.Perm (Fin n) // π ∈ lehmerOutcomes n}) :
    (armLegPhiOfOutcome π).right = permLegs π.1 := by
  rw [armLegPhiOfOutcome_def, armLegPhi_right, lehmerOutcomesEquivNonIntersectingArmLeg_apply_coe]

end ArmLegPhi

end Papers.arxiv_2603_20535
