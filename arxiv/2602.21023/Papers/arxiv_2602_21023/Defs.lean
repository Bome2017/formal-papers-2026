module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Arrepol, Mauricio Soto-Gomez,
   Christopher Thraves Caro, "Robinson spaces and their representation in low-dimensional metric
   spaces", arXiv:2602.21023 (v1), https://arxiv.org/abs/2602.21023. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2602_21023/README.md. -/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.Caterpillar.Parameterized
public import PaperLib.Combinatorics.WeightedGraph.Metric
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.MetricTree
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Data.Finset.Sort
import Mathlib.Order.RelClasses

/-!
# Definitions, Valid Drawings, and Center Matrices for Robinson Spaces

This module formalizes the foundational notions of dissimilarity spaces, strict dissimilarity
spaces, Robinson spaces, valid drawings into metric spaces (including real trees and weighted
caterpillars), finite canonical-order reductions to `Fin n`, and the left-right center functions
and center matrix together with their monotonicity and strict-adjacency properties.

## Main declarations

- **Dissimilarity and Robinson spaces**: `RobinsonSpace.IsDissimilarity`,
  `RobinsonSpace.IsStrictDissimilarity`, `RobinsonSpace.IsRobinsonWithOrder`,
  `RobinsonSpace.IsRobinson`, `RobinsonSpace.IsStrictRobinson`, monotonicity helpers along
  `LinearOrder`, equivalence pullbacks, and finite canonical-order reductions
  (`RobinsonSpace.exists_orderIso_fin_of_isStrictTotalOrder`,
  `RobinsonSpace.exists_orderIso_fin_of_isRobinsonWithOrder`).
- **Valid drawings**: `RobinsonSpace.ValidDrawing`, `RobinsonSpace.AdmitsRealTreeValidDrawing`,
  `RobinsonSpace.AdmitsCaterpillarValidDrawing`, together with isometry and equivalence transfer.
- **Left-right centers and center matrix**: `RobinsonSpace.leftCenter`,
  `RobinsonSpace.rightCenter`, `RobinsonSpace.centerMatrix`, threshold characterizations
  (`RobinsonSpace.le_leftCenter_iff`, `RobinsonSpace.rightCenter_le_iff`), strict adjacency
  (`RobinsonSpace.leftCenter_add_one_eq_rightCenter`), and row/column monotonicity
  (`RobinsonSpace.centerMatrix_mono_row`, `RobinsonSpace.centerMatrix_mono_col`).

## Source correspondence

- `sn-article.tex` (`arXiv:2602.21023v1`), Section 2:
  dissimilarity and strict dissimilarity spaces, real trees, caterpillars, left/right centers,
  matrix of centers,
  and row/column monotonicity.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_21023

namespace RobinsonSpace

section Dissimilarity

/-- A function `ρ : S → S → ℝ` is a *dissimilarity* on `S` if it is nonnegative, symmetric, and
vanishes precisely on the diagonal `x = y`. -/
def IsDissimilarity {S : Type*} (ρ : S → S → ℝ) : Prop :=
  (∀ x y : S, 0 ≤ ρ x y) ∧ (∀ x y : S, ρ x y = ρ y x) ∧ (∀ x y : S, ρ x y = 0 ↔ x = y)

/-- Definitional unfolding of `RobinsonSpace.IsDissimilarity`. -/
theorem isDissimilarity_def {S : Type*} (ρ : S → S → ℝ) :
    IsDissimilarity ρ =
      ((∀ x y : S, 0 ≤ ρ x y) ∧ (∀ x y : S, ρ x y = ρ y x) ∧ (∀ x y : S, ρ x y = 0 ↔ x = y)) :=
  rfl

@[simp, grind =]
theorem isDissimilarity_iff {S : Type*} (ρ : S → S → ℝ) :
    IsDissimilarity ρ ↔
      (∀ x y : S, 0 ≤ ρ x y) ∧ (∀ x y : S, ρ x y = ρ y x) ∧ (∀ x y : S, ρ x y = 0 ↔ x = y) :=
  Iff.rfl

/-- Every value of a dissimilarity is nonnegative. -/
theorem IsDissimilarity.nonneg {S : Type*} {ρ : S → S → ℝ}
    (hρ : IsDissimilarity ρ) (x y : S) : 0 ≤ ρ x y :=
  hρ.1 x y

/-- Every dissimilarity is symmetric. -/
theorem IsDissimilarity.symm {S : Type*} {ρ : S → S → ℝ}
    (hρ : IsDissimilarity ρ) (x y : S) : ρ x y = ρ y x :=
  hρ.2.1 x y

/-- A dissimilarity vanishes if and only if its arguments are equal. -/
theorem IsDissimilarity.eq_zero_iff {S : Type*} {ρ : S → S → ℝ}
    (hρ : IsDissimilarity ρ) (x y : S) : ρ x y = 0 ↔ x = y :=
  hρ.2.2 x y

/-- Every dissimilarity vanishes on the diagonal. -/
theorem IsDissimilarity.self {S : Type*} {ρ : S → S → ℝ}
    (hρ : IsDissimilarity ρ) (x : S) : ρ x x = 0 :=
  (hρ.eq_zero_iff x x).mpr rfl

/-- Distinct elements have strictly positive dissimilarity. -/
theorem IsDissimilarity.pos_of_ne {S : Type*} {ρ : S → S → ℝ}
    (hρ : IsDissimilarity ρ) {x y : S} (hxy : x ≠ y) : 0 < ρ x y :=
  lt_of_le_of_ne (hρ.nonneg x y) (Ne.symm ((mt (hρ.eq_zero_iff x y).mp) hxy))

/-- Distinct elements have nonzero dissimilarity. -/
theorem IsDissimilarity.ne_zero_of_ne {S : Type*} {ρ : S → S → ℝ}
    (hρ : IsDissimilarity ρ) {x y : S} (hxy : x ≠ y) : ρ x y ≠ 0 :=
  (hρ.pos_of_ne hxy).ne'

/-- Pullback of a dissimilarity along an equivalence. -/
theorem IsDissimilarity.comp_equiv {S S' : Type*} {ρ : S → S → ℝ}
    (hρ : IsDissimilarity ρ) (e : S' ≃ S) :
    IsDissimilarity (fun x y ↦ ρ (e x) (e y)) :=
  ⟨fun x y ↦ hρ.nonneg (e x) (e y),
    fun x y ↦ hρ.symm (e x) (e y),
    fun x y ↦ (hρ.eq_zero_iff (e x) (e y)).trans e.injective.eq_iff⟩

/-- Equivalence pullback preserves `RobinsonSpace.IsDissimilarity`. -/
theorem isDissimilarity_comp_equiv_iff {S S' : Type*} (ρ : S → S → ℝ) (e : S' ≃ S) :
    IsDissimilarity (fun x y ↦ ρ (e x) (e y)) ↔ IsDissimilarity ρ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_equiv e⟩
  simpa only [Equiv.apply_symm_apply] using h.comp_equiv e.symm

/-- The distance function of any metric space is a dissimilarity. -/
theorem isDissimilarity_dist {X : Type*} [MetricSpace X] :
    IsDissimilarity (dist : X → X → ℝ) :=
  ⟨fun _ _ ↦ dist_nonneg, fun _ _ ↦ dist_comm _ _, fun _ _ ↦ dist_eq_zero⟩

/-- A dissimilarity `ρ` on `S` is *strict* if distinct unordered pairs `{x, y} ≠ {u, v}`, not both
on the diagonal, receive distinct dissimilarity values. -/
def IsStrictDissimilarity {S : Type*} (ρ : S → S → ℝ) : Prop :=
  IsDissimilarity ρ ∧
    ∀ ⦃x y u v : S⦄, (x ≠ y ∨ u ≠ v) → s(x, y) ≠ s(u, v) → ρ x y ≠ ρ u v

/-- Definitional unfolding of `RobinsonSpace.IsStrictDissimilarity`. -/
theorem isStrictDissimilarity_def {S : Type*} (ρ : S → S → ℝ) :
    IsStrictDissimilarity ρ =
      (IsDissimilarity ρ ∧
        ∀ ⦃x y u v : S⦄, (x ≠ y ∨ u ≠ v) → s(x, y) ≠ s(u, v) → ρ x y ≠ ρ u v) :=
  rfl

@[simp, grind =]
theorem isStrictDissimilarity_iff {S : Type*} (ρ : S → S → ℝ) :
    IsStrictDissimilarity ρ ↔
      IsDissimilarity ρ ∧
        ∀ ⦃x y u v : S⦄, (x ≠ y ∨ u ≠ v) → s(x, y) ≠ s(u, v) → ρ x y ≠ ρ u v :=
  Iff.rfl

/-- Every strict dissimilarity is a dissimilarity. -/
theorem IsStrictDissimilarity.isDissimilarity {S : Type*} {ρ : S → S → ℝ}
    (hρ : IsStrictDissimilarity ρ) : IsDissimilarity ρ :=
  hρ.1

/-- Distinct unordered pairs not both on the diagonal have distinct values under a strict
dissimilarity. -/
theorem IsStrictDissimilarity.ne_of_sym2_ne {S : Type*} {ρ : S → S → ℝ}
    (hρ : IsStrictDissimilarity ρ) {x y u v : S}
    (hne : x ≠ y ∨ u ≠ v) (hpair : s(x, y) ≠ s(u, v)) : ρ x y ≠ ρ u v :=
  hρ.2 hne hpair

/-- A dissimilarity whose off-diagonal unordered pairs take pairwise distinct values is strict. -/
theorem isStrictDissimilarity_of_pairwise_ne {S : Type*} {ρ : S → S → ℝ}
    (hρ : IsDissimilarity ρ)
    (h : ∀ ⦃x y u v : S⦄, x ≠ y → u ≠ v → s(x, y) ≠ s(u, v) → ρ x y ≠ ρ u v) :
    IsStrictDissimilarity ρ := by
  refine ⟨hρ, fun x y u v hne hpair ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy
    have huv : u ≠ v := hne.resolve_left (not_not.mpr rfl)
    rw [hρ.self x]
    exact (hρ.pos_of_ne huv).ne
  · by_cases huv : u = v
    · subst huv
      rw [hρ.self u]
      exact (hρ.pos_of_ne hxy).ne'
    · exact h hxy huv hpair

/-- On a linear order, a dissimilarity whose strictly increasing pairs `(x, y)` with `x < y` take
pairwise distinct values is strict. -/
theorem isStrictDissimilarity_of_lt_pairwise_ne {S : Type*} [LinearOrder S] {ρ : S → S → ℝ}
    (hρ : IsDissimilarity ρ)
    (h : ∀ ⦃x y u v : S⦄, x < y → u < v → (x, y) ≠ (u, v) → ρ x y ≠ ρ u v) :
    IsStrictDissimilarity ρ := by
  refine isStrictDissimilarity_of_pairwise_ne hρ fun x y u v hxy huv hpair ↦ ?_
  have hord : ∀ a b : S, a ≠ b → ρ a b = ρ (min a b) (max a b) ∧ min a b < max a b ∧
      s(min a b, max a b) = s(a, b) := fun a b hab ↦ by
    rcases hab.lt_or_gt with h1 | h1
    · simp [min_eq_left h1.le, max_eq_right h1.le, h1]
    · simp [min_eq_right h1.le, max_eq_left h1.le, h1, hρ.symm a b, Sym2.eq_swap]
  obtain ⟨h1, hlt1, hs1⟩ := hord x y hxy
  obtain ⟨h2, hlt2, hs2⟩ := hord u v huv
  rw [h1, h2]
  refine h hlt1 hlt2 fun heq ↦ hpair ?_
  obtain ⟨hx, hy⟩ := Prod.mk.inj heq
  rw [← hs1, ← hs2, hx, hy]

/-- Pullback of a strict dissimilarity along an equivalence. -/
theorem IsStrictDissimilarity.comp_equiv {S S' : Type*} {ρ : S → S → ℝ}
    (hρ : IsStrictDissimilarity ρ) (e : S' ≃ S) :
    IsStrictDissimilarity (fun x y ↦ ρ (e x) (e y)) := by
  refine ⟨hρ.isDissimilarity.comp_equiv e, fun x y u v hne hpair ↦ ?_⟩
  refine hρ.ne_of_sym2_ne ?_ ?_
  · rcases hne with hxy | huv
    · exact Or.inl (e.injective.ne hxy)
    · exact Or.inr (e.injective.ne huv)
  · intro heq
    apply hpair
    rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [e.injective hx, e.injective hy]
    · rw [e.injective hx, e.injective hy, Sym2.eq_swap]

/-- Equivalence pullback preserves `RobinsonSpace.IsStrictDissimilarity`. -/
theorem isStrictDissimilarity_comp_equiv_iff {S S' : Type*} (ρ : S → S → ℝ) (e : S' ≃ S) :
    IsStrictDissimilarity (fun x y ↦ ρ (e x) (e y)) ↔ IsStrictDissimilarity ρ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_equiv e⟩
  simpa only [Equiv.apply_symm_apply] using h.comp_equiv e.symm

end Dissimilarity

section Robinson

/-- A relation `r` on `S` is a *compatible Robinson order* for `ρ` if `r` is a strict total order
and `max (ρ x y) (ρ y z) ≤ ρ x z` whenever `r x y` and `r y z`. -/
def IsRobinsonWithOrder {S : Type*} (ρ : S → S → ℝ) (r : S → S → Prop) : Prop :=
  IsStrictTotalOrder S r ∧ ∀ ⦃x y z : S⦄, r x y → r y z → max (ρ x y) (ρ y z) ≤ ρ x z

/-- Definitional unfolding of `RobinsonSpace.IsRobinsonWithOrder`. -/
theorem isRobinsonWithOrder_def {S : Type*} (ρ : S → S → ℝ) (r : S → S → Prop) :
    IsRobinsonWithOrder ρ r =
      (IsStrictTotalOrder S r ∧ ∀ ⦃x y z : S⦄, r x y → r y z → max (ρ x y) (ρ y z) ≤ ρ x z) :=
  rfl

@[simp, grind =]
theorem isRobinsonWithOrder_iff {S : Type*} (ρ : S → S → ℝ) (r : S → S → Prop) :
    IsRobinsonWithOrder ρ r ↔
      IsStrictTotalOrder S r ∧ ∀ ⦃x y z : S⦄, r x y → r y z → max (ρ x y) (ρ y z) ≤ ρ x z :=
  Iff.rfl

/-- Extracts the strict total order property from `RobinsonSpace.IsRobinsonWithOrder`. -/
theorem IsRobinsonWithOrder.isStrictTotalOrder {S : Type*} {ρ : S → S → ℝ} {r : S → S → Prop}
    (hR : IsRobinsonWithOrder ρ r) : IsStrictTotalOrder S r :=
  hR.1

/-- The defining Robinson inequality for triples `r x y`, `r y z`. -/
theorem IsRobinsonWithOrder.max_le {S : Type*} {ρ : S → S → ℝ} {r : S → S → Prop}
    (hR : IsRobinsonWithOrder ρ r) {x y z : S} (hxy : r x y) (hyz : r y z) :
    max (ρ x y) (ρ y z) ≤ ρ x z :=
  hR.2 hxy hyz

/-- Rightward monotonicity along a compatible linear order: `x ≤ y ≤ z` implies `ρ x y ≤ ρ x z`. -/
theorem IsRobinsonWithOrder.mono_right {S : Type*} [LinearOrder S] {ρ : S → S → ℝ}
    (hR : IsRobinsonWithOrder ρ (· < ·)) (hρ : IsDissimilarity ρ)
    {x y z : S} (hxy : x ≤ y) (hyz : y ≤ z) : ρ x y ≤ ρ x z := by
  rcases eq_or_lt_of_le hxy with rfl | hxy'
  · rw [hρ.self x]
    exact hρ.nonneg x z
  · rcases eq_or_lt_of_le hyz with rfl | hyz'
    · exact le_rfl
    · exact le_trans (le_max_left _ _) (hR.max_le hxy' hyz')

/-- Leftward monotonicity along a compatible linear order: `x ≤ y ≤ z` implies `ρ y z ≤ ρ x z`. -/
theorem IsRobinsonWithOrder.mono_left {S : Type*} [LinearOrder S] {ρ : S → S → ℝ}
    (hR : IsRobinsonWithOrder ρ (· < ·)) (hρ : IsDissimilarity ρ)
    {x y z : S} (hxy : x ≤ y) (hyz : y ≤ z) : ρ y z ≤ ρ x z := by
  rcases eq_or_lt_of_le hyz with rfl | hyz'
  · rw [hρ.self y]
    exact hρ.nonneg x y
  · rcases eq_or_lt_of_le hxy with rfl | hxy'
    · exact le_rfl
    · exact le_trans (le_max_right _ _) (hR.max_le hxy' hyz')

/-- Subinterval monotonicity along a compatible linear order: `w ≤ x ≤ y ≤ z` implies
`ρ x y ≤ ρ w z`. -/
theorem IsRobinsonWithOrder.mono_subinterval {S : Type*} [LinearOrder S] {ρ : S → S → ℝ}
    (hR : IsRobinsonWithOrder ρ (· < ·)) (hρ : IsDissimilarity ρ)
    {w x y z : S} (hwx : w ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) : ρ x y ≤ ρ w z :=
  (hR.mono_right hρ hxy hyz).trans (hR.mono_left hρ hwx (hxy.trans hyz))

/-- Pullback of `RobinsonSpace.IsRobinsonWithOrder` along an order-preserving equivalence. -/
theorem IsRobinsonWithOrder.comp_equiv {S S' : Type*} {ρ : S → S → ℝ}
    {r : S → S → Prop} {r' : S' → S' → Prop} (hR : IsRobinsonWithOrder ρ r) (e : S' ≃ S)
    (he : ∀ x y : S', r' x y ↔ r (e x) (e y)) :
    IsRobinsonWithOrder (fun x y ↦ ρ (e x) (e y)) r' := by
  have hr : IsStrictTotalOrder S r := hR.isStrictTotalOrder
  have hr' : IsStrictTotalOrder S' r' := by
    let _ := hr
    refine
      { trichotomous := @fun a b h1 h2 ↦ ?_
        irrefl := @fun a ha ↦ Std.Irrefl.irrefl (e a) ((he a a).mp ha)
        trans := fun a b c hab hbc ↦
          (he a c).mpr (IsTrans.trans (e a) (e b) (e c) ((he a b).mp hab) ((he b c).mp hbc)) }
    rcases _root_.trichotomous (r := r) (e a) (e b) with h | h | h
    · exact absurd ((he a b).mpr h) h1
    · exact e.injective h
    · exact absurd ((he b a).mpr h) h2
  exact ⟨hr', fun x y z hxy hyz ↦ hR.max_le ((he x y).mp hxy) ((he y z).mp hyz)⟩

/-- Equivalence pullback preserves `RobinsonSpace.IsRobinsonWithOrder`. -/
theorem isRobinsonWithOrder_comp_equiv_iff {S S' : Type*} (ρ : S → S → ℝ)
    (r : S → S → Prop) (r' : S' → S' → Prop) (e : S' ≃ S)
    (he : ∀ x y : S', r' x y ↔ r (e x) (e y)) :
    IsRobinsonWithOrder (fun x y ↦ ρ (e x) (e y)) r' ↔ IsRobinsonWithOrder ρ r := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_equiv e he⟩
  have he' : ∀ x y : S, r x y ↔ r' (e.symm x) (e.symm y) := fun x y ↦ by
    simpa only [Equiv.apply_symm_apply] using (he (e.symm x) (e.symm y)).symm
  simpa only [Equiv.apply_symm_apply] using h.comp_equiv e.symm he'

/-- A dissimilarity space `(S, ρ)` is *Robinson* if `ρ` is a dissimilarity admitting a compatible
strict total order. -/
def IsRobinson {S : Type*} (ρ : S → S → ℝ) : Prop :=
  IsDissimilarity ρ ∧ ∃ r : S → S → Prop, IsRobinsonWithOrder ρ r

/-- Definitional unfolding of `RobinsonSpace.IsRobinson`. -/
theorem isRobinson_def {S : Type*} (ρ : S → S → ℝ) :
    IsRobinson ρ = (IsDissimilarity ρ ∧ ∃ r : S → S → Prop, IsRobinsonWithOrder ρ r) :=
  rfl

@[simp, grind =]
theorem isRobinson_iff {S : Type*} (ρ : S → S → ℝ) :
    IsRobinson ρ ↔ IsDissimilarity ρ ∧ ∃ r : S → S → Prop, IsRobinsonWithOrder ρ r :=
  Iff.rfl

/-- Every Robinson dissimilarity is a dissimilarity. -/
theorem IsRobinson.isDissimilarity {S : Type*} {ρ : S → S → ℝ} (hR : IsRobinson ρ) :
    IsDissimilarity ρ :=
  hR.1

/-- Pullback of `RobinsonSpace.IsRobinson` along an equivalence. -/
theorem IsRobinson.comp_equiv {S S' : Type*} {ρ : S → S → ℝ}
    (hR : IsRobinson ρ) (e : S' ≃ S) :
    IsRobinson (fun x y ↦ ρ (e x) (e y)) := by
  rcases hR with ⟨hρ, r, hr⟩
  exact ⟨hρ.comp_equiv e, fun x y ↦ r (e x) (e y), hr.comp_equiv e fun _ _ ↦ Iff.rfl⟩

/-- Equivalence pullback preserves `RobinsonSpace.IsRobinson`. -/
theorem isRobinson_comp_equiv_iff {S S' : Type*} (ρ : S → S → ℝ) (e : S' ≃ S) :
    IsRobinson (fun x y ↦ ρ (e x) (e y)) ↔ IsRobinson ρ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_equiv e⟩
  simpa only [Equiv.apply_symm_apply] using h.comp_equiv e.symm

/-- A dissimilarity space `(S, ρ)` is *strict Robinson* if `ρ` is a strict dissimilarity admitting
a compatible strict total order. -/
def IsStrictRobinson {S : Type*} (ρ : S → S → ℝ) : Prop :=
  IsStrictDissimilarity ρ ∧ ∃ r : S → S → Prop, IsRobinsonWithOrder ρ r

/-- Definitional unfolding of `RobinsonSpace.IsStrictRobinson`. -/
theorem isStrictRobinson_def {S : Type*} (ρ : S → S → ℝ) :
    IsStrictRobinson ρ = (IsStrictDissimilarity ρ ∧ ∃ r : S → S → Prop, IsRobinsonWithOrder ρ r) :=
  rfl

@[simp, grind =]
theorem isStrictRobinson_iff {S : Type*} (ρ : S → S → ℝ) :
    IsStrictRobinson ρ ↔ IsStrictDissimilarity ρ ∧ ∃ r : S → S → Prop, IsRobinsonWithOrder ρ r :=
  Iff.rfl

/-- Every strict Robinson dissimilarity is a strict dissimilarity. -/
theorem IsStrictRobinson.isStrictDissimilarity {S : Type*} {ρ : S → S → ℝ}
    (hR : IsStrictRobinson ρ) : IsStrictDissimilarity ρ :=
  hR.1

/-- Every strict Robinson dissimilarity is a Robinson dissimilarity. -/
theorem IsStrictRobinson.isRobinson {S : Type*} {ρ : S → S → ℝ}
    (hR : IsStrictRobinson ρ) : IsRobinson ρ :=
  ⟨hR.isStrictDissimilarity.isDissimilarity, hR.2⟩

/-- Pullback of `RobinsonSpace.IsStrictRobinson` along an equivalence. -/
theorem IsStrictRobinson.comp_equiv {S S' : Type*} {ρ : S → S → ℝ}
    (hR : IsStrictRobinson ρ) (e : S' ≃ S) :
    IsStrictRobinson (fun x y ↦ ρ (e x) (e y)) := by
  rcases hR with ⟨hρ, r, hr⟩
  exact ⟨hρ.comp_equiv e, fun x y ↦ r (e x) (e y), hr.comp_equiv e fun _ _ ↦ Iff.rfl⟩

/-- Equivalence pullback preserves `RobinsonSpace.IsStrictRobinson`. -/
theorem isStrictRobinson_comp_equiv_iff {S S' : Type*} (ρ : S → S → ℝ) (e : S' ≃ S) :
    IsStrictRobinson (fun x y ↦ ρ (e x) (e y)) ↔ IsStrictRobinson ρ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_equiv e⟩
  simpa only [Equiv.apply_symm_apply] using h.comp_equiv e.symm

/-- Any strict total order on a finite type `S` is isomorphic to `(Fin (Nat.card S), <)`. -/
theorem exists_orderIso_fin_of_isStrictTotalOrder {S : Type*} [Finite S]
    {r : S → S → Prop} (hr : IsStrictTotalOrder S r) :
    ∃ e : Fin (Nat.card S) ≃ S, ∀ i j : Fin (Nat.card S), i < j ↔ r (e i) (e j) := by
  classical
  let _ := Fintype.ofFinite S
  let _ := hr
  let _ : LinearOrder S := linearOrderOfSTO r
  let iso : Fin (Nat.card S) ≃o S := Fintype.orderIsoFinOfCardEq S Nat.card_eq_fintype_card.symm
  refine ⟨iso.toEquiv, fun i j ↦ ?_⟩
  rw [← iso.lt_iff_lt]
  have hlt : ∀ a b : S, a < b ↔ r a b := fun a b ↦ by
    rw [lt_iff_le_not_ge]
    change (a = b ∨ r a b) ∧ ¬ (b = a ∨ r b a) ↔ r a b
    constructor
    · rintro ⟨rfl | h1, h2⟩
      · exact absurd (Or.inl rfl) h2
      · exact h1
    · intro h1
      refine ⟨Or.inr h1, ?_⟩
      rintro (rfl | h2)
      · exact hr.irrefl _ h1
      · exact hr.irrefl _ (hr.trans _ _ _ h1 h2)
  exact (hlt (iso i) (iso j)).symm

/-- Canonical-order reduction of a finite space with a compatible Robinson order `r` to
`Fin (Nat.card S)` with the standard order `<`. -/
theorem exists_orderIso_fin_of_isRobinsonWithOrder {S : Type*} [Finite S]
    {ρ : S → S → ℝ} {r : S → S → Prop} (hR : IsRobinsonWithOrder ρ r) :
    ∃ e : Fin (Nat.card S) ≃ S,
      (∀ i j : Fin (Nat.card S), i < j ↔ r (e i) (e j)) ∧
        IsRobinsonWithOrder (fun i j ↦ ρ (e i) (e j)) (· < ·) := by
  obtain ⟨e, he⟩ := exists_orderIso_fin_of_isStrictTotalOrder hR.isStrictTotalOrder
  exact ⟨e, he, hR.comp_equiv e he⟩

/-- Canonical-order reduction of a finite Robinson space to `Fin (Nat.card S)` with `<`. -/
theorem exists_orderIso_fin_of_isRobinson {S : Type*} [Finite S]
    {ρ : S → S → ℝ} (hR : IsRobinson ρ) :
    ∃ e : Fin (Nat.card S) ≃ S,
      IsDissimilarity (fun i j ↦ ρ (e i) (e j)) ∧
        IsRobinsonWithOrder (fun i j ↦ ρ (e i) (e j)) (· < ·) := by
  rcases hR with ⟨hρ, r, hr⟩
  obtain ⟨e, _, hR'⟩ := exists_orderIso_fin_of_isRobinsonWithOrder hr
  exact ⟨e, hρ.comp_equiv e, hR'⟩

/-- Canonical-order reduction of a finite strict Robinson space to `Fin (Nat.card S)` with `<`. -/
theorem exists_orderIso_fin_of_isStrictRobinson {S : Type*} [Finite S]
    {ρ : S → S → ℝ} (hR : IsStrictRobinson ρ) :
    ∃ e : Fin (Nat.card S) ≃ S,
      IsStrictDissimilarity (fun i j ↦ ρ (e i) (e j)) ∧
        IsRobinsonWithOrder (fun i j ↦ ρ (e i) (e j)) (· < ·) := by
  rcases hR with ⟨hρ, r, hr⟩
  obtain ⟨e, _, hR'⟩ := exists_orderIso_fin_of_isRobinsonWithOrder hr
  exact ⟨e, hρ.comp_equiv e, hR'⟩

end Robinson

section ValidDrawing

universe u

/-- An injection `I : S → X` into a metric space is a *valid drawing* of `(S, ρ)` if
`ρ x y < ρ x z` implies `dist (I x) (I y) < dist (I x) (I z)` for all `x, y, z : S`. -/
def ValidDrawing {S X : Type*} [MetricSpace X] (ρ : S → S → ℝ) (I : S → X) : Prop :=
  Function.Injective I ∧ ∀ x y z : S, ρ x y < ρ x z → dist (I x) (I y) < dist (I x) (I z)

/-- Definitional unfolding of `RobinsonSpace.ValidDrawing`. -/
theorem validDrawing_def {S X : Type*} [MetricSpace X] (ρ : S → S → ℝ) (I : S → X) :
    ValidDrawing ρ I =
      (Function.Injective I ∧ ∀ x y z : S, ρ x y < ρ x z → dist (I x) (I y) < dist (I x) (I z)) :=
  rfl

@[simp, grind =]
theorem validDrawing_iff {S X : Type*} [MetricSpace X] (ρ : S → S → ℝ) (I : S → X) :
    ValidDrawing ρ I ↔
      Function.Injective I ∧ ∀ x y z : S, ρ x y < ρ x z → dist (I x) (I y) < dist (I x) (I z) :=
  Iff.rfl

/-- Every valid drawing is injective. -/
theorem ValidDrawing.injective {S X : Type*} [MetricSpace X] {ρ : S → S → ℝ} {I : S → X}
    (hI : ValidDrawing ρ I) : Function.Injective I :=
  hI.1

/-- Strict dissimilarity comparison yields strict distance comparison under a valid drawing. -/
theorem ValidDrawing.dist_lt {S X : Type*} [MetricSpace X] {ρ : S → S → ℝ} {I : S → X}
    (hI : ValidDrawing ρ I) {x y z : S} (h : ρ x y < ρ x z) :
    dist (I x) (I y) < dist (I x) (I z) :=
  hI.2 x y z h

/-- Postcomposing a valid drawing with an isometry yields a valid drawing. -/
theorem ValidDrawing.comp_isometry {S X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {ρ : S → S → ℝ} {I : S → X} (hI : ValidDrawing ρ I) {f : X → Y} (hf : Isometry f) :
    ValidDrawing ρ (f ∘ I) := by
  refine ⟨hf.injective.comp hI.injective, fun x y z h ↦ ?_⟩
  simpa only [Function.comp_apply, hf.dist_eq] using hI.dist_lt h

/-- Precomposing a valid drawing with an equivalence preserves validity for the pulled-back
dissimilarity. -/
theorem ValidDrawing.comp_equiv {S S' X : Type*} [MetricSpace X]
    {ρ : S → S → ℝ} {I : S → X} (hI : ValidDrawing ρ I) (e : S' ≃ S) :
    ValidDrawing (fun x y ↦ ρ (e x) (e y)) (I ∘ e) :=
  ⟨hI.injective.comp e.injective, fun _ _ _ h ↦ hI.dist_lt h⟩

/-- Equivalence pullback preserves `RobinsonSpace.ValidDrawing`. -/
theorem validDrawing_comp_equiv_iff {S S' X : Type*} [MetricSpace X]
    (ρ : S → S → ℝ) (I : S → X) (e : S' ≃ S) :
    ValidDrawing (fun x y ↦ ρ (e x) (e y)) (I ∘ e) ↔ ValidDrawing ρ I := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_equiv e⟩
  simpa only [Function.comp_def, Equiv.apply_symm_apply] using h.comp_equiv e.symm

/-- Pushing a valid drawing forward along an equivalence from the pulled-back dissimilarity. -/
theorem ValidDrawing.of_comp_equiv {S S' X : Type*} [MetricSpace X]
    {ρ : S → S → ℝ} {e : S' ≃ S} {I' : S' → X}
    (hI : ValidDrawing (fun x y ↦ ρ (e x) (e y)) I') :
    ValidDrawing ρ (I' ∘ e.symm) := by
  refine ⟨hI.injective.comp e.symm.injective, fun _ _ _ h ↦ ?_⟩
  simpa only [Function.comp_apply] using
    hI.dist_lt (by simpa only [Equiv.apply_symm_apply] using h)

/-- A dissimilarity space `(S, ρ)` admits a *real-tree valid drawing* if there exists a real
tree `T` (in the same universe as `S`) and a valid drawing `I : S → T`. -/
def AdmitsRealTreeValidDrawing {S : Type u} (ρ : S → S → ℝ) : Prop :=
  ∃ (T : Type u) (instT : MetricSpace T) (_ : @Metric.IsRealTree T instT) (I : S → T),
    ValidDrawing ρ I

/-- Definitional unfolding of `RobinsonSpace.AdmitsRealTreeValidDrawing`. -/
theorem admitsRealTreeValidDrawing_def {S : Type u} (ρ : S → S → ℝ) :
    AdmitsRealTreeValidDrawing ρ =
      ∃ (T : Type u) (instT : MetricSpace T) (_ : @Metric.IsRealTree T instT) (I : S → T),
        ValidDrawing ρ I :=
  rfl

@[simp, grind =]
theorem admitsRealTreeValidDrawing_iff {S : Type u} (ρ : S → S → ℝ) :
    AdmitsRealTreeValidDrawing ρ ↔
      ∃ (T : Type u) (instT : MetricSpace T) (_ : @Metric.IsRealTree T instT) (I : S → T),
        ValidDrawing ρ I :=
  Iff.rfl

/-- Packages a valid drawing into a real tree `T` as `RobinsonSpace.AdmitsRealTreeValidDrawing`. -/
theorem AdmitsRealTreeValidDrawing.of_validDrawing {S T : Type u} [MetricSpace T]
    [Metric.IsRealTree T] {ρ : S → S → ℝ} {I : S → T} (hI : ValidDrawing ρ I) :
    AdmitsRealTreeValidDrawing ρ :=
  ⟨T, inferInstance, inferInstance, I, hI⟩

/-- Equivalence pullback preserves `RobinsonSpace.AdmitsRealTreeValidDrawing`. -/
theorem admitsRealTreeValidDrawing_comp_equiv_iff {S S' : Type u}
    (ρ : S → S → ℝ) (e : S' ≃ S) :
    AdmitsRealTreeValidDrawing (fun x y ↦ ρ (e x) (e y)) ↔ AdmitsRealTreeValidDrawing ρ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨T, instT, hT, I, hI⟩
    let _ := instT
    let _ := hT
    exact ⟨T, instT, hT, I ∘ e.symm, hI.of_comp_equiv⟩
  · rintro ⟨T, instT, hT, I, hI⟩
    let _ := instT
    let _ := hT
    exact ⟨T, instT, hT, I ∘ e, hI.comp_equiv e⟩

/-- A dissimilarity space `(S, ρ)` admits a *caterpillar valid drawing* if there exists a finite
caterpillar graph `G` with positive symmetric edge weights `w` and a valid drawing `I` into the
induced weighted metric space `G.WeightedMetric w hG.isTree.connected hw`. -/
noncomputable def AdmitsCaterpillarValidDrawing {S : Type*} (ρ : S → S → ℝ) : Prop :=
  ∃ (V : Type) (instV : Fintype V) (G : SimpleGraph V) (hG : G.IsCaterpillar)
    (w : V → V → ℝ) (hw : G.IsPosEdgeWeight w)
    (I : S → G.WeightedMetric w hG.isTree.connected hw),
    @ValidDrawing S (G.WeightedMetric w hG.isTree.connected hw)
      (@SimpleGraph.instMetricSpaceWeightedMetric V G
        (fun _ ↦ @Fintype.ofFinite _ (@Subtype.finite _ (@Finite.of_fintype V instV) _))
        w hG.isTree.connected hw)
      ρ I

/-- Definitional unfolding of `RobinsonSpace.AdmitsCaterpillarValidDrawing`. -/
theorem admitsCaterpillarValidDrawing_def {S : Type*} (ρ : S → S → ℝ) :
    AdmitsCaterpillarValidDrawing ρ =
      ∃ (V : Type) (instV : Fintype V) (G : SimpleGraph V) (hG : G.IsCaterpillar)
        (w : V → V → ℝ) (hw : G.IsPosEdgeWeight w)
        (I : S → G.WeightedMetric w hG.isTree.connected hw),
        @ValidDrawing S (G.WeightedMetric w hG.isTree.connected hw)
          (@SimpleGraph.instMetricSpaceWeightedMetric V G
            (fun _ ↦ @Fintype.ofFinite _ (@Subtype.finite _ (@Finite.of_fintype V instV) _))
            w hG.isTree.connected hw)
          ρ I :=
  rfl

@[simp, grind =]
theorem admitsCaterpillarValidDrawing_iff {S : Type*} (ρ : S → S → ℝ) :
    AdmitsCaterpillarValidDrawing ρ ↔
      ∃ (V : Type) (instV : Fintype V) (G : SimpleGraph V) (hG : G.IsCaterpillar)
        (w : V → V → ℝ) (hw : G.IsPosEdgeWeight w)
        (I : S → G.WeightedMetric w hG.isTree.connected hw),
        @ValidDrawing S (G.WeightedMetric w hG.isTree.connected hw)
          (@SimpleGraph.instMetricSpaceWeightedMetric V G
            (fun _ ↦ @Fintype.ofFinite _ (@Subtype.finite _ (@Finite.of_fintype V instV) _))
            w hG.isTree.connected hw)
          ρ I :=
  Iff.rfl

/-- Packages a valid drawing into a weighted finite caterpillar metric as
`RobinsonSpace.AdmitsCaterpillarValidDrawing`. -/
theorem AdmitsCaterpillarValidDrawing.of_validDrawing {S : Type*} {V : Type} [Finite V]
    {G : SimpleGraph V} [G.LocallyFinite] (hG : G.IsCaterpillar)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {ρ : S → S → ℝ}
    {I : S → G.WeightedMetric w hG.isTree.connected hw} (hI : ValidDrawing ρ I) :
    AdmitsCaterpillarValidDrawing ρ := by
  classical
  refine ⟨V, Fintype.ofFinite V, G, hG, w, hw, I, ?_⟩
  exact ⟨hI.injective, fun _ _ _ h ↦ hI.dist_lt h⟩

/-- Extracts a finite weighted caterpillar graph and valid drawing from
`RobinsonSpace.AdmitsCaterpillarValidDrawing`. -/
theorem AdmitsCaterpillarValidDrawing.exists_validDrawing {S : Type*} {ρ : S → S → ℝ}
    (h : AdmitsCaterpillarValidDrawing ρ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : G.LocallyFinite) (hG : G.IsCaterpillar)
      (w : V → V → ℝ) (hw : G.IsPosEdgeWeight w)
      (I : S → G.WeightedMetric w hG.isTree.connected hw), ValidDrawing ρ I := by
  rcases h with ⟨V, instV, G, hG, w, hw, I, hI⟩
  let instLF : G.LocallyFinite :=
    fun _ ↦ @Fintype.ofFinite _ (@Subtype.finite _ (@Finite.of_fintype V instV) _)
  exact ⟨V, instV, G, instLF, hG, w, hw, I, hI⟩

/-- Equivalence pullback preserves `RobinsonSpace.AdmitsCaterpillarValidDrawing`. -/
theorem admitsCaterpillarValidDrawing_comp_equiv_iff {S S' : Type*}
    (ρ : S → S → ℝ) (e : S' ≃ S) :
    AdmitsCaterpillarValidDrawing (fun x y ↦ ρ (e x) (e y)) ↔
      AdmitsCaterpillarValidDrawing ρ := by
  refine ⟨?_, ?_⟩
  · intro h
    obtain ⟨V, instV, G, instLF, hG, w, hw, I, hI⟩ := h.exists_validDrawing
    exact AdmitsCaterpillarValidDrawing.of_validDrawing hG hw hI.of_comp_equiv
  · intro h
    obtain ⟨V, instV, G, instLF, hG, w, hw, I, hI⟩ := h.exists_validDrawing
    exact AdmitsCaterpillarValidDrawing.of_validDrawing hG hw (hI.comp_equiv e)

end ValidDrawing

section CenterMatrix

variable {n : ℕ}

/-- The *left center* `leftCenter ρ i k` is the largest index `j ∈ [i, k]` such that
`ρ i j < ρ j k` (or `i` if no such index lies in `(i, k]`). -/
noncomputable def leftCenter (ρ : Fin n → Fin n → ℝ) (i k : Fin n) : Fin n := by
  classical
  exact (insert i ((Finset.Icc i k).filter fun j ↦ ρ i j < ρ j k)).max'
    (Finset.insert_nonempty _ _)

/-- Definitional unfolding of `RobinsonSpace.leftCenter`. -/
theorem leftCenter_def (ρ : Fin n → Fin n → ℝ) (i k : Fin n)
    [DecidablePred fun j ↦ ρ i j < ρ j k] :
    leftCenter ρ i k =
      (insert i ((Finset.Icc i k).filter fun j ↦ ρ i j < ρ j k)).max'
        (Finset.insert_nonempty _ _) := by
  classical
  simp only [leftCenter]
  congr 2
  ext j
  simp

/-- The *right center* `rightCenter ρ k i` is the smallest index `j ∈ [i, k]` such that
`ρ j k < ρ i j` (or `k` if no such index lies in `[i, k)`). -/
noncomputable def rightCenter (ρ : Fin n → Fin n → ℝ) (k i : Fin n) : Fin n := by
  classical
  exact (insert k ((Finset.Icc i k).filter fun j ↦ ρ j k < ρ i j)).min'
    (Finset.insert_nonempty _ _)

/-- Definitional unfolding of `RobinsonSpace.rightCenter`. -/
theorem rightCenter_def (ρ : Fin n → Fin n → ℝ) (k i : Fin n)
    [DecidablePred fun j ↦ ρ j k < ρ i j] :
    rightCenter ρ k i =
      (insert k ((Finset.Icc i k).filter fun j ↦ ρ j k < ρ i j)).min'
        (Finset.insert_nonempty _ _) := by
  classical
  simp only [rightCenter]
  congr 2
  ext j
  simp

/-- The *matrix of centers* of a dissimilarity space on `Fin n`, having `leftCenter ρ i j` above
the diagonal, `i` on the diagonal, and `rightCenter ρ i j` below the diagonal. -/
noncomputable def centerMatrix (ρ : Fin n → Fin n → ℝ) : Matrix (Fin n) (Fin n) (Fin n) :=
  Matrix.of fun i j ↦ if i < j then leftCenter ρ i j else if j < i then rightCenter ρ i j else i

/-- Definitional unfolding of `RobinsonSpace.centerMatrix`. -/
theorem centerMatrix_def (ρ : Fin n → Fin n → ℝ) :
    centerMatrix ρ =
      Matrix.of fun i j ↦
        if i < j then leftCenter ρ i j else if j < i then rightCenter ρ i j else i :=
  rfl

/-- Entrywise evaluation of `RobinsonSpace.centerMatrix`. -/
theorem centerMatrix_apply (ρ : Fin n → Fin n → ℝ) (i j : Fin n) :
    centerMatrix ρ i j =
      if i < j then leftCenter ρ i j else if j < i then rightCenter ρ i j else i :=
  rfl

@[simp, grind =]
theorem leftCenter_self (ρ : Fin n → Fin n → ℝ) (i : Fin n) :
    leftCenter ρ i i = i := by
  classical
  rw [leftCenter_def]
  have hsub : insert i ((Finset.Icc i i).filter fun j ↦ ρ i j < ρ j i) = {i} := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    exact ⟨fun h ↦ h.elim id fun ⟨⟨h1, h2⟩, _⟩ ↦ le_antisymm h2 h1, Or.inl⟩
  simp only [hsub, Finset.max'_singleton]

@[simp, grind =]
theorem rightCenter_self (ρ : Fin n → Fin n → ℝ) (i : Fin n) :
    rightCenter ρ i i = i := by
  classical
  rw [rightCenter_def]
  have hsub : insert i ((Finset.Icc i i).filter fun j ↦ ρ j i < ρ i j) = {i} := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    exact ⟨fun h ↦ h.elim id fun ⟨⟨h1, h2⟩, _⟩ ↦ le_antisymm h2 h1, Or.inl⟩
  simp only [hsub, Finset.min'_singleton]

@[simp, grind =]
theorem centerMatrix_diag (ρ : Fin n → Fin n → ℝ) (i : Fin n) :
    centerMatrix ρ i i = i := by
  simp [centerMatrix_apply]

@[simp, grind =]
theorem centerMatrix_of_lt (ρ : Fin n → Fin n → ℝ) {i j : Fin n} (hij : i < j) :
    centerMatrix ρ i j = leftCenter ρ i j := by
  simp [centerMatrix_apply, hij]

@[simp, grind =]
theorem centerMatrix_of_gt (ρ : Fin n → Fin n → ℝ) {i j : Fin n} (hji : j < i) :
    centerMatrix ρ i j = rightCenter ρ i j := by
  simp [centerMatrix_apply, hji, hji.not_gt]

private lemma leftCenter_mem_insert (ρ : Fin n → Fin n → ℝ) (i k : Fin n)
    [DecidablePred fun j ↦ ρ i j < ρ j k] :
    leftCenter ρ i k ∈ insert i ((Finset.Icc i k).filter fun j ↦ ρ i j < ρ j k) := by
  rw [leftCenter_def]
  exact Finset.max'_mem _ _

private lemma rightCenter_mem_insert (ρ : Fin n → Fin n → ℝ) (k i : Fin n)
    [DecidablePred fun j ↦ ρ j k < ρ i j] :
    rightCenter ρ k i ∈ insert k ((Finset.Icc i k).filter fun j ↦ ρ j k < ρ i j) := by
  rw [rightCenter_def]
  exact Finset.min'_mem _ _

/-- The left center `leftCenter ρ i k` is always at least `i`. -/
theorem le_leftCenter (ρ : Fin n → Fin n → ℝ) (i k : Fin n) :
    i ≤ leftCenter ρ i k := by
  classical
  rw [leftCenter_def]
  exact Finset.le_max' _ i (Finset.mem_insert_self _ _)

/-- Whenever `i ≤ k`, the left center `leftCenter ρ i k` is at most `k`. -/
theorem leftCenter_le (ρ : Fin n → Fin n → ℝ) {i k : Fin n} (hik : i ≤ k) :
    leftCenter ρ i k ≤ k := by
  classical
  rw [leftCenter_def]
  refine Finset.max'_le _ _ _ fun j hj ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc] at hj
  rcases hj with rfl | ⟨⟨_, hjk⟩, _⟩
  · exact hik
  · exact hjk

/-- For `i < k` in a dissimilarity space, `leftCenter ρ i k` is strictly less than `k`. -/
theorem leftCenter_lt {ρ : Fin n → Fin n → ℝ} (hρ : IsDissimilarity ρ)
    {i k : Fin n} (hik : i < k) : leftCenter ρ i k < k := by
  classical
  refine lt_of_le_of_ne (leftCenter_le ρ hik.le) fun heq ↦ ?_
  have hmem := leftCenter_mem_insert ρ i k
  rw [heq] at hmem
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc] at hmem
  rcases hmem with hki | ⟨_, hlt⟩
  · exact hik.ne' hki
  · rw [hρ.self k] at hlt
    exact (hρ.nonneg i k).not_gt hlt

/-- The right center `rightCenter ρ k i` is always at most `k`. -/
theorem rightCenter_le (ρ : Fin n → Fin n → ℝ) (k i : Fin n) :
    rightCenter ρ k i ≤ k := by
  classical
  rw [rightCenter_def]
  exact Finset.min'_le _ k (Finset.mem_insert_self _ _)

/-- Whenever `i ≤ k`, the right center `rightCenter ρ k i` is at least `i`. -/
theorem le_rightCenter (ρ : Fin n → Fin n → ℝ) {i k : Fin n} (hik : i ≤ k) :
    i ≤ rightCenter ρ k i := by
  classical
  rw [rightCenter_def]
  refine Finset.le_min' _ _ _ fun j hj ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc] at hj
  rcases hj with rfl | ⟨⟨hij, _⟩, _⟩
  · exact hik
  · exact hij

/-- For `i < k` in a dissimilarity space, `rightCenter ρ k i` is strictly greater than `i`. -/
theorem lt_rightCenter {ρ : Fin n → Fin n → ℝ} (hρ : IsDissimilarity ρ)
    {i k : Fin n} (hik : i < k) : i < rightCenter ρ k i := by
  classical
  refine lt_of_le_of_ne (le_rightCenter ρ hik.le) fun heq ↦ ?_
  have hmem := rightCenter_mem_insert ρ k i
  rw [← heq] at hmem
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc] at hmem
  rcases hmem with hik_eq | ⟨_, hlt⟩
  · exact hik.ne hik_eq
  · rw [hρ.self i] at hlt
    exact (hρ.nonneg i k).not_gt hlt

private theorem lt_of_leftCenter {ρ : Fin n → Fin n → ℝ} (hρ : IsDissimilarity ρ)
    {i k : Fin n} (hik : i < k) :
    ρ i (leftCenter ρ i k) < ρ (leftCenter ρ i k) k := by
  classical
  have hmem := leftCenter_mem_insert ρ i k
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc] at hmem
  rcases hmem with heq | ⟨_, hlt⟩
  · rw [heq, hρ.self i]
    exact hρ.pos_of_ne hik.ne
  · exact hlt

private theorem lt_of_rightCenter {ρ : Fin n → Fin n → ℝ} (hρ : IsDissimilarity ρ)
    {i k : Fin n} (hik : i < k) :
    ρ (rightCenter ρ k i) k < ρ i (rightCenter ρ k i) := by
  classical
  have hmem := rightCenter_mem_insert ρ k i
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc] at hmem
  rcases hmem with heq | ⟨_, hlt⟩
  · rw [heq, hρ.self k]
    exact hρ.pos_of_ne hik.ne
  · exact hlt

/-- Threshold characterization of `leftCenter`: for `i ≤ j ≤ k` with `i < k`,
`j ≤ leftCenter ρ i k` holds if and only if `ρ i j < ρ j k`. -/
theorem le_leftCenter_iff {ρ : Fin n → Fin n → ℝ}
    (hρ : IsDissimilarity ρ) (hR : IsRobinsonWithOrder ρ (· < ·))
    {i j k : Fin n} (hik : i < k) (hij : i ≤ j) (hjk : j ≤ k) :
    j ≤ leftCenter ρ i k ↔ ρ i j < ρ j k := by
  classical
  constructor
  · intro hjm
    have h1 := hR.mono_right hρ hij hjm
    have h2 := hR.mono_left hρ hjm (leftCenter_le ρ hik.le)
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le (lt_of_leftCenter hρ hik) h2)
  · intro hlt
    rw [leftCenter_def]
    refine Finset.le_max' _ j ?_
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
    exact Or.inr ⟨⟨hij, hjk⟩, hlt⟩

/-- Threshold characterization of `rightCenter`: for `i ≤ j ≤ k` with `i < k`,
`rightCenter ρ k i ≤ j` holds if and only if `ρ j k < ρ i j`. -/
theorem rightCenter_le_iff {ρ : Fin n → Fin n → ℝ}
    (hρ : IsDissimilarity ρ) (hR : IsRobinsonWithOrder ρ (· < ·))
    {i j k : Fin n} (hik : i < k) (hij : i ≤ j) (hjk : j ≤ k) :
    rightCenter ρ k i ≤ j ↔ ρ j k < ρ i j := by
  classical
  constructor
  · intro hmj
    have h1 := hR.mono_left hρ hmj hjk
    have h2 := hR.mono_right hρ (le_rightCenter ρ hik.le) hmj
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le (lt_of_rightCenter hρ hik) h2)
  · intro hlt
    rw [rightCenter_def]
    refine Finset.min'_le _ j ?_
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
    exact Or.inr ⟨⟨hij, hjk⟩, hlt⟩

/-- For `i < k`, the left center is strictly less than the right center. -/
theorem leftCenter_lt_rightCenter {ρ : Fin n → Fin n → ℝ}
    (hρ : IsDissimilarity ρ) (hR : IsRobinsonWithOrder ρ (· < ·))
    {i k : Fin n} (hik : i < k) : leftCenter ρ i k < rightCenter ρ k i := by
  by_contra hnot
  have hrl := le_of_not_gt hnot
  have h1 := hR.mono_right hρ (le_rightCenter ρ hik.le) hrl
  have h2 := hR.mono_left hρ hrl (leftCenter_le ρ hik.le)
  linarith [lt_of_leftCenter hρ hik, lt_of_rightCenter hρ hik]

/-- For `i < k`, the left center is at most the right center. -/
theorem leftCenter_le_rightCenter {ρ : Fin n → Fin n → ℝ}
    (hρ : IsDissimilarity ρ) (hR : IsRobinsonWithOrder ρ (· < ·))
    {i k : Fin n} (hik : i < k) : leftCenter ρ i k ≤ rightCenter ρ k i :=
  (leftCenter_lt_rightCenter hρ hR hik).le

/-- In a strict Robinson space, the left and right centers of any pair `i < k` are consecutive
indices: `(leftCenter ρ i k).val + 1 = (rightCenter ρ k i).val`. -/
theorem leftCenter_add_one_eq_rightCenter {ρ : Fin n → Fin n → ℝ}
    (hS : IsStrictDissimilarity ρ) (hR : IsRobinsonWithOrder ρ (· < ·))
    {i k : Fin n} (hik : i < k) :
    (leftCenter ρ i k).val + 1 = (rightCenter ρ k i).val := by
  have hρ := hS.isDissimilarity
  have hlr := leftCenter_lt_rightCenter hρ hR hik
  let j : Fin n := ⟨(leftCenter ρ i k).val + 1, lt_of_le_of_lt hlr (rightCenter ρ k i).isLt⟩
  have hlj : leftCenter ρ i k < j := Fin.lt_def.mpr (Nat.lt_succ_self _)
  have hij : i ≤ j := (le_leftCenter ρ i k).trans hlj.le
  have hjk : j ≤ k := (show j ≤ rightCenter ρ k i from hlr).trans (rightCenter_le ρ k i)
  have hle1 : ρ j k ≤ ρ i j := by
    by_contra hlt1
    exact hlj.not_ge ((le_leftCenter_iff hρ hR hik hij hjk).mpr (lt_of_not_ge hlt1))
  have hjr : rightCenter ρ k i ≤ j := by
    by_contra hlt_r
    have hle2 : ρ i j ≤ ρ j k := by
      by_contra hlt2
      exact hlt_r ((rightCenter_le_iff hρ hR hik hij hjk).mpr (lt_of_not_ge hlt2))
    have hsym2 : s(i, j) ≠ s(j, k) := fun hs ↦ by
      rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact hik.ne (h1.trans h2)
      · exact hik.ne h1
    exact hS.ne_of_sym2_ne (Or.inl (lt_of_le_of_lt (le_leftCenter ρ i k) hlj).ne)
      hsym2 (le_antisymm hle2 hle1)
  exact le_antisymm hlr hjr

/-- Rightward monotonicity of `leftCenter`: `i ≤ j₁ ≤ j₂` implies
`leftCenter ρ i j₁ ≤ leftCenter ρ i j₂`. -/
theorem leftCenter_mono_right {ρ : Fin n → Fin n → ℝ}
    (hρ : IsDissimilarity ρ) (hR : IsRobinsonWithOrder ρ (· < ·))
    {i j₁ j₂ : Fin n} (hi1 : i ≤ j₁) (h12 : j₁ ≤ j₂) :
    leftCenter ρ i j₁ ≤ leftCenter ρ i j₂ := by
  rcases eq_or_lt_of_le hi1 with rfl | hi1'
  · rw [leftCenter_self]; exact le_leftCenter ρ i j₂
  · rcases eq_or_lt_of_le h12 with rfl | h12'
    · exact le_rfl
    · have hl_le := leftCenter_le ρ hi1
      refine (le_leftCenter_iff hρ hR (hi1'.trans h12')
        (le_leftCenter ρ i j₁) (hl_le.trans h12)).mpr ?_
      exact lt_of_lt_of_le (lt_of_leftCenter hρ hi1') (hR.mono_right hρ hl_le h12)

/-- Leftward monotonicity of `leftCenter`: `i₁ ≤ i₂ ≤ j` implies
`leftCenter ρ i₁ j ≤ leftCenter ρ i₂ j`. -/
theorem leftCenter_mono_left {ρ : Fin n → Fin n → ℝ}
    (hρ : IsDissimilarity ρ) (hR : IsRobinsonWithOrder ρ (· < ·))
    {i₁ i₂ j : Fin n} (h12 : i₁ ≤ i₂) (hi2j : i₂ ≤ j) :
    leftCenter ρ i₁ j ≤ leftCenter ρ i₂ j := by
  rcases eq_or_lt_of_le hi2j with rfl | hi2j'
  · rw [leftCenter_self]; exact leftCenter_le ρ h12
  · by_cases hle : leftCenter ρ i₁ j ≤ i₂
    · exact hle.trans (le_leftCenter ρ i₂ j)
    · have hi2l := le_of_not_ge hle
      refine (le_leftCenter_iff hρ hR hi2j' hi2l (leftCenter_le ρ (h12.trans hi2j))).mpr ?_
      exact lt_of_le_of_lt (hR.mono_left hρ h12 hi2l)
        (lt_of_leftCenter hρ (lt_of_le_of_lt h12 hi2j'))

/-- Leftward monotonicity of `rightCenter`: `j ≤ i₁ ≤ i₂` implies
`rightCenter ρ i₁ j ≤ rightCenter ρ i₂ j`. -/
theorem rightCenter_mono_left {ρ : Fin n → Fin n → ℝ}
    (hρ : IsDissimilarity ρ) (hR : IsRobinsonWithOrder ρ (· < ·))
    {j i₁ i₂ : Fin n} (hj1 : j ≤ i₁) (h12 : i₁ ≤ i₂) :
    rightCenter ρ i₁ j ≤ rightCenter ρ i₂ j := by
  rcases eq_or_lt_of_le hj1 with rfl | hj1'
  · rw [rightCenter_self]; exact le_rightCenter ρ h12
  · rcases eq_or_lt_of_le h12 with rfl | h12'
    · exact le_rfl
    · have hj2 := hj1'.trans h12'
      by_cases hle : i₁ ≤ rightCenter ρ i₂ j
      · exact (rightCenter_le ρ i₁ j).trans hle
      · have hr21 := le_of_not_ge hle
        refine (rightCenter_le_iff hρ hR hj1' (le_rightCenter ρ hj2.le) hr21).mpr ?_
        exact lt_of_le_of_lt (hR.mono_right hρ hr21 h12) (lt_of_rightCenter hρ hj2)

/-- Rightward monotonicity of `rightCenter`: `j₁ ≤ j₂ ≤ i` implies
`rightCenter ρ i j₁ ≤ rightCenter ρ i j₂`. -/
theorem rightCenter_mono_right {ρ : Fin n → Fin n → ℝ}
    (hρ : IsDissimilarity ρ) (hR : IsRobinsonWithOrder ρ (· < ·))
    {j₁ j₂ i : Fin n} (h12 : j₁ ≤ j₂) (hj2i : j₂ ≤ i) :
    rightCenter ρ i j₁ ≤ rightCenter ρ i j₂ := by
  rcases eq_or_lt_of_le hj2i with rfl | hj2i'
  · rw [rightCenter_self]; exact rightCenter_le ρ j₂ j₁
  · have hj2r2 := le_rightCenter ρ hj2i
    refine (rightCenter_le_iff hρ hR (lt_of_le_of_lt h12 hj2i')
      (h12.trans hj2r2) (rightCenter_le ρ i j₂)).mpr ?_
    exact lt_of_lt_of_le (lt_of_rightCenter hρ hj2i') (hR.mono_left hρ h12 hj2r2)

/-- Row monotonicity of the center matrix: for any fixed row `i`, `j₁ ≤ j₂` implies
`centerMatrix ρ i j₁ ≤ centerMatrix ρ i j₂`. -/
theorem centerMatrix_mono_row {ρ : Fin n → Fin n → ℝ}
    (hρ : IsDissimilarity ρ) (hR : IsRobinsonWithOrder ρ (· < ·))
    (i : Fin n) {j₁ j₂ : Fin n} (h12 : j₁ ≤ j₂) :
    centerMatrix ρ i j₁ ≤ centerMatrix ρ i j₂ := by
  rcases le_or_gt i j₁ with hij1 | hj1i
  · rcases eq_or_lt_of_le hij1 with rfl | hij1'
    · rcases eq_or_lt_of_le h12 with rfl | hi2
      · exact le_rfl
      · rw [centerMatrix_diag, centerMatrix_of_lt ρ hi2]; exact le_leftCenter ρ i j₂
    · rw [centerMatrix_of_lt ρ hij1', centerMatrix_of_lt ρ (hij1'.trans_le h12)]
      exact leftCenter_mono_right hρ hR hij1 h12
  · rcases le_or_gt i j₂ with hij2 | hj2i
    · rw [centerMatrix_of_gt ρ hj1i]
      refine (rightCenter_le ρ i j₁).trans ?_
      rcases eq_or_lt_of_le hij2 with rfl | hij2'
      · rw [centerMatrix_diag]
      · rw [centerMatrix_of_lt ρ hij2']; exact le_leftCenter ρ i j₂
    · rw [centerMatrix_of_gt ρ hj1i, centerMatrix_of_gt ρ hj2i]
      exact rightCenter_mono_right hρ hR h12 hj2i.le

/-- Column monotonicity of the center matrix: for any fixed column `j`, `i₁ ≤ i₂` implies
`centerMatrix ρ i₁ j ≤ centerMatrix ρ i₂ j`. -/
theorem centerMatrix_mono_col {ρ : Fin n → Fin n → ℝ}
    (hρ : IsDissimilarity ρ) (hR : IsRobinsonWithOrder ρ (· < ·))
    {i₁ i₂ : Fin n} (h12 : i₁ ≤ i₂) (j : Fin n) :
    centerMatrix ρ i₁ j ≤ centerMatrix ρ i₂ j := by
  rcases le_or_gt i₂ j with hi2j | hji2
  · rcases eq_or_lt_of_le hi2j with rfl | hi2j'
    · rcases eq_or_lt_of_le h12 with rfl | hi1j
      · exact le_rfl
      · rw [centerMatrix_of_lt ρ hi1j, centerMatrix_diag]; exact leftCenter_le ρ h12
    · rw [centerMatrix_of_lt ρ (h12.trans_lt hi2j'), centerMatrix_of_lt ρ hi2j']
      exact leftCenter_mono_left hρ hR h12 hi2j
  · rcases le_or_gt i₁ j with hi1j | hji1
    · rw [centerMatrix_of_gt ρ hji2]
      refine le_trans ?_ (le_rightCenter ρ hji2.le)
      rcases eq_or_lt_of_le hi1j with rfl | hi1j'
      · rw [centerMatrix_diag]
      · rw [centerMatrix_of_lt ρ hi1j']; exact leftCenter_le ρ hi1j
    · rw [centerMatrix_of_gt ρ hji1, centerMatrix_of_gt ρ hji2]
      exact rightCenter_mono_left hρ hR hji1.le h12

end CenterMatrix

end RobinsonSpace

end Papers.arxiv_2602_21023
