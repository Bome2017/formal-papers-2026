module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kui-Wang Choi, "Verification of Stochastic
   Dominance Envy-Freeness in Time Proportional to Input Size", arXiv:2606.16816,
   https://arxiv.org/abs/2606.16816. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.FairDivision.Indivisible.Basic
public import CslibFrontier.GameTheory.RandomAssignment.Basic
public import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Preliminaries for Stochastic Dominance Envy-Freeness Verification

This module formalizes Section 3 (Preliminaries) of Kui-Wang Choi, *Verification of Stochastic
Dominance Envy-Freeness in Time Proportional to Input Size* (`arXiv:2606.16816`,
`main.tex:152-186`), reusing `Cslib.GameTheory.FairDivision.Indivisible.BundleAllocation` and
`AdditiveValuation` and bridging to `Cslib.GameTheory.RandomAssignment.SDDominates`.

## Main definitions

* `WeakPreference`: a weak total-ordering preference (total preorder) over `m` indivisible goods,
  together with its strict part, indifference relation, upper contour sets, and constructors from
  valuations (`ofValuation`, `ofAdditiveValuation`) and strict rankings (`ofPerm`).
* `OrderedWeakPreference`: an explicit preference-matrix row consisting of a permutation
  `order : Equiv.Perm (Fin m)` and adjacent strict-break flags `isStrictBreak : Fin m → Bool`,
  inducing a `WeakPreference` via tier counts (`tier`).
* `SDDominates`: Definition 1 (`main.tex:168-173`), stochastic dominance between bundles of
  indivisible goods under a weak total-ordering preference.
* `IsSDEF`: Definition 2 (`main.tex:177-179`), Stochastic Dominance Envy-Freeness (SD-EF).
* `IsSDEF1`: Definition 3 (`main.tex:183-185`) with the standard empty-bundle guard, alongside
  `IsSDEF1Literal` (without the empty-bundle guard).
* `VerificationInstance`, `NonemptyInstance`: complete fair-division instances with ordered weak
  preferences.

## Main results

* `WeakPreference.exists_ordered`: every weak total-ordering preference admits an
  `OrderedWeakPreference` representation.
* `sdDominates_iff_forall_nonneg_additive`: additive-valuation characterization of stochastic
  dominance (`main.tex:175`) for nonnegative additive valuations consistent with the weak order.
* `sdDominates_ofPerm_iff_randomAssignment`: equivalence with
  `Cslib.GameTheory.RandomAssignment.SDDominates` on indicator vectors for strict rankings.
* `isSDEF1_iff_isSDEF1Literal` and `isSDEF1_literal_empty_bundle_counterexample`: comparison of
  standard `IsSDEF1` with the unguarded literal wording of Definition 3 (`main.tex:184`).
-/

public section

namespace Papers.arxiv_2606_16816

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Weak and strict total-ordering preferences -/

/-- A weak total-ordering preference (total preorder) over `m` indivisible goods, where
`rel g₁ g₂` denotes `g₁ ≽ g₂` (good `g₁` is weakly preferred to good `g₂`). -/
@[ext]
structure WeakPreference (m : ℕ) where
  /-- Weak preference relation `g₁ ≽ g₂`. -/
  rel : Fin m → Fin m → Prop
  /-- Reflexivity: `g ≽ g`. -/
  refl : ∀ g, rel g g
  /-- Transitivity: `g₁ ≽ g₂ → g₂ ≽ g₃ → g₁ ≽ g₃`. -/
  trans : ∀ ⦃g₁ g₂ g₃⦄, rel g₁ g₂ → rel g₂ g₃ → rel g₁ g₃
  /-- Totality: `g₁ ≽ g₂ ∨ g₂ ≽ g₁`. -/
  total : ∀ g₁ g₂, rel g₁ g₂ ∨ rel g₂ g₁

namespace WeakPreference

variable {m : ℕ}

/-- Strict preference `g₁ ≻ g₂`: `g₁ ≽ g₂` and `¬(g₂ ≽ g₁)`. -/
def strict (p : WeakPreference m) (g₁ g₂ : Fin m) : Prop :=
  p.rel g₁ g₂ ∧ ¬ p.rel g₂ g₁

/-- Indifference `g₁ ∼ g₂`: `g₁ ≽ g₂` and `g₂ ≽ g₁`. -/
def indiff (p : WeakPreference m) (g₁ g₂ : Fin m) : Prop :=
  p.rel g₁ g₂ ∧ p.rel g₂ g₁

/-- A preference is a strict total order when indifference implies equality. -/
def IsStrict (p : WeakPreference m) : Prop :=
  ∀ g₁ g₂, p.indiff g₁ g₂ → g₁ = g₂

theorem strict_iff (p : WeakPreference m) (g₁ g₂ : Fin m) :
    p.strict g₁ g₂ ↔ p.rel g₁ g₂ ∧ ¬ p.rel g₂ g₁ := Iff.rfl

theorem indiff_iff (p : WeakPreference m) (g₁ g₂ : Fin m) :
    p.indiff g₁ g₂ ↔ p.rel g₁ g₂ ∧ p.rel g₂ g₁ := Iff.rfl

theorem strict_iff_not_rel (p : WeakPreference m) {g₁ g₂ : Fin m} :
    p.strict g₁ g₂ ↔ ¬ p.rel g₂ g₁ := by
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rcases p.total g₁ g₂ with h12 | h21
  · exact h12
  · exact (h h21).elim

theorem not_strict_iff_rel (p : WeakPreference m) {g₁ g₂ : Fin m} :
    ¬ p.strict g₁ g₂ ↔ p.rel g₂ g₁ := by
  rw [p.strict_iff_not_rel, not_not]

theorem strict_irrefl (p : WeakPreference m) (g : Fin m) : ¬ p.strict g g :=
  fun h ↦ h.2 (p.refl g)

theorem strict_trans (p : WeakPreference m) {g₁ g₂ g₃ : Fin m}
    (h12 : p.strict g₁ g₂) (h23 : p.strict g₂ g₃) : p.strict g₁ g₃ :=
  ⟨p.trans h12.1 h23.1, fun h31 ↦ h12.2 (p.trans h23.1 h31)⟩

theorem strict_of_strict_of_rel (p : WeakPreference m) {g₁ g₂ g₃ : Fin m}
    (h12 : p.strict g₁ g₂) (h23 : p.rel g₂ g₃) : p.strict g₁ g₃ :=
  ⟨p.trans h12.1 h23, fun h31 ↦ h12.2 (p.trans h23 h31)⟩

theorem strict_of_rel_of_strict (p : WeakPreference m) {g₁ g₂ g₃ : Fin m}
    (h12 : p.rel g₁ g₂) (h23 : p.strict g₂ g₃) : p.strict g₁ g₃ :=
  ⟨p.trans h12 h23.1, fun h31 ↦ h23.2 (p.trans h31 h12)⟩

/-- Upper contour set `{g' ∈ O | g' ≽ g}` of good `g` under weak preference `p`. -/
noncomputable def upperContour (p : WeakPreference m) (g : Fin m) : Finset (Fin m) := by
  classical exact Finset.univ.filter fun g' ↦ p.rel g' g

theorem mem_upperContour (p : WeakPreference m) {g g' : Fin m} :
    g' ∈ p.upperContour g ↔ p.rel g' g := by
  classical
  simp [upperContour]

theorem upperContour_subset_of_rel (p : WeakPreference m) {g₁ g₂ : Fin m} (h : p.rel g₁ g₂) :
    p.upperContour g₁ ⊆ p.upperContour g₂ := fun _ hg' ↦
  p.mem_upperContour.2 (p.trans (p.mem_upperContour.1 hg') h)

theorem upperContour_eq_of_indiff (p : WeakPreference m) {g₁ g₂ : Fin m} (h : p.indiff g₁ g₂) :
    p.upperContour g₁ = p.upperContour g₂ :=
  Finset.Subset.antisymm (p.upperContour_subset_of_rel h.1) (p.upperContour_subset_of_rel h.2)

/-- Weak total-ordering preference induced by a cardinal valuation `v : Fin m → ℝ` via
`g₁ ≽ g₂ ↔ v g₁ ≥ v g₂` (`main.tex:161`). -/
def ofValuation (v : Fin m → ℝ) : WeakPreference m where
  rel g₁ g₂ := v g₂ ≤ v g₁
  refl _ := le_rfl
  trans _ _ _ h12 h23 := le_trans h23 h12
  total g₁ g₂ := le_total (v g₂) (v g₁)

@[simp]
theorem ofValuation_rel (v : Fin m → ℝ) (g₁ g₂ : Fin m) :
    (ofValuation v).rel g₁ g₂ ↔ v g₂ ≤ v g₁ := Iff.rfl

theorem ofValuation_strict (v : Fin m → ℝ) (g₁ g₂ : Fin m) :
    (ofValuation v).strict g₁ g₂ ↔ v g₂ < v g₁ := by
  simp only [strict, ofValuation_rel, lt_iff_le_not_ge]

/-- Weak preference induced for agent `i` by an `AdditiveValuation` over `ℝ`. -/
def ofAdditiveValuation {n : ℕ} (W : AdditiveValuation n m ℝ) (i : Fin n) : WeakPreference m :=
  ofValuation (W.weight i)

/-- Strict total-ordering preference induced by a ranking permutation `π : Equiv.Perm (Fin m)`
where `π 0` is the most preferred good and `π (m - 1)` is the least preferred good. -/
def ofPerm (π : Equiv.Perm (Fin m)) : WeakPreference m where
  rel g₁ g₂ := π.symm g₁ ≤ π.symm g₂
  refl _ := le_rfl
  trans _ _ _ h12 h23 := le_trans h12 h23
  total g₁ g₂ := le_total (π.symm g₁) (π.symm g₂)

@[simp]
theorem ofPerm_rel (π : Equiv.Perm (Fin m)) (g₁ g₂ : Fin m) :
    (ofPerm π).rel g₁ g₂ ↔ π.symm g₁ ≤ π.symm g₂ := Iff.rfl

theorem ofPerm_strict (π : Equiv.Perm (Fin m)) (g₁ g₂ : Fin m) :
    (ofPerm π).strict g₁ g₂ ↔ π.symm g₁ < π.symm g₂ := by
  simp only [strict, ofPerm_rel, lt_iff_le_not_ge]

theorem isStrict_ofPerm (π : Equiv.Perm (Fin m)) : (ofPerm π).IsStrict := fun _ _ ⟨h12, h21⟩ ↦
  π.symm.injective (le_antisymm h12 h21)

/-- Every weak total-ordering preference on `Fin m` is induced by a nonnegative real valuation. -/
theorem exists_nonneg_valuation (p : WeakPreference m) :
    ∃ v : Fin m → ℝ, (∀ g, 0 ≤ v g) ∧ p = ofValuation v := by
  classical
  let v : Fin m → ℝ := fun g ↦ ((Finset.univ.filter fun g' ↦ p.rel g g').card : ℝ)
  refine ⟨v, fun g ↦ Nat.cast_nonneg _, ?_⟩
  ext g₁ g₂
  simp only [ofValuation_rel, v, Nat.cast_le]
  constructor
  · intro h12
    refine Finset.card_le_card fun g' hg' ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg' ⊢
    exact p.trans h12 hg'
  · intro hcard
    by_contra hnot
    have h21 : p.strict g₂ g₁ := (p.strict_iff_not_rel).2 hnot
    have hss : Finset.univ.filter (fun g' ↦ p.rel g₁ g') ⊂
        Finset.univ.filter (fun g' ↦ p.rel g₂ g') := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨fun g' hg' ↦ ?_, fun heq ↦ ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg' ⊢
        exact p.trans h21.1 hg'
      · have hmem : g₂ ∈ Finset.univ.filter (fun g' ↦ p.rel g₂ g') := by
          simp [p.refl]
        rw [← heq] at hmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact hnot hmem
    exact (Finset.card_lt_card hss).not_ge hcard

end WeakPreference

/-! ### Explicit ordered weak-preference lists (preference-matrix rows) -/

/-- A row of the preference matrix for a weak total-ordering preference over `m` goods: a
permutation `order : Equiv.Perm (Fin m)` listing goods from most preferred (`order 0`) to least
preferred (`order (m - 1)`), together with strict-break flags `isStrictBreak k` recording whether
`order (k - 1) ≻ order k` for `k > 0`. -/
@[ext]
structure OrderedWeakPreference (m : ℕ) where
  /-- `order k` is the `k`-th good in weakly decreasing preference order (`g_{i,k+1}` in 1-based
  notation). -/
  order : Equiv.Perm (Fin m)
  /-- `isStrictBreak k = true` iff `k > 0` and `order (k - 1)` is strictly preferred to `order k`.
  -/
  isStrictBreak : Fin m → Bool
  /-- The first entry `k = 0` never starts with a preceding strict break. -/
  break_zero : ∀ h : 0 < m, isStrictBreak ⟨0, h⟩ = false

namespace OrderedWeakPreference

variable {m : ℕ}

/-- Indifference tier index of rank position `k : Fin m`, defined as the number of strict breaks
at positions `j ≤ k`. Smaller tier index means strictly more preferred. -/
def tier (o : OrderedWeakPreference m) (k : Fin m) : ℕ :=
  (Finset.univ.filter fun j : Fin m ↦ j ≤ k ∧ o.isStrictBreak j = true).card

theorem tier_zero (o : OrderedWeakPreference m) (hm : 0 < m) : o.tier ⟨0, hm⟩ = 0 := by
  unfold tier
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _ ⟨hj0, hbrk⟩
  have hj : j = ⟨0, hm⟩ := Fin.ext (Nat.eq_zero_of_le_zero hj0)
  rw [hj, o.break_zero hm] at hbrk
  exact Bool.false_ne_true hbrk

theorem tier_mono (o : OrderedWeakPreference m) {k₁ k₂ : Fin m} (h : k₁ ≤ k₂) :
    o.tier k₁ ≤ o.tier k₂ := by
  refine Finset.card_le_card fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact ⟨hj.1.trans h, hj.2⟩

theorem tier_succ (o : OrderedWeakPreference m) {k : ℕ} (hk : k + 1 < m) :
    o.tier ⟨k + 1, hk⟩ = o.tier ⟨k, by omega⟩ +
      if o.isStrictBreak ⟨k + 1, hk⟩ = true then 1 else 0 := by
  unfold tier
  set S : Finset (Fin m) :=
    Finset.univ.filter fun j : Fin m ↦ j ≤ ⟨k, by omega⟩ ∧ o.isStrictBreak j = true
  set S' : Finset (Fin m) :=
    Finset.univ.filter fun j : Fin m ↦ j ≤ ⟨k + 1, hk⟩ ∧ o.isStrictBreak j = true
  have hnotmem : (⟨k + 1, hk⟩ : Fin m) ∉ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val, not_and]
    intro hle
    omega
  by_cases hbrk : o.isStrictBreak ⟨k + 1, hk⟩ = true
  · have hEq : S' = insert ⟨k + 1, hk⟩ S := by
      ext j
      simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_iff_val_le_val, Fin.ext_iff]
      constructor
      · rintro ⟨hjle, hjbrk⟩
        rcases Nat.eq_or_lt_of_le hjle with hEq' | hlt
        · exact Or.inl hEq'
        · exact Or.inr ⟨by omega, hjbrk⟩
      · rintro (hEq' | ⟨hjle, hjbrk⟩)
        · have hj : j = ⟨k + 1, hk⟩ := Fin.ext hEq'
          exact ⟨by omega, hj ▸ hbrk⟩
        · exact ⟨by omega, hjbrk⟩
    rw [ite_eq_left hbrk, hEq, Finset.card_insert_of_notMem hnotmem]
  · have hEq : S' = S := by
      ext j
      simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]
      constructor
      · rintro ⟨hjle, hjbrk⟩
        rcases Nat.eq_or_lt_of_le hjle with hEq' | hlt
        · have hj : j = ⟨k + 1, hk⟩ := Fin.ext hEq'
          exact (hbrk (hj ▸ hjbrk)).elim
        · exact ⟨by omega, hjbrk⟩
      · rintro ⟨hjle, hjbrk⟩
        exact ⟨by omega, hjbrk⟩
    rw [ite_eq_right hbrk, hEq, add_zero]

theorem tier_lt_succ_iff (o : OrderedWeakPreference m) {k : ℕ} (hk : k + 1 < m) :
    o.tier ⟨k, by omega⟩ < o.tier ⟨k + 1, hk⟩ ↔ o.isStrictBreak ⟨k + 1, hk⟩ = true := by
  rw [o.tier_succ hk]
  by_cases h : o.isStrictBreak ⟨k + 1, hk⟩ = true <;> simp [h]

theorem tier_le_val (o : OrderedWeakPreference m) (k : Fin m) : o.tier k ≤ k.val := by
  rcases k with ⟨k, hk⟩
  induction k with
  | zero => simp [o.tier_zero hk]
  | succ k ih =>
    rw [o.tier_succ hk]
    have hih : o.tier ⟨k, by omega⟩ ≤ k := ih (by omega)
    dsimp only
    split_ifs <;> omega

/-- The weak total-ordering preference induced by `o`: `g₁ ≽ g₂` iff `g₁` has tier index at most
that of `g₂`. -/
def toWeakPreference (o : OrderedWeakPreference m) : WeakPreference m where
  rel g₁ g₂ := o.tier (o.order.symm g₁) ≤ o.tier (o.order.symm g₂)
  refl _ := le_rfl
  trans _ _ _ h12 h23 := le_trans h12 h23
  total _ _ := le_total _ _

@[simp]
theorem toWeakPreference_rel (o : OrderedWeakPreference m) (g₁ g₂ : Fin m) :
    o.toWeakPreference.rel g₁ g₂ ↔ o.tier (o.order.symm g₁) ≤ o.tier (o.order.symm g₂) := Iff.rfl

theorem toWeakPreference_rel_order (o : OrderedWeakPreference m) (k₁ k₂ : Fin m) :
    o.toWeakPreference.rel (o.order k₁) (o.order k₂) ↔ o.tier k₁ ≤ o.tier k₂ := by
  simp only [toWeakPreference_rel, Equiv.symm_apply_apply]

theorem toWeakPreference_strict_order (o : OrderedWeakPreference m) (k₁ k₂ : Fin m) :
    o.toWeakPreference.strict (o.order k₁) (o.order k₂) ↔ o.tier k₁ < o.tier k₂ := by
  simp only [WeakPreference.strict, toWeakPreference_rel_order, lt_iff_le_not_ge]

theorem toWeakPreference_strict_adj_iff (o : OrderedWeakPreference m) {k : ℕ} (hk : k + 1 < m) :
    o.toWeakPreference.strict (o.order ⟨k, by omega⟩) (o.order ⟨k + 1, hk⟩) ↔
      o.isStrictBreak ⟨k + 1, hk⟩ = true := by
  rw [o.toWeakPreference_strict_order, o.tier_lt_succ_iff hk]

/-- A position `k : Fin m` ends an indifference tier when it is either the last good (`k + 1 = m`)
or immediately followed by a strict break (`isStrictBreak (k + 1) = true`). -/
def IsTierEnd (o : OrderedWeakPreference m) (k : Fin m) : Prop :=
  ∀ hk : k.val + 1 < m, o.isStrictBreak ⟨k.val + 1, hk⟩ = true

theorem isTierEnd_iff (o : OrderedWeakPreference m) (k : Fin m) :
    o.IsTierEnd k ↔ ∀ hk : k.val + 1 < m, o.isStrictBreak ⟨k.val + 1, hk⟩ = true := Iff.rfl

theorem mem_upperContour_of_isTierEnd (o : OrderedWeakPreference m) {k : Fin m}
    (hk : o.IsTierEnd k) (g : Fin m) :
    g ∈ o.toWeakPreference.upperContour (o.order k) ↔ o.order.symm g ≤ k := by
  rw [WeakPreference.mem_upperContour, toWeakPreference_rel, Equiv.symm_apply_apply]
  constructor
  · intro htier
    by_contra hnot
    have hlt : k.val + 1 < m := by
      have hg : (o.order.symm g).val < m := (o.order.symm g).isLt
      have hgt : k.val < (o.order.symm g).val := not_le.1 hnot
      omega
    have hbrk : o.isStrictBreak ⟨k.val + 1, hlt⟩ = true := hk hlt
    have hstep : o.tier k < o.tier ⟨k.val + 1, hlt⟩ := (o.tier_lt_succ_iff hlt).2 hbrk
    have hmono : o.tier ⟨k.val + 1, hlt⟩ ≤ o.tier (o.order.symm g) :=
      o.tier_mono (show (⟨k.val + 1, hlt⟩ : Fin m) ≤ o.order.symm g from
        Fin.le_iff_val_le_val.2 (Nat.succ_le_of_lt (not_le.1 hnot)))
    omega
  · exact o.tier_mono

/-- Every good `g` shares its indifference tier with some tier-end position `k` (`o.IsTierEnd k`).
-/
theorem exists_tierEnd_same_tier (o : OrderedWeakPreference m) (k₀ : Fin m) :
    ∃ k : Fin m, k₀ ≤ k ∧ o.IsTierEnd k ∧ o.tier k = o.tier k₀ := by
  let S : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ o.tier k = o.tier k₀
  have hne : S.Nonempty := ⟨k₀, by simp [S]⟩
  let k := S.max' hne
  have hk_mem : k ∈ S := S.max'_mem hne
  have hk_tier : o.tier k = o.tier k₀ := (Finset.mem_filter.1 hk_mem).2
  refine ⟨k, S.le_max' k₀ (by simp [S]), fun hlt ↦ ?_, hk_tier⟩
  by_contra hbrk
  have hnext_tier : o.tier ⟨k.val + 1, hlt⟩ = o.tier k := by
    rw [o.tier_succ hlt, ite_eq_right hbrk, add_zero]
  have hnext_mem : (⟨k.val + 1, hlt⟩ : Fin m) ∈ S := by
    simp [S, hnext_tier, hk_tier]
  have hle : (⟨k.val + 1, hlt⟩ : Fin m) ≤ k := S.le_max' _ hnext_mem
  have : k.val + 1 ≤ k.val := Fin.le_iff_val_le_val.1 hle
  omega

/-- Strict ordered preference induced by a permutation `π : Equiv.Perm (Fin m)`. -/
def ofPerm (π : Equiv.Perm (Fin m)) : OrderedWeakPreference m where
  order := π
  isStrictBreak k := decide (0 < k.val)
  break_zero _ := rfl

theorem tier_ofPerm (π : Equiv.Perm (Fin m)) (k : Fin m) :
    (ofPerm π).tier k = k.val := by
  rcases k with ⟨k, hk⟩
  induction k with
  | zero => exact (ofPerm π).tier_zero hk
  | succ k ih =>
    rw [(ofPerm π).tier_succ hk, ih (by omega)]
    simp [ofPerm]

theorem toWeakPreference_ofPerm (π : Equiv.Perm (Fin m)) :
    (ofPerm π).toWeakPreference = WeakPreference.ofPerm π := by
  ext g₁ g₂
  rw [toWeakPreference_rel, tier_ofPerm, tier_ofPerm, WeakPreference.ofPerm_rel]
  exact (Fin.le_iff_val_le_val).symm

theorem isStrict_toWeakPreference_iff (o : OrderedWeakPreference m) :
    o.toWeakPreference.IsStrict ↔ ∀ k : Fin m, 0 < k.val → o.isStrictBreak k = true := by
  constructor
  · intro hstrict k hk
    have hprev : k.val - 1 + 1 = k.val := Nat.sub_add_cancel hk
    have hne : o.order ⟨k.val - 1, by omega⟩ ≠ o.order k := fun h ↦ by
      have h' := Fin.ext_iff.1 (o.order.injective h)
      dsimp only at h'
      omega
    have hnotindiff : ¬ o.toWeakPreference.indiff (o.order ⟨k.val - 1, by omega⟩) (o.order k) :=
      fun hi ↦ hne (hstrict _ _ hi)
    have hle : o.tier ⟨k.val - 1, by omega⟩ ≤ o.tier k :=
      o.tier_mono (Fin.le_iff_val_le_val.2 (by dsimp only; omega))
    have hlt : o.tier ⟨k.val - 1, by omega⟩ < o.tier k := by
      by_contra hge
      have heq : o.tier ⟨k.val - 1, by omega⟩ = o.tier k := le_antisymm hle (not_lt.1 hge)
      exact hnotindiff ⟨by simp [toWeakPreference, heq], by simp [toWeakPreference, heq]⟩
    have hlt' : o.tier ⟨k.val - 1, by omega⟩ < o.tier ⟨k.val - 1 + 1, by omega⟩ := by
      convert hlt using 2
      exact Fin.ext hprev
    have hbrk := (o.tier_lt_succ_iff (k := k.val - 1) (by omega)).1 hlt'
    convert hbrk using 2
    exact Fin.ext hprev.symm
  · intro hbrk g₁ g₂ ⟨h12, h21⟩
    have htier : ∀ k : Fin m, o.tier k = k.val := fun ⟨k, hk⟩ ↦ by
      induction k with
      | zero => exact o.tier_zero hk
      | succ k ih =>
        rw [o.tier_succ hk, ih (by omega), ite_eq_left (hbrk ⟨k + 1, hk⟩ (Nat.succ_pos k))]
    simp only [toWeakPreference_rel, htier] at h12 h21
    exact o.order.symm.injective (Fin.ext (le_antisymm h12 h21))

end OrderedWeakPreference

/-- Every weak total-ordering preference on `Fin m` is represented by some
`OrderedWeakPreference m`. -/
theorem WeakPreference.exists_ordered {m : ℕ} (p : WeakPreference m) :
    ∃ o : OrderedWeakPreference m, o.toWeakPreference = p := by
  classical
  let rank : Fin m → ℕ := fun g ↦ (Finset.univ.filter fun g' ↦ p.strict g' g).card
  have hrank_le : ∀ g₁ g₂, p.rel g₁ g₂ ↔ rank g₁ ≤ rank g₂ := by
    intro g₁ g₂
    constructor
    · intro h12
      refine Finset.card_le_card fun g' hg' ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg' ⊢
      exact p.strict_of_strict_of_rel hg' h12
    · intro hle
      by_contra hnot
      have h21 : p.strict g₂ g₁ := p.strict_iff_not_rel.2 hnot
      have hss : Finset.univ.filter (fun g' ↦ p.strict g' g₂) ⊂
          Finset.univ.filter (fun g' ↦ p.strict g' g₁) := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun g' hg' ↦ ?_, fun heq ↦ ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg' ⊢
          exact p.strict_trans hg' h21
        · have hmem : g₂ ∈ Finset.univ.filter (fun g' ↦ p.strict g' g₁) := by
            simp [h21]
          rw [← heq] at hmem
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          exact p.strict_irrefl g₂ hmem
      exact (Finset.card_lt_card hss).not_ge hle
  let π : Equiv.Perm (Fin m) := Tuple.sort rank
  have hmono : Monotone (rank ∘ π) := Tuple.monotone_sort rank
  let o : OrderedWeakPreference m :=
    { order := π
      isStrictBreak := fun k ↦
        if hk : 0 < k.val then decide (p.strict (π ⟨k.val - 1, by omega⟩) (π k)) else false
      break_zero := fun _ ↦ by simp }
  refine ⟨o, ?_⟩
  have htier_iff : ∀ k₁ k₂ : Fin m, o.tier k₁ ≤ o.tier k₂ ↔ rank (π k₁) ≤ rank (π k₂) := by
    intro k₁ k₂
    have hstep_eq : ∀ {a b : Fin m}, a ≤ b → (o.tier a = o.tier b ↔ rank (π a) = rank (π b)) := by
      intro ⟨a, ha⟩ ⟨b, hb⟩ hab
      have hab' : a ≤ b := Fin.le_iff_val_le_val.1 hab
      induction b with
      | zero =>
        have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab'
        subst ha0; simp
      | succ b ih =>
        rcases Nat.eq_or_lt_of_le hab' with rfl | hlt
        · simp
        · have ih' := ih (by omega) (Fin.le_iff_val_le_val.2 (by dsimp only; omega)) (by omega)
          have hle_ab : o.tier ⟨a, ha⟩ ≤ o.tier ⟨b, by omega⟩ :=
            o.tier_mono (Fin.le_iff_val_le_val.2 (by dsimp only; omega))
          have hle_r_ab : rank (π ⟨a, ha⟩) ≤ rank (π ⟨b, by omega⟩) :=
            hmono (Fin.le_iff_val_le_val.2 (by dsimp only; omega))
          have hle_r_bs : rank (π ⟨b, by omega⟩) ≤ rank (π ⟨b + 1, hb⟩) :=
            hmono (Fin.le_iff_val_le_val.2 (by dsimp only; omega))
          have hbrk_iff : o.isStrictBreak ⟨b + 1, hb⟩ = true ↔
              rank (π ⟨b, by omega⟩) < rank (π ⟨b + 1, hb⟩) := by
            simp only [o, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, decide_eq_true_eq,
              WeakPreference.strict_iff_not_rel, hrank_le, not_le]
          rw [o.tier_succ hb]
          constructor
          · intro hEq
            have h1 : o.tier ⟨a, ha⟩ = o.tier ⟨b, by omega⟩ := by split_ifs at hEq <;> omega
            have h2 : o.isStrictBreak ⟨b + 1, hb⟩ ≠ true := by
              intro hbt; rw [ite_eq_left hbt] at hEq; omega
            have h3 : ¬ rank (π ⟨b, by omega⟩) < rank (π ⟨b + 1, hb⟩) := mt hbrk_iff.2 h2
            have h4 := ih'.1 h1
            omega
          · intro hEq
            have h1 : rank (π ⟨a, ha⟩) = rank (π ⟨b, by omega⟩) := by omega
            have h2 : ¬ rank (π ⟨b, by omega⟩) < rank (π ⟨b + 1, hb⟩) := by omega
            have h3 : o.isStrictBreak ⟨b + 1, hb⟩ ≠ true := mt hbrk_iff.1 h2
            rw [ite_eq_right h3, add_zero, ih'.2 h1]
    rcases le_total k₁ k₂ with h12 | h21
    · have ht := o.tier_mono h12
      have hr : rank (π k₁) ≤ rank (π k₂) := hmono h12
      exact iff_of_true ht hr
    · have ht := o.tier_mono h21
      have hr : rank (π k₂) ≤ rank (π k₁) := hmono h21
      have heq := hstep_eq h21
      omega
  ext g₁ g₂
  rw [OrderedWeakPreference.toWeakPreference_rel, htier_iff, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, hrank_le]

/-! ### Definition 1 (SD), Definition 2 (SD-EF), and Definition 3 (SD-EF1) -/

/-- **Definition 1** (`main.tex:168-173`, Stochastic Dominance Relation): bundle `X` stochastically
dominates bundle `Y` under weak preference `p` (`X ≽^{SD} Y`) iff for every good `g`, the upper
contour `{g' | g' ≽ g}` contains at least as many goods from `X` as from `Y`. -/
def SDDominates {m : ℕ} (p : WeakPreference m) (X Y : Finset (Fin m)) : Prop :=
  ∀ g : Fin m, (p.upperContour g ∩ Y).card ≤ (p.upperContour g ∩ X).card

theorem sdDominates_iff {m : ℕ} (p : WeakPreference m) (X Y : Finset (Fin m)) :
    SDDominates p X Y ↔ ∀ g : Fin m, (p.upperContour g ∩ Y).card ≤ (p.upperContour g ∩ X).card :=
  Iff.rfl

theorem SDDominates.card_le {m : ℕ} {p : WeakPreference m} {X Y : Finset (Fin m)}
    (h : SDDominates p X Y) (g : Fin m) :
    (p.upperContour g ∩ Y).card ≤ (p.upperContour g ∩ X).card :=
  h g

namespace SDDominates

variable {m : ℕ} {p : WeakPreference m}

theorem refl (X : Finset (Fin m)) : SDDominates p X X :=
  fun _ ↦ le_rfl

theorem trans {X Y Z : Finset (Fin m)} (hXY : SDDominates p X Y) (hYZ : SDDominates p Y Z) :
    SDDominates p X Z :=
  fun g ↦ (hYZ g).trans (hXY g)

theorem empty_right (X : Finset (Fin m)) : SDDominates p X ∅ := by
  intro g
  simp

theorem mono_left {X X' Y : Finset (Fin m)} (hXX' : X ⊆ X') (h : SDDominates p X Y) :
    SDDominates p X' Y := fun g ↦
  (h g).trans (Finset.card_le_card (Finset.inter_subset_inter_left hXX'))

theorem mono_right {X Y Y' : Finset (Fin m)} (hY'Y : Y' ⊆ Y) (h : SDDominates p X Y) :
    SDDominates p X Y' := fun g ↦
  (Finset.card_le_card (Finset.inter_subset_inter_left hY'Y)).trans (h g)

end SDDominates

/-- Stochastic dominance over a strict preference `WeakPreference.ofPerm π` coincides with
`Cslib.GameTheory.RandomAssignment.SDDominates` on `{0, 1}` bundle indicator vectors. -/
theorem sdDominates_ofPerm_iff_randomAssignment {m : ℕ} (π : Equiv.Perm (Fin m))
    (X Y : Finset (Fin m)) :
    SDDominates (WeakPreference.ofPerm π) X Y ↔
      Cslib.GameTheory.RandomAssignment.SDDominates π
        (fun g ↦ if g ∈ X then (1 : ℝ) else 0)
        (fun g ↦ if g ∈ Y then (1 : ℝ) else 0) := by
  have hsum : ∀ (S : Finset (Fin m)) (k : Fin m),
      Cslib.GameTheory.RandomAssignment.upperContourSum π
        (fun g ↦ if g ∈ S then (1 : ℝ) else 0) k =
        (((WeakPreference.ofPerm π).upperContour (π k) ∩ S).card : ℝ) := by
    intro S k
    rw [Cslib.GameTheory.RandomAssignment.upperContourSum_eq_sum_filter, Finset.sum_ite,
      Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext g
    simp [WeakPreference.mem_upperContour, WeakPreference.ofPerm, and_comm]
  constructor
  · intro h k
    rw [hsum X k, hsum Y k]
    exact_mod_cast h (π k)
  · intro h g
    have hk := h (π.symm g)
    rw [hsum X (π.symm g), hsum Y (π.symm g), Equiv.apply_symm_apply] at hk
    exact_mod_cast hk

/-- Additive-valuation characterization of stochastic dominance (`main.tex:175`): `X ≽_p^{SD} Y`
holds iff `∑ g ∈ X, v g ≥ ∑ g ∈ Y, v g` for every nonnegative additive valuation `v : Fin m → ℝ`
monotonically consistent with `p` (`g₁ ≽ g₂ → v g₁ ≥ v g₂`). -/
theorem sdDominates_iff_forall_nonneg_additive {m : ℕ} (p : WeakPreference m)
    (X Y : Finset (Fin m)) :
    SDDominates p X Y ↔
      ∀ v : Fin m → ℝ, (∀ g, 0 ≤ v g) → (∀ g₁ g₂, p.rel g₁ g₂ → v g₂ ≤ v g₁) →
        ∑ g ∈ Y, v g ≤ ∑ g ∈ X, v g := by
  constructor
  · intro hSD v hv_nonneg hv_mono
    obtain ⟨o, rfl⟩ := p.exists_ordered
    let prefixCard (S : Finset (Fin m)) (t : ℕ) : ℝ :=
      ((Finset.univ.filter fun j : Fin m ↦ j.val < t ∧ o.order j ∈ S).card : ℝ)
    have hprefix_zero (S : Finset (Fin m)) : prefixCard S 0 = 0 := by
      simp [prefixCard]
    have hprefix_step (S : Finset (Fin m)) {k : ℕ} (hk : k < m) :
        prefixCard S (k + 1) - prefixCard S k =
          if o.order ⟨k, hk⟩ ∈ S then (1 : ℝ) else 0 := by
      classical
      unfold prefixCard
      set A := Finset.univ.filter fun j : Fin m ↦ j.val < k ∧ o.order j ∈ S
      set B := Finset.univ.filter fun j : Fin m ↦ j.val < k + 1 ∧ o.order j ∈ S
      have hnotA : (⟨k, hk⟩ : Fin m) ∉ A := by simp [A]
      by_cases hmem : o.order ⟨k, hk⟩ ∈ S
      · have hBA : B = insert ⟨k, hk⟩ A := by
          ext j
          simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]
          constructor
          · rintro ⟨hjk, hjS⟩
            rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 hjk) with hEq | hlt
            · exact Or.inl hEq
            · exact Or.inr ⟨hlt, hjS⟩
          · rintro (hEq | ⟨hlt, hjS⟩)
            · have hj : j = ⟨k, hk⟩ := Fin.ext hEq
              exact ⟨by omega, hj ▸ hmem⟩
            · exact ⟨by omega, hjS⟩
        rw [ite_eq_left hmem, hBA, Finset.card_insert_of_notMem hnotA, Nat.cast_add, Nat.cast_one]
        ring
      · have hBA : B = A := by
          ext j
          simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hjk, hjS⟩
            rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 hjk) with hEq | hlt
            · have hj : j = ⟨k, hk⟩ := Fin.ext hEq
              exact (hmem (hj ▸ hjS)).elim
            · exact ⟨hlt, hjS⟩
          · rintro ⟨hlt, hjS⟩
            exact ⟨by omega, hjS⟩
        rw [ite_eq_right hmem, hBA, sub_self]
    have hsum_eq (S : Finset (Fin m)) :
        ∑ g ∈ S, v g =
          ∑ k : Fin m, (prefixCard S (k.val + 1) - prefixCard S k.val) * v (o.order k) := by
      have h1 : ∑ g ∈ S, v g = ∑ g : Fin m, if g ∈ S then v g else 0 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [h1, ← Equiv.sum_comp o.order]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hprefix_step S k.isLt]
      split_ifs <;> simp
    have hcard_of_tierEnd : ∀ {k : Fin m}, o.IsTierEnd k → ∀ S : Finset (Fin m),
        prefixCard S (k.val + 1) =
          ((o.toWeakPreference.upperContour (o.order k) ∩ S).card : ℝ) := by
      intro k hte S
      unfold prefixCard
      congr 1
      refine Finset.card_bij (fun j _ ↦ o.order j) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine Finset.mem_inter.2 ⟨(o.mem_upperContour_of_isTierEnd hte _).2 ?_, hj.2⟩
        rw [Equiv.symm_apply_apply]
        exact Fin.le_iff_val_le_val.2 (Nat.lt_succ_iff.1 hj.1)
      · intro j₁ _ j₂ _ hEq
        exact o.order.injective hEq
      · intro g hg
        rcases Finset.mem_inter.1 hg with ⟨hgU, hgS⟩
        have hle := (o.mem_upperContour_of_isTierEnd hte g).1 hgU
        refine ⟨o.order.symm g, ?_, Equiv.apply_symm_apply _ _⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
        exact ⟨Nat.lt_succ_of_le (Fin.le_iff_val_le_val.1 hle), hgS⟩
    have hdiff_nonneg : ∀ k : Fin m,
        0 ≤ (prefixCard X (k.val + 1) - prefixCard Y (k.val + 1)) *
          (v (o.order k) - if hk : k.val + 1 < m then v (o.order ⟨k.val + 1, hk⟩) else 0) := by
      intro k
      by_cases hlt : k.val + 1 < m
      · rw [dite_eq_left hlt]
        have hstep_ge : v (o.order ⟨k.val + 1, hlt⟩) ≤ v (o.order k) :=
          hv_mono _ _ (by
            rw [OrderedWeakPreference.toWeakPreference_rel_order]
            exact o.tier_mono (Fin.le_iff_val_le_val.2 (Nat.le_succ k.val)))
        by_cases hbrk : o.isStrictBreak ⟨k.val + 1, hlt⟩ = true
        · have hte : o.IsTierEnd k := fun _ ↦ hbrk
          rw [hcard_of_tierEnd hte X, hcard_of_tierEnd hte Y]
          refine mul_nonneg (sub_nonneg.2 ?_) (sub_nonneg.2 hstep_ge)
          exact_mod_cast hSD (o.order k)
        · have htier_eq : o.tier ⟨k.val + 1, hlt⟩ = o.tier k := by
            rw [o.tier_succ hlt, ite_eq_right hbrk, add_zero]
          have hv_le : v (o.order k) ≤ v (o.order ⟨k.val + 1, hlt⟩) :=
            hv_mono _ _ (by
              rw [OrderedWeakPreference.toWeakPreference_rel_order, htier_eq])
          have hv_eq : v (o.order k) = v (o.order ⟨k.val + 1, hlt⟩) :=
            le_antisymm hv_le hstep_ge
          rw [hv_eq, sub_self, mul_zero]
      · rw [dite_eq_right hlt, sub_zero]
        have hte : o.IsTierEnd k := fun h ↦ (hlt h).elim
        rw [hcard_of_tierEnd hte X, hcard_of_tierEnd hte Y]
        refine mul_nonneg (sub_nonneg.2 ?_) (hv_nonneg _)
        exact_mod_cast hSD (o.order k)
    let d : ℕ → ℝ := fun t ↦ prefixCard X t - prefixCard Y t
    have habel : ∀ N (hN : N ≤ m),
        ∑ k : Fin N, (d (k.val + 1) - d k.val) * v (o.order ⟨k.val, by omega⟩) =
          (∑ k : Fin N, d (k.val + 1) *
            (v (o.order ⟨k.val, by omega⟩) -
              if hk : k.val + 1 < N then v (o.order ⟨k.val + 1, by omega⟩) else 0)) := by
      intro N
      induction N with
      | zero => intro _; simp
      | succ N ih =>
        intro hN
        have hih := ih (by omega)
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        have hterm_prev :
            ∑ k : Fin N, d (k.val + 1) *
              (v (o.order ⟨k.val, by omega⟩) -
                if hk : k.val + 1 < N + 1 then v (o.order ⟨k.val + 1, by omega⟩) else 0) =
            (∑ k : Fin N, d (k.val + 1) *
              (v (o.order ⟨k.val, by omega⟩) -
                if hk : k.val + 1 < N then v (o.order ⟨k.val + 1, by omega⟩) else 0)) -
            d N * v (o.order ⟨N, hN⟩) := by
          cases N with
          | zero =>
            simp [d, hprefix_zero]
          | succ N' =>
            rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last]
            have hcongr :
                ∑ x : Fin N', d (x.val + 1) *
                  (v (o.order ⟨x.val, by omega⟩) -
                    if hk : x.val + 1 < N' + 1 + 1 then v (o.order ⟨x.val + 1, by omega⟩) else 0) =
                ∑ x : Fin N', d (x.val + 1) *
                  (v (o.order ⟨x.val, by omega⟩) -
                    if hk : x.val + 1 < N' + 1 then v (o.order ⟨x.val + 1, by omega⟩) else 0) := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              have hx1 : x.val + 1 < N' + 1 := by omega
              have hx2 : x.val + 1 < N' + 1 + 1 := by omega
              simp [hx1, hx2]
            rw [hcongr]
            simp only [lt_add_iff_pos_right, zero_lt_one, ↓reduceDIte, lt_self_iff_false, sub_zero]
            ring
        rw [hterm_prev, ← hih]
        simp only [lt_self_iff_false, ↓reduceDIte, sub_zero]
        ring
    have htotal : 0 ≤ ∑ g ∈ X, v g - ∑ g ∈ Y, v g := by
      rw [hsum_eq X, hsum_eq Y, ← Finset.sum_sub_distrib]
      have hlhs :
          ∑ k : Fin m, ((prefixCard X (k.val + 1) - prefixCard X k.val) * v (o.order k) -
              (prefixCard Y (k.val + 1) - prefixCard Y k.val) * v (o.order k)) =
          ∑ k : Fin m, (d (k.val + 1) - d k.val) * v (o.order k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [d]
        ring
      rw [hlhs, habel m le_rfl]
      exact Finset.sum_nonneg fun k _ ↦ hdiff_nonneg k
    linarith
  · intro hall g
    classical
    let v : Fin m → ℝ := fun g' ↦ if p.rel g' g then 1 else 0
    have hv_nonneg : ∀ g', 0 ≤ v g' := fun g' ↦ by simp only [v]; split_ifs <;> norm_num
    have hv_mono : ∀ g₁ g₂, p.rel g₁ g₂ → v g₂ ≤ v g₁ := by
      intro g₁ g₂ h12
      simp only [v]
      by_cases h2 : p.rel g₂ g
      · rw [ite_eq_left h2, ite_eq_left (p.trans h12 h2)]
      · rw [ite_eq_right h2]; split_ifs <;> norm_num
    have hsum : ∀ S : Finset (Fin m), ∑ g' ∈ S, v g' = ((p.upperContour g ∩ S).card : ℝ) := by
      intro S
      simp only [v, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_one]
      congr 2
      ext g'
      simp [WeakPreference.mem_upperContour, and_comm]
    have h := hall v hv_nonneg hv_mono
    rw [hsum X, hsum Y] at h
    exact_mod_cast h

/-- **Definition 2** (`main.tex:177-179`, Stochastic Dominance Envy-Freeness, SD-EF):
an allocation `A` is SD-EF iff `A_i ≽_i^{SD} A_j` for all agents `i, j`. -/
def IsSDEF {n m : ℕ} (p : Fin n → WeakPreference m) (A : BundleAllocation n m) : Prop :=
  ∀ i j : Fin n, SDDominates (p i) (A.bundle i) (A.bundle j)

theorem isSDEF_iff {n m : ℕ} (p : Fin n → WeakPreference m) (A : BundleAllocation n m) :
    IsSDEF p A ↔ ∀ i j : Fin n, SDDominates (p i) (A.bundle i) (A.bundle j) :=
  Iff.rfl

/-- **Definition 3** (`main.tex:183-185`, Stochastic Dominance Envy-Freeness Up to One Good,
SD-EF1) with the standard empty-bundle guard: for all agents `i, j`, either `A_j = ∅` or there
exists `g ∈ A_j` such that `A_i ≽_i^{SD} A_j \ {g}`. -/
def IsSDEF1 {n m : ℕ} (p : Fin n → WeakPreference m) (A : BundleAllocation n m) : Prop :=
  ∀ i j : Fin n,
    A.bundle j = ∅ ∨ ∃ g ∈ A.bundle j, SDDominates (p i) (A.bundle i) (A.bundle j \ {g})

theorem isSDEF1_iff {n m : ℕ} (p : Fin n → WeakPreference m) (A : BundleAllocation n m) :
    IsSDEF1 p A ↔
      ∀ i j : Fin n,
        A.bundle j = ∅ ∨ ∃ g ∈ A.bundle j, SDDominates (p i) (A.bundle i) (A.bundle j \ {g}) :=
  Iff.rfl

/-- Literal wording of Definition 3 (`main.tex:184`) without the `A_j = ∅` clause. -/
def IsSDEF1Literal {n m : ℕ} (p : Fin n → WeakPreference m) (A : BundleAllocation n m) : Prop :=
  ∀ i j : Fin n, ∃ g ∈ A.bundle j, SDDominates (p i) (A.bundle i) (A.bundle j \ {g})

theorem isSDEF1Literal_iff {n m : ℕ} (p : Fin n → WeakPreference m) (A : BundleAllocation n m) :
    IsSDEF1Literal p A ↔
      ∀ i j : Fin n, ∃ g ∈ A.bundle j, SDDominates (p i) (A.bundle i) (A.bundle j \ {g}) :=
  Iff.rfl

/-- Equivalent form of `IsSDEF1` matching `Cslib.GameTheory.FairDivision.Indivisible`'s `IsEF1`:
either `A_i ≽_i^{SD} A_j`, or removing some single good `g ∈ A_j` achieves stochastic dominance. -/
theorem isSDEF1_iff_sdDominates_or_exists {n m : ℕ} (p : Fin n → WeakPreference m)
    (A : BundleAllocation n m) :
    IsSDEF1 p A ↔
      ∀ i j : Fin n, SDDominates (p i) (A.bundle i) (A.bundle j) ∨
        ∃ g ∈ A.bundle j, SDDominates (p i) (A.bundle i) (A.bundle j \ {g}) := by
  refine ⟨fun h i j ↦ ?_, fun h i j ↦ ?_⟩
  · rcases h i j with hemp | hex
    · exact Or.inl (hemp ▸ SDDominates.empty_right _)
    · exact Or.inr hex
  · rcases (A.bundle j).eq_empty_or_nonempty with hemp | ⟨g, hg⟩
    · exact Or.inl hemp
    · rcases h i j with hdom | hex
      · exact Or.inr ⟨g, hg, hdom.mono_right Finset.sdiff_subset⟩
      · exact Or.inr hex

/-- Every SD-EF allocation is SD-EF1. -/
theorem IsSDEF.isSDEF1 {n m : ℕ} {p : Fin n → WeakPreference m} {A : BundleAllocation n m}
    (h : IsSDEF p A) : IsSDEF1 p A :=
  (isSDEF1_iff_sdDominates_or_exists p A).2 fun i j ↦ Or.inl (h i j)

/-- When every agent receives a nonempty bundle, `IsSDEF1` and `IsSDEF1Literal` coincide. -/
theorem isSDEF1_iff_isSDEF1Literal {n m : ℕ} {p : Fin n → WeakPreference m}
    {A : BundleAllocation n m} (hne : ∀ j : Fin n, (A.bundle j).Nonempty) :
    IsSDEF1 p A ↔ IsSDEF1Literal p A := by
  refine ⟨fun h i j ↦ ?_, fun h i j ↦ Or.inr (h i j)⟩
  rcases h i j with hemp | hex
  · exact ((hne j).ne_empty hemp).elim
  · exact hex

/-- Counterexample showing the literal wording of Definition 3 (`main.tex:184`, without an
empty-bundle guard) rejects the paper's own motivating single-item two-agent allocation
(`main.tex:135`), which is SD-EF1 under the standard definition. -/
theorem isSDEF1_literal_empty_bundle_counterexample :
    ∃ (p : Fin 2 → WeakPreference 1) (A : BundleAllocation 2 1),
      (∀ i, (p i).IsStrict) ∧ A.IsComplete ∧ IsSDEF1 p A ∧ ¬ IsSDEF1Literal p A := by
  let p : Fin 2 → WeakPreference 1 := fun _ ↦ WeakPreference.ofPerm (Equiv.refl (Fin 1))
  let A : BundleAllocation 2 1 := BundleAllocation.ofAssignment (fun _ ↦ (0 : Fin 2))
  refine ⟨p, A, fun _ ↦ WeakPreference.isStrict_ofPerm _,
    BundleAllocation.isComplete_ofAssignment _, ?_, ?_⟩
  · intro i j
    fin_cases j
    · refine Or.inr ⟨0, by simp [A], ?_⟩
      change SDDominates (p i) (A.bundle i) (A.bundle 0 \ {0})
      have hsdiff : A.bundle 0 \ {(0 : Fin 1)} = ∅ := by
        ext g; fin_cases g; simp [A]
      rw [hsdiff]
      exact SDDominates.empty_right _
    · left
      ext g; fin_cases g; simp [A]
  · intro hlit
    obtain ⟨g, hg, _⟩ := hlit 0 1
    simp [A] at hg

/-! ### Complete fair-division verification instances -/

/-- A complete fair-division verification instance `I = (N, O, (≽_1, ..., ≽_n), A)` equipped with
explicit ordered weak-preference rows. -/
@[ext]
structure VerificationInstance where
  /-- Number of agents `n`. -/
  n : ℕ
  /-- Number of indivisible goods `m`. -/
  m : ℕ
  /-- Ordered weak-preference list for each agent `i : Fin n`. -/
  prefs : Fin n → OrderedWeakPreference m
  /-- Pairwise-disjoint bundle allocation of the `m` goods among `n` agents. -/
  alloc : BundleAllocation n m
  /-- Completeness: every good is allocated to some agent (`⋃ A_i = O`). -/
  complete : alloc.IsComplete

namespace VerificationInstance

/-- Weak total-ordering preferences induced by the instance's preference matrix. -/
def weakPrefs (I : VerificationInstance) (i : Fin I.n) : WeakPreference I.m :=
  (I.prefs i).toWeakPreference

theorem weakPrefs_eq (I : VerificationInstance) (i : Fin I.n) :
    I.weakPrefs i = (I.prefs i).toWeakPreference := by rfl

/-- The unique agent assigned good `g` in a complete allocation. -/
def owner (I : VerificationInstance) (g : Fin I.m) : Fin I.n :=
  (Finset.univ.filter fun i : Fin I.n ↦ g ∈ I.alloc.bundle i).min' <| by
    obtain ⟨i, hi⟩ := I.complete g
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩

theorem mem_bundle_owner (I : VerificationInstance) (g : Fin I.m) :
    g ∈ I.alloc.bundle (I.owner g) :=
  (Finset.mem_filter.1 ((Finset.univ.filter fun i : Fin I.n ↦
    g ∈ I.alloc.bundle i).min'_mem _)).2

theorem mem_bundle_iff_owner_eq (I : VerificationInstance) (i : Fin I.n) (g : Fin I.m) :
    g ∈ I.alloc.bundle i ↔ I.owner g = i :=
  ⟨fun h ↦ I.alloc.eq_of_mem_bundle (I.mem_bundle_owner g) h,
    fun h ↦ h ▸ I.mem_bundle_owner g⟩

/-- SD-EF predicate for a `VerificationInstance`. -/
def IsSDEF (I : VerificationInstance) : Prop :=
  Papers.arxiv_2606_16816.IsSDEF I.weakPrefs I.alloc

theorem isSDEF_iff (I : VerificationInstance) :
    I.IsSDEF ↔ Papers.arxiv_2606_16816.IsSDEF I.weakPrefs I.alloc := Iff.rfl

/-- SD-EF1 predicate for a `VerificationInstance`. -/
def IsSDEF1 (I : VerificationInstance) : Prop :=
  Papers.arxiv_2606_16816.IsSDEF1 I.weakPrefs I.alloc

theorem isSDEF1_iff (I : VerificationInstance) :
    I.IsSDEF1 ↔ Papers.arxiv_2606_16816.IsSDEF1 I.weakPrefs I.alloc := Iff.rfl

/-- Input-size measure `n * m + n + m`, matching `Θ(nm)` for `n, m ≥ 1` and remaining faithful
when `n = 0` or `m = 0`. -/
def inputSize (I : VerificationInstance) : ℕ :=
  I.n * I.m + I.n + I.m

theorem inputSize_eq (I : VerificationInstance) :
    I.inputSize = I.n * I.m + I.n + I.m := by rfl

end VerificationInstance

/-- A `VerificationInstance` with at least one agent (`0 < n`) and at least one good (`0 < m`),
where the preference matrix has positive size `n * m`. -/
@[ext]
structure NonemptyInstance extends VerificationInstance where
  /-- At least one agent. -/
  hn : 0 < n
  /-- At least one good. -/
  hm : 0 < m

end Papers.arxiv_2606_16816

end
