/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yair Lavi, "The Maximum of
   $\mathrm{per}(I-A)$ in Odd Order", arXiv:2608.08933 (v1),
   https://arxiv.org/abs/2608.08933. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08933.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# `(3, 2, ..., 2)`-Permutation Maps, Three-to-One Fiber, and Orientation Sums

This module develops the explicit triple-and-matching parametrization of `threeTwoPermMaps α`
(`\mathcal Q_3`) and proves Equations `(4.2)` and `(4.3)` of Section 4 of Yair Lavi, "The Maximum
of $\mathrm{per}(I-A)$ in Odd Order" (`arXiv:2608.08933v1`).

## Main declarations

* `threeTwoMap`, `threeTwoMap_apply_first`, `threeTwoMap_apply_second`, `threeTwoMap_apply_third`,
  `threeTwoMap_apply_outside`: map sending `v ↦ u ↦ w ↦ v` on a triple and acting by an outside
  perfect matching `ν` on `{v, u, w}ᶜ`.
* `threeTwoMap_mem_threeTwoPermMaps`, `prodMass_threeTwoMap`, `struct_of_mem_threeTwoPermMaps`,
  `card_fiber_threeTwoMap`: membership in `threeTwoPermMaps α`, product-mass factorization,
  structural characterization, and the exact `3`-to-`1` cyclic opening multiplicity.
* `three_mul_threeCycleMass_eq_sum_triple`: `3 * Q_3(A)` as a sum over `distinctTriples α`.
* `distinctTriplesIn`, `triangleOrientWeight`, `triangleOrientWeight_triple`,
  `threeCycleMass_eq_sum_powersetCard`: Equation `(4.2)`.
* `totalEvenCycleMass_add_threeCycleMass_eq_sum`,
  `threeCycleMass_le_one_sub_totalEvenCycleMass`: Equation `(4.3)`.

## Source correspondence

Corresponds to `kim-roush-odd-order-maximum.tex`
(`arXiv:2608.08933v1`), Section 4:
* Equation `(4.2)`: `triangleOrientWeight`, `triangleOrientWeight_triple`,
  `threeCycleMass_eq_sum_powersetCard`.
* Equation `(4.3)`: `totalEvenCycleMass_add_threeCycleMass_eq_sum`,
  `threeCycleMass_le_one_sub_totalEvenCycleMass`.
-/

public section

namespace Papers.arxiv_2608_08933

open Matrix

/-! ### 1. Explicit `(3, 2, ..., 2)`-permutation maps and 3-to-1 fiber -/

section ThreeTwoMap

/-- Map sending `v ↦ u ↦ w ↦ v` on `{v, u, w}` and acting by an outside perfect matching `ν` on
`α \ {v, u, w}`. -/
def threeTwoMap {α : Type*} [DecidableEq α] (v u w : α)
    (ν : TauCeti.PerfectMatching {x : α // x ∉ ({v, u, w} : Finset α)}) (x : α) : α :=
  if x = v then u
  else if x = u then w
  else if x = w then v
  else if hx : x ∉ ({v, u, w} : Finset α) then (ν.val ⟨x, hx⟩).1
  else x

/-- `threeTwoMap` sends `v` to `u`. -/
@[simp]
theorem threeTwoMap_apply_first {α : Type*} [DecidableEq α] (v u w : α)
    (ν : TauCeti.PerfectMatching {x : α // x ∉ ({v, u, w} : Finset α)}) :
    threeTwoMap v u w ν v = u := by
  simp [threeTwoMap]

/-- `threeTwoMap` sends `u` to `w` when `v ≠ u`. -/
@[simp]
theorem threeTwoMap_apply_second {α : Type*} [DecidableEq α] {v u w : α} (hvu : v ≠ u)
    (ν : TauCeti.PerfectMatching {x : α // x ∉ ({v, u, w} : Finset α)}) :
    threeTwoMap v u w ν u = w := by
  simp [threeTwoMap, hvu.symm]

/-- `threeTwoMap` sends `w` to `v` when `v ≠ w` and `u ≠ w`. -/
@[simp]
theorem threeTwoMap_apply_third {α : Type*} [DecidableEq α] {v u w : α} (hvw : v ≠ w)
    (huw : u ≠ w) (ν : TauCeti.PerfectMatching {x : α // x ∉ ({v, u, w} : Finset α)}) :
    threeTwoMap v u w ν w = v := by
  simp [threeTwoMap, hvw.symm, huw.symm]

/-- Outside `{v, u, w}`, `threeTwoMap` acts by `ν`. -/
@[simp]
theorem threeTwoMap_apply_outside {α : Type*} [DecidableEq α] (v u w : α)
    (ν : TauCeti.PerfectMatching {x : α // x ∉ ({v, u, w} : Finset α)})
    {x : α} (hx : x ∉ ({v, u, w} : Finset α)) :
    threeTwoMap v u w ν x = (ν.val ⟨x, hx⟩).1 := by
  have hxv : x ≠ v := fun h ↦ hx (by simp [h])
  have hxu : x ≠ u := fun h ↦ hx (by simp [h])
  have hxw : x ≠ w := fun h ↦ hx (by simp [h])
  simp [threeTwoMap, hxv, hxu, hxw, hx]

private theorem perfectMatching_cycleType {β : Type*} [Fintype β] [DecidableEq β]
    {m : ℕ} (hcard : Fintype.card β = 2 * m) (ν : TauCeti.PerfectMatching β) :
    ν.val.cycleType = Multiset.replicate m 2 := by
  have hsupp : ν.val.support = Finset.univ := by
    ext x
    simp [Equiv.Perm.mem_support, ν.apply_ne x]
  have hsum : ν.val.cycleType.sum = 2 * m := by
    rw [Equiv.Perm.sum_cycleType, hsupp, Finset.card_univ, hcard]
  have hall2 : ∀ r ∈ ν.val.cycleType, r = 2 := by
    intro r hr
    obtain ⟨c, τ, hmul, hdisj, hc, hrcard⟩ := Equiv.Perm.mem_cycleType_iff.mp hr
    have h2le : 2 ≤ r := hrcard ▸ hc.two_le_card_support
    have hc_sq : c ^ 2 = 1 := by
      ext y
      change c (c y) = y
      by_cases hy : y ∈ c.support
      · have h1 : ν.val y = c y := by
          rw [hmul, Equiv.Perm.mul_apply, (hdisj y).resolve_left (Equiv.Perm.mem_support.mp hy)]
        have hcy : c y ∈ c.support := Equiv.Perm.apply_mem_support.mpr hy
        have h2 : ν.val (c y) = c (c y) := by
          rw [hmul, Equiv.Perm.mul_apply,
            (hdisj (c y)).resolve_left (Equiv.Perm.mem_support.mp hcy)]
        rw [← h2, ← h1, ν.apply_apply y]
      · have hfix := Equiv.Perm.notMem_support.mp hy
        rw [hfix, hfix]
    have hdvd : r ∣ 2 := by
      rw [← hrcard, ← hc.orderOf, orderOf_dvd_iff_pow_eq_one]
      exact hc_sq
    have hle2 : r ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hrep : ν.val.cycleType = Multiset.replicate ν.val.cycleType.card 2 :=
    Multiset.eq_replicate_of_mem hall2
  have hsum' := congrArg Multiset.sum hrep
  rw [Multiset.sum_replicate, smul_eq_mul, mul_comm, hsum] at hsum'
  have hlen : ν.val.cycleType.card = m := by omega
  rwa [hlen] at hrep

/-- On a type of odd cardinality `2 * k + 1`, `threeTwoMap p.1 p.2.1 p.2.2 ν` belongs to
`threeTwoPermMaps α` whenever `p ∈ distinctTriples α`. -/
theorem threeTwoMap_mem_threeTwoPermMaps {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hcard : Fintype.card α = 2 * k + 1) {p : α × α × α} (hp : p ∈ distinctTriples α)
    (ν : TauCeti.PerfectMatching {x : α // x ∉ ({p.1, p.2.1, p.2.2} : Finset α)}) :
    threeTwoMap p.1 p.2.1 p.2.2 ν ∈ threeTwoPermMaps α := by
  rcases p with ⟨v, u, w⟩
  rw [mem_distinctTriples_iff] at hp
  rcases hp with ⟨hvu, hvw, huw⟩
  change threeTwoMap v u w ν ∈ threeTwoPermMaps α
  let S : Finset α := {v, u, w}
  have hScard : S.card = 3 := by
    have hv : v ∉ ({u, w} : Finset α) := by simp [hvu, hvw]
    have hu : u ∉ ({w} : Finset α) := by simp [huw]
    simp [S, hv, hu]
  have hk1 : 1 ≤ k := by
    have h3le : 3 ≤ Fintype.card α := by
      rw [← Finset.card_univ, ← hScard]
      exact Finset.card_le_card (Finset.subset_univ S)
    omega
  let c₃ : Equiv.Perm α := Equiv.swap v w * Equiv.swap v u
  let τ : Equiv.Perm α := Equiv.Perm.ofSubtype ν.val
  have hdisj : Equiv.Perm.Disjoint c₃ τ := by
    intro x
    by_cases hx : x ∈ S
    · right
      have hnot : ¬x ∉ ({v, u, w} : Finset α) := not_not.mpr hx
      exact Equiv.Perm.ofSubtype_apply_of_not_mem ν.val hnot
    · left
      have hxv : x ≠ v := fun h ↦ hx (by simp [S, h])
      have hxu : x ≠ u := fun h ↦ hx (by simp [S, h])
      have hxw : x ≠ w := fun h ↦ hx (by simp [S, h])
      simp [c₃, Equiv.swap_apply_of_ne_of_ne, hxv, hxu, hxw]
  let σ : Equiv.Perm α := c₃ * τ
  have hcoe : (σ : α → α) = threeTwoMap v u w ν := by
    ext x
    by_cases hxv : x = v
    · rw [hxv]
      have hv_not : ¬v ∉ ({v, u, w} : Finset α) := by simp
      have hτv : τ v = v := Equiv.Perm.ofSubtype_apply_of_not_mem ν.val hv_not
      change c₃ (τ v) = threeTwoMap v u w ν v
      rw [hτv, threeTwoMap_apply_first]
      dsimp [c₃]
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hvu.symm huw]
    · by_cases hxu : x = u
      · rw [hxu]
        have hu_not : ¬u ∉ ({v, u, w} : Finset α) := by simp
        have hτu : τ u = u := Equiv.Perm.ofSubtype_apply_of_not_mem ν.val hu_not
        change c₃ (τ u) = threeTwoMap v u w ν u
        rw [hτu, threeTwoMap_apply_second hvu]
        dsimp [c₃]
        rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
      · by_cases hxw : x = w
        · rw [hxw]
          have hw_not : ¬w ∉ ({v, u, w} : Finset α) := by simp
          have hτw : τ w = w := Equiv.Perm.ofSubtype_apply_of_not_mem ν.val hw_not
          change c₃ (τ w) = threeTwoMap v u w ν w
          rw [hτw, threeTwoMap_apply_third hvw huw]
          dsimp [c₃]
          rw [Equiv.swap_apply_of_ne_of_ne hvw.symm huw.symm, Equiv.swap_apply_right]
        · have hx : x ∉ ({v, u, w} : Finset α) := by simp [hxv, hxu, hxw]
          rw [threeTwoMap_apply_outside v u w ν hx]
          have hnx : (ν.val ⟨x, hx⟩).1 ∉ ({v, u, w} : Finset α) := (ν.val ⟨x, hx⟩).2
          have hnxv : (ν.val ⟨x, hx⟩).1 ≠ v := fun h ↦ hnx (by simp [h])
          have hnxu : (ν.val ⟨x, hx⟩).1 ≠ u := fun h ↦ hnx (by simp [h])
          have hnxw : (ν.val ⟨x, hx⟩).1 ≠ w := fun h ↦ hnx (by simp [h])
          have hτ : τ x = (ν.val ⟨x, hx⟩).1 := Equiv.Perm.ofSubtype_apply_coe ν.val ⟨x, hx⟩
          change c₃ (τ x) = (ν.val ⟨x, hx⟩).1
          rw [hτ]
          dsimp [c₃]
          rw [Equiv.swap_apply_of_ne_of_ne hnxv hnxu, Equiv.swap_apply_of_ne_of_ne hnxv hnxw]
  have hc3 : c₃.cycleType = {3} :=
    Equiv.Perm.isThreeCycle_swap_mul_swap_same hvw hvu huw.symm
  have hout_card : Fintype.card {x : α // x ∉ S} = 2 * (k - 1) := by
    have heq : {x : α // x ∉ S} ≃ {x : α // x ∈ Sᶜ} :=
      Equiv.subtypeEquivRight fun x ↦ by simp
    rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_compl, hcard, hScard]
    omega
  have hτ_ct : τ.cycleType = Multiset.replicate (k - 1) 2 := by
    rw [Equiv.Perm.cycleType_ofSubtype, perfectMatching_cycleType hout_card ν]
  have hσ_ct : σ.cycleType = 3 ::ₘ Multiset.replicate ((Fintype.card α - 3) / 2) 2 := by
    have hdiv : (Fintype.card α - 3) / 2 = k - 1 := by omega
    rw [hdiv, hdisj.cycleType_mul, hc3, hτ_ct, Multiset.singleton_add]
  exact mem_threeTwoPermMaps_iff.mpr ⟨σ, hcoe, hσ_ct⟩

/-- Product mass of `threeTwoMap p.1 p.2.1 p.2.2 ν` for `p ∈ distinctTriples α`. -/
theorem prodMass_threeTwoMap {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    (A : Matrix α α R) {p : α × α × α} (hp : p ∈ distinctTriples α)
    (ν : TauCeti.PerfectMatching {x : α // x ∉ ({p.1, p.2.1, p.2.2} : Finset α)}) :
    prodMass A (threeTwoMap p.1 p.2.1 p.2.2 ν) =
      A p.1 p.2.1 * A p.2.1 p.2.2 * A p.2.2 p.1 *
        ∏ x : {x : α // x ∉ ({p.1, p.2.1, p.2.2} : Finset α)}, A x.1 (ν.val x).1 := by
  rcases p with ⟨v, u, w⟩
  rw [mem_distinctTriples_iff] at hp
  rcases hp with ⟨hvu, hvw, huw⟩
  let S : Finset α := {v, u, w}
  rw [prodMass_def, ← Finset.prod_mul_prod_compl S (fun x ↦ A x (threeTwoMap v u w ν x))]
  have hv_notin : v ∉ ({u, w} : Finset α) := by simp [hvu, hvw]
  have hu_notin : u ∉ ({w} : Finset α) := by simp [huw]
  have hS : (∏ x ∈ S, A x (threeTwoMap v u w ν x)) = A v u * A u w * A w v := by
    simp only [S, Finset.prod_insert hv_notin, Finset.prod_insert hu_notin, Finset.prod_singleton,
      threeTwoMap_apply_first, threeTwoMap_apply_second hvu, threeTwoMap_apply_third hvw huw]
    ring
  have hSc : (∏ x ∈ Sᶜ, A x (threeTwoMap v u w ν x)) =
      ∏ x : {x : α // x ∉ S}, A x.1 (ν.val x).1 := by
    rw [← Finset.prod_coe_sort Sᶜ (fun x ↦ A x (threeTwoMap v u w ν x))]
    let e : {x : α // x ∉ S} ≃ {x : α // x ∈ Sᶜ} :=
      Equiv.subtypeEquivRight fun x ↦ by simp
    symm
    refine Fintype.prod_equiv e _ _ fun x ↦ ?_
    simp [e, threeTwoMap_apply_outside v u w ν x.2]
  rw [hS, hSc]

private theorem apply_apply_ne_iff_mem_triple {α : Type*} [DecidableEq α] {v u w : α}
    (hvu : v ≠ u) (hvw : v ≠ w) (huw : u ≠ w)
    (ν : TauCeti.PerfectMatching {x : α // x ∉ ({v, u, w} : Finset α)}) (x : α) :
    threeTwoMap v u w ν (threeTwoMap v u w ν x) ≠ x ↔ x ∈ ({v, u, w} : Finset α) := by
  rcases eq_or_ne x v with rfl | hxv
  · simp [hvu, hvw.symm]
  · rcases eq_or_ne x u with rfl | hxu
    · simp [hvu, hvw, huw]
    · rcases eq_or_ne x w with rfl | hxw
      · simp [hvw, huw, huw.symm]
      · have hx : x ∉ ({v, u, w} : Finset α) := by simp [hxv, hxu, hxw]
        simp only [hx, iff_false, not_not]
        rw [threeTwoMap_apply_outside v u w ν hx,
          threeTwoMap_apply_outside v u w ν (ν.val ⟨x, hx⟩).2]
        exact congrArg Subtype.val (ν.apply_apply ⟨x, hx⟩)

/-- Structural properties of any map `f ∈ threeTwoPermMaps α` on `2 * k + 1` vertices: `f` has no
fixed points, `{x | f (f x) ≠ x}` has cardinality `3`, and `f (f (f v)) = v` on that `3`-cycle. -/
theorem struct_of_mem_threeTwoPermMaps {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hcard : Fintype.card α = 2 * k + 1) {f : α → α} (hf : f ∈ threeTwoPermMaps α) :
    (∀ x : α, f x ≠ x) ∧
      (Finset.univ.filter fun x : α ↦ f (f x) ≠ x).card = 3 ∧
      ∀ v : α, f (f v) ≠ v → f (f (f v)) = v := by
  obtain ⟨σ, rfl, hct⟩ := mem_threeTwoPermMaps_iff.mp hf
  have hk1 : 1 ≤ k := by
    have hsum_le := Equiv.Perm.sum_cycleType_le σ
    rw [hct, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, hcard] at hsum_le
    omega
  have hdiv : (Fintype.card α - 3) / 2 = k - 1 := by omega
  rw [hdiv] at hct
  have hsupp : σ.support = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [← Equiv.Perm.sum_cycleType, hct, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul,
      hcard]
    omega
  have hne_self : ∀ x : α, σ x ≠ x := fun x ↦ Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_univ x)
  have h3mem : (3 : ℕ) ∈ σ.cycleType := by rw [hct]; simp
  obtain ⟨c, τ, hmul, hdisj, hc, hccard⟩ := Equiv.Perm.mem_cycleType_iff.mp h3mem
  have hτ_ct : τ.cycleType = Multiset.replicate (k - 1) 2 := by
    have h1 := hdisj.cycleType_mul
    rw [← hmul, hct, hc.cycleType, hccard] at h1
    exact (Multiset.cons_inj_right 3).mp h1.symm
  have hτ_pow : τ ^ 2 = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, ← Equiv.Perm.lcm_cycleType, hτ_ct]
    refine Multiset.lcm_dvd.mpr fun m hm ↦ ?_
    rw [Multiset.eq_of_mem_replicate hm]
  have hτ_sq : ∀ x : α, τ (τ x) = x := fun x ↦ by
    change (τ ^ 2) x = x
    rw [hτ_pow, Equiv.Perm.one_apply]
  have hc_pow : c ^ 3 = 1 := by
    have hord : orderOf c = 3 := by rw [hc.orderOf, hccard]
    rw [← hord, pow_orderOf_eq_one]
  have hc_cube : ∀ x : α, c (c (c x)) = x := fun x ↦ by
    change (c ^ 3) x = x
    rw [hc_pow, Equiv.Perm.one_apply]
  have hfilt : (Finset.univ.filter fun x : α ↦ σ (σ x) ≠ x) = c.support := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hne
      by_contra hx
      have hcx : c x = x := Equiv.Perm.notMem_support.mp hx
      have hτx_not : τ x ∉ c.support := by
        by_cases hxτ : x ∈ τ.support
        · have hτx_in : τ x ∈ τ.support := Equiv.Perm.apply_mem_support.mpr hxτ
          exact Equiv.Perm.notMem_support.mpr
            ((hdisj (τ x)).resolve_right (Equiv.Perm.mem_support.mp hτx_in))
        · rw [Equiv.Perm.notMem_support.mp hxτ]
          exact hx
      have h1 : σ x = τ x := by
        rw [hmul, Equiv.Perm.mul_apply, Equiv.Perm.notMem_support.mp hτx_not]
      have h2 : σ (τ x) = τ (τ x) := by
        rw [hmul, Equiv.Perm.mul_apply, hτ_sq x, hcx]
      exact hne (by rw [h1, h2, hτ_sq x])
    · intro hx heq
      have hcx_in : c x ∈ c.support := Equiv.Perm.apply_mem_support.mpr hx
      have h1 : σ x = c x := by
        rw [hmul, Equiv.Perm.mul_apply, (hdisj x).resolve_left (Equiv.Perm.mem_support.mp hx)]
      have h2 : σ (c x) = c (c x) := by
        rw [hmul, Equiv.Perm.mul_apply,
          (hdisj (c x)).resolve_left (Equiv.Perm.mem_support.mp hcx_in)]
      rw [h1, h2] at heq
      have h3 := congrArg c heq
      rw [hc_cube x] at h3
      exact Equiv.Perm.mem_support.mp hx h3.symm
  refine ⟨hne_self, by rw [hfilt, hccard], fun v hv ↦ ?_⟩
  have hv_in : v ∈ c.support := by
    rw [← hfilt]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
  have hcv_in : c v ∈ c.support := Equiv.Perm.apply_mem_support.mpr hv_in
  have hccv_in : c (c v) ∈ c.support := Equiv.Perm.apply_mem_support.mpr hcv_in
  have h1 : σ v = c v := by
    rw [hmul, Equiv.Perm.mul_apply, (hdisj v).resolve_left (Equiv.Perm.mem_support.mp hv_in)]
  have h2 : σ (c v) = c (c v) := by
    rw [hmul, Equiv.Perm.mul_apply, (hdisj (c v)).resolve_left (Equiv.Perm.mem_support.mp hcv_in)]
  have h3 : σ (c (c v)) = c (c (c v)) := by
    rw [hmul, Equiv.Perm.mul_apply,
      (hdisj (c (c v))).resolve_left (Equiv.Perm.mem_support.mp hccv_in)]
  rw [h1, h2, h3, hc_cube v]

/-- Every `f ∈ threeTwoPermMaps α` on `2 * k + 1` vertices arises as `threeTwoMap` in exactly `3`
ways, corresponding to the `3` cyclic choices of initial vertex on its directed `3`-cycle. -/
theorem card_fiber_threeTwoMap {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hcard : Fintype.card α = 2 * k + 1) {f : α → α} (hf : f ∈ threeTwoPermMaps α) :
    (Finset.univ.filter fun q :
        (Σ p : {p : α × α × α // p ∈ distinctTriples α},
          TauCeti.PerfectMatching {x : α // x ∉ ({p.1.1, p.1.2.1, p.1.2.2} : Finset α)}) ↦
      threeTwoMap q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.2 = f).card = 3 := by
  obtain ⟨hne_self, hTcard, hcube⟩ := struct_of_mem_threeTwoPermMaps hcard hf
  let T := Finset.univ.filter fun x : α ↦ f (f x) ≠ x
  change _ = 3
  rw [← hTcard]
  have hmemT_iff : ∀ x : α, x ∈ T ↔ f (f x) ≠ x := fun x ↦ by simp [T]
  have hmap_T : ∀ v ∈ T, f v ∈ T ∧ f (f v) ∈ T ∧
      (v, f v, f (f v)) ∈ distinctTriples α ∧ ({v, f v, f (f v)} : Finset α) = T := by
    intro v hv
    have hffv : f (f v) ≠ v := (hmemT_iff v).mp hv
    have hfffv : f (f (f v)) = v := hcube v hffv
    have hvu : v ≠ f v := (hne_self v).symm
    have hufv : f v ≠ f (f v) := (hne_self (f v)).symm
    have hfv_T : f v ∈ T := (hmemT_iff (f v)).mpr (by rw [hfffv]; exact hvu)
    have hffv_T : f (f v) ∈ T := (hmemT_iff (f (f v))).mpr (by rw [hfffv]; exact hufv)
    have hp : (v, f v, f (f v)) ∈ distinctTriples α :=
      mem_distinctTriples_iff.mpr ⟨hvu, hffv.symm, hufv⟩
    have hsub : ({v, f v, f (f v)} : Finset α) ⊆ T := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hv
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hfv_T
        · rw [Finset.mem_singleton.mp hx]
          exact hffv_T
    have hscard : ({v, f v, f (f v)} : Finset α).card = 3 := by
      have h1 : v ∉ ({f v, f (f v)} : Finset α) := by simp [hvu, hffv.symm]
      have h2 : f v ∉ ({f (f v)} : Finset α) := by simp [hufv]
      simp [h1, h2]
    exact ⟨hfv_T, hffv_T, hp, Finset.eq_of_subset_of_card_le hsub (by rw [hTcard, hscard])⟩
  have hout_inv : ∀ x : α, x ∉ T → f x ∉ T ∧ f (f x) = x := by
    intro x hx
    have hffx : f (f x) = x := not_ne_iff.mp (mt (hmemT_iff x).mpr hx)
    refine ⟨fun hfx ↦ ?_, hffx⟩
    have hfffx : f (f (f x)) ≠ f x := (hmemT_iff (f x)).mp hfx
    rw [hffx] at hfffx
    exact hfffx rfl
  let mkFiber : ∀ v, v ∈ T →
      (Σ p : {p : α × α × α // p ∈ distinctTriples α},
        TauCeti.PerfectMatching {x : α // x ∉ ({p.1.1, p.1.2.1, p.1.2.2} : Finset α)}) :=
    fun v hv ↦
      let hT := hmap_T v hv
      have hout : ∀ x : {x : α // x ∉ ({v, f v, f (f v)} : Finset α)},
          f x.1 ∉ ({v, f v, f (f v)} : Finset α) := fun x hmem ↦ by
        have hxT : x.1 ∉ T := fun hxT ↦ x.2 ((Finset.ext_iff.mp hT.2.2.2 x.1).mpr hxT)
        exact (hout_inv x.1 hxT).1 ((Finset.ext_iff.mp hT.2.2.2 (f x.1)).mp hmem)
      let g : {x : α // x ∉ ({v, f v, f (f v)} : Finset α)} →
          {x : α // x ∉ ({v, f v, f (f v)} : Finset α)} := fun x ↦ ⟨f x.1, hout x⟩
      have hg_inv : Function.Involutive g := fun x ↦ Subtype.ext <| by
        have hxT : x.1 ∉ T := fun hxT ↦ x.2 ((Finset.ext_iff.mp hT.2.2.2 x.1).mpr hxT)
        exact (hout_inv x.1 hxT).2
      have hg_ne : ∀ x, g x ≠ x := fun x heq ↦ hne_self x.1 (congrArg Subtype.val heq)
      ⟨⟨(v, f v, f (f v)), hT.2.2.1⟩, TauCeti.PerfectMatching.ofInvolutive hg_inv hg_ne⟩
  have hmk_fst : ∀ (v : α) (hv : v ∈ T), (mkFiber v hv).1.1 = (v, f v, f (f v)) :=
    fun _ _ ↦ rfl
  have hmk_snd : ∀ (v : α) (hv : v ∈ T)
      (x : {x : α // x ∉ ({v, f v, f (f v)} : Finset α)}),
      (((mkFiber v hv).2.val x) : α) = f x.1 :=
    fun _ _ x ↦ congrArg Subtype.val (TauCeti.PerfectMatching.ofInvolutive_apply _ _ x)
  symm
  refine Finset.card_bij (fun v hv ↦ mkFiber v hv) ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hT := hmap_T v hv
    rcases mem_distinctTriples_iff.mp hT.2.2.1 with ⟨hvu, hvw, huw⟩
    ext x
    change threeTwoMap v (f v) (f (f v)) (mkFiber v hv).2 x = f x
    rcases eq_or_ne x v with rfl | hxv
    · simp
    · rcases eq_or_ne x (f v) with rfl | hxu
      · simp [hvu]
      · rcases eq_or_ne x (f (f v)) with rfl | hxw
        · rw [threeTwoMap_apply_third hvw huw]
          exact (hcube v ((hmemT_iff v).mp hv)).symm
        · have hx : x ∉ ({v, f v, f (f v)} : Finset α) := by simp [hxv, hxu, hxw]
          rw [threeTwoMap_apply_outside _ _ _ _ hx, hmk_snd v hv ⟨x, hx⟩]
  · intro v₁ hv₁ v₂ hv₂ heq
    exact congrArg (fun q ↦ q.1.1.1) heq
  · intro q hq
    rw [Finset.mem_filter] at hq
    rcases q with ⟨⟨⟨v, u, w⟩, hp⟩, ν⟩
    have hqf : threeTwoMap v u w ν = f := hq.2
    rcases mem_distinctTriples_iff.mp hp with ⟨hvu, hvw, huw⟩
    have hvT : v ∈ T := by
      rw [hmemT_iff, ← hqf]
      exact (apply_apply_ne_iff_mem_triple hvu hvw huw ν v).mpr (by simp)
    have hu_eq : f v = u := by rw [← hqf, threeTwoMap_apply_first]
    have hw_eq : f (f v) = w := by rw [hu_eq, ← hqf, threeTwoMap_apply_second hvu]
    refine ⟨v, hvT, ?_⟩
    have hp_eq : (mkFiber v hvT).1 = ⟨(v, u, w), hp⟩ := by
      apply Subtype.ext
      rw [hmk_fst v hvT, Prod.ext_iff, Prod.ext_iff]
      exact ⟨rfl, hu_eq, hw_eq⟩
    refine Sigma.ext hp_eq ?_
    subst hu_eq
    subst hw_eq
    apply heq_of_eq
    apply Subtype.ext
    ext x
    rw [hmk_snd v hvT x]
    have hx := congrFun hqf x.1
    rw [threeTwoMap_apply_outside v (f v) (f (f v)) ν x.2] at hx
    exact hx.symm

/-- On a type of odd cardinality `2 * k + 1`, `3 * Q_3(A)` equals the sum over all distinct ordered
triples `(v, u, w)` of `A v u * A u w * A w v * H_{\{v, u, w\}}(A)`. -/
theorem three_mul_threeCycleMass_eq_sum_triple {α R : Type*} [Fintype α] [DecidableEq α]
    [CommSemiring R] {k : ℕ} (hcard : Fintype.card α = 2 * k + 1) (A : Matrix α α R) :
    3 * threeCycleMass A =
      ∑ p ∈ distinctTriples α,
        A p.1 p.2.1 * A p.2.1 p.2.2 * A p.2.2 p.1 *
          mutualPairHafnian A {p.1, p.2.1, p.2.2} := by
  let SigmaQ := Σ p : {p : α × α × α // p ∈ distinctTriples α},
    TauCeti.PerfectMatching {x : α // x ∉ ({p.1.1, p.1.2.1, p.1.2.2} : Finset α)}
  let φ : SigmaQ → α → α := fun q ↦ threeTwoMap q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.2
  have hmaps : ∀ q ∈ (Finset.univ : Finset SigmaQ), φ q ∈ threeTwoPermMaps α :=
    fun q _ ↦ threeTwoMap_mem_threeTwoPermMaps hcard q.1.2 q.2
  have hfib : (∑ q : SigmaQ, prodMass A (φ q)) = 3 * threeCycleMass A := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun q ↦ prodMass A (φ q))]
    have hinner : ∀ f ∈ threeTwoPermMaps α,
        (∑ q ∈ Finset.univ.filter (fun q : SigmaQ ↦ φ q = f), prodMass A (φ q)) =
          3 * prodMass A f := by
      intro f hf
      have hcongr : (∑ q ∈ Finset.univ.filter (fun q : SigmaQ ↦ φ q = f), prodMass A (φ q)) =
          ∑ _ ∈ Finset.univ.filter (fun q : SigmaQ ↦ φ q = f), prodMass A f := by
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        rw [(Finset.mem_filter.mp hq).2]
      rw [hcongr, Finset.sum_const, card_fiber_threeTwoMap hcard hf, nsmul_eq_mul, Nat.cast_ofNat]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ← threeCycleMass_def]
  rw [← hfib, Fintype.sum_sigma]
  have hterm : ∀ p : {p : α × α × α // p ∈ distinctTriples α},
      (∑ ν : TauCeti.PerfectMatching {x : α // x ∉ ({p.1.1, p.1.2.1, p.1.2.2} : Finset α)},
        prodMass A (φ ⟨p, ν⟩)) =
      A p.1.1 p.1.2.1 * A p.1.2.1 p.1.2.2 * A p.1.2.2 p.1.1 *
        mutualPairHafnian A {p.1.1, p.1.2.1, p.1.2.2} := by
    intro p
    simp_rw [φ, prodMass_threeTwoMap A p.2, ← Finset.mul_sum, ← mutualPairHafnian_eq_sum]
  simp_rw [hterm]
  exact Finset.sum_coe_sort (distinctTriples α) fun p ↦
    A p.1 p.2.1 * A p.2.1 p.2.2 * A p.2.2 p.1 * mutualPairHafnian A {p.1, p.2.1, p.2.2}

end ThreeTwoMap

/-! ### 2. Grouping by `3`-element subsets and Equations `(4.2)` and `(4.3)` -/

section OrientationAndDisjointness

/-- Ordered triples `(v, u, w)` of pairwise distinct elements belonging to `T : Finset α`. -/
def distinctTriplesIn {α : Type*} [DecidableEq α] (T : Finset α) : Finset (α × α × α) :=
  (T ×ˢ (T ×ˢ T)).filter fun p ↦ p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2

/-- Membership characterization for `distinctTriplesIn`. -/
@[simp]
theorem mem_distinctTriplesIn_iff {α : Type*} [DecidableEq α] {T : Finset α} {p : α × α × α} :
    p ∈ distinctTriplesIn T ↔
      (p.1 ∈ T ∧ p.2.1 ∈ T ∧ p.2.2 ∈ T) ∧ p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 := by
  simp [distinctTriplesIn]

/-- For `T ∈ powersetCard 3 univ` and `p ∈ distinctTriplesIn T`, `{p.1, p.2.1, p.2.2} = T`. -/
theorem pairSet_eq_of_mem_distinctTriplesIn {α : Type*} [Fintype α] [DecidableEq α]
    {T : Finset α} (hT : T ∈ (Finset.univ : Finset α).powersetCard 3)
    {p : α × α × α} (hp : p ∈ distinctTriplesIn T) :
    ({p.1, p.2.1, p.2.2} : Finset α) = T := by
  rw [Finset.mem_powersetCard] at hT
  rw [mem_distinctTriplesIn_iff] at hp
  rcases hp with ⟨⟨h1, h2, h3⟩, hne12, hne13, hne23⟩
  have hsub : ({p.1, p.2.1, p.2.2} : Finset α) ⊆ T := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact h1
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact h2
      · rw [Finset.mem_singleton.mp hx]; exact h3
  have hcard3 : ({p.1, p.2.1, p.2.2} : Finset α).card = 3 := by
    have ha : p.1 ∉ ({p.2.1, p.2.2} : Finset α) := by simp [hne12, hne13]
    have hb : p.2.1 ∉ ({p.2.2} : Finset α) := by simp [hne23]
    simp [ha, hb]
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hT.2, hcard3])

/-- `distinctTriples α` partitions as the disjoint union of `distinctTriplesIn T` over all
`3`-element subsets `T ∈ Finset.univ.powersetCard 3`. -/
theorem sum_distinctTriples_eq_sum_powersetCard {α M : Type*} [Fintype α] [DecidableEq α]
    [AddCommMonoid M] (g : α × α × α → M) :
    (∑ p ∈ distinctTriples α, g p) =
      ∑ T ∈ (Finset.univ : Finset α).powersetCard 3, ∑ p ∈ distinctTriplesIn T, g p := by
  have hunion : distinctTriples α =
      ((Finset.univ : Finset α).powersetCard 3).biUnion distinctTriplesIn := by
    ext p
    simp only [mem_distinctTriples_iff, Finset.mem_biUnion, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, mem_distinctTriplesIn_iff]
    constructor
    · rintro ⟨h12, h13, h23⟩
      refine ⟨{p.1, p.2.1, p.2.2}, ?_, ⟨by simp, by simp, by simp⟩, h12, h13, h23⟩
      have ha : p.1 ∉ ({p.2.1, p.2.2} : Finset α) := by simp [h12, h13]
      have hb : p.2.1 ∉ ({p.2.2} : Finset α) := by simp [h23]
      simp [ha, hb]
    · rintro ⟨_, _, _, h12, h13, h23⟩
      exact ⟨h12, h13, h23⟩
  rw [hunion]
  refine Finset.sum_biUnion fun T₁ hT₁ T₂ hT₂ hne ↦ ?_
  rw [Function.onFun, Finset.disjoint_left]
  intro p hp₁ hp₂
  exact hne ((pairSet_eq_of_mem_distinctTriplesIn hT₁ hp₁).symm.trans
    (pairSet_eq_of_mem_distinctTriplesIn hT₂ hp₂))

/-- Explicit enumeration of `distinctTriplesIn {i, j, l}` for pairwise distinct `i, j, l`. -/
theorem sum_distinctTriplesIn_triple {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    {i j l : α} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (g : α × α × α → M) :
    (∑ p ∈ distinctTriplesIn ({i, j, l} : Finset α), g p) =
      g (i, j, l) + g (j, l, i) + g (l, i, j) + g (i, l, j) + g (l, j, i) + g (j, i, l) := by
  have heq : distinctTriplesIn ({i, j, l} : Finset α) =
      {(i, j, l), (j, l, i), (l, i, j), (i, l, j), (l, j, i), (j, i, l)} := by
    ext ⟨a, b, c⟩
    simp only [mem_distinctTriplesIn_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb, hc⟩, hab, hac, hbc⟩
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl <;>
        first | exact (hab rfl).elim | exact (hac rfl).elim | exact (hbc rfl).elim | simp
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      · exact ⟨⟨by simp, by simp, by simp⟩, hij, hil, hjl⟩
      · exact ⟨⟨by simp, by simp, by simp⟩, hjl, hij.symm, hil.symm⟩
      · exact ⟨⟨by simp, by simp, by simp⟩, hil.symm, hjl.symm, hij⟩
      · exact ⟨⟨by simp, by simp, by simp⟩, hil, hij, hjl.symm⟩
      · exact ⟨⟨by simp, by simp, by simp⟩, hjl.symm, hil.symm, hij.symm⟩
      · exact ⟨⟨by simp, by simp, by simp⟩, hij.symm, hjl, hil⟩
  rw [heq]
  have h1 : (i, j, l) ∉ ({(j, l, i), (l, i, j), (i, l, j), (l, j, i), (j, i, l)} :
      Finset (α × α × α)) := by simp [hij, hil, hjl]
  have h2 : (j, l, i) ∉ ({(l, i, j), (i, l, j), (l, j, i), (j, i, l)} :
      Finset (α × α × α)) := by simp [hij.symm, hil.symm, hjl]
  have h3 : (l, i, j) ∉ ({(i, l, j), (l, j, i), (j, i, l)} : Finset (α × α × α)) := by
    simp [hij, hil.symm, hjl.symm]
  have h4 : (i, l, j) ∉ ({(l, j, i), (j, i, l)} : Finset (α × α × α)) := by
    simp [hij, hil, hjl.symm]
  have h5 : (l, j, i) ∉ ({(j, i, l)} : Finset (α × α × α)) := by simp [hjl.symm]
  simp only [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_insert h4, Finset.sum_insert h5, Finset.sum_singleton]
  abel

/-- Orientation-sum weight `(1 / 3) * ∑ (v, u, w) ∈ distinctTriplesIn T, A v u * A u w * A w v` of
the two directed `3`-cycles on a `3`-element subset `T`. -/
noncomputable def triangleOrientWeight {α : Type*} [DecidableEq α]
    (A : Matrix α α ℝ) (T : Finset α) : ℝ :=
  (1 / 3 : ℝ) * ∑ p ∈ distinctTriplesIn T, A p.1 p.2.1 * A p.2.1 p.2.2 * A p.2.2 p.1

/-- Definitional expansion of `triangleOrientWeight`. -/
theorem triangleOrientWeight_def {α : Type*} [DecidableEq α]
    (A : Matrix α α ℝ) (T : Finset α) :
    triangleOrientWeight A T =
      (1 / 3 : ℝ) * ∑ p ∈ distinctTriplesIn T, A p.1 p.2.1 * A p.2.1 p.2.2 * A p.2.2 p.1 := by
  rfl

/-- For pairwise distinct `i, j, l`, `triangleOrientWeight A {i, j, l}` equals the sum
`A i j * A j l * A l i + A i l * A l j * A j i` of the two cyclic orientation weights in `(4.2)`. -/
theorem triangleOrientWeight_triple {α : Type*} [DecidableEq α] (A : Matrix α α ℝ)
    {i j l : α} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    triangleOrientWeight A {i, j, l} =
      A i j * A j l * A l i + A i l * A l j * A j i := by
  rw [triangleOrientWeight_def, sum_distinctTriplesIn_triple hij hil hjl]
  ring

/-- **Equation `(4.2)`**: on a type of odd cardinality `2 * k + 1`,
`Q_3(A) = ∑ T ∈ powersetCard 3 univ, triangleOrientWeight A T * H_T(A)`. -/
theorem threeCycleMass_eq_sum_powersetCard {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hcard : Fintype.card α = 2 * k + 1) (A : Matrix α α ℝ) :
    threeCycleMass A =
      ∑ T ∈ (Finset.univ : Finset α).powersetCard 3,
        triangleOrientWeight A T * mutualPairHafnian A T := by
  have h3 := three_mul_threeCycleMass_eq_sum_triple hcard A
  rw [sum_distinctTriples_eq_sum_powersetCard] at h3
  have hinner : ∀ T ∈ (Finset.univ : Finset α).powersetCard 3,
      (∑ p ∈ distinctTriplesIn T,
          A p.1 p.2.1 * A p.2.1 p.2.2 * A p.2.2 p.1 * mutualPairHafnian A {p.1, p.2.1, p.2.2}) =
        3 * (triangleOrientWeight A T * mutualPairHafnian A T) := by
    intro T hT
    have hcongr : (∑ p ∈ distinctTriplesIn T,
          A p.1 p.2.1 * A p.2.1 p.2.2 * A p.2.2 p.1 * mutualPairHafnian A {p.1, p.2.1, p.2.2}) =
        ∑ p ∈ distinctTriplesIn T,
          (A p.1 p.2.1 * A p.2.1 p.2.2 * A p.2.2 p.1) * mutualPairHafnian A T := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [pairSet_eq_of_mem_distinctTriplesIn hT hp]
    rw [hcongr, ← Finset.sum_mul, triangleOrientWeight_def]
    ring
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum] at h3
  linarith

/-- On a nonempty finite type, `M(A) + Q_3(A)` equals the sum of `prodMass A f` over the disjoint
union of `{f | HasEvenCycles f}` and `threeTwoPermMaps α`. -/
theorem totalEvenCycleMass_add_threeCycleMass_eq_sum {α R : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [CommSemiring R] (A : Matrix α α R) :
    totalEvenCycleMass A + threeCycleMass A =
      ∑ f ∈ (by classical exact
          (Finset.univ.filter fun f : α → α ↦ HasEvenCycles f) ∪ threeTwoPermMaps α),
        prodMass A f := by
  classical
  have hdisj : Disjoint (Finset.univ.filter fun f : α → α ↦ HasEvenCycles f)
      (threeTwoPermMaps α) := by
    rw [Finset.disjoint_left]
    intro f hev hq
    rw [Finset.mem_filter] at hev
    exact Finset.disjoint_left.mp (disjoint_threeTwoPermMaps_evenCycleMaps (cycleCount f)) hq
      (mem_evenCycleMaps_iff.mpr ⟨hev.2, rfl⟩)
  rw [Finset.sum_union hdisj, ← totalEvenCycleMass_eq_sum_hasEvenCycles A, ← threeCycleMass_def]

/-- **Equation `(4.3)`**: for a row-stochastic matrix `A` on a nonempty finite type,
`Q_3(A) ≤ 1 - M(A)`. -/
theorem threeCycleMass_le_one_sub_totalEvenCycleMass {α R : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [CommRing R] [PartialOrder R] [IsOrderedRing R] {A : Matrix α α R}
    (hA : A ∈ Matrix.rowStochastic R α) :
    threeCycleMass A ≤ 1 - totalEvenCycleMass A := by
  classical
  have hsum : totalEvenCycleMass A + threeCycleMass A ≤ 1 := by
    rw [totalEvenCycleMass_add_threeCycleMass_eq_sum A, ← sum_prodMass_eq_one hA]
    exact Finset.sum_le_univ_sum_of_nonneg fun f ↦
      prodMass_nonneg (fun i j ↦ Matrix.nonneg_of_mem_rowStochastic hA) f
  exact le_sub_iff_add_le'.mpr hsum

end OrientationAndDisjointness

end Papers.arxiv_2608_08933
