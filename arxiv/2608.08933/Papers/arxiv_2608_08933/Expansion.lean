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

public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Papers.arxiv_2608_08933.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.Perm.Cycle.Factors
import TauCeti.GroupTheory.Perm.Partition

/-!
# Functional-Digraph Expansion and Layer Reduction

This module formalizes Proposition 3.1 and Lemma 3.2 of Section 3 of Yair Lavi, "The Maximum of
$\mathrm{per}(I-A)$ in Odd Order" (`arXiv:2608.08933v1`).

## Main declarations

* `permanent_one_sub_eq_sum_powerset`: the signed principal-submatrix expansion `(3.3)` of
  `Matrix.permanent (1 - A)`.
* `even_cycle_expansion`: Proposition 3.1 `(3.1)`, expressing `(1 - A).permanent` for any
  row-stochastic matrix `A` as `∑ f with HasEvenCycles f, 2 ^ cycleCount f * prodMass A f`.
* `even_cycle_expansion_odd`: Proposition 3.1 `(3.2)` in odd order `2 * k + 1`.
* `layer_reduction`: Lemma 3.2 `(3.6)`, bounding `(1 - A).permanent ≤ 2^(k - 1) * (M + m_k)`.

## Source correspondence

Corresponds to `kim-roush-odd-order-maximum.tex`
(`arXiv:2608.08933v1`), Section 3:
* Proposition 3.1 (`(3.1)`--`(3.5)`): `permanent_one_sub_eq_sum_powerset`,
  `even_cycle_expansion`, `even_cycle_expansion_odd`.
* Lemma 3.2 (`(3.6)`): `layer_reduction`.
-/

public section

namespace Papers.arxiv_2608_08933

open Matrix

/-! ### 1. Proposition 3.1: Even-cycle expansion -/

section EvenCycleExpansion

/-- Signed subset-permutation expansion `(3.3)` of `Matrix.permanent (1 - A)`:
`(1 - A).permanent = ∑ S, (-1) ^ S.card * ∑ π : Equiv.Perm S, ∏ i : S, A i.1 (π i).1`. -/
theorem permanent_one_sub_eq_sum_powerset {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (A : Matrix α α R) :
    (1 - A).permanent =
      ∑ S : Finset α, (-1 : R) ^ S.card *
        ∑ π : Equiv.Perm {i : α // i ∈ S}, ∏ i : {i : α // i ∈ S}, A i.1 (π i).1 := by
  rw [Matrix.permanent]
  let invPerm : Equiv.Perm α ≃ Equiv.Perm α :=
    { toFun := fun σ ↦ σ⁻¹
      invFun := fun σ ↦ σ⁻¹
      left_inv := inv_inv
      right_inv := inv_inv }
  have hreidx :
      (∑ σ : Equiv.Perm α, ∏ i : α, (1 - A) (σ i) i) =
        ∑ σ : Equiv.Perm α, ∏ i : α, (1 - A) i (σ i) := by
    refine Fintype.sum_equiv invPerm _ _ fun σ ↦ ?_
    refine Fintype.prod_equiv σ _ _ fun i ↦ ?_
    simp [invPerm]
  rw [hreidx]
  have hexpand : ∀ σ : Equiv.Perm α,
      (∏ i : α, (1 - A) i (σ i)) =
        ∑ S : Finset α,
          (∏ i ∈ S, -A i (σ i)) * (∏ i ∈ Finset.univ \ S, if i = σ i then (1 : R) else 0) := by
    intro σ
    have hentry : ∀ i : α, (1 - A) i (σ i) = (-A i (σ i)) + (if i = σ i then (1 : R) else 0) := by
      intro i
      rw [Matrix.sub_apply, Matrix.one_apply, sub_eq_neg_add]
    simp_rw [hentry]
    rw [Finset.prod_add (fun i ↦ -A i (σ i)) (fun i ↦ if i = σ i then (1 : R) else 0) Finset.univ,
      Finset.powerset_univ]
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hfix : ∀ σ : Equiv.Perm α,
      (∏ i ∈ Finset.univ \ S, if i = σ i then (1 : R) else 0) =
        if ∀ i ∉ S, σ i = i then (1 : R) else 0 := by
    intro σ
    split_ifs with h
    · refine Finset.prod_eq_one fun i hi ↦ ?_
      rw [Finset.mem_sdiff] at hi
      exact ite_eq_left_iff.mpr fun hne ↦ absurd (h i hi.2).symm hne
    · push Not at h
      obtain ⟨i₀, hi₀, hne⟩ := h
      refine Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₀, hi₀⟩) ?_
      exact ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm hne
  simp_rw [hfix, mul_ite, mul_one, mul_zero, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  symm
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun π _ ↦ Equiv.Perm.ofSubtype π) ?_ ?_ ?_ ?_
  · intro π _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun i hi ↦ Equiv.Perm.ofSubtype_apply_of_not_mem π hi⟩
  · intro π₁ _ π₂ _ h
    exact Equiv.Perm.ofSubtype_injective h
  · intro σ hσ
    rw [Finset.mem_filter] at hσ
    have hmem : ∀ x : α, σ x ∈ S ↔ x ∈ S := by
      intro x
      constructor
      · intro hfx
        by_contra hx
        have := hσ.2 x hx
        rw [this] at hfx
        exact hx hfx
      · intro hx
        by_contra hfx
        have h1 := hσ.2 (σ x) hfx
        have h2 : σ x = x := σ.injective h1
        rw [h2] at hfx
        exact hfx hx
    refine ⟨σ.subtypePerm hmem, Finset.mem_univ _, ?_⟩
    exact Equiv.Perm.ofSubtype_subtypePerm hmem fun x hne ↦ by
      by_contra hx
      exact hne (hσ.2 x hx)
  · intro π _
    have hneg : (∏ i ∈ S, -(A i (Equiv.Perm.ofSubtype π i))) =
        (-1 : R) ^ S.card * ∏ i ∈ S, A i (Equiv.Perm.ofSubtype π i) := by
      have h1 : (∏ i ∈ S, -(A i (Equiv.Perm.ofSubtype π i))) =
          ∏ i ∈ S, (-1 : R) * A i (Equiv.Perm.ofSubtype π i) :=
        Finset.prod_congr rfl fun i _ ↦ neg_eq_neg_one_mul (A i (Equiv.Perm.ofSubtype π i))
      rw [h1, Finset.prod_mul_distrib, Finset.prod_const]
    rw [hneg]
    congr 1
    rw [← Finset.prod_coe_sort S (fun i ↦ A i (Equiv.Perm.ofSubtype π i))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Equiv.Perm.ofSubtype_apply_coe]

private noncomputable def orbitFinset {α : Type*} [Fintype α] (f : α → α)
    (q : Quotient (Equiv.Perm.SameCycle.setoid (periodicPerm f))) : Finset α := by
  classical
  exact Finset.univ.filter fun x ↦
    ∃ hx : x ∈ Function.periodicPts f, Quotient.mk _ ⟨x, hx⟩ = q

private theorem mem_orbitFinset_iff {α : Type*} [Fintype α] {f : α → α}
    {q : Quotient (Equiv.Perm.SameCycle.setoid (periodicPerm f))} {x : α} :
    x ∈ orbitFinset f q ↔ ∃ hx : x ∈ Function.periodicPts f, Quotient.mk _ ⟨x, hx⟩ = q := by
  classical
  simp [orbitFinset]

private theorem orbitFinset_disjoint {α : Type*} [Fintype α] (f : α → α)
    {q₁ q₂ : Quotient (Equiv.Perm.SameCycle.setoid (periodicPerm f))} (hne : q₁ ≠ q₂) :
    Disjoint (orbitFinset f q₁) (orbitFinset f q₂) := by
  rw [Finset.disjoint_left]
  intro x h1 h2
  rw [mem_orbitFinset_iff] at h1 h2
  obtain ⟨_, hq₁⟩ := h1
  obtain ⟨_, hq₂⟩ := h2
  exact hne (hq₁.symm.trans hq₂)

private theorem card_orbitFinset_eq_minimalPeriod {α : Type*} [Fintype α]
    (f : α → α) {x : α} (hx : x ∈ Function.periodicPts f) :
    (orbitFinset f (Quotient.mk _ ⟨x, hx⟩)).card = Function.minimalPeriod f x := by
  classical
  let m := Function.minimalPeriod f x
  have hm_pos : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts hx
  have hmap : ∀ n : ℕ, f^[n] x ∈ orbitFinset f (Quotient.mk _ ⟨x, hx⟩) := by
    intro n
    have hn : f^[n] x ∈ Function.periodicPts f := by
      rw [← periodicPerm_iterate_apply f n ⟨x, hx⟩]
      exact Subtype.coe_prop _
    refine mem_orbitFinset_iff.mpr ⟨hn, Quotient.sound ?_⟩
    refine Equiv.Perm.SameCycle.symm ⟨(n : ℤ), ?_⟩
    apply Subtype.ext
    rw [zpow_natCast]
    change (((periodicPerm f)^[n] ⟨x, hx⟩ : {y // y ∈ Function.periodicPts f}) : α) = f^[n] x
    exact periodicPerm_iterate_apply f n ⟨x, hx⟩
  symm
  change m = (orbitFinset f (Quotient.mk _ ⟨x, hx⟩)).card
  rw [← Fintype.card_fin m, ← Fintype.card_coe (orbitFinset f (Quotient.mk _ ⟨x, hx⟩))]
  refine Fintype.card_of_bijective (f := fun i : Fin m ↦ ⟨f^[i.1] x, hmap i.1⟩) ⟨?_, ?_⟩
  · intro i j hij
    ext
    have hval : f^[i.1] x = f^[j.1] x := congrArg Subtype.val hij
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod i.isLt j.isLt).mp hval
  · rintro ⟨y, hy⟩
    rw [mem_orbitFinset_iff] at hy
    obtain ⟨hy_per, hq⟩ := hy
    have hsc : (periodicPerm f).SameCycle ⟨x, hx⟩ ⟨y, hy_per⟩ := Quotient.exact hq.symm
    obtain ⟨k, hk⟩ := hsc
    have hord_pos : 0 < orderOf (periodicPerm f) := orderOf_pos _
    let r : ℕ := Int.toNat (k % (orderOf (periodicPerm f) : ℤ))
    have hr_mod : (r : ℤ) = k % (orderOf (periodicPerm f) : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg k (Nat.cast_ne_zero.mpr hord_pos.ne'))
    have hpow : ((periodicPerm f) ^ r) ⟨x, hx⟩ = ⟨y, hy_per⟩ := by
      rw [← zpow_natCast, hr_mod]
      have hdiv := Int.mul_ediv_add_emod k (orderOf (periodicPerm f) : ℤ)
      have hz : (periodicPerm f) ^ k = (periodicPerm f) ^ (k % (orderOf (periodicPerm f) : ℤ)) := by
        conv_lhs => rw [← hdiv, _root_.zpow_add, _root_.zpow_mul, zpow_natCast,
          pow_orderOf_eq_one, _root_.one_zpow, one_mul]
      rw [← hz, hk]
    have hiter : f^[r] x = y := by
      have := congrArg Subtype.val hpow
      change (((periodicPerm f)^[r] ⟨x, hx⟩ : {z // z ∈ Function.periodicPts f}) : α) = y at this
      rwa [periodicPerm_iterate_apply] at this
    refine ⟨⟨r % m, Nat.mod_lt r hm_pos⟩, Subtype.ext ?_⟩
    dsimp
    rw [Function.iterate_mod_minimalPeriod_eq, hiter]

private theorem bijOn_iff_biUnion {α : Type*} [Fintype α] [DecidableEq α] (f : α → α)
    (S : Finset α) :
    Set.BijOn f (S : Set α) (S : Set α) ↔
      ∃ T : Finset (Quotient (Equiv.Perm.SameCycle.setoid (periodicPerm f))),
        S = T.biUnion (orbitFinset f) := by
  classical
  let Q := Quotient (Equiv.Perm.SameCycle.setoid (periodicPerm f))
  constructor
  · intro hbij
    have hper : ∀ x ∈ S, x ∈ Function.periodicPts f := by
      intro x hx
      let g : {y : α // y ∈ S} → {y : α // y ∈ S} := fun y ↦ ⟨f y.1, hbij.mapsTo y.2⟩
      have hginj : Function.Injective g := fun a b h ↦
        Subtype.ext (hbij.injOn a.2 b.2 (congrArg Subtype.val h))
      have hmem := Function.Injective.mem_periodicPts hginj ⟨x, hx⟩
      obtain ⟨n, hn, hfix⟩ := Function.mem_periodicPts.mp hmem
      refine Function.mk_mem_periodicPts hn ?_
      have hcoe : ∀ m : ℕ, (g^[m] ⟨x, hx⟩).1 = f^[m] x := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          dsimp [g]
          rw [ih]
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← hcoe]
      exact congrArg Subtype.val hfix
    have hmaps : ∀ x ∈ S, f x ∈ S := fun x hx ↦ hbij.mapsTo hx
    have hiter_mem : ∀ x ∈ S, ∀ n : ℕ, f^[n] x ∈ S := by
      intro x hx n
      induction n with
      | zero => exact hx
      | succ n ih => rw [Function.iterate_succ_apply']; exact hmaps _ ih
    let T : Finset Q := Finset.univ.filter fun q ↦ ∃ x ∈ S, x ∈ orbitFinset f q
    refine ⟨T, ?_⟩
    ext y
    rw [Finset.mem_biUnion]
    constructor
    · intro hy
      have hyp := hper y hy
      refine ⟨Quotient.mk _ ⟨y, hyp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy,
        mem_orbitFinset_iff.mpr ⟨hyp, rfl⟩⟩, mem_orbitFinset_iff.mpr ⟨hyp, rfl⟩⟩
    · rintro ⟨q, hq, hyq⟩
      rw [Finset.mem_filter] at hq
      obtain ⟨_, x, hxS, hxq⟩ := hq
      rw [mem_orbitFinset_iff] at hxq hyq
      obtain ⟨hx_per, rfl⟩ := hxq
      obtain ⟨hy_per, hqq⟩ := hyq
      have hsc : (periodicPerm f).SameCycle ⟨x, hx_per⟩ ⟨y, hy_per⟩ := Quotient.exact hqq.symm
      obtain ⟨k, hk⟩ := hsc
      have hord_pos : 0 < orderOf (periodicPerm f) := orderOf_pos _
      let r : ℕ := Int.toNat (k % (orderOf (periodicPerm f) : ℤ))
      have hr_mod : (r : ℤ) = k % (orderOf (periodicPerm f) : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg k (Nat.cast_ne_zero.mpr hord_pos.ne'))
      have hpow : ((periodicPerm f) ^ r) ⟨x, hx_per⟩ = ⟨y, hy_per⟩ := by
        rw [← zpow_natCast, hr_mod]
        have hdiv := Int.mul_ediv_add_emod k (orderOf (periodicPerm f) : ℤ)
        have hz : (periodicPerm f) ^ k =
            (periodicPerm f) ^ (k % (orderOf (periodicPerm f) : ℤ)) := by
          conv_lhs => rw [← hdiv, _root_.zpow_add, _root_.zpow_mul, zpow_natCast,
            pow_orderOf_eq_one, _root_.one_zpow, one_mul]
        rw [← hz, hk]
      have hiter : f^[r] x = y := by
        have := congrArg Subtype.val hpow
        change (((periodicPerm f)^[r] ⟨x, hx_per⟩ : {z // z ∈ Function.periodicPts f}) : α) = y
          at this
        rwa [periodicPerm_iterate_apply] at this
      rw [← hiter]
      exact hiter_mem x hxS r
  · rintro ⟨T, rfl⟩
    have hmap : ∀ x ∈ T.biUnion (orbitFinset f), f x ∈ T.biUnion (orbitFinset f) := by
      intro x hx
      rw [Finset.mem_biUnion] at hx ⊢
      obtain ⟨q, hqT, hxq⟩ := hx
      rw [mem_orbitFinset_iff] at hxq
      obtain ⟨hx_per, rfl⟩ := hxq
      have hfx : f x ∈ Function.periodicPts f := (Function.bijOn_periodicPts (f := f)).mapsTo hx_per
      refine ⟨_, hqT, mem_orbitFinset_iff.mpr ⟨hfx, Quotient.sound ?_⟩⟩
      exact Equiv.Perm.SameCycle.symm ⟨(1 : ℤ), by simp [Subtype.ext_iff]⟩
    have hinj : Set.InjOn f (T.biUnion (orbitFinset f) : Set α) := by
      intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_biUnion] at hx hy
      obtain ⟨_, _, hxq⟩ := hx
      obtain ⟨_, _, hyq⟩ := hy
      rw [mem_orbitFinset_iff] at hxq hyq
      exact (Function.bijOn_periodicPts (f := f)).injOn hxq.1 hyq.1 hxy
    let g : {x : α // x ∈ T.biUnion (orbitFinset f)} →
        {x : α // x ∈ T.biUnion (orbitFinset f)} := fun x ↦ ⟨f x.1, hmap x.1 x.2⟩
    have hgbij : Function.Bijective g :=
      Finite.injective_iff_bijective.mp fun a b hab ↦
        Subtype.ext (hinj a.2 b.2 (congrArg Subtype.val hab))
    refine ⟨hmap, hinj, fun ⦃y⦄ hy ↦ ?_⟩
    obtain ⟨⟨x, hx⟩, hxy⟩ := hgbij.2 ⟨y, hy⟩
    exact ⟨x, hx, congrArg Subtype.val hxy⟩

private theorem sum_neg_one_pow_bijOn {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (f : α → α) :
    (by
      classical
      exact ∑ S : Finset α,
        if Set.BijOn f (S : Set α) (S : Set α) then (-1 : R) ^ S.card else 0) =
      (by
        classical
        exact if HasEvenCycles f then (2 : R) ^ cycleCount f else 0) := by
  classical
  let Q := Quotient (Equiv.Perm.SameCycle.setoid (periodicPerm f))
  have hbij : (∑ S : Finset α,
      if Set.BijOn f (S : Set α) (S : Set α) then (-1 : R) ^ S.card else 0) =
      ∑ T : Finset Q, (-1 : R) ^ (T.biUnion (orbitFinset f)).card := by
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun T _ ↦ T.biUnion (orbitFinset f)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro T _
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (bijOn_iff_biUnion f _).mpr ⟨T, rfl⟩⟩
    · intro T₁ _ T₂ _ h
      ext q
      have hne : (orbitFinset f q).Nonempty := by
        induction q using Quotient.inductionOn with
        | h x => exact ⟨x.1, mem_orbitFinset_iff.mpr ⟨x.2, rfl⟩⟩
      obtain ⟨x, hx⟩ := hne
      constructor
      · intro hq1
        have hx1 : x ∈ T₁.biUnion (orbitFinset f) := Finset.mem_biUnion.mpr ⟨q, hq1, hx⟩
        rw [h, Finset.mem_biUnion] at hx1
        obtain ⟨q', hq', hxq'⟩ := hx1
        by_contra hnq
        have hdis := orbitFinset_disjoint f (q₁ := q) (q₂ := q') (fun heq ↦ hnq (heq ▸ hq'))
        exact Finset.disjoint_left.mp hdis hx hxq'
      · intro hq2
        have hx2 : x ∈ T₂.biUnion (orbitFinset f) := Finset.mem_biUnion.mpr ⟨q, hq2, hx⟩
        rw [← h, Finset.mem_biUnion] at hx2
        obtain ⟨q', hq', hxq'⟩ := hx2
        by_contra hnq
        have hdis := orbitFinset_disjoint f (q₁ := q) (q₂ := q') (fun heq ↦ hnq (heq ▸ hq'))
        exact Finset.disjoint_left.mp hdis hx hxq'
    · intro S hS
      rw [Finset.mem_filter] at hS
      obtain ⟨T, hT⟩ := (bijOn_iff_biUnion f S).mp hS.2
      exact ⟨T, Finset.mem_univ _, hT.symm⟩
  rw [hbij]
  have hprod : ∀ T : Finset Q,
      (-1 : R) ^ (T.biUnion (orbitFinset f)).card = ∏ q ∈ T, (-1 : R) ^ (orbitFinset f q).card := by
    intro T
    rw [Finset.card_biUnion fun q₁ _ q₂ _ hne ↦ orbitFinset_disjoint f hne]
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, pow_add, Finset.prod_insert ha, ih]
  simp_rw [hprod]
  rw [← Finset.powerset_univ,
    ← Finset.prod_one_add (f := fun q : Q ↦ (-1 : R) ^ (orbitFinset f q).card) Finset.univ]
  split_ifs with hev
  · have h2 : ∀ q : Q, (1 : R) + (-1 : R) ^ (orbitFinset f q).card = 2 := by
      intro q
      induction q using Quotient.inductionOn with
      | h x =>
        rw [card_orbitFinset_eq_minimalPeriod f x.2,
          ((hasEvenCycles_def f).mp hev x.1 x.2).neg_one_pow]
        norm_num
    rw [Finset.prod_congr rfl fun q _ ↦ h2 q, Finset.prod_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, ← TauCeti.orbitCount_def, ← cycleCount_def]
  · rw [hasEvenCycles_def] at hev
    push Not at hev
    obtain ⟨x, hx, hodd⟩ := hev
    refine Finset.prod_eq_zero (Finset.mem_univ (Quotient.mk _ ⟨x, hx⟩)) ?_
    rw [card_orbitFinset_eq_minimalPeriod f hx, hodd.neg_one_pow]
    norm_num

/-- **Proposition 3.1** (`even-cycle expansion`, `(3.1)`): for a nonnegative row-stochastic matrix
`A`, `(1 - A).permanent` equals `∑ f with HasEvenCycles f, 2 ^ cycleCount f * prodMass A f`. -/
theorem even_cycle_expansion {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    [PartialOrder R] [IsOrderedRing R] {A : Matrix α α R} (hA : A ∈ Matrix.rowStochastic R α) :
    (1 - A).permanent =
      ∑ f ∈ (by classical exact Finset.univ.filter fun f : α → α ↦ HasEvenCycles f),
        (2 : R) ^ cycleCount f * prodMass A f := by
  classical
  rw [permanent_one_sub_eq_sum_powerset]
  have hpi : ∀ (S : Finset α) (π : Equiv.Perm {i : α // i ∈ S}),
      (∏ i : {i : α // i ∈ S}, A i.1 (π i).1) =
        ∑ f ∈ Finset.univ.filter (fun f : α → α ↦ ∀ i : α, (hi : i ∈ S) → f i = (π ⟨i, hi⟩).1),
          prodMass A f := by
    intro S π
    let g : α → α := fun i ↦ if hi : i ∈ S then (π ⟨i, hi⟩).1 else i
    have hg : (∏ i : {i : α // i ∈ S}, A i.1 (π i).1) = ∏ i ∈ S, A i (g i) := by
      rw [← Finset.prod_coe_sort S fun i ↦ A i (g i)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [g, i.2]
    rw [hg, ← sum_prodMass_filter_eq_prod hA S g]
    congr 1
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h i hi; simpa [g, hi] using h i hi
    · intro h i hi; simpa [g, hi] using h i hi
  simp_rw [hpi]
  have hswap : ∀ S : Finset α,
      (-1 : R) ^ S.card *
        ∑ π : Equiv.Perm {i : α // i ∈ S},
          ∑ f ∈ Finset.univ.filter (fun f : α → α ↦ ∀ i, (hi : i ∈ S) → f i = (π ⟨i, hi⟩).1),
            prodMass A f =
      ∑ f : α → α, prodMass A f *
        if Set.BijOn f (S : Set α) (S : Set α) then (-1 : R) ^ S.card else 0 := by
    intro S
    rw [Finset.mul_sum]
    have hinner : ∀ π : Equiv.Perm {i : α // i ∈ S},
        (-1 : R) ^ S.card *
          ∑ f ∈ Finset.univ.filter (fun f : α → α ↦ ∀ i, (hi : i ∈ S) → f i = (π ⟨i, hi⟩).1),
            prodMass A f =
        ∑ f : α → α, if ∀ i, (hi : i ∈ S) → f i = (π ⟨i, hi⟩).1
          then prodMass A f * (-1 : R) ^ S.card else 0 := by
      intro π
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr rfl fun f _ ↦ mul_comm _ _
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases hbij : Set.BijOn f (S : Set α) (S : Set α)
    · simp only [hbij, ↓reduceIte]
      let π₀ : Equiv.Perm {i : α // i ∈ S} :=
        Equiv.ofBijective (fun x ↦ ⟨f x.1, hbij.mapsTo x.2⟩)
          ⟨fun a b h ↦ Subtype.ext (hbij.injOn a.2 b.2 (congrArg Subtype.val h)),
           fun y ↦ by
             obtain ⟨x, hx, hxy⟩ := hbij.surjOn y.2
             exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
      have huniq : ∀ π : Equiv.Perm {i : α // i ∈ S},
          (∀ i, (hi : i ∈ S) → f i = (π ⟨i, hi⟩).1) ↔ π = π₀ := by
        intro π
        constructor
        · intro h
          ext x
          exact (h x.1 x.2).symm
        · rintro rfl i hi
          rfl
      simp_rw [huniq]
      rw [Finset.sum_ite_eq']
      simp
    · simp only [hbij, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun π _ ↦ ?_
      refine ite_eq_right_iff.mpr fun h ↦ False.elim ?_
      apply hbij
      have hmaps : Set.MapsTo f (S : Set α) (S : Set α) := fun x hx ↦ by
        rw [Finset.mem_coe, h x hx]
        exact (π ⟨x, hx⟩).2
      have hinj : Set.InjOn f (S : Set α) := fun x hx y hy hxy ↦ by
        rw [h x hx, h y hy] at hxy
        exact congrArg Subtype.val (π.injective (Subtype.ext hxy))
      let g : {x : α // x ∈ S} → {x : α // x ∈ S} := fun x ↦ ⟨f x.1, hmaps x.2⟩
      have hgbij : Function.Bijective g :=
        Finite.injective_iff_bijective.mp fun a b hab ↦
          Subtype.ext (hinj a.2 b.2 (congrArg Subtype.val hab))
      refine ⟨hmaps, hinj, fun ⦃y⦄ hy ↦ ?_⟩
      obtain ⟨⟨x, hx⟩, hxy⟩ := hgbij.2 ⟨y, hy⟩
      exact ⟨x, hx, congrArg Subtype.val hxy⟩
  simp_rw [hswap]
  rw [Finset.sum_comm]
  have hfact : ∀ f : α → α,
      (∑ S : Finset α, prodMass A f *
          if Set.BijOn f (S : Set α) (S : Set α) then (-1 : R) ^ S.card else 0) =
        prodMass A f * (if HasEvenCycles f then (2 : R) ^ cycleCount f else 0) := by
    intro f
    rw [← Finset.mul_sum]
    congr 1
    exact sum_neg_one_pow_bijOn f
  simp_rw [hfact, mul_ite, mul_zero, ← Finset.sum_filter]
  refine Finset.sum_congr rfl fun f _ ↦ mul_comm _ _

/-- **Proposition 3.1** (odd order specialization, `(3.2)`): for a nonnegative row-stochastic matrix
`A` of order `2 * k + 1`, `(1 - A).permanent = ∑ c ∈ Finset.Icc 1 k, 2 ^ c * m_c(A)`. -/
theorem even_cycle_expansion_odd {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    [PartialOrder R] [IsOrderedRing R] {k : ℕ} (hcard : Fintype.card α = 2 * k + 1)
    {A : Matrix α α R} (hA : A ∈ Matrix.rowStochastic R α) :
    (1 - A).permanent = ∑ c ∈ Finset.Icc 1 k, (2 : R) ^ c * evenCycleMass A c := by
  classical
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  rw [even_cycle_expansion hA]
  have hunion : Finset.univ.filter (fun f : α → α ↦ HasEvenCycles f) =
      (Finset.Icc 1 k).biUnion (evenCycleMaps α) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc,
      mem_evenCycleMaps_iff]
    constructor
    · intro hf
      have hc := cycleCount_mem_Icc_of_hasEvenCycles hcard hf
      rw [Finset.mem_Icc] at hc
      exact ⟨cycleCount f, hc, hf, rfl⟩
    · rintro ⟨_, _, hf, _⟩
      exact hf
  rw [hunion, Finset.sum_biUnion fun _ _ _ _ hne_c ↦ disjoint_evenCycleMaps hne_c]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [evenCycleMass_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  rw [mem_evenCycleMaps_iff] at hf
  rw [hf.2]

end EvenCycleExpansion

/-! ### 2. Lemma 3.2: Layer reduction -/

section LayerReduction

/-- **Lemma 3.2** (`layer reduction`, `(3.6)`): for a doubly stochastic matrix `A` of odd order
`2 * k + 1` (`1 ≤ k`), `(1 - A).permanent ≤ 2^(k - 1) * (M(A) + m_k(A))`. -/
theorem layer_reduction {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    [PartialOrder R] [IsOrderedRing R] {k : ℕ} (hk : 1 ≤ k) (hcard : Fintype.card α = 2 * k + 1)
    {A : Matrix α α R} (hA : A ∈ doublyStochastic R α) :
    (1 - A).permanent ≤ (2 : R) ^ (k - 1) * (totalEvenCycleMass A + evenCycleMass A k) := by
  have hrow : A ∈ Matrix.rowStochastic R α :=
    (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hA).1
  have hnonneg : ∀ i j, 0 ≤ A i j := fun i j ↦ nonneg_of_mem_doublyStochastic hA
  rw [even_cycle_expansion_odd hcard hrow, totalEvenCycleMass_eq_sum_Icc hcard]
  have hsplit : ∀ f : ℕ → R,
      (∑ c ∈ Finset.Icc 1 k, f c) = (∑ c ∈ Finset.Icc 1 (k - 1), f c) + f k := by
    intro f
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    conv_lhs => rw [hk_eq]
    rw [Finset.sum_Icc_succ_top (by omega), ← hk_eq]
  rw [hsplit (fun c ↦ (2 : R) ^ c * evenCycleMass A c), hsplit (fun c ↦ evenCycleMass A c)]
  have hle : (∑ c ∈ Finset.Icc 1 (k - 1), (2 : R) ^ c * evenCycleMass A c) ≤
      (2 : R) ^ (k - 1) * ∑ c ∈ Finset.Icc 1 (k - 1), evenCycleMass A c := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c hc ↦ ?_
    rw [Finset.mem_Icc] at hc
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by exact one_le_two) hc.2) (evenCycleMass_nonneg hnonneg c)
  have hk_pow : (2 : R) ^ k = (2 : R) ^ (k - 1) * 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
  calc
    (∑ c ∈ Finset.Icc 1 (k - 1), (2 : R) ^ c * evenCycleMass A c) +
        (2 : R) ^ k * evenCycleMass A k
      ≤ (2 : R) ^ (k - 1) * (∑ c ∈ Finset.Icc 1 (k - 1), evenCycleMass A c) +
          (2 : R) ^ (k - 1) * 2 * evenCycleMass A k := by
        rw [hk_pow]
        exact add_le_add hle le_rfl
    _ = (2 : R) ^ (k - 1) *
          ((∑ c ∈ Finset.Icc 1 (k - 1), evenCycleMass A c) + evenCycleMass A k +
            evenCycleMass A k) := by
        ring

end LayerReduction

end Papers.arxiv_2608_08933
