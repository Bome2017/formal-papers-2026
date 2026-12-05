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

import PaperLib.LinearAlgebra.Permanent.Hafnian
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import TauCeti.GroupTheory.Perm.Partition

/-!
# Top-Layer Structure and Canonical Decomposition

This module formalizes Lemma 3.3 of Section 3 of Yair Lavi, "The Maximum of $\mathrm{per}(I-A)$
in Odd Order" (`arXiv:2608.08933v1`).

## Main declarations

* `topMap`, `topMap_apply_tail`, `topMap_apply_center`, `topMap_apply_mate`,
  `topMap_apply_outside`: canonical top map built from a distinct triple `(v, u, w)` and an
  outside perfect matching `ν`.
* `periodicPts_topMap`, `topMap_mem_evenCycleMaps`, `prodMass_topMap`: cycle structure,
  `evenCycleMaps` membership, and product mass of `topMap`.
* `topMapEquiv`, `topMapEquiv_apply`: canonical bijection between top maps in `evenCycleMaps α k`
  and pairs of a distinct triple `(v, u, w)` and an outside perfect matching.
* `evenCycleMass_top_eq_sum_triple`, `evenCycleMass_top_eq_sum_diag`, `top_layer_structure`:
  Lemma 3.3 `(3.7)`, plus `evenCycleMass_top_transpose`.

## Source correspondence

Corresponds to `kim-roush-odd-order-maximum.tex`
(`arXiv:2608.08933v1`), Section 3:
* Lemma 3.3 (`(3.7)`): `evenCycleMass_top_eq_sum_diag`, `evenCycleMass_top_eq_sum_triple`,
  `top_layer_structure`.
-/

public section

namespace Papers.arxiv_2608_08933

open Matrix

/-! ### 1. Top maps and unique decomposition -/

section TopMap

/-- Construct the top map associated to an ordered triple `(v, u, w)` and an outside perfect
matching `ν` on `α \ {v, u, w}`, sending `v ↦ u`, `u ↦ w`, `w ↦ u`, and acting as `ν` outside. -/
def topMap {α : Type*} [DecidableEq α] (v u w : α)
    (ν : TauCeti.PerfectMatching {x : α // x ∉ ({v, u, w} : Finset α)}) (x : α) : α :=
  if x = v then u
  else if x = u then w
  else if x = w then u
  else if hx : x ∉ ({v, u, w} : Finset α) then (ν.val ⟨x, hx⟩).1
  else x

/-- `topMap` maps the tail vertex `v` to `u`. -/
@[simp]
theorem topMap_apply_tail {α : Type*} [DecidableEq α] (v u w : α)
    (ν : TauCeti.PerfectMatching {x : α // x ∉ ({v, u, w} : Finset α)}) :
    topMap v u w ν v = u := by
  simp [topMap]

/-- `topMap` maps the center vertex `u` to `w` when `v ≠ u`. -/
@[simp]
theorem topMap_apply_center {α : Type*} [DecidableEq α] {v u w : α} (hvu : v ≠ u)
    (ν : TauCeti.PerfectMatching {x : α // x ∉ ({v, u, w} : Finset α)}) :
    topMap v u w ν u = w := by
  simp [topMap, hvu.symm]

/-- `topMap` maps the mate vertex `w` back to `u` when `v ≠ w` and `u ≠ w`. -/
@[simp]
theorem topMap_apply_mate {α : Type*} [DecidableEq α] {v u w : α} (hvw : v ≠ w) (huw : u ≠ w)
    (ν : TauCeti.PerfectMatching {x : α // x ∉ ({v, u, w} : Finset α)}) :
    topMap v u w ν w = u := by
  simp [topMap, hvw.symm, huw.symm]

/-- Outside `{v, u, w}`, `topMap` acts by the perfect matching `ν`. -/
@[simp]
theorem topMap_apply_outside {α : Type*} [DecidableEq α] (v u w : α)
    (ν : TauCeti.PerfectMatching {x : α // x ∉ ({v, u, w} : Finset α)})
    {x : α} (hx : x ∉ ({v, u, w} : Finset α)) :
    topMap v u w ν x = (ν.val ⟨x, hx⟩).1 := by
  have hxv : x ≠ v := fun h ↦ hx (by simp [h])
  have hxu : x ≠ u := fun h ↦ hx (by simp [h])
  have hxw : x ≠ w := fun h ↦ hx (by simp [h])
  simp [topMap, hxv, hxu, hxw, hx]

/-- For a distinct triple `(v, u, w)`, `topMap v u w ν` has periodic-point set `{x | x ≠ v}`,
and every periodic point has minimal period `2`. -/
theorem periodicPts_topMap {α : Type*} [DecidableEq α] {v u w : α}
    (hvu : v ≠ u) (hvw : v ≠ w) (huw : u ≠ w)
    (ν : TauCeti.PerfectMatching {x : α // x ∉ ({v, u, w} : Finset α)}) :
    (∀ x : α, x ∈ Function.periodicPts (topMap v u w ν) ↔ x ≠ v) ∧
      ∀ x ∈ Function.periodicPts (topMap v u w ν),
        Function.minimalPeriod (topMap v u w ν) x = 2 := by
  let f := topMap v u w ν
  have hnot_v : ∀ x : α, f x ≠ v := by
    intro x
    by_cases hxv : x = v
    · subst hxv; simp [f, hvu.symm]
    · by_cases hxu : x = u
      · subst hxu; simp [f, hvu, hvw.symm]
      · by_cases hxw : x = w
        · subst hxw; simp [f, hvw, huw, hvu.symm]
        · have hx : x ∉ ({v, u, w} : Finset α) := by simp [hxv, hxu, hxw]
          dsimp [f]
          rw [topMap_apply_outside v u w ν hx]
          intro heq
          have hv_mem := (ν.val ⟨x, hx⟩).2
          rw [heq] at hv_mem
          exact hv_mem (by simp)
  have hper_iff : ∀ x : α, x ∈ Function.periodicPts f ↔ x ≠ v := by
    intro x
    constructor
    · intro hx heq
      subst heq
      obtain ⟨y, hy⟩ := Function.periodicPts_subset_range hx
      exact hnot_v y hy
    · intro hxv
      refine Function.mk_mem_periodicPts (n := 2) (by decide) ?_
      rw [Function.IsPeriodicPt, Function.IsFixedPt]
      change f (f x) = x
      by_cases hxu : x = u
      · subst hxu; simp [f, hvu, hvw, huw]
      · by_cases hxw : x = w
        · subst hxw; simp [f, hvu, hvw, huw]
        · have hx : x ∉ ({v, u, w} : Finset α) := by simp [hxv, hxu, hxw]
          have h1 : f x = (ν.val ⟨x, hx⟩).1 := topMap_apply_outside v u w ν hx
          have hnx : (ν.val ⟨x, hx⟩).1 ∉ ({v, u, w} : Finset α) := (ν.val ⟨x, hx⟩).2
          change topMap v u w ν (f x) = x
          rw [h1, topMap_apply_outside v u w ν hnx]
          exact congrArg Subtype.val (ν.apply_apply ⟨x, hx⟩)
  have hmin : ∀ x ∈ Function.periodicPts f, Function.minimalPeriod f x = 2 := by
    intro x hx
    have hxv : x ≠ v := (hper_iff x).mp hx
    refine Function.minimalPeriod_eq_prime (p := 2) ?_ ?_
    · rw [Function.IsPeriodicPt, Function.IsFixedPt]
      change f (f x) = x
      by_cases hxu : x = u
      · subst hxu; simp [f, hvu, hvw, huw]
      · by_cases hxw : x = w
        · subst hxw; simp [f, hvu, hvw, huw]
        · have hx' : x ∉ ({v, u, w} : Finset α) := by simp [hxv, hxu, hxw]
          dsimp [f]
          rw [topMap_apply_outside v u w ν hx', topMap_apply_outside v u w ν (ν.val ⟨x, hx'⟩).2]
          exact congrArg Subtype.val (ν.apply_apply ⟨x, hx'⟩)
    · rw [Function.IsFixedPt]
      by_cases hxu : x = u
      · subst hxu; simp [f, hvu, huw.symm]
      · by_cases hxw : x = w
        · subst hxw; simp [f, hvw, huw]
        · have hx' : x ∉ ({v, u, w} : Finset α) := by simp [hxv, hxu, hxw]
          dsimp [f]
          rw [topMap_apply_outside v u w ν hx']
          intro heq
          exact ν.apply_ne ⟨x, hx'⟩ (Subtype.ext heq)
  exact ⟨hper_iff, hmin⟩

/-- When `(v, u, w) ∈ distinctTriples α`, `topMap v u w ν` belongs to `evenCycleMaps α k` when
`Fintype.card α = 2 * k + 1`. -/
theorem topMap_mem_evenCycleMaps {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hcard : Fintype.card α = 2 * k + 1) {p : α × α × α} (hp : p ∈ distinctTriples α)
    (ν : TauCeti.PerfectMatching {x : α // x ∉ ({p.1, p.2.1, p.2.2} : Finset α)}) :
    topMap p.1 p.2.1 p.2.2 ν ∈ evenCycleMaps α k := by
  classical
  rcases p with ⟨v, u, w⟩
  rw [mem_distinctTriples_iff] at hp
  rcases hp with ⟨hvu, hvw, huw⟩
  obtain ⟨hper_iff, hmin⟩ := periodicPts_topMap hvu hvw huw ν
  let f := topMap v u w ν
  have hev : HasEvenCycles f := (hasEvenCycles_def f).mpr fun x hx ↦ by rw [hmin x hx]; decide
  have hcard_per : Fintype.card {x : α // x ∈ Function.periodicPts f} = 2 * k := by
    have heq : {x : α // x ∈ Function.periodicPts f} ≃ {x : α // ¬x = v} :=
      Equiv.subtypeEquivRight hper_iff
    rw [Fintype.card_congr heq, Fintype.card_subtype_compl,
      Fintype.card_unique (α := {x : α // x = v}), hcard]
    omega
  have hsum_full : (periodicPerm f).fullCycleType.sum = 2 * k := by
    rw [Equiv.Perm.sum_fullCycleType, hcard_per]
  let Q := Quotient (Equiv.Perm.SameCycle.setoid (periodicPerm f))
  let len : Q → ℕ := Quotient.lift (Function.minimalPeriod (periodicPerm f)) fun _ _ _ ↦ by
    rw [minimalPeriod_periodicPerm, minimalPeriod_periodicPerm, hmin _ (Subtype.coe_prop _),
      hmin _ (Subtype.coe_prop _)]
  have hmap : (periodicPerm f).fullCycleType = (Finset.univ : Finset Q).val.map len :=
    Equiv.Perm.fullCycleType_eq_map_univ (σ := periodicPerm f) (Equiv.refl Q) (fun _ ↦ rfl)
  have hall2 : ∀ m ∈ (periodicPerm f).fullCycleType, m = 2 := by
    intro m hm
    rw [hmap, Multiset.mem_map] at hm
    obtain ⟨q, _, rfl⟩ := hm
    induction q using Quotient.inductionOn with
    | h x =>
      change Function.minimalPeriod (periodicPerm f) x = 2
      rw [minimalPeriod_periodicPerm, hmin x.1 x.2]
  have h2card : 2 * (periodicPerm f).fullCycleType.card = 2 * k := by
    have hconst : (periodicPerm f).fullCycleType =
        Multiset.replicate (periodicPerm f).fullCycleType.card 2 :=
      Multiset.eq_replicate_of_mem hall2
    have := congrArg Multiset.sum hconst
    rw [Multiset.sum_replicate, smul_eq_mul, mul_comm, hsum_full] at this
    exact this.symm
  have hcc : cycleCount f = k := by
    have hcard_q : (periodicPerm f).fullCycleType.card = cycleCount f := by
      rw [hmap, Multiset.card_map, Finset.card_val, Finset.card_univ, cycleCount_def,
        TauCeti.orbitCount_def, Nat.card_eq_fintype_card]
    omega
  exact mem_evenCycleMaps_iff.mpr ⟨hev, hcc⟩

/-- Product mass of `topMap p.1 p.2.1 p.2.2 ν` for a distinct triple `p = (v, u, w)`. -/
theorem prodMass_topMap {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    (A : Matrix α α R) {p : α × α × α} (hp : p ∈ distinctTriples α)
    (ν : TauCeti.PerfectMatching {x : α // x ∉ ({p.1, p.2.1, p.2.2} : Finset α)}) :
    prodMass A (topMap p.1 p.2.1 p.2.2 ν) =
      A p.1 p.2.1 * A p.2.1 p.2.2 * A p.2.2 p.2.1 *
        ∏ x : {x : α // x ∉ ({p.1, p.2.1, p.2.2} : Finset α)}, A x.1 (ν.val x).1 := by
  rcases p with ⟨v, u, w⟩
  rw [mem_distinctTriples_iff] at hp
  rcases hp with ⟨hvu, hvw, huw⟩
  let S : Finset α := {v, u, w}
  rw [prodMass_def, ← Finset.prod_mul_prod_compl S (fun x ↦ A x (topMap v u w ν x))]
  have hv_notin : v ∉ ({u, w} : Finset α) := by simp [hvu, hvw]
  have hu_notin : u ∉ ({w} : Finset α) := by simp [huw]
  have hS : (∏ x ∈ S, A x (topMap v u w ν x)) = A v u * A u w * A w u := by
    simp only [S, Finset.prod_insert hv_notin, Finset.prod_insert hu_notin, Finset.prod_singleton,
      topMap_apply_tail, topMap_apply_center hvu, topMap_apply_mate hvw huw]
    ring
  have hSc : (∏ x ∈ Sᶜ, A x (topMap v u w ν x)) =
      ∏ x : {x : α // x ∉ S}, A x.1 (ν.val x).1 := by
    rw [← Finset.prod_coe_sort Sᶜ (fun x ↦ A x (topMap v u w ν x))]
    let e : {x : α // x ∉ S} ≃ {x : α // x ∈ Sᶜ} :=
      Equiv.subtypeEquivRight fun x ↦ by simp
    symm
    refine Fintype.prod_equiv e _ _ fun x ↦ ?_
    simp [e, topMap_apply_outside v u w ν x.2]
  rw [hS, hSc]

private theorem minimalPeriod_periodicPerm_sameCycle {β : Type*} [Finite β]
    {σ : Equiv.Perm β} {x y : β} (h : σ.SameCycle x y) :
    Function.minimalPeriod σ x = Function.minimalPeriod σ y := by
  have hper : ∀ z : β, z ∈ Function.periodicPts σ := by
    rw [← Set.eq_univ_iff_forall]
    exact Function.injective_iff_periodicPts_eq_univ.mp σ.injective
  have hstep : ∀ z : β, Function.minimalPeriod σ (σ z) = Function.minimalPeriod σ z :=
    fun z ↦ Function.minimalPeriod_apply (hper z)
  have hinv : ∀ z : β, Function.minimalPeriod σ (σ⁻¹ z) = Function.minimalPeriod σ z :=
    fun z ↦ by simpa using (hstep (σ⁻¹ z)).symm
  obtain ⟨k, rfl⟩ := h
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have hk : ((σ ^ ((i : ℤ) + 1)) x) = σ ((σ ^ (i : ℤ)) x) := by
      rw [add_comm, _root_.zpow_add, zpow_one, Equiv.Perm.mul_apply]
    rw [hk, hstep, ih]
  | pred i ih =>
    have hk : ((σ ^ (-(i : ℤ) - 1)) x) = σ⁻¹ ((σ ^ (-(i : ℤ))) x) := by
      rw [sub_eq_add_neg, add_comm, _root_.zpow_add, _root_.zpow_neg_one, Equiv.Perm.mul_apply]
    rw [hk, hinv, ih]

/-- Every top map `f ∈ evenCycleMaps α k` (`Fintype.card α = 2 * k + 1`) decomposes uniquely as
`topMap v u w ν` for a distinct triple `(v, u, w)` and an outside perfect matching `ν`. -/
noncomputable def topMapEquiv {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hcard : Fintype.card α = 2 * k + 1) :
    (Σ p : {p : α × α × α // p ∈ distinctTriples α},
        TauCeti.PerfectMatching {x : α // x ∉ ({p.1.1, p.1.2.1, p.1.2.2} : Finset α)}) ≃
      {f : α → α // f ∈ evenCycleMaps α k} := by
  classical
  let toFun : (Σ p : {p : α × α × α // p ∈ distinctTriples α},
      TauCeti.PerfectMatching {x : α // x ∉ ({p.1.1, p.1.2.1, p.1.2.2} : Finset α)}) →
      {f : α → α // f ∈ evenCycleMaps α k} :=
    fun x ↦ ⟨topMap x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.2, topMap_mem_evenCycleMaps hcard x.1.2 x.2⟩
  refine Equiv.ofBijective toFun ⟨?_, ?_⟩
  · rintro ⟨⟨⟨v₁, u₁, w₁⟩, hp₁⟩, ν₁⟩ ⟨⟨⟨v₂, u₂, w₂⟩, hp₂⟩, ν₂⟩ heq
    have hf : topMap v₁ u₁ w₁ ν₁ = topMap v₂ u₂ w₂ ν₂ := congrArg Subtype.val heq
    rw [mem_distinctTriples_iff] at hp₁ hp₂
    obtain ⟨hper₁, _⟩ := periodicPts_topMap hp₁.1 hp₁.2.1 hp₁.2.2 ν₁
    obtain ⟨hper₂, _⟩ := periodicPts_topMap hp₂.1 hp₂.2.1 hp₂.2.2 ν₂
    have hv : v₁ = v₂ := by
      by_contra hne
      have : v₂ ∈ Function.periodicPts (topMap v₁ u₁ w₁ ν₁) := (hper₁ v₂).mpr (Ne.symm hne)
      rw [hf] at this
      exact (hper₂ v₂).mp this rfl
    subst hv
    have hu : u₁ = u₂ := by
      have := congrFun hf v₁
      simpa [topMap_apply_tail] using this
    subst hu
    have hw : w₁ = w₂ := by
      have := congrFun hf u₁
      simpa [topMap_apply_center hp₁.1, topMap_apply_center hp₂.1] using this
    subst hw
    congr 1
    apply Subtype.ext
    ext x
    have := congrFun hf x.1
    rwa [topMap_apply_outside v₁ u₁ w₁ ν₁ x.2, topMap_apply_outside v₁ u₁ w₁ ν₂ x.2] at this
  · rintro ⟨f, hf⟩
    rw [mem_evenCycleMaps_iff] at hf
    rcases hf with ⟨hev, hcc⟩
    let σ := periodicPerm f
    let Q := Quotient (Equiv.Perm.SameCycle.setoid σ)
    let len : Q → ℕ := Quotient.lift (Function.minimalPeriod σ) fun _ _ h ↦
      minimalPeriod_periodicPerm_sameCycle h
    have hmap : σ.fullCycleType = (Finset.univ : Finset Q).val.map len :=
      Equiv.Perm.fullCycleType_eq_map_univ (σ := σ) (Equiv.refl Q) (fun _ ↦ rfl)
    have hcard_full : σ.fullCycleType.card = k := by
      rw [hmap, Multiset.card_map, Finset.card_val, Finset.card_univ, ← Nat.card_eq_fintype_card,
        ← TauCeti.orbitCount_def, ← cycleCount_def, hcc]
    have hev_parts : ∀ m ∈ σ.fullCycleType, Even m ∧ 2 ≤ m := by
      intro m hm
      rw [hmap, Multiset.mem_map] at hm
      obtain ⟨q, _, rfl⟩ := hm
      induction q using Quotient.inductionOn with
      | h x =>
        change Even (Function.minimalPeriod σ x) ∧ 2 ≤ Function.minimalPeriod σ x
        have hpos : 0 < Function.minimalPeriod σ x := by
          rw [minimalPeriod_periodicPerm]
          exact Function.minimalPeriod_pos_of_mem_periodicPts x.2
        have hxev : Even (Function.minimalPeriod σ x) := by
          rw [minimalPeriod_periodicPerm]
          exact (hasEvenCycles_def f).mp hev x.1 x.2
        obtain ⟨r, hr⟩ := hxev
        exact ⟨⟨r, hr⟩, by omega⟩
    have hdvd2 : 2 ∣ σ.fullCycleType.sum :=
      Multiset.dvd_sum fun m hm ↦ (hev_parts m hm).1.two_dvd
    have h2k_le : 2 * k ≤ Fintype.card {x : α // x ∈ Function.periodicPts f} := by
      have h := two_mul_cycleCount_le_card_periodicPts hev
      rwa [hcc, Nat.card_eq_fintype_card] at h
    have hle_n : Fintype.card {x : α // x ∈ Function.periodicPts f} ≤ 2 * k + 1 := by
      rw [← hcard]
      exact Fintype.card_subtype_le _
    have hcard_per : Fintype.card {x : α // x ∈ Function.periodicPts f} = 2 * k := by
      rw [← Equiv.Perm.sum_fullCycleType σ] at h2k_le hle_n ⊢
      obtain ⟨r, hr⟩ := hdvd2
      omega
    have hsum_full : σ.fullCycleType.sum = 2 * k := by
      rw [Equiv.Perm.sum_fullCycleType, hcard_per]
    have hall2 : ∀ m ∈ σ.fullCycleType, m = 2 := by
      intro m hm
      by_contra hne
      have hm2 := (hev_parts m hm).2
      have hm3 : 3 ≤ m := by omega
      have hrest : 2 * (k - 1) ≤ (σ.fullCycleType.erase m).sum := by
        have hlen : (σ.fullCycleType.erase m).card = k - 1 := by
          rw [Multiset.card_erase_of_mem hm, hcard_full]
          exact Nat.pred_eq_sub_one
        have hle2 : (σ.fullCycleType.erase m).card • 2 ≤ (σ.fullCycleType.erase m).sum :=
          Multiset.card_nsmul_le_sum fun r hr ↦
            (hev_parts r (Multiset.mem_of_mem_erase hr)).2
        rw [hlen, smul_eq_mul, mul_comm] at hle2
        exact hle2
      have hsum_eq : σ.fullCycleType.sum = m + (σ.fullCycleType.erase m).sum := by
        conv_lhs => rw [← Multiset.cons_erase hm, Multiset.sum_cons]
      omega
    have hmin2 : ∀ x ∈ Function.periodicPts f, Function.minimalPeriod f x = 2 := by
      intro x hx
      have hmem : Function.minimalPeriod σ ⟨x, hx⟩ ∈ σ.fullCycleType := by
        rw [hmap, Multiset.mem_map]
        exact ⟨Quotient.mk _ ⟨x, hx⟩, Finset.mem_univ _, rfl⟩
      rw [← minimalPeriod_periodicPerm f ⟨x, hx⟩]
      exact hall2 _ hmem
    have hinv2 : ∀ x ∈ Function.periodicPts f, f (f x) = x ∧ f x ≠ x := by
      intro x hx
      have hm2 := hmin2 x hx
      constructor
      · have := Function.iterate_minimalPeriod (f := f) (x := x)
        rwa [hm2, Function.iterate_succ_apply', Function.iterate_one] at this
      · intro hfix
        have : Function.minimalPeriod f x = 1 :=
          Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix
        omega
    let nonPer := Finset.univ.filter fun x : α ↦ x ∉ Function.periodicPts f
    have hnonPer_card : nonPer.card = 1 := by
      have hsum_cards := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun x : α ↦ x ∈ Function.periodicPts f)
      have hper_card :
          (Finset.univ.filter fun x : α ↦ x ∈ Function.periodicPts f).card = 2 * k := by
        rwa [Fintype.card_subtype] at hcard_per
      have hcompl : nonPer = Finset.univ.filter fun x : α ↦ ¬x ∈ Function.periodicPts f := rfl
      rw [← hcompl, Finset.card_univ, hcard] at hsum_cards
      omega
    obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hnonPer_card
    have hv_not : v ∉ Function.periodicPts f := by
      have hv_mem : v ∈ nonPer := by rw [hv_eq]; exact Finset.mem_singleton_self v
      exact (Finset.mem_filter.mp hv_mem).2
    have hper_iff : ∀ x : α, x ∈ Function.periodicPts f ↔ x ≠ v := by
      intro x
      constructor
      · intro hx hxv; subst hxv; exact hv_not hx
      · intro hxv
        by_contra hnot
        have hx_mem : x ∈ nonPer := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
        rw [hv_eq, Finset.mem_singleton] at hx_mem
        exact hxv hx_mem
    let u := f v
    have huv : v ≠ u := by
      intro heq
      apply hv_not
      refine Function.mk_mem_periodicPts (n := 1) one_pos ?_
      rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_one]
      exact heq.symm
    have hu_per : u ∈ Function.periodicPts f := (hper_iff u).mpr huv.symm
    let w := f u
    have huw : u ≠ w := ((hinv2 u hu_per).2).symm
    have hfwu : f w = u := (hinv2 u hu_per).1
    have hw_per : w ∈ Function.periodicPts f :=
      (Function.bijOn_periodicPts (f := f)).mapsTo hu_per
    have hvw : v ≠ w := ((hper_iff w).mp hw_per).symm
    have hp_mem : (v, u, w) ∈ distinctTriples α :=
      mem_distinctTriples_iff.mpr ⟨huv, hvw, huw⟩
    have hout_mem : ∀ x : {x : α // x ∉ ({v, u, w} : Finset α)},
        f x.1 ∉ ({v, u, w} : Finset α) := by
      intro x
      have hx_ne : x.1 ≠ v ∧ x.1 ≠ u ∧ x.1 ≠ w := by
        have := x.2
        simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using this
      have hx_per : x.1 ∈ Function.periodicPts f := (hper_iff x.1).mpr hx_ne.1
      have hfx_per : f x.1 ∈ Function.periodicPts f :=
        (Function.bijOn_periodicPts (f := f)).mapsTo hx_per
      have hfx_v : f x.1 ≠ v := (hper_iff (f x.1)).mp hfx_per
      have hfx_u : f x.1 ≠ u := fun h ↦ by
        have := congrArg f h
        rw [(hinv2 x.1 hx_per).1] at this
        exact hx_ne.2.2 this
      have hfx_w : f x.1 ≠ w := fun h ↦ by
        have := congrArg f h
        rw [(hinv2 x.1 hx_per).1, hfwu] at this
        exact hx_ne.2.1 this
      simp [hfx_v, hfx_u, hfx_w]
    let g : {x : α // x ∉ ({v, u, w} : Finset α)} → {x : α // x ∉ ({v, u, w} : Finset α)} :=
      fun x ↦ ⟨f x.1, hout_mem x⟩
    have hg_inv : Function.Involutive g := fun x ↦ Subtype.ext <| by
      have hx_ne : x.1 ≠ v := fun h ↦ x.2 (by simp [h])
      exact (hinv2 x.1 ((hper_iff x.1).mpr hx_ne)).1
    have hg_ne : ∀ x, g x ≠ x := fun x heq ↦ by
      have hx_ne : x.1 ≠ v := fun h ↦ x.2 (by simp [h])
      exact (hinv2 x.1 ((hper_iff x.1).mpr hx_ne)).2 (congrArg Subtype.val heq)
    let ν := TauCeti.PerfectMatching.ofInvolutive hg_inv hg_ne
    refine ⟨⟨⟨(v, u, w), hp_mem⟩, ν⟩, Subtype.ext ?_⟩
    ext x
    dsimp [toFun]
    by_cases hxv : x = v
    · subst hxv; simp [u]
    · by_cases hxu : x = u
      · subst hxu; simp [huv, w]
      · by_cases hxw : x = w
        · subst hxw; simp [hvw, huw, hfwu]
        · have hx : x ∉ ({v, u, w} : Finset α) := by simp [hxv, hxu, hxw]
          rw [topMap_apply_outside v u w ν hx]
          simp [ν, g]

/-- Forward evaluation of `topMapEquiv` on the underlying map `α → α`. -/
@[simp]
theorem topMapEquiv_apply {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hcard : Fintype.card α = 2 * k + 1)
    (x : Σ p : {p : α × α × α // p ∈ distinctTriples α},
      TauCeti.PerfectMatching {x : α // x ∉ ({p.1.1, p.1.2.1, p.1.2.2} : Finset α)}) :
    ((topMapEquiv hcard x : {f : α → α // f ∈ evenCycleMaps α k}) : α → α) =
      topMap x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.2 := by
  rfl

end TopMap

/-! ### 2. Lemma 3.3: Top-layer structure formulas -/

section TopLayer

/-- **Lemma 3.3** (triple-sum expansion in `(3.7)`): for any matrix `A` on `2 * k + 1` vertices,
`m_k(A) = ∑ (v, u, w) distinct, A v u * A u w * A w u * H_{\{v, u, w\}}(A)`. -/
theorem evenCycleMass_top_eq_sum_triple {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    {k : ℕ} (hcard : Fintype.card α = 2 * k + 1) (A : Matrix α α R) :
    evenCycleMass A k =
      ∑ p ∈ distinctTriples α,
        A p.1 p.2.1 * A p.2.1 p.2.2 * A p.2.2 p.2.1 *
          mutualPairHafnian A {p.1, p.2.1, p.2.2} := by
  rw [evenCycleMass_def, ← Finset.sum_coe_sort (evenCycleMaps α k)]
  rw [← Fintype.sum_equiv (topMapEquiv hcard) _ (fun f ↦ prodMass A f.1) (fun _ ↦ rfl)]
  rw [Fintype.sum_sigma]
  simp_rw [topMapEquiv_apply]
  have hterm : ∀ p : {p : α × α × α // p ∈ distinctTriples α},
      (∑ ν : TauCeti.PerfectMatching {x : α // x ∉ ({p.1.1, p.1.2.1, p.1.2.2} : Finset α)},
        prodMass A (topMap p.1.1 p.1.2.1 p.1.2.2 ν)) =
      A p.1.1 p.1.2.1 * A p.1.2.1 p.1.2.2 * A p.1.2.2 p.1.2.1 *
        mutualPairHafnian A {p.1.1, p.1.2.1, p.1.2.2} := by
    intro p
    simp_rw [prodMass_topMap A p.2, ← Finset.mul_sum, ← mutualPairHafnian_eq_sum]
  simp_rw [hterm]
  exact Finset.sum_coe_sort (distinctTriples α) fun p ↦
    A p.1 p.2.1 * A p.2.1 p.2.2 * A p.2.2 p.2.1 * mutualPairHafnian A {p.1, p.2.1, p.2.2}

private def distinctTriplesSigmaEquiv (α : Type*) :
    ((v : α) × (u : {u : α // u ≠ v}) × {w : {x : α // x ≠ v} // w ≠ u}) ≃
      {p : α × α × α // p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2} where
  toFun t := ⟨(t.1, t.2.1.1, t.2.2.1.1),
    ⟨t.2.1.2.symm, t.2.2.1.2.symm, fun h ↦ t.2.2.2 (Subtype.ext h.symm)⟩⟩
  invFun p := ⟨p.1.1, ⟨p.1.2.1, p.2.1.symm⟩,
    ⟨⟨p.1.2.2, p.2.2.1.symm⟩, fun h ↦ p.2.2.2 (congrArg Subtype.val h).symm⟩⟩
  left_inv t := by rcases t with ⟨v, ⟨u, huv⟩, ⟨⟨w, hvw⟩, hwu⟩⟩; rfl
  right_inv p := by rcases p with ⟨⟨v, u, w⟩, h⟩; rfl

/-- **Lemma 3.3** (diagonal-complement expansion in `(3.7)`): for a row-stochastic matrix `A` on
`2 * k + 1` vertices, `m_k(A) = ∑ v, (1 - A v v) * H_{\{v\}}(A)`. -/
theorem evenCycleMass_top_eq_sum_diag {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    [PartialOrder R] [IsOrderedRing R] {k : ℕ} (hcard : Fintype.card α = 2 * k + 1)
    {A : Matrix α α R} (hA : A ∈ Matrix.rowStochastic R α) :
    evenCycleMass A k = ∑ v : α, (1 - A v v) * mutualPairHafnian A {v} := by
  have hrow : ∀ v : α, 1 - A v v = ∑ u : {u : α // u ≠ v}, A v u.1 := by
    intro v
    have hsum := Matrix.sum_row_of_mem_rowStochastic hA v
    rw [← Finset.sum_erase_add Finset.univ (fun u ↦ A v u) (Finset.mem_univ v),
      ← Finset.sum_coe_sort (Finset.univ.erase v) (fun u ↦ A v u)] at hsum
    let e : {u : α // u ≠ v} ≃ {u : α // u ∈ Finset.univ.erase v} :=
      Equiv.subtypeEquivRight fun u ↦ by simp
    have he : ∑ u : {u : α // u ∈ Finset.univ.erase v}, A v u.1 =
        ∑ u : {u : α // u ≠ v}, A v u.1 :=
      (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
    rw [he] at hsum
    linear_combination -hsum
  have hfib : ∀ (v : α) (u : {u : α // u ≠ v}),
      mutualPairHafnian A {v} =
        ∑ w : {w : {x : α // x ≠ v} // w ≠ u},
          A u.1 w.1.1 * A w.1.1 u.1 * mutualPairHafnian A {v, u.1, w.1.1} := by
    intro v u
    let W : Matrix {x : α // x ≠ v} {x : α // x ≠ v} R :=
      (symmProd A).submatrix Subtype.val Subtype.val
    have hW : W.IsSymm := (symmProd_isSymm A).submatrix Subtype.val
    have h1 : mutualPairHafnian A {v} = W.hafnian := by
      rw [mutualPairHafnian_def]
      refine Matrix.hafnian_congr (Equiv.subtypeEquivRight fun _ ↦ by simp) hW ?_
      intro i j
      rfl
    rw [h1, Matrix.hafnian_eq_sum_fiber hW u]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hsymm_entry : W u w.1 = A u.1 w.1.1 * A w.1.1 u.1 := by
      simp [W, symmProd_apply]
    rw [hsymm_entry]
    congr 1
    let e : {x : {y : α // y ≠ v} // x ≠ u ∧ x ≠ w.1} ≃
        {x : α // x ∉ ({v, u.1, w.1.1} : Finset α)} :=
      { toFun := fun x ↦ ⟨x.1.1, by
          have hx1 : x.1.1 ≠ v := x.1.2
          have hx2 : x.1.1 ≠ u.1 := fun h ↦ x.2.1 (Subtype.ext h)
          have hx3 : x.1.1 ≠ w.1.1 := fun h ↦ x.2.2 (Subtype.ext h)
          simp [hx1, hx2, hx3]⟩
        invFun := fun x ↦
          have hx : x.1 ≠ v ∧ x.1 ≠ u.1 ∧ x.1 ≠ w.1.1 := by
            simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using x.2
          ⟨⟨x.1, hx.1⟩, fun h ↦ hx.2.1 (congrArg Subtype.val h),
            fun h ↦ hx.2.2 (congrArg Subtype.val h)⟩
        left_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [mutualPairHafnian_def]
    refine Matrix.hafnian_congr e ((symmProd_isSymm A).submatrix Subtype.val) ?_
    intro i j
    rfl
  calc
    evenCycleMass A k
        = ∑ p ∈ distinctTriples α,
            A p.1 p.2.1 * A p.2.1 p.2.2 * A p.2.2 p.2.1 *
              mutualPairHafnian A {p.1, p.2.1, p.2.2} :=
          evenCycleMass_top_eq_sum_triple hcard A
    _ = ∑ p : {p : α × α × α // p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2},
          A p.1.1 p.1.2.1 * A p.1.2.1 p.1.2.2 * A p.1.2.2 p.1.2.1 *
            mutualPairHafnian A {p.1.1, p.1.2.1, p.1.2.2} := by
          rw [← Finset.sum_coe_sort (distinctTriples α)]
          refine Fintype.sum_equiv
            (Equiv.subtypeEquivRight fun _ ↦ mem_distinctTriples_iff) _ _ fun _ ↦ rfl
    _ = ∑ t : (v : α) × (u : {u : α // u ≠ v}) × {w : {x : α // x ≠ v} // w ≠ u},
          A t.1 t.2.1.1 * (A t.2.1.1 t.2.2.1.1 * A t.2.2.1.1 t.2.1.1 *
            mutualPairHafnian A {t.1, t.2.1.1, t.2.2.1.1}) := by
          symm
          refine Fintype.sum_equiv (distinctTriplesSigmaEquiv α) _ _ fun t ↦ ?_
          simp only [distinctTriplesSigmaEquiv, Equiv.coe_fn_mk]
          ring
    _ = ∑ v : α, ∑ u : {u : α // u ≠ v}, A v u.1 * mutualPairHafnian A {v} := by
          simp_rw [Fintype.sum_sigma, ← Finset.mul_sum, ← hfib]
    _ = ∑ v : α, (1 - A v v) * mutualPairHafnian A {v} := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [← Finset.sum_mul, ← hrow v]

/-- **Lemma 3.3** (`top-layer structure`, `(3.7)`): for a row-stochastic matrix `A` of odd order
`2 * k + 1`, `m_k(A) = ∑ v, (1 - A v v) * H_{\{v\}}(A) = ∑ (v, u, w) distinct, ...`. -/
theorem top_layer_structure {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    [PartialOrder R] [IsOrderedRing R] {k : ℕ} (hcard : Fintype.card α = 2 * k + 1)
    {A : Matrix α α R} (hA : A ∈ Matrix.rowStochastic R α) :
    evenCycleMass A k = ∑ v : α, (1 - A v v) * mutualPairHafnian A {v} ∧
      (∑ v : α, (1 - A v v) * mutualPairHafnian A {v}) =
        ∑ p ∈ distinctTriples α,
          A p.1 p.2.1 * A p.2.1 p.2.2 * A p.2.2 p.2.1 *
            mutualPairHafnian A {p.1, p.2.1, p.2.2} := by
  have h1 := evenCycleMass_top_eq_sum_diag hcard hA
  have h2 := evenCycleMass_top_eq_sum_triple hcard A
  exact ⟨h1, h1.symm.trans h2⟩

/-- For a doubly stochastic matrix `A` of odd order `2 * k + 1`, `m_k(Aᵀ) = m_k(A)`. -/
@[simp]
theorem evenCycleMass_top_transpose {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    [PartialOrder R] [IsOrderedRing R] {k : ℕ} (hcard : Fintype.card α = 2 * k + 1)
    {A : Matrix α α R} (hA : A ∈ doublyStochastic R α) :
    evenCycleMass Aᵀ k = evenCycleMass A k := by
  have hrowA : A ∈ Matrix.rowStochastic R α :=
    (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hA).1
  have hrowAT : Aᵀ ∈ Matrix.rowStochastic R α :=
    (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp
      (transpose_mem_doublyStochastic_iff.mpr hA)).1
  rw [evenCycleMass_top_eq_sum_diag hcard hrowAT, evenCycleMass_top_eq_sum_diag hcard hrowA]
  simp [Matrix.transpose_apply, mutualPairHafnian_transpose]

end TopLayer

end Papers.arxiv_2608_08933
