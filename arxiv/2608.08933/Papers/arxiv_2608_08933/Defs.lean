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

public import PaperLib.LinearAlgebra.Permanent.Hafnian
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.FinCases
import TauCeti.GroupTheory.Perm.Partition

/-!
# Definitions for the Odd-Order Permanent Maximum

This module introduces the paper-specific definitions and basic identities from Sections 1, 2,
and 4 of Yair Lavi, "The Maximum of $\mathrm{per}(I-A)$ in Odd Order" (`arXiv:2608.08933v1`),
expressed on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

* `prodMass`, `sum_prodMass_eq_one`, `sum_prodMass_filter_eq_prod`: product mass `\mu_A(f)`
  and total mass one for row-stochastic matrices.
* `periodicPerm`, `cycleCount`, `HasEvenCycles`, `evenCycleMaps`, `evenCycleMass`,
  `totalEvenCycleMass`: functional-digraph cycle statistics, even-cycle families `\mathcal E_c`,
  layer masses `m_c(A)`, and total even-cycle mass `M(A)`.
* `symmProd`, `mutualPairHafnian`, `distinctTriples`: symmetric Hadamard product `C(A) = A ⊙ Aᵀ`
  and outside-pair hafnians `H_S(A)`.
* `threeTwoPermMaps`, `threeCycleMass`: permutation maps `\mathcal Q_3` of cycle type
  `(3, 2, ..., 2)` and their total mass `Q_3(A)`.
* `j3MinusI3Half`, `p2Matrix`, `aStar`, `aStar_mem_doublyStochastic`: the Kim--Roush extremizer
  `A_★ = (1 / 2)(J_3 - I_3) ⊕ P_2^{⊕(k-1)}`.

## Source correspondence

Corresponds to `kim-roush-odd-order-maximum.tex`
(`arXiv:2608.08933v1`):
* Equation `(1.2)`: `p2Matrix`, `aStar`, `aStar_eq_reindex_fromBlocks`,
  `aStar_mem_doublyStochastic`.
* Equations `(2.1)`--`(2.2)`: `prodMass`, `sum_prodMass_eq_one`.
* Equation `(2.3)`: `cycleCount`, `HasEvenCycles`, `evenCycleMaps`, `evenCycleMass`,
  `totalEvenCycleMass`, `totalEvenCycleMass_nonneg`, `totalEvenCycleMass_le_one`.
* Equations `(2.5)`--`(2.6)`: `symmProd`, `mutualPairHafnian`.
* Equation `(4.1)`: `threeTwoPermMaps`, `threeCycleMass`.
-/

public section

namespace Papers.arxiv_2608_08933

open Matrix

/-! ### 1. Product mass of maps -/

section ProdMass

/-- The product mass `μ_A(f) = ∏ i, A i (f i)` of a map `f : α → α` relative to a matrix
`A : Matrix α α R`. -/
def prodMass {α R : Type*} [Fintype α] [CommSemiring R] (A : Matrix α α R) (f : α → α) : R :=
  ∏ i : α, A i (f i)

/-- Definitional expansion of `prodMass`. -/
theorem prodMass_def {α R : Type*} [Fintype α] [CommSemiring R]
    (A : Matrix α α R) (f : α → α) :
    prodMass A f = ∏ i : α, A i (f i) := by
  rfl

/-- Product mass is nonnegative when all matrix entries are nonnegative. -/
theorem prodMass_nonneg {α R : Type*} [Fintype α] [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {A : Matrix α α R} (hA : ∀ i j, 0 ≤ A i j) (f : α → α) :
    0 ≤ prodMass A f := by
  rw [prodMass_def]
  exact Finset.prod_nonneg fun i _ ↦ hA i (f i)

/-- Product mass of a permutation `σ` under `Aᵀ` equals that of `σ⁻¹` under `A`. -/
theorem prodMass_transpose_perm {α R : Type*} [Fintype α] [CommSemiring R]
    (A : Matrix α α R) (σ : Equiv.Perm α) :
    prodMass Aᵀ (σ : α → α) = prodMass A (⇑(σ⁻¹ : Equiv.Perm α)) := by
  rw [prodMass_def, prodMass_def]
  refine Fintype.prod_equiv σ _ _ fun i ↦ ?_
  simp [Matrix.transpose_apply]

/-- For a row-stochastic matrix `A`, the total product mass over all maps `f : α → α` equals `1`. -/
theorem sum_prodMass_eq_one {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    [PartialOrder R] [IsOrderedRing R] {A : Matrix α α R} (hA : A ∈ Matrix.rowStochastic R α) :
    ∑ f : α → α, prodMass A f = 1 := by
  simp_rw [prodMass_def]
  rw [← Fintype.prod_sum (fun i j ↦ A i j)]
  exact Finset.prod_eq_one fun i _ ↦ Matrix.sum_row_of_mem_rowStochastic hA i

/-- Summing `prodMass A f` over all extensions `f : α → α` agreeing with a fixed assignment `g` on
`S : Finset α` yields `∏ i ∈ S, A i (g i)` when `A` is row-stochastic. -/
theorem sum_prodMass_filter_eq_prod {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    [PartialOrder R] [IsOrderedRing R] {A : Matrix α α R} (hA : A ∈ Matrix.rowStochastic R α)
    (S : Finset α) (g : α → α) :
    (∑ f ∈ Finset.univ.filter fun f : α → α ↦ ∀ i ∈ S, f i = g i, prodMass A f) =
      ∏ i ∈ S, A i (g i) := by
  let p : α → α → R := fun i j ↦ if i ∈ S then (if j = g i then A i j else 0) else A i j
  have hrow : ∀ i : α, ∑ j : α, p i j = if i ∈ S then A i (g i) else 1 := by
    intro i
    by_cases hi : i ∈ S
    · simp [p, hi]
    · simp [p, hi, Matrix.sum_row_of_mem_rowStochastic hA i]
  have hprod : ∏ i : α, ∑ j : α, p i j = ∏ i ∈ S, A i (g i) := by
    simp_rw [hrow]
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [← hprod, Fintype.prod_sum p]
  have hterm : ∀ f : α → α,
      (∏ i : α, p i (f i)) =
        if ∀ i ∈ S, f i = g i then prodMass A f else 0 := by
    intro f
    split_ifs with hf
    · rw [prodMass_def]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ S
      · simp [p, hi, hf i hi]
      · simp [p, hi]
    · push Not at hf
      obtain ⟨i₀, hi₀, hfi₀⟩ := hf
      refine Finset.prod_eq_zero (i := i₀) (Finset.mem_univ i₀) ?_
      simp [p, hi₀, hfi₀]
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero]

end ProdMass

/-! ### 2. Periodic permutations, cycles, and even-cycle masses -/

section Cycles

/-- Restriction of a self-map `f : α → α` to the permutation it induces on
`Function.periodicPts f`. -/
noncomputable def periodicPerm {α : Type*} (f : α → α) :
    Equiv.Perm {x : α // x ∈ Function.periodicPts f} :=
  have hbij := Function.bijOn_periodicPts (f := f)
  Equiv.ofBijective
    (fun x ↦ ⟨f x.1, hbij.mapsTo x.2⟩)
    ⟨fun _ _ h ↦ Subtype.ext (hbij.injOn (Subtype.coe_prop _)
        (Subtype.coe_prop _) (congrArg Subtype.val h)),
     fun y ↦ by
       obtain ⟨x, hx, hxy⟩ := hbij.surjOn y.2
       exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩

/-- Evaluating `periodicPerm f` recovers `f` on the underlying point. -/
@[simp]
theorem periodicPerm_apply {α : Type*} (f : α → α)
    (x : {x : α // x ∈ Function.periodicPts f}) :
    ((periodicPerm f x : {x : α // x ∈ Function.periodicPts f}) : α) = f x.1 := by
  rfl

/-- Iterating `periodicPerm f` recovers iterating `f` on the underlying point. -/
theorem periodicPerm_iterate_apply {α : Type*} (f : α → α)
    (n : ℕ) (x : {x : α // x ∈ Function.periodicPts f}) :
    ((((periodicPerm f)^[n] x) : {x : α // x ∈ Function.periodicPts f}) : α) = f^[n] x.1 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, periodicPerm_apply]

/-- The minimal period of `x` under `periodicPerm f` equals its minimal period under `f`. -/
theorem minimalPeriod_periodicPerm {α : Type*} (f : α → α)
    (x : {x : α // x ∈ Function.periodicPts f}) :
    Function.minimalPeriod (periodicPerm f) x = Function.minimalPeriod f x.1 := by
  refine Function.minimalPeriod_eq_minimalPeriod_iff.mpr fun n ↦ ?_
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, Subtype.ext_iff,
    periodicPerm_iterate_apply]

/-- Number `c(f)` of directed cycles of a map `f : α → α`. -/
noncomputable def cycleCount {α : Type*} (f : α → α) : ℕ :=
  TauCeti.orbitCount (periodicPerm f)

/-- Definitional expansion of `cycleCount`. -/
theorem cycleCount_def {α : Type*} (f : α → α) :
    cycleCount f = TauCeti.orbitCount (periodicPerm f) := by
  rfl

/-- Every map on a nonempty finite type has at least one periodic point. -/
theorem periodicPts_nonempty {α : Type*} [Finite α] [Nonempty α] (f : α → α) :
    (Function.periodicPts f).Nonempty := by
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨x₀⟩ := ‹Nonempty α›
  have hlt : Fintype.card α < Fintype.card (Fin (Fintype.card α + 1)) := by simp
  obtain ⟨a, b, hab, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (Fintype.card α + 1) ↦ f^[k.1] x₀) hlt
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
  · refine ⟨f^[a.1] x₀, Function.mk_mem_periodicPts (Nat.sub_pos_of_lt h) ?_⟩
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Function.iterate_add_apply,
      Nat.sub_add_cancel h.le, heq]
  · refine ⟨f^[b.1] x₀, Function.mk_mem_periodicPts (Nat.sub_pos_of_lt h) ?_⟩
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Function.iterate_add_apply,
      Nat.sub_add_cancel h.le, heq]

/-- Every map on a nonempty finite type has at least one directed cycle. -/
theorem cycleCount_pos {α : Type*} [Finite α] [Nonempty α] (f : α → α) : 0 < cycleCount f := by
  obtain ⟨x, hx⟩ := periodicPts_nonempty f
  have : Nonempty {y : α // y ∈ Function.periodicPts f} := ⟨⟨x, hx⟩⟩
  rw [cycleCount_def]
  exact Equiv.Perm.orbitCount_pos (periodicPerm f)

/-- On a finite type, a permutation `σ` has periodic-point set `Set.univ` and cycle count
`TauCeti.orbitCount σ`. -/
theorem cycleCount_perm {α : Type*} [Finite α] (σ : Equiv.Perm α) :
    cycleCount (σ : α → α) = TauCeti.orbitCount σ := by
  have huniv : ∀ x : α, x ∈ Function.periodicPts (σ : α → α) := by
    rw [← Set.eq_univ_iff_forall]
    exact Function.injective_iff_periodicPts_eq_univ.mp σ.injective
  let e : {x : α // x ∈ Function.periodicPts (σ : α → α)} ≃ α := Equiv.subtypeUnivEquiv huniv
  have he : e.permCongr (periodicPerm (σ : α → α)) = σ := by
    ext x
    simp [e]
  calc
    cycleCount (σ : α → α)
        = TauCeti.orbitCount (periodicPerm (σ : α → α)) := cycleCount_def _
    _ = TauCeti.orbitCount (e.permCongr (periodicPerm (σ : α → α))) :=
        (Equiv.orbitCount_permCongr e _).symm
    _ = TauCeti.orbitCount σ := by rw [he]

/-- Predicate expressing that every directed cycle of `f : α → α` has even length. -/
def HasEvenCycles {α : Type*} (f : α → α) : Prop :=
  ∀ x ∈ Function.periodicPts f, Even (Function.minimalPeriod f x)

/-- Definitional expansion of `HasEvenCycles`. -/
theorem hasEvenCycles_def {α : Type*} (f : α → α) :
    HasEvenCycles f ↔ ∀ x ∈ Function.periodicPts f, Even (Function.minimalPeriod f x) := by
  rfl

private theorem minimalPeriod_eq_of_sameCycle {β : Type*} [Finite β]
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

/-- Twice the number of directed cycles of a finite map with only even cycles does not exceed
`Nat.card {x // x ∈ Function.periodicPts f}`. -/
theorem two_mul_cycleCount_le_card_periodicPts {α : Type*} [Finite α] {f : α → α}
    (hf : HasEvenCycles f) :
    2 * cycleCount f ≤ Nat.card {x : α // x ∈ Function.periodicPts f} := by
  classical
  have : Fintype {x : α // x ∈ Function.periodicPts f} := Fintype.ofFinite _
  let σ := periodicPerm f
  let Q := Quotient (Equiv.Perm.SameCycle.setoid σ)
  let len : Q → ℕ := Quotient.lift (Function.minimalPeriod σ) fun _ _ h ↦
    minimalPeriod_eq_of_sameCycle h
  have hmap : σ.fullCycleType = (Finset.univ : Finset Q).val.map len :=
    Equiv.Perm.fullCycleType_eq_map_univ (σ := σ) (Equiv.refl Q) (fun _ ↦ rfl)
  have hcard : (Finset.univ : Finset Q).card = cycleCount f := by
    rw [Finset.card_univ, cycleCount_def, TauCeti.orbitCount_def, Nat.card_eq_fintype_card]
  have htwo : ∀ m ∈ σ.fullCycleType, 2 ≤ m := by
    intro m hm
    rw [hmap, Multiset.mem_map] at hm
    obtain ⟨q, _, rfl⟩ := hm
    induction q using Quotient.inductionOn with
    | h x =>
      change 2 ≤ Function.minimalPeriod σ x
      have hpos : 0 < Function.minimalPeriod σ x := by
        rw [minimalPeriod_periodicPerm]
        exact Function.minimalPeriod_pos_of_mem_periodicPts x.2
      have hev : Even (Function.minimalPeriod σ x) := by
        rw [minimalPeriod_periodicPerm]
        exact hf x.1 x.2
      obtain ⟨r, hr⟩ := hev
      omega
  have hsum : (Finset.univ : Finset Q).val.card • 2 ≤ σ.fullCycleType.sum := by
    calc (Finset.univ : Finset Q).val.card • 2
        = σ.fullCycleType.card • 2 := by rw [hmap, Multiset.card_map]
      _ ≤ σ.fullCycleType.sum := Multiset.card_nsmul_le_sum htwo
  rw [Equiv.Perm.sum_fullCycleType, smul_eq_mul, mul_comm, Finset.card_val, hcard,
    ← Nat.card_eq_fintype_card] at hsum
  exact hsum

/-- A finite map `f : α → α` with only even cycles satisfies `2 * cycleCount f ≤ Fintype.card α`. -/
theorem two_mul_cycleCount_le_card {α : Type*} [Fintype α] {f : α → α}
    (hf : HasEvenCycles f) : 2 * cycleCount f ≤ Fintype.card α := by
  classical
  have := two_mul_cycleCount_le_card_periodicPts hf
  rw [Nat.card_eq_fintype_card] at this
  exact this.trans (Fintype.card_subtype_le _)

/-- A map with only even cycles on `2 * k + 1` vertices has `1 ≤ cycleCount f ≤ k`. -/
theorem cycleCount_mem_Icc_of_hasEvenCycles {α : Type*} [Fintype α] {k : ℕ}
    (hcard : Fintype.card α = 2 * k + 1) {f : α → α} (hf : HasEvenCycles f) :
    cycleCount f ∈ Finset.Icc 1 k := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hpos := cycleCount_pos f
  have hle := two_mul_cycleCount_le_card hf
  rw [Finset.mem_Icc]
  omega

/-- The family `ℰ_c` of maps `f : α → α` having only even cycles and exactly `c` cycles. -/
noncomputable def evenCycleMaps (α : Type*) [Fintype α] [DecidableEq α] (c : ℕ) :
    Finset (α → α) := by
  classical
  exact Finset.univ.filter fun f ↦ HasEvenCycles f ∧ cycleCount f = c

/-- Membership characterization for `evenCycleMaps`. -/
@[simp]
theorem mem_evenCycleMaps_iff {α : Type*} [Fintype α] [DecidableEq α] {c : ℕ} {f : α → α} :
    f ∈ evenCycleMaps α c ↔ HasEvenCycles f ∧ cycleCount f = c := by
  classical
  simp [evenCycleMaps]

/-- Families `evenCycleMaps α c` for distinct `c` are pairwise disjoint. -/
theorem disjoint_evenCycleMaps {α : Type*} [Fintype α] [DecidableEq α] {c₁ c₂ : ℕ}
    (hne : c₁ ≠ c₂) : Disjoint (evenCycleMaps α c₁) (evenCycleMaps α c₂) := by
  rw [Finset.disjoint_left]
  intro f h1 h2
  rw [mem_evenCycleMaps_iff] at h1 h2
  exact hne (h1.2.symm.trans h2.2)

/-- The mass `m_c(A) = ∑ f ∈ ℰ_c, μ_A(f)` of maps with only even cycles and `c` cycles. -/
noncomputable def evenCycleMass {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    (A : Matrix α α R) (c : ℕ) : R :=
  ∑ f ∈ evenCycleMaps α c, prodMass A f

/-- Definitional expansion of `evenCycleMass`. -/
theorem evenCycleMass_def {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    (A : Matrix α α R) (c : ℕ) :
    evenCycleMass A c = ∑ f ∈ evenCycleMaps α c, prodMass A f := by
  rfl

/-- `evenCycleMass A c` is nonnegative whenever all entries of `A` are nonnegative. -/
theorem evenCycleMass_nonneg {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    [PartialOrder R] [IsOrderedRing R] {A : Matrix α α R} (hA : ∀ i j, 0 ≤ A i j) (c : ℕ) :
    0 ≤ evenCycleMass A c := by
  rw [evenCycleMass_def]
  exact Finset.sum_nonneg fun f _ ↦ prodMass_nonneg hA f

/-- The total even-cycle mass `M(A) = ∑ c ∈ Icc 1 (card α / 2), m_c(A)`. -/
noncomputable def totalEvenCycleMass {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    (A : Matrix α α R) : R :=
  ∑ c ∈ Finset.Icc 1 (Fintype.card α / 2), evenCycleMass A c

/-- Definitional expansion of `totalEvenCycleMass`. -/
theorem totalEvenCycleMass_def {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    (A : Matrix α α R) :
    totalEvenCycleMass A = ∑ c ∈ Finset.Icc 1 (Fintype.card α / 2), evenCycleMass A c := by
  rfl

/-- On a type of odd cardinality `2 * k + 1`, `totalEvenCycleMass A = ∑ c ∈ Icc 1 k, m_c(A)`. -/
theorem totalEvenCycleMass_eq_sum_Icc {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    {k : ℕ} (hcard : Fintype.card α = 2 * k + 1) (A : Matrix α α R) :
    totalEvenCycleMass A = ∑ c ∈ Finset.Icc 1 k, evenCycleMass A c := by
  rw [totalEvenCycleMass_def]
  have hdiv : Fintype.card α / 2 = k := by omega
  rw [hdiv]

/-- `totalEvenCycleMass A` equals the sum of `prodMass A f` over the disjoint union of
`evenCycleMaps α c` for `c ∈ Finset.Icc 1 (Fintype.card α / 2)`. -/
theorem totalEvenCycleMass_eq_sum_biUnion {α R : Type*} [Fintype α] [DecidableEq α]
    [CommSemiring R] (A : Matrix α α R) :
    totalEvenCycleMass A =
      ∑ f ∈ (Finset.Icc 1 (Fintype.card α / 2)).biUnion (evenCycleMaps α), prodMass A f := by
  rw [totalEvenCycleMass_def]
  simp_rw [evenCycleMass_def]
  symm
  exact Finset.sum_biUnion fun _ _ _ _ hne ↦ disjoint_evenCycleMaps hne

/-- On a nonempty finite type, `totalEvenCycleMass A` sums `prodMass A f` over all maps with
`HasEvenCycles f`. -/
theorem totalEvenCycleMass_eq_sum_hasEvenCycles {α R : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [CommSemiring R] (A : Matrix α α R) :
    totalEvenCycleMass A =
      ∑ f ∈ (by classical exact Finset.univ.filter (fun f : α → α ↦ HasEvenCycles f)),
        prodMass A f := by
  classical
  rw [totalEvenCycleMass_eq_sum_biUnion]
  congr 1
  ext f
  simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_evenCycleMaps_iff]
  constructor
  · rintro ⟨_, _, hf, _⟩
    simpa using hf
  · intro hf
    rw [Finset.mem_filter] at hf
    have hpos := cycleCount_pos f
    have hle := two_mul_cycleCount_le_card hf.2
    exact ⟨cycleCount f, ⟨hpos, by omega⟩, hf.2, rfl⟩

/-- `totalEvenCycleMass A` is nonnegative whenever all entries of `A` are nonnegative. -/
theorem totalEvenCycleMass_nonneg {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    [PartialOrder R] [IsOrderedRing R] {A : Matrix α α R} (hA : ∀ i j, 0 ≤ A i j) :
    0 ≤ totalEvenCycleMass A := by
  rw [totalEvenCycleMass_def]
  exact Finset.sum_nonneg fun _ _ ↦ evenCycleMass_nonneg hA _

/-- For a row-stochastic matrix `A`, `totalEvenCycleMass A ≤ 1`. -/
theorem totalEvenCycleMass_le_one {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    [PartialOrder R] [IsOrderedRing R] {A : Matrix α α R} (hA : A ∈ Matrix.rowStochastic R α) :
    totalEvenCycleMass A ≤ 1 := by
  rw [totalEvenCycleMass_eq_sum_biUnion, ← sum_prodMass_eq_one hA]
  exact Finset.sum_le_univ_sum_of_nonneg fun f ↦
    prodMass_nonneg (fun i j ↦ Matrix.nonneg_of_mem_rowStochastic hA) f

end Cycles

/-! ### 3. Mutual-pair hafnians and distinct triples -/

section MutualPairs

/-- The entrywise symmetric Hadamard product `C(A) = A ⊙ Aᵀ`. -/
def symmProd {α R : Type*} [CommSemiring R] (A : Matrix α α R) : Matrix α α R :=
  A ⊙ Aᵀ

/-- Entrywise evaluation of `symmProd`. -/
@[simp]
theorem symmProd_apply {α R : Type*} [CommSemiring R] (A : Matrix α α R) (i j : α) :
    symmProd A i j = A i j * A j i := by
  rfl

/-- `symmProd A` is a symmetric matrix. -/
theorem symmProd_isSymm {α R : Type*} [CommSemiring R] (A : Matrix α α R) :
    (symmProd A).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp [mul_comm]

/-- `symmProd Aᵀ` equals `symmProd A`. -/
@[simp]
theorem symmProd_transpose {α R : Type*} [CommSemiring R] (A : Matrix α α R) :
    symmProd Aᵀ = symmProd A := by
  ext i j
  simp [mul_comm]

/-- Total weight `H_S(A) = haf(C(A)[α \ S])` of mutual-pair matchings outside `S : Finset α`. -/
noncomputable def mutualPairHafnian {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    (A : Matrix α α R) (S : Finset α) : R :=
  ((symmProd A).submatrix (Subtype.val : {x : α // x ∉ S} → α) Subtype.val).hafnian

/-- Definitional expansion of `mutualPairHafnian`. -/
theorem mutualPairHafnian_def {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    (A : Matrix α α R) (S : Finset α) :
    mutualPairHafnian A S =
      ((symmProd A).submatrix (Subtype.val : {x : α // x ∉ S} → α) Subtype.val).hafnian := by
  rfl

/-- `mutualPairHafnian` is transpose-invariant. -/
@[simp]
theorem mutualPairHafnian_transpose {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    (A : Matrix α α R) (S : Finset α) :
    mutualPairHafnian Aᵀ S = mutualPairHafnian A S := by
  simp [mutualPairHafnian_def]

/-- `mutualPairHafnian A S` is nonnegative when all entries of `A` are nonnegative. -/
theorem mutualPairHafnian_nonneg {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    [PartialOrder R] [IsOrderedRing R] {A : Matrix α α R} (hA : ∀ i j, 0 ≤ A i j)
    (S : Finset α) : 0 ≤ mutualPairHafnian A S := by
  rw [mutualPairHafnian_def]
  exact Matrix.hafnian_nonneg fun i j ↦ by
    simpa [symmProd_apply] using mul_nonneg (hA i.1 j.1) (hA j.1 i.1)

/-- The mutual-pair hafnian outside `Finset.univ` equals `1`. -/
@[simp]
theorem mutualPairHafnian_univ {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    (A : Matrix α α R) : mutualPairHafnian A Finset.univ = 1 := by
  rw [mutualPairHafnian_def]
  have : IsEmpty {x : α // x ∉ (Finset.univ : Finset α)} := ⟨fun ⟨x, hx⟩ ↦ hx (Finset.mem_univ x)⟩
  exact Matrix.hafnian_isEmpty _

/-- `mutualPairHafnian A S` equals the sum over all perfect matchings `ν` of `{x // x ∉ S}` of
`∏ x, A x.1 (ν.val x).1`. -/
theorem mutualPairHafnian_eq_sum {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    (A : Matrix α α R) (S : Finset α) :
    mutualPairHafnian A S =
      ∑ ν : TauCeti.PerfectMatching {x : α // x ∉ S}, ∏ x, A x.1 (ν.val x).1 := by
  let M : Matrix {x : α // x ∉ S} {x : α // x ∉ S} R := A.submatrix Subtype.val Subtype.val
  have hsub : (symmProd A).submatrix (Subtype.val : {x : α // x ∉ S} → α) Subtype.val =
      M ⊙ Mᵀ := by
    ext i j
    simp [M, symmProd_apply]
  rw [mutualPairHafnian_def, hsub, Matrix.hafnian_hadamard_transpose]
  rfl

/-- Finset of all ordered triples `(v, u, w)` of pairwise distinct elements of `α`. -/
def distinctTriples (α : Type*) [Fintype α] [DecidableEq α] : Finset (α × α × α) :=
  Finset.univ.filter fun p ↦ p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2

/-- Membership characterization for `distinctTriples`. -/
@[simp]
theorem mem_distinctTriples_iff {α : Type*} [Fintype α] [DecidableEq α] {p : α × α × α} :
    p ∈ distinctTriples α ↔ p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 := by
  simp [distinctTriples]

end MutualPairs

/-! ### 4. Permutations of cycle type `(3, 2, ..., 2)` -/

section ThreeTwoPerms

/-- The family `𝒬_3` of permutation maps on `α` having cycle type `(3, 2, ..., 2)`. -/
noncomputable def threeTwoPermMaps (α : Type*) [Fintype α] [DecidableEq α] : Finset (α → α) := by
  classical
  exact Finset.univ.filter fun f ↦
    ∃ σ : Equiv.Perm α, (σ : α → α) = f ∧
      σ.cycleType = 3 ::ₘ Multiset.replicate ((Fintype.card α - 3) / 2) 2

/-- Membership characterization for `threeTwoPermMaps`. -/
@[simp]
theorem mem_threeTwoPermMaps_iff {α : Type*} [Fintype α] [DecidableEq α] {f : α → α} :
    f ∈ threeTwoPermMaps α ↔
      ∃ σ : Equiv.Perm α, (σ : α → α) = f ∧
        σ.cycleType = 3 ::ₘ Multiset.replicate ((Fintype.card α - 3) / 2) 2 := by
  classical
  simp [threeTwoPermMaps]

/-- Every map in `threeTwoPermMaps α` has an odd cycle (of length `3`), so `threeTwoPermMaps α`
is disjoint from `evenCycleMaps α c` for every `c`. -/
theorem disjoint_threeTwoPermMaps_evenCycleMaps {α : Type*} [Fintype α] [DecidableEq α] (c : ℕ) :
    Disjoint (threeTwoPermMaps α) (evenCycleMaps α c) := by
  rw [Finset.disjoint_left]
  intro f hq he
  rw [mem_threeTwoPermMaps_iff] at hq
  rw [mem_evenCycleMaps_iff] at he
  obtain ⟨σ, rfl, hct⟩ := hq
  have h3 : (3 : ℕ) ∈ σ.cycleType := by rw [hct]; simp
  obtain ⟨c3, τ, hdecomp, hdisj, hc3, hcard⟩ := Equiv.Perm.mem_cycleType_iff.mp h3
  obtain ⟨a, ha⟩ := hc3.nonempty_support
  have ha_mem : a ∈ Function.periodicPts (σ : α → α) :=
    Function.injective_iff_periodicPts_eq_univ.mp σ.injective ▸ Set.mem_univ a
  have hmem_iter : ∀ n : ℕ, c3^[n] a ∈ c3.support := by
    intro n
    induction n with
    | zero => exact ha
    | succ m ih =>
      rw [Function.iterate_succ_apply', Equiv.Perm.apply_mem_support]
      exact ih
  have hper_eq : ∀ n : ℕ, (σ : α → α)^[n] a = c3^[n] a := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hdecomp,
        Equiv.Perm.mul_apply]
      rcases hdisj (c3^[n] a) with hc | ht
      · exact absurd hc (Equiv.Perm.mem_support.mp (hmem_iter n))
      · rw [ht]
  have hmin : Function.minimalPeriod (σ : α → α) a = 3 := by
    refine Function.minimalPeriod_eq_prime (p := 3) ?_ ?_
    · rw [Function.IsPeriodicPt, Function.IsFixedPt, hper_eq]
      have h3ord : orderOf c3 = 3 := by rw [hc3.orderOf, hcard]
      change (c3 ^ 3) a = a
      rw [← h3ord, pow_orderOf_eq_one, Equiv.Perm.one_apply]
    · rw [Function.IsFixedPt]
      have h1 := hper_eq 1
      simp only [Function.iterate_one] at h1
      change σ a = a → False
      rw [h1]
      exact Equiv.Perm.mem_support.mp ha
  have hev : Even (Function.minimalPeriod (σ : α → α) a) := he.1 a ha_mem
  rw [hmin] at hev
  exact absurd hev (by decide)

/-- The mass `Q_3(A) = ∑ f ∈ 𝒬_3, μ_A(f)` of permutation maps with cycle type `(3, 2, ..., 2)`. -/
noncomputable def threeCycleMass {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    (A : Matrix α α R) : R :=
  ∑ f ∈ threeTwoPermMaps α, prodMass A f

/-- Definitional expansion of `threeCycleMass`. -/
theorem threeCycleMass_def {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    (A : Matrix α α R) :
    threeCycleMass A = ∑ f ∈ threeTwoPermMaps α, prodMass A f := by
  rfl

/-- `threeCycleMass A` is nonnegative whenever all entries of `A` are nonnegative. -/
theorem threeCycleMass_nonneg {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    [PartialOrder R] [IsOrderedRing R] {A : Matrix α α R} (hA : ∀ i j, 0 ≤ A i j) :
    0 ≤ threeCycleMass A := by
  rw [threeCycleMass_def]
  exact Finset.sum_nonneg fun _ _ ↦ prodMass_nonneg hA _

/-- `threeCycleMass` is transpose-invariant. -/
@[simp]
theorem threeCycleMass_transpose {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    (A : Matrix α α R) :
    threeCycleMass Aᵀ = threeCycleMass A := by
  rw [threeCycleMass_def, threeCycleMass_def]
  let P := Finset.univ.filter fun σ : Equiv.Perm α ↦
    σ.cycleType = 3 ::ₘ Multiset.replicate ((Fintype.card α - 3) / 2) 2
  have hcoe : ∀ B : Matrix α α R,
      (∑ f ∈ threeTwoPermMaps α, prodMass B f) = ∑ σ ∈ P, prodMass B (σ : α → α) := by
    intro B
    symm
    refine Finset.sum_bij (fun σ _ ↦ (σ : α → α)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro σ hσ
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      exact mem_threeTwoPermMaps_iff.mpr ⟨σ, rfl, hσ⟩
    · intro σ₁ _ σ₂ _ h
      exact DFunLike.coe_injective h
    · intro f hf
      obtain ⟨σ, rfl, hct⟩ := mem_threeTwoPermMaps_iff.mp hf
      exact ⟨σ, by simp [P, hct], rfl⟩
  rw [hcoe Aᵀ, hcoe A]
  refine Finset.sum_bij (fun σ _ ↦ σ⁻¹) ?_ ?_ ?_ (fun σ _ ↦ prodMass_transpose_perm A σ)
  · intro σ hσ
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.cycleType_inv] at hσ ⊢
    exact hσ
  · intro σ₁ _ σ₂ _ h
    exact inv_injective h
  · intro σ hσ
    refine ⟨σ⁻¹, ?_, inv_inv σ⟩
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.cycleType_inv] at hσ ⊢
    exact hσ

end ThreeTwoPerms

/-! ### 5. The Kim--Roush extremizer `A_★` -/

section Extremizer

/-- The `3 × 3` matrix `(1 / 2)(J_3 - I_3)` with zeros on the diagonal and `1 / 2` off the
diagonal. -/
noncomputable def j3MinusI3Half : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1 / 2

/-- Entrywise formula for `j3MinusI3Half`. -/
@[simp]
theorem j3MinusI3Half_apply (i j : Fin 3) :
    j3MinusI3Half i j = if i = j then 0 else 1 / 2 := by
  rfl

/-- `j3MinusI3Half` equals `(1 / 2 : ℝ) • (J_3 - 1)`. -/
theorem j3MinusI3Half_eq_smul :
    j3MinusI3Half = (1 / 2 : ℝ) • (Matrix.of (fun _ _ : Fin 3 ↦ (1 : ℝ)) - 1) := by
  ext i j
  by_cases h : i = j <;> simp [h]

/-- The `2 × 2` transposition permutation matrix `P_2 = [[0, 1], [1, 0]]`. -/
def p2Matrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

/-- Entrywise formula for `p2Matrix`. -/
@[simp]
theorem p2Matrix_apply (i j : Fin 2) :
    p2Matrix i j = if i = j then 0 else 1 := by
  rfl

/-- The Kim--Roush extremizer `A_★ = (1 / 2)(J_3 - I_3) ⊕ P_2^{⊕(k-1)}` on `Fin (2 * k + 1)`. -/
noncomputable def aStar (k : ℕ) : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i.1 < 3 ∧ j.1 < 3 then (if i = j then 0 else 1 / 2)
    else if 3 ≤ i.1 ∧ 3 ≤ j.1 ∧
        ((i.1 - 3) % 2 = 0 ∧ j.1 = i.1 + 1 ∨ (i.1 - 3) % 2 = 1 ∧ i.1 = j.1 + 1) then 1
    else 0

/-- Definitional entrywise expansion of `aStar`. -/
theorem aStar_apply (k : ℕ) (i j : Fin (2 * k + 1)) :
    aStar k i j =
      if i.1 < 3 ∧ j.1 < 3 then (if i = j then 0 else 1 / 2)
      else if 3 ≤ i.1 ∧ 3 ≤ j.1 ∧
          ((i.1 - 3) % 2 = 0 ∧ j.1 = i.1 + 1 ∨ (i.1 - 3) % 2 = 1 ∧ i.1 = j.1 + 1) then 1
      else 0 := by
  rfl

/-- Canonical block equivalence `Fin 3 ⊕ (Fin 2 × Fin (k - 1)) ≃ Fin (2 * k + 1)` for `k ≥ 1`. -/
def aStarEquiv (k : ℕ) (hk : 1 ≤ k) :
    Fin 3 ⊕ (Fin 2 × Fin (k - 1)) ≃ Fin (2 * k + 1) where
  toFun
    | Sum.inl a => ⟨a.1, by omega⟩
    | Sum.inr (b, m) => ⟨3 + 2 * m.1 + b.1, by omega⟩
  invFun i :=
    if hi : i.1 < 3 then Sum.inl ⟨i.1, hi⟩
    else Sum.inr (⟨(i.1 - 3) % 2, Nat.mod_lt _ (by omega)⟩, ⟨(i.1 - 3) / 2, by omega⟩)
  left_inv x := by
    rcases x with a | ⟨b, m⟩
    · simp [a.isLt]
    · have hm : ¬3 + 2 * m.1 + b.1 < 3 := by omega
      simp only [hm, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]
      have hb : b.1 < 2 := b.isLt
      omega
  right_inv i := by
    by_cases hi : i.1 < 3
    · simp [hi]
    · simp only [hi, ↓reduceDIte]
      ext
      dsimp
      omega

/-- Block decomposition of `aStar k` for `k ≥ 1`: under `aStarEquiv k hk`, `aStar k` is the
direct sum of `j3MinusI3Half` and `k - 1` copies of `p2Matrix`. -/
theorem aStar_eq_reindex_fromBlocks (k : ℕ) (hk : 1 ≤ k) :
    aStar k =
      (Matrix.fromBlocks j3MinusI3Half 0 0
          (Matrix.blockDiagonal fun _ : Fin (k - 1) ↦ p2Matrix)).reindex
        (aStarEquiv k hk) (aStarEquiv k hk) := by
  have hre :
      (aStar k).reindex (aStarEquiv k hk).symm (aStarEquiv k hk).symm =
        Matrix.fromBlocks j3MinusI3Half 0 0
          (Matrix.blockDiagonal fun _ : Fin (k - 1) ↦ p2Matrix) := by
    ext x y
    rw [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, aStar_apply]
    dsimp [aStarEquiv]
    rcases x with a | ⟨b₁, m₁⟩ <;> rcases y with a' | ⟨b₂, m₂⟩
    · simp only [a.isLt, a'.isLt, and_self, ↓reduceIte, Matrix.fromBlocks_apply₁₁,
        j3MinusI3Half_apply]
      by_cases h : a = a'
      · simp [h]
      · simp [h, Fin.val_ne_of_ne h]
    · have h1 : ¬3 + 2 * m₂.1 + b₂.1 < 3 := by omega
      have h2 : ¬3 ≤ a.1 := by have := a.isLt; omega
      simp [h1, h2]
    · have h1 : ¬3 + 2 * m₁.1 + b₁.1 < 3 := by omega
      have h2 : ¬3 ≤ a'.1 := by have := a'.isLt; omega
      simp [h1, h2]
    · have hb₁ : b₁.1 < 2 := b₁.isLt; have hb₂ : b₂.1 < 2 := b₂.isLt
      have hnot : ¬(3 + 2 * m₁.1 + b₁.1 < 3 ∧ 3 + 2 * m₂.1 + b₂.1 < 3) := by omega
      simp only [hnot, ↓reduceIte, Matrix.fromBlocks_apply₂₂, Matrix.blockDiagonal_apply]
      by_cases hm : m₁ = m₂
      · subst hm
        by_cases hb : b₁ = b₂
        · subst hb
          simp
        · have hf : 3 ≤ 3 + 2 * m₁.1 + b₁.1 ∧ 3 ≤ 3 + 2 * m₁.1 + b₂.1 ∧
              ((3 + 2 * m₁.1 + b₁.1 - 3) % 2 = 0 ∧
                3 + 2 * m₁.1 + b₂.1 = 3 + 2 * m₁.1 + b₁.1 + 1 ∨
               (3 + 2 * m₁.1 + b₁.1 - 3) % 2 = 1 ∧
                3 + 2 * m₁.1 + b₁.1 = 3 + 2 * m₁.1 + b₂.1 + 1) := by
            have : b₁.1 ≠ b₂.1 := Fin.val_ne_of_ne hb; omega
          simp [hf, hb]
      · have hf : ¬(3 ≤ 3 + 2 * m₁.1 + b₁.1 ∧ 3 ≤ 3 + 2 * m₂.1 + b₂.1 ∧
            ((3 + 2 * m₁.1 + b₁.1 - 3) % 2 = 0 ∧
              3 + 2 * m₂.1 + b₂.1 = 3 + 2 * m₁.1 + b₁.1 + 1 ∨
             (3 + 2 * m₁.1 + b₁.1 - 3) % 2 = 1 ∧
              3 + 2 * m₁.1 + b₁.1 = 3 + 2 * m₂.1 + b₂.1 + 1)) := by
          have : m₁.1 ≠ m₂.1 := Fin.val_ne_of_ne hm; omega
        simp [hf, hm]
  calc
    aStar k = ((aStar k).reindex (aStarEquiv k hk).symm (aStarEquiv k hk).symm).reindex
        (aStarEquiv k hk) (aStarEquiv k hk) := by simp
    _ = (Matrix.fromBlocks j3MinusI3Half 0 0
          (Matrix.blockDiagonal fun _ : Fin (k - 1) ↦ p2Matrix)).reindex
        (aStarEquiv k hk) (aStarEquiv k hk) := by rw [hre]

private lemma blockAStar_isSymm (k : ℕ) :
    (Matrix.fromBlocks j3MinusI3Half 0 0
      (Matrix.blockDiagonal fun _ : Fin (k - 1) ↦ p2Matrix)).IsSymm := by
  apply Matrix.IsSymm.ext
  rintro (a | ⟨b, m⟩) (a' | ⟨b', m'⟩)
  · by_cases h : a = a' <;> simp [h, eq_comm]
  · simp
  · simp
  · by_cases hm : m = m' <;> by_cases hb : b = b' <;>
      simp [Matrix.blockDiagonal_apply, hm, hb, eq_comm]

/-- `aStar k` is symmetric for every `k`. -/
theorem aStar_isSymm (k : ℕ) : (aStar k).IsSymm := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · apply Matrix.IsSymm.ext; intro i j; fin_cases i; fin_cases j; rfl
  · rw [aStar_eq_reindex_fromBlocks k hk]
    exact (blockAStar_isSymm k).submatrix (aStarEquiv k hk).symm

/-- The Kim--Roush matrix `aStar k` is doubly stochastic for every `k ≥ 1`. -/
theorem aStar_mem_doublyStochastic (k : ℕ) (hk : 1 ≤ k) :
    aStar k ∈ doublyStochastic ℝ (Fin (2 * k + 1)) := by
  let B := Matrix.fromBlocks j3MinusI3Half 0 0
    (Matrix.blockDiagonal fun _ : Fin (k - 1) ↦ p2Matrix)
  have hB : B.IsSymm := blockAStar_isSymm k
  have hrow : ∀ x, ∑ y, B x y = 1 := by
    rintro (a | ⟨b, m⟩)
    · simp only [B, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply, Finset.sum_const_zero, add_zero, Fin.sum_univ_three,
        j3MinusI3Half_apply]
      fin_cases a <;> norm_num
    · simp only [B, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
        Finset.sum_const_zero, zero_add, Matrix.fromBlocks_apply₂₂, Matrix.blockDiagonal_apply,
        Fintype.sum_prod_type]
      have hm : ∑ b' : Fin 2, ∑ m' : Fin (k - 1), (if m = m' then p2Matrix b b' else 0) =
          ∑ b' : Fin 2, p2Matrix b b' := by simp [Finset.sum_ite_eq]
      rw [hm, Fin.sum_univ_two]; fin_cases b <;> norm_num
  have hmem : B ∈ doublyStochastic ℝ (Fin 3 ⊕ Fin 2 × Fin (k - 1)) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨?_, hrow, fun y ↦ by simpa only [← hB.apply] using hrow y⟩
    rintro (a | ⟨b, m⟩) (a' | ⟨b', m'⟩)
    · by_cases h : a = a' <;> simp [B, h]
    · simp [B]
    · simp [B]
    · by_cases hm : m = m' <;> by_cases hb : b = b' <;>
        simp [B, Matrix.blockDiagonal_apply, hm, hb]
  rw [aStar_eq_reindex_fromBlocks k hk, reindex_mem_doublyStochastic_iff]
  exact hmem

end Extremizer

end Papers.arxiv_2608_08933
