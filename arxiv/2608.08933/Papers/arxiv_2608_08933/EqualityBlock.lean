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

public import PaperLib.LinearAlgebra.Permanent.BlockDiagonal
public import Papers.arxiv_2608_08933.ThreeTwoPerms

import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.GroupTheory.Perm.Partition
import TauCeti.LinearAlgebra.Matrix.Permutation

/-!
# Support Dichotomy, Block Isolation, and Equality Classification

This module formalizes Section 7 of Yair Lavi, "The Maximum of $\mathrm{per}(I - A)$ in Odd Order"
(`arXiv:2608.08933v1`), classifying doubly stochastic maximizers of $\mathrm{per}(I - A)$ in odd
order $2k + 1$ under standard Lean axioms. From $Q_3(A) = 1 - M(A)$, we derive the support
dichotomy, eliminate loops and odd cycles of length at least five, locate a supported triangle,
isolate $A = A_1 \oplus A_2$, relabel $A_2$ to $P_2^{\oplus(k-1)}$, parametrize
$A_1 = x C + (1 - x) C^{\mathsf T}$ with $\mathrm{per}(I_3 - A_1) = 6x(1 - x)$, deduce
$\mathrm{per}(I - A) = 6x(1 - x) 2^{k - 1}$, and prove $A = P A_\star P^{\mathsf T}$ at equality.

## Main declarations

* `support_dichotomy_of_eq`, `exists_pos_ext_of_mem_rowStochastic`: support dichotomy and
  positive-row extension of partial assignments.
* `diag_eq_zero_of_support_dichotomy`, `no_supported_odd_cycle_ge_five`,
  `exists_supported_triangle`: loop/odd-cycle elimination and Birkhoff triangle existence.
* `no_edge_entering_triangle`, `no_edge_leaving_triangle`,
  `submatrix_triangle_mem_doublyStochastic`, `submatrix_compl_mem_doublyStochastic`: block
  isolation of a supported directed triangle.
* `exists_compl_equiv_blockDiagonal_p2`: relabelling of the complement block to $P_2^{\oplus(k-1)}$.
* `finThreeCycle`, `fin_three_doublyStochastic_zero_diag`, `permanent_one_sub_finThreeCycle_comb`:
  zero-diagonal $3 \times 3$ doubly stochastic parametrization and permanent formula.
* `exists_perm_and_param_of_eq_threeCycleMass`,
  `exists_permMatrix_conj_aStar_of_eq_threeCycleMass`: global permanent formula and conjugation
  to `aStar k`.

## Source correspondence

Corresponds to `kim-roush-odd-order-maximum.tex`
(`arXiv:2608.08933v1`), Section 7:
* Equation `(7.2)` and support dichotomy (lines 796--815): `support_dichotomy_of_eq`,
  `exists_pos_ext_of_mem_rowStochastic`.
* Loop/odd-cycle elimination and triangle existence (lines 816--826):
  `diag_eq_zero_of_support_dichotomy`, `no_supported_odd_cycle_ge_five`,
  `exists_supported_triangle`.
* Equation `(7.3)` block isolation (lines 827--841): `no_edge_entering_triangle`,
  `no_edge_leaving_triangle`, `submatrix_triangle_mem_doublyStochastic`,
  `submatrix_compl_mem_doublyStochastic`.
* Equation `(7.4)` complement matching (lines 843--862): `exists_compl_equiv_blockDiagonal_p2`.
* Equations `(7.5)`--`(7.7)` and `(1.5)` (lines 863--891): `finThreeCycle`,
  `fin_three_doublyStochastic_zero_diag`, `permanent_one_sub_finThreeCycle_comb`,
  `exists_perm_and_param_of_eq_threeCycleMass`,
  `exists_permMatrix_conj_aStar_of_eq_threeCycleMass`.
-/

public section

namespace Papers.arxiv_2608_08933

open Matrix

/-! ### 1. Support dichotomy and partial-map extension -/

section SupportDichotomy

/-- When `threeCycleMass A = 1 - totalEvenCycleMass A` for a row-stochastic matrix `A` on a
nonempty finite type, every self-map `f : α → α` with `∀ i, 0 < A i (f i)` either has only even
directed cycles or belongs to `threeTwoPermMaps α`. -/
theorem support_dichotomy_of_eq {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {A : Matrix α α ℝ} (hA : A ∈ Matrix.rowStochastic ℝ α)
    (heq : threeCycleMass A = 1 - totalEvenCycleMass A)
    {f : α → α} (hf : ∀ i, 0 < A i (f i)) :
    HasEvenCycles f ∨ f ∈ threeTwoPermMaps α := by
  classical
  let S₀ : Finset (α → α) :=
    (Finset.univ.filter fun g : α → α ↦ HasEvenCycles g) ∪ threeTwoPermMaps α
  have hsumS₀ : ∑ g ∈ S₀, prodMass A g = 1 := by
    have h1 := totalEvenCycleMass_add_threeCycleMass_eq_sum A
    change totalEvenCycleMass A + threeCycleMass A = ∑ g ∈ S₀, prodMass A g at h1; linarith
  have huniv : ∑ g ∈ (Finset.univ : Finset (α → α)), prodMass A g = 1 := sum_prodMass_eq_one hA
  have hsdiff := Finset.sum_sdiff (f := prodMass A) (Finset.subset_univ S₀)
  have hpos : 0 < prodMass A f := prodMass_def A f ▸ Finset.prod_pos fun i _ ↦ hf i
  have hmem : f ∈ S₀ := by
    by_contra hnot
    have hle := Finset.single_le_sum (f := prodMass A)
      (fun g _ ↦ prodMass_nonneg (fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hA) g)
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ f, hnot⟩)
    linarith
  exact (Finset.mem_union.mp hmem).imp (fun hev ↦ (Finset.mem_filter.mp hev).2) id

private lemma exists_pos_entry_of_mem_rowStochastic {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : A ∈ Matrix.rowStochastic ℝ α) (i : α) : ∃ j : α, 0 < A i j := by
  by_contra h; push Not at h
  have hall : ∀ j : α, A i j = 0 := fun j ↦
    le_antisymm (h j) (Matrix.nonneg_of_mem_rowStochastic hA)
  have hsum := Matrix.sum_row_of_mem_rowStochastic hA i; simp [hall] at hsum

/-- Any partial assignment `g` of positive-entry outgoing edges on `S : Finset α` for a
row-stochastic matrix `A` extends to a global map `f : α → α` agreeing with `g` on `S` and
satisfying `∀ i, 0 < A i (f i)`. -/
theorem exists_pos_ext_of_mem_rowStochastic {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : A ∈ Matrix.rowStochastic ℝ α) (S : Finset α)
    {g : α → α} (hg : ∀ i ∈ S, 0 < A i (g i)) :
    ∃ f : α → α, (∀ i ∈ S, f i = g i) ∧ ∀ i, 0 < A i (f i) := by
  have hex := exists_pos_entry_of_mem_rowStochastic hA
  refine ⟨fun i ↦ if i ∈ S then g i else Classical.choose (hex i),
    fun i hi ↦ by simp [hi], fun i ↦ ?_⟩
  by_cases hi : i ∈ S
  · simpa [hi] using hg i hi
  · simpa [hi] using Classical.choose_spec (hex i)

end SupportDichotomy

/-! ### 2. Loop elimination, odd-cycle elimination, and Birkhoff directed triangle -/

section TriangleExistence

/-- Under the support dichotomy on a type of odd cardinality `2 * k + 1`, every diagonal entry of a
row-stochastic matrix `A` vanishes. -/
theorem diag_eq_zero_of_support_dichotomy {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hcard : Fintype.card α = 2 * k + 1) {A : Matrix α α ℝ} (hA : A ∈ Matrix.rowStochastic ℝ α)
    (hdich : ∀ f : α → α, (∀ i, 0 < A i (f i)) → HasEvenCycles f ∨ f ∈ threeTwoPermMaps α)
    (i : α) : A i i = 0 := by
  by_contra hne
  have hpos : 0 < A i i := lt_of_le_of_ne (Matrix.nonneg_of_mem_rowStochastic hA) (Ne.symm hne)
  obtain ⟨f, hfeq, hfpos⟩ := exists_pos_ext_of_mem_rowStochastic hA {i} (g := fun _ ↦ i)
    (fun x hx ↦ Finset.mem_singleton.mp hx ▸ hpos)
  have hfi : f i = i := hfeq i (Finset.mem_singleton_self i)
  rcases hdich f hfpos with hev | h32
  · have hfix : Function.IsFixedPt f i := hfi
    have heven := (hasEvenCycles_def f).mp hev i
      (Function.mk_mem_periodicPts zero_lt_one (hfix.isPeriodicPt 1))
    rw [Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix] at heven
    exact absurd heven (by decide)
  · exact (struct_of_mem_threeTwoPermMaps hcard h32).1 i hfi

private lemma iterate_eq_of_mapsTo {α : Type*} {S : Finset α} {f g : α → α}
    (hfeq : ∀ y ∈ S, f y = g y) (hmaps : ∀ y ∈ S, g y ∈ S) :
    ∀ (n : ℕ) {y : α}, y ∈ S → f^[n] y = g^[n] y ∧ g^[n] y ∈ S
  | 0, _, hy => ⟨rfl, hy⟩
  | n + 1, _, hy => by
    obtain ⟨ih_eq, ih_mem⟩ := iterate_eq_of_mapsTo hfeq hmaps n hy
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih_eq, hfeq _ ih_mem]
    exact ⟨rfl, hmaps _ ih_mem⟩

/-- Under the support dichotomy on `2 * k + 1` vertices, a row-stochastic matrix `A` supports no
directed odd cycle of length at least `5`. -/
theorem no_supported_odd_cycle_ge_five {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hcard : Fintype.card α = 2 * k + 1) {A : Matrix α α ℝ} (hA : A ∈ Matrix.rowStochastic ℝ α)
    (hdich : ∀ f : α → α, (∀ i, 0 < A i (f i)) → HasEvenCycles f ∨ f ∈ threeTwoPermMaps α)
    {S : Finset α} (hodd : Odd S.card) (h5 : 5 ≤ S.card) {g : α → α} (hmaps : ∀ y ∈ S, g y ∈ S)
    {x : α} (hxS : x ∈ S) (hmin : Function.minimalPeriod g x = S.card) :
    ¬∀ y ∈ S, 0 < A y (g y) := by
  intro hgpos
  obtain ⟨f, hfeq, hfpos⟩ := exists_pos_ext_of_mem_rowStochastic hA S hgpos
  have hiter : ∀ n : ℕ, f^[n] x = g^[n] x := fun n ↦ (iterate_eq_of_mapsTo hfeq hmaps n hxS).1
  have hfmin : Function.minimalPeriod f x = S.card := hmin ▸
    Function.minimalPeriod_eq_minimalPeriod_iff.mpr fun n ↦ by
      simp only [Function.IsPeriodicPt, Function.IsFixedPt, hiter n]
  have hxper : x ∈ Function.periodicPts f :=
    Function.minimalPeriod_pos_iff_mem_periodicPts.mp (by omega)
  rcases hdich f hfpos with hev | h32
  · exact Nat.not_even_iff_odd.mpr hodd (hfmin ▸ (hasEvenCycles_def f).mp hev x hxper)
  · obtain ⟨_, _, hcube⟩ := struct_of_mem_threeTwoPermMaps hcard h32
    by_cases hff : f (f x) = x
    · have hp2 : Function.IsPeriodicPt f 2 x := hff
      have := hp2.minimalPeriod_le (by decide); omega
    · have hp3 : Function.IsPeriodicPt f 3 x := hcube x hff
      have := hp3.minimalPeriod_le (by decide); omega

private lemma not_hasEvenCycles_perm_of_odd_card {α : Type*} [Fintype α] {k : ℕ}
    (hcard : Fintype.card α = 2 * k + 1) (τ : Equiv.Perm α) : ¬HasEvenCycles (τ : α → α) := by
  classical
  intro hev
  let Q := Quotient (Equiv.Perm.SameCycle.setoid τ)
  let len : Q → ℕ := Quotient.lift (Function.minimalPeriod τ) fun _ _ h ↦ h.minimalPeriod_eq
  have hmap : τ.fullCycleType = (Finset.univ : Finset Q).val.map len :=
    Equiv.Perm.fullCycleType_eq_map_univ (σ := τ) (Equiv.refl Q) (fun _ ↦ rfl)
  have hdvd : 2 ∣ τ.fullCycleType.sum := Multiset.dvd_sum fun m hm ↦ by
    rw [hmap, Multiset.mem_map] at hm; obtain ⟨q, _, rfl⟩ := hm
    induction q using Quotient.inductionOn with
    | h x => exact ((hasEvenCycles_def _).mp hev x (τ.injective.mem_periodicPts x)).two_dvd
  rw [Equiv.Perm.sum_fullCycleType, hcard] at hdvd; omega

/-- Under the support dichotomy on `2 * k + 1` vertices, every doubly stochastic matrix `A`
contains a directed triangle `(v, u, w) ∈ distinctTriples α` of strictly positive entries. -/
theorem exists_supported_triangle {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hcard : Fintype.card α = 2 * k + 1) {A : Matrix α α ℝ} (hA : A ∈ doublyStochastic ℝ α)
    (hdich : ∀ f : α → α, (∀ i, 0 < A i (f i)) → HasEvenCycles f ∨ f ∈ threeTwoPermMaps α) :
    ∃ p ∈ distinctTriples α, 0 < A p.1 p.2.1 ∧ 0 < A p.2.1 p.2.2 ∧ 0 < A p.2.2 p.1 := by
  obtain ⟨w, hw_nonneg, hw_sum, hw_eq⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hA
  have hex : ∃ τ : Equiv.Perm α, 0 < w τ := by
    by_contra h; push Not at h
    have hall : ∀ τ, w τ = 0 := fun τ ↦ le_antisymm (h τ) (hw_nonneg τ); simp [hall] at hw_sum
  obtain ⟨τ, hτw⟩ := hex
  have hτ_pos : ∀ i : α, 0 < A i (τ i) := fun i ↦ lt_of_lt_of_le hτw
    (hw_eq ▸ Matrix.weight_le_sum_permMatrix Finset.univ w (fun σ _ ↦ hw_nonneg σ)
      (Finset.mem_univ τ) i)
  have h32 := (hdich (τ : α → α) hτ_pos).resolve_left (not_hasEvenCycles_perm_of_odd_card hcard τ)
  obtain ⟨hne, hcard3, hcube⟩ := struct_of_mem_threeTwoPermMaps hcard h32
  have hpos_card : 0 < (Finset.univ.filter fun x ↦ τ (τ x) ≠ x).card := by omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos_card
  have hffv : τ (τ v) ≠ v := (Finset.mem_filter.mp hv).2
  refine ⟨(v, τ v, τ (τ v)),
    mem_distinctTriples_iff.mpr ⟨(hne v).symm, hffv.symm, (hne (τ v)).symm⟩,
    hτ_pos v, hτ_pos (τ v), ?_⟩
  simpa [hcube v hffv] using hτ_pos (τ (τ v))

end TriangleExistence

/-! ### 3. Block isolation of a supported directed triangle -/

section BlockIsolation

private lemma minimalPeriod_eq_three_of_triple {α : Type*} {f : α → α} {v u w : α}
    (hvu : v ≠ u) (hfu : f v = u) (hfw : f u = w) (hfv : f w = v) :
    v ∈ Function.periodicPts f ∧ Function.minimalPeriod f v = 3 := by
  have hp3 : Function.IsPeriodicPt f 3 v := by change f (f (f v)) = v; rw [hfu, hfw, hfv]
  have hnot1 : ¬Function.IsFixedPt f v := by rw [Function.IsFixedPt, hfu]; exact hvu.symm
  exact ⟨Function.mk_mem_periodicPts (by decide : 0 < 3) hp3,
    Function.minimalPeriod_eq_prime hp3 hnot1⟩

/-- Under the support dichotomy for a row-stochastic matrix `A`, no positive entry enters a
supported directed triangle `{v, u, w}` from any outside vertex `z ∉ {v, u, w}`. -/
theorem no_edge_entering_triangle {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : A ∈ Matrix.rowStochastic ℝ α)
    (hdich : ∀ f : α → α, (∀ i, 0 < A i (f i)) → HasEvenCycles f ∨ f ∈ threeTwoPermMaps α)
    {v u w : α} (hp : (v, u, w) ∈ distinctTriples α)
    (hvu_pos : 0 < A v u) (huw_pos : 0 < A u w) (hwv_pos : 0 < A w v)
    {z t : α} (hz : z ∉ ({v, u, w} : Finset α)) (ht : t ∈ ({v, u, w} : Finset α)) :
    A z t = 0 := by
  rcases mem_distinctTriples_iff.mp hp with ⟨hvu, hvw, huw⟩
  by_contra hne
  have hzt_pos : 0 < A z t := lt_of_le_of_ne (Matrix.nonneg_of_mem_rowStochastic hA) (Ne.symm hne)
  let T : Finset α := {v, u, w}
  have hzv : z ≠ v := fun h ↦ hz (by simp [h])
  have hzu : z ≠ u := fun h ↦ hz (by simp [h])
  have hzw : z ≠ w := fun h ↦ hz (by simp [h])
  let g : α → α := fun x ↦ if x = v then u else if x = u then w else if x = w then v else t
  have hg_pos : ∀ x ∈ insert z T, 0 < A x (g x) := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hxT
    · simpa [g, hzv, hzu, hzw] using hzt_pos
    · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hxT
      rcases hxT with rfl | rfl | rfl
      · simpa [g] using hvu_pos
      · simpa [g, hvu.symm] using huw_pos
      · simpa [g, hvw.symm, huw.symm] using hwv_pos
  obtain ⟨f, hfeq, hfpos⟩ := exists_pos_ext_of_mem_rowStochastic hA (insert z T) hg_pos
  have hfv : f v = u := by rw [hfeq v (by simp [T])]; simp [g]
  have hfu : f u = w := by rw [hfeq u (by simp [T])]; simp [g, hvu.symm]
  have hfw : f w = v := by rw [hfeq w (by simp [T])]; simp [g, hvw.symm, huw.symm]
  have hfz : f z = t := by rw [hfeq z (Finset.mem_insert_self z T)]; simp [g, hzv, hzu, hzw]
  obtain ⟨hvper, hvmin⟩ := minimalPeriod_eq_three_of_triple hvu hfv hfu hfw
  rcases hdich f hfpos with hev | h32
  · exact absurd (hvmin ▸ (hasEvenCycles_def f).mp hev v hvper) (by decide)
  · obtain ⟨σ, rfl, _⟩ := mem_threeTwoPermMaps_iff.mp h32
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact hzw (σ.injective (hfz.trans hfw.symm))
    · exact hzv (σ.injective (hfz.trans hfv.symm))
    · exact hzu (σ.injective (hfz.trans hfu.symm))

/-- Under the support dichotomy for a doubly stochastic matrix `A`, no positive entry leaves a
supported directed triangle `{v, u, w}` to any outside vertex `z ∉ {v, u, w}`. -/
theorem no_edge_leaving_triangle {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : A ∈ doublyStochastic ℝ α)
    (hdich : ∀ f : α → α, (∀ i, 0 < A i (f i)) → HasEvenCycles f ∨ f ∈ threeTwoPermMaps α)
    {v u w : α} (hp : (v, u, w) ∈ distinctTriples α)
    (hvu_pos : 0 < A v u) (huw_pos : 0 < A u w) (hwv_pos : 0 < A w v)
    {x z : α} (hx : x ∈ ({v, u, w} : Finset α)) (hz : z ∉ ({v, u, w} : Finset α)) :
    A x z = 0 := by
  let T : Finset α := {v, u, w}
  have hA_row := (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hA).1
  have hcolT : ∀ t ∈ T, ∑ y ∈ T, A y t = 1 := fun t ht ↦ by
    have hcol := sum_col_of_mem_doublyStochastic hA t
    rw [← Finset.sum_add_sum_compl T] at hcol
    have hcompl : ∑ y ∈ Tᶜ, A y t = 0 := Finset.sum_eq_zero fun y hy ↦
      no_edge_entering_triangle hA_row hdich hp hvu_pos huw_pos hwv_pos (Finset.mem_compl.mp hy) ht
    linarith
  have hsum_in : ∑ y ∈ T, ∑ t ∈ T, A y t = (T.card : ℝ) := by
    rw [Finset.sum_comm (f := fun y t ↦ A y t), Finset.sum_congr rfl hcolT, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  have hrow_split : ∀ y ∈ T, (∑ s ∈ T, A y s) + ∑ s ∈ Tᶜ, A y s = 1 := fun y _ ↦ by
    rw [Finset.sum_add_sum_compl T, sum_row_of_mem_doublyStochastic hA y]
  have hsum_all : (∑ y ∈ T, ∑ s ∈ T, A y s) + ∑ y ∈ T, ∑ s ∈ Tᶜ, A y s = (T.card : ℝ) := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hrow_split, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  have hnonneg : ∀ a b : α, 0 ≤ A a b := fun _ _ ↦ nonneg_of_mem_doublyStochastic hA
  have hx_le : ∑ s ∈ Tᶜ, A x s ≤ ∑ y ∈ T, ∑ s ∈ Tᶜ, A y s :=
    Finset.single_le_sum (fun y _ ↦ Finset.sum_nonneg fun s _ ↦ hnonneg y s) hx
  have hxz_le : A x z ≤ ∑ s ∈ Tᶜ, A x s :=
    Finset.single_le_sum (fun s _ ↦ hnonneg x s) (Finset.mem_compl.mpr hz)
  linarith [hnonneg x z]

private lemma submatrix_subtype_mem_doublyStochastic {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : A ∈ doublyStochastic ℝ α) {S : Finset α}
    (hout : ∀ x ∈ S, ∀ z ∉ S, A x z = 0) (hin : ∀ z ∉ S, ∀ x ∈ S, A z x = 0) :
    A.submatrix (Subtype.val : {x : α // x ∈ S} → α) Subtype.val ∈
      doublyStochastic ℝ {x : α // x ∈ S} := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun _ _ ↦ nonneg_of_mem_doublyStochastic hA, fun i ↦ ?_, fun j ↦ ?_⟩
  · change ∑ y : {y : α // y ∈ S}, A i.1 y.1 = 1
    have hrow := sum_row_of_mem_doublyStochastic hA i.1; rw [← Finset.sum_add_sum_compl S] at hrow
    have hc : ∑ y ∈ Sᶜ, A i.1 y = 0 :=
      Finset.sum_eq_zero fun y hy ↦ hout i.1 i.2 y (Finset.mem_compl.mp hy)
    rw [Finset.sum_coe_sort S (fun y ↦ A i.1 y)]; linarith
  · change ∑ x : {x : α // x ∈ S}, A x.1 j.1 = 1
    have hcol := sum_col_of_mem_doublyStochastic hA j.1; rw [← Finset.sum_add_sum_compl S] at hcol
    have hc : ∑ x ∈ Sᶜ, A x j.1 = 0 :=
      Finset.sum_eq_zero fun x hx ↦ hin x (Finset.mem_compl.mp hx) j.1 j.2
    rw [Finset.sum_coe_sort S (fun x ↦ A x j.1)]; linarith

/-- Under the support dichotomy for a doubly stochastic matrix `A`, the principal submatrix on a
supported directed triangle `T = {v, u, w}` is doubly stochastic. -/
theorem submatrix_triangle_mem_doublyStochastic {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : A ∈ doublyStochastic ℝ α)
    (hdich : ∀ f : α → α, (∀ i, 0 < A i (f i)) → HasEvenCycles f ∨ f ∈ threeTwoPermMaps α)
    {v u w : α} (hp : (v, u, w) ∈ distinctTriples α)
    (hvu_pos : 0 < A v u) (huw_pos : 0 < A u w) (hwv_pos : 0 < A w v) :
    A.submatrix (Subtype.val : {x : α // x ∈ ({v, u, w} : Finset α)} → α) Subtype.val ∈
      doublyStochastic ℝ {x : α // x ∈ ({v, u, w} : Finset α)} := by
  have hA_row := (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hA).1
  exact submatrix_subtype_mem_doublyStochastic hA
    (fun _ hx _ hz ↦ no_edge_leaving_triangle hA hdich hp hvu_pos huw_pos hwv_pos hx hz)
    (fun _ hz _ hx ↦ no_edge_entering_triangle hA_row hdich hp hvu_pos huw_pos hwv_pos hz hx)

/-- Under the support dichotomy for a doubly stochastic matrix `A`, the complementary principal
submatrix outside a supported directed triangle `T = {v, u, w}` is doubly stochastic. -/
theorem submatrix_compl_mem_doublyStochastic {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : A ∈ doublyStochastic ℝ α)
    (hdich : ∀ f : α → α, (∀ i, 0 < A i (f i)) → HasEvenCycles f ∨ f ∈ threeTwoPermMaps α)
    {v u w : α} (hp : (v, u, w) ∈ distinctTriples α)
    (hvu_pos : 0 < A v u) (huw_pos : 0 < A u w) (hwv_pos : 0 < A w v) :
    A.submatrix (Subtype.val : {x : α // x ∉ ({v, u, w} : Finset α)} → α) Subtype.val ∈
      doublyStochastic ℝ {x : α // x ∉ ({v, u, w} : Finset α)} := by
  let T : Finset α := {v, u, w}
  have hA_row := (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hA).1
  have hTc := submatrix_subtype_mem_doublyStochastic (S := Tᶜ) hA
    (fun _ hz _ hx ↦ no_edge_entering_triangle hA_row hdich hp hvu_pos huw_pos hwv_pos
      (Finset.mem_compl.mp hz) (not_not.mp (mt Finset.mem_compl.mpr hx)))
    (fun _ hx _ hz ↦ no_edge_leaving_triangle hA hdich hp hvu_pos huw_pos hwv_pos
      (not_not.mp (mt Finset.mem_compl.mpr hx)) (Finset.mem_compl.mp hz))
  let e : {x : α // x ∈ Tᶜ} ≃ {x : α // x ∉ T} := Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl
  exact reindex_mem_doublyStochastic (e₁ := e) (e₂ := e) hTc

end BlockIsolation

/-! ### 4. Complementary matching block `P_2^{⊕(k-1)}` -/

section ComplementBlock

private lemma card_triple_of_distinct {α : Type*} [DecidableEq α] {v u w : α}
    (hvu : v ≠ u) (hvw : v ≠ w) (huw : u ≠ w) : ({v, u, w} : Finset α).card = 3 := by
  have h1 : v ∉ ({u, w} : Finset α) := by simp [hvu, hvw]
  have h2 : u ∉ ({w} : Finset α) := by simp [huw]
  simp [h1, h2]

private lemma supported_compl_involutive {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hcard : Fintype.card α = 2 * k + 1) {A : Matrix α α ℝ} (hA : A ∈ Matrix.rowStochastic ℝ α)
    (hdich : ∀ f : α → α, (∀ i, 0 < A i (f i)) → HasEvenCycles f ∨ f ∈ threeTwoPermMaps α)
    {v u w : α} (hp : (v, u, w) ∈ distinctTriples α)
    (hvu_pos : 0 < A v u) (huw_pos : 0 < A u w) (hwv_pos : 0 < A w v)
    {g : {x : α // x ∉ ({v, u, w} : Finset α)} → {x : α // x ∉ ({v, u, w} : Finset α)}}
    (hg : ∀ z, 0 < A z.1 (g z).1) : Function.Involutive g ∧ ∀ z, g z ≠ z := by
  rcases mem_distinctTriples_iff.mp hp with ⟨hvu, hvw, huw⟩
  let T : Finset α := {v, u, w}
  have hdiag := diag_eq_zero_of_support_dichotomy hcard hA hdich
  have hg_ne : ∀ z, g z ≠ z := fun z heq ↦ by
    have hz := hg z; rw [heq, hdiag z.1] at hz; exact lt_irrefl 0 hz
  let f : α → α := fun x ↦
    if x = v then u else if x = u then w else if x = w then v
    else if hx : x ∉ T then (g ⟨x, hx⟩).1 else x
  have hfv : f v = u := by simp [f]
  have hfu : f u = w := by simp [f, hvu.symm]
  have hfw : f w = v := by simp [f, hvw.symm, huw.symm]
  have hf_out : ∀ z : {x : α // x ∉ T}, f z.1 = (g z).1 := fun z ↦ by
    have hzv : z.1 ≠ v := fun h ↦ z.2 (by simp [T, h])
    have hzu : z.1 ≠ u := fun h ↦ z.2 (by simp [T, h])
    have hzw : z.1 ≠ w := fun h ↦ z.2 (by simp [T, h])
    simp [f, hzv, hzu, hzw, z.2]
  have hf_pos : ∀ x : α, 0 < A x (f x) := fun x ↦ by
    rcases eq_or_ne x v with rfl | hxv
    · simpa [hfv] using hvu_pos
    · rcases eq_or_ne x u with rfl | hxu
      · simpa [hfu] using huw_pos
      · rcases eq_or_ne x w with rfl | hxw
        · simpa [hfw] using hwv_pos
        · have hxT : x ∉ T := by simp [T, hxv, hxu, hxw]
          simpa [hf_out ⟨x, hxT⟩] using hg ⟨x, hxT⟩
  obtain ⟨hvper, hvmin⟩ := minimalPeriod_eq_three_of_triple hvu hfv hfu hfw
  have hnot_ev : ¬HasEvenCycles f := fun hev ↦
    absurd (hvmin ▸ (hasEvenCycles_def f).mp hev v hvper) (by decide)
  obtain ⟨_, hFcard, _⟩ :=
    struct_of_mem_threeTwoPermMaps hcard ((hdich f hf_pos).resolve_left hnot_ev)
  let F := Finset.univ.filter fun x : α ↦ f (f x) ≠ x
  have hT_sub_F : T ⊆ F := fun x hx ↦ by
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl | rfl
    · rw [hfv, hfu]; exact hvw.symm
    · rw [hfu, hfw]; exact hvu
    · rw [hfw, hfv]; exact huw
  have hTF : T = F := Finset.eq_of_subset_of_card_le hT_sub_F
    (by rw [hFcard, card_triple_of_distinct hvu hvw huw])
  refine ⟨fun z ↦ Subtype.ext ?_, hg_ne⟩
  have hzF : z.1 ∉ F := hTF ▸ z.2
  have hffz : f (f z.1) = z.1 := by
    by_contra hne; exact hzF (Finset.mem_filter.mpr ⟨Finset.mem_univ z.1, hne⟩)
  rwa [hf_out z, hf_out (g z)] at hffz

private lemma exists_perfectMatching_compl {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hcard : Fintype.card α = 2 * k + 1) {A : Matrix α α ℝ} (hA : A ∈ doublyStochastic ℝ α)
    (hdich : ∀ f : α → α, (∀ i, 0 < A i (f i)) → HasEvenCycles f ∨ f ∈ threeTwoPermMaps α)
    {v u w : α} (hp : (v, u, w) ∈ distinctTriples α)
    (hvu_pos : 0 < A v u) (huw_pos : 0 < A u w) (hwv_pos : 0 < A w v) :
    ∃ ν : TauCeti.PerfectMatching {x : α // x ∉ ({v, u, w} : Finset α)},
      ∀ z y : {x : α // x ∉ ({v, u, w} : Finset α)},
        A z.1 y.1 = if y = ν.val z then 1 else 0 := by
  let U := {x : α // x ∉ ({v, u, w} : Finset α)}
  have hA_row := (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hA).1
  have hA₂_ds := submatrix_compl_mem_doublyStochastic hA hdich hp hvu_pos huw_pos hwv_pos
  have hex : ∀ z : U, ∃ t : U, 0 < A z.1 t.1 := exists_pos_entry_of_mem_rowStochastic
    (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hA₂_ds).1
  let g₀ : U → U := fun z ↦ Classical.choose (hex z)
  have hg₀_pos : ∀ z : U, 0 < A z.1 (g₀ z).1 := fun z ↦ Classical.choose_spec (hex z)
  obtain ⟨hg₀_inv, hg₀_ne⟩ :=
    supported_compl_involutive hcard hA_row hdich hp hvu_pos huw_pos hwv_pos hg₀_pos
  have hupd_pos : ∀ (g : U → U) (z t : U), (∀ x, 0 < A x.1 (g x).1) → 0 < A z.1 t.1 →
      ∀ x : U, 0 < A x.1 (Function.update g z t x).1 := fun g z t hg ht x ↦ by
    rcases eq_or_ne x z with rfl | hxz
    · simpa using ht
    · simpa [hxz] using hg x
  have huniq : ∀ z t₁ t₂ : U, 0 < A z.1 t₁.1 → 0 < A z.1 t₂.1 → t₁ = t₂ := by
    intro z t₁ t₂ ht₁ ht₂; by_contra hne
    let g₁ : U → U := Function.update g₀ z t₁
    have hg₁_pos := hupd_pos g₀ z t₁ hg₀_pos ht₁
    obtain ⟨hg₁_inv, _⟩ :=
      supported_compl_involutive hcard hA_row hdich hp hvu_pos huw_pos hwv_pos hg₁_pos
    have hg₁_t₁ : g₁ t₁ = z := by
      have hz_eq : g₁ z = t₁ := Function.update_self z t₁ g₀
      rw [← hz_eq]; exact hg₁_inv z
    have hg₁_t₂_ne : g₁ t₂ ≠ z := fun heq ↦ hne (hg₁_inv.injective (hg₁_t₁.trans heq.symm))
    have ht₂_ne_z : t₂ ≠ z := fun heq ↦ by
      rw [heq, diag_eq_zero_of_support_dichotomy hcard hA_row hdich z.1] at ht₂
      exact lt_irrefl 0 ht₂
    obtain ⟨hg₂_inv, _⟩ := supported_compl_involutive hcard hA_row hdich hp
      hvu_pos huw_pos hwv_pos (hupd_pos g₁ z t₂ hg₁_pos ht₂)
    have hg₂_step : Function.update g₁ z t₂ (Function.update g₁ z t₂ z) = g₁ t₂ := by
      simp [Function.update_of_ne ht₂_ne_z]
    exact hg₁_t₂_ne (hg₂_step.symm.trans (hg₂_inv z))
  let ν : TauCeti.PerfectMatching U := TauCeti.PerfectMatching.ofInvolutive hg₀_inv hg₀_ne
  have hzero_of_ne : ∀ z y : U, y ≠ ν.val z → A z.1 y.1 = 0 := fun z y hne ↦ by
    rw [TauCeti.PerfectMatching.ofInvolutive_apply] at hne; by_contra hy_ne
    exact hne (huniq z y (g₀ z)
      (lt_of_le_of_ne (nonneg_of_mem_doublyStochastic hA) (Ne.symm hy_ne)) (hg₀_pos z))
  refine ⟨ν, fun z y ↦ ?_⟩
  by_cases hy : y = ν.val z
  · subst hy; simp only [↓reduceIte]
    have hrow : ∑ t : U, A z.1 t.1 = 1 := sum_row_of_mem_doublyStochastic hA₂_ds z
    rwa [Finset.sum_eq_single (ν.val z) (fun t _ hne ↦ hzero_of_ne z t hne)
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot)] at hrow
  · simp [hy, hzero_of_ne z y hy]

private def finTwoProdSuccEquiv (m : ℕ) : Fin 2 × Fin (m + 1) ≃ Fin 2 ⊕ (Fin 2 × Fin m) where
  toFun p := Fin.cases (Sum.inl p.1) (fun j ↦ Sum.inr (p.1, j)) p.2
  invFun | Sum.inl i => (i, 0) | Sum.inr (i, j) => (i, j.succ)
  left_inv := fun ⟨_, j⟩ ↦ by refine Fin.cases ?_ ?_ j <;> simp
  right_inv := fun x ↦ by rcases x with _ | ⟨_, _⟩ <;> simp

private def finTwoPairEquiv {β : Type*} [DecidableEq β] {a b : β} (hab : a ≠ b) :
    Fin 2 ≃ {x : β // x = a ∨ x = b} where
  toFun i := if i = 0 then ⟨a, Or.inl rfl⟩ else ⟨b, Or.inr rfl⟩
  invFun x := if x.1 = a then 0 else 1
  left_inv i := by fin_cases i <;> simp [hab.symm]
  right_inv := fun ⟨_, hx⟩ ↦ by rcases hx with rfl | rfl <;> simp [hab.symm]

private lemma exists_equiv_fin_two_prod_of_perfectMatching :
    ∀ (m : ℕ) {β : Type*} [Fintype β], Fintype.card β = 2 * m → ∀ ν : TauCeti.PerfectMatching β,
      ∃ e : Fin 2 × Fin m ≃ β, ∀ p q : Fin 2 × Fin m, e q = ν.val (e p) ↔ p.2 = q.2 ∧ p.1 ≠ q.1
  | 0, β, _, hcard, _ => by
    have : IsEmpty β := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨Equiv.equivOfIsEmpty (Fin 2 × Fin 0) β, fun p ↦ Fin.elim0 p.2⟩
  | m + 1, β, _, hcard, ν => by
    classical
    have : Nonempty β := Fintype.card_pos_iff.mp (by omega)
    let a : β := Classical.arbitrary β; let b : β := ν.val a
    have hab : a ≠ b := (ν.apply_ne a).symm; have hba : ν.val b = a := ν.apply_apply a
    let β' := {x : β // x ≠ a ∧ x ≠ b}
    have hcard' : Fintype.card β' = 2 * m := by
      let e_compl : β' ≃ {x : β // x ∈ ({a, b} : Finset β)ᶜ} :=
        Equiv.subtypeEquivRight fun _ ↦ by simp
      rw [Fintype.card_congr e_compl, Fintype.card_coe, Finset.card_compl, hcard,
        Finset.card_pair hab]; omega
    let ν' : TauCeti.PerfectMatching β' := ν.restrict (rfl : ν.val a = b)
    obtain ⟨e', he'⟩ := exists_equiv_fin_two_prod_of_perfectMatching m hcard' ν'
    let e_not : β' ≃ {x : β // ¬(x = a ∨ x = b)} := Equiv.subtypeEquivRight fun _ ↦ not_or.symm
    let e : Fin 2 × Fin (m + 1) ≃ β :=
      ((finTwoProdSuccEquiv m).trans (Equiv.sumCongr (finTwoPairEquiv hab) (e'.trans e_not))).trans
        (Equiv.sumCompl fun x : β ↦ x = a ∨ x = b)
    have he_zero : ∀ i : Fin 2, e (i, 0) = if i = 0 then a else b := fun i ↦ by fin_cases i <;> rfl
    have he_succ : ∀ (i : Fin 2) (j : Fin m), e (i, j.succ) = (e' (i, j)).1 := fun _ _ ↦ rfl
    refine ⟨e, fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ↦ ?_⟩
    refine Fin.cases ?_ (fun r₁ ↦ ?_) j₁ <;> refine Fin.cases ?_ (fun r₂ ↦ ?_) j₂
    · rw [he_zero i₁, he_zero i₂]; fin_cases i₁ <;> fin_cases i₂ <;> simp [b, hba, hab, hab.symm]
    · rw [he_zero i₁, he_succ i₂ r₂]
      have hprop := (e' (i₂, r₂)).2
      fin_cases i₁ <;> simp [b, hba, hprop.1, hprop.2, (Fin.succ_ne_zero r₂).symm]
    · rw [he_succ i₁ r₁, he_zero i₂]
      have hν_coe : ν.val (e' (i₁, r₁)).1 = (ν'.val (e' (i₁, r₁))).1 :=
        (TauCeti.PerfectMatching.restrict_apply_coe ν rfl (e' (i₁, r₁))).symm
      have hprop := (ν'.val (e' (i₁, r₁))).2
      rw [hν_coe]; fin_cases i₂ <;> simp [hprop.1.symm, hprop.2.symm, Fin.succ_ne_zero r₁]
    · rw [he_succ i₁ r₁, he_succ i₂ r₂]
      have hν_coe : ν.val (e' (i₁, r₁)).1 = (ν'.val (e' (i₁, r₁))).1 :=
        (TauCeti.PerfectMatching.restrict_apply_coe ν rfl (e' (i₁, r₁))).symm
      rw [hν_coe, ← Subtype.ext_iff, he' (i₁, r₁) (i₂, r₂), Fin.succ_inj]

/-- Under the support dichotomy on `2 * k + 1` vertices, the complementary principal submatrix
outside a supported directed triangle `{v, u, w}` of a doubly stochastic matrix `A` is permutation
similar to `Matrix.blockDiagonal (fun _ : Fin (k - 1) ↦ p2Matrix)`. -/
theorem exists_compl_equiv_blockDiagonal_p2 {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hcard : Fintype.card α = 2 * k + 1) {A : Matrix α α ℝ} (hA : A ∈ doublyStochastic ℝ α)
    (hdich : ∀ f : α → α, (∀ i, 0 < A i (f i)) → HasEvenCycles f ∨ f ∈ threeTwoPermMaps α)
    {v u w : α} (hp : (v, u, w) ∈ distinctTriples α)
    (hvu_pos : 0 < A v u) (huw_pos : 0 < A u w) (hwv_pos : 0 < A w v) :
    ∃ e₂ : Fin 2 × Fin (k - 1) ≃ {x : α // x ∉ ({v, u, w} : Finset α)},
      (A.submatrix (Subtype.val : {x : α // x ∉ ({v, u, w} : Finset α)} → α)
          Subtype.val).submatrix e₂ e₂ =
        Matrix.blockDiagonal fun _ : Fin (k - 1) ↦ p2Matrix := by
  rcases mem_distinctTriples_iff.mp hp with ⟨hvu, hvw, huw⟩
  let T : Finset α := {v, u, w}
  have hTcard : T.card = 3 := card_triple_of_distinct hvu hvw huw
  have hk1 : 1 ≤ k := by
    have hle := Finset.card_le_card (Finset.subset_univ T)
    rw [Finset.card_univ, hcard, hTcard] at hle; omega
  have hUcard : Fintype.card {x : α // x ∉ T} = 2 * (k - 1) := by
    let e_compl : {x : α // x ∉ T} ≃ {x : α // x ∈ Tᶜ} :=
      Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl.symm
    rw [Fintype.card_congr e_compl, Fintype.card_coe, Finset.card_compl, hcard, hTcard]; omega
  obtain ⟨ν, hν⟩ := exists_perfectMatching_compl hcard hA hdich hp hvu_pos huw_pos hwv_pos
  obtain ⟨e₂, he₂⟩ := exists_equiv_fin_two_prod_of_perfectMatching (k - 1) hUcard ν
  refine ⟨e₂, Matrix.ext fun ⟨b₁, m₁⟩ ⟨b₂, m₂⟩ ↦ ?_⟩
  simp only [Matrix.submatrix_apply, Matrix.blockDiagonal_apply, p2Matrix_apply]
  rw [hν (e₂ (b₁, m₁)) (e₂ (b₂, m₂))]; simp only [he₂ (b₁, m₁) (b₂, m₂)]
  by_cases hm : m₁ = m₂ <;> by_cases hb : b₁ = b₂ <;> simp [hm, hb]

end ComplementBlock

/-! ### 5. Zero-diagonal `3 × 3` doubly stochastic blocks and conjugation to `aStar` -/

section TriangleBlockAndMain

private lemma forall_fin_three {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i := by
  intro i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- The standard `3`-cycle `0 ↦ 1 ↦ 2 ↦ 0` in `Equiv.Perm (Fin 3)`. -/
def finThreeCycle : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 0 1

/-- Definitional expansion of `finThreeCycle`. -/
theorem finThreeCycle_def : finThreeCycle = Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 := by rfl

private lemma finThreeCycle_eval :
    finThreeCycle 0 = 1 ∧ finThreeCycle 1 = 2 ∧ finThreeCycle 2 = 0 := by decide

private lemma finThreeCycle_permMatrix_apply (i j : Fin 3) :
    finThreeCycle.permMatrix ℝ i j = if finThreeCycle i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

/-- Every `3 × 3` doubly stochastic matrix `B` with zero diagonal is a convex combination
`x • C + (1 - x) • Cᵀ` (`x ∈ Set.Icc 0 1`) of the cyclic permutation matrix
`C = finThreeCycle.permMatrix ℝ` and its transpose. -/
theorem fin_three_doublyStochastic_zero_diag {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hB : B ∈ doublyStochastic ℝ (Fin 3)) (hdiag : ∀ i, B i i = 0) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1,
      B = x • finThreeCycle.permMatrix ℝ + (1 - x) • (finThreeCycle.permMatrix ℝ)ᵀ := by
  have hr0 := sum_row_of_mem_doublyStochastic hB 0; have hr1 := sum_row_of_mem_doublyStochastic hB 1
  have hr2 := sum_row_of_mem_doublyStochastic hB 2; have hc0 := sum_col_of_mem_doublyStochastic hB 0
  have hc1 := sum_col_of_mem_doublyStochastic hB 1; rw [Fin.sum_univ_three] at hr0 hr1 hr2 hc0 hc1
  have hd0 := hdiag 0; have hd1 := hdiag 1; have hd2 := hdiag 2
  have hn01 : 0 ≤ B 0 1 := nonneg_of_mem_doublyStochastic hB
  have hn02 : 0 ≤ B 0 2 := nonneg_of_mem_doublyStochastic hB
  rcases finThreeCycle_eval with ⟨he0, he1, he2⟩
  refine ⟨B 0 1, ⟨hn01, by linarith⟩, Matrix.ext ?_⟩
  refine forall_fin_three ?_ ?_ ?_ <;> refine forall_fin_three ?_ ?_ ?_ <;>
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
      finThreeCycle_permMatrix_apply, he0, he1, he2, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] <;> linarith

private lemma permanent_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.permanent = M 0 0 * M 1 1 + M 1 0 * M 0 1 := by
  rw [Matrix.permanent, ← Fintype.sum_equiv Equiv.Perm.decomposeFin.symm
    (fun p : Fin 2 × Equiv.Perm (Fin 1) ↦ ∏ i, M (Equiv.Perm.decomposeFin.symm p i) i)
    (fun σ : Equiv.Perm (Fin 2) ↦ ∏ i, M (σ i) i) (fun _ ↦ rfl),
    Fintype.sum_prod_type, Fin.sum_univ_two,
    Fintype.sum_subsingleton _ (1 : Equiv.Perm (Fin 1)),
    Fintype.sum_subsingleton _ (1 : Equiv.Perm (Fin 1))]
  simp only [Equiv.Perm.decomposeFin_symm_of_one, Fin.prod_univ_two, Fin.isValue,
    Equiv.swap_self, Equiv.refl_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]

private lemma permanent_one_sub_p2Matrix :
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) - p2Matrix).permanent = 2 := by
  rw [permanent_fin_two]; simp [p2Matrix_apply]; norm_num

private lemma permanent_fin_three (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M.permanent =
      M 0 0 * M 1 1 * M 2 2 + M 0 0 * M 2 1 * M 1 2 + M 1 0 * M 0 1 * M 2 2 +
        M 1 0 * M 2 1 * M 0 2 + M 2 0 * M 1 1 * M 0 2 + M 2 0 * M 0 1 * M 1 2 := by
  rw [Matrix.permanent, ← Fintype.sum_equiv Equiv.Perm.decomposeFin.symm
    (fun p : Fin 3 × Equiv.Perm (Fin 2) ↦ ∏ i, M (Equiv.Perm.decomposeFin.symm p i) i)
    (fun σ : Equiv.Perm (Fin 3) ↦ ∏ i, M (σ i) i) (fun _ ↦ rfl),
    Fintype.sum_prod_type, Fin.sum_univ_three]
  have hsub : ∀ p : Fin 3,
      (∑ e : Equiv.Perm (Fin 2), ∏ i : Fin 3, M (Equiv.Perm.decomposeFin.symm (p, e) i) i) =
        ∑ q : Fin 2 × Equiv.Perm (Fin 1),
          ∏ i : Fin 3, M (Equiv.Perm.decomposeFin.symm (p, Equiv.Perm.decomposeFin.symm q) i) i :=
    fun p ↦ (Fintype.sum_equiv Equiv.Perm.decomposeFin.symm
      (fun q : Fin 2 × Equiv.Perm (Fin 1) ↦
        ∏ i : Fin 3, M (Equiv.Perm.decomposeFin.symm (p, Equiv.Perm.decomposeFin.symm q) i) i)
      (fun e : Equiv.Perm (Fin 2) ↦ ∏ i : Fin 3, M (Equiv.Perm.decomposeFin.symm (p, e) i) i)
      fun _ ↦ rfl).symm
  rw [hsub 0, hsub 1, hsub 2]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two,
    Fintype.sum_subsingleton _ (1 : Equiv.Perm (Fin 1)), Equiv.Perm.decomposeFin_symm_of_one,
    Fin.prod_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero,
    Equiv.Perm.decomposeFin_symm_apply_succ, Fin.isValue, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Equiv.swap_self, Equiv.refl_apply, Equiv.swap_apply_def, Fin.reduceEq,
    ↓reduceIte]
  ring

/-- For every `x : ℝ` and the `3`-cycle `C = finThreeCycle.permMatrix ℝ`, the permanent of
`1 - (x • C + (1 - x) • Cᵀ)` equals `6 * x * (1 - x)`. -/
theorem permanent_one_sub_finThreeCycle_comb (x : ℝ) :
    ((1 : Matrix (Fin 3) (Fin 3) ℝ) -
        (x • finThreeCycle.permMatrix ℝ + (1 - x) • (finThreeCycle.permMatrix ℝ)ᵀ)).permanent =
      6 * x * (1 - x) := by
  rcases finThreeCycle_eval with ⟨he0, he1, he2⟩
  rw [permanent_fin_three]
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.transpose_apply, finThreeCycle_permMatrix_apply, he0, he1, he2, Fin.isValue,
    Fin.reduceEq, ↓reduceIte, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  ring

private lemma j3MinusI3Half_eq_finThreeCycle_comb :
    (1 / 2 : ℝ) • finThreeCycle.permMatrix ℝ + (1 - 1 / 2 : ℝ) • (finThreeCycle.permMatrix ℝ)ᵀ =
      j3MinusI3Half := by
  rcases finThreeCycle_eval with ⟨he0, he1, he2⟩
  apply Matrix.ext; refine forall_fin_three ?_ ?_ ?_ <;> refine forall_fin_three ?_ ?_ ?_ <;>
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
      finThreeCycle_permMatrix_apply, j3MinusI3Half_apply, he0, he1, he2, Fin.isValue,
      Fin.reduceEq, ↓reduceIte, smul_eq_mul] <;> norm_num

private def finThreeTripleEquiv {α : Type*} [DecidableEq α] {v u w : α}
    (hvu : v ≠ u) (hvw : v ≠ w) (huw : u ≠ w) :
    Fin 3 ≃ {x : α // x ∈ ({v, u, w} : Finset α)} where
  toFun | 0 => ⟨v, by simp⟩ | 1 => ⟨u, by simp⟩ | 2 => ⟨w, by simp⟩
  invFun x := if x.1 = v then 0 else if x.1 = u then 1 else 2
  left_inv i := by fin_cases i <;> simp [hvu.symm, hvw.symm, huw.symm]
  right_inv := fun ⟨_, hx⟩ ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [hvu.symm, hvw.symm, huw.symm]

private lemma permMatrix_conj_eq_submatrix {n R : Type*} [Fintype n] [DecidableEq n]
    [Semiring R] (σ : Equiv.Perm n) (M : Matrix n n R) :
    σ.permMatrix R * M * (σ.permMatrix R)ᵀ = M.submatrix σ σ := by
  rw [Matrix.transpose_permMatrix, Equiv.Perm.permMatrix, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext i j; simp [Equiv.Perm.inv_def]

/-- For `k ≥ 1`, any doubly stochastic matrix `A` on `Fin (2 * k + 1)` satisfying
`threeCycleMass A = 1 - totalEvenCycleMass A` is permutation-conjugate to the reindexed block
diagonal sum of `x • C + (1 - x) • Cᵀ` (`x ∈ Set.Icc 0 1`) and `k - 1` copies of `p2Matrix`, and
satisfies `(1 - A).permanent = 6 * x * (1 - x) * 2 ^ (k - 1)`. -/
theorem exists_perm_and_param_of_eq_threeCycleMass {k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin (2 * k + 1)))
    (hq : threeCycleMass A = 1 - totalEvenCycleMass A) :
    ∃ (σ : Equiv.Perm (Fin (2 * k + 1))) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 ∧
      A = σ.permMatrix ℝ *
          (Matrix.fromBlocks
            (x • finThreeCycle.permMatrix ℝ + (1 - x) • (finThreeCycle.permMatrix ℝ)ᵀ) 0 0
            (Matrix.blockDiagonal fun _ : Fin (k - 1) ↦ p2Matrix)).reindex
          (aStarEquiv k hk) (aStarEquiv k hk) * (σ.permMatrix ℝ)ᵀ ∧
      (1 - A).permanent = 6 * x * (1 - x) * (2 : ℝ) ^ (k - 1) := by
  have hcard : Fintype.card (Fin (2 * k + 1)) = 2 * k + 1 := Fintype.card_fin (2 * k + 1)
  have hA_row := (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hA).1
  have hdich : ∀ f : Fin (2 * k + 1) → Fin (2 * k + 1), (∀ i, 0 < A i (f i)) →
      HasEvenCycles f ∨ f ∈ threeTwoPermMaps (Fin (2 * k + 1)) :=
    fun _ hf ↦ support_dichotomy_of_eq hA_row hq hf
  obtain ⟨⟨v, u, w⟩, hp, hvu_pos, huw_pos, hwv_pos⟩ := exists_supported_triangle hcard hA hdich
  rcases mem_distinctTriples_iff.mp hp with ⟨hvu, hvw, huw⟩
  let T : Finset (Fin (2 * k + 1)) := {v, u, w}
  let e₁ : Fin 3 ≃ {y : Fin (2 * k + 1) // y ∈ T} := finThreeTripleEquiv hvu hvw huw
  obtain ⟨e₂, he₂⟩ :=
    exists_compl_equiv_blockDiagonal_p2 hcard hA hdich hp hvu_pos huw_pos hwv_pos
  let e_sum : Fin 3 ⊕ (Fin 2 × Fin (k - 1)) ≃ Fin (2 * k + 1) :=
    (Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ T))
  let A₁ : Matrix (Fin 3) (Fin 3) ℝ :=
    (A.submatrix (Subtype.val : {y : Fin (2 * k + 1) // y ∈ T} → Fin (2 * k + 1))
      Subtype.val).submatrix e₁ e₁
  have hA₁_ds : A₁ ∈ doublyStochastic ℝ (Fin 3) := reindex_mem_doublyStochastic
    (e₁ := e₁.symm) (e₂ := e₁.symm)
    (submatrix_triangle_mem_doublyStochastic hA hdich hp hvu_pos huw_pos hwv_pos)
  obtain ⟨x, hxIcc, hA₁_eq⟩ := fin_three_doublyStochastic_zero_diag hA₁_ds
    (fun i ↦ diag_eq_zero_of_support_dichotomy hcard hA_row hdich (e₁ i).1)
  let D := Matrix.blockDiagonal fun _ : Fin (k - 1) ↦ p2Matrix
  have hA_sub : A.submatrix e_sum e_sum = Matrix.fromBlocks A₁ 0 0 D := by
    ext p q; rcases p with a | b <;> rcases q with a' | b'
    · rfl
    · dsimp [e_sum]
      exact no_edge_leaving_triangle hA hdich hp hvu_pos huw_pos hwv_pos (e₁ a).2 (e₂ b').2
    · dsimp [e_sum]
      exact no_edge_entering_triangle hA_row hdich hp hvu_pos huw_pos hwv_pos (e₂ b).2 (e₁ a').2
    · simpa [e_sum, D] using congr_fun (congr_fun he₂ b) b'
  let σ : Equiv.Perm (Fin (2 * k + 1)) := e_sum.symm.trans (aStarEquiv k hk)
  have hA_conj : A = σ.permMatrix ℝ *
      (Matrix.fromBlocks A₁ 0 0 D).reindex (aStarEquiv k hk) (aStarEquiv k hk) *
      (σ.permMatrix ℝ)ᵀ := by
    rw [permMatrix_conj_eq_submatrix]; ext i j
    simpa [σ, Matrix.reindex_apply] using congr_fun (congr_fun hA_sub (e_sum.symm i)) (e_sum.symm j)
  have hone_sub : (1 - A).submatrix e_sum e_sum =
      Matrix.fromBlocks (1 - A₁) 0 0
        (Matrix.blockDiagonal fun _ : Fin (k - 1) ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) - p2Matrix) := by
    ext p q
    have hone : (1 : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ) (e_sum p) (e_sum q) =
        (1 : Matrix (Fin 3 ⊕ (Fin 2 × Fin (k - 1))) (Fin 3 ⊕ (Fin 2 × Fin (k - 1))) ℝ) p q := by
      simp [Matrix.one_apply, e_sum.injective.eq_iff]
    change (1 : Matrix _ _ ℝ) (e_sum p) (e_sum q) - A (e_sum p) (e_sum q) = _
    rw [hone]; change _ - (A.submatrix e_sum e_sum) p q = _
    rw [congr_fun (congr_fun hA_sub p) q]
    rcases p with a | ⟨b₁, m₁⟩ <;> rcases q with a' | ⟨b₂, m₂⟩
    · simp [Matrix.one_apply]
    · simp
    · simp
    · by_cases hm : m₁ = m₂ <;> by_cases hb : b₁ = b₂ <;>
        simp [D, Matrix.one_apply, Matrix.blockDiagonal_apply, hm, hb]
  have hper : (1 - A).permanent = 6 * x * (1 - x) * (2 : ℝ) ^ (k - 1) := by
    rw [← Matrix.permanent_submatrix_equiv_block_diagonal e_sum e_sum (1 - A), hone_sub,
      Matrix.permanent_fromBlocks_zero, Matrix.permanent_blockDiagonal, hA₁_eq,
      permanent_one_sub_finThreeCycle_comb]; simp [permanent_one_sub_p2Matrix]
  rw [hA₁_eq] at hA_conj; exact ⟨σ, x, hxIcc, hA_conj, hper⟩

/-- For `k ≥ 1`, any doubly stochastic matrix `A` on `Fin (2 * k + 1)` satisfying
`threeCycleMass A = 1 - totalEvenCycleMass A` and
`(1 - A).permanent = (3 / 2) * 2 ^ (k - 1)` is simultaneously permutation-conjugate to the
Kim--Roush extremizer `aStar k`. -/
theorem exists_permMatrix_conj_aStar_of_eq_threeCycleMass {k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin (2 * k + 1)))
    (hq : threeCycleMass A = 1 - totalEvenCycleMass A)
    (hper : (1 - A).permanent = (3 / 2 : ℝ) * (2 : ℝ) ^ (k - 1)) :
    ∃ σ : Equiv.Perm (Fin (2 * k + 1)),
      A = σ.permMatrix ℝ * aStar k * (σ.permMatrix ℝ)ᵀ := by
  obtain ⟨σ, x, _, hA_eq, hper_x⟩ := exists_perm_and_param_of_eq_threeCycleMass hk hA hq
  have hx_quad : 6 * x * (1 - x) = 3 / 2 :=
    mul_right_cancel₀ (pow_ne_zero (k - 1) (by norm_num)) (hper_x.symm.trans hper)
  have hlin : 2 * x - 1 = 0 :=
    (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp (by linarith [sq_nonneg (2 * x - 1)])
  have hx_half : x = 1 / 2 := by linarith
  rw [hx_half, j3MinusI3Half_eq_finThreeCycle_comb, ← aStar_eq_reindex_fromBlocks k hk] at hA_eq
  exact ⟨σ, hA_eq⟩

end TriangleBlockAndMain

end Papers.arxiv_2608_08933
