module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ayush Basu, Christian Reiher, Vojtěch Rödl, Mathias Schacht,
"Regularity method for hypergraphs with 4-cycle-free links", arXiv:2608.24740 (v1),
https://arxiv.org/abs/2608.24740v1. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2608_24740.BipartiteRegularity

import PaperLib.Combinatorics.ExtremalGraphTheory.FourCycleExtremal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Papers.arxiv_2608_24740.ScottPhi

/-!
# Scott's Sparse Regularity Lemma for $C_4$-Free Graphs (`arXiv:2608.24740v1`)

This module formalizes finite set slicing helpers, `(δ, p)`-regularity of bipartite pairs,
equitable partitions, and Scott's sparse graph regularity lemma for $C_4$-free graphs at density
`p = n ^ (-1/2)`, used in the proof of Theorem 1.2 of Basu--Reiher--Rödl--Schacht
(`arXiv:2608.24740v1`, `sparse-removal.tex`).

## Main declarations

- `Papers.arxiv_2608_24740.bipDensity`, `bipDensity_def`: normalized bipartite edge density.
- `Papers.arxiv_2608_24740.IsSparseBipRegular`, `isSparseBipRegular_iff`: `(δ, p)`-regularity.
- `Papers.arxiv_2608_24740.EquitPart`: equitable vertex partition with exceptional set `V₀`.
- `Papers.arxiv_2608_24740.irregPairs`: ordered pairs of distinct parts failing regularity.
- `Papers.arxiv_2608_24740.scott_sparse_regularity_c4_free`: Scott's sparse regularity lemma.

## Source correspondence

- Section 1 (`sparse-removal.tex`, lines 353–356, auxiliary for `\label{thm:C4Spremoval}`):
  `scott_sparse_regularity_c4_free`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_24740

open Finset

/-! ### 1. Finite Set Slicing and Bipartite Union Helpers -/

section Helpers

private noncomputable def finEquivElem {α : Type*} (A : Finset α) : Fin #A ≃ A :=
  ((Fintype.equivFin A).trans (finCongr (Fintype.card_coe A))).symm

/-- Partition slice `r` of size `m'` from a finite set `A`. -/
noncomputable def sliceSet {α : Type*} [DecidableEq α] (A : Finset α) (m' : ℕ)
    (r : Fin (#A / m')) : Finset α :=
  (Finset.univ : Finset (Fin m')).image fun k ↦
    (finEquivElem A ⟨r.1 * m' + k.1, by
      have hr := Nat.mul_le_mul_right m' (Nat.succ_le_of_lt r.2)
      have hdiv := Nat.div_mul_le_self #A m'
      have hk := k.2; nlinarith⟩).1

/-- Every slice of `A` is a subset of `A`. -/
theorem sliceSet_subset {α : Type*} [DecidableEq α] (A : Finset α) (m' : ℕ)
    (r : Fin (#A / m')) : sliceSet A m' r ⊆ A := fun _ hx ↦ by
  unfold sliceSet at hx
  rcases mem_image.mp hx with ⟨_, _, rfl⟩; exact (finEquivElem A _).2

/-- Every slice of size `m'` has cardinality `m'`. -/
@[simp] theorem card_sliceSet {α : Type*} [DecidableEq α] (A : Finset α) (m' : ℕ)
    (r : Fin (#A / m')) : #(sliceSet A m' r) = m' := by
  unfold sliceSet; rw [card_image_of_injective, card_univ, Fintype.card_fin]
  intro k₁ k₂ hEq
  have hval : r.1 * m' + k₁.1 = r.1 * m' + k₂.1 :=
    congrArg Fin.val ((finEquivElem A).injective (Subtype.ext hEq))
  exact Fin.ext (by omega)

/-- Distinct slices of `A` are pairwise disjoint. -/
theorem pairwise_disjoint_sliceSet {α : Type*} [DecidableEq α] (A : Finset α) (m' : ℕ) :
    Pairwise fun r₁ r₂ : Fin (#A / m') ↦ Disjoint (sliceSet A m' r₁) (sliceSet A m' r₂) := by
  intro r₁ r₂ hne; rw [Finset.disjoint_left]; intro x hx₁ hx₂
  unfold sliceSet at hx₁ hx₂
  rcases mem_image.mp hx₁ with ⟨k₁, _, hk₁⟩; rcases mem_image.mp hx₂ with ⟨k₂, _, hk₂⟩
  have hval : r₁.1 * m' + k₁.1 = r₂.1 * m' + k₂.1 :=
    congrArg Fin.val ((finEquivElem A).injective (Subtype.ext (hk₁.trans hk₂.symm)))
  have hk₁lt := k₁.2; have hk₂lt := k₂.2
  refine hne (Fin.ext ?_)
  by_contra hr_ne
  rcases lt_or_gt_of_ne hr_ne with hlt | hgt
  · have := Nat.mul_le_mul_right m' hlt; nlinarith
  · have := Nat.mul_le_mul_right m' hgt; nlinarith

private lemma card_sdiff_biUnion_sliceSet_le {α : Type*} [DecidableEq α] (A : Finset α)
    {m' : ℕ} (hm' : 1 ≤ m') :
    #(A \ Finset.univ.biUnion (sliceSet A m')) ≤ m' := by
  rw [card_sdiff_of_subset (biUnion_subset.mpr fun r _ ↦ sliceSet_subset A m' r),
    card_biUnion (fun _ _ _ _ hne ↦ pairwise_disjoint_sliceSet A m' hne)]
  simp only [card_sliceSet, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have := Nat.mod_lt #A (by omega : 0 < m')
  have := Nat.div_add_mod #A m'
  have := Nat.mul_comm (#A / m') m'
  omega

/-- Bipartite edge count over a pairwise-disjoint indexed union on the left. -/
theorem bipEdgeCount_biUnion_left {V ι : Type*} [DecidableEq V]
    (G : SimpleGraph V) (I : Finset ι) (f : ι → Finset V) (Y : Finset V)
    (hf : Set.PairwiseDisjoint (↑I) f) :
    bipEdgeCount G (I.biUnion f) Y = ∑ a ∈ I, bipEdgeCount G (f a) Y := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [biUnion_empty, bipEdgeCount_empty_left, sum_empty]
  | insert x J hx ih =>
    have hdisj : Disjoint (f x) (J.biUnion f) := by
      rw [Finset.disjoint_biUnion_right]
      exact fun y hy ↦ hf (mem_insert_self x J) (mem_insert_of_mem hy) (fun hEq ↦ hx (hEq ▸ hy))
    rw [biUnion_insert, bipEdgeCount_union_left G hdisj, sum_insert hx,
      ih (hf.subset (subset_insert x J))]

/-- Bipartite edge count over a pairwise-disjoint indexed union on the right. -/
theorem bipEdgeCount_biUnion_right {V ι : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (I : Finset ι) (f : ι → Finset V)
    (hf : Set.PairwiseDisjoint (↑I) f) :
    bipEdgeCount G X (I.biUnion f) = ∑ b ∈ I, bipEdgeCount G X (f b) := by
  classical
  rw [bipEdgeCount_comm, bipEdgeCount_biUnion_left G I f X hf]
  exact sum_congr rfl fun b _ ↦ bipEdgeCount_comm G (f b) X

end Helpers

/-! ### 2. Sparse `(δ, p)`-Regularity and Equitable Partitions -/

section ScottSparseRegularity

/-- Normalized edge density between finite vertex sets `X` and `Y`. -/
noncomputable def bipDensity {V : Type*} (G : SimpleGraph V) (X Y : Finset V) : ℝ :=
  (bipEdgeCount G X Y : ℝ) / ((#X : ℝ) * (#Y : ℝ))

/-- Definitional formula for `bipDensity G X Y`. -/
theorem bipDensity_def {V : Type*} (G : SimpleGraph V) (X Y : Finset V) :
    bipDensity G X Y = (bipEdgeCount G X Y : ℝ) / ((#X : ℝ) * (#Y : ℝ)) := by rfl

/-- Symmetry of `bipDensity` in its vertex subsets. -/
theorem bipDensity_comm {V : Type*} (G : SimpleGraph V) (X Y : Finset V) :
    bipDensity G X Y = bipDensity G Y X := by
  rw [bipDensity_def, bipDensity_def, bipEdgeCount_comm, mul_comm (#X : ℝ) (#Y : ℝ)]

/-- Nonnegativity of `bipDensity`. -/
theorem bipDensity_nonneg {V : Type*} (G : SimpleGraph V) (X Y : Finset V) :
    0 ≤ bipDensity G X Y := by rw [bipDensity_def]; positivity

/-- `(δ, p)`-regularity of a bipartite pair `(X, Y)` in `G`. -/
def IsSparseBipRegular {V : Type*} (G : SimpleGraph V) (X Y : Finset V) (δ p : ℝ) : Prop :=
  ∀ X' ⊆ X, ∀ Y' ⊆ Y,
    δ * (#X : ℝ) ≤ (#X' : ℝ) → δ * (#Y : ℝ) ≤ (#Y' : ℝ) →
    |bipDensity G X' Y' - bipDensity G X Y| ≤ δ * p

/-- Expansion lemma for `IsSparseBipRegular`. -/
theorem isSparseBipRegular_iff {V : Type*} {G : SimpleGraph V} {X Y : Finset V} {δ p : ℝ} :
    IsSparseBipRegular G X Y δ p ↔
      ∀ X' ⊆ X, ∀ Y' ⊆ Y,
        δ * (#X : ℝ) ≤ (#X' : ℝ) → δ * (#Y : ℝ) ≤ (#Y' : ℝ) →
        |bipDensity G X' Y' - bipDensity G X Y| ≤ δ * p := by
  rfl

/-- Symmetry of `(δ, p)`-regularity in the vertex subsets. -/
theorem IsSparseBipRegular.symm {V : Type*} {G : SimpleGraph V} {X Y : Finset V}
    {δ p : ℝ} (h : IsSparseBipRegular G X Y δ p) : IsSparseBipRegular G Y X δ p := by
  intro Y' hY' X' hX' hcY hcX
  rw [bipDensity_comm G Y' X', bipDensity_comm G Y X]; exact h X' hX' Y' hY' hcX hcY

private lemma exists_witness_of_not_isSparseBipRegular {V : Type*} {G : SimpleGraph V}
    {X Y : Finset V} {δ p : ℝ} (h : ¬ IsSparseBipRegular G X Y δ p) :
    ∃ X' ⊆ X, ∃ Y' ⊆ Y, δ * (#X : ℝ) ≤ (#X' : ℝ) ∧ δ * (#Y : ℝ) ≤ (#Y' : ℝ) ∧
      δ * p < |bipDensity G X' Y' - bipDensity G X Y| := by
  rw [isSparseBipRegular_iff] at h; push Not at h; exact h

/-- Equitable partition of `V` into `t` parts of common size `m` plus an exceptional set `V₀`. -/
structure EquitPart (V : Type*) [Fintype V] [DecidableEq V] (t : ℕ) where
  /-- Exceptional vertex class `V₀`. -/
  V₀ : Finset V
  /-- The `t` equitable vertex classes `V₁, …, V_t`. -/
  part : Fin t → Finset V
  /-- Common cardinality of each part `part i`. -/
  m : ℕ
  /-- The parts `part i` are pairwise disjoint. -/
  disj_parts : Pairwise fun i j ↦ Disjoint (part i) (part j)
  /-- The exceptional set `V₀` is disjoint from each `part i`. -/
  disj_V₀ : ∀ i, Disjoint V₀ (part i)
  /-- `V₀` together with `⋃ i, part i` covers `Finset.univ`. -/
  cover : V₀ ∪ Finset.univ.biUnion part = Finset.univ
  /-- Each part `part i` has exact cardinality `m`. -/
  card_part : ∀ i, #(part i) = m

/-- Total cardinality of the non-exceptional parts in an equitable partition. -/
theorem EquitPart.card_biUnion_parts {V : Type*} [Fintype V] [DecidableEq V] {t : ℕ}
    (P : EquitPart V t) : #(Finset.univ.biUnion P.part) = t * P.m := by
  rw [card_biUnion (fun _ _ _ _ hne ↦ P.disj_parts hne)]
  simp only [P.card_part, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- Partition cardinality identity `#P.V₀ + t * P.m = Fintype.card V`. -/
theorem EquitPart.card_V₀_add_mul_eq {V : Type*} [Fintype V] [DecidableEq V] {t : ℕ}
    (P : EquitPart V t) : #P.V₀ + t * P.m = Fintype.card V := by
  have hdisj : Disjoint P.V₀ (Finset.univ.biUnion P.part) := by
    rw [Finset.disjoint_biUnion_right]; exact fun i _ ↦ P.disj_V₀ i
  have hcard := congrArg Finset.card P.cover
  rwa [card_union_of_disjoint hdisj, P.card_biUnion_parts, card_univ] at hcard

private noncomputable def initEquitPart (V : Type*) [Fintype V] [DecidableEq V] {t₀ : ℕ}
    (ht₀ : 1 ≤ t₀) (hn : t₀ ≤ Fintype.card V) : EquitPart V t₀ := by
  let m₀ := Fintype.card V / t₀
  have hq : t₀ ≤ #(Finset.univ : Finset V) / m₀ := by
    rw [card_univ]; exact (Nat.le_div_iff_mul_le (Nat.div_pos hn ht₀)).mpr (Nat.mul_div_le _ _)
  let part : Fin t₀ → Finset V := fun i ↦
    sliceSet (Finset.univ : Finset V) m₀ ⟨i.1, lt_of_lt_of_le i.2 hq⟩
  exact
    { V₀ := Finset.univ \ Finset.univ.biUnion part
      part := part
      m := m₀
      disj_parts := fun _ _ hne ↦
        pairwise_disjoint_sliceSet Finset.univ m₀ (fun h ↦ hne (Fin.ext (Fin.mk.inj h)))
      disj_V₀ := fun i ↦
        disjoint_sdiff_self_left.mono_right (subset_biUnion_of_mem part (mem_univ i))
      cover := sdiff_union_of_subset (subset_univ _)
      card_part := fun _ ↦ card_sliceSet Finset.univ m₀ _ }

private lemma card_V₀_initEquitPart_le {V : Type*} [Fintype V] [DecidableEq V] {t₀ : ℕ}
    (ht₀ : 1 ≤ t₀) (hn : t₀ ≤ Fintype.card V) :
    #(initEquitPart V ht₀ hn).V₀ ≤ t₀ := by
  have hsum := (initEquitPart V ht₀ hn).card_V₀_add_mul_eq
  change #(initEquitPart V ht₀ hn).V₀ + t₀ * (Fintype.card V / t₀) = Fintype.card V at hsum
  have := Nat.mod_lt (Fintype.card V) (by omega : 0 < t₀)
  have := Nat.div_add_mod (Fintype.card V) t₀
  omega

/-- Set of ordered pairs `(i, j)` with `i ≠ j` failing `(δ, p)`-regularity in `P`. -/
noncomputable def irregPairs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {t : ℕ} (P : EquitPart V t) (δ p : ℝ) : Finset (Fin t × Fin t) := by
  classical
  exact (Finset.univ ×ˢ Finset.univ).filter fun q : Fin t × Fin t ↦
    q.1 ≠ q.2 ∧ ¬ IsSparseBipRegular G (P.part q.1) (P.part q.2) δ p

/-- Membership characterization of `irregPairs`. -/
@[simp] theorem mem_irregPairs_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {t : ℕ} {P : EquitPart V t} {δ p : ℝ} {q : Fin t × Fin t} :
    q ∈ irregPairs G P δ p ↔
      q.1 ≠ q.2 ∧ ¬ IsSparseBipRegular G (P.part q.1) (P.part q.2) δ p := by
  classical
  unfold irregPairs; simp only [mem_filter, mem_product, mem_univ, true_and]

private noncomputable def scottPartIndex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D p : ℝ) {t : ℕ} (P : EquitPart V t) : ℝ :=
  (1 / (Fintype.card V : ℝ) ^ 2) *
    ∑ i : Fin t, ∑ j : Fin t,
      scottPhi D (bipDensity G (P.part i) (P.part j) / p) * (P.m : ℝ) ^ 2

private lemma scottPartIndex_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {D p : ℝ} (hD : 0 ≤ D) (hp : 0 < p) {t : ℕ} (P : EquitPart V t) :
    0 ≤ scottPartIndex G D p P := by
  unfold scottPartIndex
  refine mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ ?_)
  exact mul_nonneg (scottPhi_nonneg hD (div_nonneg (bipDensity_nonneg G _ _) hp.le)) (sq_nonneg _)

private lemma sum_all_bipEdgeCount_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) {s : ℕ} {A : Fin s → Finset V}
    (hdisj : Pairwise fun a b ↦ Disjoint (A a) (A b)) :
    (∑ a : Fin s, ∑ b : Fin s, bipEdgeCount G (A a) (A b)) ≤
      bipEdgeCount G Finset.univ Finset.univ := by
  classical
  have h1 : (∑ a : Fin s, ∑ b : Fin s, bipEdgeCount G (A a) (A b)) =
      bipEdgeCount G (Finset.univ.biUnion A) (Finset.univ.biUnion A) := by
    rw [bipEdgeCount_biUnion_left G Finset.univ A _ (fun _ _ _ _ hne ↦ hdisj hne)]
    exact sum_congr rfl fun a _ ↦
      (bipEdgeCount_biUnion_right G (A a) Finset.univ A (fun _ _ _ _ hne ↦ hdisj hne)).symm
  exact h1.trans_le (bipEdgeCount_mono_sets (subset_univ _) (subset_univ _))

/-- $C_4$-free bipartite edge bound for a vertex subset `A` of fraction at most `c`. -/
theorem bipEdgeCount_le_two_mul_sqrt {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hfree : (SimpleGraph.cycleGraph 4).Free G)
    (hn : 1 ≤ Fintype.card V) (A : Finset V) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hA : (#A : ℝ) ≤ c * (Fintype.card V : ℝ)) :
    (bipEdgeCount G A Finset.univ : ℝ) ≤
      2 * Real.sqrt c * (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V : ℝ) := by
  set n := Fintype.card V
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hbiv : (bipEdgeCount G A Finset.univ : ℝ) ≤ (n : ℝ) * Real.sqrt (#A : ℝ) + (#A : ℝ) := by
    have h := c4_free_bipartite_edges_le hfree A Finset.univ; rwa [card_univ] at h
  have hsqrtA : Real.sqrt (#A : ℝ) ≤ Real.sqrt c * Real.sqrt (n : ℝ) :=
    (Real.sqrt_le_sqrt hA).trans_eq (Real.sqrt_mul hc0 (n : ℝ))
  have hc_sqrt : c ≤ Real.sqrt c := by
    have h1 : Real.sqrt c ≤ 1 := (Real.sqrt_le_sqrt hc1).trans_eq Real.sqrt_one
    nlinarith [Real.mul_self_sqrt hc0, Real.sqrt_nonneg c]
  have h1_sqrt : (1 : ℝ) ≤ Real.sqrt (n : ℝ) :=
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by exact_mod_cast hn))
  have h1 := mul_le_mul_of_nonneg_left hsqrtA hn_nn
  have h2 := (hA.trans (mul_le_mul_of_nonneg_right hc_sqrt hn_nn)).trans
    (le_mul_of_one_le_right (mul_nonneg (Real.sqrt_nonneg c) hn_nn) h1_sqrt)
  linarith only [hbiv, h1, h2]

private lemma scottPartIndex_le_eight_mul {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hfree : (SimpleGraph.cycleGraph 4).Free G)
    {D : ℝ} (hD : 0 ≤ D) (hn : 1 ≤ Fintype.card V) {t : ℕ} (P : EquitPart V t) :
    scottPartIndex G D (1 / Real.sqrt (Fintype.card V : ℝ)) P ≤ 8 * D := by
  set n := Fintype.card V
  set p : ℝ := 1 / Real.sqrt (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hp_pos : 0 < p := div_pos one_pos hsqrt_pos
  by_cases hm0 : P.m = 0
  · unfold scottPartIndex; rw [hm0]
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sum_const_zero]; linarith
  · have hm_pos : (0 : ℝ) < (P.m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    have hterm : ∀ i j : Fin t,
        scottPhi D (bipDensity G (P.part i) (P.part j) / p) * (P.m : ℝ) ^ 2 ≤
          (4 * D / p) * (bipEdgeCount G (P.part i) (P.part j) : ℝ) := fun i j ↦ by
      have hphi := mul_le_mul_of_nonneg_right
        (scottPhi_le_four_mul hD (div_nonneg (bipDensity_nonneg G (P.part i) (P.part j)) hp_pos.le))
        (sq_nonneg (P.m : ℝ))
      have hd_eq : bipDensity G (P.part i) (P.part j) * (P.m : ℝ) ^ 2 =
          (bipEdgeCount G (P.part i) (P.part j) : ℝ) := by
        rw [bipDensity_def, P.card_part i, P.card_part j, ← sq]
        exact div_mul_cancel₀ _ (pow_ne_zero 2 hm_pos.ne')
      exact hphi.trans_eq (by rw [show 4 * D * (bipDensity G (P.part i) (P.part j) / p) *
        (P.m : ℝ) ^ 2 = (4 * D / p) * (bipDensity G (P.part i) (P.part j) * (P.m : ℝ) ^ 2)
        by ring, hd_eq])
    have hsum_le : (∑ i : Fin t, ∑ j : Fin t,
        scottPhi D (bipDensity G (P.part i) (P.part j) / p) * (P.m : ℝ) ^ 2) ≤
          (4 * D / p) * (bipEdgeCount G Finset.univ Finset.univ : ℝ) := by
      refine (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ hterm i j).trans ?_
      simp only [← mul_sum, ← Nat.cast_sum]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast sum_all_bipEdgeCount_le G P.disj_parts)
        (div_nonneg (by linarith) hp_pos.le)
    have hbiv2 := bipEdgeCount_le_two_mul_sqrt hfree hn Finset.univ zero_le_one le_rfl
      (by simp only [card_univ, one_mul, le_rfl])
    rw [Real.sqrt_one, mul_one] at hbiv2
    have hp_id : (1 / (n : ℝ) ^ 2) * ((4 * D / p) * (2 * (n : ℝ) * Real.sqrt (n : ℝ))) = 8 * D := by
      dsimp only [p]; have hsq := Real.mul_self_sqrt hn_pos.le
      field_simp [hn_pos.ne', hsqrt_pos.ne']; nlinarith [hsq]
    unfold scottPartIndex
    exact (mul_le_mul_of_nonneg_left (hsum_le.trans
      (mul_le_mul_of_nonneg_left hbiv2 (div_nonneg (by linarith) hp_pos.le)))
      (by positivity)).trans_eq hp_id

private lemma scottPhi_pair_jensen {V ι₁ ι₂ : Type*} [DecidableEq V]
    (G : SimpleGraph V) {D p : ℝ} (hD : 0 ≤ D) (hp : 0 < p)
    (I : Finset ι₁) (J : Finset ι₂) (A : ι₁ → Finset V) (B : ι₂ → Finset V)
    (hA : Set.PairwiseDisjoint (↑I) A) (hB : Set.PairwiseDisjoint (↑J) B) :
    scottPhi D (bipDensity G (I.biUnion A) (J.biUnion B) / p) *
        ((#(I.biUnion A) : ℝ) * (#(J.biUnion B) : ℝ)) ≤
      ∑ a ∈ I, ∑ b ∈ J,
        scottPhi D (bipDensity G (A a) (B b) / p) * ((#(A a) : ℝ) * (#(B b) : ℝ)) := by
  classical
  let w : ι₁ × ι₂ → ℝ := fun q ↦ (#(A q.1) : ℝ) * (#(B q.2) : ℝ)
  let e : ι₁ × ι₂ → ℝ := fun q ↦ (bipEdgeCount G (A q.1) (B q.2) : ℝ)
  have hw_sum : ∑ q ∈ I ×ˢ J, w q = (#(I.biUnion A) : ℝ) * (#(J.biUnion B) : ℝ) := by
    rw [sum_product, card_biUnion hA, card_biUnion hB]
    simp only [w, ← sum_mul, ← mul_sum, Nat.cast_sum]
  have he_sum : ∑ q ∈ I ×ˢ J, e q = (bipEdgeCount G (I.biUnion A) (J.biUnion B) : ℝ) := by
    rw [sum_product, bipEdgeCount_biUnion_left G I A _ hA]
    simp only [e, Nat.cast_sum, bipEdgeCount_biUnion_right G _ J B hB]
  have hzero : ∀ q ∈ I ×ˢ J, w q = 0 → e q = 0 := fun q _ hwq ↦ by
    dsimp only [w, e] at hwq ⊢
    have hmul0 : #(A q.1) * #(B q.2) = 0 := by exact_mod_cast hwq
    have := bipEdgeCount_le_mul G (A q.1) (B q.2)
    exact_mod_cast (by omega : bipEdgeCount G (A q.1) (B q.2) = 0)
  have hjen := scottPhi_jensen_of_density (I ×ˢ J) w e hD hp
    (fun _ _ ↦ by dsimp only [w]; positivity) (fun _ _ ↦ by dsimp only [e]; positivity) hzero
  rw [hw_sum, he_sum, sum_product] at hjen
  exact hjen

private lemma scottPhi_irregular_quadrant_boost {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {X Y X' Y' : Finset V} {m : ℕ} (hm : 1 ≤ m)
    (hXcard : #X = m) (hYcard : #Y = m) (hX' : X' ⊆ X) (hY' : Y' ⊆ Y)
    {δ D p : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hp : 0 < p) (hD : D = 48 / (δ ^ 2) ^ 2)
    (hcX : δ * (m : ℝ) ≤ (#X' : ℝ)) (hcY : δ * (m : ℝ) ≤ (#Y' : ℝ))
    (hdev : δ * p < |bipDensity G X' Y' - bipDensity G X Y|)
    (hdens : bipDensity G X Y ≤ δ ^ 2 * D * p) :
    (scottPhi D (bipDensity G X Y / p) + δ ^ 6) * (m : ℝ) ^ 2 ≤
      ∑ a : Bool, ∑ b : Bool,
        scottPhi D (bipDensity G (cond a X' (X \ X')) (cond b Y' (Y \ Y')) / p) *
          ((#(cond a X' (X \ X')) : ℝ) * (#(cond b Y' (Y \ Y')) : ℝ)) := by
  let Xb : Bool → Finset V := fun a ↦ cond a X' (X \ X')
  let Yb : Bool → Finset V := fun b ↦ cond b Y' (Y \ Y')
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 := sq_pos_of_pos hm_pos
  have hXsum : (#(Xb false) : ℝ) + (#(Xb true) : ℝ) = (m : ℝ) := by
    dsimp only [Xb, Bool.cond_true, Bool.cond_false]
    exact_mod_cast (card_sdiff_add_card_eq_card hX').trans hXcard
  have hYsum : (#(Yb false) : ℝ) + (#(Yb true) : ℝ) = (m : ℝ) := by
    dsimp only [Yb, Bool.cond_true, Bool.cond_false]
    exact_mod_cast (card_sdiff_add_card_eq_card hY').trans hYcard
  let w : Bool × Bool → ℝ := fun q ↦ ((#(Xb q.1) : ℝ) * (#(Yb q.2) : ℝ)) / (m : ℝ) ^ 2
  let x : Bool × Bool → ℝ := fun q ↦ bipDensity G (Xb q.1) (Yb q.2) / p
  let x₀ : ℝ := bipDensity G X Y / p
  have hwsum : ∑ q : Bool × Bool, w q = 1 := by
    rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool]; dsimp only [w]
    field_simp [hm_pos.ne']; nlinarith [hXsum, hYsum]
  have hwx_term : ∀ q : Bool × Bool,
      w q * x q = ((bipEdgeCount G (Xb q.1) (Yb q.2) : ℝ) / (m : ℝ) ^ 2) / p := fun q ↦ by
    dsimp only [w, x]; rw [bipDensity_def]
    by_cases hprod : (#(Xb q.1) : ℝ) * (#(Yb q.2) : ℝ) = 0
    · have hnat : #(Xb q.1) * #(Yb q.2) = 0 := by exact_mod_cast hprod
      have he0 : bipEdgeCount G (Xb q.1) (Yb q.2) = 0 := by
        have := bipEdgeCount_le_mul G (Xb q.1) (Yb q.2); omega
      simp only [hprod, he0, Nat.cast_zero, zero_div, zero_mul]
    · rcases mul_ne_zero_iff.mp hprod with ⟨h1, h2⟩; field_simp [h1, h2, hm_pos.ne', hp.ne']
  have he_quad : (∑ a : Bool, ∑ b : Bool, bipEdgeCount G (Xb a) (Yb b)) = bipEdgeCount G X Y := by
    simp only [Fintype.sum_bool]; dsimp only [Xb, Yb, Bool.cond_true, Bool.cond_false]
    rw [← bipEdgeCount_union_right G X' disjoint_sdiff_self_right,
      ← bipEdgeCount_union_right G (X \ X') disjoint_sdiff_self_right, union_sdiff_of_subset hY',
      ← bipEdgeCount_union_left G disjoint_sdiff_self_right Y, union_sdiff_of_subset hX']
  have hxavg : ∑ q : Bool × Bool, w q * x q = x₀ := by
    simp_rw [hwx_term]; rw [Fintype.sum_prod_type]; simp only [← sum_div]
    have heR : (∑ a : Bool, ∑ b : Bool, (bipEdgeCount G (Xb a) (Yb b) : ℝ)) =
        (bipEdgeCount G X Y : ℝ) := by exact_mod_cast he_quad
    rw [heR]; dsimp only [x₀]; rw [bipDensity_def, hXcard, hYcard, ← sq]
  have hw₀ : δ ^ 2 ≤ w (true, true) := by
    dsimp only [w, Xb, Yb, Bool.cond_true]; rw [le_div_iff₀ hm2_pos]
    have := mul_le_mul hcX hcY (by positivity) (by positivity); nlinarith
  have hdev' : δ ^ 2 < |x (true, true) - x₀| := by
    dsimp only [x, x₀, Xb, Yb, Bool.cond_true]
    have hdiv : δ < |bipDensity G X' Y' / p - bipDensity G X Y / p| := by
      rwa [← sub_div, abs_div, abs_of_pos hp, lt_div_iff₀ hp]
    nlinarith
  have hboost := scottPhi_irregular_boost Finset.univ (true, true) (mem_univ _) w x
    (sq_pos_of_pos hδ0) (by nlinarith : δ ^ 2 ≤ 1 / 4) hD
    (fun _ _ ↦ by dsimp only [w]; positivity) hwsum
    (fun _ _ ↦ div_nonneg (bipDensity_nonneg G _ _) hp.le) hxavg
    ((div_le_iff₀ hp).mpr hdens) hw₀ hdev'
  have hmul := mul_le_mul_of_nonneg_right hboost hm2_pos.le
  rw [show (δ ^ 2) ^ 3 = δ ^ 6 by ring] at hmul
  refine hmul.trans_eq ?_; rw [sum_mul, Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by
    dsimp only [w, x, Xb, Yb]; field_simp [hm_pos.ne']

private lemma scottPhi_slice_subpartition {V : Type*} [DecidableEq V]
    (G₁ : SimpleGraph V) (A B : Finset V) {m' : ℕ} (hm' : 1 ≤ m')
    {D p : ℝ} (hD : 0 ≤ D) (hp : 0 < p)
    (hclean : ∀ u ∈ A, ∀ v ∈ B, G₁.Adj u v →
      u ∈ Finset.univ.biUnion (sliceSet A m') ∧ v ∈ Finset.univ.biUnion (sliceSet B m')) :
    scottPhi D (bipDensity G₁ A B / p) * ((#A : ℝ) * (#B : ℝ)) ≤
      ∑ r₁ : Fin (#A / m'), ∑ r₂ : Fin (#B / m'),
        scottPhi D (bipDensity G₁ (sliceSet A m' r₁) (sliceSet B m' r₂) / p) * (m' : ℝ) ^ 2 := by
  classical
  let SA := Finset.univ.biUnion (sliceSet A m')
  let SB := Finset.univ.biUnion (sliceSet B m')
  have he_eq : bipEdgeCount G₁ A B = bipEdgeCount G₁ SA SB := by
    refine le_antisymm ?_ (bipEdgeCount_mono_sets
      (biUnion_subset.mpr fun r _ ↦ sliceSet_subset A m' r)
      (biUnion_subset.mpr fun r _ ↦ sliceSet_subset B m' r))
    rw [bipEdgeCount_def, bipEdgeCount_def]; refine card_le_card fun q hq ↦ ?_
    rcases mem_filter.mp hq with ⟨hqAB, hadj⟩; rcases mem_product.mp hqAB with ⟨hqA, hqB⟩
    exact mem_filter.mpr ⟨mem_product.mpr (hclean q.1 hqA q.2 hqB hadj), hadj⟩
  let s : Finset (Fin (#A / m') × Fin (#B / m')) := Finset.univ
  let w : Fin (#A / m') × Fin (#B / m') → ℝ := fun _ ↦ (m' : ℝ) ^ 2
  let e : Fin (#A / m') × Fin (#B / m') → ℝ :=
    fun q ↦ (bipEdgeCount G₁ (sliceSet A m' q.1) (sliceSet B m' q.2) : ℝ)
  have hw_le : ∑ q ∈ s, w q ≤ (#A : ℝ) * (#B : ℝ) := by
    have hprod := Nat.mul_le_mul (Nat.div_mul_le_self #A m') (Nat.div_mul_le_self #B m')
    rw [show (#A / m' * m') * (#B / m' * m') = (#A / m') * (#B / m') * m' ^ 2 by ring] at hprod
    have hsum_w : ∑ q ∈ s, w q = (((#A / m') * (#B / m') * m' ^ 2 : ℕ) : ℝ) := by
      simp only [s, w, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    rw [hsum_w]; exact_mod_cast hprod
  have he_sum : ∑ q ∈ s, e q = (bipEdgeCount G₁ A B : ℝ) := by
    rw [he_eq]
    have hnat : (∑ r₁ : Fin (#A / m'), ∑ r₂ : Fin (#B / m'),
        bipEdgeCount G₁ (sliceSet A m' r₁) (sliceSet B m' r₂)) = bipEdgeCount G₁ SA SB :=
      (sum_congr rfl fun r₁ _ ↦
        (bipEdgeCount_biUnion_right G₁ (sliceSet A m' r₁) Finset.univ (sliceSet B m')
          (fun _ _ _ _ hne ↦ pairwise_disjoint_sliceSet B m' hne)).symm).trans
        (bipEdgeCount_biUnion_left G₁ Finset.univ (sliceSet A m') SB
          (fun _ _ _ _ hne ↦ pairwise_disjoint_sliceSet A m' hne)).symm
    have hsumR : ∑ q ∈ s, e q = (((∑ r₁ : Fin (#A / m'), ∑ r₂ : Fin (#B / m'),
        bipEdgeCount G₁ (sliceSet A m' r₁) (sliceSet B m' r₂)) : ℕ) : ℝ) := by
      dsimp only [s, e]; rw [Fintype.sum_prod_type]; simp only [Nat.cast_sum]
    rw [hsumR]; exact_mod_cast hnat
  have hjen := scottPhi_jensen_subpartition_of_density s w e hD hp
    (fun _ _ ↦ by dsimp only [w]; positivity) (fun _ _ ↦ by dsimp only [e]; positivity)
    (fun _ _ hw0 ↦ absurd hw0 (by dsimp only [w]; positivity)) hw_le
  rw [he_sum] at hjen
  refine hjen.trans_eq ?_; dsimp only [s, w, e]; rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by
    rw [bipDensity_def, card_sliceSet, card_sliceSet, ← sq]

private lemma scottPhi_atom_lipschitz_loss {V : Type*}
    {G₁ G : SimpleGraph V} (hle : G₁ ≤ G) (A B : Finset V) {D p : ℝ} (hD : 0 ≤ D) (hp : 0 < p) :
    scottPhi D (bipDensity G A B / p) * ((#A : ℝ) * (#B : ℝ)) -
        scottPhi D (bipDensity G₁ A B / p) * ((#A : ℝ) * (#B : ℝ)) ≤
      (4 * D / p) * (bipEdgeCount (G \ G₁) A B : ℝ) := by
  set AB : ℝ := (#A : ℝ) * (#B : ℝ)
  by_cases hAB : AB = 0
  · rw [hAB, mul_zero, mul_zero, sub_self]
    exact mul_nonneg (div_nonneg (by linarith) hp.le) (Nat.cast_nonneg _)
  · have hAB_pos : 0 < AB := lt_of_le_of_ne (by dsimp only [AB]; positivity) (Ne.symm hAB)
    have hxy : bipDensity G₁ A B / p ≤ bipDensity G A B / p :=
      div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr (bipEdgeCount_mono_graph hle A B)) hAB_pos.le)
        hp.le
    have hlip := mul_le_mul_of_nonneg_right
      (scottPhi_sub_le_lipschitz hD (div_nonneg (bipDensity_nonneg G₁ A B) hp.le) hxy) hAB_pos.le
    have hsplit : bipEdgeCount G A B = bipEdgeCount G₁ A B + bipEdgeCount (G \ G₁) A B := by
      conv_lhs => rw [← sup_sdiff_cancel_right hle]
      exact bipEdgeCount_sup_of_disjoint fun u _ v _ ⟨h1, h2⟩ ↦
        ((SimpleGraph.sdiff_adj G G₁ u v).mp h2).2 h1
    have hdiff : (bipDensity G A B / p - bipDensity G₁ A B / p) * AB =
        (bipEdgeCount (G \ G₁) A B : ℝ) / p := by
      have hmulH : ∀ H : SimpleGraph V, (bipDensity H A B / p) * AB =
          (bipEdgeCount H A B : ℝ) / p := fun H ↦ by
        rw [bipDensity_def]
        change (((bipEdgeCount H A B : ℝ) / AB) / p) * AB = (bipEdgeCount H A B : ℝ) / p
        rw [div_right_comm, div_mul_cancel₀ _ hAB]
      rw [sub_mul, hmulH G, hmulH G₁, ← sub_div, hsplit, Nat.cast_add, add_sub_cancel_left]
    exact (sub_mul _ _ _).symm.trans_le (hlip.trans_eq (by rw [mul_assoc, hdiff]; ring))

private lemma heavy_pairs_card_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hfree : (SimpleGraph.cycleGraph 4).Free G)
    {t : ℕ} (P : EquitPart V t) (hn1 : 1 ≤ Fintype.card V)
    (htm_ge : (Fintype.card V : ℝ) / 2 ≤ (t : ℝ) * (P.m : ℝ))
    {δ D : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hD : D = 48 / (δ ^ 2) ^ 2)
    (Heavy : Finset (Fin t × Fin t))
    (hHeavy : ∀ q ∈ Heavy,
      δ ^ 2 * D * (1 / Real.sqrt (Fintype.card V : ℝ)) < bipDensity G (P.part q.1) (P.part q.2)) :
    (#Heavy : ℝ) ≤ (δ / 2) * (t : ℝ) ^ 2 := by
  set n := Fintype.card V
  set p : ℝ := 1 / Real.sqrt (n : ℝ)
  have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_posR
  have hp_pos : 0 < p := div_pos one_pos hsqrt_pos
  rcases Nat.eq_zero_or_pos P.m with hmz | hm_posN
  · rw [hmz, Nat.cast_zero, mul_zero] at htm_ge; linarith
  have hm_pos : (0 : ℝ) < (P.m : ℝ) := Nat.cast_pos.mpr hm_posN
  have hHeavy_edges : (#Heavy : ℝ) * (δ ^ 2 * D * p * (P.m : ℝ) ^ 2) ≤
      (bipEdgeCount G Finset.univ Finset.univ : ℝ) := by
    have hterm : ∀ q ∈ Heavy,
        δ ^ 2 * D * p * (P.m : ℝ) ^ 2 ≤ (bipEdgeCount G (P.part q.1) (P.part q.2) : ℝ) := by
      intro q hq; have hd := hHeavy q hq
      rw [bipDensity_def, P.card_part q.1, P.card_part q.2, ← sq] at hd
      exact ((lt_div_iff₀ (sq_pos_of_pos hm_pos)).mp hd).le
    have hprod_eq := Fintype.sum_prod_type fun q : Fin t × Fin t ↦
      bipEdgeCount G (P.part q.1) (P.part q.2)
    have hsub := ((sum_le_sum_of_subset (subset_univ Heavy)).trans_eq hprod_eq).trans
      (sum_all_bipEdgeCount_le G P.disj_parts)
    rw [← nsmul_eq_mul, ← sum_const]
    exact (sum_le_sum hterm).trans (by exact_mod_cast hsub)
  have hbiv2 : (bipEdgeCount G Finset.univ Finset.univ : ℝ) ≤ 2 * p * (n : ℝ) ^ 2 := by
    have hb := bipEdgeCount_le_two_mul_sqrt hfree hn1 Finset.univ zero_le_one le_rfl
      (by simp only [card_univ, one_mul, le_rfl])
    dsimp only [p]; have hsq := Real.mul_self_sqrt hn_posR.le
    rw [Real.sqrt_one, mul_one] at hb; field_simp [hsqrt_pos.ne']; nlinarith [hb, hsq]
  have hm2_ge : (n : ℝ) ^ 2 / 4 ≤ (t : ℝ) ^ 2 * (P.m : ℝ) ^ 2 := by nlinarith [htm_ge]
  have hD_prod : δ ^ 2 * D = 48 / δ ^ 2 := by rw [hD]; field_simp [hδ0.ne']
  have hstep1 : (#Heavy : ℝ) * (12 / δ ^ 2) * (p * (n : ℝ) ^ 2) ≤
      2 * (t : ℝ) ^ 2 * (p * (n : ℝ) ^ 2) := by
    have h1 : (12 / δ ^ 2) * (n : ℝ) ^ 2 ≤ (t : ℝ) ^ 2 * (δ ^ 2 * D * (P.m : ℝ) ^ 2) := by
      rw [hD_prod]; have hm := mul_le_mul_of_nonneg_left hm2_ge (by positivity : 0 ≤ 48 / δ ^ 2)
      ring_nf at hm ⊢; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (Nat.cast_nonneg #Heavy) hp_pos.le)
    have h3 := mul_le_mul_of_nonneg_left (hHeavy_edges.trans hbiv2) (sq_nonneg (t : ℝ))
    linarith
  have hstep2 : (#Heavy : ℝ) * (12 / δ ^ 2) ≤ 2 * (t : ℝ) ^ 2 :=
    le_of_mul_le_mul_right hstep1 (by positivity : 0 < p * (n : ℝ) ^ 2)
  have hδ_inv : 2 ≤ (δ / 2) * (12 / δ ^ 2) := by
    rw [show (δ / 2) * (12 / δ ^ 2) = 6 / δ by field_simp [hδ0.ne']; ring, le_div_iff₀ hδ0]
    linarith only [hδ1]
  have hstep3 : (#Heavy : ℝ) * (12 / δ ^ 2) ≤ (δ / 2) * (t : ℝ) ^ 2 * (12 / δ ^ 2) := by
    have := mul_le_mul_of_nonneg_right hδ_inv (sq_nonneg (t : ℝ)); linarith
  exact le_of_mul_le_mul_right hstep3 (by positivity : 0 < 12 / δ ^ 2)

private lemma irregPairCount_gt_imp_refinement {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hfree : (SimpleGraph.cycleGraph 4).Free G)
    {t : ℕ} (ht : 1 ≤ t) (P : EquitPart V t)
    (hV₀ : (#P.V₀ : ℝ) ≤ (1 / 2) * (Fintype.card V : ℝ))
    {δ D α : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hD : D = 48 / (δ ^ 2) ^ 2)
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 4) (hα_err : 16 * D * Real.sqrt α ≤ δ ^ 7 / 16)
    (hn_large : 2 * ((t * 4 ^ t : ℕ) : ℝ) ≤ α * (Fintype.card V : ℝ))
    (hirreg : δ * (t : ℝ) ^ 2 < (#(irregPairs G P δ (1 / Real.sqrt (Fintype.card V : ℝ))) : ℝ)) :
    ∃ (t' : ℕ) (P' : EquitPart V t'),
      t ≤ t' ∧ t' ≤ max 1 ⌈2 / α⌉₊ * t * 4 ^ t ∧
      (#P'.V₀ : ℝ) ≤ (#P.V₀ : ℝ) + α * (Fintype.card V : ℝ) ∧
      scottPartIndex G D (1 / Real.sqrt (Fintype.card V : ℝ)) P + δ ^ 7 / 16 ≤
        scottPartIndex G D (1 / Real.sqrt (Fintype.card V : ℝ)) P' := by
  classical
  set n := Fintype.card V
  have ht4_pos_nat : 1 ≤ t * 4 ^ t := Nat.mul_pos ht (pow_pos (by decide) t)
  have ht4_pos : (0 : ℝ) < ((t * 4 ^ t : ℕ) : ℝ) := Nat.cast_pos.mpr ht4_pos_nat
  have hn_posR : (0 : ℝ) < (n : ℝ) := by
    have h2 : (2 : ℝ) ≤ 2 * ((t * 4 ^ t : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ≤ 2 * (t * 4 ^ t))
    exact pos_of_mul_pos_right (by linarith [h2.trans hn_large]) hα0.le
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp hn_posR)
  set p : ℝ := 1 / Real.sqrt (n : ℝ)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_posR
  have hp_pos : 0 < p := div_pos one_pos hsqrt_pos
  have hD_pos : 0 < D := by rw [hD]; positivity
  have htm_ge : (n : ℝ) / 2 ≤ (t : ℝ) * (P.m : ℝ) := by
    have hsum : (#P.V₀ : ℝ) + (t : ℝ) * (P.m : ℝ) = (n : ℝ) := by
      exact_mod_cast P.card_V₀_add_mul_eq
    linarith
  have hm1 : 1 ≤ P.m := by
    by_contra hm0; rw [show P.m = 0 by omega, Nat.cast_zero, mul_zero] at htm_ge; linarith
  let IrregSet := irregPairs G P δ p
  let Heavy := (Finset.univ ×ˢ Finset.univ).filter fun q : Fin t × Fin t ↦
    δ ^ 2 * D * p < bipDensity G (P.part q.1) (P.part q.2)
  have hHeavy_le := heavy_pairs_card_le hfree P hn1 htm_ge hδ0 hδ1 hD Heavy
    fun _ hq ↦ (mem_filter.mp hq).2
  let BoostSet := IrregSet \ Heavy
  have hBoost_card : (δ / 2) * (t : ℝ) ^ 2 ≤ (#BoostSet : ℝ) := by
    have hsub : IrregSet ⊆ BoostSet ∪ Heavy := fun q hq ↦
      if hh : q ∈ Heavy then mem_union_right _ hh else mem_union_left _ (mem_sdiff.mpr ⟨hq, hh⟩)
    have hsubR : (#IrregSet : ℝ) ≤ (#BoostSet : ℝ) + (#Heavy : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    linarith
  let Code := Fin t → Bool × Bool
  have hcard_code : Fintype.card Code = 4 ^ t := by
    simp only [Code, Fintype.card_pi, Fintype.card_prod, Fintype.card_bool, prod_const, card_univ,
      Fintype.card_fin]
  obtain ⟨atom, hatom_disj, hatom_union, hatom_ge_old⟩ : ∃ atom : Fin t → Code → Finset V,
      (∀ i, Pairwise fun c₁ c₂ ↦ Disjoint (atom i c₁) (atom i c₂)) ∧
      (∀ i, Finset.univ.biUnion (atom i) = P.part i) ∧
      (∀ i j : Fin t, scottPhi D (bipDensity G (P.part i) (P.part j) / p) * (P.m : ℝ) ^ 2 +
          (if (i, j) ∈ BoostSet then δ ^ 6 * (P.m : ℝ) ^ 2 else 0) ≤
        ∑ c₁ : Code, ∑ c₂ : Code, scottPhi D (bipDensity G (atom i c₁) (atom j c₂) / p) *
          ((#(atom i c₁) : ℝ) * (#(atom j c₂) : ℝ))) := by
    let witX : Fin t → Fin t → Finset V := fun i j ↦
      if h : (i, j) ∈ IrregSet then
        Classical.choose (exists_witness_of_not_isSparseBipRegular (mem_irregPairs_iff.mp h).2)
      else ∅
    let witY : Fin t → Fin t → Finset V := fun i j ↦
      if h : (i, j) ∈ IrregSet then
        Classical.choose (Classical.choose_spec
          (exists_witness_of_not_isSparseBipRegular (mem_irregPairs_iff.mp h).2)).2
      else ∅
    have hwit_spec : ∀ i j, (i, j) ∈ IrregSet → witX i j ⊆ P.part i ∧ witY i j ⊆ P.part j ∧
        δ * (P.m : ℝ) ≤ (#(witX i j) : ℝ) ∧ δ * (P.m : ℝ) ≤ (#(witY i j) : ℝ) ∧
        δ * p < |bipDensity G (witX i j) (witY i j) - bipDensity G (P.part i) (P.part j)| := by
      intro i j hij
      have hspec1 := Classical.choose_spec
        (exists_witness_of_not_isSparseBipRegular (mem_irregPairs_iff.mp hij).2)
      have hspec2 := Classical.choose_spec hspec1.2
      have hX_eq : witX i j =
          Classical.choose
            (exists_witness_of_not_isSparseBipRegular (mem_irregPairs_iff.mp hij).2) := by
        dsimp only [witX]; rw [dite_eq_left_of_eq_true (eq_true hij)]
      have hY_eq : witY i j = Classical.choose (Classical.choose_spec
          (exists_witness_of_not_isSparseBipRegular (mem_irregPairs_iff.mp hij).2)).2 := by
        dsimp only [witY]; rw [dite_eq_left_of_eq_true (eq_true hij)]
      refine ⟨hX_eq ▸ hspec1.1, hY_eq ▸ hspec2.1, ?_, ?_, hX_eq ▸ hY_eq ▸ hspec2.2.2.2⟩
      · rw [hX_eq, ← P.card_part i]; exact hspec2.2.1
      · rw [hY_eq, ← P.card_part j]; exact hspec2.2.2.1
    let sig : Fin t → V → Code := fun i v j ↦ (decide (v ∈ witX i j), decide (v ∈ witY j i))
    let at0 : Fin t → Code → Finset V := fun i c ↦ (P.part i).filter fun v ↦ sig i v = c
    have hdisj0 : ∀ i, Pairwise fun c₁ c₂ : Code ↦ Disjoint (at0 i c₁) (at0 i c₂) :=
      fun _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦
        hne ((mem_filter.mp hv₁).2.symm.trans (mem_filter.mp hv₂).2)
    have hunion0 : ∀ i, Finset.univ.biUnion (at0 i) = P.part i := fun i ↦ by
      ext v; simp only [mem_biUnion, mem_univ, true_and, at0, mem_filter]
      exact ⟨fun ⟨_, hv, _⟩ ↦ hv, fun hv ↦ ⟨sig i v, hv, rfl⟩⟩
    have hbool_sum : ∀ (f : Code → ℝ) (g : Code → Bool),
        (∑ a : Bool, ∑ c ∈ Finset.univ.filter (fun c ↦ g c = a), f c) = ∑ c : Code, f c := by
      intro f g; rw [Fintype.sum_bool, ← sum_union]
      · congr 1; ext c; simp only [mem_union, mem_filter, mem_univ, true_and]; cases g c <;> simp
      · exact Finset.disjoint_left.mpr fun _ hc1 hc2 ↦
          Bool.noConfusion ((mem_filter.mp hc1).2.symm.trans (mem_filter.mp hc2).2)
    refine ⟨at0, hdisj0, hunion0, fun i j ↦ ?_⟩
    split_ifs with hboost
    · rcases mem_sdiff.mp hboost with ⟨hirr_ij, hnot_heavy⟩
      have hnot_h : bipDensity G (P.part i) (P.part j) ≤ δ ^ 2 * D * p := by
        by_contra hgt; push Not at hgt
        exact hnot_heavy (mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ i, mem_univ j⟩, hgt⟩)
      obtain ⟨hXsub, hYsub, hcX, hcY, hdev⟩ := hwit_spec i j hirr_ij
      have hquad := scottPhi_irregular_quadrant_boost G hm1 (P.card_part i) (P.card_part j)
        hXsub hYsub hδ0 hδ1 hp_pos hD hcX hcY hdev hnot_h
      have hquad_to_atom : ∀ a b : Bool,
          scottPhi D (bipDensity G (cond a (witX i j) (P.part i \ witX i j))
              (cond b (witY i j) (P.part j \ witY i j)) / p) *
            ((#(cond a (witX i j) (P.part i \ witX i j)) : ℝ) *
              (#(cond b (witY i j) (P.part j \ witY i j)) : ℝ)) ≤
          ∑ c₁ ∈ Finset.univ.filter (fun c : Code ↦ (c j).1 = a),
            ∑ c₂ ∈ Finset.univ.filter (fun c : Code ↦ (c i).2 = b),
              scottPhi D (bipDensity G (at0 i c₁) (at0 j c₂) / p) *
                ((#(at0 i c₁) : ℝ) * (#(at0 j c₂) : ℝ)) := fun a b ↦ by
        have hIA : (Finset.univ.filter fun c : Code ↦ (c j).1 = a).biUnion (at0 i) =
            cond a (witX i j) (P.part i \ witX i j) := by
          ext v; simp only [at0, sig, mem_biUnion, mem_filter, mem_univ, true_and]; cases a
          · simp only [Bool.cond_false, mem_sdiff]
            exact ⟨by rintro ⟨_, hc, hv, rfl⟩; exact ⟨hv, of_decide_eq_false hc⟩,
              fun ⟨hv, hn⟩ ↦ ⟨_, decide_eq_false hn, hv, rfl⟩⟩
          · simp only [Bool.cond_true]
            exact ⟨by rintro ⟨_, hc, _, rfl⟩; exact of_decide_eq_true hc,
              fun hm ↦ ⟨_, decide_eq_true hm, hXsub hm, rfl⟩⟩
        have hJB : (Finset.univ.filter fun c : Code ↦ (c i).2 = b).biUnion (at0 j) =
            cond b (witY i j) (P.part j \ witY i j) := by
          ext v; simp only [at0, sig, mem_biUnion, mem_filter, mem_univ, true_and]; cases b
          · simp only [Bool.cond_false, mem_sdiff]
            exact ⟨by rintro ⟨_, hc, hv, rfl⟩; exact ⟨hv, of_decide_eq_false hc⟩,
              fun ⟨hv, hn⟩ ↦ ⟨_, decide_eq_false hn, hv, rfl⟩⟩
          · simp only [Bool.cond_true]
            exact ⟨by rintro ⟨_, hc, _, rfl⟩; exact of_decide_eq_true hc,
              fun hm ↦ ⟨_, decide_eq_true hm, hYsub hm, rfl⟩⟩
        rw [← hIA, ← hJB]
        exact scottPhi_pair_jensen G hD_pos.le hp_pos _ _ (at0 i) (at0 j)
          (fun _ _ _ _ hne ↦ hdisj0 i hne) (fun _ _ _ _ hne ↦ hdisj0 j hne)
      have hsum_part := (sum_congr rfl fun _ (_ : _ ∈ Finset.univ) ↦ sum_comm).trans <|
        (sum_congr rfl fun _ _ ↦ sum_congr rfl fun c₁ _ ↦
          hbool_sum (fun c₂ ↦ scottPhi D (bipDensity G (at0 i c₁) (at0 j c₂) / p) *
            ((#(at0 i c₁) : ℝ) * (#(at0 j c₂) : ℝ))) (fun c₂ ↦ (c₂ i).2)).trans
          (hbool_sum _ (fun c₁ ↦ (c₁ j).1))
      exact (add_mul _ _ _).symm.trans_le (hquad.trans
        ((sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ hquad_to_atom a b).trans_eq hsum_part))
    · rw [add_zero]
      have hjen := scottPhi_pair_jensen G hD_pos.le hp_pos Finset.univ Finset.univ
        (at0 i) (at0 j) (fun _ _ _ _ hne ↦ hdisj0 i hne) (fun _ _ _ _ hne ↦ hdisj0 j hne)
      rwa [hunion0 i, hunion0 j, P.card_part i, P.card_part j, ← sq] at hjen
  let m' : ℕ := ⌊α * (n : ℝ) / ((t * 4 ^ t : ℕ) : ℝ)⌋₊
  have hm'1 : 1 ≤ m' :=
    le_trans (by decide : 1 ≤ 2) (Nat.le_floor ((le_div_iff₀ ht4_pos).mpr hn_large))
  have hm'_mul_le : ((t * 4 ^ t : ℕ) : ℝ) * (m' : ℝ) ≤ α * (n : ℝ) :=
    (mul_comm ((t * 4 ^ t : ℕ) : ℝ) (m' : ℝ)).trans_le
      ((le_div_iff₀ ht4_pos).mp (Nat.floor_le (by positivity)))
  let U' := Finset.univ.biUnion fun i : Fin t ↦
    Finset.univ.biUnion fun c : Code ↦ Finset.univ.biUnion (sliceSet (atom i c) m')
  let Δ := (Finset.univ.biUnion P.part) \ U'
  have hΔ_real : (#Δ : ℝ) ≤ α * (n : ℝ) := by
    have hΔ_sub : Δ ⊆ Finset.univ.biUnion fun i : Fin t ↦ Finset.univ.biUnion fun c : Code ↦
        atom i c \ Finset.univ.biUnion (sliceSet (atom i c) m') := fun v hv ↦ by
      rcases mem_sdiff.mp hv with ⟨hv_old, hv_notU⟩
      rcases mem_biUnion.mp hv_old with ⟨i, _, hvi⟩
      rcases mem_biUnion.mp ((hatom_union i) ▸ hvi) with ⟨c, _, hvic⟩
      exact mem_biUnion.mpr ⟨i, mem_univ i, mem_biUnion.mpr ⟨c, mem_univ c, mem_sdiff.mpr
        ⟨hvic, fun hv_sl ↦ hv_notU (mem_biUnion.mpr ⟨i, mem_univ i,
          mem_biUnion.mpr ⟨c, mem_univ c, hv_sl⟩⟩)⟩⟩⟩
    have hΔ_card : #Δ ≤ t * 4 ^ t * m' :=
      (card_le_card hΔ_sub).trans <| card_biUnion_le.trans <|
        (sum_le_sum fun _ _ ↦ card_biUnion_le).trans <|
          (sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ card_sdiff_biUnion_sliceSet_le _ hm'1).trans_eq
            (by simp only [sum_const, card_univ, Fintype.card_fin, hcard_code, smul_eq_mul,
              mul_assoc])
    exact ((Nat.cast_le.mpr hΔ_card).trans_eq (by push_cast; ring)).trans hm'_mul_le
  obtain ⟨t', P', ht_le_t', ht'_le_bound, hV₀'_le, hP'_bij, hP'_m⟩ :
      ∃ (t' : ℕ) (P' : EquitPart V t'), t ≤ t' ∧ t' ≤ max 1 ⌈2 / α⌉₊ * t * 4 ^ t ∧
        (#P'.V₀ : ℝ) ≤ (#P.V₀ : ℝ) + α * (n : ℝ) ∧
        (∀ H : SimpleGraph V, (∑ k₁ : Fin t', ∑ k₂ : Fin t',
            scottPhi D (bipDensity H (P'.part k₁) (P'.part k₂) / p) * (m' : ℝ) ^ 2) =
          ∑ i : Fin t, ∑ j : Fin t, ∑ c₁ : Code, ∑ c₂ : Code,
            ∑ r₁ : Fin (#(atom i c₁) / m'), ∑ r₂ : Fin (#(atom j c₂) / m'),
              scottPhi D (bipDensity H (sliceSet (atom i c₁) m' r₁)
                (sliceSet (atom j c₂) m' r₂) / p) * (m' : ℝ) ^ 2) ∧ P'.m = m' := by
    let Idx := Σ (i : Fin t) (c : Code), Fin (#(atom i c) / m')
    let t' := Fintype.card Idx
    let eIdx : Fin t' ≃ Idx := (Fintype.equivFin Idx).symm
    let newPart : Fin t' → Finset V := fun k ↦
      sliceSet (atom (eIdx k).1 (eIdx k).2.1) m' (eIdx k).2.2
    have hnew_disj : Pairwise fun k₁ k₂ : Fin t' ↦ Disjoint (newPart k₁) (newPart k₂) := by
      intro k₁ k₂ hne; have hne_idx : eIdx k₁ ≠ eIdx k₂ := fun h ↦ hne (eIdx.injective h)
      dsimp only [newPart]
      rcases hp1 : eIdx k₁ with ⟨i₁, c₁, r₁⟩; rcases hp2 : eIdx k₂ with ⟨i₂, c₂, r₂⟩
      rw [hp1, hp2] at hne_idx
      by_cases hi : i₁ = i₂
      · subst hi; by_cases hc : c₁ = c₂
        · subst hc; exact pairwise_disjoint_sliceSet (atom i₁ c₁) m'
            (fun hr ↦ hne_idx (congrArg (fun r ↦ (⟨i₁, c₁, r⟩ : Idx)) hr))
        · exact (hatom_disj i₁ hc).mono (sliceSet_subset _ _ _) (sliceSet_subset _ _ _)
      · exact (P.disj_parts hi).mono
          ((sliceSet_subset _ _ _).trans ((hatom_union i₁) ▸ subset_biUnion_of_mem _ (mem_univ c₁)))
          ((sliceSet_subset _ _ _).trans ((hatom_union i₂) ▸ subset_biUnion_of_mem _ (mem_univ c₂)))
    have hU'_eq : Finset.univ.biUnion newPart = U' := by
      ext v; simp only [U', newPart, mem_biUnion, mem_univ, true_and]
      exact ⟨fun ⟨k, hv⟩ ↦ ⟨(eIdx k).1, (eIdx k).2.1, (eIdx k).2.2, hv⟩,
        fun ⟨i, c, r, hv⟩ ↦ ⟨eIdx.symm ⟨i, c, r⟩, by rwa [Equiv.apply_symm_apply]⟩⟩
    let P' : EquitPart V t' :=
      { V₀ := Finset.univ \ U', part := newPart, m := m', disj_parts := hnew_disj
        disj_V₀ := fun k ↦ disjoint_sdiff_self_left.mono_right
          (hU'_eq ▸ subset_biUnion_of_mem newPart (mem_univ k))
        cover := by rw [hU'_eq]; exact sdiff_union_of_subset (subset_univ U')
        card_part := fun _ ↦ card_sliceSet _ m' _ }
    have hV₀'_le : (#P'.V₀ : ℝ) ≤ (#P.V₀ : ℝ) + α * (n : ℝ) := by
      have hV₀'_sub : P'.V₀ ⊆ P.V₀ ∪ Δ := fun v hv ↦ by
        have hcov : v ∈ P.V₀ ∨ v ∈ Finset.univ.biUnion P.part := by
          simpa only [mem_union] using (Finset.ext_iff.mp P.cover v).mpr (mem_univ v)
        exact mem_union.mpr (hcov.imp id fun hvP ↦ mem_sdiff.mpr ⟨hvP, (mem_sdiff.mp hv).2⟩)
      have hcR : (#P'.V₀ : ℝ) ≤ (#P.V₀ : ℝ) + (#Δ : ℝ) := by
        exact_mod_cast (card_le_card hV₀'_sub).trans (card_union_le _ _)
      linarith
    have ht'_mul_eq : (t' : ℝ) * (m' : ℝ) + (#P'.V₀ : ℝ) = (n : ℝ) := by
      have hcast : (#P'.V₀ : ℝ) + (t' : ℝ) * (m' : ℝ) = (n : ℝ) := by
        exact_mod_cast P'.card_V₀_add_mul_eq
      linarith
    have hαn_quarter := mul_le_mul_of_nonneg_right hα1 hn_posR.le
    have ht_le_t' : t ≤ t' := by
      have h4 : 4 * t ≤ t * 4 ^ t := by
        have := le_self_pow₀ (by norm_num : 1 ≤ 4) (by omega : t ≠ 0); nlinarith
      have h4R : 4 * (t : ℝ) * (m' : ℝ) ≤ ((t * 4 ^ t : ℕ) : ℝ) * (m' : ℝ) := by
        have h := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr h4) (Nat.cast_nonneg m')
        push_cast at h ⊢; linarith only [h]
      have hm'_posR : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr hm'1
      have hle : (t : ℝ) * (m' : ℝ) ≤ (t' : ℝ) * (m' : ℝ) := by
        linarith only [hV₀, hV₀'_le, ht'_mul_eq, hαn_quarter, hm'_mul_le, h4R]
      exact Nat.cast_le.mp (le_of_mul_le_mul_right hle hm'_posR)
    have ht'_le_bound : t' ≤ max 1 ⌈2 / α⌉₊ * t * 4 ^ t := by
      have hquot2 : 2 ≤ α * (n : ℝ) / ((t * 4 ^ t : ℕ) : ℝ) := (le_div_iff₀ ht4_pos).mpr hn_large
      have hfl1 := Nat.lt_floor_add_one (α * (n : ℝ) / ((t * 4 ^ t : ℕ) : ℝ))
      have hm'_lb : α * (n : ℝ) / (2 * ((t * 4 ^ t : ℕ) : ℝ)) ≤ (m' : ℝ) := by
        dsimp only [m']
        rw [show α * (n : ℝ) / (2 * ((t * 4 ^ t : ℕ) : ℝ)) =
          (α * (n : ℝ) / ((t * 4 ^ t : ℕ) : ℝ)) / 2 by ring]; linarith
      have ht'm'_le_n : (t' : ℝ) * (m' : ℝ) ≤ (n : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) #P'.V₀]
      have hmul := (mul_le_mul_of_nonneg_left hm'_lb (Nat.cast_nonneg t')).trans ht'm'_le_n
      rw [show (t' : ℝ) * (α * (n : ℝ) / (2 * ((t * 4 ^ t : ℕ) : ℝ))) =
        (n : ℝ) * ((t' : ℝ) * α / (2 * ((t * 4 ^ t : ℕ) : ℝ))) by ring] at hmul
      have h1 : (t' : ℝ) * α / (2 * ((t * 4 ^ t : ℕ) : ℝ)) ≤ 1 :=
        le_of_mul_le_mul_left (hmul.trans_eq (mul_one (n : ℝ)).symm) hn_posR
      have ht'_leR : (t' : ℝ) ≤ (2 / α) * ((t * 4 ^ t : ℕ) : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hα0]; exact (div_le_one (by positivity)).mp h1
      have hceil : 2 / α ≤ ((max 1 ⌈2 / α⌉₊ : ℕ) : ℝ) :=
        (Nat.le_ceil (2 / α)).trans (Nat.cast_le.mpr (le_max_right 1 ⌈2 / α⌉₊))
      exact Nat.cast_le.mp (ht'_leR.trans
        ((mul_le_mul_of_nonneg_right hceil ht4_pos.le).trans_eq (by push_cast; ring)))
    refine ⟨t', P', ht_le_t', ht'_le_bound, hV₀'_le, fun H ↦ ?_, rfl⟩
    dsimp only [P', newPart]
    let Φ : Idx → Idx → ℝ := fun q₁ q₂ ↦
      scottPhi D (bipDensity H (sliceSet (atom q₁.1 q₁.2.1) m' q₁.2.2)
        (sliceSet (atom q₂.1 q₂.2.1) m' q₂.2.2) / p) * (m' : ℝ) ^ 2
    have hswap : (∑ k₁ : Fin t', ∑ k₂ : Fin t', Φ (eIdx k₁) (eIdx k₂)) =
        ∑ q₁ : Idx, ∑ q₂ : Idx, Φ q₁ q₂ := by
      refine (Fintype.sum_equiv eIdx (fun k₁ ↦ ∑ k₂ : Fin t', Φ (eIdx k₁) (eIdx k₂))
        (fun q₁ ↦ ∑ q₂ : Idx, Φ q₁ q₂) ?_)
      intro k₁; exact Fintype.sum_equiv eIdx _ _ fun _ ↦ rfl
    change (∑ k₁ : Fin t', ∑ k₂ : Fin t', Φ (eIdx k₁) (eIdx k₂)) = _
    have hsum_q1 : (∑ q₁ : Idx, ∑ q₂ : Idx, Φ q₁ q₂) =
        ∑ i : Fin t, ∑ c₁ : Code, ∑ r₁ : Fin (#(atom i c₁) / m'), ∑ q₂ : Idx,
          Φ ⟨i, c₁, r₁⟩ q₂ := by
      rw [Fintype.sum_sigma (fun q₁ : Idx ↦ ∑ q₂ : Idx, Φ q₁ q₂)]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [Fintype.sum_sigma (M := ℝ)
        (fun q₁ : (c : Code) × Fin (#(atom i c) / m') ↦ ∑ q₂ : Idx, Φ ⟨i, q₁.1, q₁.2⟩ q₂)]
    have hsum_q2 : ∀ (i : Fin t) (c₁ : Code) (r₁ : Fin (#(atom i c₁) / m')),
        (∑ q₂ : Idx, Φ ⟨i, c₁, r₁⟩ q₂) =
          ∑ j : Fin t, ∑ c₂ : Code, ∑ r₂ : Fin (#(atom j c₂) / m'),
            Φ ⟨i, c₁, r₁⟩ ⟨j, c₂, r₂⟩ := fun i c₁ r₁ ↦ by
      rw [Fintype.sum_sigma (fun q₂ : Idx ↦ Φ ⟨i, c₁, r₁⟩ q₂)]
      refine sum_congr rfl fun j _ ↦ ?_
      exact Fintype.sum_sigma (M := ℝ)
        (fun q₂ : (c : Code) × Fin (#(atom j c) / m') ↦ Φ ⟨i, c₁, r₁⟩ ⟨j, q₂.1, q₂.2⟩)
    rw [hswap, hsum_q1]
    simp_rw [hsum_q2, Φ]
    refine sum_congr rfl fun _ _ ↦ ?_
    rw [sum_comm]; refine sum_congr rfl fun _ _ ↦ ?_
    rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_comm
  obtain ⟨G₁, hG₁_le, hG₁_adj⟩ :
      ∃ G₁ : SimpleGraph V, G₁ ≤ G ∧ ∀ u v, G₁.Adj u v ↔ G.Adj u v ∧ u ∉ Δ ∧ v ∉ Δ :=
    ⟨{ Adj := fun u v ↦ G.Adj u v ∧ u ∉ Δ ∧ v ∉ Δ
       symm := ⟨fun _ _ ⟨h1, h2, h3⟩ ↦ ⟨h1.symm, h3, h2⟩⟩
       loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩ }, fun _ _ h ↦ h.1, fun _ _ ↦ Iff.rfl⟩
  let atomTerm : SimpleGraph V → Fin t → Fin t → ℝ := fun H i j ↦
    ∑ c₁ : Code, ∑ c₂ : Code,
      scottPhi D (bipDensity H (atom i c₁) (atom j c₂) / p) *
        ((#(atom i c₁) : ℝ) * (#(atom j c₂) : ℝ))
  have hatom_lip : (∑ i : Fin t, ∑ j : Fin t, atomTerm G i j) -
      (∑ i : Fin t, ∑ j : Fin t, atomTerm G₁ i j) ≤
        (8 * D / p) * (bipEdgeCount G Δ Finset.univ : ℝ) := by
    simp_rw [← sum_sub_distrib]
    have hpair_lip : ∀ i j : Fin t, atomTerm G i j - atomTerm G₁ i j ≤
        (4 * D / p) * (bipEdgeCount (G \ G₁) (P.part i) (P.part j) : ℝ) := fun i j ↦ by
      dsimp only [atomTerm]; simp_rw [← sum_sub_distrib]
      refine (sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦
        scottPhi_atom_lipschitz_loss hG₁_le _ _ hD_pos.le hp_pos).trans_eq ?_
      simp only [← mul_sum, ← Nat.cast_sum]; congr 2
      rw [← hatom_union i, ← hatom_union j,
        bipEdgeCount_biUnion_left (G \ G₁) Finset.univ (atom i) _
          (fun _ _ _ _ hne ↦ hatom_disj i hne)]
      exact sum_congr rfl fun _ _ ↦
        (bipEdgeCount_biUnion_right (G \ G₁) _ Finset.univ (atom j)
          (fun _ _ _ _ hne ↦ hatom_disj j hne)).symm
    have hsdiff_le : bipEdgeCount (G \ G₁) Finset.univ Finset.univ ≤
        2 * bipEdgeCount G Δ Finset.univ := by
      have huniv : Δ ∪ (Finset.univ \ Δ) = Finset.univ := union_sdiff_of_subset (subset_univ Δ)
      have hdisjΔ : Disjoint Δ (Finset.univ \ Δ) := disjoint_sdiff_self_right
      have hzero : bipEdgeCount (G \ G₁) (Finset.univ \ Δ) (Finset.univ \ Δ) = 0 := by
        rw [bipEdgeCount_def, card_eq_zero, filter_eq_empty_iff]
        intro q hq hadj; rcases mem_product.mp hq with ⟨hq1, hq2⟩
        rcases (SimpleGraph.sdiff_adj G G₁ q.1 q.2).mp hadj with ⟨hG, hnotG₁⟩
        exact hnotG₁ ((hG₁_adj q.1 q.2).mpr ⟨hG, (mem_sdiff.mp hq1).2, (mem_sdiff.mp hq2).2⟩)
      have h1 := bipEdgeCount_union_left (G \ G₁) hdisjΔ Finset.univ; rw [huniv] at h1
      have h2 := bipEdgeCount_union_right (G \ G₁) (Finset.univ \ Δ) hdisjΔ
      rw [huniv, hzero, add_zero] at h2
      have hb1 := bipEdgeCount_mono_graph (sdiff_le : G \ G₁ ≤ G) Δ Finset.univ
      have hb2 := ((bipEdgeCount_mono_sets (subset_univ (Finset.univ \ Δ))
        (subset_rfl : Δ ⊆ Δ)).trans (bipEdgeCount_mono_graph (sdiff_le : G \ G₁ ≤ G) Finset.univ Δ)
        ).trans_eq (bipEdgeCount_comm G _ Δ)
      omega
    refine (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ hpair_lip i j).trans ?_
    simp only [← mul_sum, ← Nat.cast_sum]
    exact (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr ((sum_all_bipEdgeCount_le (G \ G₁) P.disj_parts).trans hsdiff_le))
      (by positivity)).trans_eq (by push_cast; ring)
  have hatom_to_P' : (1 / (n : ℝ) ^ 2) * (∑ i : Fin t, ∑ j : Fin t, atomTerm G₁ i j) ≤
      scottPartIndex G D p P' := by
    have hclean_atom : ∀ (i : Fin t) (c : Code) (u : V),
        u ∈ atom i c → u ∉ Δ → u ∈ Finset.univ.biUnion (sliceSet (atom i c) m') := by
      intro i c u hu hnotΔ
      have huP := subset_biUnion_of_mem P.part (mem_univ i)
        ((hatom_union i) ▸ subset_biUnion_of_mem (atom i) (mem_univ c) hu)
      have huU' : u ∈ U' := by by_contra hnotU'; exact hnotΔ (mem_sdiff.mpr ⟨huP, hnotU'⟩)
      rcases mem_biUnion.mp huU' with ⟨i', _, hi'⟩
      rcases mem_biUnion.mp hi' with ⟨c', _, hc'⟩
      have hu_ic' := (biUnion_subset.mpr fun r _ ↦ sliceSet_subset _ _ r) hc'
      have hii' : i = i' := by
        by_contra hne; exact Finset.disjoint_left.mp (P.disj_parts hne)
          ((hatom_union i) ▸ subset_biUnion_of_mem (atom i) (mem_univ c) hu)
          ((hatom_union i') ▸ subset_biUnion_of_mem (atom i') (mem_univ c') hu_ic')
      subst hii'
      have hcc' : c = c' := by
        by_contra hne; exact Finset.disjoint_left.mp (hatom_disj i hne) hu hu_ic'
      subst hcc'; exact hc'
    have hstep_G₁ : (∑ i : Fin t, ∑ j : Fin t, atomTerm G₁ i j) ≤
        ∑ k₁ : Fin t', ∑ k₂ : Fin t',
          scottPhi D (bipDensity G₁ (P'.part k₁) (P'.part k₂) / p) * (P'.m : ℝ) ^ 2 := by
      rw [hP'_m, hP'_bij G₁]
      exact sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ sum_le_sum fun c₁ _ ↦ sum_le_sum fun c₂ _ ↦
        scottPhi_slice_subpartition G₁ (atom i c₁) (atom j c₂) hm'1 hD_pos.le hp_pos
          (fun u hu v hv hadj ↦ ⟨hclean_atom i c₁ u hu ((hG₁_adj u v).mp hadj).2.1,
            hclean_atom j c₂ v hv ((hG₁_adj u v).mp hadj).2.2⟩)
    have hmono_G : scottPartIndex G₁ D p P' ≤ scottPartIndex G D p P' := by
      unfold scottPartIndex
      refine mul_le_mul_of_nonneg_left
        (sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ ?_) (by positivity)
      exact mul_le_mul_of_nonneg_right
        (scottPhi_mono hD_pos.le (div_nonneg (bipDensity_nonneg G₁ _ _) hp_pos.le)
          (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
            (Nat.cast_le.mpr (bipEdgeCount_mono_graph hG₁_le _ _))
            (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) hp_pos.le)) (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_left hstep_G₁ (by positivity)).trans hmono_G
  have hloss_bound :
      (1 / (n : ℝ) ^ 2) * ((8 * D / p) * (bipEdgeCount G Δ Finset.univ : ℝ)) ≤ δ ^ 7 / 16 := by
    have hΔ_edges :=
      bipEdgeCount_le_two_mul_sqrt hfree hn1 Δ hα0.le (by linarith only [hα1]) hΔ_real
    have hsimp : (1 / (n : ℝ) ^ 2) *
        ((8 * D / p) * (2 * Real.sqrt α * (n : ℝ) * Real.sqrt (n : ℝ))) = 16 * D * Real.sqrt α := by
      dsimp only [p]; have hsq := Real.mul_self_sqrt hn_posR.le
      have hdiv : 8 * D / (1 / Real.sqrt (n : ℝ)) = 8 * D * Real.sqrt (n : ℝ) := by
        field_simp [hsqrt_pos.ne']
      rw [hdiv, show (1 / (n : ℝ) ^ 2) *
        ((8 * D * Real.sqrt (n : ℝ)) * (2 * Real.sqrt α * (n : ℝ) * Real.sqrt (n : ℝ))) =
        16 * D * Real.sqrt α * ((n : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) / (n : ℝ) ^ 2)
        by ring, hsq]; field_simp [hn_posR.ne']
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hΔ_edges (by positivity)) (by positivity)).trans
        (hsimp.trans_le hα_err)
  have hboost_total : scottPartIndex G D p P + δ ^ 7 / 8 ≤
      (1 / (n : ℝ) ^ 2) * (∑ i : Fin t, ∑ j : Fin t, atomTerm G i j) := by
    have hsum_boost : (∑ i : Fin t, ∑ j : Fin t,
        (if (i, j) ∈ BoostSet then δ ^ 6 * (P.m : ℝ) ^ 2 else 0)) =
          (#BoostSet : ℝ) * (δ ^ 6 * (P.m : ℝ) ^ 2) := by
      rw [← Fintype.sum_prod_type fun q : Fin t × Fin t ↦
        if q ∈ BoostSet then δ ^ 6 * (P.m : ℝ) ^ 2 else 0, ← sum_filter, filter_mem_eq_inter,
        inter_eq_right.mpr (subset_univ BoostSet), sum_const, nsmul_eq_mul]
    have hlb : δ ^ 7 / 8 ≤ (1 / (n : ℝ) ^ 2) * ((#BoostSet : ℝ) * (δ ^ 6 * (P.m : ℝ) ^ 2)) := by
      have h1 := mul_le_mul_of_nonneg_right hBoost_card (by positivity : 0 ≤ δ ^ 6 * (P.m : ℝ) ^ 2)
      have h2 : (n : ℝ) ^ 2 / 4 ≤ (t : ℝ) ^ 2 * (P.m : ℝ) ^ 2 := by nlinarith only [htm_ge, hn_posR]
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ δ ^ 7 / 2)
      rw [one_div_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hn_posR)]; linarith only [h1, h3]
    have hsum_add := sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hatom_ge_old i j
    simp only [sum_add_distrib] at hsum_add; rw [hsum_boost] at hsum_add
    have hmul := mul_le_mul_of_nonneg_left hsum_add (by positivity : 0 ≤ 1 / (n : ℝ) ^ 2)
    rw [mul_add] at hmul; unfold scottPartIndex; linarith only [hlb, hmul]
  refine ⟨t', P', ht_le_t', ht'_le_bound, hV₀'_le, ?_⟩
  have hlip_div := mul_le_mul_of_nonneg_left hatom_lip (by positivity : 0 ≤ 1 / (n : ℝ) ^ 2)
  rw [mul_sub] at hlip_div; linarith only [hboost_total, hlip_div, hloss_bound, hatom_to_P']

private def scottTower (B t₀ : ℕ) : ℕ → ℕ
  | 0 => t₀
  | s + 1 => B * scottTower B t₀ s * 4 ^ scottTower B t₀ s

private lemma scottTower_mono {B t₀ : ℕ} (hB : 1 ≤ B) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    scottTower B t₀ s₁ ≤ scottTower B t₀ s₂ := by
  induction hs with
  | refl => exact le_rfl
  | @step k _ ih =>
    dsimp only [scottTower]
    have hBpow : 1 ≤ B * 4 ^ scottTower B t₀ k := Nat.mul_pos hB (pow_pos (by decide) _)
    exact ih.trans
      (((Nat.mul_one _).symm.trans_le (Nat.mul_le_mul_left _ hBpow)).trans_eq (by ring))

/-- **Scott's Sparse Graph Regularity Lemma for $C_4$-free Graphs**: for every `t₀ ≥ 1` and
`δ, τ ∈ (0, 1/2]`, there exist `T_max ≥ t₀` and `N_reg ≥ 1` such that every $C_4$-free graph on
`n ≥ N_reg` vertices admits an equitable partition into `t ∈ [t₀, T_max]` parts of common size
`P.m ≥ 1` with `#P.V₀ ≤ τ * n` and at most `δ * t ^ 2` irregular ordered pairs at density scale
`p = n ^ (-1/2)`. -/
theorem scott_sparse_regularity_c4_free {t₀ : ℕ} (ht₀ : 1 ≤ t₀)
    {δ τ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 2) :
    ∃ (T_max N_reg : ℕ), t₀ ≤ T_max ∧ 1 ≤ N_reg ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        N_reg ≤ Fintype.card V → (SimpleGraph.cycleGraph 4).Free G →
        ∃ (t : ℕ) (P : EquitPart V t),
          t₀ ≤ t ∧ t ≤ T_max ∧ 1 ≤ P.m ∧ (#P.V₀ : ℝ) ≤ τ * (Fintype.card V : ℝ) ∧
          (#(irregPairs G P δ (1 / Real.sqrt (Fintype.card V : ℝ))) : ℝ) ≤ δ * (t : ℝ) ^ 2 := by
  let D : ℝ := 48 / (δ ^ 2) ^ 2
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  let S_max : ℕ := ⌈128 * D / δ ^ 7⌉₊ + 1
  have hS_pos : (0 : ℝ) < (S_max : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  let α : ℝ := min (1 / 4) (min (τ / (2 * (S_max : ℝ))) ((δ ^ 7 / (256 * D)) ^ 2))
  have hα0 : 0 < α := lt_min (by norm_num)
    (lt_min (div_pos hτ0 (by positivity)) (sq_pos_of_pos (div_pos (pow_pos hδ0 7) (by positivity))))
  have hα1 : α ≤ 1 / 4 := min_le_left _ _
  have hα_τ : (S_max : ℝ) * α ≤ τ / 2 :=
    (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hS_pos.le).trans_eq
      (by field_simp [hS_pos.ne'])
  have hα_err : 16 * D * Real.sqrt α ≤ δ ^ 7 / 16 := by
    have hsqrt_le : Real.sqrt α ≤ δ ^ 7 / (256 * D) :=
      (Real.sqrt_le_sqrt ((min_le_right _ _).trans (min_le_right _ _))).trans_eq
        (Real.sqrt_sq (by positivity))
    exact (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)).trans_eq
      (by field_simp [hD_pos.ne']; ring)
  let B : ℕ := max 1 ⌈2 / α⌉₊
  have hB1 : 1 ≤ B := le_max_left _ _
  let T_max : ℕ := scottTower B t₀ S_max
  let N_reg : ℕ := max (max 1 t₀)
    (max ⌈(2 : ℝ) * (t₀ : ℝ) / τ⌉₊ ⌈(2 : ℝ) * ((T_max * 4 ^ T_max : ℕ) : ℝ) / α⌉₊)
  refine ⟨T_max, N_reg, scottTower_mono hB1 (Nat.zero_le S_max),
    (le_max_left 1 t₀).trans (le_max_left _ _), fun {V} _ _ G hn hfree ↦ ?_⟩
  set n := Fintype.card V
  have hn1 : 1 ≤ n := ((le_max_left 1 t₀).trans (le_max_left _ _)).trans hn
  have hnt₀ : t₀ ≤ n := ((le_max_right 1 t₀).trans (le_max_left _ _)).trans hn
  have hn_τ : (t₀ : ℝ) ≤ (τ / 2) * (n : ℝ) := by
    have h2 : (2 : ℝ) * (t₀ : ℝ) / τ ≤ (n : ℝ) := (Nat.le_ceil _).trans
      (by exact_mod_cast (((le_max_left _ _).trans (le_max_right _ _)).trans hn))
    linarith [(div_le_iff₀ hτ0).mp h2]
  have hn_α : 2 * ((T_max * 4 ^ T_max : ℕ) : ℝ) ≤ α * (n : ℝ) := by
    have h2 : (2 : ℝ) * ((T_max * 4 ^ T_max : ℕ) / α) ≤ (n : ℝ) := by
      rw [← mul_div_assoc]; exact (Nat.le_ceil _).trans
        (by exact_mod_cast (((le_max_right _ _).trans (le_max_right _ _)).trans hn))
    exact ((div_le_iff₀ hα0).mp (by rwa [← mul_div_assoc] at h2)).trans_eq (mul_comm _ _)
  have hloop : ∀ (rem s : ℕ), rem + s = S_max → ∀ (t : ℕ) (P : EquitPart V t),
      t₀ ≤ t → t ≤ scottTower B t₀ s → (#P.V₀ : ℝ) ≤ (τ / 2 + (s : ℝ) * α) * (n : ℝ) →
      (s : ℝ) * (δ ^ 7 / 16) ≤ scottPartIndex G D (1 / Real.sqrt (n : ℝ)) P →
      ∃ (t_f : ℕ) (P_f : EquitPart V t_f), t₀ ≤ t_f ∧ t_f ≤ T_max ∧ 1 ≤ P_f.m ∧
        (#P_f.V₀ : ℝ) ≤ τ * (n : ℝ) ∧
        (#(irregPairs G P_f δ (1 / Real.sqrt (n : ℝ))) : ℝ) ≤ δ * (t_f : ℝ) ^ 2 := by
    intro rem; induction rem with
    | zero =>
      intro s hs t P _ _ _ hind; exfalso; rw [Nat.zero_add] at hs; subst hs
      have hub := scottPartIndex_le_eight_mul hfree hD_pos.le hn1 P
      have hc : 128 * D / δ ^ 7 < (S_max : ℝ) := by
        dsimp only [S_max]; push_cast; linarith [Nat.le_ceil (128 * D / δ ^ 7)]
      have hpos : 0 < δ ^ 7 := pow_pos hδ0 7
      have hmul := mul_lt_mul_of_pos_right hc (by positivity : 0 < δ ^ 7 / 16)
      rw [show (128 * D / δ ^ 7) * (δ ^ 7 / 16) = 8 * D by field_simp [hpos.ne']; ring] at hmul
      linarith
    | succ rem' ih =>
      intro s hs t P ht₀_t ht_tow hV₀_s hind
      have hs_le : s ≤ S_max := by omega
      have hV₀_τ : (#P.V₀ : ℝ) ≤ τ * (n : ℝ) := by
        have hsα := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs_le) hα0.le).trans hα_τ
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hV₀_half : (#P.V₀ : ℝ) ≤ (1 / 2) * (n : ℝ) :=
        hV₀_τ.trans (mul_le_mul_of_nonneg_right hτ1 (Nat.cast_nonneg (α := ℝ) n))
      have ht_T : t ≤ T_max := ht_tow.trans (scottTower_mono hB1 hs_le)
      by_cases hreg : (#(irregPairs G P δ (1 / Real.sqrt (n : ℝ))) : ℝ) ≤ δ * (t : ℝ) ^ 2
      · have hm1 : 1 ≤ P.m := by
          by_contra hm0
          have hsum : (#P.V₀ : ℝ) + (t : ℝ) * (P.m : ℝ) = (n : ℝ) := by
            exact_mod_cast P.card_V₀_add_mul_eq
          rw [show P.m = 0 by omega, Nat.cast_zero, mul_zero] at hsum
          linarith [show (0 : ℝ) < (n : ℝ) from Nat.cast_pos.mpr (by omega)]
        exact ⟨t, P, ht₀_t, ht_T, hm1, hV₀_τ, hreg⟩
      · push Not at hreg
        have ht4_le : ((t * 4 ^ t : ℕ) : ℝ) ≤ ((T_max * 4 ^ T_max : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_le_mul ht_T (Nat.pow_le_pow_right (by decide) ht_T)
        obtain ⟨t', P', ht_le_t', ht'_ub, hV₀'_le, hind'⟩ :=
          irregPairCount_gt_imp_refinement hfree (ht₀.trans ht₀_t) P hV₀_half
            hδ0 hδ1 rfl hα0 hα1 hα_err (by linarith) hreg
        have ht'_tow : t' ≤ scottTower B t₀ (s + 1) :=
          ht'_ub.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ ht_tow)
            (Nat.pow_le_pow_right (by decide) ht_tow))
        refine ih (s + 1) (by omega) t' P' (ht₀_t.trans ht_le_t') ht'_tow ?_ ?_
        · push_cast; nlinarith
        · push_cast; linarith
  let P₀ := initEquitPart V ht₀ hnt₀
  have hV₀_0 : (#P₀.V₀ : ℝ) ≤ (τ / 2 + ((0 : ℕ) : ℝ) * α) * (n : ℝ) := by
    simp only [Nat.cast_zero, zero_mul, add_zero]
    exact (by exact_mod_cast card_V₀_initEquitPart_le ht₀ hnt₀ : (#P₀.V₀ : ℝ) ≤ _).trans hn_τ
  have hind_0 : ((0 : ℕ) : ℝ) * (δ ^ 7 / 16) ≤ scottPartIndex G D (1 / Real.sqrt (n : ℝ)) P₀ := by
    simp only [Nat.cast_zero, zero_mul]
    exact scottPartIndex_nonneg G hD_pos.le
      (div_pos one_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))) P₀
  exact hloop S_max 0 (Nat.add_zero S_max) t₀ P₀ le_rfl le_rfl hV₀_0 hind_0

end ScottSparseRegularity

end Papers.arxiv_2608_24740
