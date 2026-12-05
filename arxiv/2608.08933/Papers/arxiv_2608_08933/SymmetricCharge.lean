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

public import Papers.arxiv_2608_08933.ThreeTwoPerms
public import Papers.arxiv_2608_08933.TopLayer

import PaperLib.LinearAlgebra.Permanent.Hafnian
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# The Symmetric Charge Inequality

This module formalizes Section 5 (up through Theorem 5.3) of Yair Lavi, "The Maximum of
$\mathrm{per}(I-A)$ in Odd Order" (`arXiv:2608.08933v1`), proving the sharp triangle-charge
inequality `m_k(X) - Q_3(X) ≤ 1 / 2` for symmetric doubly stochastic matrices of odd order
`2 * k + 1`.

## Main declarations

* `releasedWeight`, `releasedWeight_of_isSymm`, `sum_releasedWeight_of_isSymm`: the released-path
  weight `h(v, u, w; ν)` (`(5.1)`).
* `releasedMass`, `releasedMass_eq_sum_triple`: total released-path mass `B(X)` (`(5.3)`).
* `releasedMass_sub_two_mul_evenCycleMass_eq_sum_triple`,
  `releasedMass_sub_two_mul_evenCycleMass_eq`, `two_mul_evenCycleMass_le_releasedMass`: Lemma 5.1
  (`(5.4)` and the explicit slack identity `(5.5)`).
* `releasedCompletion`, `prodMass_releasedCompletion_of_isSymm`,
  `sum_prodMass_releasedCompletion_eq_releasedWeight`: terminal-row completion of `(5.2)` via
  `w ↦ t` and its row-sum identity.
* `residualMaps`, `residualMass`, `mutualPair_releasedCompletion_iff`,
  `disjoint_residualMaps_evenCycleMaps`, `disjoint_residualMaps_threeTwoPermMaps`,
  `completion_identity`: residual maps, unique reconstruction, disjointness, and Lemma 5.2
  (`(5.6)`--`(5.7)`).
* `symmetric_triangle_charge`: Theorem 5.3 (`(5.8)`).

## Source correspondence

Corresponds to `kim-roush-odd-order-maximum.tex`
(`arXiv:2608.08933v1`), Section 5:
* Equations `(5.1)`--`(5.3)`: `releasedWeight`, `releasedMass`, `releasedCompletion`.
* Lemma 5.1 (`(5.4)`--`(5.5)`): `two_mul_evenCycleMass_le_releasedMass`,
  `releasedMass_sub_two_mul_evenCycleMass_eq`,
  `releasedMass_sub_two_mul_evenCycleMass_eq_sum_triple`.
* Lemma 5.2 (`(5.6)`--`(5.7)`): `residualMaps`, `residualMass`, `completion_identity`.
* Theorem 5.3 (`(5.8)`): `symmetric_triangle_charge`.
-/

public section

namespace Papers.arxiv_2608_08933

open Matrix

/-! ### 1. Released-path weight and total released mass -/

section ReleasedMass

/-- Released-path weight `h(v, u, w; ν) = X v u * X u w * ∏ {a, b} ∈ ν, X_{ab}^2` (`(5.1)`)
associated to vertices `v, u, w` and an outside perfect matching `ν` on `α \ {v, u, w}`. -/
noncomputable def releasedWeight {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    (X : Matrix α α R) (v u w : α)
    (ν : TauCeti.PerfectMatching {x : α // x ∉ ({v, u, w} : Finset α)}) : R :=
  X v u * X u w *
    ∏ e ∈ Matrix.matchingPairs ν,
      Matrix.hafnianPairWeight
        (X.submatrix (Subtype.val : {x : α // x ∉ ({v, u, w} : Finset α)} → α) Subtype.val)
        e ^ 2

/-- Definitional expansion of `releasedWeight`. -/
theorem releasedWeight_def {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    (X : Matrix α α R) (v u w : α)
    (ν : TauCeti.PerfectMatching {x : α // x ∉ ({v, u, w} : Finset α)}) :
    releasedWeight X v u w ν =
      X v u * X u w *
        ∏ e ∈ Matrix.matchingPairs ν,
          Matrix.hafnianPairWeight
            (X.submatrix (Subtype.val : {x : α // x ∉ ({v, u, w} : Finset α)} → α) Subtype.val)
            e ^ 2 := by
  rfl

private theorem prod_hafnianPairWeight_sq_of_isSymm {α R : Type*} [Fintype α] [DecidableEq α]
    [CommSemiring R] {X : Matrix α α R} (hX : X.IsSymm) (S : Finset α)
    (ν : TauCeti.PerfectMatching {x : α // x ∉ S}) :
    (∏ e ∈ Matrix.matchingPairs ν,
        Matrix.hafnianPairWeight
          (X.submatrix (Subtype.val : {x : α // x ∉ S} → α) Subtype.val) e ^ 2) =
      ∏ x : {x : α // x ∉ S}, X x.1 (ν.val x).1 := by
  let M : Matrix {x : α // x ∉ S} {x : α // x ∉ S} R := X.submatrix Subtype.val Subtype.val
  have hpair : ∀ e : Sym2 {x : α // x ∉ S},
      Matrix.hafnianPairWeight M e ^ 2 = Matrix.hafnianPairWeight (M ⊙ Mᵀ) e := fun e ↦ by
    rw [Matrix.hafnianPairWeight_def, Matrix.hafnianPairWeight_def, Matrix.hadamard_apply,
      Matrix.transpose_apply, sq]
    change X _ _ * X _ _ = X _ _ * X _ _
    rw [hX.apply (Quot.out e).1.1 (Quot.out e).2.1]
  exact (Finset.prod_congr rfl fun e _ ↦ hpair e).trans
    (Matrix.prod_hafnianPairWeight_hadamard_transpose M ν)

/-- For a symmetric matrix `X`, `releasedWeight X v u w ν` equals
`X v u * X u w * ∏ x : {x // x ∉ {v, u, w}}, X x.1 (ν.val x).1`. -/
theorem releasedWeight_of_isSymm {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    {X : Matrix α α R} (hX : X.IsSymm) (v u w : α)
    (ν : TauCeti.PerfectMatching {x : α // x ∉ ({v, u, w} : Finset α)}) :
    releasedWeight X v u w ν =
      X v u * X u w *
        ∏ x : {x : α // x ∉ ({v, u, w} : Finset α)}, X x.1 (ν.val x).1 := by
  rw [releasedWeight_def, prod_hafnianPairWeight_sq_of_isSymm hX {v, u, w} ν]

/-- `releasedWeight X v u w ν` is nonnegative whenever all entries of `X` are nonnegative. -/
theorem releasedWeight_nonneg {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    [PartialOrder R] [IsOrderedRing R] {X : Matrix α α R} (hX : ∀ i j, 0 ≤ X i j)
    (v u w : α) (ν : TauCeti.PerfectMatching {x : α // x ∉ ({v, u, w} : Finset α)}) :
    0 ≤ releasedWeight X v u w ν := by
  rw [releasedWeight_def]
  refine mul_nonneg (mul_nonneg (hX v u) (hX u w)) (Finset.prod_nonneg fun e _ ↦ ?_)
  exact pow_nonneg (Matrix.hafnianPairWeight_nonneg (fun i j ↦ hX i.1 j.1) e) 2

/-- For a symmetric matrix `X`, summing `releasedWeight X v u w ν` over all outside perfect
matchings `ν` yields `X v u * X u w * mutualPairHafnian X {v, u, w}`. -/
theorem sum_releasedWeight_of_isSymm {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    {X : Matrix α α R} (hX : X.IsSymm) (v u w : α) :
    (∑ ν : TauCeti.PerfectMatching {x : α // x ∉ ({v, u, w} : Finset α)},
        releasedWeight X v u w ν) =
      X v u * X u w * mutualPairHafnian X {v, u, w} := by
  simp_rw [releasedWeight_of_isSymm hX, ← Finset.mul_sum, ← mutualPairHafnian_eq_sum]

/-- Total released-path mass `B(X)` (`(5.3)`), summing `releasedWeight X v u w ν` over all ordered
triples `(v, u, w)` of distinct vertices and all outside perfect matchings `ν`. -/
noncomputable def releasedMass {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    (X : Matrix α α R) : R :=
  ∑ p : {p : α × α × α // p ∈ distinctTriples α},
    ∑ ν : TauCeti.PerfectMatching {x : α // x ∉ ({p.1.1, p.1.2.1, p.1.2.2} : Finset α)},
      releasedWeight X p.1.1 p.1.2.1 p.1.2.2 ν

/-- Definitional expansion of `releasedMass`. -/
theorem releasedMass_def {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    (X : Matrix α α R) :
    releasedMass X =
      ∑ p : {p : α × α × α // p ∈ distinctTriples α},
        ∑ ν : TauCeti.PerfectMatching {x : α // x ∉ ({p.1.1, p.1.2.1, p.1.2.2} : Finset α)},
          releasedWeight X p.1.1 p.1.2.1 p.1.2.2 ν := by
  rfl

/-- `releasedMass X` is nonnegative whenever all entries of `X` are nonnegative. -/
theorem releasedMass_nonneg {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    [PartialOrder R] [IsOrderedRing R] {X : Matrix α α R} (hX : ∀ i j, 0 ≤ X i j) :
    0 ≤ releasedMass X := by
  rw [releasedMass_def]
  exact Finset.sum_nonneg fun p _ ↦
    Finset.sum_nonneg fun ν _ ↦ releasedWeight_nonneg hX p.1.1 p.1.2.1 p.1.2.2 ν

/-- For a symmetric matrix `X`, `releasedMass X` equals the sum over `(v, u, w) ∈ distinctTriples α`
of `X v u * X u w * mutualPairHafnian X {v, u, w}`. -/
theorem releasedMass_eq_sum_triple {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    {X : Matrix α α R} (hX : X.IsSymm) :
    releasedMass X =
      ∑ p ∈ distinctTriples α,
        X p.1 p.2.1 * X p.2.1 p.2.2 * mutualPairHafnian X {p.1, p.2.1, p.2.2} := by
  rw [releasedMass_def]
  simp_rw [sum_releasedWeight_of_isSymm hX]
  exact Finset.sum_coe_sort (distinctTriples α) fun p ↦
    X p.1 p.2.1 * X p.2.1 p.2.2 * mutualPairHafnian X {p.1, p.2.1, p.2.2}

end ReleasedMass

/-! ### 2. Lemma 5.1: Released mass dominates the top layer -/

section Lemma51

private def swapEnds {α : Type*} (p : α × α × α) : α × α × α :=
  (p.2.2, p.2.1, p.1)

private theorem swapEnds_mem_distinctTriples {α : Type*} [Fintype α] [DecidableEq α]
    {p : α × α × α} (hp : p ∈ distinctTriples α) :
    swapEnds p ∈ distinctTriples α := by
  rw [mem_distinctTriples_iff] at hp ⊢
  exact ⟨hp.2.2.symm, hp.2.1.symm, hp.1.symm⟩

private theorem pairSet_swapEnds {α : Type*} [DecidableEq α] (p : α × α × α) :
    ({(swapEnds p).1, (swapEnds p).2.1, (swapEnds p).2.2} : Finset α) =
      {p.1, p.2.1, p.2.2} := by
  ext x
  simp [swapEnds, or_comm, or_left_comm]

/-- Ordered-triple slack identity for Lemma 5.1 (`(5.5)`): for a symmetric matrix `X` of odd order
`2 * k + 1`, `B(X) - 2 * m_k(X)` equals the sum over `(v, u, w) ∈ distinctTriples α` of
`X v u * X u w * (1 - X v u - X u w) * mutualPairHafnian X {v, u, w}`. -/
theorem releasedMass_sub_two_mul_evenCycleMass_eq_sum_triple {α R : Type*} [Fintype α]
    [DecidableEq α] [CommRing R] {k : ℕ} (hcard : Fintype.card α = 2 * k + 1)
    {X : Matrix α α R} (hX : X.IsSymm) :
    releasedMass X - 2 * evenCycleMass X k =
      ∑ p ∈ distinctTriples α,
        X p.1 p.2.1 * X p.2.1 p.2.2 * (1 - X p.1 p.2.1 - X p.2.1 p.2.2) *
          mutualPairHafnian X {p.1, p.2.1, p.2.2} := by
  have hswap :
      evenCycleMass X k =
        ∑ p ∈ distinctTriples α,
          X p.2.2 p.2.1 * X p.2.1 p.1 * X p.1 p.2.1 *
            mutualPairHafnian X {p.1, p.2.1, p.2.2} := by
    rw [evenCycleMass_top_eq_sum_triple hcard X]
    refine Finset.sum_bij (fun p _ ↦ swapEnds p)
      (fun _ hp ↦ swapEnds_mem_distinctTriples hp)
      (fun ⟨_, _, _⟩ _ ⟨_, _, _⟩ _ h ↦ by
        simp only [swapEnds, Prod.mk.injEq] at h
        exact Prod.ext h.2.2 (Prod.ext h.2.1 h.1))
      (fun ⟨v, u, w⟩ hp ↦ ⟨swapEnds (v, u, w), swapEnds_mem_distinctTriples hp, rfl⟩)
      (fun p _ ↦ by rw [pairSet_swapEnds]; rfl)
  rw [releasedMass_eq_sum_triple hX, two_mul]
  conv_lhs => rhs; lhs; rw [evenCycleMass_top_eq_sum_triple hcard X]
  rw [hswap, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [hX.apply p.2.1 p.2.2, hX.apply p.1 p.2.1]
  ring

/-- **Equation `(5.5)`** (slack identity for Lemma 5.1): for a symmetric matrix `X` of odd order
`2 * k + 1`, `B(X) - 2 * m_k(X)` equals the sum over centers `u : α`, unordered endpoint pairs
`S ∈ (Finset.univ.erase u).powersetCard 2`, and outside perfect matchings `ν` on `α \ insert u S`
of `2 * (∏ z ∈ S, X z u) * (1 - ∑ z ∈ S, X u z) * ∏ {a, b} ∈ ν, X_{ab}^2`. -/
theorem releasedMass_sub_two_mul_evenCycleMass_eq {α R : Type*} [Fintype α] [DecidableEq α]
    [CommRing R] {k : ℕ} (hcard : Fintype.card α = 2 * k + 1) {X : Matrix α α R}
    (hX : X.IsSymm) :
    releasedMass X - 2 * evenCycleMass X k =
      ∑ u : α, ∑ S ∈ (Finset.univ.erase u).powersetCard 2,
        ∑ ν : TauCeti.PerfectMatching {x : α // x ∉ insert u S},
          2 * (∏ z ∈ S, X z u) * (1 - ∑ z ∈ S, X u z) *
            ∏ e ∈ Matrix.matchingPairs ν,
              Matrix.hafnianPairWeight
                (X.submatrix (Subtype.val : {x : α // x ∉ insert u S} → α) Subtype.val)
                e ^ 2 := by
  rw [releasedMass_sub_two_mul_evenCycleMass_eq_sum_triple hcard hX]
  let g : α × α × α → R := fun p ↦
    X p.1 p.2.1 * X p.2.1 p.2.2 * (1 - X p.1 p.2.1 - X p.2.1 p.2.2) *
      mutualPairHafnian X {p.1, p.2.1, p.2.2}
  change (∑ p ∈ distinctTriples α, g p) = _
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := fun p ↦ p.2.1)
    (fun _ _ ↦ Finset.mem_univ _) g]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hmaps : ∀ p ∈ (distinctTriples α).filter (fun p ↦ p.2.1 = u),
      ({p.1, p.2.2} : Finset α) ∈ (Finset.univ.erase u).powersetCard 2 := by
    intro p hp
    rw [Finset.mem_filter, mem_distinctTriples_iff] at hp
    rcases hp with ⟨⟨h12, h13, h23⟩, hpu⟩
    rw [← hpu, Finset.mem_powersetCard]
    refine ⟨fun z hz ↦ ?_, Finset.card_pair h13⟩
    rcases Finset.mem_insert.mp hz with hzp | hz
    · exact Finset.mem_erase.mpr ⟨hzp ▸ h12, Finset.mem_univ _⟩
    · exact Finset.mem_erase.mpr ⟨(Finset.mem_singleton.mp hz) ▸ h23.symm, Finset.mem_univ _⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps g]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  simp_rw [prod_hafnianPairWeight_sq_of_isSymm hX (insert u S), ← Finset.mul_sum,
    ← mutualPairHafnian_eq_sum]
  rw [Finset.mem_powersetCard] at hS
  obtain ⟨v, w, hvw, rfl⟩ := Finset.card_eq_two.mp hS.2
  have hvu : v ≠ u := (Finset.mem_erase.mp (hS.1 (by simp))).1
  have hwu : w ≠ u := (Finset.mem_erase.mp (hS.1 (by simp))).1
  have hfib_eq :
      ((distinctTriples α).filter (fun p ↦ p.2.1 = u)).filter
          (fun p ↦ ({p.1, p.2.2} : Finset α) = {v, w}) =
        {(v, u, w), (w, u, v)} := by
    ext ⟨a, b, c⟩
    simp only [Finset.mem_filter, mem_distinctTriples_iff, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨_, hac, _⟩, rfl⟩, hpair⟩
      have ha : a = v ∨ a = w := by simpa using (Finset.ext_iff.mp hpair a).mp (by simp)
      have hc : c = v ∨ c = w := by simpa using (Finset.ext_iff.mp hpair c).mp (by simp)
      rcases ha with ha | ha <;> rcases hc with hc | hc
      · exact (hac (ha.trans hc.symm)).elim
      · exact Or.inl ⟨ha, rfl, hc⟩
      · exact Or.inr ⟨ha, rfl, hc⟩
      · exact (hac (ha.trans hc.symm)).elim
    · rintro (⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩)
      · rw [ha, hb, hc]; exact ⟨⟨⟨hvu, hvw, hwu.symm⟩, rfl⟩, rfl⟩
      · rw [ha, hb, hc]; exact ⟨⟨⟨hwu, hvw.symm, hvu.symm⟩, rfl⟩, Finset.pair_comm w v⟩
  have hne_pair : (v, u, w) ≠ (w, u, v) := fun h ↦ hvw (Prod.mk.inj h).1
  have hset1 : ({v, u, w} : Finset α) = insert u {v, w} := Finset.insert_comm v u {w}
  have hset2 : ({w, u, v} : Finset α) = insert u {v, w} := by
    rw [Finset.insert_comm w u {v}, Finset.pair_comm w v]
  rw [hfib_eq, Finset.sum_pair hne_pair, Finset.prod_pair hvw, Finset.sum_pair hvw]
  dsimp only [g]
  rw [hset1, hset2, hX.apply u w, hX.apply v u]
  ring

/-- **Lemma 5.1** (over row-stochastic symmetric matrices): on a finite type of odd cardinality
`2 * k + 1`, `2 * evenCycleMass X k ≤ releasedMass X`. -/
theorem two_mul_evenCycleMass_le_releasedMass_of_rowStochastic {α R : Type*} [Fintype α]
    [DecidableEq α] [CommRing R] [PartialOrder R] [IsOrderedRing R] {k : ℕ}
    (hcard : Fintype.card α = 2 * k + 1) {X : Matrix α α R}
    (hX : X ∈ Matrix.rowStochastic R α) (hXsymm : X.IsSymm) :
    2 * evenCycleMass X k ≤ releasedMass X := by
  have hnn : ∀ i j, 0 ≤ X i j := fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hX
  rw [← sub_nonneg, releasedMass_sub_two_mul_evenCycleMass_eq_sum_triple hcard hXsymm]
  refine Finset.sum_nonneg fun ⟨v, u, w⟩ hp ↦ ?_
  rcases mem_distinctTriples_iff.mp hp with ⟨_, hvw, _⟩
  have hsum_pair : X v u + X u w ≤ 1 := by
    rw [hXsymm.apply u v, ← Finset.sum_pair hvw, ← Matrix.sum_row_of_mem_rowStochastic hX u]
    exact Finset.sum_le_univ_sum_of_nonneg fun z ↦ hnn u z
  have hslack : 0 ≤ 1 - X v u - X u w := by rw [sub_sub]; exact sub_nonneg.mpr hsum_pair
  exact mul_nonneg (mul_nonneg (mul_nonneg (hnn v u) (hnn u w)) hslack)
    (mutualPairHafnian_nonneg hnn {v, u, w})

/-- **Lemma 5.1** (`released mass dominates the top layer`, `(5.4)`): for every symmetric doubly
stochastic matrix `X` of odd order `2 * k + 1`, `2 * evenCycleMass X k ≤ releasedMass X`. -/
theorem two_mul_evenCycleMass_le_releasedMass {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hcard : Fintype.card α = 2 * k + 1) {X : Matrix α α ℝ}
    (hX : X ∈ doublyStochastic ℝ α) (hXsymm : X.IsSymm) :
    2 * evenCycleMass X k ≤ releasedMass X :=
  two_mul_evenCycleMass_le_releasedMass_of_rowStochastic hcard
    (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hX).1 hXsymm

end Lemma51

/-! ### 3. Terminal-row completion, residual maps, and Lemma 5.2 -/

section Lemma52

/-- Completion of the released configuration `(5.2)` associated to `(v, u, w)` and an outside
perfect matching `ν` on `α \ {v, u, w}` by sending the terminal vertex `w ↦ t`, while fixing
`v ↦ u`, `u ↦ w`, and `x ↦ ν(x)` for `x ∉ {v, u, w}`. -/
def releasedCompletion {α : Type*} [DecidableEq α] (v u w t : α)
    (ν : TauCeti.PerfectMatching {x : α // x ∉ ({v, u, w} : Finset α)}) (x : α) : α :=
  if x = v then u
  else if x = u then w
  else if x = w then t
  else if hx : x ∉ ({v, u, w} : Finset α) then (ν.val ⟨x, hx⟩).1
  else x

/-- `releasedCompletion` maps `v` to `u`. -/
@[simp]
theorem releasedCompletion_apply_first {α : Type*} [DecidableEq α] (v u w t : α)
    (ν : TauCeti.PerfectMatching {x : α // x ∉ ({v, u, w} : Finset α)}) :
    releasedCompletion v u w t ν v = u := by
  simp [releasedCompletion]

/-- `releasedCompletion` maps `u` to `w` when `v ≠ u`. -/
@[simp]
theorem releasedCompletion_apply_second {α : Type*} [DecidableEq α] {v u w : α} (hvu : v ≠ u)
    (t : α) (ν : TauCeti.PerfectMatching {x : α // x ∉ ({v, u, w} : Finset α)}) :
    releasedCompletion v u w t ν u = w := by
  simp [releasedCompletion, hvu.symm]

/-- `releasedCompletion` maps `w` to `t` when `v ≠ w` and `u ≠ w`. -/
@[simp]
theorem releasedCompletion_apply_third {α : Type*} [DecidableEq α] {v u w : α} (hvw : v ≠ w)
    (huw : u ≠ w) (t : α) (ν : TauCeti.PerfectMatching {x : α // x ∉ ({v, u, w} : Finset α)}) :
    releasedCompletion v u w t ν w = t := by
  simp [releasedCompletion, hvw.symm, huw.symm]

/-- Outside `{v, u, w}`, `releasedCompletion` acts by `ν`. -/
@[simp]
theorem releasedCompletion_apply_outside {α : Type*} [DecidableEq α] (v u w t : α)
    (ν : TauCeti.PerfectMatching {x : α // x ∉ ({v, u, w} : Finset α)})
    {x : α} (hx : x ∉ ({v, u, w} : Finset α)) :
    releasedCompletion v u w t ν x = (ν.val ⟨x, hx⟩).1 := by
  have hxv : x ≠ v := fun h ↦ hx (by simp [h])
  have hxu : x ≠ u := fun h ↦ hx (by simp [h])
  have hxw : x ≠ w := fun h ↦ hx (by simp [h])
  simp [releasedCompletion, hxv, hxu, hxw, hx]

/-- For pairwise distinct `v, u, w`, completing `w ↦ u` produces `topMap v u w ν`. -/
theorem releasedCompletion_eq_topMap {α : Type*} [DecidableEq α] {v u w : α}
    (hvu : v ≠ u) (hvw : v ≠ w) (huw : u ≠ w)
    (ν : TauCeti.PerfectMatching {x : α // x ∉ ({v, u, w} : Finset α)}) :
    releasedCompletion v u w u ν = topMap v u w ν := by
  ext x
  by_cases hxv : x = v
  · rw [hxv, releasedCompletion_apply_first, topMap_apply_tail]
  · by_cases hxu : x = u
    · rw [hxu, releasedCompletion_apply_second hvu, topMap_apply_center hvu]
    · by_cases hxw : x = w
      · rw [hxw, releasedCompletion_apply_third hvw huw, topMap_apply_mate hvw huw]
      · have hx : x ∉ ({v, u, w} : Finset α) := by simp [hxv, hxu, hxw]
        rw [releasedCompletion_apply_outside v u w u ν hx, topMap_apply_outside v u w ν hx]

/-- For pairwise distinct `v, u, w`, completing `w ↦ v` produces `threeTwoMap v u w ν`. -/
theorem releasedCompletion_eq_threeTwoMap {α : Type*} [DecidableEq α] {v u w : α}
    (hvu : v ≠ u) (hvw : v ≠ w) (huw : u ≠ w)
    (ν : TauCeti.PerfectMatching {x : α // x ∉ ({v, u, w} : Finset α)}) :
    releasedCompletion v u w v ν = threeTwoMap v u w ν := by
  ext x
  by_cases hxv : x = v
  · rw [hxv, releasedCompletion_apply_first, threeTwoMap_apply_first]
  · by_cases hxu : x = u
    · rw [hxu, releasedCompletion_apply_second hvu, threeTwoMap_apply_second hvu]
    · by_cases hxw : x = w
      · rw [hxw, releasedCompletion_apply_third hvw huw, threeTwoMap_apply_third hvw huw]
      · have hx : x ∉ ({v, u, w} : Finset α) := by simp [hxv, hxu, hxw]
        rw [releasedCompletion_apply_outside v u w v ν hx, threeTwoMap_apply_outside v u w ν hx]

/-- Product mass of `releasedCompletion p.1 p.2.1 p.2.2 t ν` for `p ∈ distinctTriples α`. -/
theorem prodMass_releasedCompletion {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    (X : Matrix α α R) {p : α × α × α} (hp : p ∈ distinctTriples α) (t : α)
    (ν : TauCeti.PerfectMatching {x : α // x ∉ ({p.1, p.2.1, p.2.2} : Finset α)}) :
    prodMass X (releasedCompletion p.1 p.2.1 p.2.2 t ν) =
      X p.1 p.2.1 * X p.2.1 p.2.2 * X p.2.2 t *
        ∏ x : {x : α // x ∉ ({p.1, p.2.1, p.2.2} : Finset α)}, X x.1 (ν.val x).1 := by
  rcases p with ⟨v, u, w⟩
  rcases mem_distinctTriples_iff.mp hp with ⟨hvu, hvw, huw⟩
  let S : Finset α := {v, u, w}
  rw [prodMass_def, ← Finset.prod_mul_prod_compl S (fun x ↦ X x (releasedCompletion v u w t ν x))]
  have hv_notin : v ∉ ({u, w} : Finset α) := by simp [hvu, hvw]
  have hu_notin : u ∉ ({w} : Finset α) := by simp [huw]
  have hS : (∏ x ∈ S, X x (releasedCompletion v u w t ν x)) = X v u * X u w * X w t := by
    simp only [S, Finset.prod_insert hv_notin, Finset.prod_insert hu_notin, Finset.prod_singleton,
      releasedCompletion_apply_first, releasedCompletion_apply_second hvu,
      releasedCompletion_apply_third hvw huw]
    ring
  have hSc : (∏ x ∈ Sᶜ, X x (releasedCompletion v u w t ν x)) =
      ∏ x : {x : α // x ∉ S}, X x.1 (ν.val x).1 := by
    rw [← Finset.prod_coe_sort Sᶜ (fun x ↦ X x (releasedCompletion v u w t ν x))]
    symm
    refine Fintype.prod_equiv (Equiv.subtypeEquivRight fun x ↦ by simp [S]) _ _ fun x ↦ ?_
    simp [releasedCompletion_apply_outside v u w t ν x.2]
  rw [hS, hSc]

/-- For a symmetric matrix `X` and `p ∈ distinctTriples α`, the product mass of
`releasedCompletion p.1 p.2.1 p.2.2 t ν` equals `releasedWeight X p.1 p.2.1 p.2.2 ν * X p.2.2 t`. -/
theorem prodMass_releasedCompletion_of_isSymm {α R : Type*} [Fintype α] [DecidableEq α]
    [CommSemiring R] {X : Matrix α α R} (hX : X.IsSymm) {p : α × α × α}
    (hp : p ∈ distinctTriples α) (t : α)
    (ν : TauCeti.PerfectMatching {x : α // x ∉ ({p.1, p.2.1, p.2.2} : Finset α)}) :
    prodMass X (releasedCompletion p.1 p.2.1 p.2.2 t ν) =
      releasedWeight X p.1 p.2.1 p.2.2 ν * X p.2.2 t := by
  rw [prodMass_releasedCompletion X hp t ν, releasedWeight_of_isSymm hX]
  ring

/-- Summing `prodMass X (releasedCompletion v u w t ν)` over all terminal targets `t : α` recovers
`releasedWeight X v u w ν` when `X` is symmetric and row-stochastic. -/
theorem sum_prodMass_releasedCompletion_eq_releasedWeight {α R : Type*} [Fintype α]
    [DecidableEq α] [CommSemiring R] [PartialOrder R] [IsOrderedRing R] {X : Matrix α α R}
    (hXrow : X ∈ Matrix.rowStochastic R α) (hXsymm : X.IsSymm) {p : α × α × α}
    (hp : p ∈ distinctTriples α)
    (ν : TauCeti.PerfectMatching {x : α // x ∉ ({p.1, p.2.1, p.2.2} : Finset α)}) :
    (∑ t : α, prodMass X (releasedCompletion p.1 p.2.1 p.2.2 t ν)) =
      releasedWeight X p.1 p.2.1 p.2.2 ν := by
  simp_rw [prodMass_releasedCompletion_of_isSymm hXsymm hp, ← Finset.mul_sum,
    Matrix.sum_row_of_mem_rowStochastic hXrow, mul_one]

/-- For a residual completion `f = releasedCompletion v u w t ν` with `t ∉ {u, v}`, the vertices
lying on mutual `2`-cycles (`x ≠ f x ∧ f (f x) = x`) are precisely the vertices outside
`{v, u, w}`. -/
theorem mutualPair_releasedCompletion_iff {α : Type*} [DecidableEq α] {v u w t : α}
    (hvu : v ≠ u) (hvw : v ≠ w) (huw : u ≠ w) (htu : t ≠ u) (htv : t ≠ v)
    (ν : TauCeti.PerfectMatching {x : α // x ∉ ({v, u, w} : Finset α)}) (x : α) :
    (x ≠ releasedCompletion v u w t ν x ∧
        releasedCompletion v u w t ν (releasedCompletion v u w t ν x) = x) ↔
      x ∉ ({v, u, w} : Finset α) := by
  by_cases hxv : x = v
  · rw [hxv, releasedCompletion_apply_first, releasedCompletion_apply_second hvu]
    simp [hvw.symm]
  · by_cases hxu : x = u
    · rw [hxu, releasedCompletion_apply_second hvu, releasedCompletion_apply_third hvw huw]
      simp [htu]
    · by_cases hxw : x = w
      · rw [hxw, releasedCompletion_apply_third hvw huw]
        have hw_mem : w ∈ ({v, u, w} : Finset α) := by simp
        simp only [hw_mem, not_true_eq_false, iff_false, not_and]
        intro hwt
        have ht_out : t ∉ ({v, u, w} : Finset α) := by simp [htv, htu, hwt.symm]
        rw [releasedCompletion_apply_outside v u w t ν ht_out]
        intro heq
        have hmem := (ν.val ⟨t, ht_out⟩).2
        rw [heq] at hmem
        exact hmem hw_mem
      · have hx : x ∉ ({v, u, w} : Finset α) := by simp [hxv, hxu, hxw]
        simp only [hx, not_false_eq_true, iff_true]
        rw [releasedCompletion_apply_outside v u w t ν hx,
          releasedCompletion_apply_outside v u w t ν (ν.val ⟨x, hx⟩).2]
        exact ⟨fun heq ↦ ν.apply_ne ⟨x, hx⟩ (Subtype.ext heq.symm),
          congrArg Subtype.val (ν.apply_apply ⟨x, hx⟩)⟩

private theorem forall_ne_releasedCompletion_iff {α : Type*} [DecidableEq α] {v u w t : α}
    (hvu : v ≠ u) (hvw : v ≠ w) (huw : u ≠ w) (htv : t ≠ v)
    (ν : TauCeti.PerfectMatching {x : α // x ∉ ({v, u, w} : Finset α)}) (x : α) :
    (∀ y : α, releasedCompletion v u w t ν y ≠ x) ↔ x = v := by
  constructor
  · intro hall
    by_contra hxv
    by_cases hxu : x = u
    · rw [hxu] at hall
      exact hall v (releasedCompletion_apply_first v u w t ν)
    · by_cases hxw : x = w
      · rw [hxw] at hall
        exact hall u (releasedCompletion_apply_second hvu t ν)
      · have hx : x ∉ ({v, u, w} : Finset α) := by simp [hxv, hxu, hxw]
        apply hall (ν.val ⟨x, hx⟩).1
        rw [releasedCompletion_apply_outside v u w t ν (ν.val ⟨x, hx⟩).2]
        exact congrArg Subtype.val (ν.apply_apply ⟨x, hx⟩)
  · intro hxv y
    rw [hxv]
    by_cases hyv : y = v
    · rw [hyv, releasedCompletion_apply_first]; exact hvu.symm
    · by_cases hyu : y = u
      · rw [hyu, releasedCompletion_apply_second hvu]; exact hvw.symm
      · by_cases hyw : y = w
        · rw [hyw, releasedCompletion_apply_third hvw huw]; exact htv
        · have hy : y ∉ ({v, u, w} : Finset α) := by simp [hyv, hyu, hyw]
          rw [releasedCompletion_apply_outside v u w t ν hy]
          intro heq
          have hmem := (ν.val ⟨y, hy⟩).2
          rw [heq] at hmem
          exact hmem (by simp)

private theorem not_mem_periodicPts_releasedCompletion {α : Type*} [DecidableEq α] {v u w t : α}
    (hvu : v ≠ u) (hvw : v ≠ w) (huw : u ≠ w) (htu : t ≠ u) (htv : t ≠ v)
    (ν : TauCeti.PerfectMatching {x : α // x ∉ ({v, u, w} : Finset α)}) :
    v ∉ Function.periodicPts (releasedCompletion v u w t ν) ∧
      u ∉ Function.periodicPts (releasedCompletion v u w t ν) := by
  let f := releasedCompletion v u w t ν
  have hv_not : v ∉ Function.periodicPts f := fun hv ↦ by
    obtain ⟨y, hy⟩ := Function.periodicPts_subset_range hv
    exact (forall_ne_releasedCompletion_iff hvu hvw huw htv ν v).mpr rfl y hy
  refine ⟨hv_not, fun hu ↦ ?_⟩
  obtain ⟨z, hz_per, hfz⟩ := (Function.bijOn_periodicPts (f := f)).surjOn hu
  by_cases hzv : z = v
  · rw [hzv] at hz_per; exact hv_not hz_per
  · by_cases hzu : z = u
    · rw [hzu] at hfz
      exact huw.symm ((releasedCompletion_apply_second hvu t ν).symm.trans hfz)
    · by_cases hzw : z = w
      · rw [hzw] at hfz
        exact htu ((releasedCompletion_apply_third hvw huw t ν).symm.trans hfz)
      · have hz : z ∉ ({v, u, w} : Finset α) := by simp [hzv, hzu, hzw]
        have hfz' : (ν.val ⟨z, hz⟩).1 = u :=
          (releasedCompletion_apply_outside v u w t ν hz).symm.trans hfz
        have hmem := (ν.val ⟨z, hz⟩).2
        rw [hfz'] at hmem
        exact hmem (by simp)

private theorem releasedCompletion_injective_of_residual {α : Type*} [Fintype α] [DecidableEq α]
    {qt₁ qt₂ :
      (Σ p : {p : α × α × α // p ∈ distinctTriples α},
          TauCeti.PerfectMatching {x : α // x ∉ ({p.1.1, p.1.2.1, p.1.2.2} : Finset α)}) × α}
    (h₁ : qt₁.2 ≠ qt₁.1.1.1.2.1 ∧ qt₁.2 ≠ qt₁.1.1.1.1)
    (h₂ : qt₂.2 ≠ qt₂.1.1.1.2.1 ∧ qt₂.2 ≠ qt₂.1.1.1.1)
    (heq : releasedCompletion qt₁.1.1.1.1 qt₁.1.1.1.2.1 qt₁.1.1.1.2.2 qt₁.2 qt₁.1.2 =
      releasedCompletion qt₂.1.1.1.1 qt₂.1.1.1.2.1 qt₂.1.1.1.2.2 qt₂.2 qt₂.1.2) :
    qt₁ = qt₂ := by
  rcases qt₁ with ⟨⟨⟨⟨v₁, u₁, w₁⟩, hp₁⟩, ν₁⟩, t₁⟩
  rcases qt₂ with ⟨⟨⟨⟨v₂, u₂, w₂⟩, hp₂⟩, ν₂⟩, t₂⟩
  dsimp only at h₁ h₂ heq
  rcases mem_distinctTriples_iff.mp hp₁ with ⟨hvu₁, hvw₁, huw₁⟩
  rcases mem_distinctTriples_iff.mp hp₂ with ⟨hvu₂, hvw₂, huw₂⟩
  have hv : v₁ = v₂ := by
    have hv₁ := (forall_ne_releasedCompletion_iff hvu₁ hvw₁ huw₁ h₁.2 ν₁ v₁).mpr rfl
    rw [heq] at hv₁
    exact (forall_ne_releasedCompletion_iff hvu₂ hvw₂ huw₂ h₂.2 ν₂ v₁).mp hv₁
  subst hv
  have hu : u₁ = u₂ := by simpa only [releasedCompletion_apply_first] using congrFun heq v₁
  subst hu
  have hw : w₁ = w₂ := by
    simpa only [releasedCompletion_apply_second hvu₁, releasedCompletion_apply_second hvu₂]
      using congrFun heq u₁
  subst hw
  have ht : t₁ = t₂ := by
    simpa only [releasedCompletion_apply_third hvw₁ huw₁, releasedCompletion_apply_third hvw₂ huw₂]
      using congrFun heq w₁
  subst ht
  have hν : ν₁ = ν₂ := by
    apply Subtype.ext; ext x; have hx := congrFun heq x.1
    rwa [releasedCompletion_apply_outside v₁ u₁ w₁ t₁ ν₁ x.2,
      releasedCompletion_apply_outside v₁ u₁ w₁ t₁ ν₂ x.2] at hx
  subst hν; rfl

/-- The family of residual maps on `α`, obtained by completing a released configuration
`(v, u, w; ν)` via `w ↦ t` with `t ∉ {u, v}`. -/
noncomputable def residualMaps (α : Type*) [Fintype α] [DecidableEq α] : Finset (α → α) :=
  ((Finset.univ : Finset ((Σ p : {p : α × α × α // p ∈ distinctTriples α},
      TauCeti.PerfectMatching {x : α // x ∉ ({p.1.1, p.1.2.1, p.1.2.2} : Finset α)}) × α)).filter
    fun qt ↦ qt.2 ≠ qt.1.1.1.2.1 ∧ qt.2 ≠ qt.1.1.1.1).image
    fun qt ↦ releasedCompletion qt.1.1.1.1 qt.1.1.1.2.1 qt.1.1.1.2.2 qt.2 qt.1.2

/-- Membership characterization for `residualMaps`. -/
@[simp]
theorem mem_residualMaps_iff {α : Type*} [Fintype α] [DecidableEq α] {f : α → α} :
    f ∈ residualMaps α ↔
      ∃ p ∈ distinctTriples α,
        ∃ (ν : TauCeti.PerfectMatching {x : α // x ∉ ({p.1, p.2.1, p.2.2} : Finset α)})
          (t : α),
          t ≠ p.2.1 ∧ t ≠ p.1 ∧ releasedCompletion p.1 p.2.1 p.2.2 t ν = f := by
  simp only [residualMaps, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨⟨⟨⟨p, hp⟩, ν⟩, t⟩, ⟨htu, htv⟩, hrf⟩ ↦ ⟨p, hp, ν, t, htu, htv, hrf⟩,
    fun ⟨p, hp, ν, t, htu, htv, hrf⟩ ↦ ⟨⟨⟨⟨p, hp⟩, ν⟩, t⟩, ⟨htu, htv⟩, hrf⟩⟩

/-- `residualMaps α` is disjoint from `threeTwoPermMaps α`, since every residual map misses its
tail vertex `v` and is therefore not surjective. -/
theorem disjoint_residualMaps_threeTwoPermMaps {α : Type*} [Fintype α] [DecidableEq α] :
    Disjoint (residualMaps α) (threeTwoPermMaps α) := by
  rw [Finset.disjoint_left]
  intro f hr hq
  obtain ⟨⟨v, u, w⟩, hp, ν, t, _, htv, rfl⟩ := mem_residualMaps_iff.mp hr
  obtain ⟨σ, hσ, _⟩ := mem_threeTwoPermMaps_iff.mp hq
  rcases mem_distinctTriples_iff.mp hp with ⟨hvu, hvw, huw⟩
  have hnot := (forall_ne_releasedCompletion_iff hvu hvw huw htv ν v).mpr rfl (σ.symm v)
  rw [← hσ, σ.apply_symm_apply] at hnot
  exact hnot rfl

/-- On a finite type of odd cardinality `2 * k + 1`, `residualMaps α` is disjoint from
`evenCycleMaps α k`, since every residual map has at least two nonperiodic vertices (`v` and
`u`). -/
theorem disjoint_residualMaps_evenCycleMaps {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hcard : Fintype.card α = 2 * k + 1) :
    Disjoint (residualMaps α) (evenCycleMaps α k) := by
  classical
  rw [Finset.disjoint_left]
  intro f hr he
  obtain ⟨⟨v, u, w⟩, hp, ν, t, htu, htv, rfl⟩ := mem_residualMaps_iff.mp hr
  rw [mem_evenCycleMaps_iff] at he
  rcases mem_distinctTriples_iff.mp hp with ⟨hvu, hvw, huw⟩
  let g := releasedCompletion v u w t ν
  obtain ⟨hv_not, hu_not⟩ := not_mem_periodicPts_releasedCompletion hvu hvw huw htu htv ν
  let P := Finset.univ.filter fun x : α ↦ x ∈ Function.periodicPts g
  let NP := Finset.univ.filter fun x : α ↦ ¬x ∈ Function.periodicPts g
  have h2le : 2 ≤ NP.card := by
    have hsub : ({v, u} : Finset α) ⊆ NP := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with hxv | hx
      · rw [hxv]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_not⟩
      · rw [Finset.mem_singleton.mp hx]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_not⟩
    exact (Finset.card_pair hvu).symm.trans_le (Finset.card_le_card hsub)
  have h2kle : 2 * k ≤ P.card := by
    have h := two_mul_cycleCount_le_card_periodicPts (f := g) he.1
    rwa [he.2, Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  have hsum : P.card + NP.card = 2 * k + 1 := by
    simpa [P, NP, hcard] using Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun x : α ↦ x ∈ Function.periodicPts g)
  omega

/-- Total product mass `O(X) = ∑ f ∈ residualMaps α, prodMass X f` of residual maps. -/
noncomputable def residualMass {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    (X : Matrix α α R) : R :=
  ∑ f ∈ residualMaps α, prodMass X f

/-- Definitional expansion of `residualMass`. -/
theorem residualMass_def {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    (X : Matrix α α R) : residualMass X = ∑ f ∈ residualMaps α, prodMass X f := by
  rfl

/-- `residualMass X` is nonnegative whenever all entries of `X` are nonnegative. -/
theorem residualMass_nonneg {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    [PartialOrder R] [IsOrderedRing R] {X : Matrix α α R} (hX : ∀ i j, 0 ≤ X i j) :
    0 ≤ residualMass X := by
  rw [residualMass_def]; exact Finset.sum_nonneg fun f _ ↦ prodMass_nonneg hX f

private theorem sum_univ_split_two {α M : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid M]
    {u v : α} (hvu : v ≠ u) (g : α → M) :
    (∑ t : α, g t) = g u + g v + ∑ t ∈ Finset.univ.filter (fun t ↦ t ≠ u ∧ t ≠ v), g t := by
  let R := Finset.univ.filter fun t : α ↦ t ≠ u ∧ t ≠ v
  have huniv : (Finset.univ : Finset α) = insert u (insert v R) := by
    ext t
    simp only [R, Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
    by_cases htu : t = u
    · exact Or.inl htu
    · by_cases htv : t = v
      · exact Or.inr (Or.inl htv)
      · exact Or.inr (Or.inr ⟨htu, htv⟩)
  have hu_not : u ∉ insert v R := by simp [R, hvu.symm]
  have hv_not : v ∉ R := by simp [R]
  conv_lhs => rw [huniv]
  rw [Finset.sum_insert hu_not, Finset.sum_insert hv_not, add_assoc]

/-- **Equation `(5.6)`**: for a symmetric row-stochastic matrix `X` on `2 * k + 1` vertices,
`releasedMass X = evenCycleMass X k + 3 * threeCycleMass X + residualMass X`. -/
theorem releasedMass_eq_evenCycleMass_add_three_mul_threeCycleMass_add_residualMass
    {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {k : ℕ} (hcard : Fintype.card α = 2 * k + 1) {X : Matrix α α R}
    (hXrow : X ∈ Matrix.rowStochastic R α) (hXsymm : X.IsSymm) :
    releasedMass X = evenCycleMass X k + 3 * threeCycleMass X + residualMass X := by
  let SigmaQ := Σ p : {p : α × α × α // p ∈ distinctTriples α},
    TauCeti.PerfectMatching {x : α // x ∉ ({p.1.1, p.1.2.1, p.1.2.2} : Finset α)}
  have hrel : releasedMass X = ∑ q : SigmaQ, ∑ t : α,
      prodMass X (releasedCompletion q.1.1.1 q.1.1.2.1 q.1.1.2.2 t q.2) := by
    rw [releasedMass_def, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun ν _ ↦
      (sum_prodMass_releasedCompletion_eq_releasedWeight hXrow hXsymm p.2 ν).symm
  have hsplit : ∀ q : SigmaQ,
      (∑ t : α, prodMass X (releasedCompletion q.1.1.1 q.1.1.2.1 q.1.1.2.2 t q.2)) =
        prodMass X (topMap q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.2) +
          prodMass X (threeTwoMap q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.2) +
          ∑ t ∈ Finset.univ.filter (fun t ↦ t ≠ q.1.1.2.1 ∧ t ≠ q.1.1.1),
            prodMass X (releasedCompletion q.1.1.1 q.1.1.2.1 q.1.1.2.2 t q.2) := fun q ↦ by
    rcases mem_distinctTriples_iff.mp q.1.2 with ⟨hvu, hvw, huw⟩
    rw [sum_univ_split_two hvu, releasedCompletion_eq_topMap hvu hvw huw,
      releasedCompletion_eq_threeTwoMap hvu hvw huw]
  rw [hrel]; simp_rw [hsplit]; rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hS1 : (∑ q : SigmaQ, prodMass X (topMap q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.2)) =
      evenCycleMass X k := by
    rw [evenCycleMass_def, ← Finset.sum_coe_sort (evenCycleMaps α k)]
    exact Fintype.sum_equiv (topMapEquiv hcard) _ (fun f ↦ prodMass X f.1)
      (fun q ↦ by rw [topMapEquiv_apply])
  have hS2 : (∑ q : SigmaQ, prodMass X (threeTwoMap q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.2)) =
      3 * threeCycleMass X := by
    rw [Fintype.sum_sigma, three_mul_threeCycleMass_eq_sum_triple hcard X]
    have hterm : ∀ p : {p : α × α × α // p ∈ distinctTriples α},
        (∑ ν : TauCeti.PerfectMatching {x : α // x ∉ ({p.1.1, p.1.2.1, p.1.2.2} : Finset α)},
            prodMass X (threeTwoMap p.1.1 p.1.2.1 p.1.2.2 ν)) =
          X p.1.1 p.1.2.1 * X p.1.2.1 p.1.2.2 * X p.1.2.2 p.1.1 *
            mutualPairHafnian X {p.1.1, p.1.2.1, p.1.2.2} := fun p ↦ by
      simp_rw [prodMass_threeTwoMap X p.2, ← Finset.mul_sum, ← mutualPairHafnian_eq_sum]
    simp_rw [hterm]
    exact Finset.sum_coe_sort (distinctTriples α) fun p ↦
      X p.1 p.2.1 * X p.2.1 p.2.2 * X p.2.2 p.1 * mutualPairHafnian X {p.1, p.2.1, p.2.2}
  have hS3 : (∑ q : SigmaQ, ∑ t ∈ Finset.univ.filter (fun t ↦ t ≠ q.1.1.2.1 ∧ t ≠ q.1.1.1),
      prodMass X (releasedCompletion q.1.1.1 q.1.1.2.1 q.1.1.2.2 t q.2)) = residualMass X := by
    rw [residualMass_def, residualMaps, Finset.sum_image]
    · simp only [Finset.sum_filter, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
    · intro qt₁ h₁ qt₂ h₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
      exact releasedCompletion_injective_of_residual h₁.2 h₂.2 heq
  rw [hS1, hS2, hS3]

/-- **Equation `(5.7)`**: for a row-stochastic matrix `X` on `2 * k + 1` vertices,
`residualMass X ≤ 1 - evenCycleMass X k - threeCycleMass X`. -/
theorem residualMass_le_one_sub_evenCycleMass_sub_threeCycleMass
    {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R] [PartialOrder R]
    [IsOrderedRing R] {k : ℕ} (hcard : Fintype.card α = 2 * k + 1) {X : Matrix α α R}
    (hXrow : X ∈ Matrix.rowStochastic R α) :
    residualMass X ≤ 1 - evenCycleMass X k - threeCycleMass X := by
  have hdisj_EQ : Disjoint (evenCycleMaps α k) (threeTwoPermMaps α) :=
    (disjoint_threeTwoPermMaps_evenCycleMaps k).symm
  have hdisj_EO : Disjoint (evenCycleMaps α k) (residualMaps α) :=
    (disjoint_residualMaps_evenCycleMaps hcard).symm
  have hdisj_QO : Disjoint (threeTwoPermMaps α) (residualMaps α) :=
    disjoint_residualMaps_threeTwoPermMaps.symm
  have hdisj_EQO : Disjoint (evenCycleMaps α k ∪ threeTwoPermMaps α) (residualMaps α) :=
    Finset.disjoint_union_left.mpr ⟨hdisj_EO, hdisj_QO⟩
  have hsum_le : evenCycleMass X k + threeCycleMass X + residualMass X ≤ 1 := by
    rw [evenCycleMass_def, threeCycleMass_def, residualMass_def, ← Finset.sum_union hdisj_EQ,
      ← Finset.sum_union hdisj_EQO, ← sum_prodMass_eq_one hXrow]
    exact Finset.sum_le_univ_sum_of_nonneg fun f ↦
      prodMass_nonneg (fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hXrow) f
  rw [sub_sub]
  exact le_sub_iff_add_le'.mpr hsum_le

/-- **Lemma 5.2** (`completion identity`, `(5.6)`--`(5.7)`): for every symmetric doubly stochastic
matrix `X` on `2 * k + 1` vertices, the residual map family `residualMaps α` is disjoint from both
`evenCycleMaps α k` and `threeTwoPermMaps α`, its mass `O = residualMass X` is nonnegative,
`releasedMass X = evenCycleMass X k + 3 * threeCycleMass X + residualMass X` (`(5.6)`), and
`residualMass X ≤ 1 - evenCycleMass X k - threeCycleMass X` (`(5.7)`). -/
theorem completion_identity {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hcard : Fintype.card α = 2 * k + 1) {X : Matrix α α ℝ}
    (hX : X ∈ doublyStochastic ℝ α) (hXsymm : X.IsSymm) :
    0 ≤ residualMass X ∧
      Disjoint (residualMaps α) (evenCycleMaps α k) ∧
      Disjoint (residualMaps α) (threeTwoPermMaps α) ∧
      releasedMass X = evenCycleMass X k + 3 * threeCycleMass X + residualMass X ∧
      residualMass X ≤ 1 - evenCycleMass X k - threeCycleMass X := by
  have hXrow : X ∈ Matrix.rowStochastic ℝ α :=
    (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hX).1
  exact ⟨residualMass_nonneg (fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hXrow),
    disjoint_residualMaps_evenCycleMaps hcard,
    disjoint_residualMaps_threeTwoPermMaps,
    releasedMass_eq_evenCycleMass_add_three_mul_threeCycleMass_add_residualMass hcard hXrow hXsymm,
    residualMass_le_one_sub_evenCycleMass_sub_threeCycleMass hcard hXrow⟩

end Lemma52

/-! ### 4. Theorem 5.3: Symmetric triangle-charge inequality -/

section SymmetricCharge

/-- **Theorem 5.3** (`symmetric triangle charge`, `(5.8)`): for every symmetric doubly stochastic
matrix `X` on a finite type `α` of odd cardinality `2 * k + 1`,
`evenCycleMass X k - threeCycleMass X ≤ 1 / 2`. -/
theorem symmetric_triangle_charge {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hcard : Fintype.card α = 2 * k + 1) {X : Matrix α α ℝ}
    (hX : X ∈ doublyStochastic ℝ α) (hXsymm : X.IsSymm) :
    evenCycleMass X k - threeCycleMass X ≤ 1 / 2 := by
  have h51 := two_mul_evenCycleMass_le_releasedMass hcard hX hXsymm
  obtain ⟨_, _, _, h56, h57⟩ := completion_identity hcard hX hXsymm
  linarith

end SymmetricCharge

end Papers.arxiv_2608_08933
