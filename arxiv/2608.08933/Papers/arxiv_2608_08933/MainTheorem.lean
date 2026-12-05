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

public import PaperLib.Data.Nat.DoubleFactorial
public import Papers.arxiv_2608_08933.EqualityBlock
public import Papers.arxiv_2608_08933.Expansion
public import Papers.arxiv_2608_08933.SymmetricCharge
public import Papers.arxiv_2608_08933.TransposeSymm

import PaperLib.LinearAlgebra.Permanent.KroneckerBounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Enumerative.PerfectMatching
import TauCeti.LinearAlgebra.Matrix.Permutation

/-!
# Proof of the Kim--Roush Conjecture and Classification of Equality

This module completes the formalization of Yair Lavi, "The Maximum of $\mathrm{per}(I-A)$ in Odd
Order" (`arXiv:2608.08933v1`), proving Corollary 5.4, Sections 6 and 7, the introduction bounds
`(1.1)`, and Theorem 1.1 (`kim_roush_conjecture`).

## Main declarations

* `permanent_one_sub_le_two_pow_of_rowStochastic`, `isGreatest_permanent_one_sub_even`:
  row-stochastic bound $2^{\lfloor n / 2 \rfloor}$ and even-order doubly stochastic maximum $2^m$.
* `triangle_charge_inequality`: universal triangle-charge inequality $m_k(A) - Q_3(A) \le 1 / 2$.
* `totalEvenCycleMass_add_evenCycleMass_le`, `two_pow_pred_mul_three_halves`,
  `permanent_one_sub_le`, `permanent_one_sub_aStar`, `isGreatest_permanent_one_sub`,
  `masses_aStar`: odd-order maximum $3 \cdot 2^{k - 2}$ and masses $(3 / 4, 3 / 4, 1 / 4)$ at
  $A_\star$.
* `permanent_one_sub_monotone_chain`, `eq_masses_of_permanent_eq_max`,
  `permMatrix_conj_aStar_mem_and_permanent`, `permanent_one_sub_eq_max_iff`, `maximizerFinset`,
  `maximizerSet`, `coe_maximizerFinset`, `maximizerSet_finite`, `card_maximizerFinset`,
  `ncard_maximizerSet`: equality iff $A = P A_\star P^{\mathsf T}$ and exact count
  $\binom{2k + 1}{3} (2k - 3)!!$.
* `kim_roush_conjecture`, `kim_roush_n3_witness`, `kim_roush_n5_witness`: Theorem 1.1 and
  concrete witnesses at $n = 3$ and $n = 5$.

## Source correspondence

Corresponds to `kim-roush-odd-order-maximum.tex`
(`arXiv:2608.08933v1`): Equation `(1.1)` (lines 71--81), Theorem 1.1 (`(1.4)`--`(1.5)`,
lines 120--140), Corollary 5.4 (`(5.9)`, lines 719--728), Section 6 (`(6.1)`--`(6.4)`,
lines 730--777), and Section 7 (`(7.1)`--`(7.2)` and lines 778--898).
-/

public section

namespace Papers.arxiv_2608_08933

open Matrix
open scoped Nat

/-! ### 1. Row-stochastic upper bound and even-order maximum -/

section IntroBounds

private lemma one_sub_reindex {m n : Type*} [DecidableEq m] [DecidableEq n]
    (e : m ≃ n) (M : Matrix m m ℝ) : 1 - M.reindex e e = (1 - M).reindex e e := by
  ext i j; simp [Matrix.one_apply, e.symm.injective.eq_iff]

private lemma one_sub_blockDiagonal {m o : Type*} [DecidableEq m] [DecidableEq o]
    (M : o → Matrix m m ℝ) :
    1 - Matrix.blockDiagonal M = Matrix.blockDiagonal fun k ↦ 1 - M k := by
  ext ⟨i, r⟩ ⟨j, r'⟩
  by_cases hr : r = r' <;> by_cases hij : i = j <;> simp [Matrix.blockDiagonal_apply, hr, hij]

private lemma permanent_one_sub_p2 :
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) - p2Matrix).permanent = 2 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := 1 - p2Matrix
  have hM : M.permanent = M 0 0 * M 1 1 + M 1 0 * M 0 1 := by
    rw [Matrix.permanent, ← Fintype.sum_equiv Equiv.Perm.decomposeFin.symm
      (fun p : Fin 2 × Equiv.Perm (Fin 1) ↦ ∏ i, M (Equiv.Perm.decomposeFin.symm p i) i)
      (fun σ : Equiv.Perm (Fin 2) ↦ ∏ i, M (σ i) i) (fun _ ↦ rfl),
      Fintype.sum_prod_type, Fin.sum_univ_two,
      Fintype.sum_subsingleton _ (1 : Equiv.Perm (Fin 1)),
      Fintype.sum_subsingleton _ (1 : Equiv.Perm (Fin 1))]
    simp only [Equiv.Perm.decomposeFin_symm_of_one, Fin.prod_univ_two, Fin.isValue,
      Equiv.swap_self, Equiv.refl_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  change M.permanent = 2; rw [hM]; simp [M, p2Matrix_apply]; norm_num

private def aStarMate {k : ℕ} (i : Fin (2 * k + 1)) (hi : 3 ≤ i.1) : Fin (2 * k + 1) :=
  ⟨if (i.1 - 3) % 2 = 0 then i.1 + 1 else i.1 - 1, by have := i.isLt; split_ifs <;> omega⟩

@[simp] private lemma aStarMate_val {k : ℕ} (i : Fin (2 * k + 1)) (hi : 3 ≤ i.1) :
    (aStarMate i hi).1 = if (i.1 - 3) % 2 = 0 then i.1 + 1 else i.1 - 1 := rfl

private lemma three_le_aStarMate {k : ℕ} (i : Fin (2 * k + 1)) (hi : 3 ≤ i.1) :
    3 ≤ (aStarMate i hi).1 := by simp only [aStarMate_val]; split_ifs <;> omega

private lemma aStarMate_ne {k : ℕ} (i : Fin (2 * k + 1)) (hi : 3 ≤ i.1) :
    aStarMate i hi ≠ i := by
  intro h; have hv := congrArg Fin.val h; simp only [aStarMate_val] at hv; split_ifs at hv <;> omega

private lemma aStarMate_involutive {k : ℕ} (i : Fin (2 * k + 1)) (hi : 3 ≤ i.1) :
    aStarMate (aStarMate i hi) (three_le_aStarMate i hi) = i := by
  ext; simp only [aStarMate_val]; split_ifs <;> omega

private lemma aStar_apply_of_three_le {k : ℕ} (i j : Fin (2 * k + 1)) (hi : 3 ≤ i.1) :
    aStar k i j = if j = aStarMate i hi then 1 else 0 := by
  rw [aStar_apply]; have hi_lt := i.isLt; have hj_lt := j.isLt
  by_cases hj : j = aStarMate i hi
  · subst hj; have h3 := three_le_aStarMate i hi
    simp only [↓reduceIte, aStarMate_val] at *; split_ifs <;> first | rfl | omega
  · have hjv : j.1 ≠ (aStarMate i hi).1 := fun h ↦ hj (Fin.ext h)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
    simp only [aStarMate_val] at *; split_ifs at hjv ⊢ <;> first | rfl | omega

private def aStarTripleSet (k : ℕ) (hk : 1 ≤ k) : Finset (Fin (2 * k + 1)) :=
  {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}

private lemma mem_aStarTripleSet_iff {k : ℕ} {hk : 1 ≤ k} {i : Fin (2 * k + 1)} :
    i ∈ aStarTripleSet k hk ↔ i.1 < 3 := by
  simp only [aStarTripleSet, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega

private lemma three_le_of_notMem_aStarTripleSet {k : ℕ} {hk : 1 ≤ k} {i : Fin (2 * k + 1)}
    (hi : i ∉ aStarTripleSet k hk) : 3 ≤ i.1 := by
  have := mem_aStarTripleSet_iff.not.mp hi; omega

private lemma card_aStarTripleSet (k : ℕ) (hk : 1 ≤ k) :
    (aStarTripleSet k hk).card = 3 := by simp [aStarTripleSet, Fin.ext_iff]

private def aStarMatching (k : ℕ) (hk : 1 ≤ k) :
    TauCeti.PerfectMatching {x : Fin (2 * k + 1) // x ∉ aStarTripleSet k hk} :=
  let g : {x : Fin (2 * k + 1) // x ∉ aStarTripleSet k hk} →
      {x : Fin (2 * k + 1) // x ∉ aStarTripleSet k hk} := fun x ↦
    ⟨aStarMate x.1 (three_le_of_notMem_aStarTripleSet x.2), fun hm ↦ by
      have := three_le_aStarMate x.1 (three_le_of_notMem_aStarTripleSet x.2)
      have := mem_aStarTripleSet_iff.mp hm; omega⟩
  have hg_inv : Function.Involutive g := fun x ↦
    Subtype.ext (aStarMate_involutive x.1 (three_le_of_notMem_aStarTripleSet x.2))
  ⟨⟨g, g, hg_inv, hg_inv⟩, TauCeti.isPerfectMatching_iff.mpr ⟨hg_inv,
    fun x h ↦ aStarMate_ne x.1 (three_le_of_notMem_aStarTripleSet x.2) (congrArg Subtype.val h)⟩⟩

@[simp] private lemma aStarMatching_apply {k : ℕ} (hk : 1 ≤ k)
    (x : {x : Fin (2 * k + 1) // x ∉ aStarTripleSet k hk}) :
    ((aStarMatching k hk).val x).1 =
      aStarMate x.1 (three_le_of_notMem_aStarTripleSet x.2) := rfl

/-- For every nonnegative row-stochastic matrix `A` on a finite type `α`,
`(1 - A).permanent ≤ 2 ^ (Fintype.card α / 2)`. -/
theorem permanent_one_sub_le_two_pow_of_rowStochastic {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : A ∈ Matrix.rowStochastic ℝ α) :
    (1 - A).permanent ≤ (2 : ℝ) ^ (Fintype.card α / 2) := by
  classical
  have hnonneg : ∀ i j, 0 ≤ A i j := fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hA
  rw [even_cycle_expansion hA]
  calc
    ∑ f ∈ Finset.univ.filter (fun f : α → α ↦ HasEvenCycles f),
        (2 : ℝ) ^ cycleCount f * prodMass A f
      ≤ ∑ f ∈ Finset.univ.filter (fun f : α → α ↦ HasEvenCycles f),
          (2 : ℝ) ^ (Fintype.card α / 2) * prodMass A f :=
        Finset.sum_le_sum fun f hf ↦ by
          have := two_mul_cycleCount_le_card (Finset.mem_filter.mp hf).2
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) (by omega)) (prodMass_nonneg hnonneg f)
    _ ≤ ∑ f : α → α, (2 : ℝ) ^ (Fintype.card α / 2) * prodMass A f :=
        Finset.sum_le_univ_sum_of_nonneg fun f ↦
          mul_nonneg (by positivity) (prodMass_nonneg hnonneg f)
    _ = (2 : ℝ) ^ (Fintype.card α / 2) := by
        rw [← Finset.mul_sum, sum_prodMass_eq_one hA, mul_one]

/-- For every `m : ℕ`, the maximum of `(1 - A).permanent` over
`A ∈ doublyStochastic ℝ (Fin (2 * m))` is `2 ^ m`, attained by the direct sum of `m` copies of
`p2Matrix`. -/
theorem isGreatest_permanent_one_sub_even (m : ℕ) :
    IsGreatest ((fun A ↦ (1 - A).permanent) ''
      (doublyStochastic ℝ (Fin (2 * m)) : Set (Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)))
      ((2 : ℝ) ^ m) := by
  let D : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ :=
    Matrix.blockDiagonal fun _ : Fin m ↦ p2Matrix
  have hD_symm : D.IsSymm := Matrix.IsSymm.ext fun ⟨b₁, r₁⟩ ⟨b₂, r₂⟩ ↦ by
    by_cases hr : r₁ = r₂ <;> by_cases hb : b₁ = b₂ <;>
      simp [D, Matrix.blockDiagonal_apply, hr, hb, eq_comm]
  have hD_row : ∀ p : Fin 2 × Fin m, ∑ q : Fin 2 × Fin m, D p q = 1 := fun ⟨b, r⟩ ↦ by
    simp only [D, Matrix.blockDiagonal_apply, Fintype.sum_prod_type]
    have hr : ∑ b' : Fin 2, ∑ r' : Fin m, (if r = r' then p2Matrix b b' else 0) =
        ∑ b' : Fin 2, p2Matrix b b' := by simp [Finset.sum_ite_eq]
    rw [hr, Fin.sum_univ_two]; fin_cases b <;> norm_num
  have hD_ds : D ∈ doublyStochastic ℝ (Fin 2 × Fin m) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun ⟨b₁, r₁⟩ ⟨b₂, r₂⟩ ↦ ?_, hD_row,
      fun q ↦ by simpa only [← hD_symm.apply] using hD_row q⟩
    by_cases hr : r₁ = r₂ <;> by_cases hb : b₁ = b₂ <;>
      simp [D, Matrix.blockDiagonal_apply, hr, hb]
  let A₀ := D.reindex finProdFinEquiv finProdFinEquiv
  have hper₀ : (1 - A₀).permanent = (2 : ℝ) ^ m := by
    rw [one_sub_reindex, Matrix.permanent_reindex, one_sub_blockDiagonal,
      Matrix.permanent_blockDiagonal]; simp [permanent_one_sub_p2]
  refine ⟨⟨A₀, reindex_mem_doublyStochastic hD_ds, hper₀⟩, ?_⟩
  rintro _ ⟨A, hA, rfl⟩
  have hrow := (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hA).1
  simpa [Fintype.card_fin] using permanent_one_sub_le_two_pow_of_rowStochastic hrow

end IntroBounds

/-! ### 2. Universal triangle-charge inequality -/

section UniversalCharge

/-- Universal triangle-charge inequality: for every doubly stochastic matrix `A` on a finite type
`α` of odd cardinality `2 * k + 1`, `evenCycleMass A k - threeCycleMass A ≤ 1 / 2`. -/
theorem triangle_charge_inequality {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hcard : Fintype.card α = 2 * k + 1) {A : Matrix α α ℝ} (hA : A ∈ doublyStochastic ℝ α) :
    evenCycleMass A k - threeCycleMass A ≤ 1 / 2 :=
  (transpose_symmetrization hcard hA).trans
    (symmetric_triangle_charge hcard (symmetrize_mem_doublyStochastic hA) (symmetrize_isSymm A))

end UniversalCharge

/-! ### 3. Main upper bound, sharpness of `aStar`, and map masses -/

section OddOrderMax

/-- For every doubly stochastic matrix `A` on `2 * k + 1` vertices,
`totalEvenCycleMass A + evenCycleMass A k ≤ 1 - threeCycleMass A + evenCycleMass A k ≤ 3 / 2`. -/
theorem totalEvenCycleMass_add_evenCycleMass_le {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hcard : Fintype.card α = 2 * k + 1) {A : Matrix α α ℝ} (hA : A ∈ doublyStochastic ℝ α) :
    totalEvenCycleMass A + evenCycleMass A k ≤ 1 - threeCycleMass A + evenCycleMass A k ∧
      1 - threeCycleMass A + evenCycleMass A k ≤ 3 / 2 := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hrow := (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hA).1
  have h43 := threeCycleMass_le_one_sub_totalEvenCycleMass hrow
  have h59 := triangle_charge_inequality hcard hA
  exact ⟨by linarith, by linarith⟩

/-- Exponent normalization `2 ^ (k - 1) * (3 / 2) = 3 * 2 ^ ((k : ℤ) - 2)` for `1 ≤ k`. -/
theorem two_pow_pred_mul_three_halves {k : ℕ} (hk : 1 ≤ k) :
    (2 : ℝ) ^ (k - 1) * (3 / 2 : ℝ) = (3 : ℝ) * (2 : ℝ) ^ ((k : ℤ) - 2) := by
  have hz : (k : ℤ) - 2 = ((k - 1 : ℕ) : ℤ) - 1 := by omega
  rw [hz, _root_.zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_one]; ring

/-- For `1 ≤ k` and every doubly stochastic matrix `A` on `2 * k + 1` vertices,
`(1 - A).permanent ≤ 3 * 2 ^ ((k : ℤ) - 2)`. -/
theorem permanent_one_sub_le {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 1 ≤ k) (hcard : Fintype.card α = 2 * k + 1) {A : Matrix α α ℝ}
    (hA : A ∈ doublyStochastic ℝ α) :
    (1 - A).permanent ≤ (3 : ℝ) * (2 : ℝ) ^ ((k : ℤ) - 2) := by
  have h32 := layer_reduction hk hcard hA
  obtain ⟨h1, h2⟩ := totalEvenCycleMass_add_evenCycleMass_le hcard hA
  calc
    (1 - A).permanent ≤ (2 : ℝ) ^ (k - 1) * (totalEvenCycleMass A + evenCycleMass A k) := h32
    _ ≤ (2 : ℝ) ^ (k - 1) * (3 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    _ = (3 : ℝ) * (2 : ℝ) ^ ((k : ℤ) - 2) := two_pow_pred_mul_three_halves hk

/-- For every `1 ≤ k`, the Kim--Roush matrix `aStar k` satisfies
`(1 - aStar k).permanent = 3 * 2 ^ ((k : ℤ) - 2)`. -/
theorem permanent_one_sub_aStar {k : ℕ} (hk : 1 ≤ k) :
    (1 - aStar k).permanent = (3 : ℝ) * (2 : ℝ) ^ ((k : ℤ) - 2) := by
  have hfb : (1 : Matrix (Fin 3 ⊕ (Fin 2 × Fin (k - 1))) _ ℝ) -
      Matrix.fromBlocks j3MinusI3Half 0 0 (Matrix.blockDiagonal fun _ : Fin (k - 1) ↦ p2Matrix) =
      Matrix.fromBlocks (1 - j3MinusI3Half) 0 0
        (1 - Matrix.blockDiagonal fun _ : Fin (k - 1) ↦ p2Matrix) := by
    ext (a | b) (a' | b') <;> simp [Matrix.one_apply]
  have hj3 : j3MinusI3Half = (1 / 2 : ℝ) • finThreeCycle.permMatrix ℝ +
      (1 - 1 / 2 : ℝ) • (finThreeCycle.permMatrix ℝ)ᵀ := by
    have he : finThreeCycle 0 = 1 ∧ finThreeCycle 1 = 2 ∧ finThreeCycle 2 = 0 := by
      rw [finThreeCycle_def]; decide
    have hp : ∀ i j : Fin 3, finThreeCycle.permMatrix ℝ i j =
        if finThreeCycle i = j then 1 else 0 := fun i j ↦ by
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
    have h3 : ∀ {P : Fin 3 → Prop}, P 0 → P 1 → P 2 → ∀ i, P i :=
      fun h0 h1 h2 i ↦ by fin_cases i; exacts [h0, h1, h2]
    apply Matrix.ext; refine h3 ?_ ?_ ?_ <;> refine h3 ?_ ?_ ?_ <;>
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply, hp,
        j3MinusI3Half_apply, he.1, he.2.1, he.2.2, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        smul_eq_mul] <;> norm_num
  have hper_j3 : ((1 : Matrix (Fin 3) (Fin 3) ℝ) - j3MinusI3Half).permanent = 3 / 2 := by
    rw [hj3, permanent_one_sub_finThreeCycle_comb]; norm_num
  rw [aStar_eq_reindex_fromBlocks k hk, one_sub_reindex, Matrix.permanent_reindex, hfb,
    Matrix.permanent_fromBlocks_zero, one_sub_blockDiagonal, Matrix.permanent_blockDiagonal,
    hper_j3]
  simp only [permanent_one_sub_p2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [mul_comm, two_pow_pred_mul_three_halves hk]

/-- On any finite type `α` of cardinality `2 * k + 1` (`1 ≤ k`), the maximum of
`(1 - A).permanent` over `A ∈ doublyStochastic ℝ α` is `3 * 2 ^ ((k : ℤ) - 2)`. -/
theorem isGreatest_permanent_one_sub {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 1 ≤ k) (hcard : Fintype.card α = 2 * k + 1) :
    IsGreatest ((fun A ↦ (1 - A).permanent) '' (doublyStochastic ℝ α : Set (Matrix α α ℝ)))
      ((3 : ℝ) * (2 : ℝ) ^ ((k : ℤ) - 2)) := by
  let e : Fin (2 * k + 1) ≃ α := Fintype.equivOfCardEq (by simp [hcard])
  let A₀ : Matrix α α ℝ := (aStar k).reindex e e
  have hper₀ : (1 - A₀).permanent = (3 : ℝ) * (2 : ℝ) ^ ((k : ℤ) - 2) := by
    rw [one_sub_reindex, Matrix.permanent_reindex, permanent_one_sub_aStar hk]
  refine ⟨⟨A₀, reindex_mem_doublyStochastic (aStar_mem_doublyStochastic k hk), hper₀⟩, ?_⟩
  rintro _ ⟨A, hA, rfl⟩; exact permanent_one_sub_le hk hcard hA

/-- Monotone upper-bound chain for `1 ≤ k` and `A ∈ doublyStochastic ℝ α` on `2 * k + 1` vertices:
`(1 - A).permanent ≤ 2^(k - 1) * (M + m_k) ≤ 2^(k - 1) * (M + Q_3 + 1/2) ≤ 2^(k - 1) * (3 / 2)`. -/
theorem permanent_one_sub_monotone_chain {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 1 ≤ k) (hcard : Fintype.card α = 2 * k + 1) {A : Matrix α α ℝ}
    (hA : A ∈ doublyStochastic ℝ α) :
    (1 - A).permanent ≤ (2 : ℝ) ^ (k - 1) * (totalEvenCycleMass A + evenCycleMass A k) ∧
      (2 : ℝ) ^ (k - 1) * (totalEvenCycleMass A + evenCycleMass A k) ≤
        (2 : ℝ) ^ (k - 1) * (totalEvenCycleMass A + threeCycleMass A + 1 / 2) ∧
      (2 : ℝ) ^ (k - 1) * (totalEvenCycleMass A + threeCycleMass A + 1 / 2) ≤
        (2 : ℝ) ^ (k - 1) * (3 / 2) := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hrow := (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hA).1
  have h59 := triangle_charge_inequality hcard hA
  have h43 := threeCycleMass_le_one_sub_totalEvenCycleMass hrow
  exact ⟨layer_reduction hk hcard hA, mul_le_mul_of_nonneg_left (by linarith) (by positivity),
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)⟩

/-- If `A ∈ doublyStochastic ℝ α` on `2 * k + 1` vertices (`1 ≤ k`) attains
`(1 - A).permanent = 3 * 2 ^ ((k : ℤ) - 2)`, then
`totalEvenCycleMass A + evenCycleMass A k = 3 / 2`,
`evenCycleMass A k - threeCycleMass A = 1 / 2`, and `threeCycleMass A = 1 - totalEvenCycleMass A`.
-/
theorem eq_masses_of_permanent_eq_max {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 1 ≤ k) (hcard : Fintype.card α = 2 * k + 1) {A : Matrix α α ℝ}
    (hA : A ∈ doublyStochastic ℝ α)
    (hmax : (1 - A).permanent = (3 : ℝ) * (2 : ℝ) ^ ((k : ℤ) - 2)) :
    totalEvenCycleMass A + evenCycleMass A k = 3 / 2 ∧
      evenCycleMass A k - threeCycleMass A = 1 / 2 ∧
      threeCycleMass A = 1 - totalEvenCycleMass A := by
  obtain ⟨hc1, hc2, hc3⟩ := permanent_one_sub_monotone_chain hk hcard hA
  have hend := hmax.trans (two_pow_pred_mul_three_halves hk).symm
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
  have hm1 := mul_left_cancel₀ hpos.ne' (le_antisymm (hc2.trans hc3) (hend ▸ hc1))
  have hm2 := mul_left_cancel₀ hpos.ne' (le_antisymm hc3 (by linarith))
  exact ⟨hm1, by linarith, by linarith⟩

private lemma mutualPairHafnian_aStar_singleton {k : ℕ} (hk : 1 ≤ k) (v : Fin (2 * k + 1)) :
    mutualPairHafnian (aStar k) {v} = if v.1 < 3 then 1 / 4 else 0 := by
  rw [mutualPairHafnian_eq_sum]; split_ifs with hv
  · let g : {x : Fin (2 * k + 1) // x ∉ ({v} : Finset _)} →
        {x : Fin (2 * k + 1) // x ∉ ({v} : Finset _)} := fun x ↦
      if hx : 3 ≤ x.1.1 then ⟨aStarMate x.1 hx, by
        have := three_le_aStarMate x.1 hx; simp only [Finset.mem_singleton, Fin.ext_iff]; omega⟩
      else
        have := Fin.val_ne_of_ne (Finset.notMem_singleton.mp x.2)
        ⟨⟨3 - v.1 - x.1.1, by omega⟩, by simp only [Finset.mem_singleton, Fin.ext_iff]; omega⟩
    have hg_inv : Function.Involutive g := fun x ↦ by
      have := Fin.val_ne_of_ne (Finset.notMem_singleton.mp x.2)
      by_cases hx : 3 ≤ x.1.1
      · have h3 := three_le_aStarMate x.1 hx
        apply Subtype.ext; simp only [g, hx, h3, ↓reduceDIte]; exact aStarMate_involutive x.1 hx
      · have hgx : (g x).1.1 = 3 - v.1 - x.1.1 := by simp [g, hx]
        have hnot3 : ¬3 ≤ (g x).1.1 := by omega
        ext; simp only [g, hnot3, ↓reduceDIte]; rw [hgx]; omega
    have hg_ne : ∀ x, g x ≠ x := fun x h ↦ by
      have hval := congrArg (fun z ↦ z.1.1) h
      have := Fin.val_ne_of_ne (Finset.notMem_singleton.mp x.2)
      by_cases hx : 3 ≤ x.1.1
      · simp only [g, hx, ↓reduceDIte] at hval; exact aStarMate_ne x.1 hx (Fin.ext hval)
      · simp only [g, hx, ↓reduceDIte] at hval; omega
    let ν₀ := TauCeti.PerfectMatching.ofInvolutive hg_inv hg_ne
    have hzero : ∀ ν ∈ (Finset.univ : Finset (TauCeti.PerfectMatching _)), ν ≠ ν₀ →
        (∏ x : {x : Fin (2 * k + 1) // x ∉ ({v} : Finset _)}, aStar k x.1 (ν.val x).1) = 0 := by
      intro ν _ hne
      by_cases hex : ∃ x : {x // x ∉ ({v} : Finset _)}, 3 ≤ x.1.1 ∧ ν.val x ≠ ν₀.val x
      · obtain ⟨x, hx, hnx⟩ := hex; refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
        rw [aStar_apply_of_three_le x.1 (ν.val x).1 hx]
        refine ite_eq_right_iff.mpr fun heq ↦ False.elim (hnx ?_)
        rw [TauCeti.PerfectMatching.ofInvolutive_apply]; ext; simp [g, hx, heq]
      · exfalso; apply hne; push Not at hex; refine Subtype.ext (Equiv.ext fun x ↦ ?_)
        rw [TauCeti.PerfectMatching.ofInvolutive_apply]
        by_cases hx : 3 ≤ x.1.1
        · have h := hex x hx; rwa [TauCeti.PerfectMatching.ofInvolutive_apply] at h
        · have hy_not3 : ¬3 ≤ (ν.val x).1.1 := fun hy3 ↦ by
            have h1 := hex (ν.val x) hy3
            rw [ν.apply_apply, TauCeti.PerfectMatching.ofInvolutive_apply] at h1
            have : 3 ≤ (g (ν.val x)).1.1 := by
              simp only [g, hy3, ↓reduceDIte]; exact three_le_aStarMate _ hy3
            exact hx (h1 ▸ this)
          have := Fin.val_ne_of_ne (Finset.notMem_singleton.mp x.2)
          have := Fin.val_ne_of_ne (Finset.notMem_singleton.mp (ν.val x).2)
          have : (ν.val x).1.1 ≠ x.1.1 := fun h ↦ ν.apply_ne x (Subtype.ext (Fin.ext h))
          ext; simp only [g, hx, ↓reduceDIte]; omega
    rw [Finset.sum_eq_single ν₀ hzero (fun h ↦ absurd (Finset.mem_univ ν₀) h)]
    let u₁ : {x : Fin (2 * k + 1) // x ∉ ({v} : Finset _)} :=
      ⟨⟨if v.1 = 0 then 1 else 0, by split_ifs <;> omega⟩, by
        simp only [Finset.mem_singleton, Fin.ext_iff]; split_ifs <;> omega⟩
    let u₂ : {x : Fin (2 * k + 1) // x ∉ ({v} : Finset _)} :=
      ⟨⟨if v.1 = 2 then 1 else 2, by split_ifs <;> omega⟩, by
        simp only [Finset.mem_singleton, Fin.ext_iff]; split_ifs <;> omega⟩
    have hu_ne : u₁ ≠ u₂ := fun h ↦ by
      have hv_eq := congrArg (fun z ↦ z.1.1) h; dsimp [u₁, u₂] at hv_eq
      split_ifs at hv_eq <;> omega
    let S : Finset {x : Fin (2 * k + 1) // x ∉ ({v} : Finset _)} := {u₁, u₂}
    rw [← Finset.prod_mul_prod_compl S]
    have hSc : ∀ x ∈ Sᶜ, aStar k x.1 (ν₀.val x).1 = 1 := fun x hxS ↦ by
      have hx3 : 3 ≤ x.1.1 := by
        by_contra hlt; apply Finset.mem_compl.mp hxS
        have := Fin.val_ne_of_ne (Finset.notMem_singleton.mp x.2)
        simp only [S, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Fin.ext_iff, u₁, u₂]
        split_ifs <;> omega
      rw [TauCeti.PerfectMatching.ofInvolutive_apply, aStar_apply_of_three_le x.1 _ hx3]
      simp [g, hx3]
    have hval_u : ∀ x ∈ S, aStar k x.1 (ν₀.val x).1 = 1 / 2 := fun x hxS ↦ by
      have hx_lt : x.1.1 < 3 := by
        rcases Finset.mem_insert.mp hxS with rfl | hx2
        · dsimp [u₁]; split_ifs <;> omega
        · rw [Finset.mem_singleton.mp hx2]; dsimp [u₂]; split_ifs <;> omega
      have hnot3 : ¬3 ≤ x.1.1 := by omega
      have := Fin.val_ne_of_ne (Finset.notMem_singleton.mp x.2)
      have hgx_lt : (ν₀.val x).1.1 < 3 := by
        rw [TauCeti.PerfectMatching.ofInvolutive_apply]; simp only [g, hnot3, ↓reduceDIte]; omega
      have hne_gx : x.1 ≠ (ν₀.val x).1 := fun h ↦ ν₀.apply_ne x (Subtype.ext h.symm)
      rw [aStar_apply]; simp [hx_lt, hgx_lt, hne_gx]
    rw [Finset.prod_eq_one hSc, mul_one, Finset.prod_pair hu_ne,
      hval_u u₁ (by simp [S]), hval_u u₂ (by simp [S])]; norm_num
  · have hv3 : 3 ≤ v.1 := by omega
    let x₀ : {x : Fin (2 * k + 1) // x ∉ ({v} : Finset _)} :=
      ⟨aStarMate v hv3, Finset.notMem_singleton.mpr (aStarMate_ne v hv3)⟩
    refine Finset.sum_eq_zero fun ν _ ↦ Finset.prod_eq_zero (Finset.mem_univ x₀) ?_
    rw [aStar_apply_of_three_le x₀.1 (ν.val x₀).1 (three_le_aStarMate v hv3),
      aStarMate_involutive v hv3]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.notMem_singleton.mp (ν.val x₀).2)

/-- At the Kim--Roush extremizer `aStar k` (`1 ≤ k`), the map masses equal
`(totalEvenCycleMass (aStar k), evenCycleMass (aStar k) k, threeCycleMass (aStar k)) =
(3 / 4, 3 / 4, 1 / 4)`. -/
theorem masses_aStar {k : ℕ} (hk : 1 ≤ k) :
    totalEvenCycleMass (aStar k) = 3 / 4 ∧
      evenCycleMass (aStar k) k = 3 / 4 ∧
      threeCycleMass (aStar k) = 1 / 4 := by
  have hds := aStar_mem_doublyStochastic k hk
  have hrow := (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hds).1
  obtain ⟨hm1, hm2, _⟩ := eq_masses_of_permanent_eq_max hk (Fintype.card_fin (2 * k + 1))
    hds (permanent_one_sub_aStar hk)
  have hmk : evenCycleMass (aStar k) k = 3 / 4 := by
    rw [evenCycleMass_top_eq_sum_diag (Fintype.card_fin (2 * k + 1)) hrow]
    simp_rw [mutualPairHafnian_aStar_singleton hk]
    have hterm : ∀ v : Fin (2 * k + 1),
        (1 - aStar k v v) * (if v.1 < 3 then (1 / 4 : ℝ) else 0) =
          if v ∈ aStarTripleSet k hk then (1 / 4 : ℝ) else 0 := fun v ↦ by
      by_cases hv : v.1 < 3
      · rw [aStar_apply]; simp [hv, mem_aStarTripleSet_iff.mpr hv]
      · have hnmem : v ∉ aStarTripleSet k hk := fun h ↦ hv (mem_aStarTripleSet_iff.mp h)
        simp [hv, hnmem]
    simp_rw [hterm]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, card_aStarTripleSet k hk]; norm_num
  exact ⟨by linarith, hmk, by linarith⟩

end OddOrderMax

/-! ### 4. Converse, equality classification, maximizer count, and main theorem -/

section EqualityClassification

private lemma permMatrix_conj_eq_reindex {n R : Type*} [Fintype n] [DecidableEq n]
    [Semiring R] (σ : Equiv.Perm n) (M : Matrix n n R) :
    σ.permMatrix R * M * (σ.permMatrix R)ᵀ = M.reindex σ.symm σ.symm := by
  rw [Matrix.transpose_permMatrix, Equiv.Perm.permMatrix, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext i j; simp [Equiv.Perm.inv_def]

/-- Every permutation conjugate `P * aStar k * Pᵀ` (`1 ≤ k`) is doubly stochastic and attains
`(1 - P * aStar k * Pᵀ).permanent = 3 * 2 ^ ((k : ℤ) - 2)`. -/
theorem permMatrix_conj_aStar_mem_and_permanent {k : ℕ} (hk : 1 ≤ k)
    (σ : Equiv.Perm (Fin (2 * k + 1))) :
    σ.permMatrix ℝ * aStar k * (σ.permMatrix ℝ)ᵀ ∈ doublyStochastic ℝ (Fin (2 * k + 1)) ∧
      (1 - σ.permMatrix ℝ * aStar k * (σ.permMatrix ℝ)ᵀ).permanent =
        (3 : ℝ) * (2 : ℝ) ^ ((k : ℤ) - 2) := by
  rw [permMatrix_conj_eq_reindex, one_sub_reindex, Matrix.permanent_reindex,
    permanent_one_sub_aStar hk]
  exact ⟨reindex_mem_doublyStochastic (aStar_mem_doublyStochastic k hk), rfl⟩

/-- For `1 ≤ k` and `A ∈ doublyStochastic ℝ (Fin (2 * k + 1))`, equality
`(1 - A).permanent = 3 * 2 ^ ((k : ℤ) - 2)` holds if and only if
`A = σ.permMatrix ℝ * aStar k * (σ.permMatrix ℝ)ᵀ` for some permutation `σ`. -/
theorem permanent_one_sub_eq_max_iff {k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin (2 * k + 1))) :
    (1 - A).permanent = (3 : ℝ) * (2 : ℝ) ^ ((k : ℤ) - 2) ↔
      ∃ σ : Equiv.Perm (Fin (2 * k + 1)),
        A = σ.permMatrix ℝ * aStar k * (σ.permMatrix ℝ)ᵀ := by
  refine ⟨fun hmax ↦ ?_, fun ⟨σ, h⟩ ↦ h ▸ (permMatrix_conj_aStar_mem_and_permanent hk σ).2⟩
  obtain ⟨_, _, hq⟩ := eq_masses_of_permanent_eq_max hk (Fintype.card_fin (2 * k + 1)) hA hmax
  have hper : (1 - A).permanent = (3 / 2 : ℝ) * (2 : ℝ) ^ (k - 1) := by
    rw [hmax, ← two_pow_pred_mul_three_halves hk, mul_comm]
  exact exists_permMatrix_conj_aStar_of_eq_threeCycleMass hk hA hq hper

/-- Finset of all permutation conjugates `σ.permMatrix ℝ * aStar k * (σ.permMatrix ℝ)ᵀ` of
`aStar k`. -/
noncomputable def maximizerFinset (k : ℕ) :
    Finset (Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ) :=
  Finset.univ.image fun σ : Equiv.Perm (Fin (2 * k + 1)) ↦
    σ.permMatrix ℝ * aStar k * (σ.permMatrix ℝ)ᵀ

/-- Definitional expansion of `maximizerFinset`. -/
theorem maximizerFinset_def (k : ℕ) : maximizerFinset k = Finset.univ.image
    fun σ : Equiv.Perm (Fin (2 * k + 1)) ↦ σ.permMatrix ℝ * aStar k * (σ.permMatrix ℝ)ᵀ := by rfl

/-- Membership characterization for `maximizerFinset`. -/
@[simp] theorem mem_maximizerFinset_iff {k : ℕ}
    {A : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ} :
    A ∈ maximizerFinset k ↔
      ∃ σ : Equiv.Perm (Fin (2 * k + 1)), σ.permMatrix ℝ * aStar k * (σ.permMatrix ℝ)ᵀ = A := by
  simp [maximizerFinset]

/-- Set of doubly stochastic matrices in `Fin (2 * k + 1)` attaining
`(1 - A).permanent = 3 * 2 ^ ((k : ℤ) - 2)`. -/
def maximizerSet (k : ℕ) : Set (Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ) :=
  {A ∈ doublyStochastic ℝ (Fin (2 * k + 1)) |
    (1 - A).permanent = (3 : ℝ) * (2 : ℝ) ^ ((k : ℤ) - 2)}

/-- Definitional expansion of `maximizerSet`. -/
theorem maximizerSet_def (k : ℕ) : maximizerSet k = {A ∈ doublyStochastic ℝ (Fin (2 * k + 1)) |
    (1 - A).permanent = (3 : ℝ) * (2 : ℝ) ^ ((k : ℤ) - 2)} := by rfl

/-- Membership characterization for `maximizerSet`. -/
@[simp] theorem mem_maximizerSet_iff {k : ℕ} {A : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ} :
    A ∈ maximizerSet k ↔ A ∈ doublyStochastic ℝ (Fin (2 * k + 1)) ∧
      (1 - A).permanent = (3 : ℝ) * (2 : ℝ) ^ ((k : ℤ) - 2) := by rfl

/-- For `1 ≤ k`, the underlying set of `maximizerFinset k` coincides with `maximizerSet k`. -/
theorem coe_maximizerFinset {k : ℕ} (hk : 1 ≤ k) :
    (maximizerFinset k : Set (Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ)) = maximizerSet k := by
  ext A; simp only [Finset.mem_coe, mem_maximizerFinset_iff, mem_maximizerSet_iff]
  refine ⟨fun ⟨σ, h⟩ ↦ h ▸ permMatrix_conj_aStar_mem_and_permanent hk σ, fun ⟨hds, hmax⟩ ↦ ?_⟩
  obtain ⟨σ, rfl⟩ := (permanent_one_sub_eq_max_iff hk hds).mp hmax; exact ⟨σ, rfl⟩

/-- For `1 ≤ k`, `maximizerSet k` is finite. -/
theorem maximizerSet_finite {k : ℕ} (hk : 1 ≤ k) : (maximizerSet k).Finite := by
  rw [← coe_maximizerFinset hk]; exact Finset.finite_toSet _

private noncomputable def configMatrix {k : ℕ} (T : Finset (Fin (2 * k + 1)))
    (ν : TauCeti.PerfectMatching {x : Fin (2 * k + 1) // x ∉ T}) :
    Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i ∈ T ∧ j ∈ T then (if i = j then 0 else 1 / 2)
    else if hi : i ∉ T then (if j = (ν.val ⟨i, hi⟩).1 then 1 else 0) else 0

private lemma aStar_eq_configMatrix (k : ℕ) (hk : 1 ≤ k) :
    aStar k = configMatrix (aStarTripleSet k hk) (aStarMatching k hk) := by
  ext i j; dsimp [configMatrix]; by_cases hi : i ∈ aStarTripleSet k hk
  · have hi3 : i.1 < 3 := mem_aStarTripleSet_iff.mp hi
    by_cases hj : j ∈ aStarTripleSet k hk
    · rw [aStar_apply]; simp [hi, hj, hi3, mem_aStarTripleSet_iff.mp hj]
    · have hnot3 : ¬3 ≤ i.1 := by omega
      rw [aStar_apply]; simp [hi, hj, hi3, mem_aStarTripleSet_iff.not.mp hj, hnot3]
  · rw [aStar_apply_of_three_le i j (three_le_of_notMem_aStarTripleSet hi)]
    simp only [hi, false_and, ↓reduceIte, not_false_eq_true, ↓reduceDIte]
    exact if_congr Iff.rfl rfl rfl

private def complMapEquiv {α : Type*} (T : Finset α) (σ : Equiv.Perm α) :
    {x : α // x ∉ T} ≃ {y : α // y ∉ T.map σ.symm.toEmbedding} where
  toFun x := ⟨σ.symm x.1, by simp [x.2]⟩
  invFun y := ⟨σ y.1, by simpa using y.2⟩
  left_inv x := Subtype.ext (σ.apply_symm_apply x.1)
  right_inv y := Subtype.ext (σ.symm_apply_apply y.1)

private lemma reindex_configMatrix {k : ℕ} (T : Finset (Fin (2 * k + 1)))
    (ν : TauCeti.PerfectMatching {x : Fin (2 * k + 1) // x ∉ T})
    (σ : Equiv.Perm (Fin (2 * k + 1))) :
    (configMatrix T ν).reindex σ.symm σ.symm = configMatrix (T.map σ.symm.toEmbedding)
      (TauCeti.PerfectMatching.congr (complMapEquiv T σ) ν) := by
  ext i j; by_cases hi : σ i ∈ T
  · by_cases hj : σ j ∈ T <;>
      simp [configMatrix, hi, hj, Finset.mem_map_equiv, σ.injective.eq_iff]
  · have hi' : i ∉ T.map σ.symm.toEmbedding := by simpa [Finset.mem_map_equiv] using hi
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, configMatrix,
      Matrix.of_apply, hi, hi', false_and, ↓reduceIte, not_false_eq_true, ↓reduceDIte,
      TauCeti.PerfectMatching.congr_val_apply, complMapEquiv, Equiv.coe_fn_mk,
      Equiv.coe_fn_symm_mk]
    exact if_congr ⟨fun h ↦ by rw [← h, σ.symm_apply_apply],
      fun h ↦ by rw [h, σ.apply_symm_apply]⟩ rfl rfl

private lemma cycleType_of_perfectMatching {β : Type*} [Fintype β] [DecidableEq β]
    {m : ℕ} (hcard : Fintype.card β = 2 * m) (ν : TauCeti.PerfectMatching β) :
    ν.val.cycleType = Multiset.replicate m 2 := by
  have hsupp : ν.val.support = Finset.univ := by ext x; simp [Equiv.Perm.mem_support, ν.apply_ne x]
  have hsum : ν.val.cycleType.sum = 2 * m := by
    rw [Equiv.Perm.sum_cycleType, hsupp, Finset.card_univ, hcard]
  have hall2 : ∀ r ∈ ν.val.cycleType, r = 2 := fun r hr ↦ by
    obtain ⟨c, τ, hmul, hdisj, hc, hrcard⟩ := Equiv.Perm.mem_cycleType_iff.mp hr
    have h2le : 2 ≤ r := hrcard ▸ hc.two_le_card_support
    have hc_sq : c ^ 2 = 1 := Equiv.ext fun y ↦ by
      change c (c y) = y; by_cases hy : y ∈ c.support
      · have h1 : ν.val y = c y := by
          rw [hmul, Equiv.Perm.mul_apply, (hdisj y).resolve_left (Equiv.Perm.mem_support.mp hy)]
        have hcy := Equiv.Perm.apply_mem_support.mpr hy
        have h2 : ν.val (c y) = c (c y) := by
          rw [hmul, Equiv.Perm.mul_apply]
          exact congrArg c ((hdisj (c y)).resolve_left (Equiv.Perm.mem_support.mp hcy))
        rw [← h2, ← h1, ν.apply_apply y]
      · have hfix := Equiv.Perm.notMem_support.mp hy; rw [hfix, hfix]
    have hdvd : r ∣ 2 := by rw [← hrcard, ← hc.orderOf, orderOf_dvd_iff_pow_eq_one]; exact hc_sq
    have := Nat.le_of_dvd (by decide) hdvd; omega
  have hrep := Multiset.eq_replicate_of_mem hall2
  have hsum' := congrArg Multiset.sum hrep
  rw [Multiset.sum_replicate, smul_eq_mul, mul_comm, hsum] at hsum'
  have hcard_eq : ν.val.cycleType.card = m := by omega
  rwa [hcard_eq] at hrep

private lemma card_compl_triple {k : ℕ} (hk : 1 ≤ k) {T : Finset (Fin (2 * k + 1))}
    (hT : T.card = 3) : Fintype.card {x : Fin (2 * k + 1) // x ∉ T} = 2 * (k - 1) := by
  let e_compl : {x : Fin (2 * k + 1) // x ∉ T} ≃ {x : Fin (2 * k + 1) // x ∈ Tᶜ} :=
    Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl.symm
  rw [Fintype.card_congr e_compl, Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hT]; omega

private lemma configMatrix_mem_maximizerFinset {k : ℕ} (hk : 1 ≤ k)
    {T : Finset (Fin (2 * k + 1))} (hT : T.card = 3)
    (ν : TauCeti.PerfectMatching {x : Fin (2 * k + 1) // x ∉ T}) :
    configMatrix T ν ∈ maximizerFinset k := by
  have hT₀ : (aStarTripleSet k hk).card = 3 := card_aStarTripleSet k hk
  let e₁ : {x : Fin (2 * k + 1) // x ∈ T} ≃ {x : Fin (2 * k + 1) // x ∈ aStarTripleSet k hk} :=
    Fintype.equivOfCardEq (by simp [hT, hT₀])
  have hcT := card_compl_triple hk hT; have hcT₀ := card_compl_triple hk hT₀
  let e₀ : {x : Fin (2 * k + 1) // x ∉ T} ≃ {x : Fin (2 * k + 1) // x ∉ aStarTripleSet k hk} :=
    Fintype.equivOfCardEq (hcT.trans hcT₀.symm)
  let ν₁ := TauCeti.PerfectMatching.congr e₀ ν
  have hconj : IsConj ν₁.val (aStarMatching k hk).val := by
    rw [Equiv.Perm.isConj_iff_cycleType_eq, cycleType_of_perfectMatching hcT₀ ν₁,
      cycleType_of_perfectMatching hcT₀ (aStarMatching k hk)]
  obtain ⟨τ, hτ⟩ := isConj_iff.mp hconj
  let e₂ := e₀.trans τ
  have he₂ : ∀ x, e₂ (ν.val x) = (aStarMatching k hk).val (e₂ x) := fun x ↦ by
    simpa [e₂, ν₁, TauCeti.PerfectMatching.congr_val_apply] using
      Equiv.Perm.ext_iff.mp hτ (τ (e₀ x))
  let σ : Equiv.Perm (Fin (2 * k + 1)) :=
    { toFun := fun i ↦ if hi : i ∈ T then (e₁ ⟨i, hi⟩).1 else (e₂ ⟨i, hi⟩).1
      invFun := fun j ↦
        if hj : j ∈ aStarTripleSet k hk then (e₁.symm ⟨j, hj⟩).1 else (e₂.symm ⟨j, hj⟩).1
      left_inv := fun i ↦ by by_cases hi : i ∈ T <;> simp [hi, (e₁ _).2, (e₂ _).2]
      right_inv := fun j ↦ by
        by_cases hj : j ∈ aStarTripleSet k hk <;> simp [hj, (e₁.symm _).2, (e₂.symm _).2] }
  have hσ_mem : ∀ i : Fin (2 * k + 1), σ i ∈ aStarTripleSet k hk ↔ i ∈ T := fun i ↦ by
    by_cases hi : i ∈ T <;> simp [σ, hi, (e₁ _).2, (e₂ _).2]
  have hσ_compl : ∀ (i : Fin (2 * k + 1)) (hi : i ∉ T),
      σ (ν.val ⟨i, hi⟩).1 = ((aStarMatching k hk).val ⟨σ i, (hσ_mem i).not.mpr hi⟩).1 :=
    fun i hi ↦ by
      have h1 : σ i = (e₂ ⟨i, hi⟩).1 := by simp [σ, hi]
      have h2 : σ (ν.val ⟨i, hi⟩).1 = (e₂ (ν.val ⟨i, hi⟩)).1 := by simp [σ, (ν.val ⟨i, hi⟩).2]
      rw [h2, he₂ ⟨i, hi⟩]
      exact congrArg (fun z ↦ ((aStarMatching k hk).val z).1) (Subtype.ext h1.symm)
  rw [mem_maximizerFinset_iff]; refine ⟨σ, ?_⟩
  rw [permMatrix_conj_eq_reindex, aStar_eq_configMatrix k hk]; ext i j
  by_cases hi : i ∈ T
  · by_cases hj : j ∈ T
    · simp [configMatrix, hi, hj, (hσ_mem i).mpr hi, (hσ_mem j).mpr hj, σ.injective.eq_iff]
    · simp [configMatrix, hi, hj, (hσ_mem i).mpr hi, (hσ_mem j).not.mpr hj]
  · have hσi : σ i ∉ aStarTripleSet k hk := (hσ_mem i).not.mpr hi
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, configMatrix,
      Matrix.of_apply, hi, hσi, false_and, ↓reduceIte, not_false_eq_true, ↓reduceDIte]
    exact if_congr (by rw [← hσ_compl i hi, σ.injective.eq_iff]) rfl rfl

private lemma mem_iff_exists_half_configMatrix {k : ℕ} {T : Finset (Fin (2 * k + 1))}
    (hT : T.card = 3) (ν : TauCeti.PerfectMatching {x : Fin (2 * k + 1) // x ∉ T})
    (i : Fin (2 * k + 1)) :
    i ∈ T ↔ ∃ j : Fin (2 * k + 1), configMatrix T ν i j = 1 / 2 := by
  refine ⟨fun hi ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
  · obtain ⟨j, hj⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hi, hT]; decide)
    obtain ⟨hji, hjT⟩ := Finset.mem_erase.mp hj
    exact ⟨j, by simp [configMatrix, hi, hjT, hji.symm]⟩
  · by_contra hi
    simp only [configMatrix, Matrix.of_apply, hi, false_and, ↓reduceIte, not_false_eq_true,
      ↓reduceDIte] at hj
    split_ifs at hj <;> norm_num at hj

/-- For `1 ≤ k`, the number of distinct maximizers in `maximizerFinset k` equals
`(2 * k + 1).choose 3 * Int.doubleFactorial (2 * k - 3)`. -/
theorem card_maximizerFinset {k : ℕ} (hk : 1 ≤ k) :
    (maximizerFinset k).card =
      (2 * k + 1).choose 3 * Int.doubleFactorial (2 * (k : ℤ) - 3) := by
  let P3 := (Finset.univ : Finset (Fin (2 * k + 1))).powersetCard 3
  let Idx := Σ T : {T : Finset (Fin (2 * k + 1)) // T ∈ P3},
    TauCeti.PerfectMatching {x : Fin (2 * k + 1) // x ∉ T.1}
  have hbij : Function.Bijective (fun p : Idx ↦
      (⟨configMatrix p.1.1 p.2,
        configMatrix_mem_maximizerFinset hk (Finset.mem_powersetCard.mp p.1.2).2 p.2⟩ :
        {M // M ∈ maximizerFinset k})) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨T₁, hT₁⟩, ν₁⟩ ⟨⟨T₂, hT₂⟩, ν₂⟩ heq
      have hM : configMatrix T₁ ν₁ = configMatrix T₂ ν₂ := congrArg Subtype.val heq
      have hTeq : T₁ = T₂ := Finset.ext fun i ↦ by
        rw [mem_iff_exists_half_configMatrix (Finset.mem_powersetCard.mp hT₁).2 ν₁,
          mem_iff_exists_half_configMatrix (Finset.mem_powersetCard.mp hT₂).2 ν₂, hM]
      subst hTeq; congr 1; refine Subtype.ext (Equiv.ext fun x ↦ ?_)
      have hentry := congr_fun (congr_fun hM x.1) (ν₁.val x).1
      simp only [configMatrix, Matrix.of_apply, x.2, false_and, ↓reduceIte, not_false_eq_true,
        ↓reduceDIte] at hentry
      by_contra hne
      rw [ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h) hne] at hentry; norm_num at hentry
    · rintro ⟨M, hM⟩
      obtain ⟨σ, rfl⟩ := mem_maximizerFinset_iff.mp hM
      let T' := (aStarTripleSet k hk).map σ.symm.toEmbedding
      have hT' : T' ∈ P3 := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_map, card_aStarTripleSet k hk]⟩
      let ν' := TauCeti.PerfectMatching.congr (complMapEquiv (aStarTripleSet k hk) σ)
        (aStarMatching k hk)
      refine ⟨⟨⟨T', hT'⟩, ν'⟩, Subtype.ext ?_⟩; dsimp only
      rw [permMatrix_conj_eq_reindex, aStar_eq_configMatrix k hk, reindex_configMatrix]
  have hcard_eq : (maximizerFinset k).card = Fintype.card Idx := by
    rw [← Fintype.card_coe]; exact (Fintype.card_of_bijective hbij).symm
  have hdf : (2 * (k - 1) - 1)‼ = Int.doubleFactorial (2 * (k : ℤ) - 3) := by
    rw [← Nat.intDoubleFactorial_two_mul_sub_one (k - 1)]; congr 1; omega
  rw [hcard_eq, Fintype.card_sigma]
  have hconst : ∀ T : {T // T ∈ P3},
      Fintype.card (TauCeti.PerfectMatching {x : Fin (2 * k + 1) // x ∉ T.1}) =
        Int.doubleFactorial (2 * (k : ℤ) - 3) := fun T ↦ by
    rw [TauCeti.card_perfectMatching _
      (card_compl_triple hk (Finset.mem_powersetCard.mp T.2).2), hdf]
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_coe, P3,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- For `1 ≤ k`, the cardinal `Set.ncard` of `maximizerSet k` equals
`(2 * k + 1).choose 3 * Int.doubleFactorial (2 * k - 3)`. -/
theorem ncard_maximizerSet {k : ℕ} (hk : 1 ≤ k) :
    (maximizerSet k).ncard =
      (2 * k + 1).choose 3 * Int.doubleFactorial (2 * (k : ℤ) - 3) := by
  rw [← coe_maximizerFinset hk, Set.ncard_coe_finset, card_maximizerFinset hk]

/-- Kim--Roush odd-order permanent theorem: for every `k ≥ 1`, the maximum of
`(1 - A).permanent` over `A ∈ doublyStochastic ℝ (Fin (2 * k + 1))` equals
`3 * 2 ^ ((k : ℤ) - 2)`, attained at `aStar k`; equality holds if and only if
`A = σ.permMatrix ℝ * aStar k * (σ.permMatrix ℝ)ᵀ` for a permutation `σ`; and there are finitely
many, namely `(2 * k + 1).choose 3 * Int.doubleFactorial (2 * k - 3)`, distinct maximizers. -/
theorem kim_roush_conjecture (k : ℕ) (hk : 1 ≤ k) :
    IsGreatest
      ((fun A ↦ (1 - A).permanent) ''
        (doublyStochastic ℝ (Fin (2 * k + 1)) :
          Set (Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ)))
      ((3 : ℝ) * (2 : ℝ) ^ ((k : ℤ) - 2)) ∧
    (aStar k ∈ doublyStochastic ℝ (Fin (2 * k + 1)) ∧
      (1 - aStar k).permanent = (3 : ℝ) * (2 : ℝ) ^ ((k : ℤ) - 2)) ∧
    (∀ A ∈ doublyStochastic ℝ (Fin (2 * k + 1)),
      (1 - A).permanent = (3 : ℝ) * (2 : ℝ) ^ ((k : ℤ) - 2) ↔
        ∃ σ : Equiv.Perm (Fin (2 * k + 1)),
          A = σ.permMatrix ℝ * aStar k * (σ.permMatrix ℝ)ᵀ) ∧
    ((maximizerSet k).Finite ∧
      (maximizerSet k).ncard =
        (2 * k + 1).choose 3 * Int.doubleFactorial (2 * (k : ℤ) - 3)) :=
  ⟨isGreatest_permanent_one_sub hk (Fintype.card_fin (2 * k + 1)),
    ⟨aStar_mem_doublyStochastic k hk, permanent_one_sub_aStar hk⟩,
    fun _ hA ↦ permanent_one_sub_eq_max_iff hk hA,
    ⟨maximizerSet_finite hk, ncard_maximizerSet hk⟩⟩

/-- Concrete `n = 3` (`k = 1`) witness: the maximum of `(1 - A).permanent` on `3 × 3` doubly
stochastic matrices is `3 / 2`, attained uniquely (`(maximizerSet 1).ncard = 1`) at `aStar 1`. -/
theorem kim_roush_n3_witness :
    IsGreatest ((fun A ↦ (1 - A).permanent) ''
      (doublyStochastic ℝ (Fin 3) : Set (Matrix (Fin 3) (Fin 3) ℝ))) (3 / 2 : ℝ) ∧
    aStar 1 ∈ doublyStochastic ℝ (Fin 3) ∧
    (1 - aStar 1).permanent = 3 / 2 ∧ (maximizerSet 1).ncard = 1 := by
  obtain ⟨hmax, ⟨hds, hper⟩, _, ⟨_, hcard⟩⟩ := kim_roush_conjecture 1 le_rfl
  have hval : (3 : ℝ) * (2 : ℝ) ^ (((1 : ℕ) : ℤ) - 2) = 3 / 2 := by norm_num
  have hcnt : (2 * 1 + 1).choose 3 * Int.doubleFactorial (2 * ((1 : ℕ) : ℤ) - 3) = 1 := by decide
  rw [hval] at hmax hper; rw [hcnt] at hcard; exact ⟨hmax, hds, hper, hcard⟩

/-- Concrete `n = 5` (`k = 2`) witness: the maximum of `(1 - A).permanent` on `5 × 5` doubly
stochastic matrices is `3`, attained at `aStar 2` with `(maximizerSet 2).ncard = 10` distinct
maximizers. -/
theorem kim_roush_n5_witness :
    IsGreatest ((fun A ↦ (1 - A).permanent) ''
      (doublyStochastic ℝ (Fin 5) : Set (Matrix (Fin 5) (Fin 5) ℝ))) (3 : ℝ) ∧
    aStar 2 ∈ doublyStochastic ℝ (Fin 5) ∧
    (1 - aStar 2).permanent = 3 ∧ (maximizerSet 2).ncard = 10 := by
  obtain ⟨hmax, ⟨hds, hper⟩, _, ⟨_, hcard⟩⟩ := kim_roush_conjecture 2 (by decide)
  have hval : (3 : ℝ) * (2 : ℝ) ^ (((2 : ℕ) : ℤ) - 2) = 3 := by norm_num
  have hcnt : (2 * 2 + 1).choose 3 * Int.doubleFactorial (2 * ((2 : ℕ) : ℤ) - 3) = 10 := by decide
  rw [hval] at hmax hper; rw [hcnt] at hcard; exact ⟨hmax, hds, hper, hcard⟩

end EqualityClassification

end Papers.arxiv_2608_08933
