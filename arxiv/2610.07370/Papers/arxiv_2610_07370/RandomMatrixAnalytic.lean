module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roee Gross, Yitzchak Grunbaum, Matteo
   Bertuzzo, Eitan Yaakobi, Alberto Ravagnani, "Optimal Codes for the Coverage Depth Problem and
   the Performance of Random Codes", arXiv:2610.07370 (v1), https://arxiv.org/abs/2610.07370.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.NumberTheory.Harmonic.Defs

import PaperLib.Algebra.BigOperators.Weierstrass
import PaperLib.Analysis.Asymptotics.EulerMaclaurin
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.LinearAlgebra.Matrix.ColumnRowPartitioned

/-!
# Combinatorial and Analytic Ingredients for Random Linear Codes

This module formalizes the finite-field matrix counting lemmas, auxiliary sequence $S_m(q)$,
and Euler–Maclaurin harmonic number estimates used in the analysis of uniformly random full-rank
codes:

* Counting full-rank $k \times n$ matrices $\mathcal{M}_{k,n}(q)$ over a finite field $F$,
  prefix submatrices of full rank via block decomposition, the resulting exact ratio identity,
  the multiplicative rewrite, and the Weierstrass product inequality;
* The auxiliary sequence $S_m(q) = \sum_{j=1}^m \frac{m}{j} q^{j-m}$, its recurrence,
  uniform upper bound $(q / (q - 1))^2$, and limit $q / (q - 1)$ as $m \to \infty$;
* Second-order Euler–Maclaurin harmonic number bounds and the constant-rate asymptotic limit for
  $n (H_n - H_{n-k}) - n \log(1 / (1 - R))$.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_07370

open scoped BigOperators
open Filter Finset Set

section FullRankMatrices

/-- The subtype of full-rank $k \times n$ matrices over a field $F$. -/
@[expose] def fullRankMatrices (F : Type*) [Field F] (k n : ℕ) : Type _ :=
  {A : Matrix (Fin k) (Fin n) F // A.rank = k}

/-- Definitional unfolding of `fullRankMatrices`. -/
theorem fullRankMatrices_def (F : Type*) [Field F] (k n : ℕ) :
    fullRankMatrices F k n = {A : Matrix (Fin k) (Fin n) F // A.rank = k} := by
  unfold fullRankMatrices
  rfl

noncomputable instance instFintypeFullRankMatrices (F : Type*) [Field F] [Fintype F]
    (k n : ℕ) : Fintype (fullRankMatrices F k n) := by
  classical exact Subtype.fintype _

/-- A $k \times \alpha$ matrix over a field has rank $k$ if and only if its rows are linearly
independent. -/
theorem rank_eq_iff_linearIndependent_row {F : Type*} [Field F] {k : ℕ} {α : Type*} [Fintype α]
    (A : Matrix (Fin k) α F) :
    A.rank = k ↔ LinearIndependent F A.row := by
  rw [A.rank_eq_finrank_span_row, linearIndependent_iff_card_eq_finrank_span,
    Fintype.card_fin, Set.finrank, eq_comm]

/-- Equivalence between `fullRankMatrices F k n` and linearly independent $k$-tuples of row
vectors in $F^n$. -/
def fullRankMatricesEquivLinearIndependent {F : Type*} [Field F] (k n : ℕ) :
    fullRankMatrices F k n ≃ {s : Fin k → (Fin n → F) // LinearIndependent F s} where
  toFun A := ⟨A.1.row, (rank_eq_iff_linearIndependent_row A.1).mp A.2⟩
  invFun s := ⟨Matrix.of s.1, (rank_eq_iff_linearIndependent_row (Matrix.of s.1)).mpr s.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- Exact count of full-rank $k \times n$ matrices over $F$ when $k \le n$. -/
theorem natCard_fullRankMatrices {F : Type*} [Field F] [Fintype F] (k n : ℕ) (hk : k ≤ n) :
    Nat.card (fullRankMatrices F k n) =
      ∏ i ∈ Finset.range k, (Fintype.card F ^ n - Fintype.card F ^ i) := by
  have hk' : k ≤ Module.finrank F (Fin n → F) := by
    simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hk
  rw [Nat.card_congr (fullRankMatricesEquivLinearIndependent (F := F) k n),
    card_linearIndependent hk', Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    Fin.prod_univ_eq_prod_range (fun i : ℕ ↦ Fintype.card F ^ n - Fintype.card F ^ i) k]

/-- `Fintype.card` version of `natCard_fullRankMatrices`. -/
theorem fintypeCard_fullRankMatrices {F : Type*} [Field F] [Fintype F] (k n : ℕ) (hk : k ≤ n) :
    Fintype.card (fullRankMatrices F k n) =
      ∏ i ∈ Finset.range k, (Fintype.card F ^ n - Fintype.card F ^ i) := by
  rw [← Nat.card_eq_fintype_card, natCard_fullRankMatrices k n hk]

/-- When $k \le n$, there is at least one full-rank $k \times n$ matrix over finite $F$. -/
theorem natCard_fullRankMatrices_pos {F : Type*} [Field F] [Finite F] (k n : ℕ) (hk : k ≤ n) :
    0 < Nat.card (fullRankMatrices F k n) := by
  have := Fintype.ofFinite F
  rw [natCard_fullRankMatrices k n hk]
  refine Finset.prod_pos fun i hi ↦ ?_
  have hlt : i < n := lt_of_lt_of_le (Finset.mem_range.mp hi) hk
  have hpow : Fintype.card F ^ i < Fintype.card F ^ n :=
    Nat.pow_lt_pow_right Fintype.one_lt_card hlt
  exact Nat.sub_pos_of_lt hpow

/-- Nonemptiness of `fullRankMatrices F k n` when $k \le n$ over finite $F$. -/
theorem nonempty_fullRankMatrices {F : Type*} [Field F] [Finite F] (k n : ℕ) (hk : k ≤ n) :
    Nonempty (fullRankMatrices F k n) :=
  Nat.card_pos_iff.mp (natCard_fullRankMatrices_pos (F := F) k n hk) |>.1

/-- The submatrix formed by the first $t$ columns of a $k \times n$ matrix ($t \le n$). -/
def prefixCols {K : Type*} {k t n : ℕ} (ht : t ≤ n) (A : Matrix (Fin k) (Fin n) K) :
    Matrix (Fin k) (Fin t) K :=
  A.submatrix id (Fin.castLE ht)

/-- Definitional unfolding of `prefixCols`. -/
theorem prefixCols_def {K : Type*} {k t n : ℕ} (ht : t ≤ n)
    (A : Matrix (Fin k) (Fin n) K) :
    prefixCols ht A = A.submatrix id (Fin.castLE ht) := by
  unfold prefixCols
  rfl

/-- Entrywise evaluation of `prefixCols`. -/
@[simp]
theorem prefixCols_apply {K : Type*} {k t n : ℕ} (ht : t ≤ n)
    (A : Matrix (Fin k) (Fin n) K) (i : Fin k) (j : Fin t) :
    prefixCols ht A i j = A i (Fin.castLE ht j) := by
  rw [prefixCols_def]
  rfl

private def splitColsEquiv {t n : ℕ} (ht : t ≤ n) : Fin t ⊕ Fin (n - t) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le ht))

private lemma splitColsEquiv_inl {t n : ℕ} (ht : t ≤ n) (j : Fin t) :
    splitColsEquiv ht (Sum.inl j) = Fin.castLE ht j := by
  apply Fin.ext
  simp [splitColsEquiv, finSumFinEquiv_apply_left]

/-- Block decomposition of full-rank $k \times n$ matrices whose first $t$ columns have rank $k$
into a full-rank $k \times t$ prefix and an arbitrary $k \times (n - t)$ suffix. -/
def fullRankPrefixEquiv {F : Type*} [Field F] {k t n : ℕ} (ht : t ≤ n) :
    {A : fullRankMatrices F k n // (prefixCols ht A.1).rank = k} ≃
      fullRankMatrices F k t × Matrix (Fin k) (Fin (n - t)) F where
  toFun A :=
    (⟨prefixCols ht A.1.1, A.2⟩, A.1.1.submatrix id (fun j ↦ splitColsEquiv ht (Sum.inr j)))
  invFun p :=
    let B : Matrix (Fin k) (Fin t) F := p.1.1
    let M : Matrix (Fin k) (Fin n) F :=
      (Matrix.fromCols B p.2).submatrix (Equiv.refl (Fin k)) (splitColsEquiv ht).symm
    have hli : LinearIndependent F (Matrix.fromCols B p.2).row :=
      Matrix.linearIndependent_row_fromCols_of_left
        ((rank_eq_iff_linearIndependent_row B).mp p.1.2) p.2
    have hrankM : M.rank = k := by
      dsimp [M]
      rw [show (id : Fin k → Fin k) = ⇑(Equiv.refl (Fin k)) from rfl,
        Matrix.rank_submatrix (Matrix.fromCols B p.2) (Equiv.refl (Fin k))
          (splitColsEquiv ht).symm]
      exact (rank_eq_iff_linearIndependent_row _).mpr hli
    have hpref : prefixCols ht M = B := by
      ext i j
      simp [M, ← splitColsEquiv_inl ht j]
    ⟨⟨M, hrankM⟩, by rw [hpref]; exact p.1.2⟩
  left_inv A := by
    apply Subtype.ext
    apply Subtype.ext
    ext i c
    have hsplit : splitColsEquiv ht ((splitColsEquiv ht).symm c) = c :=
      (splitColsEquiv ht).apply_symm_apply c
    cases h : (splitColsEquiv ht).symm c with
    | inl j =>
      simp only [Matrix.submatrix_apply, Equiv.refl_apply, h, Matrix.fromCols_apply_inl,
        prefixCols_apply]
      rw [← splitColsEquiv_inl ht j, ← h, hsplit]
    | inr j =>
      simp only [Matrix.submatrix_apply, Equiv.refl_apply, h, Matrix.fromCols_apply_inr]
      rw [← h, hsplit]
      rfl
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      ext i j
      simp [← splitColsEquiv_inl ht j]
    · ext i j
      simp

/-- Exact count of full-rank $k \times n$ matrices whose first $t$ columns already have rank $k$.
-/
theorem natCard_fullRankPrefix {F : Type*} [Field F] [Fintype F] (k t n : ℕ)
    (hk : k ≤ t) (ht : t ≤ n) :
    Nat.card {A : fullRankMatrices F k n // (prefixCols ht A.1).rank = k} =
      Fintype.card F ^ (k * (n - t)) *
        ∏ i ∈ Finset.range k, (Fintype.card F ^ t - Fintype.card F ^ i) := by
  rw [Nat.card_congr (fullRankPrefixEquiv (F := F) ht), Nat.card_prod,
    natCard_fullRankMatrices k t hk, Matrix.card_matrix, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin,
    mul_comm (∏ i ∈ Finset.range k, _), mul_comm (n - t) k]

/-- `Fintype.card` version of `natCard_fullRankPrefix`. -/
theorem fintypeCard_fullRankPrefix {F : Type*} [Field F] [Fintype F] (k t n : ℕ)
    (hk : k ≤ t) (ht : t ≤ n)
    [Fintype {A : fullRankMatrices F k n // (prefixCols ht A.1).rank = k}] :
    Fintype.card {A : fullRankMatrices F k n // (prefixCols ht A.1).rank = k} =
      Fintype.card F ^ (k * (n - t)) *
        ∏ i ∈ Finset.range k, (Fintype.card F ^ t - Fintype.card F ^ i) := by
  rw [← Nat.card_eq_fintype_card, natCard_fullRankPrefix k t n hk ht]

/-- Exact probability identity for the first $t$ columns of a uniform full-rank $k \times n$
matrix having rank $k$. -/
theorem fullRankPrefix_prob_eq {F : Type*} [Field F] [Fintype F] (k t n : ℕ)
    (hk : k ≤ t) (ht : t ≤ n) :
    (Nat.card {A : fullRankMatrices F k n // (prefixCols ht A.1).rank = k} : ℝ) /
        (Nat.card (fullRankMatrices F k n) : ℝ) =
      (Fintype.card F : ℝ) ^ (k * (n - t)) *
        ∏ i ∈ Finset.range k,
          ((Fintype.card F : ℝ) ^ t - (Fintype.card F : ℝ) ^ i) /
            ((Fintype.card F : ℝ) ^ n - (Fintype.card F : ℝ) ^ i) := by
  rw [natCard_fullRankPrefix k t n hk ht, natCard_fullRankMatrices k n (hk.trans ht)]
  push_cast
  rw [mul_div_assoc, ← Finset.prod_div_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hit : i < t := lt_of_lt_of_le (Finset.mem_range.mp hi) hk
  have hin : i < n := lt_of_lt_of_le hit ht
  have hqt : Fintype.card F ^ i ≤ Fintype.card F ^ t :=
    Nat.pow_le_pow_right Fintype.one_lt_card.le hit.le
  have hqn : Fintype.card F ^ i ≤ Fintype.card F ^ n :=
    Nat.pow_le_pow_right Fintype.one_lt_card.le hin.le
  rw [Nat.cast_sub hqt, Nat.cast_sub hqn]
  push_cast
  rfl

/-- Algebraic product rewrite factoring $q^{n-t}$ into each factor of the rank-$k$ prefix
probability. -/
theorem randomExact_product_rewrite {q : ℝ} (hq : 1 < q) {k t n : ℕ}
    (hkt : k ≤ t) (htn : t ≤ n) :
    q ^ (k * (n - t)) * ∏ i ∈ Finset.range k, (q ^ t - q ^ i) / (q ^ n - q ^ i) =
      ∏ i ∈ Finset.range k,
        (1 - (q ^ ((i : ℤ) - t) - q ^ ((i : ℤ) - n)) / (1 - q ^ ((i : ℤ) - n))) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  have hpow : q ^ (k * (n - t)) = ∏ _i ∈ Finset.range k, q ^ (n - t) := by
    rw [Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm]
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hik : i < k := Finset.mem_range.mp hi
  have hin : i < n := lt_of_lt_of_le (lt_of_lt_of_le hik hkt) htn
  have hqn_sub : q ^ n - q ^ i ≠ 0 := by
    have hlt : q ^ i < q ^ n := pow_lt_pow_right₀ hq hin
    linarith
  have hqz_lt : q ^ ((i : ℤ) - n) < 1 := by
    have hneg : (i : ℤ) - n < 0 := by omega
    exact zpow_lt_one_of_neg₀ hq hneg
  have hqz_sub : 1 - q ^ ((i : ℤ) - n) ≠ 0 := by linarith
  have hqn0 : q ^ n ≠ 0 := pow_ne_zero n hq0
  have hnt_eq : q ^ (n - t) * q ^ t = q ^ n := by
    rw [← pow_add, Nat.sub_add_cancel htn]
  have hz1 : q ^ ((i : ℤ) - t) = q ^ (n - t) * q ^ i / q ^ n := by
    rw [← zpow_natCast q (n - t), ← zpow_natCast q i, ← zpow_natCast q n,
      Nat.cast_sub htn, ← zpow_add₀ hq0, ← zpow_sub₀ hq0]
    congr 1
    ring
  have hz2 : q ^ ((i : ℤ) - n) = q ^ i / q ^ n := by
    rw [← zpow_natCast q i, ← zpow_natCast q n, zpow_sub₀ hq0]
  rw [hz1, hz2]
  field_simp [hqn0, hqn_sub]
  rw [mul_sub, hnt_eq]
  ring

/-- Bounds showing each term in the product rewrite lies in $[0, 1]$. -/
theorem randomExact_factor_mem_Icc {q : ℝ} (hq : 1 < q) {i k t n : ℕ}
    (hi : i < k) (hkt : k ≤ t) (htn : t ≤ n) :
    0 ≤ (q ^ ((i : ℤ) - t) - q ^ ((i : ℤ) - n)) / (1 - q ^ ((i : ℤ) - n)) ∧
      (q ^ ((i : ℤ) - t) - q ^ ((i : ℤ) - n)) / (1 - q ^ ((i : ℤ) - n)) ≤ 1 := by
  have hit : i < t := lt_of_lt_of_le hi hkt
  have hin : i < n := lt_of_lt_of_le hit htn
  have hden : 0 < 1 - q ^ ((i : ℤ) - n) := by
    have : q ^ ((i : ℤ) - n) < 1 := zpow_lt_one_of_neg₀ hq (by omega)
    linarith
  have hle_pow : q ^ ((i : ℤ) - n) ≤ q ^ ((i : ℤ) - t) :=
    zpow_le_zpow_right₀ hq.le (by omega)
  have hle_one : q ^ ((i : ℤ) - t) ≤ 1 :=
    (zpow_lt_one_of_neg₀ hq (by omega)).le
  constructor
  · exact div_nonneg (sub_nonneg.mpr hle_pow) hden.le
  · rw [div_le_one hden]
    linarith

/-- Subtractive Weierstrass product inequality on a `Finset`: if $0 \le a_i \le 1$ on $s$, then
$1 - \prod_{i \in s} (1 - a_i) \le \sum_{i \in s} a_i$. -/
theorem one_sub_prod_one_sub_le_sum {ι R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedRing R] {s : Finset ι} {a : ι → R}
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∏ i ∈ s, (1 - a i) ≤ ∑ i ∈ s, a i :=
  sub_le_comm.mp (Finset.one_sub_sum_le_prod_one_sub ha0 ha1)

end FullRankMatrices

section AuxSm

/-- The auxiliary sequence $S_m(q) = \sum_{j=1}^m \frac{m}{j} q^{j - m}$. -/
def auxSm (q : ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 m, ((m : ℝ) / (j : ℝ)) * q ^ ((j : ℤ) - (m : ℤ))

/-- Definitional unfolding of `auxSm`. -/
theorem auxSm_def (q : ℝ) (m : ℕ) :
    auxSm q m = ∑ j ∈ Finset.Icc 1 m, ((m : ℝ) / (j : ℝ)) * q ^ ((j : ℤ) - (m : ℤ)) := by
  unfold auxSm
  rfl

@[simp]
theorem auxSm_zero (q : ℝ) : auxSm q 0 = 0 := by
  rw [auxSm_def]
  simp

@[simp]
theorem auxSm_one (q : ℝ) : auxSm q 1 = 1 := by
  rw [auxSm_def]
  simp

/-- Nonnegativity of `auxSm q m` for $q \ge 0$. -/
theorem auxSm_nonneg {q : ℝ} (hq : 0 ≤ q) (m : ℕ) : 0 ≤ auxSm q m := by
  rw [auxSm_def]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg j)) (zpow_nonneg hq _)

/-- Recurrence $S_{m+1}(q) = 1 + \frac{m+1}{q m} S_m(q)$ for $m \ge 1$ and $q \ne 0$. -/
theorem auxSm_succ {q : ℝ} (hq : q ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    auxSm q (m + 1) = 1 + ((m + 1 : ℝ) / (q * m)) * auxSm q m := by
  rw [auxSm_def, auxSm_def]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm1_pos : (0 : ℝ) < m + 1 := by positivity
  have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : m + 1 ∉ Finset.Icc 1 m := by
    simp only [Finset.mem_Icc, not_and, not_le]
    intro _
    omega
  rw [hIcc, Finset.sum_insert hnotmem]
  have htop : (((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
      q ^ (((m + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ)) = 1 := by
    push_cast
    rw [div_self hm1_pos.ne', sub_self, zpow_zero, mul_one]
  rw [htop, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
  have hz : q ^ ((j : ℤ) - ((m : ℤ) + 1)) = q⁻¹ * q ^ ((j : ℤ) - (m : ℤ)) := by
    rw [show (j : ℤ) - ((m : ℤ) + 1) = (-1 : ℤ) + ((j : ℤ) - m) by ring,
      zpow_add₀ hq, zpow_neg_one]
  push_cast
  rw [hz]
  field_simp [hq, hm_pos.ne', hj_pos.ne']

/-- Reindexing and coefficient comparison $S_m(q) \le \sum_{r=0}^{m-1} (r + 1) q^{-r}$ for
$q > 0$. -/
theorem auxSm_le_sum_range {q : ℝ} (hq : 0 < q) (m : ℕ) :
    auxSm q m ≤ ∑ r ∈ Finset.range m, ((r + 1 : ℝ) * q⁻¹ ^ r) := by
  rw [auxSm_def]
  have hbij : ∑ j ∈ Finset.Icc 1 m, ((m : ℝ) / (j : ℝ)) * q ^ ((j : ℤ) - (m : ℤ)) =
      ∑ r ∈ Finset.range m, ((m : ℝ) / ((m - r : ℕ) : ℝ)) * q⁻¹ ^ r := by
    refine Finset.sum_bij (fun j _ ↦ m - j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      exact Finset.mem_range.mpr (by omega)
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_Icc] at hj₁ hj₂
      omega
    · intro r hr
      have hrm : r < m := Finset.mem_range.mp hr
      refine ⟨m - r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      have hsub : m - (m - j) = j := by omega
      have hz : q ^ ((j : ℤ) - (m : ℤ)) = q⁻¹ ^ (m - j) := by
        rw [show (j : ℤ) - (m : ℤ) = -((m - j : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
          inv_pow]
      rw [hsub, hz]
  rw [hbij]
  refine Finset.sum_le_sum fun r hr ↦ ?_
  have hrm : r < m := Finset.mem_range.mp hr
  have hmr_pos : (0 : ℝ) < ((m - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (inv_nonneg.mpr hq.le) r)
  rw [div_le_iff₀ hmr_pos]
  have hcast : ((m - r : ℕ) : ℝ) = (m : ℝ) - r := by
    rw [Nat.cast_sub hrm.le]
  rw [hcast]
  have hprod : 0 ≤ (r : ℝ) * ((m : ℝ) - r - 1) :=
    mul_nonneg (Nat.cast_nonneg r) (by exact_mod_cast (by omega : 0 ≤ (m : ℤ) - r - 1))
  linarith

/-- Uniform upper bound $S_m(q) \le \left(\frac{q}{q - 1}\right)^2$ for $q > 1$. -/
theorem auxSm_le_sq {q : ℝ} (hq : 1 < q) (m : ℕ) :
    auxSm q m ≤ (q / (q - 1)) ^ 2 := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hqsub : q - 1 ≠ 0 := sub_ne_zero.mpr hq.ne'
  have hnorm : ‖q⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hq0.le)]
    exact inv_lt_one_of_one_lt₀ hq
  have hsum : HasSum (fun r : ℕ ↦ ((r + 1 : ℝ) * q⁻¹ ^ r)) ((q / (q - 1)) ^ 2) := by
    have h0 := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1 hnorm
    have heq : (fun r : ℕ ↦ ((r + 1).choose 1 : ℝ) * q⁻¹ ^ r) =
        fun r : ℕ ↦ ((r + 1 : ℝ) * q⁻¹ ^ r) := by
      ext r
      simp [Nat.choose_one_right]
    have hval : 1 / (1 - q⁻¹) ^ 2 = (q / (q - 1)) ^ 2 := by
      field_simp [hq0.ne', hqsub]
    rwa [heq, hval] at h0
  refine (auxSm_le_sum_range hq0 m).trans ?_
  have hle := hsum.summable.sum_le_tsum (Finset.range m) fun r _ ↦
    mul_nonneg (by positivity) (pow_nonneg (inv_nonneg.mpr hq0.le) r)
  exact hle.trans_eq hsum.tsum_eq

/-- Asymptotic limit $\lim_{m \to \infty} S_m(q) = \frac{q}{q - 1}$ for $q > 1$. -/
theorem tendsto_auxSm {q : ℝ} (hq : 1 < q) :
    Filter.Tendsto (auxSm q) Filter.atTop (nhds (q / (q - 1))) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hqsub : q - 1 ≠ 0 := sub_ne_zero.mpr hq.ne'
  set L : ℝ := q / (q - 1)
  set B : ℝ := L ^ 2
  have hL : 1 + q⁻¹ * L = L := by
    dsimp [L]
    field_simp [hq0.ne', hqsub]
    ring
  have hrec : ∀ m : ℕ, 1 ≤ m →
      |auxSm q (m + 1) - L| ≤ q⁻¹ * |auxSm q m - L| + B / (q * m) := by
    intro m hm
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hstep : auxSm q (m + 1) - L =
        q⁻¹ * (auxSm q m - L) + (1 / (q * m)) * auxSm q m := by
      rw [auxSm_succ hq0.ne' hm]
      have hdiff : ((m + 1 : ℝ) / (q * m)) = q⁻¹ + 1 / (q * m) := by
        field_simp [hq0.ne', hm0]
      rw [hdiff]
      linarith [hL]
    rw [hstep]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hq0.le), abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (1 / (q * m) : ℝ)),
      abs_of_nonneg (auxSm_nonneg hq0.le m)]
    calc q⁻¹ * |auxSm q m - L| + 1 / (q * m) * auxSm q m
      _ ≤ q⁻¹ * |auxSm q m - L| + 1 / (q * m) * B := by gcongr; exact auxSm_le_sq hq m
      _ = q⁻¹ * |auxSm q m - L| + B / (q * m) := by ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hqinv_pos : 0 < q⁻¹ := inv_pos.mpr hq0
  have hqinv_lt : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have h1q_pos : 0 < 1 - q⁻¹ := sub_pos.mpr hqinv_lt
  have htail_lim : Filter.Tendsto (fun m : ℕ ↦ B / (q * (m : ℝ))) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop hq0)
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htail_lim) (ε * (1 - q⁻¹) / 2) (by positivity)
  set N : ℕ := max N₀ 1
  have hN_bound : ∀ k : ℕ, |auxSm q (N + k) - L| ≤ q⁻¹ ^ k * |auxSm q N - L| + ε / 2 := by
    intro k
    induction k with
    | zero =>
      simp only [add_zero, pow_zero, one_mul, le_add_iff_nonneg_right]
      exact (half_pos hε).le
    | succ k ih =>
      have hNk1 : 1 ≤ N + k := le_trans (le_max_right N₀ 1) (Nat.le_add_right N k)
      have hNk0 : N₀ ≤ N + k := le_trans (le_max_left N₀ 1) (Nat.le_add_right N k)
      have htail : B / (q * ((N + k : ℕ) : ℝ)) ≤ ε * (1 - q⁻¹) / 2 := by
        have hdist := (hN₀ (N + k) hNk0).le
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
        exact hdist
      have hstep := hrec (N + k) hNk1
      rw [← add_assoc]
      calc |auxSm q (N + k + 1) - L|
        _ ≤ q⁻¹ * |auxSm q (N + k) - L| + B / (q * ((N + k : ℕ) : ℝ)) := hstep
        _ ≤ q⁻¹ * (q⁻¹ ^ k * |auxSm q N - L| + ε / 2) + ε * (1 - q⁻¹) / 2 :=
            add_le_add (mul_le_mul_of_nonneg_left ih hqinv_pos.le) htail
        _ = q⁻¹ ^ (k + 1) * |auxSm q N - L| + ε / 2 := by
            rw [pow_succ']
            ring
  have hpow_lim : Filter.Tendsto (fun k : ℕ ↦ q⁻¹ ^ k * |auxSm q N - L|) Filter.atTop (nhds 0) :=
    by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hqinv_pos.le hqinv_lt).mul_const _
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hpow_lim) (ε / 2) (half_pos hε)
  refine ⟨N + K, fun m hm ↦ ?_⟩
  have hmN : N ≤ m := le_trans (Nat.le_add_right N K) hm
  have hmK : K ≤ m - N := Nat.le_sub_of_add_le' hm
  have h1 : q⁻¹ ^ (m - N) * |auxSm q N - L| < ε / 2 := by
    have hdist := hK (m - N) hmK
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hqinv_pos.le _)
      (abs_nonneg _))] at hdist
  have h2 := hN_bound (m - N)
  rw [Nat.add_sub_of_le hmN] at h2
  rw [Real.dist_eq]
  linarith

end AuxSm

section HarmonicAsymptotics

private lemma sum_Ico_sub (g : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ m ∈ Finset.Ico a b, (g (m + 1) - g m) = g b - g a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]
    ring

private lemma inv_hasDerivAt {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(x ^ 2)⁻¹) x :=
  hasDerivAt_inv hx

private lemma neg_inv_sq_hasDerivAt {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ -(t ^ 2)⁻¹) (2 * (x ^ 3)⁻¹) x := by
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x)
  have hinv := (hsq.inv (pow_ne_zero 2 hx)).neg
  convert hinv using 1
  field_simp [hx]

private lemma unit_harmonic_euler_maclaurin {m : ℕ} (hm : 1 ≤ m) :
    |((m + 1 : ℝ)⁻¹ - ((m + 1 : ℝ)⁻¹ - (m : ℝ)⁻¹) / 2) -
        (Real.log (m + 1) - Real.log m) -
        ((-(m + 1 : ℝ) ^ 2)⁻¹ - (-(m : ℝ) ^ 2)⁻¹) / 12| ≤
      (1 / (m : ℝ) ^ 2 - 1 / ((m + 1 : ℕ) : ℝ) ^ 2) / 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hIcc_pos : ∀ x ∈ Icc ((m : ℤ) : ℝ) (((m + 1 : ℤ) : ℝ)), 0 < x := fun x hx ↦ by
    have : ((m : ℤ) : ℝ) ≤ x := hx.1
    exact lt_of_lt_of_le (by exact_mod_cast hm_pos) this
  have hEM := Asymptotics.abs_trapezoidal_sub_integral_sub_deriv_le_of_hasDerivAt
    (f := fun t : ℝ ↦ t⁻¹) (f' := fun t : ℝ ↦ -(t ^ 2)⁻¹) (f'' := fun t : ℝ ↦ 2 * (t ^ 3)⁻¹)
    (a := (m : ℤ)) (b := ((m + 1 : ℤ))) (M₂ := 2 / (m : ℝ) ^ 3)
    (by omega)
    (fun x hx ↦ inv_hasDerivAt (hIcc_pos x hx).ne')
    (fun x hx ↦ neg_inv_sq_hasDerivAt (hIcc_pos x hx).ne')
    (by
      refine ContinuousOn.mul continuousOn_const (ContinuousOn.inv₀ (continuousOn_pow 3) ?_)
      intro x hx
      exact pow_ne_zero 3 (hIcc_pos x hx).ne')
    (fun x hx ↦ by
      have hx_ge : (m : ℝ) ≤ x := by simpa using hx.1
      have hx_pos : 0 < x := lt_of_lt_of_le hm_pos hx_ge
      rw [abs_of_nonneg (by positivity), ← div_eq_mul_inv]
      gcongr)
  have hIoc : Finset.Ioc (m : ℤ) (m + 1 : ℤ) = {(m : ℤ) + 1} := by
    ext k
    simp only [Finset.mem_Ioc, Finset.mem_singleton]
    omega
  have hint : ∫ x in ((m : ℤ) : ℝ)..((m + 1 : ℤ) : ℝ), x⁻¹ =
      Real.log (m + 1) - Real.log m := by
    push_cast
    rw [integral_inv_of_pos hm_pos hm1_pos, Real.log_div hm1_pos.ne' hm_pos.ne']
  rw [hIoc, Finset.sum_singleton, hint] at hEM
  have hstep : (((m + 1 : ℤ) : ℝ) - ((m : ℤ) : ℝ)) / 12 * (2 / (m : ℝ) ^ 3) ≤
      (1 / (m : ℝ) ^ 2 - 1 / ((m + 1 : ℕ) : ℝ) ^ 2) / 2 := by
    push_cast
    rw [show ((m : ℝ) + 1 - m) / 12 * (2 / (m : ℝ) ^ 3) = 1 / (6 * (m : ℝ) ^ 3) by ring]
    have hdiff : (1 / (m : ℝ) ^ 2 - 1 / ((m : ℝ) + 1) ^ 2) / 2 - 1 / (6 * (m : ℝ) ^ 3) =
        (5 * (m : ℝ) ^ 2 + m - 1) / (6 * (m : ℝ) ^ 3 * ((m : ℝ) + 1) ^ 2) := by
      field_simp [hm_pos.ne', hm1_pos.ne']
      ring
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    have hnum : 0 ≤ 5 * (m : ℝ) ^ 2 + m - 1 := by nlinarith
    have hpos : 0 ≤ (5 * (m : ℝ) ^ 2 + m - 1) / (6 * (m : ℝ) ^ 3 * ((m : ℝ) + 1) ^ 2) :=
      div_nonneg hnum (by positivity)
    linarith
  have hEM' : |((m + 1 : ℝ)⁻¹ - ((m + 1 : ℝ)⁻¹ - (m : ℝ)⁻¹) / 2) -
      (Real.log (m + 1) - Real.log m) -
      ((-(m + 1 : ℝ) ^ 2)⁻¹ - (-(m : ℝ) ^ 2)⁻¹) / 12| ≤
      (((m + 1 : ℤ) : ℝ) - ((m : ℤ) : ℝ)) / 12 * (2 / (m : ℝ) ^ 3) := by
    simpa [Int.cast_add, Int.cast_natCast, Int.cast_one] using hEM
  exact hEM'.trans hstep

/-- Second-order Euler–Maclaurin estimate for $H_b - H_a$: for integers $1 \le a \le b$,
$\left|H_b - H_a - \log(b/a) - \frac{1/b - 1/a}{2}\right| \le \frac{7}{12 a^2}$. -/
theorem abs_harmonic_sub_log_sub_trapezoidal_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    |(harmonic b : ℝ) - (harmonic a : ℝ) - Real.log ((b : ℝ) / (a : ℝ)) -
        ((1 / (b : ℝ) - 1 / (a : ℝ)) / 2)| ≤ 7 / (12 * (a : ℝ) ^ 2) := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (lt_of_lt_of_le ha hab)
  let E : ℕ → ℝ := fun m ↦
    ((m + 1 : ℝ)⁻¹ - ((m + 1 : ℝ)⁻¹ - (m : ℝ)⁻¹) / 2) -
      (Real.log (m + 1) - Real.log m) -
      ((-(m + 1 : ℝ) ^ 2)⁻¹ - (-(m : ℝ) ^ 2)⁻¹) / 12
  let G : ℕ → ℝ := fun m ↦
    (harmonic m : ℝ) - (m : ℝ)⁻¹ / 2 - Real.log m - (-(m : ℝ) ^ 2)⁻¹ / 12
  have hE_sum : ∑ m ∈ Finset.Ico a b, E m =
      ((harmonic b : ℝ) - (harmonic a : ℝ) - Real.log ((b : ℝ) / (a : ℝ)) -
        ((1 / (b : ℝ) - 1 / (a : ℝ)) / 2)) -
        ((-(b : ℝ) ^ 2)⁻¹ - (-(a : ℝ) ^ 2)⁻¹) / 12 := by
    have htele : ∑ m ∈ Finset.Ico a b, E m = G b - G a := by
      refine (Finset.sum_congr rfl fun m _ ↦ ?_).trans (sum_Ico_sub G hab)
      simp only [E, G, harmonic_succ]
      push_cast
      ring
    rw [htele, Real.log_div hb_pos.ne' ha_pos.ne']
    simp only [G, one_div]
    ring
  have hrem_bound : |∑ m ∈ Finset.Ico a b, E m| ≤ 1 / (2 * (a : ℝ) ^ 2) := by
    calc |∑ m ∈ Finset.Ico a b, E m|
      _ ≤ ∑ m ∈ Finset.Ico a b, |E m| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.Ico a b, ((1 / (m : ℝ) ^ 2 - 1 / ((m + 1 : ℕ) : ℝ) ^ 2) / 2) :=
          Finset.sum_le_sum fun m hm ↦
            unit_harmonic_euler_maclaurin (le_trans ha (Finset.mem_Ico.mp hm).1)
      _ = (1 / (a : ℝ) ^ 2 - 1 / (b : ℝ) ^ 2) / 2 := by
          have h := sum_Ico_sub (fun m : ℕ ↦ -1 / (2 * (m : ℝ) ^ 2)) hab
          refine (Finset.sum_congr rfl fun m hm ↦ ?_).trans (h.trans (by ring))
          have hm_pos : (0 : ℝ) < m :=
            Nat.cast_pos.mpr (lt_of_lt_of_le ha (Finset.mem_Ico.mp hm).1)
          push_cast; field_simp [hm_pos.ne']; ring
      _ ≤ 1 / (2 * (a : ℝ) ^ 2) := by
          calc (1 / (a : ℝ) ^ 2 - 1 / (b : ℝ) ^ 2) / 2
            _ ≤ (1 / (a : ℝ) ^ 2 - 0) / 2 := by gcongr; positivity
            _ = 1 / (2 * (a : ℝ) ^ 2) := by ring
  have hderiv_bound : |((-(b : ℝ) ^ 2)⁻¹ - (-(a : ℝ) ^ 2)⁻¹) / 12| ≤ 1 / (12 * (a : ℝ) ^ 2) := by
    rw [show (-(b : ℝ) ^ 2)⁻¹ - (-(a : ℝ) ^ 2)⁻¹ = ((a : ℝ) ^ 2)⁻¹ - ((b : ℝ) ^ 2)⁻¹ by
      rw [inv_neg, inv_neg]; ring]
    have hle : ((b : ℝ) ^ 2)⁻¹ ≤ ((a : ℝ) ^ 2)⁻¹ := by gcongr
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hle) (by norm_num))]
    have : 0 ≤ ((b : ℝ) ^ 2)⁻¹ := by positivity
    calc (((a : ℝ) ^ 2)⁻¹ - ((b : ℝ) ^ 2)⁻¹) / 12 ≤ ((a : ℝ) ^ 2)⁻¹ / 12 := by linarith
      _ = 1 / (12 * (a : ℝ) ^ 2) := by ring
  have hsplit : (harmonic b : ℝ) - (harmonic a : ℝ) - Real.log ((b : ℝ) / (a : ℝ)) -
      ((1 / (b : ℝ) - 1 / (a : ℝ)) / 2) =
      (∑ m ∈ Finset.Ico a b, E m) + (((-(b : ℝ) ^ 2)⁻¹ - (-(a : ℝ) ^ 2)⁻¹) / 12) := by
    linarith [hE_sum]
  calc |(harmonic b : ℝ) - (harmonic a : ℝ) - Real.log ((b : ℝ) / (a : ℝ)) -
        ((1 / (b : ℝ) - 1 / (a : ℝ)) / 2)|
    _ ≤ |∑ m ∈ Finset.Ico a b, E m| + |((-(b : ℝ) ^ 2)⁻¹ - (-(a : ℝ) ^ 2)⁻¹) / 12| := by
        rw [hsplit]; exact abs_add_le _ _
    _ ≤ 1 / (2 * (a : ℝ) ^ 2) + 1 / (12 * (a : ℝ) ^ 2) := add_le_add hrem_bound hderiv_bound
    _ = 7 / (12 * (a : ℝ) ^ 2) := by ring

/-- Constant-rate asymptotic expansion of $n (H_n - H_{n-k}) - n \log\frac{1}{1-R}$:
when $R \in (0, 1)$, $n_i \to \infty$, and $k_i / n_i = R$ eventually, the difference converges
to $-\frac{R}{2 (1 - R)}$. -/
theorem tendsto_constRate_harmonic_sub_log {R : ℝ} (hR : R ∈ Set.Ioo (0 : ℝ) 1)
    {k n : ℕ → ℕ} (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hk : ∀ᶠ i in Filter.atTop, (k i : ℝ) / (n i : ℝ) = R) :
    Filter.Tendsto
      (fun i ↦ (n i : ℝ) * ((harmonic (n i) : ℝ) - (harmonic (n i - k i) : ℝ)) -
        (n i : ℝ) * Real.log (1 / (1 - R)))
      Filter.atTop (nhds (-R / (2 * (1 - R)))) := by
  have h1R_pos : 0 < 1 - R := sub_pos.mpr hR.2
  have hn_pos_ev : ∀ᶠ i in Filter.atTop, 1 ≤ n i :=
    (Filter.tendsto_atTop.mp hn 1).mono fun _ h ↦ h
  have hn_large : ∀ᶠ i in Filter.atTop, (1 / (1 - R) : ℝ) ≤ (n i : ℝ) :=
    Filter.tendsto_atTop.mp (tendsto_natCast_atTop_atTop.comp hn) (1 / (1 - R))
  have hbound_ev : ∀ᶠ i in Filter.atTop,
      |(n i : ℝ) * ((harmonic (n i) : ℝ) - (harmonic (n i - k i) : ℝ)) -
          (n i : ℝ) * Real.log (1 / (1 - R)) - (-R / (2 * (1 - R)))| ≤
        (7 / (12 * (1 - R) ^ 2)) / (n i : ℝ) := by
    filter_upwards [hn_pos_ev, hk, hn_large] with i hni hki hnilarge
    have hni_pos : (0 : ℝ) < n i := Nat.cast_pos.mpr hni
    have hkr : (k i : ℝ) = R * (n i : ℝ) := (div_eq_iff hni_pos.ne').mp hki
    have hki_lt : k i < n i := by exact_mod_cast (by nlinarith [hR.2, hni_pos] : (k i : ℝ) < n i)
    have ha_eq : ((n i - k i : ℕ) : ℝ) = (1 - R) * (n i : ℝ) := by
      rw [Nat.cast_sub hki_lt.le, hkr]; ring
    have ha1 : 1 ≤ n i - k i := by
      have h1 : 1 ≤ (1 - R) * (n i : ℝ) := by
        calc (1 : ℝ) = (1 - R) * (1 / (1 - R)) := by field_simp [h1R_pos.ne']
          _ ≤ (1 - R) * (n i : ℝ) := mul_le_mul_of_nonneg_left hnilarge h1R_pos.le
      exact_mod_cast (ha_eq.symm ▸ h1)
    have hdiv_eq : (n i : ℝ) / ((n i - k i : ℕ) : ℝ) = 1 / (1 - R) := by
      rw [ha_eq]; field_simp [hni_pos.ne', h1R_pos.ne']
    have htrap_eq : (n i : ℝ) * ((1 / (n i : ℝ) - 1 / ((n i - k i : ℕ) : ℝ)) / 2) =
        -R / (2 * (1 - R)) := by
      rw [ha_eq]; field_simp [hni_pos.ne', h1R_pos.ne']; ring
    have hEM := abs_harmonic_sub_log_sub_trapezoidal_le ha1 (Nat.sub_le _ _)
    rw [hdiv_eq] at hEM
    have hmul := mul_le_mul_of_nonneg_left hEM hni_pos.le
    calc |(n i : ℝ) * ((harmonic (n i) : ℝ) - (harmonic (n i - k i) : ℝ)) -
          (n i : ℝ) * Real.log (1 / (1 - R)) - (-R / (2 * (1 - R)))|
      _ = |(n i : ℝ) * ((harmonic (n i) : ℝ) - (harmonic (n i - k i) : ℝ) -
            Real.log (1 / (1 - R)) - ((1 / (n i : ℝ) - 1 / ((n i - k i : ℕ) : ℝ)) / 2))| := by
          congr 1; linarith [htrap_eq]
      _ = (n i : ℝ) * |(harmonic (n i) : ℝ) - (harmonic (n i - k i) : ℝ) -
            Real.log (1 / (1 - R)) - ((1 / (n i : ℝ) - 1 / ((n i - k i : ℕ) : ℝ)) / 2)| := by
          rw [abs_mul, abs_of_nonneg hni_pos.le]
      _ ≤ (n i : ℝ) * (7 / (12 * ((n i - k i : ℕ) : ℝ) ^ 2)) := hmul
      _ = (7 / (12 * (1 - R) ^ 2)) / (n i : ℝ) := by
          rw [ha_eq]; field_simp [hni_pos.ne', h1R_pos.ne']
  have hzero : Filter.Tendsto (fun i ↦ (7 / (12 * (1 - R) ^ 2)) / (n i : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero_norm' ?_ hzero)
  filter_upwards [hbound_ev] with i hi
  simpa [Real.norm_eq_abs] using hi

end HarmonicAsymptotics

end Papers.arxiv_2610_07370
