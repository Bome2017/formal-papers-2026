module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natham Aguirre, "Asymptotic values of solutions to a periodic linear difference equation modeling
discrimination training", arXiv:2601.07113 (v1), https://arxiv.org/abs/2601.07113. Original paper
copyright (c) 2026 Natham Aguirre, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2601_07113/README.md. -/

public import Papers.arxiv_2601_07113.AutonomousReduction

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.LinearCombination

/-!
# Monodromy and Block-Forcing Identities in Terms of Training Matrices

This module formalizes Section 3 of Natham Aguirre (arXiv:2601.07113v1), expressing the monodromy
matrix `M = ∏_{i=1}^n (I - A(T_i))^{L_i}` and autonomous block forcing vector `b` in terms of the
training matrix `Σ`, the effective training matrix `L`, and the training vector `F`.

## Main declarations

* `one_sub_coeff_block_pow_apply`: closed-form entrywise formula for `(I - A(T_i))^{L_i}`.
* `monodromyMatrix_apply`: recursive entrywise characterization of `M` across `j < i`, `j = i`,
  and `i < j`.
* `effectiveTrainingMatrix_mul_one_sub_monodromyMatrix`: row-reduction identity `L (I - M) = Σ`.
* `isUnit_effectiveTrainingMatrix`: invertibility of the lower-triangular effective training
  matrix `L`.
* `one_sub_monodromyMatrix_eq`: monodromy factorization `I - M = L⁻¹ Σ`.
* `isUnit_one_sub_monodromyMatrix_iff`: equivalence `IsUnit (I - M) ↔ IsUnit Σ`.
* `effectiveTrainingMatrix_mul_monodromySuffix_block`: block-diagonal structural invariant for
  `L ∏_{s=k}^n (I - A(T_s))^{L_s}`.
* `effectiveTrainingMatrix_mulVec_blockForcingVector`, `blockForcingVector_eq`: forcing identities
  `L b = F` and `b = L⁻¹ F`.

## Source correspondence

* `AV_arxiv.tex`, Section 3.1 (`\label{training}`, lines 266–348): entrywise formula for
  `(I - A_j)^{L_j}`, recursive entry formulas for `M`, row reduction `L (I - M) = Σ`, Theorem 3
  (`I - M = L⁻¹ Σ`), and Corollary 4 (`I - M` is invertible iff `Σ` is invertible).
* `AV_arxiv.tex`, Section 3.2 (`\label{training}`, lines 362–419): inductive block-diagonal
  structure of `L ∏_{s=k}^n (I - A_s)^{L_s}`, Theorem 5 (`L b = F`), and `b = L⁻¹ F`.
-/

@[expose] public section

namespace Papers.arxiv_2601_07113

open scoped Matrix

section SingleBlockPower

private lemma one_sub_coeff_block_pow_nat_apply {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] (j : Fin n) (k : ℕ) (r c : Fin n) :
    ((1 - A (T j.succ)) ^ k) r c =
      if r = j then
        if c = j then (1 - trainingMatrix T A j j) ^ k
        else -trainingMatrix T A j c * ∑ s ∈ Finset.range k, (1 - trainingMatrix T A j j) ^ s
      else if r = c then 1 else 0 := by
  induction k generalizing r c with
  | zero =>
    by_cases hrj : r = j
    · by_cases hcj : c = j
      · simp [hrj, hcj]
      · simp [hrj, hcj, Ne.symm hcj]
    · simp [Matrix.one_apply, hrj]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    have hrow : ∀ x : Fin n,
        (1 - A (T j.succ)) x c =
          (if x = c then 1 else 0) - if x = j then trainingMatrix T A j c else 0 := by
      intro x
      rw [Matrix.sub_apply, Matrix.one_apply, coeff_block_apply (T := T) (A := A) (F := F) j x c]
    by_cases hrj : r = j
    · subst hrj
      by_cases hcr : c = r
      · subst hcr
        rw [Finset.sum_eq_single c]
        · rw [ih c c, hrow c]
          simp only [↓reduceIte, pow_succ]
        · intro x _ hxc
          rw [ih c x, hrow x]
          simp [hxc]
        · intro hc
          exact absurd (Finset.mem_univ c) hc
      · have hrc : r ≠ c := Ne.symm hcr
        have hterm : ∀ x : Fin n,
            ((1 - A (T r.succ)) ^ k) r x * (1 - A (T r.succ)) x c =
              (if x = r then -(1 - trainingMatrix T A r r) ^ k * trainingMatrix T A r c else 0) +
              (if x = c then
                -trainingMatrix T A r c * ∑ s ∈ Finset.range k, (1 - trainingMatrix T A r r) ^ s
              else 0) := by
          intro x
          by_cases hxr : x = r
          · subst hxr
            rw [ih x x, hrow x]
            simp only [↓reduceIte, hrc, zero_sub, mul_neg]
            ring
          · by_cases hxc : x = c
            · subst hxc
              rw [ih r x, hrow x]
              simp only [↓reduceIte, hxr, sub_zero, mul_one, zero_add]
            · rw [ih r x, hrow x]
              simp [hxr, hxc]
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte, hcr, Finset.sum_range_succ]
        ring
    · rw [Finset.sum_eq_single r]
      · rw [ih r r, hrow r]
        simp only [hrj, ↓reduceIte, sub_zero, one_mul]
      · intro x _ hxr
        rw [ih r x]
        simp [hrj, hxr.symm]
      · intro hr
        exact absurd (Finset.mem_univ r) hr

/-- Closed-form entrywise formula for `(I - A(T_j))^{L_j}`: rows `r ≠ j` agree with the identity
matrix, entry `(j, j)` is `γ_j = (1 - a_{j,j})^{L_j}`, and entry `(j, c)` (`c ≠ j`) is
`-a_{j,c} r_j`. -/
theorem one_sub_coeff_block_pow_apply {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] (j r c : Fin n) :
    ((1 - A (T j.succ)) ^ blockLength T j) r c =
      if r = j then
        if c = j then blockDecay T A j
        else -trainingMatrix T A j c * blockGeomSum T A j
      else if r = c then 1 else 0 := by
  rw [one_sub_coeff_block_pow_nat_apply (T := T) (A := A) (F := F) j (blockLength T j) r c,
    blockDecay_def, blockGeomSum_eq_sum_range (T := T) (A := A) (F := F) j]

end SingleBlockPower

section MonodromyEntries

private def monodromyPrefix {n : ℕ} (T : Fin (n + 1) → ℕ) (A : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 1
  | k + 1 =>
    if hk : k < n then
      (1 - A (T (⟨k, hk⟩ : Fin n).succ)) ^ blockLength T ⟨k, hk⟩ * monodromyPrefix T A k
    else
      monodromyPrefix T A k

private lemma monodromyPrefix_zero {n : ℕ} (T : Fin (n + 1) → ℕ)
    (A : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    monodromyPrefix T A 0 = 1 := rfl

private lemma monodromyPrefix_succ_of_lt {n : ℕ} (T : Fin (n + 1) → ℕ)
    (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    monodromyPrefix T A (i.val + 1) =
      (1 - A (T i.succ)) ^ blockLength T i * monodromyPrefix T A i.val := by
  simp [monodromyPrefix, i.isLt]

private lemma monodromyMatrix_eq_suffix_mul_prefix {n : ℕ} (T : Fin (n + 1) → ℕ)
    (A : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    ∀ k : ℕ, k ≤ n → monodromyMatrix T A = monodromySuffix T A k * monodromyPrefix T A k
  | 0, _ => by rw [monodromyMatrix_def, monodromyPrefix_zero, Matrix.mul_one]
  | k + 1, hk => by
    have hk_lt : k < n := Nat.lt_of_succ_le hk
    let i : Fin n := ⟨k, hk_lt⟩
    rw [monodromyMatrix_eq_suffix_mul_prefix T A k (Nat.le_of_succ_le hk),
      monodromySuffix_step T A i, monodromyPrefix_succ_of_lt T A i, Matrix.mul_assoc]

private lemma monodromyPrefix_apply_of_le {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] (k : ℕ) (hk : k ≤ n) (r c : Fin n) (hkr : k ≤ r.val) :
    monodromyPrefix T A k r c = if r = c then 1 else 0 := by
  induction k generalizing r c with
  | zero => simp [monodromyPrefix_zero, Matrix.one_apply]
  | succ k ih =>
    have hk_lt : k < n := Nat.lt_of_succ_le hk
    let i : Fin n := ⟨k, hk_lt⟩
    have hri : r ≠ i := fun h ↦ by
      have hv : r.val = k := congr_arg Fin.val h
      omega
    rw [monodromyPrefix_succ_of_lt T A i, Matrix.mul_apply, Finset.sum_eq_single r]
    · rw [one_sub_coeff_block_pow_apply (T := T) (A := A) (F := F) i r r,
        ih (Nat.le_of_succ_le hk) r c (by omega)]
      simp [hri]
    · intro x _ hxr
      rw [one_sub_coeff_block_pow_apply (T := T) (A := A) (F := F) i r x]
      simp [hri, hxr.symm]
    · intro hr
      exact absurd (Finset.mem_univ r) hr

private lemma monodromySuffix_apply_of_lt {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] :
    ∀ d : ℕ, ∀ k : ℕ, n - k = d → k ≤ n → ∀ r c : Fin n, r.val < k →
      monodromySuffix T A k r c = if r = c then 1 else 0
  | 0, k, hd, hk, r, c, _ => by
    have hnk : n ≤ k := by omega
    rw [monodromySuffix_of_ge T A hnk, Matrix.one_apply]
  | d + 1, k, hd, hk, r, c, hrk => by
    have hk_lt : k < n := by omega
    let i : Fin n := ⟨k, hk_lt⟩
    have hri : r ≠ i := fun h ↦ by
      have hv : r.val = k := congr_arg Fin.val h
      omega
    rw [monodromySuffix_step T A i, Matrix.mul_apply, Finset.sum_eq_single r]
    · rw [monodromySuffix_apply_of_lt (T := T) (A := A) (F := F) d (k + 1) (by omega) (by omega)
        r r (by omega), one_sub_coeff_block_pow_apply (T := T) (A := A) (F := F) i r c]
      simp [hri]
    · intro x _ hxr
      rw [monodromySuffix_apply_of_lt (T := T) (A := A) (F := F) d (k + 1) (by omega) (by omega)
        r x (by omega)]
      simp [hxr.symm]
    · intro hr
      exact absurd (Finset.mem_univ r) hr

private lemma monodromyMatrix_eq_monodromyPrefix_apply {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] (k : ℕ) (hk : k ≤ n) (r c : Fin n) (hrk : r.val < k) :
    monodromyMatrix T A r c = monodromyPrefix T A k r c := by
  rw [monodromyMatrix_eq_suffix_mul_prefix T A k hk, Matrix.mul_apply, Finset.sum_eq_single r]
  · rw [monodromySuffix_apply_of_lt (T := T) (A := A) (F := F) (n - k) k rfl hk r r hrk]
    simp
  · intro x _ hxr
    rw [monodromySuffix_apply_of_lt (T := T) (A := A) (F := F) (n - k) k rfl hk r x hrk]
    simp [hxr.symm]
  · intro hr
    exact absurd (Finset.mem_univ r) hr

/-- Recursive entrywise formula for the monodromy matrix `M = ∏_{i=1}^n (I - A(T_i))^{L_i}`:
for `j < i`, `m_{i,j} = -∑_{k < i} a_{i,k} r_i m_{k,j}`;
for `j = i`, `m_{i,i} = γ_i - ∑_{k < i} a_{i,k} r_i m_{k,i}`;
for `i < j`, `m_{i,j} = -∑_{k < i} a_{i,k} r_i m_{k,j} - a_{i,j} r_i`. -/
theorem monodromyMatrix_apply {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] (i j : Fin n) :
    monodromyMatrix T A i j =
      if j < i then
        -∑ k ∈ Finset.univ.filter (· < i),
          trainingMatrix T A i k * blockGeomSum T A i * monodromyMatrix T A k j
      else if j = i then
        blockDecay T A i - ∑ k ∈ Finset.univ.filter (· < i),
          trainingMatrix T A i k * blockGeomSum T A i * monodromyMatrix T A k i
      else
        -(∑ k ∈ Finset.univ.filter (· < i),
          trainingMatrix T A i k * blockGeomSum T A i * monodromyMatrix T A k j) -
          trainingMatrix T A i j * blockGeomSum T A i := by
  have hi_le : i.val + 1 ≤ n := i.isLt
  have hprefix : monodromyMatrix T A i j = monodromyPrefix T A (i.val + 1) i j :=
    monodromyMatrix_eq_monodromyPrefix_apply (T := T) (A := A) (F := F) (i.val + 1) hi_le i j
      (Nat.lt_succ_self i.val)
  rw [hprefix, monodromyPrefix_succ_of_lt T A i, Matrix.mul_apply]
  have hsplit : (∑ k : Fin n,
      ((1 - A (T i.succ)) ^ blockLength T i) i k * monodromyPrefix T A i.val k j) =
      (∑ k ∈ Finset.univ.filter (· < i),
        (-trainingMatrix T A i k * blockGeomSum T A i) * monodromyMatrix T A k j) +
      (blockDecay T A i * if i = j then 1 else 0) +
      (∑ k ∈ Finset.univ.filter (i < ·),
        (-trainingMatrix T A i k * blockGeomSum T A i) * if k = j then 1 else 0) := by
    have hpart : ∀ k : Fin n,
        ((1 - A (T i.succ)) ^ blockLength T i) i k * monodromyPrefix T A i.val k j =
          (if k < i then (-trainingMatrix T A i k * blockGeomSum T A i) * monodromyMatrix T A k j
            else 0) +
          (if k = i then blockDecay T A i * (if i = j then 1 else 0) else 0) +
          (if i < k then
            (-trainingMatrix T A i k * blockGeomSum T A i) * (if k = j then 1 else 0) else 0) := by
      intro k
      rcases lt_trichotomy k i with hki | rfl | hik
      · have hne1 : k ≠ i := hki.ne
        have hne2 : ¬ (i < k) := not_lt.mpr hki.le
        rw [one_sub_coeff_block_pow_apply (T := T) (A := A) (F := F) i i k,
          monodromyMatrix_eq_monodromyPrefix_apply (T := T) (A := A) (F := F) i.val i.isLt.le k j
            hki]
        simp [hki, hne1, hne2]
      · rw [one_sub_coeff_block_pow_apply (T := T) (A := A) (F := F) k k k,
          monodromyPrefix_apply_of_le (T := T) (A := A) (F := F) k.val k.isLt.le k j le_rfl]
        simp
      · have hne1 : k ≠ i := hik.ne'
        have hne2 : ¬ (k < i) := not_lt.mpr hik.le
        rw [one_sub_coeff_block_pow_apply (T := T) (A := A) (F := F) i i k,
          monodromyPrefix_apply_of_le (T := T) (A := A) (F := F) i.val i.isLt.le k j hik.le]
        simp [hik, hne1, hne2]
    simp_rw [hpart, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp [← Finset.sum_filter]
  rw [hsplit]
  by_cases hji : j < i
  · have hne : j ≠ i := hji.ne
    have hgt : ¬ (i < j) := not_lt.mpr hji.le
    have hsum_gt : (∑ k ∈ Finset.univ.filter (i < ·),
        (-trainingMatrix T A i k * blockGeomSum T A i) * if k = j then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hik : i < k := (Finset.mem_filter.mp hk).2
      have hkj : k ≠ j := fun h ↦ by subst h; exact hgt hik
      simp [hkj]
    rw [hsum_gt]
    simp only [hji, ↓reduceIte, hne.symm, mul_zero, add_zero, neg_mul, Finset.sum_neg_distrib]
  · by_cases hjeq : j = i
    · subst hjeq
      have hsum_gt : (∑ k ∈ Finset.univ.filter (j < ·),
          (-trainingMatrix T A j k * blockGeomSum T A j) * if k = j then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hjk : j < k := (Finset.mem_filter.mp hk).2
        simp [hjk.ne']
      rw [hsum_gt]
      simp only [hji, ↓reduceIte, mul_one, add_zero, neg_mul, Finset.sum_neg_distrib]
      ring
    · have hij : i < j := lt_of_le_of_ne (not_lt.mp hji) (Ne.symm hjeq)
      have hsum_gt : (∑ k ∈ Finset.univ.filter (i < ·),
          (-trainingMatrix T A i k * blockGeomSum T A i) * if k = j then 1 else 0) =
          -trainingMatrix T A i j * blockGeomSum T A i := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [hkj]
        · intro hj_not
          exfalso
          exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩)
      rw [hsum_gt]
      simp only [hji, ↓reduceIte, hjeq, hij.ne, mul_zero, add_zero, neg_mul,
        Finset.sum_neg_distrib]
      ring

/-- Row-operation reduction `L (I - M) = Σ` relating the effective training matrix `L`,
monodromy matrix `M`, and training matrix `Σ`. -/
theorem effectiveTrainingMatrix_mul_one_sub_monodromyMatrix {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] :
    effectiveTrainingMatrix T A * (1 - monodromyMatrix T A) = trainingMatrix T A := by
  ext i j
  rw [Matrix.mul_apply]
  have hr_ne : blockGeomSum T A i ≠ 0 := blockGeomSum_ne_zero (T := T) (A := A) (F := F) i
  have hr_mul : (blockGeomSum T A i)⁻¹ * blockGeomSum T A i = 1 := inv_mul_cancel₀ hr_ne
  have hr_diag : (blockGeomSum T A i)⁻¹ * (1 - blockDecay T A i) = trainingMatrix T A i i := by
    rw [blockGeomSum_def, inv_div,
      div_mul_cancel₀ _ (one_sub_blockDecay_pos (T := T) (A := A) (F := F) i).ne']
  have hsplit : (∑ k : Fin n, effectiveTrainingMatrix T A i k * (1 - monodromyMatrix T A) k j) =
      (∑ k ∈ Finset.univ.filter (· < i),
        trainingMatrix T A i k * ((if k = j then 1 else 0) - monodromyMatrix T A k j)) +
      (blockGeomSum T A i)⁻¹ * ((if i = j then 1 else 0) - monodromyMatrix T A i j) := by
    have hterm : ∀ k : Fin n,
        effectiveTrainingMatrix T A i k * (1 - monodromyMatrix T A) k j =
          (if k < i then
            trainingMatrix T A i k * ((if k = j then 1 else 0) - monodromyMatrix T A k j)
          else 0) +
          (if k = i then
            (blockGeomSum T A i)⁻¹ * ((if i = j then 1 else 0) - monodromyMatrix T A i j)
          else 0) := by
      intro k
      rcases lt_trichotomy k i with hki | rfl | hik
      · rw [effectiveTrainingMatrix_apply_of_lt T A hki, Matrix.sub_apply, Matrix.one_apply]
        simp [hki, hki.ne]
      · rw [effectiveTrainingMatrix_apply_self, Matrix.sub_apply, Matrix.one_apply]
        simp
      · rw [effectiveTrainingMatrix_apply_of_gt T A hik]
        simp [hik.ne', not_lt.mpr hik.le]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp [← Finset.sum_filter]
  rw [hsplit]
  by_cases hji : j < i
  · have hne : i ≠ j := hji.ne'
    have hsum_id : (∑ k ∈ Finset.univ.filter (· < i),
        trainingMatrix T A i k * (if k = j then 1 else 0)) = trainingMatrix T A i j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro hj_not
        exfalso
        exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji⟩)
    have hsum_sub : (∑ k ∈ Finset.univ.filter (· < i),
        trainingMatrix T A i k * ((if k = j then 1 else 0) - monodromyMatrix T A k j)) =
        trainingMatrix T A i j -
          ∑ k ∈ Finset.univ.filter (· < i), trainingMatrix T A i k * monodromyMatrix T A k j := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, hsum_id]
    rw [hsum_sub, monodromyMatrix_apply (T := T) (A := A) (F := F) i j]
    simp only [hji, ↓reduceIte, hne, zero_sub, neg_neg]
    have hfactor : (blockGeomSum T A i)⁻¹ *
        ∑ k ∈ Finset.univ.filter (· < i),
          trainingMatrix T A i k * blockGeomSum T A i * monodromyMatrix T A k j =
        ∑ k ∈ Finset.univ.filter (· < i), trainingMatrix T A i k * monodromyMatrix T A k j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      calc
        (blockGeomSum T A i)⁻¹ *
            (trainingMatrix T A i k * blockGeomSum T A i * monodromyMatrix T A k j) =
          ((blockGeomSum T A i)⁻¹ * blockGeomSum T A i) *
            (trainingMatrix T A i k * monodromyMatrix T A k j) := by ring
        _ = trainingMatrix T A i k * monodromyMatrix T A k j := by rw [hr_mul, one_mul]
    rw [hfactor]
    ring
  · by_cases hjeq : j = i
    · subst hjeq
      have hsum_sub : (∑ k ∈ Finset.univ.filter (· < j),
          trainingMatrix T A j k * ((if k = j then 1 else 0) - monodromyMatrix T A k j)) =
          -∑ k ∈ Finset.univ.filter (· < j), trainingMatrix T A j k * monodromyMatrix T A k j := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkj : k ≠ j := (Finset.mem_filter.mp hk).2.ne
        simp [hkj]
      rw [hsum_sub, monodromyMatrix_apply (T := T) (A := A) (F := F) j j]
      simp only [hji, ↓reduceIte]
      have hfactor : (blockGeomSum T A j)⁻¹ *
          (1 - (blockDecay T A j - ∑ k ∈ Finset.univ.filter (· < j),
            trainingMatrix T A j k * blockGeomSum T A j * monodromyMatrix T A k j)) =
          (blockGeomSum T A j)⁻¹ * (1 - blockDecay T A j) +
            ∑ k ∈ Finset.univ.filter (· < j), trainingMatrix T A j k * monodromyMatrix T A k j := by
        have h1 : (blockGeomSum T A j)⁻¹ *
            (1 - (blockDecay T A j - ∑ k ∈ Finset.univ.filter (· < j),
              trainingMatrix T A j k * blockGeomSum T A j * monodromyMatrix T A k j)) =
            (blockGeomSum T A j)⁻¹ * (1 - blockDecay T A j) +
              (blockGeomSum T A j)⁻¹ * ∑ k ∈ Finset.univ.filter (· < j),
                trainingMatrix T A j k * blockGeomSum T A j * monodromyMatrix T A k j := by ring
        rw [h1, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        calc
          (blockGeomSum T A j)⁻¹ *
              (trainingMatrix T A j k * blockGeomSum T A j * monodromyMatrix T A k j) =
            ((blockGeomSum T A j)⁻¹ * blockGeomSum T A j) *
              (trainingMatrix T A j k * monodromyMatrix T A k j) := by ring
          _ = trainingMatrix T A j k * monodromyMatrix T A k j := by rw [hr_mul, one_mul]
      rw [hfactor, hr_diag]
      ring
    · have hij : i < j := lt_of_le_of_ne (not_lt.mp hji) (Ne.symm hjeq)
      have hsum_sub : (∑ k ∈ Finset.univ.filter (· < i),
          trainingMatrix T A i k * ((if k = j then 1 else 0) - monodromyMatrix T A k j)) =
          -∑ k ∈ Finset.univ.filter (· < i), trainingMatrix T A i k * monodromyMatrix T A k j := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hki : k < i := (Finset.mem_filter.mp hk).2
        have hkj : k ≠ j := (lt_trans hki hij).ne
        simp [hkj]
      rw [hsum_sub, monodromyMatrix_apply (T := T) (A := A) (F := F) i j]
      simp only [hji, ↓reduceIte, hjeq, hij.ne, zero_sub]
      have hfactor : (blockGeomSum T A i)⁻¹ *
          (-(-(∑ k ∈ Finset.univ.filter (· < i),
            trainingMatrix T A i k * blockGeomSum T A i * monodromyMatrix T A k j) -
            trainingMatrix T A i j * blockGeomSum T A i)) =
          (∑ k ∈ Finset.univ.filter (· < i), trainingMatrix T A i k * monodromyMatrix T A k j) +
            trainingMatrix T A i j := by
        have h1 : (blockGeomSum T A i)⁻¹ *
            (-(-(∑ k ∈ Finset.univ.filter (· < i),
              trainingMatrix T A i k * blockGeomSum T A i * monodromyMatrix T A k j) -
              trainingMatrix T A i j * blockGeomSum T A i)) =
            ((blockGeomSum T A i)⁻¹ * ∑ k ∈ Finset.univ.filter (· < i),
              trainingMatrix T A i k * blockGeomSum T A i * monodromyMatrix T A k j) +
              ((blockGeomSum T A i)⁻¹ * blockGeomSum T A i) * trainingMatrix T A i j := by ring
        rw [h1, hr_mul, one_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        calc
          (blockGeomSum T A i)⁻¹ *
              (trainingMatrix T A i k * blockGeomSum T A i * monodromyMatrix T A k j) =
            ((blockGeomSum T A i)⁻¹ * blockGeomSum T A i) *
              (trainingMatrix T A i k * monodromyMatrix T A k j) := by ring
          _ = trainingMatrix T A i k * monodromyMatrix T A k j := by rw [hr_mul, one_mul]
      rw [hfactor]
      ring

/-- The lower-triangular effective training matrix `L = effectiveTrainingMatrix T A` is invertible
under `IsDiscriminationTraining`. -/
theorem isUnit_effectiveTrainingMatrix {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] : IsUnit (effectiveTrainingMatrix T A) := by
  have htri : (effectiveTrainingMatrix T A).IsLowerTriangular := fun _ _ hij ↦
    effectiveTrainingMatrix_apply_of_gt T A hij
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isLowerTriangular _ htri, isUnit_iff_ne_zero,
    Finset.prod_ne_zero_iff]
  intro i _
  rw [effectiveTrainingMatrix_apply_self]
  exact inv_ne_zero (blockGeomSum_ne_zero (T := T) (A := A) (F := F) i)

/-- Monodromy identity `I - M = L⁻¹ Σ` expressing the deviation of the monodromy matrix from the
identity in terms of the effective training matrix `L` and training matrix `Σ`. -/
theorem one_sub_monodromyMatrix_eq {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] :
    1 - monodromyMatrix T A = (effectiveTrainingMatrix T A)⁻¹ * trainingMatrix T A := by
  have hdet : IsUnit (effectiveTrainingMatrix T A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_effectiveTrainingMatrix (T := T) (A := A) (F := F))
  calc
    1 - monodromyMatrix T A =
        ((effectiveTrainingMatrix T A)⁻¹ * effectiveTrainingMatrix T A) *
          (1 - monodromyMatrix T A) := by
      rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
    _ = (effectiveTrainingMatrix T A)⁻¹ *
          (effectiveTrainingMatrix T A * (1 - monodromyMatrix T A)) := by
      rw [Matrix.mul_assoc]
    _ = (effectiveTrainingMatrix T A)⁻¹ * trainingMatrix T A := by
      rw [effectiveTrainingMatrix_mul_one_sub_monodromyMatrix (T := T) (A := A) (F := F)]

/-- `I - M` is invertible if and only if the training matrix `Σ` is invertible. -/
theorem isUnit_one_sub_monodromyMatrix_iff {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] :
    IsUnit (1 - monodromyMatrix T A) ↔ IsUnit (trainingMatrix T A) := by
  rw [one_sub_monodromyMatrix_eq (T := T) (A := A) (F := F)]
  have hdet : IsUnit (effectiveTrainingMatrix T A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_effectiveTrainingMatrix (T := T) (A := A) (F := F))
  have hinv : IsUnit (effectiveTrainingMatrix T A)⁻¹ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_nonsing_inv]
    exact hdet.ringInverse
  exact hinv.mul_left_iff

end MonodromyEntries

section BlockForcingIdentity

/-- Inductive block-diagonal structure of `L ∏_{s=k}^n (I - A(T_s))^{L_s}`: for `0 ≤ k ≤ n`, the
top-left `k × k` block agrees with `L` and the off-diagonal `k × (n - k)` and `(n - k) × k`
blocks vanish. -/
theorem effectiveTrainingMatrix_mul_monodromySuffix_block {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] :
    ∀ d : ℕ, ∀ k : ℕ, n - k = d → k ≤ n →
      ∀ r c : Fin n,
        (r.val < k ∧ c.val < k →
          (effectiveTrainingMatrix T A * monodromySuffix T A k) r c =
            effectiveTrainingMatrix T A r c) ∧
        (r.val < k ∧ k ≤ c.val →
          (effectiveTrainingMatrix T A * monodromySuffix T A k) r c = 0) ∧
        (k ≤ r.val ∧ c.val < k →
          (effectiveTrainingMatrix T A * monodromySuffix T A k) r c = 0)
  | 0, k, hd, hk, r, c => by
    have hnk : n ≤ k := by omega
    rw [monodromySuffix_of_ge T A hnk, Matrix.mul_one]
    refine ⟨fun _ ↦ rfl, fun h ↦ ?_, fun h ↦ ?_⟩
    · exfalso; have := c.isLt; omega
    · exfalso; have := r.isLt; omega
  | d + 1, k, hd, hk, r, c => by
    have hk_lt : k < n := by omega
    let i : Fin n := ⟨k, hk_lt⟩
    have hi_val : i.val = k := rfl
    have ih := effectiveTrainingMatrix_mul_monodromySuffix_block (T := T) (A := A) (F := F)
      d (k + 1) (by omega) (by omega)
    rw [monodromySuffix_step T A i, ← Matrix.mul_assoc]
    let B : Matrix (Fin n) (Fin n) ℝ := effectiveTrainingMatrix T A * monodromySuffix T A (k + 1)
    have hmul_col : (B * (1 - A (T i.succ)) ^ blockLength T i) r c =
        if c = i then blockDecay T A i * B r i
        else B r c - trainingMatrix T A i c * blockGeomSum T A i * B r i := by
      rw [Matrix.mul_apply]
      by_cases hci : c = i
      · rw [hci, Finset.sum_eq_single i]
        · rw [one_sub_coeff_block_pow_apply (T := T) (A := A) (F := F) i i i]
          simp [mul_comm]
        · intro x _ hxi
          rw [one_sub_coeff_block_pow_apply (T := T) (A := A) (F := F) i x i]
          simp [hxi]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      · have hterm : ∀ x : Fin n,
            B r x * ((1 - A (T i.succ)) ^ blockLength T i) x c =
              (if x = i then -trainingMatrix T A i c * blockGeomSum T A i * B r i else 0) +
              (if x = c then B r c else 0) := by
          intro x
          by_cases hxi : x = i
          · rw [hxi, one_sub_coeff_block_pow_apply (T := T) (A := A) (F := F) i i c]
            simp only [↓reduceIte, hci]
            have hic : i ≠ c := Ne.symm hci
            simp only [hic, ↓reduceIte, add_zero]
            ring
          · by_cases hxc : x = c
            · rw [hxc, one_sub_coeff_block_pow_apply (T := T) (A := A) (F := F) i c c]
              simp [hci]
            · rw [one_sub_coeff_block_pow_apply (T := T) (A := A) (F := F) i x c]
              simp [hxi, hxc]
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte, hci]
        ring
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨hrk, hck⟩
      have hci : c ≠ i := fun h ↦ by have := congr_arg Fin.val h; omega
      have hBri : B r i = 0 := by
        dsimp only [B]
        rw [(ih r i).1 ⟨by omega, by rw [hi_val]; omega⟩]
        exact effectiveTrainingMatrix_apply_of_gt T A (Fin.lt_def.mpr (by rw [hi_val]; exact hrk))
      have hBrc : B r c = effectiveTrainingMatrix T A r c := (ih r c).1 ⟨by omega, by omega⟩
      rw [hmul_col]
      simp [hci, hBri, hBrc]
    · rintro ⟨hrk, hkc⟩
      have hBri : B r i = 0 := by
        dsimp only [B]
        rw [(ih r i).1 ⟨by omega, by rw [hi_val]; omega⟩]
        exact effectiveTrainingMatrix_apply_of_gt T A (Fin.lt_def.mpr (by rw [hi_val]; exact hrk))
      rw [hmul_col]
      split_ifs with hci
      · simp [hBri]
      · have hci_val : c.val ≠ k := fun h ↦ hci (Fin.ext h)
        have hBrc : B r c = 0 := (ih r c).2.1 ⟨by omega, by omega⟩
        simp [hBri, hBrc]
    · rintro ⟨hkr, hck⟩
      have hci : c ≠ i := fun h ↦ by have := congr_arg Fin.val h; omega
      rw [hmul_col]
      simp only [hci, ↓reduceIte]
      by_cases hri : r = i
      · rw [hri]
        have hBic : B i c = effectiveTrainingMatrix T A i c :=
          (ih i c).1 ⟨by dsimp [i]; omega, by omega⟩
        have hBii : B i i = effectiveTrainingMatrix T A i i :=
          (ih i i).1 ⟨by dsimp [i]; omega, by dsimp [i]; omega⟩
        have hci_lt : c < i := Fin.lt_def.mpr (by dsimp [i]; omega)
        rw [hBic, hBii, effectiveTrainingMatrix_apply_of_lt T A hci_lt,
          effectiveTrainingMatrix_apply_self]
        have hr_ne : blockGeomSum T A i ≠ 0 := blockGeomSum_ne_zero (T := T) (A := A) (F := F) i
        calc
          trainingMatrix T A i c -
              trainingMatrix T A i c * blockGeomSum T A i * (blockGeomSum T A i)⁻¹ =
            trainingMatrix T A i c -
              trainingMatrix T A i c * (blockGeomSum T A i * (blockGeomSum T A i)⁻¹) := by ring
          _ = 0 := by rw [mul_inv_cancel₀ hr_ne, mul_one, sub_self]
      · have hri_val : r.val ≠ k := fun h ↦ hri (Fin.ext h)
        have hBrc : B r c = 0 := (ih r c).2.2 ⟨by omega, by omega⟩
        have hBri : B r i = 0 := (ih r i).2.2 ⟨by omega, by omega⟩
        simp [hBrc, hBri]

private lemma effectiveTrainingMatrix_mulVec_monodromySuffix_single {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] (l : Fin n) :
    (effectiveTrainingMatrix T A * monodromySuffix T A (l.val + 1)) *ᵥ Pi.single l 1 =
      (blockGeomSum T A l)⁻¹ • Pi.single l 1 := by
  have hblk := effectiveTrainingMatrix_mul_monodromySuffix_block (T := T) (A := A) (F := F)
    (n - (l.val + 1)) (l.val + 1) rfl l.isLt
  ext r
  rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply, Pi.smul_apply,
    smul_eq_mul]
  rcases lt_trichotomy r l with hrl | rfl | hlr
  · have hrc : r < l := hrl
    rw [(hblk r l).1 ⟨Nat.lt_succ_of_lt hrl, Nat.lt_succ_self l.val⟩,
      effectiveTrainingMatrix_apply_of_gt T A hrc, Pi.single_eq_of_ne hrl.ne, mul_zero]
  · rw [(hblk r r).1 ⟨Nat.lt_succ_self r.val, Nat.lt_succ_self r.val⟩,
      effectiveTrainingMatrix_apply_self, Pi.single_eq_same, mul_one]
  · have hlr_val : l.val + 1 ≤ r.val := hlr
    rw [(hblk r l).2.2 ⟨hlr_val, Nat.lt_succ_self l.val⟩, Pi.single_eq_of_ne hlr.ne', mul_zero]

/-- Forcing identity `L b = F` relating the effective training matrix `L`, the autonomous block
forcing vector `b`, and the training vector `F`. -/
theorem effectiveTrainingMatrix_mulVec_blockForcingVector {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] :
    effectiveTrainingMatrix T A *ᵥ blockForcingVector T A F = trainingVector T F := by
  rw [blockForcingVector_def, Matrix.mulVec_sum]
  have hterm : ∀ l : Fin n,
      effectiveTrainingMatrix T A *ᵥ
        ((trainingVector T F l * blockGeomSum T A l) •
          (monodromySuffix T A (l.val + 1) *ᵥ Pi.single l 1)) =
      trainingVector T F l • Pi.single l 1 := by
    intro l
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      effectiveTrainingMatrix_mulVec_monodromySuffix_single (T := T) (A := A) (F := F) l,
      smul_smul]
    have hr_ne : blockGeomSum T A l ≠ 0 := blockGeomSum_ne_zero (T := T) (A := A) (F := F) l
    have hcoeff : trainingVector T F l * blockGeomSum T A l * (blockGeomSum T A l)⁻¹ =
        trainingVector T F l := by
      rw [mul_assoc, mul_inv_cancel₀ hr_ne, mul_one]
    rw [hcoeff]
  simp_rw [hterm]
  ext r
  rw [Finset.sum_apply, Finset.sum_eq_single r]
  · simp
  · intro l _ hlr; simp [Pi.single_eq_of_ne hlr.symm]
  · intro hr
    exact absurd (Finset.mem_univ r) hr

/-- Closed-form expression `b = L⁻¹ F` for the autonomous block forcing vector. -/
theorem blockForcingVector_eq {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] :
    blockForcingVector T A F = (effectiveTrainingMatrix T A)⁻¹ *ᵥ trainingVector T F := by
  have hdet : IsUnit (effectiveTrainingMatrix T A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_effectiveTrainingMatrix (T := T) (A := A) (F := F))
  calc
    blockForcingVector T A F =
        ((effectiveTrainingMatrix T A)⁻¹ * effectiveTrainingMatrix T A) *ᵥ
          blockForcingVector T A F := by
      rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    _ = (effectiveTrainingMatrix T A)⁻¹ *ᵥ
          (effectiveTrainingMatrix T A *ᵥ blockForcingVector T A F) := by
      rw [Matrix.mulVec_mulVec]
    _ = (effectiveTrainingMatrix T A)⁻¹ *ᵥ trainingVector T F := by
      rw [effectiveTrainingMatrix_mulVec_blockForcingVector (T := T) (A := A) (F := F)]

end BlockForcingIdentity

end Papers.arxiv_2601_07113
