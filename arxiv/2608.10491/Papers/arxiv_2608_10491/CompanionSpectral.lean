module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Somya Singh, Sharayu Moharir, Neeraja
   Sahasrabudhe, "Opinion Dynamics with Memory Loss and Communication Delays", arXiv:2608.10491,
   https://arxiv.org/abs/2608.10491. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10491.Defs
public import PaperLib.LinearAlgebra.Matrix.BlockRecurrence
public import PaperLib.LinearAlgebra.Matrix.SmallGain

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Spectral Radius, Block Inversion, and Fixed-Point Convergence of Companion Matrices

Spectral-radius contraction, block-matrix Schur-complement inversion, and global affine recurrence
stability for the block companion matrices arising from finitely recent time-homogeneous opinion
dynamics (`arXiv:2608.10491`).

## Main declarations

* `perronRoot_blockCompanion_lt_one`, `perronRoot_sum_blocks_lt_one`,
  `perronRoot_literalCompanion_lt_one`, `perronRoot_repairedCompanion_lt_one`,
  `perronRoot_nonHomoCoeffMatrix_mul_memorySize_lt_one`.
* `blockCompanionSubEquiv`, `companionSchurB1`, `companionSchurB2`, `companionSchurB3`,
  `companionSchurB4`, `companionSchurComplement`, `inv_one_sub_blockCompanion_eq_fromBlocks`.
* `one_sub_blockCompanion_mulVec_blockConstantVec`,
  `inv_one_sub_blockCompanion_mulVec_headBlockVec`,
  `eq_blockConstantVec_of_blockCompanion_fixedPt`, `tendsto_blockCompanion_affine`,
  `tendsto_blockCompanion_affine_from`.

## Source correspondence

Corresponds to `main.tex`:
* `\label{lem:spectral_radius}`: `perronRoot_blockCompanion_lt_one`,
  `perronRoot_literalCompanion_lt_one`, `perronRoot_repairedCompanion_lt_one`.
* `\label{eqn:PL_fixed_pt}`: `inv_one_sub_blockCompanion_mulVec_headBlockVec`,
  `tendsto_blockCompanion_affine`, `tendsto_blockCompanion_affine_from`.
* `\label{eqn:I-J_inverse}`: `submatrix_one_sub_blockCompanion_eq_fromBlocks`,
  `isUnit_companionSchurComplement`, `inv_one_sub_blockCompanion_eq_fromBlocks`.

## Formalization Notes

See `README.md#formalization-notes` regarding the lag-$(L + 1)$ shift between the literal
`L`-block companion matrix and the repaired `(L + 1)`-block companion matrix.
-/

@[expose] public section

open Filter
open scoped Matrix BigOperators Topology

namespace Papers.arxiv_2608_10491

/-! ### 1. Perron root contraction for block companion matrices -/

private lemma one_add_pow_le (d : ℕ) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    (1 + ε) ^ d ≤ 1 + ε * (2 : ℝ) ^ d := by
  have hstrong : (1 + ε) ^ d ≤ 1 + ε * ((2 : ℝ) ^ d - 1) := by
    induction d with
    | zero => simp
    | succ d ih =>
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
      have hsub : 0 ≤ (2 : ℝ) ^ d - 1 := sub_nonneg.mpr hpow
      calc (1 + ε) ^ (d + 1) = (1 + ε) ^ d * (1 + ε) := pow_succ _ _
        _ ≤ (1 + ε * ((2 : ℝ) ^ d - 1)) * (1 + ε) :=
            mul_le_mul_of_nonneg_right ih (by linarith)
        _ = 1 + ε * ((2 : ℝ) ^ d - 1) + ε + (ε * ε) * ((2 : ℝ) ^ d - 1) := by ring
        _ ≤ 1 + ε * ((2 : ℝ) ^ d - 1) + ε + (1 * ε) * ((2 : ℝ) ^ d - 1) := by
            have hsq : ε * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right h1 h0
            linarith [mul_le_mul_of_nonneg_right hsq hsub]
        _ = 1 + ε * ((2 : ℝ) ^ (d + 1) - 1) := by rw [pow_succ]; ring
  linarith [mul_le_mul_of_nonneg_left (sub_le_self ((2 : ℝ) ^ d) zero_le_one) h0]

private lemma blockCompanion_abs_nonneg {d N : ℕ}
    (B : Fin d → Matrix (Fin N) (Fin N) ℝ) :
    (blockCompanion (fun l ↦ Matrix.of fun i j ↦ |B l i j|)).IsEntrywiseNonneg := by
  intro r c
  rw [blockCompanion_apply]
  split_ifs <;> simp

private lemma blockCompanion_norm_le_abs {d N : ℕ}
    (B : Fin d → Matrix (Fin N) (Fin N) ℝ) (r c : Fin d × Fin N) :
    ‖((blockCompanion B).map Complex.ofReal) r c‖ ≤
      blockCompanion (fun l ↦ Matrix.of fun i j ↦ |B l i j|) r c := by
  rw [Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs,
    blockCompanion_apply, blockCompanion_apply]
  split_ifs with h0 h1 hij
  · simp
  · simp
  · simp
  · simp

private lemma blockCompanion_mulVec_of_ne_zero {d N : ℕ} (B : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (v : (Fin d × Fin N) → ℝ) {k : Fin d} (hk0 : k.1 ≠ 0) (i : Fin N) :
    (blockCompanion B *ᵥ v) (k, i) = v (⟨k.1 - 1, by omega⟩, i) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  let m : Fin d := ⟨k.1 - 1, by omega⟩
  have hm1 : m.1 + 1 = k.1 := by simp [m]; omega
  have hcol : ∀ j : Fin N, blockCompanion B (k, i) (m, j) * v (m, j) =
      if j = i then v (m, i) else 0 := fun j ↦ by
    rw [blockCompanion_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hk0),
      ite_eq_left_iff.mpr (fun h ↦ absurd hm1 h)]
    by_cases hji : j = i
    · subst hji; simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm hji)), zero_mul,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hji)]
  have hsum_l : ∀ l : Fin d, ∑ j : Fin N, blockCompanion B (k, i) (l, j) * v (l, j) =
      if l = m then v (m, i) else 0 := fun l ↦ by
    by_cases hlm : l = m
    · subst hlm
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      simp_rw [hcol]
      simp
    · have hlne : l.1 + 1 ≠ k.1 := fun h ↦ hlm (Fin.ext (by simp [m]; omega))
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlm)]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [blockCompanion_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hk0),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hlne), zero_mul]
  simp_rw [hsum_l]
  simp
  rfl

private lemma blockCompanion_abs_mulVec_pos_lt {d N : ℕ} [NeZero N]
    (B : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (hrow : ∀ i : Fin N, ∑ l : Fin d, ∑ j : Fin N, |B l i j| < 1) :
    ∃ w : (Fin d × Fin N) → ℝ, (∀ r, 0 < w r) ∧
      ∀ r, (blockCompanion (fun l ↦ Matrix.of fun i j ↦ |B l i j|) *ᵥ w) r < 1 * w r := by
  let B_abs : Fin d → Matrix (Fin N) (Fin N) ℝ := fun l ↦ Matrix.of fun i j ↦ |B l i j|
  have : Nonempty (Fin N) := ⟨0⟩
  let α : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin N ↦ ∑ l : Fin d, ∑ j : Fin N, |B l i j|)
  have hα0 : 0 ≤ α := le_trans (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    abs_nonneg _) (Finset.le_sup' (f := fun i : Fin N ↦ ∑ l : Fin d, ∑ j : Fin N, |B l i j|)
    (Finset.mem_univ (0 : Fin N)))
  have hα1 : α < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hrow i
  let ε : ℝ := min (1 / 2) ((1 - α) / (2 * (2 : ℝ) ^ d))
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos (sub_pos.mpr hα1) (by positivity))
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hεpow : ε * (2 : ℝ) ^ d ≤ (1 - α) / 2 := by
    have hle : ε ≤ (1 - α) / (2 * (2 : ℝ) ^ d) := min_le_right _ _
    have h2 : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    calc ε * (2 : ℝ) ^ d ≤ ((1 - α) / (2 * (2 : ℝ) ^ d)) * (2 : ℝ) ^ d :=
          mul_le_mul_of_nonneg_right hle h2.le
      _ = (1 - α) / 2 := by field_simp [h2.ne']
  let R : ℝ := 1 + ε
  have hR1 : 1 < R := by linarith
  have hRd_lt : α * R ^ d < 1 := by
    have hpow := one_add_pow_le d hε0.le hε1
    have hR1_le : α * R ^ d ≤ α * (1 + (1 - α) / 2) :=
      mul_le_mul_of_nonneg_left (hpow.trans (by linarith)) hα0
    nlinarith
  refine ⟨fun r ↦ R ^ r.1.1, fun r ↦ pow_pos (by linarith) _, fun r ↦ ?_⟩
  rcases r with ⟨k, i⟩
  rw [one_mul]
  by_cases hk0 : k.1 = 0
  · rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    have hterm : ∀ l : Fin d, ∑ j : Fin N, blockCompanion B_abs (k, i) (l, j) * R ^ l.1 ≤
        ∑ j : Fin N, |B l i j| * R ^ d := fun l ↦ by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [blockCompanion_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hk0 h)]
      simp only [Matrix.of_apply, B_abs]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR1.le l.2.le) (abs_nonneg _)
    calc ∑ l : Fin d, ∑ j : Fin N, blockCompanion B_abs (k, i) (l, j) * R ^ l.1
        ≤ ∑ l : Fin d, ∑ j : Fin N, |B l i j| * R ^ d := Finset.sum_le_sum fun l _ ↦ hterm l
      _ = (∑ l : Fin d, ∑ j : Fin N, |B l i j|) * R ^ d := by
          simp_rw [← Finset.sum_mul]
      _ ≤ α * R ^ d := mul_le_mul_of_nonneg_right (Finset.le_sup'
          (f := fun p : Fin N ↦ ∑ l : Fin d, ∑ j : Fin N, |B l p j|) (Finset.mem_univ i))
          (pow_nonneg (by linarith) d)
      _ < 1 := hRd_lt
      _ = R ^ k.1 := by simp [hk0]
  · rw [blockCompanion_mulVec_of_ne_zero B_abs _ hk0 i]
    exact pow_lt_pow_right₀ hR1 (by dsimp; omega)

/-- **Spectral radius contraction for block companion matrices**: if every agent's total absolute
influence summed across all delay blocks `0, …, d - 1` is strictly less than `1`, then the Perron
root (real spectral radius) of `blockCompanion B` is strictly less than `1`. -/
theorem perronRoot_blockCompanion_lt_one {d N : ℕ} (B : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (hrow : ∀ i : Fin N, ∑ l : Fin d, ∑ j : Fin N, |B l i j| < 1) :
    Matrix.perronRoot (blockCompanion B) < 1 := by
  cases Nat.eq_zero_or_pos d with
  | inl hd =>
    subst hd
    rw [Matrix.perronRoot_eq_zero_of_isEmpty]
    exact zero_lt_one
  | inr hd =>
    cases Nat.eq_zero_or_pos N with
    | inl hN =>
      subst hN
      rw [Matrix.perronRoot_eq_zero_of_isEmpty]
      exact zero_lt_one
    | inr hN =>
      have : NeZero N := ⟨hN.ne'⟩
      let B_abs : Fin d → Matrix (Fin N) (Fin N) ℝ := fun l ↦ Matrix.of fun i j ↦ |B l i j|
      have hdom : Matrix.perronRoot (blockCompanion B) ≤ Matrix.perronRoot (blockCompanion B_abs) :=
        Matrix.toReal_spectralRadius_le_perronRoot_of_norm_le (blockCompanion_norm_le_abs B)
      obtain ⟨w, hw, hLw⟩ := blockCompanion_abs_mulVec_pos_lt B hrow
      have hlt : Matrix.perronRoot (blockCompanion B_abs) < 1 :=
        Matrix.perronRoot_lt_of_exists_pos_mulVec_lt (blockCompanion_abs_nonneg B)
          one_pos hw hLw
      exact lt_of_le_of_lt hdom hlt

/-- Invertibility of `I - blockCompanion B` under the subcritical block row-sum condition. -/
theorem isUnit_one_sub_blockCompanion_of_sum_abs_lt_one {d N : ℕ}
    (B : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (hrow : ∀ i : Fin N, ∑ l : Fin d, ∑ j : Fin N, |B l i j| < 1) :
    IsUnit ((1 : Matrix (Fin d × Fin N) (Fin d × Fin N) ℝ) - blockCompanion B) :=
  Matrix.isUnit_one_sub_of_perronRoot_lt_one (perronRoot_blockCompanion_lt_one B hrow)

/-- Spectral radius contraction for the summed single-block matrix `∑ l, B l`. -/
theorem perronRoot_sum_blocks_lt_one {d N : ℕ} (B : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (hrow : ∀ i : Fin N, ∑ l : Fin d, ∑ j : Fin N, |B l i j| < 1) :
    Matrix.perronRoot (∑ l : Fin d, B l) < 1 := by
  cases Nat.eq_zero_or_pos N with
  | inl hN =>
    subst hN
    rw [Matrix.perronRoot_eq_zero_of_isEmpty]
    exact zero_lt_one
  | inr hN =>
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    let L : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ ∑ l : Fin d, |B l i j|
    have hLnn : ∀ i j, 0 ≤ L i j := fun i j ↦ by
      dsimp only [L]
      rw [Matrix.of_apply]
      exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hnorm : ∀ i j, ‖((∑ l : Fin d, B l).map Complex.ofReal) i j‖ ≤ L i j := fun i j ↦ by
      dsimp only [L]
      rw [Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs, Matrix.sum_apply, Matrix.of_apply]
      exact Finset.abs_sum_le_sum_abs _ _
    have hdom : Matrix.perronRoot (∑ l : Fin d, B l) ≤ Matrix.perronRoot L :=
      Matrix.toReal_spectralRadius_le_perronRoot_of_norm_le hnorm
    have hrowL : ∀ i, ∑ j, (L ^ 1) i j < 1 := fun i ↦ by
      rw [pow_one]
      simpa only [L, Matrix.of_apply, Finset.sum_comm (s := (Finset.univ : Finset (Fin d)))]
        using hrow i
    have hlt := Matrix.perronRoot_lt_of_pow_rowSum_lt hLnn one_pos hrowL
    rw [pow_one] at hlt
    exact lt_of_le_of_lt hdom hlt

/-- Invertibility of `I - ∑ l, B l` under the subcritical block row-sum condition. -/
private lemma isUnit_one_sub_sum_blocks_of_sum_abs_lt_one {d N : ℕ}
    (B : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (hrow : ∀ i : Fin N, ∑ l : Fin d, ∑ j : Fin N, |B l i j| < 1) :
    IsUnit ((1 : Matrix (Fin N) (Fin N) ℝ) - ∑ l : Fin d, B l) :=
  Matrix.isUnit_one_sub_of_perronRoot_lt_one (perronRoot_sum_blocks_lt_one B hrow)

/-! ### 2. Specializations to literal, repaired, non-homogeneous, and bot companion matrices -/

/-- Row-sum bound `∑ l, ∑ j, |literalBlockCoeffs S (nonHomoCoeffMatrix c₂ S_mat) L l i j| < 1`
for any finitely recent schedule `S`, row-substochastic matrix `S_mat`, and `|c₂ i| * M < 1`. -/
theorem sum_abs_literalBlockCoeffs_lt_one {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    {S_mat : Matrix (Fin N) (Fin N) ℝ} (hsto : S_mat.IsRowSubstochastic) {c₂ : Fin N → ℝ}
    (hc₂ : ∀ i, |c₂ i| * S.memorySize < 1) (i : Fin N) :
    ∑ l : Fin (memoryDepth S), ∑ j : Fin N,
      |literalBlockCoeffs S (nonHomoCoeffMatrix c₂ S_mat) (memoryDepth S) l i j| < 1 := by
  have hterm : ∀ (l : Fin (memoryDepth S)) (j : Fin N),
      |literalBlockCoeffs S (nonHomoCoeffMatrix c₂ S_mat) (memoryDepth S) l i j| =
        |c₂ i| * (S_mat i j * indicatorMatrix S (l.1 + 1) i j) := fun l j ↦ by
    rw [literalBlockCoeffs_apply, nonHomoCoeffMatrix_apply, abs_mul, abs_mul,
      abs_of_nonneg (hsto.nonneg i j), abs_of_nonneg (indicatorMatrix_nonneg S (l.1 + 1) i j)]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ j : Fin N,
      ∑ l : Fin (memoryDepth S), S_mat i j * indicatorMatrix S (l.1 + 1) i j =
        S_mat i j * S.memorySize := fun j ↦ by
    rw [← Finset.mul_sum, hS.sum_indicatorMatrix_fin]
  simp_rw [hinner, ← Finset.sum_mul]
  calc |c₂ i| * ((∑ j : Fin N, S_mat i j) * S.memorySize)
      = (|c₂ i| * S.memorySize) * (∑ j : Fin N, S_mat i j) := by ring
    _ ≤ (|c₂ i| * S.memorySize) * 1 := mul_le_mul_of_nonneg_left (hsto.rowSum_le_one i)
        (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
    _ < 1 := by linarith [hc₂ i]

/-- Row-sum bound for `shiftedBlockCoeffs` (identical total sum since the lag-1 block is `0`). -/
theorem sum_abs_shiftedBlockCoeffs_lt_one {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    {S_mat : Matrix (Fin N) (Fin N) ℝ} (hsto : S_mat.IsRowSubstochastic) {c₂ : Fin N → ℝ}
    (hc₂ : ∀ i, |c₂ i| * S.memorySize < 1) (i : Fin N) :
    ∑ l : Fin (memoryDepth S + 1), ∑ j : Fin N,
      |shiftedBlockCoeffs S (nonHomoCoeffMatrix c₂ S_mat) (memoryDepth S) l i j| < 1 := by
  rw [Fin.sum_univ_succ]
  have h0 : ∑ j : Fin N,
      |shiftedBlockCoeffs S (nonHomoCoeffMatrix c₂ S_mat) (memoryDepth S) 0 i j| = 0 := by
    simp [shiftedBlockCoeffs_zero]
  rw [h0, zero_add]
  have hsucc : ∀ l : Fin (memoryDepth S), ∀ j : Fin N,
      |shiftedBlockCoeffs S (nonHomoCoeffMatrix c₂ S_mat) (memoryDepth S) l.succ i j| =
        |literalBlockCoeffs S (nonHomoCoeffMatrix c₂ S_mat) (memoryDepth S) l i j| := fun l j ↦ by
    rw [shiftedBlockCoeffs_def]
    simp [literalBlockCoeffs_apply]
  simp_rw [hsucc]
  exact sum_abs_literalBlockCoeffs_lt_one hS hsto hc₂ i

/-- Sum of literal block coefficients equals `(M : ℝ) • A`. -/
theorem sum_literalBlockCoeffs_eq {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    (A : Matrix (Fin N) (Fin N) ℝ) :
    ∑ l : Fin (memoryDepth S), literalBlockCoeffs S A (memoryDepth S) l =
      (S.memorySize : ℝ) • A := by
  ext i j
  rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp_rw [literalBlockCoeffs_apply, ← Finset.mul_sum, hS.sum_indicatorMatrix_fin]
  ring

/-- Sum of shifted block coefficients equals `(M : ℝ) • A`. -/
theorem sum_shiftedBlockCoeffs_eq {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    (A : Matrix (Fin N) (Fin N) ℝ) :
    ∑ l : Fin (memoryDepth S + 1), shiftedBlockCoeffs S A (memoryDepth S) l =
      (S.memorySize : ℝ) • A := by
  rw [Fin.sum_univ_succ, shiftedBlockCoeffs_zero, zero_add]
  have hsucc : ∀ l : Fin (memoryDepth S),
      shiftedBlockCoeffs S A (memoryDepth S) l.succ =
        literalBlockCoeffs S A (memoryDepth S) l := fun l ↦ by
    ext i j
    rw [shiftedBlockCoeffs_succ, literalBlockCoeffs_apply]
    rfl
  simp_rw [hsucc]
  exact sum_literalBlockCoeffs_eq hS A

/-- Spectral radius of the literal `L`-block companion matrix is strictly less than `1`. -/
theorem perronRoot_literalCompanion_lt_one {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    {S_mat : Matrix (Fin N) (Fin N) ℝ} (hsto : S_mat.IsRowSubstochastic) {c₂ : Fin N → ℝ}
    (hc₂ : ∀ i, |c₂ i| * S.memorySize < 1) :
    Matrix.perronRoot (literalCompanion S (nonHomoCoeffMatrix c₂ S_mat) (memoryDepth S)) < 1 := by
  rw [literalCompanion_def]
  exact perronRoot_blockCompanion_lt_one _ (sum_abs_literalBlockCoeffs_lt_one hS hsto hc₂)

/-- Spectral radius of the repaired `(L + 1)`-block companion matrix is strictly less than `1`. -/
theorem perronRoot_repairedCompanion_lt_one {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    {S_mat : Matrix (Fin N) (Fin N) ℝ} (hsto : S_mat.IsRowSubstochastic) {c₂ : Fin N → ℝ}
    (hc₂ : ∀ i, |c₂ i| * S.memorySize < 1) :
    Matrix.perronRoot
      (repairedCompanion S (nonHomoCoeffMatrix c₂ S_mat) (memoryDepth S)) < 1 := by
  rw [repairedCompanion_def]
  exact perronRoot_blockCompanion_lt_one _ (sum_abs_shiftedBlockCoeffs_lt_one hS hsto hc₂)

/-- Spectral radius of `(M : ℝ) • nonHomoCoeffMatrix c₂ S_mat` is strictly less than `1`. -/
theorem perronRoot_nonHomoCoeffMatrix_mul_memorySize_lt_one {N : ℕ} {S : MemorySchedule N}
    (hS : IsFinitelyRecent S) {S_mat : Matrix (Fin N) (Fin N) ℝ}
    (hsto : S_mat.IsRowSubstochastic) {c₂ : Fin N → ℝ} (hc₂ : ∀ i, |c₂ i| * S.memorySize < 1) :
    Matrix.perronRoot ((S.memorySize : ℝ) • nonHomoCoeffMatrix c₂ S_mat) < 1 := by
  rw [← sum_shiftedBlockCoeffs_eq hS]
  exact perronRoot_sum_blocks_lt_one _ (sum_abs_shiftedBlockCoeffs_lt_one hS hsto hc₂)

/-- Homogeneous scalar specialization of `nonHomoCoeffMatrix` equals `homoCoeffMatrix`. -/
theorem nonHomoCoeffMatrix_const {N : ℕ} (c₂ : ℝ) (S_mat : Matrix (Fin N) (Fin N) ℝ) :
    nonHomoCoeffMatrix (fun _ ↦ c₂) S_mat = homoCoeffMatrix c₂ S_mat := by
  ext i j
  rw [nonHomoCoeffMatrix_apply, homoCoeffMatrix_apply]

/-- Spectral radius of `(c₂ * M) • S_mat` is strictly less than `1` for row-substochastic `S_mat`
with `|c₂| * M < 1`. -/
theorem perronRoot_smul_rowSubstochastic_lt_one {N : ℕ} (M : ℕ)
    {S_mat : Matrix (Fin N) (Fin N) ℝ} (hsto : S_mat.IsRowSubstochastic) {c₂ : ℝ}
    (hc₂ : |c₂| * M < 1) :
    Matrix.perronRoot ((c₂ * (M : ℝ)) • S_mat) < 1 := by
  cases Nat.eq_zero_or_pos N with
  | inl hN =>
    subst hN
    rw [Matrix.perronRoot_eq_zero_of_isEmpty]
    exact zero_lt_one
  | inr hN =>
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    let L : Matrix (Fin N) (Fin N) ℝ := (|c₂| * M) • S_mat
    have hLnn : ∀ i j, 0 ≤ L i j := fun i j ↦
      mul_nonneg (mul_nonneg (abs_nonneg c₂) (Nat.cast_nonneg M)) (hsto.nonneg i j)
    have hnorm : ∀ i j, ‖(((c₂ * (M : ℝ)) • S_mat).map Complex.ofReal) i j‖ ≤ L i j :=
      fun i j ↦ by
        rw [Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs, Matrix.smul_apply, smul_eq_mul,
          abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) M),
          abs_of_nonneg (hsto.nonneg i j)]
        rfl
    have hdom : Matrix.perronRoot ((c₂ * (M : ℝ)) • S_mat) ≤ Matrix.perronRoot L :=
      Matrix.toReal_spectralRadius_le_perronRoot_of_norm_le hnorm
    have hrow : ∀ i : Fin N, ∑ j, (L ^ 1) i j < 1 := fun i ↦ by
      rw [pow_one]
      simp_rw [L, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      calc (|c₂| * M) * ∑ j, S_mat i j ≤ (|c₂| * M) * 1 :=
            mul_le_mul_of_nonneg_left (hsto.rowSum_le_one i)
              (mul_nonneg (abs_nonneg c₂) (Nat.cast_nonneg M))
        _ < 1 := by linarith
    have hlt := Matrix.perronRoot_lt_of_pow_rowSum_lt hLnn one_pos hrow
    rw [pow_one] at hlt
    exact lt_of_le_of_lt hdom hlt

/-- Invertibility of `I - (c₂ * M) • S_mat` for row-substochastic `S_mat` with `|c₂| * M < 1`. -/
theorem isUnit_one_sub_smul_rowSubstochastic {N : ℕ} (M : ℕ)
    {S_mat : Matrix (Fin N) (Fin N) ℝ} (hsto : S_mat.IsRowSubstochastic) {c₂ : ℝ}
    (hc₂ : |c₂| * M < 1) :
    IsUnit ((1 : Matrix (Fin N) (Fin N) ℝ) - (c₂ * (M : ℝ)) • S_mat) :=
  Matrix.isUnit_one_sub_of_perronRoot_lt_one (perronRoot_smul_rowSubstochastic_lt_one M hsto hc₂)

/-! ### 3. Block Schur-complement inversion of `I - blockCompanion B` -/

/-- Equivalence splitting `Fin (d + 1) × Fin N` into the head block `Fin N` (`k = 0`) and the tail
blocks `Fin d × Fin N` (`k = m + 1`). -/
def blockCompanionSubEquiv (d N : ℕ) : (Fin (d + 1) × Fin N) ≃ Fin N ⊕ (Fin d × Fin N) where
  toFun p := Fin.cases (Sum.inl p.2) (fun m ↦ Sum.inr (m, p.2)) p.1
  invFun := Sum.elim (fun i ↦ (0, i)) (fun q ↦ (q.1.succ, q.2))
  left_inv p := by
    rcases p with ⟨k, i⟩
    exact Fin.cases rfl (fun _ ↦ rfl) k
  right_inv q := by
    rcases q with i | ⟨m, i⟩ <;> rfl

@[simp, grind =]
theorem blockCompanionSubEquiv_zero {d N : ℕ} (i : Fin N) :
    blockCompanionSubEquiv d N (0, i) = Sum.inl i := rfl

@[simp, grind =]
theorem blockCompanionSubEquiv_succ {d N : ℕ} (m : Fin d) (i : Fin N) :
    blockCompanionSubEquiv d N (m.succ, i) = Sum.inr (m, i) := rfl

@[simp, grind =]
theorem blockCompanionSubEquiv_symm_inl {d N : ℕ} (i : Fin N) :
    (blockCompanionSubEquiv d N).symm (Sum.inl i) = (0, i) := rfl

@[simp, grind =]
theorem blockCompanionSubEquiv_symm_inr {d N : ℕ} (q : Fin d × Fin N) :
    (blockCompanionSubEquiv d N).symm (Sum.inr q) = (q.1.succ, q.2) := rfl

/-- Top-left `N × N` block `B₁ = I_N - B 0` of `I - blockCompanion B`. -/
def companionSchurB1 {d N : ℕ} (B : Fin (d + 1) → Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  1 - B 0

theorem companionSchurB1_def {d N : ℕ} (B : Fin (d + 1) → Matrix (Fin N) (Fin N) ℝ) :
    companionSchurB1 B = 1 - B 0 := rfl

@[simp, grind =]
theorem companionSchurB1_apply {d N : ℕ} (B : Fin (d + 1) → Matrix (Fin N) (Fin N) ℝ)
    (i j : Fin N) : companionSchurB1 B i j = (if i = j then 1 else 0) - B 0 i j := by
  simp [companionSchurB1, Matrix.one_apply]

/-- Top-right `N × (d N)` block `B₂ = [-B 1 | … | -B d]` of `I - blockCompanion B`. -/
def companionSchurB2 {d N : ℕ} (B : Fin (d + 1) → Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin d × Fin N) ℝ :=
  Matrix.of fun i c ↦ -B c.1.succ i c.2

theorem companionSchurB2_def {d N : ℕ} (B : Fin (d + 1) → Matrix (Fin N) (Fin N) ℝ) :
    companionSchurB2 B = Matrix.of fun i c ↦ -B c.1.succ i c.2 := rfl

@[simp, grind =]
theorem companionSchurB2_apply {d N : ℕ} (B : Fin (d + 1) → Matrix (Fin N) (Fin N) ℝ)
    (i : Fin N) (c : Fin d × Fin N) : companionSchurB2 B i c = -B c.1.succ i c.2 := rfl

/-- Bottom-left `(d N) × N` block `B₃ = [-I_N; 0; …; 0]` of `I - blockCompanion B`. -/
def companionSchurB3 (d N : ℕ) : Matrix (Fin d × Fin N) (Fin N) ℝ :=
  Matrix.of fun r j ↦ if r.1.1 = 0 then (if r.2 = j then -1 else 0) else 0

theorem companionSchurB3_def (d N : ℕ) :
    companionSchurB3 d N =
      Matrix.of fun r j ↦ if r.1.1 = 0 then (if r.2 = j then -1 else 0) else 0 := rfl

@[simp, grind =]
theorem companionSchurB3_apply (d N : ℕ) (r : Fin d × Fin N) (j : Fin N) :
    companionSchurB3 d N r j = if r.1.1 = 0 then (if r.2 = j then -1 else 0) else 0 := rfl

/-- Bottom-right `(d N) × (d N)` block `B₄` (unit lower block bidiagonal) of
`I - blockCompanion B`. -/
def companionSchurB4 (d N : ℕ) : Matrix (Fin d × Fin N) (Fin d × Fin N) ℝ :=
  Matrix.of fun r c ↦
    if r.1 = c.1 then (if r.2 = c.2 then 1 else 0)
    else if c.1.1 + 1 = r.1.1 then (if r.2 = c.2 then -1 else 0)
    else 0

theorem companionSchurB4_def (d N : ℕ) :
    companionSchurB4 d N = Matrix.of fun r c ↦
      if r.1 = c.1 then (if r.2 = c.2 then 1 else 0)
      else if c.1.1 + 1 = r.1.1 then (if r.2 = c.2 then -1 else 0)
      else 0 := rfl

@[simp, grind =]
theorem companionSchurB4_apply (d N : ℕ) (r c : Fin d × Fin N) :
    companionSchurB4 d N r c =
      if r.1 = c.1 then (if r.2 = c.2 then 1 else 0)
      else if c.1.1 + 1 = r.1.1 then (if r.2 = c.2 then -1 else 0)
      else 0 := rfl

/-- Schur complement `(I - J) / B₁ = B₄ - B₃ B₁⁻¹ B₂` of the top-left block `B₁`. -/
noncomputable def companionSchurComplement {d N : ℕ}
    (B : Fin (d + 1) → Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin d × Fin N) (Fin d × Fin N) ℝ :=
  companionSchurB4 d N - companionSchurB3 d N * (companionSchurB1 B)⁻¹ * companionSchurB2 B

theorem companionSchurComplement_def {d N : ℕ}
    (B : Fin (d + 1) → Matrix (Fin N) (Fin N) ℝ) :
    companionSchurComplement B =
      companionSchurB4 d N -
        companionSchurB3 d N * (companionSchurB1 B)⁻¹ * companionSchurB2 B := rfl

/-- Exact `2 × 2` block partition of `I - blockCompanion B` under `blockCompanionSubEquiv`. -/
theorem submatrix_one_sub_blockCompanion_eq_fromBlocks {d N : ℕ}
    (B : Fin (d + 1) → Matrix (Fin N) (Fin N) ℝ) :
    ((1 : Matrix (Fin (d + 1) × Fin N) (Fin (d + 1) × Fin N) ℝ) - blockCompanion B).submatrix
        (blockCompanionSubEquiv d N).symm (blockCompanionSubEquiv d N).symm =
      Matrix.fromBlocks (companionSchurB1 B) (companionSchurB2 B)
        (companionSchurB3 d N) (companionSchurB4 d N) := by
  ext r c
  rcases r with i | ⟨m, i⟩ <;> rcases c with j | ⟨n, j⟩
  · simp [Matrix.sub_apply, Matrix.one_apply, blockCompanion_apply]
  · have hne : (0 : Fin (d + 1)) ≠ n.succ := (Fin.succ_ne_zero n).symm
    simp [Matrix.sub_apply, blockCompanion_apply, hne]
  · have hne : m.succ ≠ (0 : Fin (d + 1)) := Fin.succ_ne_zero m
    simp only [Matrix.submatrix_apply, blockCompanionSubEquiv_symm_inr,
      blockCompanionSubEquiv_symm_inl, Matrix.sub_apply, Matrix.one_apply,
      blockCompanion_apply, Matrix.fromBlocks_apply₂₁, companionSchurB3_apply,
      Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_right_cancel_iff]
    have h0 : ((m.succ, i) : Fin (d + 1) × Fin N) ≠ (0, j) := fun h ↦ hne (congrArg Prod.fst h)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0), zero_sub]
    by_cases hm0 : m.1 = 0
    · by_cases hij : i = j <;> simp [hm0, hij]
    · have hm0' : (0 : ℕ) ≠ m.1 := Ne.symm hm0
      simp [hm0, hm0']
  · simp only [Matrix.submatrix_apply, blockCompanionSubEquiv_symm_inr, Matrix.sub_apply,
      Matrix.one_apply, blockCompanion_apply, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte, Nat.add_right_cancel_iff, Matrix.fromBlocks_apply₂₂,
      companionSchurB4_apply]
    by_cases hmn : m = n
    · subst hmn
      simp
    · have hmn' : ((m.succ, i) : Fin (d + 1) × Fin N) ≠ (n.succ, j) := fun h ↦
        hmn (Fin.succ_inj.mp (congrArg Prod.fst h))
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmn'), zero_sub,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hmn)]
      by_cases hadj : n.1 + 1 = m.1 <;> by_cases hij : i = j <;> simp [hadj, hij]

/-- Invertibility of the top-left block `B₁ = I - B 0` under the subcritical row-sum bound. -/
theorem isUnit_companionSchurB1_of_sum_abs_lt_one {d N : ℕ}
    (B : Fin (d + 1) → Matrix (Fin N) (Fin N) ℝ)
    (hrow : ∀ i : Fin N, ∑ l : Fin (d + 1), ∑ j : Fin N, |B l i j| < 1) :
    IsUnit (companionSchurB1 B) := by
  have hB0 : ∀ i : Fin N, ∑ l : Fin 1, ∑ j : Fin N, |(fun _ : Fin 1 ↦ B 0) l i j| < 1 :=
    fun i ↦ by
      rw [Fin.sum_univ_one]
      have hle : ∑ j : Fin N, |B 0 i j| ≤
          ∑ l : Fin (d + 1), ∑ j : Fin N, |B l i j| := by
        rw [Fin.sum_univ_succ]
        exact le_add_of_nonneg_right
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      exact hle.trans_lt (hrow i)
  have hsum : (∑ _ : Fin 1, B 0) = B 0 := Fin.sum_univ_one _
  rw [companionSchurB1_def, ← hsum]
  exact isUnit_one_sub_sum_blocks_of_sum_abs_lt_one (fun _ : Fin 1 ↦ B 0) hB0

/-- Invertibility of the Schur complement `companionSchurComplement B` whenever `B₁` and
`I - blockCompanion B` are invertible. -/
theorem isUnit_companionSchurComplement {d N : ℕ}
    (B : Fin (d + 1) → Matrix (Fin N) (Fin N) ℝ)
    (hB1 : IsUnit (companionSchurB1 B))
    (hJ : IsUnit ((1 : Matrix (Fin (d + 1) × Fin N) (Fin (d + 1) × Fin N) ℝ) -
      blockCompanion B)) :
    IsUnit (companionSchurComplement B) := by
  let _ : Invertible (companionSchurB1 B) := hB1.invertible
  have hblk := submatrix_one_sub_blockCompanion_eq_fromBlocks B
  have hsubU : IsUnit (((1 : Matrix (Fin (d + 1) × Fin N) (Fin (d + 1) × Fin N) ℝ) -
      blockCompanion B).submatrix
      (blockCompanionSubEquiv d N).symm (blockCompanionSubEquiv d N).symm) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_submatrix_equiv_self]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hJ
  rw [hblk, Matrix.isUnit_fromBlocks_iff_of_invertible₁₁] at hsubU
  simpa only [companionSchurComplement_def, Matrix.invOf_eq_nonsing_inv] using hsubU

/-- **Schur-complement block inverse formula** for `(I - blockCompanion B)⁻¹`:
under `blockCompanionSubEquiv`, `(I - blockCompanion B)⁻¹` equals the `2 × 2` block inverse in
terms of `B₁⁻¹` and `S⁻¹` where `S = companionSchurComplement B`. -/
theorem inv_one_sub_blockCompanion_eq_fromBlocks {d N : ℕ}
    (B : Fin (d + 1) → Matrix (Fin N) (Fin N) ℝ)
    (hB1 : IsUnit (companionSchurB1 B))
    (hJ : IsUnit ((1 : Matrix (Fin (d + 1) × Fin N) (Fin (d + 1) × Fin N) ℝ) -
      blockCompanion B)) :
    let S := companionSchurComplement B
    ((1 : Matrix (Fin (d + 1) × Fin N) (Fin (d + 1) × Fin N) ℝ) -
        blockCompanion B)⁻¹.submatrix
        (blockCompanionSubEquiv d N).symm (blockCompanionSubEquiv d N).symm =
      Matrix.fromBlocks
        ((companionSchurB1 B)⁻¹ +
          (companionSchurB1 B)⁻¹ * companionSchurB2 B * S⁻¹ *
            companionSchurB3 d N * (companionSchurB1 B)⁻¹)
        (-((companionSchurB1 B)⁻¹ * companionSchurB2 B * S⁻¹))
        (-(S⁻¹ * companionSchurB3 d N * (companionSchurB1 B)⁻¹))
        S⁻¹ := by
  intro S
  have hS : IsUnit S := isUnit_companionSchurComplement B hB1 hJ
  let _ : Invertible (companionSchurB1 B) := hB1.invertible
  have hS' : IsUnit (companionSchurB4 d N -
      companionSchurB3 d N * ⅟(companionSchurB1 B) * companionSchurB2 B) := by
    simpa only [Matrix.invOf_eq_nonsing_inv, ← companionSchurComplement_def] using hS
  let _ : Invertible (companionSchurB4 d N -
      companionSchurB3 d N * ⅟(companionSchurB1 B) * companionSchurB2 B) := hS'.invertible
  let _ : Invertible (Matrix.fromBlocks (companionSchurB1 B) (companionSchurB2 B)
      (companionSchurB3 d N) (companionSchurB4 d N)) :=
    Matrix.fromBlocks₁₁Invertible (companionSchurB1 B) (companionSchurB2 B)
      (companionSchurB3 d N) (companionSchurB4 d N)
  have hblk := submatrix_one_sub_blockCompanion_eq_fromBlocks B
  have hsub_inv : (((1 : Matrix (Fin (d + 1) × Fin N) (Fin (d + 1) × Fin N) ℝ) -
      blockCompanion B)⁻¹).submatrix
      (blockCompanionSubEquiv d N).symm (blockCompanionSubEquiv d N).symm =
      (Matrix.fromBlocks (companionSchurB1 B) (companionSchurB2 B)
        (companionSchurB3 d N) (companionSchurB4 d N))⁻¹ := by
    rw [← hblk]
    refine (Matrix.inv_eq_right_inv ?_).symm
    rw [Matrix.submatrix_mul_equiv _ _ _ (blockCompanionSubEquiv d N).symm _,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hJ),
      Matrix.submatrix_one_equiv]
  rw [hsub_inv, ← Matrix.invOf_eq_nonsing_inv, Matrix.invOf_fromBlocks₁₁_eq]
  simp only [Matrix.invOf_eq_nonsing_inv, S, companionSchurComplement_def]

/-! ### 4. Companion fixed points and global asymptotic convergence -/

/-- Exact matrix-vector action of `I - blockCompanion B` on a constant-across-blocks vector
`blockConstantVec d p`: only the `0`-th block survives, equaling `(I - ∑ l, B l) *ᵥ p`. -/
theorem one_sub_blockCompanion_mulVec_blockConstantVec {d N : ℕ}
    (B : Fin d → Matrix (Fin N) (Fin N) ℝ) (p : Fin N → ℝ) :
    ((1 : Matrix (Fin d × Fin N) (Fin d × Fin N) ℝ) - blockCompanion B) *ᵥ
        blockConstantVec d p =
      headBlockVec (((1 : Matrix (Fin N) (Fin N) ℝ) - ∑ l : Fin d, B l) *ᵥ p) := by
  ext ⟨k, i⟩
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
  by_cases hk0 : k.1 = 0
  · have hsum : (blockCompanion B *ᵥ blockConstantVec d p) (k, i) =
        ((∑ l : Fin d, B l) *ᵥ p) i := by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      simp only [blockCompanion_apply, hk0, ↓reduceIte, blockConstantVec_apply, Matrix.mulVec,
        dotProduct, Matrix.sum_apply, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hsum, blockConstantVec_apply, headBlockVec_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd hk0 h), Matrix.sub_mulVec, Matrix.one_mulVec,
      Pi.sub_apply]
  · rw [blockCompanion_mulVec_of_ne_zero B (blockConstantVec d p) hk0 i,
      blockConstantVec_apply, blockConstantVec_apply, sub_self, headBlockVec_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hk0)]

/-- Closed-form inverse action `(I - blockCompanion B)⁻¹ *ᵥ headBlockVec b =
blockConstantVec d ((I - ∑ l, B l)⁻¹ *ᵥ b)`. -/
theorem inv_one_sub_blockCompanion_mulVec_headBlockVec {d N : ℕ}
    (B : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (hJ : IsUnit ((1 : Matrix (Fin d × Fin N) (Fin d × Fin N) ℝ) - blockCompanion B))
    (hS : IsUnit ((1 : Matrix (Fin N) (Fin N) ℝ) - ∑ l : Fin d, B l)) (b : Fin N → ℝ) :
    ((1 : Matrix (Fin d × Fin N) (Fin d × Fin N) ℝ) - blockCompanion B)⁻¹ *ᵥ headBlockVec b =
      blockConstantVec d (((1 : Matrix (Fin N) (Fin N) ℝ) - ∑ l : Fin d, B l)⁻¹ *ᵥ b) := by
  have hmul : ((1 : Matrix (Fin d × Fin N) (Fin d × Fin N) ℝ) - blockCompanion B) *ᵥ
      blockConstantVec d (((1 : Matrix (Fin N) (Fin N) ℝ) - ∑ l : Fin d, B l)⁻¹ *ᵥ b) =
      headBlockVec b := by
    rw [one_sub_blockCompanion_mulVec_blockConstantVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS), Matrix.one_mulVec]
  calc ((1 : Matrix (Fin d × Fin N) (Fin d × Fin N) ℝ) - blockCompanion B)⁻¹ *ᵥ headBlockVec b
      = (((1 : Matrix (Fin d × Fin N) (Fin d × Fin N) ℝ) - blockCompanion B)⁻¹ *
          ((1 : Matrix (Fin d × Fin N) (Fin d × Fin N) ℝ) - blockCompanion B)) *ᵥ
          blockConstantVec d (((1 : Matrix (Fin N) (Fin N) ℝ) - ∑ l : Fin d, B l)⁻¹ *ᵥ b) := by
          rw [← Matrix.mulVec_mulVec, hmul]
    _ = blockConstantVec d (((1 : Matrix (Fin N) (Fin N) ℝ) - ∑ l : Fin d, B l)⁻¹ *ᵥ b) := by
          rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hJ),
            Matrix.one_mulVec]

/-- Uniqueness of the fixed point of `x ↦ blockCompanion B *ᵥ x + headBlockVec b`. -/
theorem eq_blockConstantVec_of_blockCompanion_fixedPt {d N : ℕ}
    (B : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (hrow : ∀ i : Fin N, ∑ l : Fin d, ∑ j : Fin N, |B l i j| < 1)
    {b : Fin N → ℝ} {x : (Fin d × Fin N) → ℝ}
    (hx : x = blockCompanion B *ᵥ x + headBlockVec b) :
    x = blockConstantVec d (((1 : Matrix (Fin N) (Fin N) ℝ) - ∑ l : Fin d, B l)⁻¹ *ᵥ b) := by
  have hJ := isUnit_one_sub_blockCompanion_of_sum_abs_lt_one B hrow
  have hS := isUnit_one_sub_sum_blocks_of_sum_abs_lt_one B hrow
  have h1 : ((1 : Matrix (Fin d × Fin N) (Fin d × Fin N) ℝ) - blockCompanion B) *ᵥ x =
      headBlockVec b := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    ext r
    have hxr := congrFun hx r
    simp only [Pi.sub_apply, Pi.add_apply] at hxr ⊢
    linarith
  calc x = (((1 : Matrix (Fin d × Fin N) (Fin d × Fin N) ℝ) - blockCompanion B)⁻¹ *
          ((1 : Matrix (Fin d × Fin N) (Fin d × Fin N) ℝ) - blockCompanion B)) *ᵥ x := by
        rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hJ), Matrix.one_mulVec]
    _ = ((1 : Matrix (Fin d × Fin N) (Fin d × Fin N) ℝ) - blockCompanion B)⁻¹ *ᵥ
          headBlockVec b := by
        rw [← Matrix.mulVec_mulVec, h1]
    _ = blockConstantVec d (((1 : Matrix (Fin N) (Fin N) ℝ) - ∑ l : Fin d, B l)⁻¹ *ᵥ b) :=
        inv_one_sub_blockCompanion_mulVec_headBlockVec B hJ hS b

/-- **Global asymptotic stability** for the companion affine recurrence
`x (t + 1) = blockCompanion B *ᵥ x t + f t` when `f t → headBlockVec b`. -/
theorem tendsto_blockCompanion_affine {d N : ℕ} (B : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (hrow : ∀ i : Fin N, ∑ l : Fin d, ∑ j : Fin N, |B l i j| < 1)
    {x f : ℕ → (Fin d × Fin N) → ℝ}
    (hrec : ∀ t, x (t + 1) = blockCompanion B *ᵥ x t + f t)
    {b : Fin N → ℝ} (hf : Tendsto f atTop (𝓝 (headBlockVec b))) :
    Tendsto x atTop
      (𝓝 (blockConstantVec d (((1 : Matrix (Fin N) (Fin N) ℝ) - ∑ l : Fin d, B l)⁻¹ *ᵥ b))) := by
  have hρ := perronRoot_blockCompanion_lt_one B hrow
  have hJ := isUnit_one_sub_blockCompanion_of_sum_abs_lt_one B hrow
  have hS := isUnit_one_sub_sum_blocks_of_sum_abs_lt_one B hrow
  simpa only [inv_one_sub_blockCompanion_mulVec_headBlockVec B hJ hS b] using
    Matrix.tendsto_affine_recurrence_of_perronRoot_lt_one hρ hrec hf

/-- Shifted-time global convergence for `x (t + 1) = blockCompanion B *ᵥ x t + headBlockVec b`
valid for all `t ≥ t₀`. -/
theorem tendsto_blockCompanion_affine_from {d N : ℕ} (B : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (hrow : ∀ i : Fin N, ∑ l : Fin d, ∑ j : Fin N, |B l i j| < 1)
    {t₀ : ℕ} {x : ℕ → (Fin d × Fin N) → ℝ} {b : Fin N → ℝ}
    (hrec : ∀ t, t₀ ≤ t → x (t + 1) = blockCompanion B *ᵥ x t + headBlockVec b) :
    Tendsto x atTop
      (𝓝 (blockConstantVec d (((1 : Matrix (Fin N) (Fin N) ℝ) - ∑ l : Fin d, B l)⁻¹ *ᵥ b))) := by
  have hshift : ∀ k : ℕ, x (k + 1 + t₀) = blockCompanion B *ᵥ x (k + t₀) + headBlockVec b :=
    fun k ↦ by
      rw [Nat.add_right_comm k 1 t₀]
      exact hrec (k + t₀) (Nat.le_add_left t₀ k)
  exact (tendsto_add_atTop_iff_nat t₀).mp
    (tendsto_blockCompanion_affine B hrow hshift tendsto_const_nhds)

end Papers.arxiv_2608_10491
