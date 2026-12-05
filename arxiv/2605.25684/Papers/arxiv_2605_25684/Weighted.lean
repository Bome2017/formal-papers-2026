module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Santacreu, Pablo Sevilla-Peris,
   "Transference of ergodic properties of operators via matrix actions", arXiv:2605.25684,
   https://arxiv.org/abs/2605.25684v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_25684.Ergodic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Weighted Summability Matrices, Explicit Inverses, and Asymptotic Sum Bounds

This module provides general positive-weight probability matrices $M_w$, their explicit bidiagonal
triangular inverses $M_w^{-1}$, the power-weighted family $M_p$, the exponential matrix $M_{\exp}$,
and two-sided asymptotic bounds for the partial power sums $S(n, p)$ from Section 5 of Daniel
Santacreu and Pablo Sevilla-Peris, *"Transference of ergodic properties of operators via matrix
actions"* (`arXiv:2605.25684v1`).

## Main declarations

* **General weighted probability matrices and inverses**: `weightedSum`, `weightedProbMatrix`,
  `weightedProbMatrix_def`, `weightedProbInv`, `weightedProbInv_def`,
  `isProbabilityMatrix_weightedProbMatrix`, `isTriangleMatrix_weightedProbMatrix`,
  `triMatrixInv_weightedProbMatrix_eq`, `triMatrixMul_weightedProbMatrix_inv`.
* **Power and exponential matrices**: `powerSum`, `powerSum_zero`, `powerSum_succ`,
  `powerWeight_pos`, `powerMatrix` ($M_p$), `powerMatrix_zero_eq_cesaroMatrix`,
  `isProbabilityMatrix_powerMatrix`,
  `isTriangleMatrix_powerMatrix`, `triMatrixInv_powerMatrix_eq`, `expSum`, `expSum_zero`,
  `expSum_succ`, `expWeight_pos`, `expMatrix` ($M_{\exp}$), `isProbabilityMatrix_expMatrix`,
  `isTriangleMatrix_expMatrix`, `triMatrixInv_expMatrix_eq`, `expSum_succ_eq`, `expSum_lt`,
  `tendsto_inv_expSum`.
* **Asymptotics of partial power sums**: `powerSum_bounds`, `tendsto_inv_powerSum_of_neg_one_le`.

## Source correspondence

* **Section 5** (*Variants of classical notions*, `SantacreuSevilla_final.tex` lines 727–885):
  - Matrices $M_p$, $M_{\exp}$ and Remark `aretino`: `powerMatrix`, `expMatrix`,
    `triMatrixInv_powerMatrix_eq`, `triMatrixInv_expMatrix_eq`.
  - Remark `heiland`: `powerSum_bounds`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2605_25684

section WeightedMatrices

/-- Partial sum `S(n + 1, w) = ∑_{i=0}^n w i` of a real weight sequence `w : ℕ → ℝ`. -/
def weightedSum (w : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range (n + 1), w i

/-- Definitional unfolding of `weightedSum`. -/
theorem weightedSum_def (w : ℕ → ℝ) (n : ℕ) :
    weightedSum w n = ∑ i ∈ Finset.range (n + 1), w i := rfl

@[simp] theorem weightedSum_zero (w : ℕ → ℝ) : weightedSum w 0 = w 0 := by
  simp [weightedSum]

theorem weightedSum_succ (w : ℕ → ℝ) (n : ℕ) :
    weightedSum w (n + 1) = weightedSum w n + w (n + 1) := by
  rw [weightedSum, Finset.sum_range_succ, weightedSum]

theorem weightedSum_pos {w : ℕ → ℝ} (hw : ∀ k, 0 < w k) (n : ℕ) : 0 < weightedSum w n :=
  Finset.sum_pos (fun k _ ↦ hw k) ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ n)⟩

theorem weightedSum_const_one (n : ℕ) : weightedSum (fun _ ↦ (1 : ℝ)) n = n + 1 := by
  simp [weightedSum]

/-- Lower-triangular weighted probability matrix `M_w` with `M_w n k = w k / S(n + 1, w)` for
`k ≤ n` and `0` otherwise. -/
noncomputable def weightedProbMatrix {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ) (n k : ℕ) : 𝕜 :=
  if k ≤ n then ((w k / weightedSum w n : ℝ) : 𝕜) else 0

/-- Definitional unfolding of `weightedProbMatrix`. -/
theorem weightedProbMatrix_def {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ) (n k : ℕ) :
    (weightedProbMatrix w n k : 𝕜) =
      if k ≤ n then ((w k / weightedSum w n : ℝ) : 𝕜) else 0 := rfl

/-- Explicit bidiagonal inverse `M_w⁻¹` of `weightedProbMatrix w`. -/
noncomputable def weightedProbInv {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ) (n k : ℕ) : 𝕜 :=
  if k = n then ((weightedSum w n / w n : ℝ) : 𝕜)
  else if n = k + 1 then ((-(weightedSum w k / w (k + 1)) : ℝ) : 𝕜)
  else 0

/-- Definitional unfolding of `weightedProbInv`. -/
theorem weightedProbInv_def {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ) (n k : ℕ) :
    (weightedProbInv w n k : 𝕜) =
      if k = n then ((weightedSum w n / w n : ℝ) : 𝕜)
      else if n = k + 1 then ((-(weightedSum w k / w (k + 1)) : ℝ) : 𝕜)
      else 0 := rfl

theorem isLowerTriangularMatrix_weightedProbInv {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ) :
    SequenceSpace.IsLowerTriangularMatrix (weightedProbInv (𝕜 := 𝕜) w) :=
  (SequenceSpace.isLowerTriangularMatrix_def _).2 fun n k hnk ↦ by
    simp [weightedProbInv, show k ≠ n by omega, show n ≠ k + 1 by omega]

/-- Every positive weight sequence generates a probability matrix `weightedProbMatrix w`. -/
theorem isProbabilityMatrix_weightedProbMatrix {𝕜 : Type*} [RCLike 𝕜]
    {w : ℕ → ℝ} (hw : ∀ k, 0 < w k) :
    IsProbabilityMatrix (weightedProbMatrix (𝕜 := 𝕜) w) where
  lowerTriangular := (SequenceSpace.isLowerTriangularMatrix_def _).2 fun n k hnk ↦ by
    simp [weightedProbMatrix, not_le.2 hnk]
  nonneg_real n k := by
    by_cases h : k ≤ n
    · rw [weightedProbMatrix, ite_eq_left h, RCLike.ofReal_re, RCLike.ofReal_im]
      exact ⟨div_nonneg (hw k).le (weightedSum_pos hw n).le, rfl⟩
    · simp [weightedProbMatrix, h]
  row_sum_one n := by
    have hsum : ∑ i ∈ Finset.range (n + 1), (weightedProbMatrix (𝕜 := 𝕜) w n i : 𝕜) =
        ((∑ i ∈ Finset.range (n + 1), w i / weightedSum w n : ℝ) : 𝕜) := by
      rw [RCLike.ofReal_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [weightedProbMatrix, Nat.le_of_lt_succ (Finset.mem_range.1 hi)]
    rw [hsum, ← Finset.sum_div, ← weightedSum_def, div_self (weightedSum_pos hw n).ne',
      RCLike.ofReal_one]

/-- Every positive weight sequence generates a triangle matrix `weightedProbMatrix w`. -/
theorem isTriangleMatrix_weightedProbMatrix {𝕜 : Type*} [RCLike 𝕜]
    {w : ℕ → ℝ} (hw : ∀ k, 0 < w k) :
    SequenceSpace.IsTriangleMatrix (weightedProbMatrix (𝕜 := 𝕜) w) :=
  (SequenceSpace.isTriangleMatrix_def _).2
    ⟨(isProbabilityMatrix_weightedProbMatrix hw).lowerTriangular, fun n ↦ by
      simp only [weightedProbMatrix, le_refl, ↓reduceIte, ne_eq, RCLike.ofReal_eq_zero]
      exact div_ne_zero (hw n).ne' (weightedSum_pos hw n).ne'⟩

theorem triMatrixMul_weightedProbInv_left {𝕜 : Type*} [RCLike 𝕜]
    {w : ℕ → ℝ} (hw : ∀ k, 0 < w k) :
    SequenceSpace.triMatrixMul (weightedProbInv (𝕜 := 𝕜) w) (weightedProbMatrix w) =
      SequenceSpace.idMatrix := by
  ext n k
  rw [SequenceSpace.triMatrixMul_apply]
  by_cases hkn : k ≤ n
  · rcases eq_or_lt_of_le hkn with rfl | hlt
    · rw [Finset.sum_eq_single k]
      · simp only [weightedProbInv, ↓reduceIte, weightedProbMatrix, le_refl, ← RCLike.ofReal_mul,
          SequenceSpace.idMatrix_apply]
        rw [div_mul_div_cancel₀ (hw k).ne', div_self (weightedSum_pos hw k).ne', RCLike.ofReal_one]
      · intro j hj _
        have hjn : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
        rw [weightedProbMatrix_def, ite_eq_right (by omega), mul_zero]
      · intro hk; exact (hk (Finset.mem_range.2 (Nat.lt_succ_self k))).elim
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hkm : k ≤ m := by omega
      have hsub : ∑ j ∈ Finset.range (m + 2),
          (weightedProbInv (𝕜 := 𝕜) w (m + 1) j : 𝕜) * weightedProbMatrix w j k =
          (weightedProbInv (𝕜 := 𝕜) w (m + 1) m : 𝕜) * weightedProbMatrix w m k +
            (weightedProbInv (𝕜 := 𝕜) w (m + 1) (m + 1) : 𝕜) * weightedProbMatrix w (m + 1) k := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hzero : ∑ j ∈ Finset.range m,
            (weightedProbInv (𝕜 := 𝕜) w (m + 1) j : 𝕜) * weightedProbMatrix w j k = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hjm : j < m := Finset.mem_range.1 hj
            rw [weightedProbInv_def, ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]
        rw [hzero, zero_add]
      rw [hsub]
      simp only [weightedProbInv, show m ≠ m + 1 by omega, ↓reduceIte, weightedProbMatrix, hkm,
        hkn, ← RCLike.ofReal_mul, ← RCLike.ofReal_add, SequenceSpace.idMatrix_apply,
        show ¬ (m + 1 = k) by omega, RCLike.ofReal_eq_zero]
      field_simp [(hw (m + 1)).ne', (weightedSum_pos hw m).ne', (weightedSum_pos hw (m + 1)).ne']
      ring
  · have hzero : ∑ j ∈ Finset.range (n + 1),
        (weightedProbInv (𝕜 := 𝕜) w n j : 𝕜) * weightedProbMatrix w j k = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
        rw [weightedProbMatrix_def, ite_eq_right (by omega), mul_zero]
    rw [hzero]
    simp [SequenceSpace.idMatrix_apply, show n ≠ k by omega]

/-- Explicit triangular inverse of `weightedProbMatrix w` (`Remark aretino`). -/
theorem triMatrixInv_weightedProbMatrix_eq {𝕜 : Type*} [RCLike 𝕜]
    {w : ℕ → ℝ} (hw : ∀ k, 0 < w k) :
    SequenceSpace.triMatrixInv (weightedProbMatrix (𝕜 := 𝕜) w) = weightedProbInv w := by
  have hTri := isTriangleMatrix_weightedProbMatrix (𝕜 := 𝕜) hw
  have hAtri := ((SequenceSpace.isTriangleMatrix_def _).1 hTri).1
  have hInvTri := ((SequenceSpace.isTriangleMatrix_def _).1 hTri.triMatrixInv_isTriangleMatrix).1
  calc SequenceSpace.triMatrixInv (weightedProbMatrix (𝕜 := 𝕜) w)
      = SequenceSpace.triMatrixMul SequenceSpace.idMatrix
          (SequenceSpace.triMatrixInv (weightedProbMatrix (𝕜 := 𝕜) w)) := by
          rw [SequenceSpace.triMatrixMul_id_left]
    _ = SequenceSpace.triMatrixMul
          (SequenceSpace.triMatrixMul (weightedProbInv (𝕜 := 𝕜) w) (weightedProbMatrix w))
          (SequenceSpace.triMatrixInv (weightedProbMatrix (𝕜 := 𝕜) w)) := by
          rw [triMatrixMul_weightedProbInv_left hw]
    _ = SequenceSpace.triMatrixMul (weightedProbInv (𝕜 := 𝕜) w)
          (SequenceSpace.triMatrixMul (weightedProbMatrix (𝕜 := 𝕜) w)
            (SequenceSpace.triMatrixInv (weightedProbMatrix (𝕜 := 𝕜) w))) :=
          SequenceSpace.triMatrixMul_assoc hAtri
    _ = weightedProbInv (𝕜 := 𝕜) w := by
          rw [hTri.triMatrixMul_triMatrixInv_right,
            (isLowerTriangularMatrix_weightedProbInv w).triMatrixMul_id_right]

/-- Entrywise formula for `M_v M_w⁻¹` for any two positive weight sequences `v, w`. -/
theorem triMatrixMul_weightedProbMatrix_inv {𝕜 : Type*} [RCLike 𝕜]
    {v w : ℕ → ℝ} (hv : ∀ k, 0 < v k) (hw : ∀ k, 0 < w k) (n k : ℕ) :
    SequenceSpace.triMatrixMul (weightedProbMatrix (𝕜 := 𝕜) v)
        (SequenceSpace.triMatrixInv (weightedProbMatrix w)) n k =
      if k < n then
        (((weightedSum w k / weightedSum v n) * (v k / w k - v (k + 1) / w (k + 1)) : ℝ) : 𝕜)
      else if k = n then
        (((weightedSum w n / weightedSum v n) * (v n / w n) : ℝ) : 𝕜)
      else 0 := by
  rw [triMatrixInv_weightedProbMatrix_eq hw, SequenceSpace.triMatrixMul_apply]
  by_cases hkn : k < n
  · rw [ite_eq_left hkn]
    have hk1 : k + 1 ≤ n := hkn
    have hsum : ∑ j ∈ Finset.range (n + 1),
        (weightedProbMatrix (𝕜 := 𝕜) v n j : 𝕜) * weightedProbInv w j k =
        (weightedProbMatrix (𝕜 := 𝕜) v n k : 𝕜) * weightedProbInv w k k +
          (weightedProbMatrix (𝕜 := 𝕜) v n (k + 1) : 𝕜) * weightedProbInv w (k + 1) k := by
      have h1 : k ∈ Finset.range (n + 1) := Finset.mem_range.2 (by omega)
      have h2 : k + 1 ∈ (Finset.range (n + 1)).erase k :=
        Finset.mem_erase.2 ⟨by omega, Finset.mem_range.2 (by omega)⟩
      rw [← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ h2]
      have hzero : ∑ j ∈ ((Finset.range (n + 1)).erase k).erase (k + 1),
          (weightedProbMatrix (𝕜 := 𝕜) v n j : 𝕜) * weightedProbInv w j k = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [Finset.mem_erase, Finset.mem_erase] at hj
          rw [weightedProbInv_def, ite_eq_right hj.2.1.symm, ite_eq_right hj.1, mul_zero]
      rw [hzero, add_zero]
    rw [hsum]
    simp only [weightedProbMatrix, hkn.le, ↓reduceIte, hk1, weightedProbInv,
      show ¬ (k = k + 1) by omega, ← RCLike.ofReal_mul, ← RCLike.ofReal_add]
    congr 1
    field_simp [(weightedSum_pos hv n).ne', (hw k).ne', (hw (k + 1)).ne']
    ring
  · rw [ite_eq_right hkn]
    by_cases heq : k = n
    · subst heq
      rw [ite_eq_left rfl, Finset.sum_eq_single k]
      · simp only [weightedProbMatrix, le_refl, ↓reduceIte, weightedProbInv, ← RCLike.ofReal_mul]
        congr 1
        field_simp [(weightedSum_pos hv k).ne', (hw k).ne']
      · intro j hj hjk
        have hjk' : j < k := lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.1 hj)) hjk
        rw [weightedProbInv_def, ite_eq_right hjk.symm, ite_eq_right (by omega), mul_zero]
      · intro hk; exact (hk (Finset.mem_range.2 (Nat.lt_succ_self k))).elim
    · rw [ite_eq_right heq]
      exact Finset.sum_eq_zero fun j hj ↦ by
        have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
        rw [weightedProbInv_def, ite_eq_right (by omega), ite_eq_right (by omega), mul_zero]

end WeightedMatrices

section PowerAndExpMatrices

/-- Partial power sum `S(n + 1, p) = ∑_{i=1}^{n+1} i^p`. -/
noncomputable def powerSum (n : ℕ) (p : ℝ) : ℝ :=
  weightedSum (fun k ↦ (k + 1 : ℝ) ^ p) n

/-- Definitional unfolding of `powerSum`. -/
theorem powerSum_def (n : ℕ) (p : ℝ) :
    powerSum n p = ∑ i ∈ Finset.range (n + 1), (i + 1 : ℝ) ^ p := rfl

@[simp] theorem powerSum_zero (p : ℝ) : powerSum 0 p = 1 := by
  simp [powerSum, weightedSum]

theorem powerSum_zero_eq (n : ℕ) : powerSum n 0 = n + 1 := by
  simp [powerSum, weightedSum]

theorem powerSum_succ (n : ℕ) (p : ℝ) :
    powerSum (n + 1) p = powerSum n p + (n + 2 : ℝ) ^ p := by
  rw [powerSum, weightedSum_succ, ← powerSum]
  push_cast
  ring_nf

theorem powerWeight_pos (p : ℝ) (k : ℕ) : 0 < (k + 1 : ℝ) ^ p :=
  Real.rpow_pos_of_pos (by positivity) p

theorem powerSum_pos (n : ℕ) (p : ℝ) : 0 < powerSum n p :=
  weightedSum_pos (powerWeight_pos p) n

/-- Power-weighted probability matrix `M_p` with `M_p n k = (k + 1)^p / S(n + 1, p)` for `k ≤ n`
and `0` elsewhere (`\eqref{marais}`). -/
noncomputable def powerMatrix {𝕜 : Type*} [RCLike 𝕜] (p : ℝ) (n k : ℕ) : 𝕜 :=
  weightedProbMatrix (fun j ↦ (j + 1 : ℝ) ^ p) n k

/-- Definitional unfolding of `powerMatrix`. -/
theorem powerMatrix_def {𝕜 : Type*} [RCLike 𝕜] (p : ℝ) (n k : ℕ) :
    (powerMatrix p n k : 𝕜) =
      if k ≤ n then (((k + 1 : ℝ) ^ p / powerSum n p : ℝ) : 𝕜) else 0 := rfl

/-- For `p = 0`, `powerMatrix 0` coincides with the Cesàro matrix `cesaroMatrix`. -/
theorem powerMatrix_zero_eq_cesaroMatrix {𝕜 : Type*} [RCLike 𝕜] :
    (powerMatrix (𝕜 := 𝕜) 0) = cesaroMatrix := by
  ext n k
  by_cases hkn : k ≤ n
  · rw [powerMatrix_def, ite_eq_left hkn, cesaroMatrix_apply, ite_eq_left hkn, Real.rpow_zero,
      one_div, powerSum_zero_eq]
    simp
  · rw [powerMatrix_def, ite_eq_right hkn, cesaroMatrix_apply, ite_eq_right hkn]

/-- For `p = 0`, `powerMatrix 0` equals `weightedProbMatrix (fun _ ↦ 1)`. -/
theorem powerMatrix_zero_eq_weightedProbMatrix {𝕜 : Type*} [RCLike 𝕜] :
    (powerMatrix (𝕜 := 𝕜) 0) = weightedProbMatrix (fun _ ↦ 1) := by
  ext n k
  by_cases hkn : k ≤ n
  · rw [powerMatrix_def, ite_eq_left hkn, weightedProbMatrix_def, ite_eq_left hkn, Real.rpow_zero,
      powerSum_zero_eq, weightedSum_const_one]
  · rw [powerMatrix_def, ite_eq_right hkn, weightedProbMatrix_def, ite_eq_right hkn]

/-- For every `p : ℝ`, `powerMatrix p` is a probability matrix. -/
theorem isProbabilityMatrix_powerMatrix {𝕜 : Type*} [RCLike 𝕜] (p : ℝ) :
    IsProbabilityMatrix (powerMatrix (𝕜 := 𝕜) p) :=
  isProbabilityMatrix_weightedProbMatrix (powerWeight_pos p)

/-- For every `p : ℝ`, `powerMatrix p` is a triangle matrix. -/
theorem isTriangleMatrix_powerMatrix {𝕜 : Type*} [RCLike 𝕜] (p : ℝ) :
    SequenceSpace.IsTriangleMatrix (powerMatrix (𝕜 := 𝕜) p) :=
  isTriangleMatrix_weightedProbMatrix (powerWeight_pos p)

/-- Explicit bidiagonal inverse of `powerMatrix p` (`Remark aretino`). -/
theorem triMatrixInv_powerMatrix_eq {𝕜 : Type*} [RCLike 𝕜] (p : ℝ) :
    SequenceSpace.triMatrixInv (powerMatrix (𝕜 := 𝕜) p) =
      weightedProbInv (fun j ↦ (j + 1 : ℝ) ^ p) :=
  triMatrixInv_weightedProbMatrix_eq (powerWeight_pos p)

/-- Partial exponential sum `S(n + 1, exp) = ∑_{i=1}^{n+1} e^i`. -/
noncomputable def expSum (n : ℕ) : ℝ :=
  weightedSum (fun k ↦ Real.exp (k + 1)) n

/-- Definitional unfolding of `expSum`. -/
theorem expSum_def (n : ℕ) :
    expSum n = ∑ i ∈ Finset.range (n + 1), Real.exp (i + 1) := rfl

@[simp] theorem expSum_zero : expSum 0 = Real.exp 1 := by
  simp [expSum, weightedSum]

theorem expSum_succ (n : ℕ) : expSum (n + 1) = expSum n + Real.exp (n + 2) := by
  rw [expSum, weightedSum_succ, ← expSum]
  push_cast
  ring_nf

theorem expWeight_pos (k : ℕ) : 0 < Real.exp (k + 1) := Real.exp_pos _

theorem expSum_pos (n : ℕ) : 0 < expSum n :=
  weightedSum_pos expWeight_pos n

/-- Exponential-weighted probability matrix `M_exp` with `M_exp n k = e^{k+1} / S(n + 1, exp)`
for `k ≤ n` and `0` elsewhere. -/
noncomputable def expMatrix {𝕜 : Type*} [RCLike 𝕜] (n k : ℕ) : 𝕜 :=
  weightedProbMatrix (fun j ↦ Real.exp (j + 1)) n k

/-- Definitional unfolding of `expMatrix`. -/
theorem expMatrix_def {𝕜 : Type*} [RCLike 𝕜] (n k : ℕ) :
    (expMatrix n k : 𝕜) =
      if k ≤ n then ((Real.exp (k + 1) / expSum n : ℝ) : 𝕜) else 0 := rfl

/-- `expMatrix` is a probability matrix. -/
theorem isProbabilityMatrix_expMatrix {𝕜 : Type*} [RCLike 𝕜] :
    IsProbabilityMatrix (expMatrix (𝕜 := 𝕜)) :=
  isProbabilityMatrix_weightedProbMatrix expWeight_pos

/-- `expMatrix` is a triangle matrix. -/
theorem isTriangleMatrix_expMatrix {𝕜 : Type*} [RCLike 𝕜] :
    SequenceSpace.IsTriangleMatrix (expMatrix (𝕜 := 𝕜)) :=
  isTriangleMatrix_weightedProbMatrix expWeight_pos

/-- Explicit bidiagonal inverse of `expMatrix` (`Remark aretino`). -/
theorem triMatrixInv_expMatrix_eq {𝕜 : Type*} [RCLike 𝕜] :
    SequenceSpace.triMatrixInv (expMatrix (𝕜 := 𝕜)) =
      weightedProbInv (fun j ↦ Real.exp (j + 1)) :=
  triMatrixInv_weightedProbMatrix_eq expWeight_pos

lemma expSum_succ_eq (n : ℕ) : expSum (n + 1) = Real.exp 1 + Real.exp 1 * expSum n := by
  rw [expSum_def, Finset.sum_range_succ', expSum_def, Finset.mul_sum]
  simp only [Nat.cast_zero, zero_add]
  rw [add_comm]
  refine congrArg (Real.exp 1 + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

lemma expSum_lt (n : ℕ) : expSum n < (Real.exp 1 / (Real.exp 1 - 1)) * Real.exp (n + 1) := by
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos
  have hsub : Real.exp 1 - 1 > 0 := sub_pos.2 he1
  have hid : (Real.exp 1 - 1) * expSum n = Real.exp (n + 2) - Real.exp 1 := by
    linarith [expSum_succ n, expSum_succ_eq n]
  have hexp2 : Real.exp (n + 2) = Real.exp 1 * Real.exp (n + 1) := by
    rw [← Real.exp_add]
    ring_nf
  have hlt : (Real.exp 1 - 1) * expSum n < Real.exp 1 * Real.exp (n + 1) := by
    linarith [Real.exp_pos 1]
  rw [div_mul_eq_mul_div, lt_div_iff₀' hsub]
  exact hlt

lemma exp_le_expSum (n : ℕ) : Real.exp (n + 1) ≤ expSum n :=
  Finset.single_le_sum (fun k _ ↦ (expWeight_pos k).le)
    (Finset.mem_range.2 (Nat.lt_succ_self n))

lemma tendsto_inv_expSum : Tendsto (fun n ↦ (expSum n)⁻¹) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
    (fun n ↦ inv_nonneg.2 (expSum_pos n).le) fun n ↦ ?_
  change (expSum n)⁻¹ ≤ ((n : ℝ) + 1)⁻¹
  rw [inv_le_inv₀ (expSum_pos n) (by positivity)]
  calc (n : ℝ) + 1 ≤ ((n : ℝ) + 1) + 1 := by linarith
    _ ≤ Real.exp (n + 1) := Real.add_one_le_exp _
    _ ≤ expSum n := exp_le_expSum n

end PowerAndExpMatrices

section PowerSumAsymptotics

private lemma mvt_rpow_bounds {q : ℝ} (_hq : q ≠ 0) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ c ∈ Set.Ioo a b, b ^ q - a ^ q = q * c ^ (q - 1) * (b - a) := by
  have hdiff : DifferentiableOn ℝ (fun x : ℝ ↦ x ^ q) (Set.Icc a b) := fun x hx ↦
    (Real.hasDerivAt_rpow_const
      (Or.inl (ha.trans_le hx.1).ne')).differentiableAt.differentiableWithinAt
  have hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt (fun t : ℝ ↦ t ^ q) (q * x ^ (q - 1)) x :=
    fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (ha.trans hx.1).ne')
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ q) _ hab
    hdiff.continuousOn hderiv
  refine ⟨c, hc, ?_⟩
  rw [eq_div_iff (sub_pos.2 hab).ne'] at hslope
  exact hslope.symm

private lemma mvt_log_bounds {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    b⁻¹ * (b - a) ≤ Real.log b - Real.log a ∧ Real.log b - Real.log a ≤ a⁻¹ * (b - a) := by
  have hdiff : DifferentiableOn ℝ Real.log (Set.Icc a b) :=
    fun x hx ↦ (Real.hasDerivAt_log (ha.trans_le hx.1).ne').differentiableAt.differentiableWithinAt
  have hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt Real.log x⁻¹ x :=
    fun x hx ↦ Real.hasDerivAt_log (ha.trans hx.1).ne'
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.log _ hab
    hdiff.continuousOn hderiv
  have hsub : 0 < b - a := sub_pos.2 hab
  have heq : Real.log b - Real.log a = c⁻¹ * (b - a) := by
    rw [eq_div_iff hsub.ne'] at hslope
    exact hslope.symm
  rw [heq]
  have hc_pos : 0 < c := ha.trans hc.1
  exact ⟨mul_le_mul_of_nonneg_right ((inv_le_inv₀ (ha.trans hab) hc_pos).2 hc.2.le) hsub.le,
    mul_le_mul_of_nonneg_right ((inv_le_inv₀ hc_pos ha).2 hc.1.le) hsub.le⟩

private lemma powerSum_split_one (n : ℕ) (p : ℝ) :
    powerSum n p = 1 + ∑ k ∈ Finset.range n, (k + 2 : ℝ) ^ p := by
  rw [powerSum_def, Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_add, Real.one_rpow]
  rw [add_comm]
  refine congrArg (1 + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  push_cast
  ring_nf

private lemma sum_range_sub_rpow (n : ℕ) (q : ℝ) :
    ∑ k ∈ Finset.range n, ((k + 2 : ℝ) ^ q - (k + 1 : ℝ) ^ q) = (n + 1 : ℝ) ^ q - 1 := by
  have htel := Finset.sum_range_sub (fun k : ℕ ↦ (k + 1 : ℝ) ^ q) n
  have hcongr : ∑ k ∈ Finset.range n, ((k + 2 : ℝ) ^ q - (k + 1 : ℝ) ^ q) =
      ∑ k ∈ Finset.range n, ((((k + 1 : ℕ) : ℝ) + 1) ^ q - (k + 1 : ℝ) ^ q) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast
    ring_nf
  rw [hcongr, htel]
  simp

/-- Two-sided asymptotic bounds for `powerSum n p` (`Remark heiland`) across all three regimes
`p < -1`, `p = -1`, and `p > -1`. -/
theorem powerSum_bounds :
    (∀ p < (-1 : ℝ), ∀ n : ℕ, 1 ≤ powerSum n p ∧ powerSum n p ≤ p / (p + 1)) ∧
    (∀ n : ℕ, Real.log (n + 1) ≤ powerSum n (-1) ∧ powerSum n (-1) ≤ Real.log (n + 1) + 1) ∧
    (∀ p : ℝ, -1 < p → ∀ n : ℕ,
      (n + 1 : ℝ) ^ (p + 1) / max (p + 1) 1 ≤ powerSum n p ∧
        powerSum n p ≤ (n + 1 : ℝ) ^ (p + 1) / min (p + 1) 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp n
    have hp1 : p + 1 < 0 := by linarith
    refine ⟨Finset.single_le_sum (fun k _ ↦ (powerWeight_pos p k).le)
      (Finset.mem_range.2 (Nat.zero_lt_succ n)) |>.trans_eq' (by simp), ?_⟩
    have hstep : ∀ k : ℕ, (k + 2 : ℝ) ^ p ≤
        ((k + 2 : ℝ) ^ (p + 1) - (k + 1 : ℝ) ^ (p + 1)) / (p + 1) := by
      intro k
      obtain ⟨c, hc, heq⟩ := mvt_rpow_bounds hp1.ne (a := (k + 1 : ℝ)) (b := (k + 2 : ℝ))
        (by positivity) (by linarith)
      have hc_pos : 0 < c := by linarith [hc.1]
      have hsub : (k + 2 : ℝ) - (k + 1 : ℝ) = 1 := by ring
      rw [hsub, mul_one] at heq
      have hcp : (k + 2 : ℝ) ^ p ≤ c ^ p :=
        Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith)
      have hdiv : ((k + 2 : ℝ) ^ (p + 1) - (k + 1 : ℝ) ^ (p + 1)) / (p + 1) = c ^ p := by
        rw [heq, add_sub_cancel_right, mul_div_cancel_left₀ _ hp1.ne]
      linarith
    have hsum_tail : ∑ k ∈ Finset.range n, (k + 2 : ℝ) ^ p ≤
        ((n + 1 : ℝ) ^ (p + 1) - 1) / (p + 1) := by
      calc ∑ k ∈ Finset.range n, (k + 2 : ℝ) ^ p
          ≤ ∑ k ∈ Finset.range n, ((k + 2 : ℝ) ^ (p + 1) - (k + 1 : ℝ) ^ (p + 1)) / (p + 1) :=
              Finset.sum_le_sum fun k _ ↦ hstep k
        _ = (∑ k ∈ Finset.range n, ((k + 2 : ℝ) ^ (p + 1) - (k + 1 : ℝ) ^ (p + 1))) / (p + 1) :=
              (Finset.sum_div _ _ _).symm
        _ = ((n + 1 : ℝ) ^ (p + 1) - 1) / (p + 1) := by
              rw [sum_range_sub_rpow n (p + 1)]
    have hpow_pos : 0 < (n + 1 : ℝ) ^ (p + 1) := Real.rpow_pos_of_pos (by positivity) _
    have hdiv_le : ((n + 1 : ℝ) ^ (p + 1) - 1) / (p + 1) ≤ (-1) / (p + 1) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonpos_right (by linarith) (inv_nonpos.2 hp1.le)
    calc powerSum n p = 1 + ∑ k ∈ Finset.range n, (k + 2 : ℝ) ^ p := powerSum_split_one n p
      _ ≤ 1 + (-1) / (p + 1) := by linarith
      _ = p / (p + 1) := by field_simp [hp1.ne]; ring
  · intro n
    have hstep : ∀ k : ℕ, (k + 2 : ℝ)⁻¹ ≤ Real.log (k + 2) - Real.log (k + 1) ∧
        Real.log (k + 2) - Real.log (k + 1) ≤ (k + 1 : ℝ)⁻¹ := by
      intro k
      have h := mvt_log_bounds (a := (k + 1 : ℝ)) (b := (k + 2 : ℝ)) (by positivity) (by linarith)
      have hsub : (k + 2 : ℝ) - (k + 1 : ℝ) = 1 := by ring
      simpa only [hsub, mul_one] using h
    have hlog_eq : Real.log (n + 1) =
        ∑ k ∈ Finset.range n, (Real.log (k + 2) - Real.log (k + 1)) := by
      have htel := Finset.sum_range_sub (fun k : ℕ ↦ Real.log (k + 1)) n
      have hcongr : ∑ k ∈ Finset.range n, (Real.log (k + 2) - Real.log (k + 1)) =
          ∑ k ∈ Finset.range n, (Real.log (((k + 1 : ℕ) : ℝ) + 1) - Real.log (k + 1)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        push_cast
        ring_nf
      rw [hcongr, htel]
      simp
    have hlow : Real.log (n + 1) ≤ ∑ k ∈ Finset.range n, (k + 1 : ℝ)⁻¹ := by
      rw [hlog_eq]
      exact Finset.sum_le_sum fun k _ ↦ (hstep k).2
    have hle_sum : ∑ k ∈ Finset.range n, (k + 1 : ℝ)⁻¹ ≤ powerSum n (-1) := by
      rw [powerSum_def, Finset.sum_range_succ]
      have hcongr : ∑ k ∈ Finset.range n, (k + 1 : ℝ)⁻¹ =
          ∑ k ∈ Finset.range n, (k + 1 : ℝ) ^ (-1 : ℝ) :=
        Finset.sum_congr rfl fun k _ ↦ (Real.rpow_neg_one _).symm
      rw [hcongr]
      exact le_add_of_nonneg_right (powerWeight_pos (-1) n).le
    have hup_tail : ∑ k ∈ Finset.range n, (k + 2 : ℝ)⁻¹ ≤ Real.log (n + 1) := by
      rw [hlog_eq]
      exact Finset.sum_le_sum fun k _ ↦ (hstep k).1
    have hsplit : powerSum n (-1) = 1 + ∑ k ∈ Finset.range n, (k + 2 : ℝ)⁻¹ := by
      rw [powerSum_split_one n (-1)]
      refine congrArg (1 + ·) (Finset.sum_congr rfl fun k _ ↦ Real.rpow_neg_one _)
    exact ⟨hlow.trans hle_sum, by linarith⟩
  · intro p hp n
    have hp1 : 0 < p + 1 := by linarith
    have hpow_mul : (n + 1 : ℝ) * (n + 1 : ℝ) ^ p = (n + 1 : ℝ) ^ (p + 1) := by
      rw [← Real.rpow_one_add' (by positivity) (by linarith)]
      congr 1
      ring
    by_cases hp0 : 0 ≤ p
    · have hmax : max (p + 1) 1 = p + 1 := max_eq_left (by linarith)
      have hmin : min (p + 1) 1 = 1 := min_eq_right (by linarith)
      rw [hmax, hmin, div_one]
      refine ⟨?_, ?_⟩
      · have hstep : ∀ k : ℕ, ((k + 2 : ℝ) ^ (p + 1) - (k + 1 : ℝ) ^ (p + 1)) / (p + 1) ≤
            (k + 2 : ℝ) ^ p := by
          intro k
          obtain ⟨c, hc, heq⟩ := mvt_rpow_bounds hp1.ne' (a := (k + 1 : ℝ)) (b := (k + 2 : ℝ))
            (by positivity) (by linarith)
          have hc_pos : 0 < c := by linarith [hc.1]
          have hsub : (k + 2 : ℝ) - (k + 1 : ℝ) = 1 := by ring
          rw [hsub, mul_one] at heq
          have hcp : c ^ p ≤ (k + 2 : ℝ) ^ p :=
            Real.rpow_le_rpow hc_pos.le hc.2.le hp0
          have hdiv : ((k + 2 : ℝ) ^ (p + 1) - (k + 1 : ℝ) ^ (p + 1)) / (p + 1) = c ^ p := by
            rw [heq, add_sub_cancel_right, mul_div_cancel_left₀ _ hp1.ne']
          linarith
        have htail : ((n + 1 : ℝ) ^ (p + 1) - 1) / (p + 1) ≤
            ∑ k ∈ Finset.range n, (k + 2 : ℝ) ^ p := by
          calc ((n + 1 : ℝ) ^ (p + 1) - 1) / (p + 1)
              = (∑ k ∈ Finset.range n, ((k + 2 : ℝ) ^ (p + 1) - (k + 1 : ℝ) ^ (p + 1))) /
                  (p + 1) := by rw [sum_range_sub_rpow n (p + 1)]
            _ = ∑ k ∈ Finset.range n, ((k + 2 : ℝ) ^ (p + 1) - (k + 1 : ℝ) ^ (p + 1)) /
                  (p + 1) := Finset.sum_div _ _ _
            _ ≤ ∑ k ∈ Finset.range n, (k + 2 : ℝ) ^ p := Finset.sum_le_sum fun k _ ↦ hstep k
        have h1_le : (1 : ℝ) / (p + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) hp1.le
        calc (n + 1 : ℝ) ^ (p + 1) / (p + 1)
            = 1 / (p + 1) + ((n + 1 : ℝ) ^ (p + 1) - 1) / (p + 1) := by ring
          _ ≤ 1 + ∑ k ∈ Finset.range n, (k + 2 : ℝ) ^ p := add_le_add h1_le htail
          _ = powerSum n p := (powerSum_split_one n p).symm
      · calc powerSum n p = ∑ k ∈ Finset.range (n + 1), (k + 1 : ℝ) ^ p := rfl
          _ ≤ ∑ _k ∈ Finset.range (n + 1), (n + 1 : ℝ) ^ p :=
              Finset.sum_le_sum fun k hk ↦ Real.rpow_le_rpow (by positivity)
                (by exact_mod_cast Nat.succ_le_succ (Nat.le_of_lt_succ (Finset.mem_range.1 hk))) hp0
          _ = (n + 1 : ℝ) * (n + 1 : ℝ) ^ p := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              push_cast
              ring
          _ = (n + 1 : ℝ) ^ (p + 1) := hpow_mul
    · push Not at hp0
      have hmax : max (p + 1) 1 = 1 := max_eq_right (by linarith)
      have hmin : min (p + 1) 1 = p + 1 := min_eq_left (by linarith)
      rw [hmax, hmin, div_one]
      refine ⟨?_, ?_⟩
      · calc (n + 1 : ℝ) ^ (p + 1) = (n + 1 : ℝ) * (n + 1 : ℝ) ^ p := hpow_mul.symm
          _ = ∑ _k ∈ Finset.range (n + 1), (n + 1 : ℝ) ^ p := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              push_cast
              ring
          _ ≤ ∑ k ∈ Finset.range (n + 1), (k + 1 : ℝ) ^ p :=
              Finset.sum_le_sum fun k hk ↦ Real.rpow_le_rpow_of_nonpos (by positivity)
                (by exact_mod_cast Nat.succ_le_succ (Nat.le_of_lt_succ (Finset.mem_range.1 hk)))
                hp0.le
      · have hstep : ∀ k : ℕ, (k + 2 : ℝ) ^ p ≤
            ((k + 2 : ℝ) ^ (p + 1) - (k + 1 : ℝ) ^ (p + 1)) / (p + 1) := by
          intro k
          obtain ⟨c, hc, heq⟩ := mvt_rpow_bounds hp1.ne' (a := (k + 1 : ℝ)) (b := (k + 2 : ℝ))
            (by positivity) (by linarith)
          have hc_pos : 0 < c := by linarith [hc.1]
          have hsub : (k + 2 : ℝ) - (k + 1 : ℝ) = 1 := by ring
          rw [hsub, mul_one] at heq
          have hcp : (k + 2 : ℝ) ^ p ≤ c ^ p :=
            Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le hp0.le
          have hdiv : ((k + 2 : ℝ) ^ (p + 1) - (k + 1 : ℝ) ^ (p + 1)) / (p + 1) = c ^ p := by
            rw [heq, add_sub_cancel_right, mul_div_cancel_left₀ _ hp1.ne']
          linarith
        have htail : ∑ k ∈ Finset.range n, (k + 2 : ℝ) ^ p ≤
            ((n + 1 : ℝ) ^ (p + 1) - 1) / (p + 1) := by
          calc ∑ k ∈ Finset.range n, (k + 2 : ℝ) ^ p
              ≤ ∑ k ∈ Finset.range n, ((k + 2 : ℝ) ^ (p + 1) - (k + 1 : ℝ) ^ (p + 1)) /
                  (p + 1) := Finset.sum_le_sum fun k _ ↦ hstep k
            _ = (∑ k ∈ Finset.range n, ((k + 2 : ℝ) ^ (p + 1) - (k + 1 : ℝ) ^ (p + 1))) /
                  (p + 1) := (Finset.sum_div _ _ _).symm
            _ = ((n + 1 : ℝ) ^ (p + 1) - 1) / (p + 1) := by rw [sum_range_sub_rpow n (p + 1)]
        have h1_le : (1 : ℝ) ≤ 1 / (p + 1) := one_le_one_div hp1 (by linarith)
        calc powerSum n p = 1 + ∑ k ∈ Finset.range n, (k + 2 : ℝ) ^ p := powerSum_split_one n p
          _ ≤ 1 / (p + 1) + ((n + 1 : ℝ) ^ (p + 1) - 1) / (p + 1) := add_le_add h1_le htail
          _ = (n + 1 : ℝ) ^ (p + 1) / (p + 1) := by ring

lemma tendsto_inv_powerSum_of_neg_one_le {p : ℝ} (hp : -1 ≤ p) :
    Tendsto (fun n ↦ (powerSum n p)⁻¹) atTop (𝓝 0) := by
  have htend : Tendsto (fun n ↦ powerSum n p) atTop atTop := by
    rcases eq_or_lt_of_le hp with rfl | hlt
    · exact tendsto_atTop_mono (fun n ↦ (powerSum_bounds.2.1 n).1)
        (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    · have hp1 : 0 < p + 1 := by linarith
      have hdiv : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) ^ (p + 1) / max (p + 1) 1) atTop atTop :=
        (tendsto_rpow_atTop hp1).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          |>.atTop_div_const (by positivity)
      exact tendsto_atTop_mono (fun n ↦ (powerSum_bounds.2.2 p hlt n).1) hdiv
  exact tendsto_inv_atTop_zero.comp htend

end PowerSumAsymptotics

end Papers.arxiv_2605_25684
