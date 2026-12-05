module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Shakouri, Henk J. van Waarde, M. Kanat
   Camlibel, "Experiment Design for Set-membership Identification: From Prior Knowledge to
   Universal Inputs", arXiv:2607.00844 (v1), https://arxiv.org/abs/2607.00844. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00844.Defs
public import Papers.arxiv_2607_00844.NetworkKronecker

import PaperLib.Analysis.Matrix.SubmatrixNorms
import PaperLib.Analysis.Matrix.SubmatrixSingularValues
import Papers.arxiv_2607_00844.MatrixTools
import Papers.arxiv_2607_00844.NoisyUEDOpen
import Papers.arxiv_2607_00844.SingularValueTools
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Example 2: Network Universal Experiment Design (`arXiv:2607.00844v1`, Section 6.2)

This module completes the formalization of Section 6.2
(`examples.tex:260-274`) for a homogeneous network of `N` identical
`3`-state, `2`-input subsystems:

- **Uniform analytical bounds**: `l1Norm_annihilatingCoeffs_ex2A_le` (`≤ 9`),
  `spectralNorm_MA_ex2A_le` (`≤ 3`), `singularValue_DA_ex2NetworkA_ge` (`≥ 1 / 16`),
  `controllability_ex2Single_singularValue_ge` (`≥ 1 / 200`),
  `gammaPk_ex2Single_le_gammaPk_ex2Network`, and `gammaPk_ex2NetworkSigmaPk_ge` (`≥ 1 / 200`).
- **Repaired network design theorem (`ex2Network_isUniversalInput_of_ineq`)**: proves sufficiency
  of the `\eqref{eq:ineq_random_search}` condition `σ_{8N}(H_4(u)) ≥ ε √T (d_pk / γ_pk)
  (μ_pk √4 + 1/ρ)` for `ex2NetworkSigmaPk N`-universality across all `N ≥ 1`.
- **Explicit minimal-horizon universal input (`ex2NetworkUniversalInput`,
  `ex2NetworkUniversalInput_isUniversal`, `ex2Network1000_universal_and_enables`)**: constructs a
  staggered-impulse input of length `T = 8 * N + 3` (`T = 8003` at `N = 1000`, vs `6,005,000` for
  Willems' lemma) whose depth-`4` Hankel matrix is a scaled permutation matrix of full row rank
  `8 * N`, certifying `EnablesUniversalDesign (ex2NetworkSigmaPk 1000) ex2Eps ex2Rho`.

## Formalization Notes

- Several numerical and horizon claims in `examples.tex:245-274` are false as written (`α_true`
  membership, `N ≥ 2` singular-value indices in `examples.tex:258`, horizon `T = 11` for `N = 1000`,
  and the `fmincon` values in `examples.tex:267, 272`); see `ErrataNetwork.lean` and
  `README.md#formalization-notes`.
-/

public section

open scoped ENNReal Kronecker Matrix Pointwise

namespace Papers.arxiv_2607_00844

/-! ### 1. Uniform Analytical Bounds and Controllability Radius Lower Bound -/

section UniformAnalyticalBounds

theorem l1Norm_annihilatingCoeffs_ex2A_le {α : Fin 3 → ℝ} (hα : euclidNorm α ≤ 1 / 10) :
    l1Norm (annihilatingCoeffs (ex2A α) 3) ≤ 9 := by
  have ha0 : |α 0| ≤ 1 / 10 := abs_coord_le_euclidNorm hα 0
  have ha1 : |α 1| ≤ 1 / 10 := abs_coord_le_euclidNorm hα 1
  have ha2 : |α 2| ≤ 1 / 10 := abs_coord_le_euclidNorm hα 2
  rw [l1Norm_def, Fin.sum_univ_four, annihilatingCoeffs_ex2A]
  change |-(1 + α 2 - (1 / 100) * α 1 + (1 / 10000) * α 0)| +
      |3 + 2 * α 2 - (1 / 100) * α 1| + |-(3 + α 2)| + |(1 : ℝ)| ≤ 9
  rw [abs_neg, abs_neg, abs_one]
  obtain ⟨_, _⟩ := abs_le.mp ha0
  obtain ⟨_, _⟩ := abs_le.mp ha1
  obtain ⟨_, _⟩ := abs_le.mp ha2
  have hb0 : |1 + α 2 - (1 / 100) * α 1 + (1 / 10000) * α 0| ≤ 12 / 10 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hb1 : |3 + 2 * α 2 - (1 / 100) * α 1| ≤ 33 / 10 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hb2 : |3 + α 2| ≤ 31 / 10 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

theorem spectralNorm_MA_ex2A_le {α : Fin 3 → ℝ} (hα : euclidNorm α ≤ 1 / 10) :
    Matrix.spectralNorm (MA (ex2A α) 3) ≤ 3 := by
  have h1 := spectralNorm_MA_le (ex2A α) 3
  have hA := spectralNorm_ex2A_le hα
  have hsum : 1 + ∑ j : Fin 3, (Matrix.spectralNorm (ex2A α) ^ (j : ℕ)) ^ 2 ≤ 9 := by
    rw [Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_pow]
    have hnn := Matrix.spectralNorm_nonneg (ex2A α)
    have h2 : Matrix.spectralNorm (ex2A α) ^ 2 ≤ (111 / 100) ^ 2 := pow_le_pow_left₀ hnn hA 2
    have h4 : (Matrix.spectralNorm (ex2A α) ^ 2) ^ 2 ≤ ((111 / 100) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) h2 2
    nlinarith
  exact h1.trans (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩)

/-- Explicit inverse of the `4 × 4` anti-triangular scalar Toeplitz factor of `DA (ex2A α) _ 3`. -/
private noncomputable def ex2TInv (α : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r1 : ℝ := α 2 + 3
  let r2 : ℝ := α 1 / 100 + α 2 ^ 2 + 4 * α 2 + 6
  let r3 : ℝ := α 0 / 10000 + α 1 * α 2 / 50 + α 1 / 20 + α 2 ^ 3 + 5 * α 2 ^ 2 +
    10 * α 2 + 10
  Matrix.of ![![0, 0, 0, 1], ![0, 0, 1, r1], ![0, 1, r1, r2], ![1, r1, r2, r3]]

private lemma ex2TInv_mul_DA {α : Fin 3 → ℝ} :
    (ex2TInv α ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) * DA (ex2A α) (Fin 2) 3 = 1 := by
  rw [DA_def, annihilatingCoeffs_ex2A]
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have h1 : (∑ k : Fin 4, ∑ c : Fin 2,
      (ex2TInv α ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (i, a) (k, c) *
        DAOf (Fin 2) ![-(1 + α 2 - (1 / 100) * α 1 + (1 / 10000) * α 0),
          3 + 2 * α 2 - (1 / 100) * α 1, -(3 + α 2), 1] (k, c) (j, b)) =
      (∑ k : Fin 4, ex2TInv α i k *
        (if h : (k : ℕ) + (j : ℕ) ≤ 3 then
          (![-(1 + α 2 - (1 / 100) * α 1 + (1 / 10000) * α 0),
            3 + 2 * α 2 - (1 / 100) * α 1, -(3 + α 2), 1] : Fin 4 → ℝ)
            ⟨(k : ℕ) + (j : ℕ), Nat.lt_succ_of_le h⟩ else 0)) *
        (1 : Matrix (Fin 2) (Fin 2) ℝ) a b := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · simp [DAOf_apply, Matrix.one_apply]
    · intro c _ hca; simp [Matrix.one_apply, hca.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  change _ = (1 : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℝ) (i, a) (j, b)
  rw [h1]
  have hrow : (∑ k : Fin 4, ex2TInv α i k *
      (if h : (k : ℕ) + (j : ℕ) ≤ 3 then
        (![-(1 + α 2 - (1 / 100) * α 1 + (1 / 10000) * α 0),
          3 + 2 * α 2 - (1 / 100) * α 1, -(3 + α 2), 1] : Fin 4 → ℝ)
          ⟨(k : ℕ) + (j : ℕ), Nat.lt_succ_of_le h⟩ else 0)) = if i = j then 1 else 0 := by
    fin_cases i <;> fin_cases j <;>
      simp [ex2TInv, Fin.sum_univ_four] <;> ring
  rw [hrow]
  by_cases hij : i = j <;> by_cases hab : a = b <;> simp [Matrix.one_apply, hij, hab]

theorem singularValue_DA_ex2A_ge {α : Fin 3 → ℝ} (hα : euclidNorm α ≤ 1 / 10) :
    (1 / 16 : ℝ) ≤ (DA (ex2A α) (Fin 2) 3).singularValue 7 := by
  have ha0 : |α 0| ≤ 1 / 10 := abs_coord_le_euclidNorm hα 0
  have ha1 : |α 1| ≤ 1 / 10 := abs_coord_le_euclidNorm hα 1
  have ha2 : |α 2| ≤ 1 / 10 := abs_coord_le_euclidNorm hα 2
  obtain ⟨_, _⟩ := abs_le.mp ha0
  obtain ⟨_, _⟩ := abs_le.mp ha1
  obtain ⟨_, _⟩ := abs_le.mp ha2
  have hT_frob : ∀ i : Fin 4, (∑ j : Fin 4, ex2TInv α i j ^ 2) ≤ ![1, 11, 53, 177] i := by
    have ha2_nn : 0 ≤ α 2 ^ 2 := sq_nonneg (α 2)
    have hr1 : |α 2 + 3| ≤ 31 / 10 := abs_le.mpr ⟨by linarith, by linarith⟩
    have ha2sq : α 2 ^ 2 ≤ 1 / 100 := by nlinarith
    have hr2 : |α 1 / 100 + α 2 ^ 2 + 4 * α 2 + 6| ≤ 65 / 10 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have ha12 : |α 1 * α 2| ≤ 1 / 100 := by
      rw [abs_mul]; nlinarith [abs_nonneg (α 1), abs_nonneg (α 2)]
    have ha2cube : |α 2 ^ 3| ≤ 1 / 1000 := by
      rw [abs_pow]
      have ha2_sq_abs : |α 2| ^ 2 ≤ 1 / 100 := by nlinarith [abs_nonneg (α 2)]
      nlinarith [abs_nonneg (α 2)]
    obtain ⟨_, _⟩ := abs_le.mp ha12
    obtain ⟨_, _⟩ := abs_le.mp ha2cube
    have hr3 : |α 0 / 10000 + α 1 * α 2 / 50 + α 1 / 20 + α 2 ^ 3 +
        5 * α 2 ^ 2 + 10 * α 2 + 10| ≤ 111 / 10 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hs1 : (α 2 + 3) ^ 2 ≤ (31 / 10) ^ 2 := by nlinarith [abs_le.mp hr1]
    have hs2 : (α 1 / 100 + α 2 ^ 2 + 4 * α 2 + 6) ^ 2 ≤ (65 / 10) ^ 2 := by
      nlinarith [abs_le.mp hr2]
    have hs3 : (α 0 / 10000 + α 1 * α 2 / 50 + α 1 / 20 + α 2 ^ 3 +
        5 * α 2 ^ 2 + 10 * α 2 + 10) ^ 2 ≤ (111 / 10) ^ 2 := by
      nlinarith [abs_le.mp hr3]
    let r1 : ℝ := α 2 + 3
    let r2 : ℝ := α 1 / 100 + α 2 ^ 2 + 4 * α 2 + 6
    let r3 : ℝ := α 0 / 10000 + α 1 * α 2 / 50 + α 1 / 20 + α 2 ^ 3 + 5 * α 2 ^ 2 +
      10 * α 2 + 10
    have hr1s : r1 ^ 2 ≤ (31 / 10) ^ 2 := hs1
    have hr2s : r2 ^ 2 ≤ (65 / 10) ^ 2 := hs2
    have hr3s : r3 ^ 2 ≤ (111 / 10) ^ 2 := hs3
    have hi0 : (∑ j : Fin 4, ex2TInv α 0 j ^ 2) = 1 := by
      rw [Fin.sum_univ_four]; simp [ex2TInv]
    have hi1 : (∑ j : Fin 4, ex2TInv α 1 j ^ 2) = 1 + r1 ^ 2 := by
      rw [Fin.sum_univ_four]; simp [ex2TInv, r1]
    have hi2 : (∑ j : Fin 4, ex2TInv α 2 j ^ 2) = 1 + r1 ^ 2 + r2 ^ 2 := by
      rw [Fin.sum_univ_four]; simp [ex2TInv, r1, r2]
    have hi3 : (∑ j : Fin 4, ex2TInv α 3 j ^ 2) = 1 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2 := by
      rw [Fin.sum_univ_four]; simp [ex2TInv, r1, r2, r3]
    intro i
    rcases i with ⟨iv, hiv⟩
    interval_cases iv
    · rw [show (⟨0, hiv⟩ : Fin 4) = 0 from rfl, hi0]; norm_num
    · rw [show (⟨1, hiv⟩ : Fin 4) = 1 from rfl, hi1]; change 1 + r1 ^ 2 ≤ (11 : ℝ); linarith [hr1s]
    · rw [show (⟨2, hiv⟩ : Fin 4) = 2 from rfl, hi2]
      change 1 + r1 ^ 2 + r2 ^ 2 ≤ (53 : ℝ); linarith [hr1s, hr2s]
    · rw [show (⟨3, hiv⟩ : Fin 4) = 3 from rfl, hi3]
      change 1 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2 ≤ (177 : ℝ); linarith [hr1s, hr2s, hr3s]
  have hnorm_le : ∀ w : Fin 4 × Fin 2 → ℝ,
      euclidNorm ((ex2TInv α ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ w) ≤ 16 * euclidNorm w := by
    intro w
    refine (sq_le_sq₀ (euclidNorm_nonneg _)
      (mul_nonneg (by norm_num) (euclidNorm_nonneg w))).mp ?_
    rw [mul_pow, euclidNorm_sq, euclidNorm_sq, dotProduct, dotProduct,
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    conv_lhs => rw [Finset.sum_comm]
    (conv_rhs => rw [Finset.sum_comm])
    rw [Finset.mul_sum]
    have hcomp : ∀ (a : Fin 2) (i : Fin 4),
        ((ex2TInv α ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ w) (i, a) =
          ∑ j : Fin 4, ex2TInv α i j * w (j, a) := fun a i ↦ by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hca; simp [hca.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have hcs : ∀ i : Fin 4,
        ((ex2TInv α ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ w) (i, a) *
          ((ex2TInv α ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ w) (i, a) ≤
          (∑ j : Fin 4, ex2TInv α i j ^ 2) * ∑ j : Fin 4, w (j, a) ^ 2 := fun i ↦ by
      rw [hcomp a i, ← sq]
      simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j ↦ ex2TInv α i j) (fun j ↦ w (j, a))
    calc ∑ i : Fin 4,
          ((ex2TInv α ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ w) (i, a) *
            ((ex2TInv α ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ w) (i, a)
        ≤ ∑ i : Fin 4, (![1, 11, 53, 177] i : ℝ) * ∑ j : Fin 4, w (j, a) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ (hcs i).trans
            (mul_le_mul_of_nonneg_right (hT_frob i)
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      _ = (∑ i : Fin 4, (![1, 11, 53, 177] i : ℝ)) * ∑ j : Fin 4, w (j, a) ^ 2 := by
          rw [Finset.sum_mul]
      _ ≤ 16 ^ 2 * ∑ j : Fin 4, w (j, a) * w (j, a) := by
          have hsum_le : (∑ i : Fin 4, (![1, 11, 53, 177] i : ℝ)) ≤ 16 ^ 2 := by
            rw [Fin.sum_univ_four]; norm_num
          simpa only [sq] using mul_le_mul_of_nonneg_right hsum_le
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg (w (_, a)))
  have hlow : ∀ v : Fin 4 × Fin 2 → ℝ,
      (1 / 16 : ℝ) * euclidNorm v ≤ euclidNorm (DA (ex2A α) (Fin 2) 3 *ᵥ v) := fun v ↦ by
    have hv := hnorm_le (DA (ex2A α) (Fin 2) 3 *ᵥ v)
    rw [Matrix.mulVec_mulVec, ex2TInv_mul_DA, Matrix.one_mulVec] at hv
    linarith
  let M := DA (ex2A α) (Fin 2) 3
  have hlt : 7 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 4 × Fin 2)) := by
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin]; decide
  let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4 × Fin 2))) := ⟨7, hlt⟩
  let w := M.toEuclideanLin.rightSingularBasis idx
  have hw_norm : euclidNorm w.ofLp = 1 := by
    rw [euclidNorm_eq_norm_toLp]
    exact M.toEuclideanLin.rightSingularBasis.orthonormal.norm_eq_one idx
  have hw_app : euclidNorm (M *ᵥ w.ofLp) = M.singularValue 7 := by
    rw [Matrix.singularValue_def, euclidNorm_eq_norm_toLp]
    exact M.toEuclideanLin.norm_apply_rightSingularBasis idx
  have hw_low := hlow w.ofLp
  change (1 / 16 : ℝ) * euclidNorm w.ofLp ≤ euclidNorm (M *ᵥ w.ofLp) at hw_low
  rw [hw_norm, hw_app, mul_one] at hw_low
  exact hw_low

theorem singularValue_DA_ex2NetworkA_ge {N : ℕ} (hN : 0 < N) {α : Fin 3 → ℝ}
    (hα : euclidNorm α ≤ 1 / 10) :
    (1 / 16 : ℝ) ≤ (DA (ex2NetworkA N α) (Fin N × Fin 2) 3).singularValue (8 * N - 1) := by
  rw [singularValue_DA_ex2NetworkA_last hN]
  exact singularValue_DA_ex2A_ge hα

theorem controllability_ex2Single_singularValue_ge {α : Fin 3 → ℝ} {β : Fin 2 → ℝ}
    (hα : euclidNorm α ≤ 1 / 10) (hβ : euclidNorm β ≤ 1 / 10) :
    (1 / 200 : ℝ) ≤ (Matrix.controllabilityMatrix (ex2A α) (ex2B β)).singularValue 2 := by
  have ha1 : |α 1| ≤ 1 / 10 := abs_coord_le_euclidNorm hα 1
  have ha2 : |α 2| ≤ 1 / 10 := abs_coord_le_euclidNorm hα 2
  have hb0 : |β 0| ≤ 1 / 10 := abs_coord_le_euclidNorm hβ 0
  have hb1 : |β 1| ≤ 1 / 10 := abs_coord_le_euclidNorm hβ 1
  let C := Matrix.controllabilityMatrix (ex2A α) (ex2B β)
  have hlow : ∀ v : Fin 3 → ℝ,
      (1 / 200 : ℝ) * euclidNorm v ≤ euclidNorm (Cᵀ *ᵥ v) := by
    intro v
    have hB0 : (Cᵀ *ᵥ v) (0, 0) = v 1 + β 1 * v 2 := by
      simp [C, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.controllabilityMatrix_apply, ex2B_def, Fin.sum_univ_three]
    have hB1 : (Cᵀ *ᵥ v) (0, 1) = β 0 * v 1 + v 2 := by
      simp [C, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.controllabilityMatrix_apply, ex2B_def, Fin.sum_univ_three]
    have hAB0 : (Cᵀ *ᵥ v) (1, 0) = (1 / 100) * v 0 + (1 + (1 / 100) * β 1) * v 1 +
        (α 1 + (1 + α 2) * β 1) * v 2 := by
      simp [C, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.controllabilityMatrix_apply, ex2A_def, ex2B_def, Matrix.mul_apply,
        Fin.sum_univ_three]
    have htail_sq : (9 / 10 : ℝ) ^ 2 * (v 1 ^ 2 + v 2 ^ 2) ≤
        (v 1 + β 1 * v 2) ^ 2 + (β 0 * v 1 + v 2) ^ 2 := by
      have hβ_sq : β 0 ^ 2 + β 1 ^ 2 ≤ 1 / 100 := by
        have hsq := pow_le_pow_left₀ (euclidNorm_nonneg _) hβ 2
        rw [euclidNorm_sq, dotProduct, Fin.sum_univ_two] at hsq
        nlinarith
      have hsum_sq : (β 0 + β 1) ^ 2 ≤ (15 / 100 : ℝ) ^ 2 := by
        have hdiff : 0 ≤ (β 0 - β 1) ^ 2 := sq_nonneg _
        nlinarith
      have hsum_abs : -(15 / 100 : ℝ) ≤ β 0 + β 1 ∧ β 0 + β 1 ≤ 15 / 100 := by
        constructor <;> nlinarith
      have hpos : 0 ≤ (15 / 100 + (β 0 + β 1)) * (v 1 + v 2) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      have hneg : 0 ≤ (15 / 100 - (β 0 + β 1)) * (v 1 - v 2) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      have hsum_cross : -(15 / 100 : ℝ) * (v 1 ^ 2 + v 2 ^ 2) ≤
          2 * (β 1 * v 1 * v 2) + 2 * (β 0 * v 1 * v 2) := by
        nlinarith
      nlinarith [sq_nonneg (β 0 * v 1), sq_nonneg (β 1 * v 2)]
    let y00 : ℝ := (Cᵀ *ᵥ v) (0, 0)
    let y01 : ℝ := (Cᵀ *ᵥ v) (0, 1)
    let y10 : ℝ := (Cᵀ *ᵥ v) (1, 0)
    have hct_sq : y00 ^ 2 + y01 ^ 2 + y10 ^ 2 ≤ euclidNorm (Cᵀ *ᵥ v) ^ 2 := by
      rw [euclidNorm_sq, dotProduct, Fintype.sum_prod_type]
      let f : Fin (Fintype.card (Fin 3)) → ℝ := fun j ↦
        ∑ a : Fin 2, (Cᵀ *ᵥ v) (j, a) * (Cᵀ *ᵥ v) (j, a)
      have hf_nn : ∀ j, 0 ≤ f j := fun j ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      have h01_ne : (0 : Fin (Fintype.card (Fin 3))) ≠ 1 := by
        intro h; have := congrArg Fin.val h; simp at this
      have hsub : f 0 + f 1 ≤ ∑ j : Fin (Fintype.card (Fin 3)), f j := by
        have hsum_s : f 0 + f 1 = ∑ j ∈ ({0, 1} : Finset (Fin (Fintype.card (Fin 3)))), f j := by
          rw [Finset.sum_pair h01_ne]
        rw [hsum_s]
        exact Finset.sum_le_univ_sum_of_nonneg hf_nn
      have hf0 : y00 ^ 2 + y01 ^ 2 = f 0 := by
        simp only [f, y00, y01, Fin.sum_univ_two, sq]
      have hf1 : y10 ^ 2 ≤ f 1 := by
        simp only [f, y10, Fin.sum_univ_two, sq]
        nlinarith [sq_nonneg ((Cᵀ *ᵥ v) (1, 1))]
      change _ ≤ ∑ j : Fin (Fintype.card (Fin 3)), f j
      linarith
    have hy00 : y00 = v 1 + β 1 * v 2 := hB0
    have hy01 : y01 = β 0 * v 1 + v 2 := hB1
    have hy10 : y10 = (1 / 100) * v 0 + (1 + (1 / 100) * β 1) * v 1 +
        (α 1 + (1 + α 2) * β 1) * v 2 := hAB0
    let normSq : ℝ := euclidNorm (Cᵀ *ᵥ v) ^ 2
    let Y_sq : ℝ := y00 ^ 2 + y01 ^ 2
    have hY_norm : Y_sq ≤ normSq := by
      have hnn : 0 ≤ y10 ^ 2 := sq_nonneg _
      dsimp only [Y_sq]
      linarith
    have hS_Y : v 1 ^ 2 + v 2 ^ 2 ≤ (100 / 81 : ℝ) * Y_sq := by
      dsimp only [Y_sq]
      rw [hy00, hy01]
      linarith
    have hcoeff1 : (1 + (1 / 100) * β 1) ^ 2 ≤ (101 / 100) ^ 2 := by
      obtain ⟨_, _⟩ := abs_le.mp hb1
      have h101 : |1 + (1 / 100) * β 1| ≤ 101 / 100 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h101 2
    have hcoeff2 : (α 1 + (1 + α 2) * β 1) ^ 2 ≤ (21 / 100) ^ 2 := by
      obtain ⟨_, _⟩ := abs_le.mp ha1
      obtain ⟨_, _⟩ := abs_le.mp ha2
      obtain ⟨_, _⟩ := abs_le.mp hb1
      have hprod : |(1 + α 2) * β 1| ≤ (11 / 10) * (1 / 10) := by
        rw [abs_mul]
        exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) hb1
          (abs_nonneg _) (by norm_num)
      obtain ⟨_, _⟩ := abs_le.mp hprod
      have hall : |α 1 + (1 + α 2) * β 1| ≤ 21 / 100 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hall 2
    let c1 : ℝ := 1 + (1 / 100) * β 1
    let c2 : ℝ := α 1 + (1 + α 2) * β 1
    let rem : ℝ := c1 * v 1 + c2 * v 2
    have hrem_sq : rem ^ 2 ≤ ((101 / 100) ^ 2 + (21 / 100) ^ 2) * (v 1 ^ 2 + v 2 ^ 2) := by
      have hid : rem ^ 2 = (c1 ^ 2 + c2 ^ 2) * (v 1 ^ 2 + v 2 ^ 2) -
          (c1 * v 2 - c2 * v 1) ^ 2 := by dsimp only [rem]; ring
      have hcs : rem ^ 2 ≤ (c1 ^ 2 + c2 ^ 2) * (v 1 ^ 2 + v 2 ^ 2) := by
        linarith [hid, sq_nonneg (c1 * v 2 - c2 * v 1)]
      exact hcs.trans (mul_le_mul_of_nonneg_right (add_le_add hcoeff1 hcoeff2) (by positivity))
    have hv0_sq : ((1 / 100 : ℝ) * v 0) ^ 2 ≤ 2 * y10 ^ 2 + 2 * rem ^ 2 := by
      have h0eq : (1 / 100 : ℝ) * v 0 = y10 - rem := by dsimp only [rem, c1, c2]; linarith
      have hid0 : (y10 - rem) ^ 2 = 2 * y10 ^ 2 + 2 * rem ^ 2 - (y10 + rem) ^ 2 := by ring
      rw [h0eq]
      linarith [hid0, sq_nonneg (y10 + rem)]
    have hrem_Y : 2 * rem ^ 2 ≤ 3 * Y_sq := by
      have h1 : rem ^ 2 ≤ ((101 / 100) ^ 2 + (21 / 100) ^ 2) * ((100 / 81 : ℝ) * Y_sq) :=
        hrem_sq.trans (mul_le_mul_of_nonneg_left hS_Y (by positivity))
      have hY_nn : 0 ≤ Y_sq := add_nonneg (sq_nonneg _) (sq_nonneg _)
      calc 2 * rem ^ 2
          ≤ 2 * (((101 / 100) ^ 2 + (21 / 100) ^ 2) * ((100 / 81 : ℝ) * Y_sq)) :=
            mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ ≤ 3 * Y_sq := by
            rw [show 2 * (((101 / 100 : ℝ) ^ 2 + (21 / 100) ^ 2) * ((100 / 81 : ℝ) * Y_sq)) =
              (5321 / 2025 : ℝ) * Y_sq by ring]
            exact mul_le_mul_of_nonneg_right (by norm_num) hY_nn
    have hv0_bound : v 0 ^ 2 ≤ 30000 * normSq := by
      have hv0_scaled : ((1 / 100 : ℝ) * v 0) ^ 2 ≤ 3 * normSq := by
        have hY_sum : y10 ^ 2 + Y_sq ≤ normSq := by dsimp only [Y_sq]; linarith
        linarith [hv0_sq, hrem_Y, hY_sum, sq_nonneg y10]
      linarith
    have hv12_bound : v 1 ^ 2 + v 2 ^ 2 ≤ 2 * normSq := by
      have hY_nn : 0 ≤ normSq := sq_nonneg _
      have h2 := mul_le_mul_of_nonneg_left hY_norm (by norm_num : (0 : ℝ) ≤ 100 / 81)
      linarith [hS_Y, h2]
    refine (sq_le_sq₀ (mul_nonneg (by positivity) (euclidNorm_nonneg _))
      (euclidNorm_nonneg _)).mp ?_
    rw [mul_pow, euclidNorm_sq, dotProduct, Fin.sum_univ_three]
    change (1 / 200 : ℝ) ^ 2 * (v 0 * v 0 + v 1 * v 1 + v 2 * v 2) ≤ normSq
    have hs0 : v 0 * v 0 = v 0 ^ 2 := (sq _).symm
    have hs1 : v 1 * v 1 = v 1 ^ 2 := (sq _).symm
    have hs2 : v 2 * v 2 = v 2 ^ 2 := (sq _).symm
    rw [hs0, hs1, hs2]
    have hnorm_nn : 0 ≤ normSq := sq_nonneg _
    have hsum_v : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≤ 30002 * normSq := by linarith
    calc (1 / 200 : ℝ) ^ 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)
        ≤ (1 / 200 : ℝ) ^ 2 * (30002 * normSq) :=
          mul_le_mul_of_nonneg_left hsum_v (by positivity)
      _ = (30002 / 40000 : ℝ) * normSq := by ring
      _ ≤ 1 * normSq := mul_le_mul_of_nonneg_right (by norm_num) hnorm_nn
      _ = normSq := one_mul _
  have hlt : 2 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_euclideanSpace]; decide
  let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) := ⟨2, hlt⟩
  let w := Cᵀ.toEuclideanLin.rightSingularBasis idx
  have hw_norm : euclidNorm w.ofLp = 1 := by
    rw [euclidNorm_eq_norm_toLp]
    exact Cᵀ.toEuclideanLin.rightSingularBasis.orthonormal.norm_eq_one idx
  have hw_app : euclidNorm (Cᵀ *ᵥ w.ofLp) = C.singularValue 2 := by
    rw [← Matrix.singularValue_transpose, Matrix.singularValue_def, euclidNorm_eq_norm_toLp]
    exact Cᵀ.toEuclideanLin.norm_apply_rightSingularBasis idx
  have hw_low := hlow w.ofLp
  change (1 / 200 : ℝ) * euclidNorm w.ofLp ≤ euclidNorm (Cᵀ *ᵥ w.ofLp) at hw_low
  rw [hw_norm, hw_app, mul_one] at hw_low
  exact hw_low

theorem gammaPk_ex2SingleSigmaPk_ge : (1 / 200 : ℝ) ≤ gammaPk ex2SingleSigmaPk := by
  rw [gammaPk_def]
  refine le_csInf (ex2SingleSigmaPk_nonempty.image _) ?_
  rintro _ ⟨p, hp, rfl⟩
  rw [ex2SingleSigmaPk_def] at hp
  rcases hp with ⟨α, β, hα, hβ, rfl⟩
  dsimp only
  rw [show Fintype.card (Fin 3) - 1 = 2 from by rw [Fintype.card_fin]]
  exact controllability_ex2Single_singularValue_ge hα hβ

/-- Controllability radius comparison `γ_pk(ex2SingleSigmaPk) ≤ γ_pk(ex2NetworkSigmaPk N)` for
every `N > 0`. -/
theorem gammaPk_ex2Single_le_gammaPk_ex2Network {N : ℕ} (hN : 0 < N) :
    gammaPk ex2SingleSigmaPk ≤ gammaPk (ex2NetworkSigmaPk N) := by
  rw [gammaPk_def, gammaPk_def]
  refine le_csInf ((ex2NetworkSigmaPk_nonempty N).image _) ?_
  rintro _ ⟨p, hp, rfl⟩
  rw [ex2NetworkSigmaPk_def] at hp
  rcases hp with ⟨α, β, hα, hβ, rfl⟩
  dsimp only
  let f : Fin N × (Fin (Fintype.card (Fin 3)) × Fin 2) →
      Fin (Fintype.card (Fin N × Fin 3)) × (Fin N × Fin 2) :=
    fun c ↦ (⟨(c.2.1 : ℕ), by
      simp only [Fintype.card_prod, Fintype.card_fin]
      have hlt : (c.2.1 : ℕ) < 3 := by simpa only [Fintype.card_fin] using c.2.1.isLt
      nlinarith⟩, (c.1, c.2.2))
  have hf : Function.Injective f := by
    rintro ⟨u₁, j₁, a₁⟩ ⟨u₂, j₂, a₂⟩ heq
    have hu : u₁ = u₂ := congrArg (fun x ↦ x.2.1) heq
    have ha : a₁ = a₂ := congrArg (fun x ↦ x.2.2) heq
    have h1 := congrArg Fin.val (congrArg Prod.fst heq)
    dsimp [f] at h1
    exact Prod.ext hu (Prod.ext (Fin.ext h1) ha)
  have hsub : ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ
        Matrix.controllabilityMatrix (ex2A α) (ex2B β)) =
      (Matrix.controllabilityMatrix (ex2NetworkA N α) (ex2NetworkB N β)).submatrix id f := by
    ext ⟨u, i⟩ ⟨v, j, a⟩
    rw [Matrix.submatrix_apply, id_eq]
    dsimp only [f]
    simp only [Matrix.kronecker_apply, Matrix.one_apply, Matrix.controllabilityMatrix_apply,
      ex2NetworkA_def, ex2NetworkB_def, pow_one_kronecker, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one]
  have hle := Matrix.singularValue_submatrix_le
    (Matrix.controllabilityMatrix (ex2NetworkA N α) (ex2NetworkB N β))
    Function.injective_id hf (3 * N - 1)
  rw [← hsub, singularValue_one_kronecker hN] at hle
  have hdiv : (3 * N - 1) / N = 2 := by
    have h2 : 2 * N + (N - 1) = 3 * N - 1 := by omega
    rw [← h2, Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt (by omega), zero_add]
  have hcard : Fintype.card (Fin N × Fin 3) - 1 = 3 * N - 1 := by
    simp only [Fintype.card_prod, Fintype.card_fin]; ring_nf
  rw [hdiv] at hle
  rw [hcard]
  have hsing := gammaPk_le_of_mem (S := ex2SingleSigmaPk)
    (by rw [ex2SingleSigmaPk_def]; exact ⟨α, β, hα, hβ, rfl⟩)
  rw [gammaPk_def, show Fintype.card (Fin 3) - 1 = 2 from by rw [Fintype.card_fin]] at hsing
  exact hsing.trans hle

theorem gammaPk_ex2NetworkSigmaPk_ge {N : ℕ} (hN : 0 < N) :
    (1 / 200 : ℝ) ≤ gammaPk (ex2NetworkSigmaPk N) :=
  gammaPk_ex2SingleSigmaPk_ge.trans (gammaPk_ex2Single_le_gammaPk_ex2Network hN)

end UniformAnalyticalBounds

/-! ### 2. Repaired Network Design Inequality and Explicit Minimal-Horizon Input -/

section NetworkExperimentDesign

/-- Network-level `d_pk^{(3)} = sup_{(A,B) ∈ Σ_pk} ‖d_A^{(3)}‖_1 / σ_{8N}(D_A^{(3)})`
(`examples.tex:265`, repairing the printed `σ_8(D_A^{(k)})` index to `σ_{8N}`). -/
noncomputable def ex2DPk (N : ℕ) : ℝ :=
  sSup ((fun p : Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ ×
      Matrix (Fin N × Fin 3) (Fin N × Fin 2) ℝ ↦
    l1Norm (annihilatingCoeffs p.1 3) /
      (DA p.1 (Fin N × Fin 2) 3).singularValue (8 * N - 1)) '' ex2NetworkSigmaPk N)

theorem ex2DPk_def (N : ℕ) :
    ex2DPk N = sSup ((fun p : Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ ×
        Matrix (Fin N × Fin 3) (Fin N × Fin 2) ℝ ↦
      l1Norm (annihilatingCoeffs p.1 3) /
        (DA p.1 (Fin N × Fin 2) 3).singularValue (8 * N - 1)) '' ex2NetworkSigmaPk N) := by rfl

/-- Network-level `μ_pk^{(3)} = sup_{(A,B) ∈ Σ_pk} ‖M_A^{(3)}‖` (`examples.tex:265`). -/
noncomputable def ex2MuPk (N : ℕ) : ℝ :=
  sSup ((fun p : Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ ×
      Matrix (Fin N × Fin 3) (Fin N × Fin 2) ℝ ↦
    Matrix.spectralNorm (MA p.1 3)) '' ex2NetworkSigmaPk N)

theorem ex2MuPk_def (N : ℕ) :
    ex2MuPk N = sSup ((fun p : Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ ×
        Matrix (Fin N × Fin 3) (Fin N × Fin 2) ℝ ↦
      Matrix.spectralNorm (MA p.1 3)) '' ex2NetworkSigmaPk N) := by rfl

theorem ex2DPk_le {N : ℕ} (hN : 0 < N) : ex2DPk N ≤ 144 := by
  rw [ex2DPk_def]
  refine csSup_le ((ex2NetworkSigmaPk_nonempty N).image _) ?_
  rintro _ ⟨p, hp, rfl⟩
  rw [ex2NetworkSigmaPk_def] at hp
  rcases hp with ⟨α, _, hα, _, rfl⟩
  dsimp only
  rw [annihilatingCoeffs_ex2NetworkA hN]
  have hd : l1Norm (annihilatingCoeffs (ex2A α) 3) ≤ 9 := l1Norm_annihilatingCoeffs_ex2A_le hα
  have hD : (1 / 16 : ℝ) ≤ (DA (ex2NetworkA N α) (Fin N × Fin 2) 3).singularValue (8 * N - 1) :=
    singularValue_DA_ex2NetworkA_ge hN hα
  rw [div_le_iff₀ (by linarith)]
  linarith

theorem ex2MuPk_le {N : ℕ} (hN : 0 < N) : ex2MuPk N ≤ 3 := by
  rw [ex2MuPk_def]
  refine csSup_le ((ex2NetworkSigmaPk_nonempty N).image _) ?_
  rintro _ ⟨p, hp, rfl⟩
  rw [ex2NetworkSigmaPk_def] at hp
  rcases hp with ⟨α, _, hα, _, rfl⟩
  dsimp only
  rw [spectralNorm_MA_ex2NetworkA hN]
  exact spectralNorm_MA_ex2A_le hα

private lemma ex2DPk_bddAbove {N : ℕ} (hN : 0 < N) :
    BddAbove ((fun p : Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ ×
        Matrix (Fin N × Fin 3) (Fin N × Fin 2) ℝ ↦
      l1Norm (annihilatingCoeffs p.1 3) /
        (DA p.1 (Fin N × Fin 2) 3).singularValue (8 * N - 1)) '' ex2NetworkSigmaPk N) :=
  ⟨144, by
    rintro _ ⟨p, hp, rfl⟩
    rw [ex2NetworkSigmaPk_def] at hp
    rcases hp with ⟨α, _, hα, _, rfl⟩
    dsimp only
    rw [annihilatingCoeffs_ex2NetworkA hN, div_le_iff₀
      (by linarith [singularValue_DA_ex2NetworkA_ge hN hα])]
    linarith [l1Norm_annihilatingCoeffs_ex2A_le hα, singularValue_DA_ex2NetworkA_ge hN hα]⟩

private lemma ex2MuPk_bddAbove {N : ℕ} (hN : 0 < N) :
    BddAbove ((fun p : Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ ×
        Matrix (Fin N × Fin 3) (Fin N × Fin 2) ℝ ↦
      Matrix.spectralNorm (MA p.1 3)) '' ex2NetworkSigmaPk N) :=
  ⟨3, by
    rintro _ ⟨p, hp, rfl⟩
    rw [ex2NetworkSigmaPk_def] at hp
    rcases hp with ⟨α, _, hα, _, rfl⟩
    dsimp only
    rw [spectralNorm_MA_ex2NetworkA hN]
    exact spectralNorm_MA_ex2A_le hα⟩

private lemma singularValue_MAB_ex2Single_ge {α : Fin 3 → ℝ} {β : Fin 2 → ℝ}
    (hβ : euclidNorm β ≤ 1 / 10) :
    (Matrix.controllabilityMatrix (ex2A α) (ex2B β)).singularValue 2 ≤
      (MAB (ex2A α) (ex2B β) 3).singularValue 4 := by
  let C := Matrix.controllabilityMatrix (ex2A α) (ex2B β)
  have hC_mul : ∀ w : Fin 3 → ℝ, C.singularValue 2 * euclidNorm w ≤ euclidNorm (Cᵀ *ᵥ w) :=
    fun w ↦ by
      have h := Matrix.minSingularValue_mul_norm_le Cᵀ (WithLp.toLp 2 w)
      rw [minSingularValue_eq_singularValue, Matrix.singularValue_transpose,
        show Fintype.card (Fin 3) - 1 = 2 from by rw [Fintype.card_fin],
        ← euclidNorm_eq_norm_toLp] at h
      change C.singularValue 2 * euclidNorm w ≤ ‖WithLp.toLp 2 (Cᵀ *ᵥ w)‖ at h
      rwa [← euclidNorm_eq_norm_toLp] at h
  have hC_le_one : C.singularValue 2 ≤ 1 := by
    let v₀ : Fin 3 → ℝ := ![1, 0, 0]
    have hv₀ : euclidNorm v₀ = 1 := by simp [euclidNorm_def, dotProduct, v₀, Fin.sum_univ_three]
    have hle := hC_mul v₀
    rw [hv₀, mul_one] at hle
    have he : ∀ (j : Fin (Fintype.card (Fin 3))) (a : Fin 2), |(Cᵀ *ᵥ v₀) (j, a)| ≤ 1 / 10 := by
      intro j a
      have hb0 : |β 0| ≤ 1 / 10 := abs_coord_le_euclidNorm hβ 0
      have hb1 : |β 1| ≤ 1 / 10 := abs_coord_le_euclidNorm hβ 1
      obtain ⟨_, _⟩ := abs_le.mp hb0
      obtain ⟨_, _⟩ := abs_le.mp hb1
      have hct : (Cᵀ *ᵥ v₀) (j, a) = (ex2A α ^ (j : ℕ) * ex2B β) 0 a := by
        simp [C, v₀, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Matrix.controllabilityMatrix_apply, Fin.sum_univ_three]
      rw [hct]
      have hj0 : (j : ℕ) = 0 ∨ (j : ℕ) = 1 ∨ (j : ℕ) = 2 := by
        have := j.isLt; simp only [Fintype.card_fin] at this; omega
      have ha0 : a = 0 ∨ a = 1 := by fin_cases a <;> simp
      rcases ha0 with rfl | rfl <;> rcases hj0 with hj | hj | hj
      · rw [hj, pow_zero, Matrix.one_mul]; simp [ex2B_def]
      · rw [hj, pow_one]
        have hr : (ex2A α * ex2B β) 0 0 = 1 / 100 := by
          simp [ex2A_def, ex2B_def, Matrix.mul_apply, Fin.sum_univ_three]
        rw [hr]; norm_num
      · rw [hj, pow_two, Matrix.mul_assoc]
        have hr : (ex2A α * (ex2A α * ex2B β)) 0 0 = 2 / 100 + (1 / 10000) * β 1 := by
          simp [ex2A_def, ex2B_def, Matrix.mul_apply, Fin.sum_univ_three]; ring
        rw [hr]; exact abs_le.mpr ⟨by linarith, by linarith⟩
      · rw [hj, pow_zero, Matrix.one_mul]; simp [ex2B_def]
      · rw [hj, pow_one]
        have hr : (ex2A α * ex2B β) 0 1 = (1 / 100) * β 0 := by
          simp [ex2A_def, ex2B_def, Matrix.mul_apply, Fin.sum_univ_three]
        rw [hr]; exact abs_le.mpr ⟨by linarith, by linarith⟩
      · rw [hj, pow_two, Matrix.mul_assoc]
        have hr : (ex2A α * (ex2A α * ex2B β)) 0 1 = (2 / 100) * β 0 + 1 / 10000 := by
          simp [ex2A_def, ex2B_def, Matrix.mul_apply, Fin.sum_univ_three]; ring
        rw [hr]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hsq1 : euclidNorm (Cᵀ *ᵥ v₀) ^ 2 ≤ 1 := by
      rw [euclidNorm_sq, dotProduct]
      calc ∑ c : Fin (Fintype.card (Fin 3)) × Fin 2, (Cᵀ *ᵥ v₀) c * (Cᵀ *ᵥ v₀) c
          ≤ ∑ _c : Fin (Fintype.card (Fin 3)) × Fin 2, (1 / 100 : ℝ) := by
            refine Finset.sum_le_sum fun ⟨j, a⟩ _ ↦ ?_
            have h1 := pow_le_pow_left₀ (abs_nonneg _) (he j a) 2
            rw [sq_abs] at h1
            simpa only [sq] using h1.trans (by norm_num)
        _ ≤ 1 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              nsmul_eq_mul]
            norm_num
    have hnorm1 : euclidNorm (Cᵀ *ᵥ v₀) ≤ 1 :=
      (sq_le_sq₀ (euclidNorm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using hsq1)
    exact hle.trans hnorm1
  have hMAB_v : ∀ v : Fin 3 ⊕ Fin 2 → ℝ,
      C.singularValue 2 * euclidNorm v ≤ euclidNorm ((MAB (ex2A α) (ex2B β) 3)ᵀ *ᵥ v) := by
    intro v
    refine (sq_le_sq₀ (mul_nonneg (Matrix.singularValue_nonneg _ _) (euclidNorm_nonneg _))
      (euclidNorm_nonneg _)).mp ?_
    have hMAB_sq : euclidNorm ((MAB (ex2A α) (ex2B β) 3)ᵀ *ᵥ v) ^ 2 =
        euclidNorm (Cᵀ *ᵥ (v ∘ Sum.inl)) ^ 2 + euclidNorm (v ∘ Sum.inr) ^ 2 := by
      rw [euclidNorm_sq, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_succ]
      have h0 : (∑ a : Fin 2, ((MAB (ex2A α) (ex2B β) 3)ᵀ *ᵥ v) (0, a) *
          ((MAB (ex2A α) (ex2B β) 3)ᵀ *ᵥ v) (0, a)) = euclidNorm (v ∘ Sum.inr) ^ 2 := by
        rw [euclidNorm_sq, dotProduct]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have heq : ((MAB (ex2A α) (ex2B β) 3)ᵀ *ᵥ v) (0, a) = v (Sum.inr a) := by
          rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
          have hL : (∑ i : Fin 3, (MAB (ex2A α) (ex2B β) 3)ᵀ (0, a) (Sum.inl i) *
              v (Sum.inl i)) = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [Matrix.transpose_apply]
          have hR : (∑ b : Fin 2, (MAB (ex2A α) (ex2B β) 3)ᵀ (0, a) (Sum.inr b) *
              v (Sum.inr b)) = v (Sum.inr a) := by
            rw [Finset.sum_eq_single a]
            · simp [Matrix.transpose_apply]
            · intro b _ hba; simp [Matrix.transpose_apply, Matrix.one_apply_ne hba]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          rw [hL, zero_add, hR]
        rw [heq]; rfl
      have htail : (∑ j : Fin 3, ∑ a : Fin 2,
          ((MAB (ex2A α) (ex2B β) 3)ᵀ *ᵥ v) (j.succ, a) *
            ((MAB (ex2A α) (ex2B β) 3)ᵀ *ᵥ v) (j.succ, a)) =
          euclidNorm (Cᵀ *ᵥ (v ∘ Sum.inl)) ^ 2 := by
        rw [euclidNorm_sq, dotProduct, Fintype.sum_prod_type]
        refine Fintype.sum_equiv (finCongr (Fintype.card_fin 3).symm) _ _ fun j ↦ ?_
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have heq : ((MAB (ex2A α) (ex2B β) 3)ᵀ *ᵥ v) (j.succ, a) =
            (Cᵀ *ᵥ (v ∘ Sum.inl)) (finCongr (Fintype.card_fin 3).symm j, a) := by
          rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.mulVec, dotProduct]
          have hR : (∑ b : Fin 2, (MAB (ex2A α) (ex2B β) 3)ᵀ (j.succ, a) (Sum.inr b) *
              v (Sum.inr b)) = 0 :=
            Finset.sum_eq_zero fun b _ ↦ by simp [Matrix.transpose_apply]
          rw [hR, add_zero]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [C, Matrix.transpose_apply, Matrix.controllabilityMatrix_apply]
        rw [heq]
      rw [h0, htail, add_comm]
    rw [mul_pow, hMAB_sq]
    have hC_sq : C.singularValue 2 ^ 2 * euclidNorm (v ∘ Sum.inl) ^ 2 ≤
        euclidNorm (Cᵀ *ᵥ (v ∘ Sum.inl)) ^ 2 := by
      simpa only [mul_pow] using
        pow_le_pow_left₀ (mul_nonneg (Matrix.singularValue_nonneg _ _) (euclidNorm_nonneg _))
          (hC_mul (v ∘ Sum.inl)) 2
    have h1_sq : C.singularValue 2 ^ 2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (Matrix.singularValue_nonneg _ _) hC_le_one 2
    have hR_sq : C.singularValue 2 ^ 2 * euclidNorm (v ∘ Sum.inr) ^ 2 ≤
        euclidNorm (v ∘ Sum.inr) ^ 2 := mul_le_of_le_one_left (sq_nonneg _) h1_sq
    have hv_sq : euclidNorm v ^ 2 =
        euclidNorm (v ∘ Sum.inl) ^ 2 + euclidNorm (v ∘ Sum.inr) ^ 2 := by
      simp [euclidNorm_sq, dotProduct, Fintype.sum_sum_type]
    rw [hv_sq, mul_add]
    exact add_le_add hC_sq hR_sq
  have hlt : 4 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 3 ⊕ Fin 2)) := by
    rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; decide
  let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3 ⊕ Fin 2))) := ⟨4, hlt⟩
  let w := (MAB (ex2A α) (ex2B β) 3)ᵀ.toEuclideanLin.rightSingularBasis idx
  have hw_norm : euclidNorm w.ofLp = 1 := by
    rw [euclidNorm_eq_norm_toLp]
    exact (MAB (ex2A α) (ex2B β) 3)ᵀ.toEuclideanLin.rightSingularBasis.orthonormal.norm_eq_one idx
  have hw_app : euclidNorm ((MAB (ex2A α) (ex2B β) 3)ᵀ *ᵥ w.ofLp) =
      (MAB (ex2A α) (ex2B β) 3).singularValue 4 := by
    rw [← Matrix.singularValue_transpose, Matrix.singularValue_def, euclidNorm_eq_norm_toLp]
    exact (MAB (ex2A α) (ex2B β) 3)ᵀ.toEuclideanLin.norm_apply_rightSingularBasis idx
  have hw_low := hMAB_v w.ofLp
  change C.singularValue 2 * euclidNorm w.ofLp ≤
    euclidNorm ((MAB (ex2A α) (ex2B β) 3)ᵀ *ᵥ w.ofLp) at hw_low
  rw [hw_norm, hw_app, mul_one] at hw_low
  exact hw_low

/-- **Repaired `\eqref{eq:ineq_random_search}` sufficiency for Example 2 (`examples.tex:260-264`,
`appendix.tex:555-583`)**: for every `N > 0`, any `IsPE u 4` input on `m = Fin N × Fin 2` whose
smallest depth-`4` Hankel singular value `σ_{8N}(H_4(u))` (repaired from `σ_8(H_4(u))`)
satisfies the threshold using `ex2DPk N` (`σ_{8N}(D_A^{(3)})`), `ex2MuPk N`, and the single-agent
controllability radius `gammaPk ex2SingleSigmaPk` (repaired from `gammaPk (ex2NetworkSigmaPk N)`,
which for `N ≥ 2` strictly exceeds `σ_{5N}(M_{A,B}^{(3)})` at `(0, 0)`) is `ex2NetworkSigmaPk N`-
universal for `ρ = 10⁻²` under noise `ε = 10⁻⁴`. -/
theorem ex2Network_isUniversalInput_of_ineq {N : ℕ} (hN : 0 < N) {T : ℕ} (hT : 0 < T)
    {u : Fin T → (Fin N × Fin 2) → ℝ} (hPE : IsPE u 4)
    (hsig : ex2Eps * Real.sqrt T * (ex2DPk N / gammaPk ex2SingleSigmaPk) *
        (ex2MuPk N * Real.sqrt ((3 : ℝ) + 1) + 1 / ex2Rho) ≤
      (hankelH u 4).singularValue (8 * N - 1)) :
    IsUniversalInput (ex2NetworkSigmaPk N) ex2Eps ex2Rho T u := by
  have hε : 0 < ex2Eps := by rw [ex2Eps_def]; norm_num
  have hρ : 0 < ex2Rho := by rw [ex2Rho_def]; norm_num
  have hDPk_nn : 0 ≤ ex2DPk N := by
    rw [ex2DPk_def]
    refine Real.sSup_nonneg ?_
    rintro _ ⟨q, _, rfl⟩
    exact div_nonneg (l1Norm_nonneg _) (Matrix.singularValue_nonneg _ _)
  have : Nonempty (Fin N × Fin 3) := ⟨(⟨0, hN⟩, 0)⟩
  have : Nonempty (Fin N × Fin 2) := ⟨(⟨0, hN⟩, 0)⟩
  refine th_open_design_noisy hε hρ (ex2NetworkSigmaPk_subset_minPolyDegLe hN) hT ?_
  rintro p hp
  rw [ex2NetworkSigmaPk_def] at hp
  rcases hp with ⟨α, β, hα, hβ, rfl⟩
  have hdeg : (minpoly ℝ (ex2NetworkA N α)).natDegree ≤ 3 :=
    (natDegree_minpoly_ex2NetworkA hN α).le
  have hgamma_pos : 0 < gammaPk ex2SingleSigmaPk := by
    linarith [gammaPk_ex2SingleSigmaPk_ge]
  have hd_le : l1Norm (annihilatingCoeffs (ex2NetworkA N α) 3) /
      (DA (ex2NetworkA N α) (Fin N × Fin 2) 3).singularValue (8 * N - 1) ≤ ex2DPk N := by
    rw [ex2DPk_def]
    exact le_csSup (ex2DPk_bddAbove hN)
      ⟨(ex2NetworkA N α, ex2NetworkB N β),
        (by rw [ex2NetworkSigmaPk_def]; exact ⟨α, β, hα, hβ, rfl⟩), rfl⟩
  have hmu_le : Matrix.spectralNorm (MA (ex2NetworkA N α) 3) ≤ ex2MuPk N := by
    rw [ex2MuPk_def]
    exact le_csSup (ex2MuPk_bddAbove hN)
      ⟨(ex2NetworkA N α, ex2NetworkB N β),
        (by rw [ex2NetworkSigmaPk_def]; exact ⟨α, β, hα, hβ, rfl⟩), rfl⟩
  have hDA_pos : 0 < (DA (ex2NetworkA N α) (Fin N × Fin 2) 3).singularValue (8 * N - 1) := by
    linarith [singularValue_DA_ex2NetworkA_ge hN hα]
  have hMAB_lb : gammaPk ex2SingleSigmaPk ≤
      (MAB (ex2NetworkA N α) (ex2NetworkB N β) 3).singularValue (5 * N - 1) := by
    rw [singularValue_MAB_ex2Network hN]
    have hdiv : (5 * N - 1) / N = 4 := by
      have h4 : 4 * N + (N - 1) = 5 * N - 1 := by omega
      rw [← h4, Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt (by omega), zero_add]
    rw [hdiv]
    have hgp := gammaPk_le_of_mem (S := ex2SingleSigmaPk)
      (by rw [ex2SingleSigmaPk_def]; exact ⟨α, β, hα, hβ, rfl⟩)
    rw [show Fintype.card (Fin 3) - 1 = 2 from by rw [Fintype.card_fin]] at hgp
    exact hgp.trans (singularValue_MAB_ex2Single_ge hβ)
  have hMAB_rank : (MAB (ex2NetworkA N α) (ex2NetworkB N β) 3).rank = 5 * N := by
    have h5 : 0 < (MAB (ex2NetworkA N α) (ex2NetworkB N β) 3).singularValue (5 * N - 1) :=
      lt_of_lt_of_le hgamma_pos hMAB_lb
    have hr_lt := (Matrix.singularValue_pos_iff _ _).mp h5
    have hr_le := Matrix.rank_le_card_height (MAB (ex2NetworkA N α) (ex2NetworkB N β) 3)
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin] at hr_le
    omega
  have hDA_rank : (DA (ex2NetworkA N α) (Fin N × Fin 2) 3).rank = 4 * (2 * N) := by
    have hr := rank_DA (m := Fin N × Fin 2) hdeg
    simp only [Fintype.card_prod, Fintype.card_fin] at hr
    rw [hr]; ring
  have hH_rank : (hankelH u 4).rank = 2 * N * 4 := by
    rw [isPE_iff] at hPE
    have hr := hPE.2
    simp only [Fintype.card_prod, Fintype.card_fin] at hr
    rw [hr]; ring
  have hcard_row : Fintype.card (Fin 4 × (Fin N × Fin 2)) = 8 * N := by
    simp only [Fintype.card_prod, Fintype.card_fin]; ring
  have hcard_sum : Fintype.card ((Fin N × Fin 3) ⊕ (Fin N × Fin 2)) = 5 * N := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
  have hDA_H_rank : (DA (ex2NetworkA N α) (Fin N × Fin 2) 3 * hankelH u 4).rank = 8 * N := by
    rw [rank_mul_eq_left_of_rank_eq_row (by rw [hH_rank, hcard_row]; ring), hDA_rank]
    ring
  have hgr1 : (DA (ex2NetworkA N α) (Fin N × Fin 2) 3).singularValue (8 * N - 1) *
      (hankelH u 4).singularValue (8 * N - 1) ≤
      (DA (ex2NetworkA N α) (Fin N × Fin 2) 3 * hankelH u 4).singularValue (8 * N - 1) := by
    have h := singularValue_mul_ge_of_rank_eq_row
      (M := DA (ex2NetworkA N α) (Fin N × Fin 2) 3) (N := hankelH u 4)
      (by rw [hDA_rank, hcard_row]; ring)
      (by rw [hH_rank, hcard_row]; ring)
    simpa only [hcard_row] using h
  have hgr2 : (MAB (ex2NetworkA N α) (ex2NetworkB N β) 3).singularValue (5 * N - 1) *
      (DA (ex2NetworkA N α) (Fin N × Fin 2) 3 * hankelH u 4).singularValue (8 * N - 1) ≤
      (MAB (ex2NetworkA N α) (ex2NetworkB N β) 3 *
        DA (ex2NetworkA N α) (Fin N × Fin 2) 3 * hankelH u 4).singularValue (5 * N - 1) := by
    have h := singularValue_mul_ge_of_rank_eq_row
      (M := MAB (ex2NetworkA N α) (ex2NetworkB N β) 3)
      (N := DA (ex2NetworkA N α) (Fin N × Fin 2) 3 * hankelH u 4)
      (by rw [hMAB_rank, hcard_sum]) (by rw [hDA_H_rank, hcard_row])
    rw [← Matrix.mul_assoc] at h
    simpa only [hcard_sum, hcard_row] using h
  have hmult : gammaPk ex2SingleSigmaPk *
      ((DA (ex2NetworkA N α) (Fin N × Fin 2) 3).singularValue (8 * N - 1) *
        (hankelH u 4).singularValue (8 * N - 1)) ≤
      (MAB (ex2NetworkA N α) (ex2NetworkB N β) 3 *
        DA (ex2NetworkA N α) (Fin N × Fin 2) 3 * hankelH u 4).singularValue (5 * N - 1) := by
    have h1 := mul_le_mul hMAB_lb hgr1
      (mul_nonneg hDA_pos.le (Matrix.singularValue_nonneg _ _))
      (Matrix.singularValue_nonneg _ _)
    exact h1.trans hgr2
  have hrhs_le : ex2Eps * Real.sqrt ((T : ℝ) * ((3 : ℝ) + 1)) *
      l1Norm (annihilatingCoeffs (ex2NetworkA N α) 3) *
      Matrix.spectralNorm (MA (ex2NetworkA N α) 3) +
      (ex2Eps / ex2Rho) * Real.sqrt T * l1Norm (annihilatingCoeffs (ex2NetworkA N α) 3) ≤
      gammaPk ex2SingleSigmaPk *
        ((DA (ex2NetworkA N α) (Fin N × Fin 2) 3).singularValue (8 * N - 1) *
          (hankelH u 4).singularValue (8 * N - 1)) := by
    have hsqrt_mul : Real.sqrt ((T : ℝ) * ((3 : ℝ) + 1)) = Real.sqrt T * Real.sqrt ((3 : ℝ) + 1) :=
      Real.sqrt_mul (Nat.cast_nonneg T) _
    have hterm1 : ex2Eps * Real.sqrt T * l1Norm (annihilatingCoeffs (ex2NetworkA N α) 3) *
        (Matrix.spectralNorm (MA (ex2NetworkA N α) 3) * Real.sqrt ((3 : ℝ) + 1) + 1 / ex2Rho) ≤
        ex2Eps * Real.sqrt T * (ex2DPk N *
          (DA (ex2NetworkA N α) (Fin N × Fin 2) 3).singularValue (8 * N - 1)) *
        (ex2MuPk N * Real.sqrt ((3 : ℝ) + 1) + 1 / ex2Rho) := by
      have hd' : l1Norm (annihilatingCoeffs (ex2NetworkA N α) 3) ≤
          ex2DPk N * (DA (ex2NetworkA N α) (Fin N × Fin 2) 3).singularValue (8 * N - 1) :=
        (div_le_iff₀ hDA_pos).mp hd_le
      have hbr : Matrix.spectralNorm (MA (ex2NetworkA N α) 3) * Real.sqrt ((3 : ℝ) + 1) +
          1 / ex2Rho ≤ ex2MuPk N * Real.sqrt ((3 : ℝ) + 1) + 1 / ex2Rho := by
        have hmu_s := mul_le_mul_of_nonneg_right hmu_le (Real.sqrt_nonneg ((3 : ℝ) + 1))
        exact add_le_add hmu_s le_rfl
      have hb_nn : 0 ≤ Matrix.spectralNorm (MA (ex2NetworkA N α) 3) * Real.sqrt ((3 : ℝ) + 1) +
          1 / ex2Rho :=
        add_nonneg (mul_nonneg (Matrix.spectralNorm_nonneg _) (Real.sqrt_nonneg _))
          (div_nonneg zero_le_one hρ.le)
      have heps_sqrt_nn : 0 ≤ ex2Eps * Real.sqrt T := mul_nonneg hε.le (Real.sqrt_nonneg _)
      have hmul1 : ex2Eps * Real.sqrt T * l1Norm (annihilatingCoeffs (ex2NetworkA N α) 3) ≤
          ex2Eps * Real.sqrt T *
            (ex2DPk N * (DA (ex2NetworkA N α) (Fin N × Fin 2) 3).singularValue (8 * N - 1)) :=
        mul_le_mul_of_nonneg_left hd' heps_sqrt_nn
      exact mul_le_mul hmul1 hbr hb_nn
        (mul_nonneg heps_sqrt_nn (mul_nonneg hDPk_nn hDA_pos.le))
    have hmul_pos : 0 ≤ gammaPk ex2SingleSigmaPk *
        (DA (ex2NetworkA N α) (Fin N × Fin 2) 3).singularValue (8 * N - 1) :=
      mul_nonneg hgamma_pos.le hDA_pos.le
    have hscaled := mul_le_mul_of_nonneg_left hsig hmul_pos
    have hcancel : gammaPk ex2SingleSigmaPk *
        (DA (ex2NetworkA N α) (Fin N × Fin 2) 3).singularValue (8 * N - 1) *
        (ex2Eps * Real.sqrt T * (ex2DPk N / gammaPk ex2SingleSigmaPk) *
          (ex2MuPk N * Real.sqrt ((3 : ℝ) + 1) + 1 / ex2Rho)) =
        ex2Eps * Real.sqrt T * (ex2DPk N *
          (DA (ex2NetworkA N α) (Fin N × Fin 2) 3).singularValue (8 * N - 1)) *
        (ex2MuPk N * Real.sqrt ((3 : ℝ) + 1) + 1 / ex2Rho) := by
      field_simp [hgamma_pos.ne']
    have hEqL : ex2Eps * Real.sqrt ((T : ℝ) * ((3 : ℝ) + 1)) *
        l1Norm (annihilatingCoeffs (ex2NetworkA N α) 3) *
        Matrix.spectralNorm (MA (ex2NetworkA N α) 3) +
        (ex2Eps / ex2Rho) * Real.sqrt T * l1Norm (annihilatingCoeffs (ex2NetworkA N α) 3) =
        ex2Eps * Real.sqrt T * l1Norm (annihilatingCoeffs (ex2NetworkA N α) 3) *
          (Matrix.spectralNorm (MA (ex2NetworkA N α) 3) * Real.sqrt ((3 : ℝ) + 1) +
            1 / ex2Rho) := by
      rw [hsqrt_mul]; ring
    rw [hEqL]
    linarith [hterm1, hscaled, hcancel]
  dsimp only
  have hgoal : ex2Eps * Real.sqrt ((T : ℝ) * ((3 : ℝ) + 1)) *
      l1Norm (annihilatingCoeffs (ex2NetworkA N α) 3) *
      Matrix.spectralNorm (MA (ex2NetworkA N α) 3) +
      (ex2Eps / ex2Rho) * Real.sqrt T * l1Norm (annihilatingCoeffs (ex2NetworkA N α) 3) ≤
      (MAB (ex2NetworkA N α) (ex2NetworkB N β) 3 *
        DA (ex2NetworkA N α) (Fin N × Fin 2) 3 * hankelH u 4).singularValue (5 * N - 1) :=
    hrhs_le.trans hmult
  have hcast : (↑(3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
  have hcard_eq : Fintype.card (Fin N × Fin 3) + Fintype.card (Fin N × Fin 2) - 1 = 5 * N - 1 := by
    rw [← Fintype.card_sum, hcard_sum]
  rw [hcast, hcard_eq]
  exact hgoal

/-- Explicit minimal-horizon (`T = 8 * N + 3`) staggered-impulse input signal for the `N`-node
network of `2`-input subsystems (`examples.tex:251, 263`). -/
def ex2NetworkUniversalInput (N : ℕ) (c : ℝ) : Fin (8 * N + 3) → (Fin N × Fin 2) → ℝ :=
  fun t p ↦ if (t : ℕ) = 4 * (2 * (p.1 : ℕ) + (p.2 : ℕ)) + 3 then c else 0

theorem ex2NetworkUniversalInput_hankel_perm {N : ℕ} (hN : 0 < N) (c : ℝ) :
    let u := ex2NetworkUniversalInput N c
    (hankelH u 4).rank = (if c = 0 then 0 else 8 * N) ∧
      (hankelH u 4).singularValue (8 * N - 1) = |c| := by
  intro u
  have hLT : 4 ≤ 8 * N + 3 := by omega
  let idx : Fin 4 × (Fin N × Fin 2) → Fin (8 * N + 3 + 1 - 4) := fun r ↦
    ⟨4 * (2 * (r.2.1 : ℕ) + (r.2.2 : ℕ)) + (3 - (r.1 : ℕ)), by
      have h1 := r.1.isLt; have h2 := r.2.1.isLt; have h3 := r.2.2.isLt; omega⟩
  have hidx_inj : Function.Injective idx := by
    rintro ⟨r₁, ⟨u₁, a₁⟩⟩ ⟨r₂, ⟨u₂, a₂⟩⟩ heq
    have hval := congrArg Fin.val heq
    dsimp [idx] at hval
    have hr1 := r₁.isLt; have hr2 := r₂.isLt
    have ha1 := a₁.isLt; have ha2 := a₂.isLt
    have hr_eq : r₁ = r₂ := Fin.ext (by omega)
    subst hr_eq
    have ha_eq : a₁ = a₂ := Fin.ext (by omega)
    subst ha_eq
    have hu_eq : u₁ = u₂ := Fin.ext (by omega)
    subst hu_eq
    rfl
  have hentry : ∀ r : Fin 4 × (Fin N × Fin 2), ∀ col : Fin (8 * N + 3 + 1 - 4),
      hankelH u 4 r col = if col = idx r then c else 0 := by
    intro r col
    rw [hankelH_apply u 4 r col hLT]
    have hr1 := r.1.isLt
    dsimp only [u, ex2NetworkUniversalInput, idx]
    by_cases hcol : col = ⟨4 * (2 * (r.2.1 : ℕ) + (r.2.2 : ℕ)) + (3 - (r.1 : ℕ)), by
        have h2 := r.2.1.isLt; have h3 := r.2.2.isLt; omega⟩
    · have hval : (col : ℕ) = 4 * (2 * (r.2.1 : ℕ) + (r.2.2 : ℕ)) + (3 - (r.1 : ℕ)) :=
        congrArg Fin.val hcol
      rw [ite_eq_left (by omega), ite_eq_left hcol]
    · have hne : (r.1 : ℕ) + (col : ℕ) ≠ 4 * (2 * (r.2.1 : ℕ) + (r.2.2 : ℕ)) + 3 := by
        intro heq
        apply hcol
        apply Fin.ext
        dsimp
        omega
      rw [ite_eq_right hne, ite_eq_right hcol]
  have hgram : (hankelH u 4) * (hankelH u 4)ᵀ = c ^ 2 • 1 := by
    ext r₁ r₂
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    simp_rw [Matrix.transpose_apply, hentry]
    by_cases h12 : r₁ = r₂
    · subst h12
      rw [Finset.sum_eq_single (idx r₁)]
      · simp [sq]
      · intro col _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · have hsum : (∑ col : Fin (8 * N + 3 + 1 - 4),
          (if col = idx r₁ then c else 0) * (if col = idx r₂ then c else 0)) = 0 := by
        refine Finset.sum_eq_zero fun col _ ↦ ?_
        by_cases h1 : col = idx r₁
        · subst h1
          have h2 : idx r₁ ≠ idx r₂ := fun h ↦ h12 (hidx_inj h)
          simp [h2]
        · simp [h1]
      rw [hsum]
      simp [h12]
  have hnorm : ∀ w : Fin 4 × (Fin N × Fin 2) → ℝ,
      euclidNorm ((hankelH u 4)ᵀ *ᵥ w) = |c| * euclidNorm w := fun w ↦ by
    refine (sq_eq_sq₀ (euclidNorm_nonneg _) (mul_nonneg (abs_nonneg _) (euclidNorm_nonneg _))).mp ?_
    rw [mul_pow, sq_abs, euclidNorm_sq, euclidNorm_sq, dotProduct, dotProduct]
    have hdot : ((hankelH u 4)ᵀ *ᵥ w) ⬝ᵥ ((hankelH u 4)ᵀ *ᵥ w) =
        w ⬝ᵥ ((hankelH u 4 * (hankelH u 4)ᵀ) *ᵥ w) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
    rw [show ∑ x, ((hankelH u 4)ᵀ *ᵥ w) x * ((hankelH u 4)ᵀ *ᵥ w) x =
      ((hankelH u 4)ᵀ *ᵥ w) ⬝ᵥ ((hankelH u 4)ᵀ *ᵥ w) from rfl, hdot, hgram,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    rfl
  have hcard : Fintype.card (Fin 4 × (Fin N × Fin 2)) = 8 * N := by
    simp only [Fintype.card_prod, Fintype.card_fin]; ring
  constructor
  · by_cases hc0 : c = 0
    · subst hc0
      have h0 : hankelH u 4 = 0 := by ext r col; simp [hentry]
      simp [h0]
    · have hc_pos : 0 < |c| := abs_pos.mpr hc0
      have hinj : Function.Injective (hankelH u 4).vecMul := by
        intro w₁ w₂ hw
        have h0 : (hankelH u 4)ᵀ *ᵥ (w₁ - w₂) = 0 := by
          change w₁ ᵥ* hankelH u 4 = w₂ ᵥ* hankelH u 4 at hw
          rw [Matrix.mulVec_transpose, Matrix.sub_vecMul, hw, sub_self]
        have hn := hnorm (w₁ - w₂)
        rw [h0, euclidNorm_zero] at hn
        have he0 : euclidNorm (w₁ - w₂) = 0 := (mul_eq_zero.mp hn.symm).resolve_left hc_pos.ne'
        exact sub_eq_zero.mp ((euclidNorm_eq_zero_iff _).mp he0)
      rw [ite_eq_right hc0, (Matrix.rank_eq_card_iff_vecMul_injective _).mpr hinj, hcard]
  · rw [← Matrix.singularValue_transpose, Matrix.singularValue_def]
    have hupper : ∀ x : EuclideanSpace ℝ (Fin 4 × (Fin N × Fin 2)),
        ‖((hankelH u 4)ᵀ).toEuclideanLin x‖ ≤ |c| * ‖x‖ := fun x ↦ by
      rw [← euclidNorm_eq_norm_toLp]
      have h1 : ((hankelH u 4)ᵀ).toEuclideanLin x = WithLp.toLp 2 ((hankelH u 4)ᵀ *ᵥ x.ofLp) :=
        rfl
      rw [h1, ← euclidNorm_eq_norm_toLp, hnorm]
    have hle := LinearMap.singularValues_le_mul_of_norm_apply_le
      (A := LinearMap.id) (B := ((hankelH u 4)ᵀ).toEuclideanLin) hupper (8 * N - 1)
    have hge : |c| ≤ ((hankelH u 4)ᵀ).toEuclideanLin.singularValues (8 * N - 1) := by
      have hlt : 8 * N - 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 4 × (Fin N × Fin 2))) := by
        rw [finrank_euclideanSpace, hcard]; omega
      let idxB : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4 × Fin N × Fin 2))) :=
        ⟨8 * N - 1, hlt⟩
      let w := ((hankelH u 4)ᵀ).toEuclideanLin.rightSingularBasis idxB
      have hwn : euclidNorm w.ofLp = 1 := by
        rw [euclidNorm_eq_norm_toLp]
        exact ((hankelH u 4)ᵀ).toEuclideanLin.rightSingularBasis.orthonormal.norm_eq_one idxB
      have hwa : euclidNorm ((hankelH u 4)ᵀ *ᵥ w.ofLp) =
          ((hankelH u 4)ᵀ).toEuclideanLin.singularValues (8 * N - 1) := by
        rw [euclidNorm_eq_norm_toLp]
        exact ((hankelH u 4)ᵀ).toEuclideanLin.norm_apply_rightSingularBasis idxB
      have hge' := (hnorm w.ofLp).ge
      rw [hwn, hwa, mul_one] at hge'
      exact hge'
    have hid1 : (LinearMap.id : EuclideanSpace ℝ (Fin 4 × (Fin N × Fin 2)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 4 × (Fin N × Fin 2))).singularValues (8 * N - 1) = 1 := by
      have hlt : 8 * N - 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 4 × (Fin N × Fin 2))) := by
        rw [finrank_euclideanSpace, hcard]; omega
      let idxB : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4 × Fin N × Fin 2))) :=
        ⟨8 * N - 1, hlt⟩
      have hn := LinearMap.norm_apply_rightSingularBasis
        (LinearMap.id : EuclideanSpace ℝ (Fin 4 × (Fin N × Fin 2)) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin 4 × (Fin N × Fin 2))) idxB
      rw [LinearMap.id_apply, LinearMap.id.rightSingularBasis.orthonormal.norm_eq_one idxB] at hn
      exact hn.symm
    rw [hid1, mul_one] at hle
    exact le_antisymm hle hge

theorem ex2NetworkUniversalInput_isUniversal {N : ℕ} (hN : 0 < N) :
    let T := 8 * N + 3
    let u := ex2NetworkUniversalInput N (306 * Real.sqrt T)
    IsPE u 4 ∧ IsUniversalInput (ex2NetworkSigmaPk N) ex2Eps ex2Rho T u := by
  intro T u
  have hc : 306 * Real.sqrt T ≠ 0 := by positivity
  obtain ⟨hrank, hsv⟩ := ex2NetworkUniversalInput_hankel_perm hN (306 * Real.sqrt T)
  rw [ite_eq_right hc] at hrank
  rw [abs_of_pos (by positivity)] at hsv
  have hPE : IsPE u 4 := by
    rw [isPE_iff]
    refine ⟨by omega, ?_⟩
    rw [hrank, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ring
  have hbound : ex2Eps * Real.sqrt T * (ex2DPk N / gammaPk ex2SingleSigmaPk) *
      (ex2MuPk N * Real.sqrt ((3 : ℝ) + 1) + 1 / ex2Rho) ≤
      (hankelH u 4).singularValue (8 * N - 1) := by
    have hε : 0 < ex2Eps := by rw [ex2Eps_def]; norm_num
    have hρ : 0 < ex2Rho := by rw [ex2Rho_def]; norm_num
    have hd : ex2DPk N ≤ 144 := ex2DPk_le hN
    have hg : 1 / 200 ≤ gammaPk ex2SingleSigmaPk := gammaPk_ex2SingleSigmaPk_ge
    have hg_pos : 0 < gammaPk ex2SingleSigmaPk := by linarith
    have hmu : ex2MuPk N ≤ 3 := ex2MuPk_le hN
    have hdiv : ex2DPk N / gammaPk ex2SingleSigmaPk ≤ 144 * 200 := by
      rw [div_le_iff₀ hg_pos]; linarith
    have hsq4 : Real.sqrt ((3 : ℝ) + 1) = 2 := by
      rw [show (3 : ℝ) + 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hbr : ex2MuPk N * Real.sqrt ((3 : ℝ) + 1) + 1 / ex2Rho ≤ 106 := by
      rw [hsq4, ex2Rho_def]; norm_num; linarith
    have hDPk_nn : 0 ≤ ex2DPk N := by
      rw [ex2DPk_def]
      refine Real.sSup_nonneg ?_
      rintro _ ⟨p, _, rfl⟩
      exact div_nonneg (l1Norm_nonneg _) (Matrix.singularValue_nonneg _ _)
    have hMuPk_nn : 0 ≤ ex2MuPk N := by
      rw [ex2MuPk_def]
      refine Real.sSup_nonneg ?_
      rintro _ ⟨p, _, rfl⟩
      exact Matrix.spectralNorm_nonneg _
    have hbr_nn : 0 ≤ ex2MuPk N * Real.sqrt ((3 : ℝ) + 1) + 1 / ex2Rho :=
      add_nonneg (mul_nonneg hMuPk_nn (Real.sqrt_nonneg _)) (div_nonneg zero_le_one hρ.le)
    have hprod : (ex2DPk N / gammaPk ex2SingleSigmaPk) *
        (ex2MuPk N * Real.sqrt ((3 : ℝ) + 1) + 1 / ex2Rho) ≤ (144 * 200) * 106 :=
      mul_le_mul hdiv hbr hbr_nn (by norm_num)
    have h1 : ex2Eps * Real.sqrt T * (ex2DPk N / gammaPk ex2SingleSigmaPk) *
        (ex2MuPk N * Real.sqrt ((3 : ℝ) + 1) + 1 / ex2Rho) ≤ 306 * Real.sqrt T := by
      rw [mul_assoc (ex2Eps * Real.sqrt T)]
      calc ex2Eps * Real.sqrt T * ((ex2DPk N / gammaPk ex2SingleSigmaPk) *
              (ex2MuPk N * Real.sqrt ((3 : ℝ) + 1) + 1 / ex2Rho))
          ≤ ex2Eps * Real.sqrt T * ((144 * 200) * 106) :=
            mul_le_mul_of_nonneg_left hprod (mul_nonneg hε.le (Real.sqrt_nonneg _))
        _ ≤ 306 * Real.sqrt T := by
            rw [ex2Eps_def]
            nlinarith [Real.sqrt_nonneg T]
    linarith [hsv]
  exact ⟨hPE, ex2Network_isUniversalInput_of_ineq hN (by omega) hPE hbound⟩

/-- Repaired minimal-horizon (`T = 8003`, vs `6,005,000` for Willems' lemma) solution to
Example 2 (`examples.tex:229-274`) at `N = 1000` (`n = 3000, m = 2000`). -/
theorem ex2Network1000_universal_and_enables :
    let u := ex2NetworkUniversalInput 1000 (306 * Real.sqrt 8003)
    IsPE u 4 ∧
      IsUniversalInput (ex2NetworkSigmaPk 1000) ex2Eps ex2Rho 8003 u ∧
      EnablesUniversalDesign (ex2NetworkSigmaPk 1000) ex2Eps ex2Rho := by
  obtain ⟨hPE, huniv⟩ := ex2NetworkUniversalInput_isUniversal (N := 1000) (by decide)
  exact ⟨hPE, huniv, (enablesUniversalDesign_iff _ _ _).mpr ⟨8003, by decide, _, huniv⟩⟩

end NetworkExperimentDesign

end Papers.arxiv_2607_00844
