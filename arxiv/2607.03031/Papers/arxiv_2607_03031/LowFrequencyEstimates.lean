module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengquan Xiang, Yu Xiao, Can Zhang,
   "Quantitative rapid boundary stabilization via modal decomposition and its application to the
   Allen-Cahn equation", arXiv:2607.03031, https://arxiv.org/abs/2607.03031. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03031.Defs
public import Papers.arxiv_2607_03031.MatrixInverses

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Quantitative Low-Frequency Stabilization Estimates

This module establishes the finite-dimensional controllability, pole-placement, gain-norm,
closed-loop semigroup decay, and shifted Lyapunov eigenvalue bounds for the low-frequency modal
subsystem `F = A_0 + B_0 K` under standard Lean axioms:

1. **Kalman controllability, characteristic polynomial, and nonvanishing gain** (Section 2):
   `openLoop_isControllable`, `ackermannGainVec_eq_sisoAckermannGainVec`,
   `charpoly_closedLoopMatrix`, and `ackermannGainVec_ne_zero`.
2. **Quantitative estimate of `|K|_2`** (Section 3.2):
   `l2_opNorm_diagonal_inv_openLoopInputVec_le`,
   `prod_l2_opNorm_openLoopMatrix_sub_targetPole_le`,
   `prod_vandermonde_factor_openLoopEigenvalue_le`, and
   `exists_norm_ackermannGainVec_le_exp`.
3. **Closed-loop diagonalization and semigroup decay `‖e^{Ft}‖_2`** (Section 3.3, Lemma 3.1):
   `closedLoopMatrix_mulVec_eigenvector`, `closedLoopMatrix_eq_conj_diagonal`,
   `l2_opNorm_eigenvectorMatrix_le`, `l2_opNorm_inv_eigenvectorMatrix_le`, and
   `exists_l2_opNorm_exp_closedLoopMatrix_le`.
4. **Shifted Lyapunov equation and singular-value bounds** (Section 3.1, Proposition 3.2):
   `isHurwitzStable_closedLoopMatrix_add_smul`, `lyapunov_eq_closedLoopMatrix`,
   `posDef_lyapunovMatrix`, and `exists_lyapunov_eigenvalue_bounds`.

## Main declarations

* `Papers.arxiv_2607_03031.openLoop_isControllable`,
  `Papers.arxiv_2607_03031.ackermannGainVec_eq_sisoAckermannGainVec`,
  `Papers.arxiv_2607_03031.charpoly_closedLoopMatrix`,
  `Papers.arxiv_2607_03031.ackermannGainVec_ne_zero`.
* `Papers.arxiv_2607_03031.l2_opNorm_diagonal_inv_openLoopInputVec_le`,
  `Papers.arxiv_2607_03031.prod_l2_opNorm_openLoopMatrix_sub_targetPole_le`,
  `Papers.arxiv_2607_03031.prod_vandermonde_factor_openLoopEigenvalue_le`,
  `Papers.arxiv_2607_03031.exists_norm_ackermannGainVec_le_exp`.
* `Papers.arxiv_2607_03031.closedLoopMatrix_mulVec_eigenvector`,
  `Papers.arxiv_2607_03031.closedLoopMatrix_eq_conj_diagonal`,
  `Papers.arxiv_2607_03031.l2_opNorm_eigenvectorMatrix_le`,
  `Papers.arxiv_2607_03031.l2_opNorm_inv_eigenvectorMatrix_le`,
  `Papers.arxiv_2607_03031.exists_l2_opNorm_exp_closedLoopMatrix_le`.
* `Papers.arxiv_2607_03031.isHurwitzStable_closedLoopMatrix_add_smul`,
  `Papers.arxiv_2607_03031.lyapunov_eq_closedLoopMatrix`,
  `Papers.arxiv_2607_03031.posDef_lyapunovMatrix`,
  `Papers.arxiv_2607_03031.exists_lyapunov_eigenvalue_bounds`.

## Source correspondence

* Section 2 (Kalman rank condition, pole placement, Ackermann's formula, and `K ≠ 0`):
  `openLoop_isControllable`, `ackermannGainVec_eq_sisoAckermannGainVec`,
  `charpoly_closedLoopMatrix`, `ackermannGainVec_ne_zero`.
* Section 3.2 (quantitative bound on `|K|_2` via Vandermonde inverse):
  `l2_opNorm_diagonal_inv_openLoopInputVec_le`,
  `prod_l2_opNorm_openLoopMatrix_sub_targetPole_le`,
  `prod_vandermonde_factor_openLoopEigenvalue_le`, `exists_norm_ackermannGainVec_le_exp`.
* Section 3.3 (Lemma 3.1 eigenvector characterization, Cauchy eigenvector matrix, and
  `‖e^{Ft}‖_2` decay): `closedLoopMatrix_mulVec_eigenvector`,
  `closedLoopMatrix_eq_conj_diagonal`, `l2_opNorm_eigenvectorMatrix_le`,
  `l2_opNorm_inv_eigenvectorMatrix_le`, `exists_l2_opNorm_exp_closedLoopMatrix_le`.
* Section 3.1 (shifted Lyapunov equation and Proposition 3.2 singular-value estimates):
  `isHurwitzStable_closedLoopMatrix_add_smul`, `lyapunov_eq_closedLoopMatrix`,
  `posDef_lyapunovMatrix`, `exists_lyapunov_eigenvalue_bounds`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2607_03031

/-! ### 1. Section 2 Kalman Controllability, Characteristic Polynomial, and Nonvanishing Gain -/

section ControllabilityAndPolePlacement

private lemma sisoControllabilityMatrix_openLoop_eq (N : ℕ) :
    sisoControllabilityMatrix (openLoopMatrix N) (openLoopInputVec N) =
      kalmanControllabilityMatrix (openLoopMatrix N) (openLoopInputVec N) := by
  ext i j; rw [sisoControllabilityMatrix_apply, kalmanControllabilityMatrix_apply]

/-- **Kalman rank condition (Section 2)**: for every truncation order `N : ℕ`, the open-loop
pair `(A_0, B_0)` is controllable (`(openLoopMatrix N).IsControllable`). -/
theorem openLoop_isControllable (N : ℕ) :
    (openLoopMatrix N).IsControllable (Matrix.replicateCol (Fin 1) (openLoopInputVec N)) := by
  refine isControllable_of_isUnit_sisoControllabilityMatrix ?_
  rw [sisoControllabilityMatrix_openLoop_eq]
  exact isUnit_kalmanControllabilityMatrix_openLoop N

/-- Identification of the paper's Ackermann gain row `ackermannGainVec lam` with the general
SISO pole-placement gain `sisoAckermannGainVec A_0 B_0 \mathcal{X}_{A_0 + B_0 K}`. -/
theorem ackermannGainVec_eq_sisoAckermannGainVec (lam : ℝ) :
    ackermannGainVec lam =
      sisoAckermannGainVec (openLoopMatrix (modalCutoffN lam))
        (openLoopInputVec (modalCutoffN lam)) (desiredCharPoly lam (modalCutoffN lam)) := by
  ext j
  rw [ackermannGainVec_def, sisoAckermannGainVec_apply, Pi.neg_apply, Matrix.vecMul,
    dotProduct, desiredCharPolyEval_def, sisoControllabilityMatrix_openLoop_eq]
  congr 1; simp only [Matrix.mul_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single (Fin.last (modalCutoffN lam))]
  · simp
  · intro r _ hr
    rw [Pi.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hr), zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- **Closed-loop characteristic polynomial (Section 2)**: for `λ > 2 π^2`, the characteristic
polynomial of `F = A_0 + B_0 K` equals `\mathcal{X}(X) = ∏_{i=0}^N (X - λ̂_i)`. -/
theorem charpoly_closedLoopMatrix {lam : ℝ} (_hlam : 2 * Real.pi ^ 2 < lam) :
    (closedLoopMatrix lam).charpoly = desiredCharPoly lam (modalCutoffN lam) := by
  rw [closedLoopMatrix_def, ackermannGainVec_eq_sisoAckermannGainVec]
  have hC : IsUnit (sisoControllabilityMatrix (openLoopMatrix (modalCutoffN lam))
      (openLoopInputVec (modalCutoffN lam))) := by
    rw [sisoControllabilityMatrix_openLoop_eq]
    exact isUnit_kalmanControllabilityMatrix_openLoop (modalCutoffN lam)
  have hp_monic : (desiredCharPoly lam (modalCutoffN lam)).Monic := by
    rw [desiredCharPoly_def]
    exact monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _
  have hp_deg : (desiredCharPoly lam (modalCutoffN lam)).natDegree = modalCutoffN lam + 1 := by
    rw [desiredCharPoly_def,
      Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _]
    simp
  exact charpoly_add_vecMulVec_ackermann (openLoopMatrix (modalCutoffN lam))
    (openLoopInputVec (modalCutoffN lam)) hC hp_monic hp_deg

/-- **Nonvanishing feedback gain (Section 2)**: for `λ > 2 π^2`, the Ackermann controller row
`K = ackermannGainVec lam` is nonzero (`K ≠ 0`). -/
theorem ackermannGainVec_ne_zero {lam : ℝ} (hlam : 2 * Real.pi ^ 2 < lam) :
    ackermannGainVec lam ≠ 0 := by
  intro hK
  have hF_eq : closedLoopMatrix lam = openLoopMatrix (modalCutoffN lam) := by
    rw [closedLoopMatrix_def, hK, Matrix.vecMulVec_zero, add_zero]
  have hchar : (openLoopMatrix (modalCutoffN lam)).charpoly =
      desiredCharPoly lam (modalCutoffN lam) := by
    rw [← hF_eq]; exact charpoly_closedLoopMatrix hlam
  have heval_lhs : (openLoopMatrix (modalCutoffN lam)).charpoly.eval
      (openLoopEigenvalue (modalCutoffN lam) 0) = 0 := by
    rw [Matrix.eval_charpoly, openLoopMatrix_def]
    have hmat : Matrix.scalar (Fin (modalCutoffN lam + 1))
          (openLoopEigenvalue (modalCutoffN lam) 0) -
        Matrix.diagonal (openLoopEigenvalue (modalCutoffN lam)) =
        Matrix.diagonal (fun i ↦ openLoopEigenvalue (modalCutoffN lam) 0 -
          openLoopEigenvalue (modalCutoffN lam) i) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hmat, Matrix.det_diagonal]
    exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (modalCutoffN lam + 1))) (sub_self _)
  have heval_rhs : (desiredCharPoly lam (modalCutoffN lam)).eval
      (openLoopEigenvalue (modalCutoffN lam) 0) ≠ 0 := by
    rw [desiredCharPoly_def, Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hpole := (targetPole_bounds hlam i).2
    have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    rw [openLoopEigenvalue_zero]; linarith
  rw [hchar] at heval_lhs; exact heval_rhs heval_lhs

end ControllabilityAndPolePlacement

/-! ### 2. Section 3.2 Quantitative Estimate of `|K|_2` -/

section GainNormEstimate

/-- **Diagonal input-inverse operator bound (Section 3.2)**:
`‖diag(1, b_1^{-1}, ..., b_N^{-1})‖_2 ≤ π (N + 1)`. -/
theorem l2_opNorm_diagonal_inv_openLoopInputVec_le (N : ℕ) :
    ‖Matrix.diagonal (fun i : Fin (N + 1) ↦ (openLoopInputVec N i)⁻¹)‖ ≤
      Real.pi * ((N + 1 : ℕ) : ℝ) := by
  rw [Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [openLoopInputVec_zero, inv_one, Real.norm_eq_abs, abs_one]
    have hN1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
    nlinarith [Real.pi_gt_three]
  · rw [openLoopInputVec_succ, modalInputCoeff_eq, Real.norm_eq_abs, abs_inv]
    set m : ℝ := (j.1 : ℝ) + 1
    have hm1 : (1 : ℝ) ≤ m := by linarith [(Nat.cast_nonneg j.1 : (0 : ℝ) ≤ j.1)]
    have hmN : m ≤ ((N + 1 : ℕ) : ℝ) := by
      dsimp only [m]; exact_mod_cast Nat.le_succ_of_le j.2
    have hden_pos : 0 < (4 * m ^ 2 - 1) * Real.pi := mul_pos (by nlinarith) Real.pi_pos
    have hnum_pos : 0 < 4 * Real.sqrt 2 * m := by positivity
    have hnum_eq : |-4 * Real.sqrt 2 * m| = 4 * Real.sqrt 2 * m := by
      rw [show -4 * Real.sqrt 2 * m = -(4 * Real.sqrt 2 * m) by ring, abs_neg,
        abs_of_pos hnum_pos]
    rw [abs_div, abs_of_pos hden_pos, hnum_eq, inv_div, div_le_iff₀ hnum_pos]
    have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have h4m : 4 * m ≤ 4 * Real.sqrt 2 * m := by nlinarith
    have h1 : (4 * m ^ 2 - 1) * Real.pi ≤ 4 * m ^ 2 * Real.pi := by nlinarith
    calc (4 * m ^ 2 - 1) * Real.pi
        ≤ (4 * m) * (Real.pi * m) := by
          linarith [show 4 * m ^ 2 * Real.pi = 4 * m * (Real.pi * m) by ring]
      _ ≤ (4 * Real.sqrt 2 * m) * (Real.pi * m) :=
          mul_le_mul_of_nonneg_right h4m (by positivity)
      _ ≤ (4 * Real.sqrt 2 * m) * (Real.pi * ((N + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmN hpi_pos.le) hnum_pos.le
      _ = Real.pi * ((N + 1 : ℕ) : ℝ) * (4 * Real.sqrt 2 * m) := by ring

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma one_le_prod_of_one_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Characteristic-polynomial matrix product bound (Section 3.2)**: for `λ > 2 π^2`,
`∏_{i=0}^N ‖A_0 - λ̂_i I‖_2 ≤ (4 λ)^{N + 1}`. -/
theorem prod_l2_opNorm_openLoopMatrix_sub_targetPole_le {lam : ℝ} (hlam : 2 * Real.pi ^ 2 < lam) :
    ∏ i : Fin (modalCutoffN lam + 1),
        ‖openLoopMatrix (modalCutoffN lam) -
          targetPole lam (modalCutoffN lam) i •
            (1 : Matrix (Fin (modalCutoffN lam + 1)) (Fin (modalCutoffN lam + 1)) ℝ)‖ ≤
      (4 * lam) ^ (modalCutoffN lam + 1) := by
  have hlam_pos : 0 < lam := by nlinarith [Real.pi_gt_three]
  have hfactor : ∀ i : Fin (modalCutoffN lam + 1),
      ‖openLoopMatrix (modalCutoffN lam) -
        targetPole lam (modalCutoffN lam) i •
          (1 : Matrix (Fin (modalCutoffN lam + 1)) (Fin (modalCutoffN lam + 1)) ℝ)‖ ≤ 4 * lam := by
    intro i
    have hdiag : openLoopMatrix (modalCutoffN lam) -
        targetPole lam (modalCutoffN lam) i •
          (1 : Matrix (Fin (modalCutoffN lam + 1)) (Fin (modalCutoffN lam + 1)) ℝ) =
        Matrix.diagonal (fun k ↦ openLoopEigenvalue (modalCutoffN lam) k -
          targetPole lam (modalCutoffN lam) i) := by
      ext r s; rw [openLoopMatrix_def]; by_cases hrs : r = s <;> simp [hrs]
    rw [hdiag, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_le]
    have hμ_low := neg_two_mul_le_openLoopEigenvalue hlam k
    have hμ_high := (openLoopEigenvalue_lt_zero (modalCutoffN lam) k).1.trans
      (openLoopEigenvalue_lt_zero (modalCutoffN lam) k).2.le
    have hpole := targetPole_bounds hlam i
    exact ⟨by linarith, by linarith⟩
  calc ∏ i : Fin (modalCutoffN lam + 1),
        ‖openLoopMatrix (modalCutoffN lam) -
          targetPole lam (modalCutoffN lam) i •
            (1 : Matrix (Fin (modalCutoffN lam + 1)) (Fin (modalCutoffN lam + 1)) ℝ)‖
      ≤ ∏ _i : Fin (modalCutoffN lam + 1), (4 * lam) :=
        prod_le_prod_of_nonneg Finset.univ _ _ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hfactor i)
    _ = (4 * lam) ^ (modalCutoffN lam + 1) := by simp

private def modeSqNatDiff (m a : ℕ) : ℕ :=
  if m < a then (a + 1) ^ 2 - (m + 1) ^ 2 else (m + 1) ^ 2 - (a + 1) ^ 2

private lemma modeSqNatDiff_pos {m a : ℕ} (hma : m ≠ a) : 0 < modeSqNatDiff m a := by
  unfold modeSqNatDiff; split_ifs with hlt
  · exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (Nat.succ_lt_succ hlt) two_ne_zero)
  · exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_left
      (Nat.succ_lt_succ (Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (Ne.symm hma))) two_ne_zero)

private lemma cast_modeSqNatDiff (m a : ℕ) :
    (modeSqNatDiff m a : ℝ) = |((m : ℝ) + 1) ^ 2 - ((a : ℝ) + 1) ^ 2| := by
  unfold modeSqNatDiff; split_ifs with hma
  · rw [Nat.cast_sub (Nat.pow_le_pow_left (Nat.succ_le_succ hma.le) 2), abs_of_neg]
    · push_cast; ring
    · have : ((m : ℝ) + 1) < ((a : ℝ) + 1) := by exact_mod_cast Nat.succ_lt_succ hma
      nlinarith
  · rw [Nat.cast_sub (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.not_lt.mp hma)) 2),
      abs_of_nonneg]
    · push_cast; ring
    · have : ((a : ℝ) + 1) ≤ ((m : ℝ) + 1) :=
        by exact_mod_cast Nat.succ_le_succ (Nat.not_lt.mp hma)
      nlinarith

private lemma prod_range_sub_eq_factorial (a : ℕ) :
    (∏ m ∈ Finset.range a, (a - m)) = a.factorial := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.prod_range_succ', Nat.sub_zero, mul_comm, Nat.factorial_succ, ← ih]
    congr 1
    exact Finset.prod_congr rfl fun m _ ↦ Nat.succ_sub_succ a m

private lemma prod_Ico_sub_eq_factorial (a N : ℕ) (ha : a < N) :
    (∏ m ∈ Finset.Ico (a + 1) N, (m - a)) = (N - 1 - a).factorial := by
  have hcongr : (∏ m ∈ Finset.Ico (a + 1) N, (m - a)) =
      (∏ x ∈ Finset.range (N - 1 - a), (x + 1)) := by
    refine Finset.prod_bij (fun m _ ↦ m - (a + 1)) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_Ico] at hm; rw [Finset.mem_range]; omega
    · intro m₁ hm₁ m₂ hm₂ h; rw [Finset.mem_Ico] at hm₁ hm₂; omega
    · intro x hx; rw [Finset.mem_range] at hx
      exact ⟨x + (a + 1), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm; rw [Finset.mem_Ico] at hm; omega
  rw [hcongr, Finset.prod_range_add_one_eq_factorial]

private lemma prod_modeSqNatDiff_identity (N a : ℕ) (ha : a < N) :
    2 * (a + 1) ^ 2 * (∏ m ∈ (Finset.range N).erase a, modeSqNatDiff m a) =
      (N + a + 1).factorial * (N - 1 - a).factorial := by
  have hsplit : (Finset.range N).erase a = Finset.range a ∪ Finset.Ico (a + 1) N := by
    ext m; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range a) (Finset.Ico (a + 1) N) :=
    Finset.disjoint_left.mpr fun m hm1 hm2 ↦ by
      rw [Finset.mem_range] at hm1; rw [Finset.mem_Ico] at hm2; omega
  rw [hsplit, Finset.prod_union hdisj]
  have hlow : (∏ m ∈ Finset.range a, modeSqNatDiff m a) =
      (∏ m ∈ Finset.range a, (a - m)) * (∏ m ∈ Finset.range a, (a + m + 2)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm; unfold modeSqNatDiff
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h)]
    zify [Nat.pow_le_pow_left (Nat.succ_le_succ hm.le) 2, hm.le]; ring
  have hhigh : (∏ m ∈ Finset.Ico (a + 1) N, modeSqNatDiff m a) =
      (∏ m ∈ Finset.Ico (a + 1) N, (m - a)) * (∏ m ∈ Finset.Ico (a + 1) N, (m + a + 2)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Ico] at hm; unfold modeSqNatDiff
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
    have hsq_le : (a + 1) ^ 2 ≤ (m + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    zify [hsq_le, (by omega : a ≤ m)]; ring
  have hshift1 : (∏ m ∈ Finset.range a, (a + m + 2)) =
      ∏ r ∈ Finset.Ico (a + 2) (2 * a + 2), r := by
    refine Finset.prod_bij (fun m _ ↦ a + m + 2) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Ico]; omega
    · intro m₁ _ m₂ _ h; omega
    · intro r hr; rw [Finset.mem_Ico] at hr
      exact ⟨r - (a + 2), Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  have hshift2 : (∏ m ∈ Finset.Ico (a + 1) N, (m + a + 2)) =
      ∏ r ∈ Finset.Ico (2 * a + 3) (N + a + 2), r := by
    refine Finset.prod_bij (fun m _ ↦ m + a + 2) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_Ico] at hm; rw [Finset.mem_Ico]; omega
    · intro m₁ _ m₂ _ h; omega
    · intro r hr; rw [Finset.mem_Ico] at hr
      exact ⟨r - (a + 2), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  have hupper_prod :
      a.factorial * (a + 1) * (∏ m ∈ Finset.range a, (a + m + 2)) *
        (2 * (a + 1)) * (∏ m ∈ Finset.Ico (a + 1) N, (m + a + 2)) =
      (N + a + 1).factorial := by
    have hsingle1 : a + 1 = ∏ r ∈ Finset.Ico (a + 1) (a + 2), r := by simp
    have hsingle2 : 2 * (a + 1) = ∏ r ∈ Finset.Ico (2 * a + 2) (2 * a + 3), r := by
      rw [Finset.prod_Ico_succ_top (by omega), Finset.Ico_self, Finset.prod_empty, one_mul]; ring
    rw [hshift2, hsingle2, hshift1, hsingle1, ← Finset.prod_Ico_id_eq_factorial a]
    rw [Finset.prod_Ico_consecutive (fun r : ℕ ↦ r) (by omega) (by omega),
      Finset.prod_Ico_consecutive (fun r : ℕ ↦ r) (by omega) (by omega),
      Finset.prod_Ico_consecutive (fun r : ℕ ↦ r) (by omega) (by omega),
      Finset.prod_Ico_consecutive (fun r : ℕ ↦ r) (by omega) (by omega)]
    exact Finset.prod_Ico_id_eq_factorial (N + a + 1)
  rw [hlow, hhigh, prod_range_sub_eq_factorial, prod_Ico_sub_eq_factorial a N ha]
  calc 2 * (a + 1) ^ 2 *
        (a.factorial * (∏ m ∈ Finset.range a, (a + m + 2)) *
          ((N - 1 - a).factorial * (∏ m ∈ Finset.Ico (a + 1) N, (m + a + 2))))
      = (a.factorial * (a + 1) * (∏ m ∈ Finset.range a, (a + m + 2)) *
          (2 * (a + 1)) * (∏ m ∈ Finset.Ico (a + 1) N, (m + a + 2))) *
          (N - 1 - a).factorial := by ring
    _ = (N + a + 1).factorial * (N - 1 - a).factorial := by rw [hupper_prod]

private lemma factorial_sq_le_factorial_mul (N a : ℕ) (ha : a < N) :
    (N.factorial) ^ 2 ≤ (N + a + 1).factorial * (N - 1 - a).factorial := by
  have h1 : (N + a + 1).factorial =
      N.factorial * ∏ r ∈ Finset.range (a + 1), (N + 1 + r) := by
    have heq : N + a + 1 = N + (a + 1) := by omega
    rw [heq]; induction a + 1 with
    | zero => simp
    | succ k ih => rw [← Nat.add_assoc, Nat.factorial_succ, Finset.prod_range_succ, ih]; ring
  have h2_aux : ((N - 1 - a) + (a + 1)).factorial =
      (N - 1 - a).factorial * ∏ r ∈ Finset.range (a + 1), (N - a + r) := by
    induction a + 1 with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, Nat.factorial_succ, Finset.prod_range_succ, ih,
        show N - 1 - a + k + 1 = N - a + k by omega]; ring
  have h2 : N.factorial =
      (N - 1 - a).factorial * ∏ r ∈ Finset.range (a + 1), (N - a + r) := by
    have heq : (N - 1 - a) + (a + 1) = N := by omega
    rwa [heq] at h2_aux
  have hprod_le : (∏ r ∈ Finset.range (a + 1), (N - a + r)) ≤
      (∏ r ∈ Finset.range (a + 1), (N + 1 + r)) := by
    induction a + 1 with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      exact Nat.mul_le_mul ih (by omega)
  calc (N.factorial) ^ 2 = N.factorial * N.factorial := sq _
    _ ≤ N.factorial * ((N - 1 - a).factorial * ∏ r ∈ Finset.range (a + 1), (N + 1 + r)) :=
        Nat.mul_le_mul_left _ (h2.le.trans (Nat.mul_le_mul_left _ hprod_le))
    _ = (N.factorial * ∏ r ∈ Finset.range (a + 1), (N + 1 + r)) * (N - 1 - a).factorial := by ring
    _ = (N + a + 1).factorial * (N - 1 - a).factorial := by rw [← h1]

private lemma prod_erase_mode_sq_ratio_le_two (N a : ℕ) (ha : a < N) :
    (∏ m ∈ (Finset.range N).erase a,
      (((m : ℝ) + 1) ^ 2 / |((m : ℝ) + 1) ^ 2 - ((a : ℝ) + 1) ^ 2|)) ≤ 2 := by
  have hnum_nat : (a + 1) ^ 2 * (∏ m ∈ (Finset.range N).erase a, (m + 1) ^ 2) =
      (N.factorial) ^ 2 := by
    rw [Finset.mul_prod_erase (Finset.range N) (fun m ↦ (m + 1) ^ 2) (Finset.mem_range.mpr ha),
      Finset.prod_pow, Finset.prod_range_add_one_eq_factorial]
  have hnat_ineq : (∏ m ∈ (Finset.range N).erase a, (m + 1) ^ 2) ≤
      2 * (∏ m ∈ (Finset.range N).erase a, modeSqNatDiff m a) := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.pow_pos (Nat.succ_pos a) : 0 < (a + 1) ^ 2)
    calc (a + 1) ^ 2 * (∏ m ∈ (Finset.range N).erase a, (m + 1) ^ 2) = (N.factorial) ^ 2 :=
          hnum_nat
      _ ≤ (N + a + 1).factorial * (N - 1 - a).factorial := factorial_sq_le_factorial_mul N a ha
      _ = (a + 1) ^ 2 * (2 * (∏ m ∈ (Finset.range N).erase a, modeSqNatDiff m a)) := by
          rw [← prod_modeSqNatDiff_identity N a ha]; ring
  have hreal_ineq : (∏ m ∈ (Finset.range N).erase a, ((m : ℝ) + 1) ^ 2) ≤
      2 * (∏ m ∈ (Finset.range N).erase a, |((m : ℝ) + 1) ^ 2 - ((a : ℝ) + 1) ^ 2|) := by
    have hcast : ((∏ m ∈ (Finset.range N).erase a, (m + 1) ^ 2 : ℕ) : ℝ) ≤
        ((2 * (∏ m ∈ (Finset.range N).erase a, modeSqNatDiff m a) : ℕ) : ℝ) := by
      exact_mod_cast hnat_ineq
    simpa only [Nat.cast_prod, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_add,
      Nat.cast_one, cast_modeSqNatDiff] using hcast
  have hden_pos : 0 < ∏ m ∈ (Finset.range N).erase a,
      |((m : ℝ) + 1) ^ 2 - ((a : ℝ) + 1) ^ 2| :=
    Finset.prod_pos fun m hm ↦ by
      rw [← cast_modeSqNatDiff]
      exact Nat.cast_pos.mpr (modeSqNatDiff_pos (Finset.mem_erase.mp hm).1)
  rw [Finset.prod_div_distrib, div_le_iff₀ hden_pos]; exact hreal_ineq

/-- **Gautschi's Vandermonde inverse product bound (Section 3.2)**: for every column index
`j : Fin (N + 1)`, `∏_{k ≠ j} (1 + |μ_k|) / |μ_k - μ_j| ≤ (4 / 3)^N`. -/
theorem prod_vandermonde_factor_openLoopEigenvalue_le (N : ℕ) (j : Fin (N + 1)) :
    (∏ k ∈ Finset.univ.erase j,
      (1 + |openLoopEigenvalue N k|) / |openLoopEigenvalue N k - openLoopEigenvalue N j|) ≤
      (4 / 3 : ℝ) ^ N := by
  have hpi_sq_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hpi_gt : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  let emb : Fin N ↪ Fin (N + 1) := ⟨Fin.succ, Fin.succ_injective N⟩
  have hterm_succ : ∀ m : Fin N,
      1 + |openLoopEigenvalue N m.succ| = ((m.1 : ℝ) + 1) ^ 2 * Real.pi ^ 2 := by
    intro m; rw [openLoopEigenvalue_succ, dirichletEigenvalue_def]
    have hm1 : (1 : ℝ) ≤ ((m.1 : ℝ) + 1) ^ 2 := by
      have : (1 : ℝ) ≤ (m.1 : ℝ) + 1 := by linarith [(Nat.cast_nonneg m.1 : (0 : ℝ) ≤ m.1)]
      nlinarith
    rw [abs_of_neg (by nlinarith)]; ring
  have hdiff_zero_succ : ∀ m : Fin N,
      |openLoopEigenvalue N m.succ - openLoopEigenvalue N 0| =
        (((m.1 : ℝ) + 1) ^ 2 - 1 / 4) * Real.pi ^ 2 := by
    intro m; rw [openLoopEigenvalue_succ, openLoopEigenvalue_zero, dirichletEigenvalue_def]
    have hm1 : (1 : ℝ) ≤ ((m.1 : ℝ) + 1) ^ 2 := by
      have : (1 : ℝ) ≤ (m.1 : ℝ) + 1 := by linarith [(Nat.cast_nonneg m.1 : (0 : ℝ) ≤ m.1)]
      nlinarith
    rw [abs_of_neg (by nlinarith)]; ring
  refine Fin.cases ?_ (fun m₀ ↦ ?_) j
  · have herase0 : Finset.univ.erase (0 : Fin (N + 1)) = Finset.univ.map emb := by
      ext k; simp only [emb, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
        Function.Embedding.coeFn_mk, true_and]
      refine ⟨fun hk ↦ ⟨k.pred hk, Fin.succ_pred k hk⟩, ?_⟩
      rintro ⟨m, rfl⟩; exact Fin.succ_ne_zero m
    rw [herase0, Finset.prod_map]
    have hfactor0 : ∀ m : Fin N,
        (1 + |openLoopEigenvalue N (emb m)|) /
          |openLoopEigenvalue N (emb m) - openLoopEigenvalue N 0| ≤ 4 / 3 := by
      intro m; change (1 + |openLoopEigenvalue N m.succ|) /
        |openLoopEigenvalue N m.succ - openLoopEigenvalue N 0| ≤ 4 / 3
      rw [hterm_succ m, hdiff_zero_succ m]
      have hm1 : (1 : ℝ) ≤ ((m.1 : ℝ) + 1) ^ 2 := by
        have : (1 : ℝ) ≤ (m.1 : ℝ) + 1 := by linarith [(Nat.cast_nonneg m.1 : (0 : ℝ) ≤ m.1)]
        nlinarith
      have hden : 0 < (((m.1 : ℝ) + 1) ^ 2 - 1 / 4) * Real.pi ^ 2 :=
        mul_pos (by linarith) hpi_sq_pos
      rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 3)]; nlinarith
    calc (∏ m : Fin N, (1 + |openLoopEigenvalue N (emb m)|) /
            |openLoopEigenvalue N (emb m) - openLoopEigenvalue N 0|)
        ≤ ∏ _m : Fin N, (4 / 3 : ℝ) :=
          prod_le_prod_of_nonneg Finset.univ _ _
            (fun _ _ ↦ div_nonneg (by positivity) (abs_nonneg _)) (fun m _ ↦ hfactor0 m)
      _ = (4 / 3 : ℝ) ^ N := by simp [div_pow]
  · have h0_mem : (0 : Fin (N + 1)) ∈ Finset.univ.erase m₀.succ :=
      Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero m₀).symm, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ h0_mem]
    have h0_factor :
        (1 + |openLoopEigenvalue N 0|) /
          |openLoopEigenvalue N 0 - openLoopEigenvalue N m₀.succ| ≤ 1 / 3 := by
      rw [abs_sub_comm, hdiff_zero_succ m₀, openLoopEigenvalue_zero, abs_of_neg (by linarith)]
      have hm1 : (1 : ℝ) ≤ ((m₀.1 : ℝ) + 1) ^ 2 := by
        have : (1 : ℝ) ≤ (m₀.1 : ℝ) + 1 := by linarith [(Nat.cast_nonneg m₀.1 : (0 : ℝ) ≤ m₀.1)]
        nlinarith
      have hden : 0 < (((m₀.1 : ℝ) + 1) ^ 2 - 1 / 4) * Real.pi ^ 2 :=
        mul_pos (by linarith) hpi_sq_pos
      rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 3)]; nlinarith
    have herase_succ : (Finset.univ.erase m₀.succ).erase (0 : Fin (N + 1)) =
        (Finset.univ.erase m₀).map emb := by
      ext k; simp only [emb, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      refine ⟨fun ⟨hk0, hkm⟩ ↦ ⟨k.pred hk0, fun heq ↦ hkm (by rw [← heq, Fin.succ_pred]),
        Fin.succ_pred k hk0⟩, ?_⟩
      rintro ⟨m, hm, rfl⟩; exact ⟨Fin.succ_ne_zero m, fun heq ↦ hm (Fin.succ_injective N heq)⟩
    rw [herase_succ, Finset.prod_map]
    have hprod_map_eq :
        (∏ m ∈ Finset.univ.erase m₀,
          (1 + |openLoopEigenvalue N (emb m)|) /
            |openLoopEigenvalue N (emb m) - openLoopEigenvalue N m₀.succ|) =
        ∏ r ∈ (Finset.range N).erase m₀.1,
          (((r : ℝ) + 1) ^ 2 / |((r : ℝ) + 1) ^ 2 - ((m₀.1 : ℝ) + 1) ^ 2|) := by
      refine Finset.prod_bij (fun m _ ↦ m.1) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_erase] at hm ⊢
        exact ⟨fun h ↦ hm.1 (Fin.ext h), Finset.mem_range.mpr m.2⟩
      · intro m₁ _ m₂ _ h; exact Fin.ext h
      · intro r hr; rw [Finset.mem_erase, Finset.mem_range] at hr
        exact ⟨⟨r, hr.2⟩, Finset.mem_erase.mpr ⟨fun h ↦ hr.1 (congrArg Fin.val h),
          Finset.mem_univ _⟩, rfl⟩
      · intro m _; change (1 + |openLoopEigenvalue N m.succ|) /
          |openLoopEigenvalue N m.succ - openLoopEigenvalue N m₀.succ| = _
        rw [hterm_succ m, openLoopEigenvalue_succ, openLoopEigenvalue_succ,
          dirichletEigenvalue_def, dirichletEigenvalue_def]
        have hsub : (1 - (((m.1 : ℝ) + 1) * Real.pi) ^ 2) -
            (1 - (((m₀.1 : ℝ) + 1) * Real.pi) ^ 2) =
            -((((m.1 : ℝ) + 1) ^ 2 - ((m₀.1 : ℝ) + 1) ^ 2) * Real.pi ^ 2) := by ring
        rw [hsub, abs_neg, abs_mul, abs_of_pos hpi_sq_pos, mul_div_mul_right _ _ hpi_sq_pos.ne']
    have hrest_le : (∏ m ∈ Finset.univ.erase m₀,
          (1 + |openLoopEigenvalue N (emb m)|) /
            |openLoopEigenvalue N (emb m) - openLoopEigenvalue N m₀.succ|) ≤ 2 :=
      hprod_map_eq.trans_le (prod_erase_mode_sq_ratio_le_two N m₀.1 m₀.2)
    have hrest_nn : 0 ≤ ∏ m ∈ Finset.univ.erase m₀,
          (1 + |openLoopEigenvalue N (emb m)|) /
            |openLoopEigenvalue N (emb m) - openLoopEigenvalue N m₀.succ| :=
      Finset.prod_nonneg fun _ _ ↦ div_nonneg (by positivity) (abs_nonneg _)
    calc ((1 + |openLoopEigenvalue N 0|) /
            |openLoopEigenvalue N 0 - openLoopEigenvalue N m₀.succ|) *
          (∏ m ∈ Finset.univ.erase m₀,
            (1 + |openLoopEigenvalue N (emb m)|) /
              |openLoopEigenvalue N (emb m) - openLoopEigenvalue N m₀.succ|)
        ≤ (1 / 3 : ℝ) * 2 := mul_le_mul h0_factor hrest_le hrest_nn (by norm_num)
      _ ≤ 1 := by norm_num
      _ ≤ (4 / 3 : ℝ) ^ N := one_le_pow₀ (by norm_num)

private lemma modalCutoffN_le_sqrt {lam : ℝ} (hlam : 2 * Real.pi ^ 2 < lam) :
    (modalCutoffN lam : ℝ) ≤ Real.sqrt lam := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hlam_pos : 0 < lam := by nlinarith
  have hfloor : (modalCutoffN lam : ℝ) ≤ Real.sqrt (2 * lam + 1) / Real.pi := by
    rw [modalCutoffN_def]
    exact Nat.floor_le (by positivity)
  have hsqrt : Real.sqrt (2 * lam + 1) ≤ Real.sqrt 3 * Real.sqrt lam := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsqrt3 : Real.sqrt 3 ≤ Real.pi := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have hdiv : Real.sqrt (2 * lam + 1) / Real.pi ≤ Real.sqrt lam := by
    rw [div_le_iff₀ Real.pi_pos]; nlinarith [Real.sqrt_nonneg lam]
  exact hfloor.trans hdiv

private lemma one_lt_log_of_two_pi_sq_lt {lam : ℝ} (hlam : 2 * Real.pi ^ 2 < lam) :
    1 < Real.log lam := by
  have hexp1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) (by nlinarith [Real.pi_gt_three])

private lemma lam_le_exp_sqrt_mul_log {lam : ℝ} (hlam : 2 * Real.pi ^ 2 < lam) :
    lam ≤ Real.exp (Real.sqrt lam * Real.log lam) := by
  have hlam_pos : 0 < lam := by nlinarith [Real.pi_gt_three]
  have hlog_pos : 0 < Real.log lam := zero_lt_one.trans (one_lt_log_of_two_pi_sq_lt hlam)
  have hsqrt_ge : 1 ≤ Real.sqrt lam := by
    nlinarith [Real.sq_sqrt hlam_pos.le, Real.sqrt_nonneg lam, Real.pi_gt_three]
  calc lam = Real.exp (Real.log lam) := (Real.exp_log hlam_pos).symm
    _ ≤ Real.exp (Real.sqrt lam * Real.log lam) := Real.exp_le_exp.mpr (by nlinarith)

private lemma modalCutoffN_add_one_le_exp {lam : ℝ} (hlam : 2 * Real.pi ^ 2 < lam) :
    ((modalCutoffN lam + 1 : ℕ) : ℝ) ≤ Real.exp (Real.sqrt lam * Real.log lam) := by
  have hlam_pos : 0 < lam := by nlinarith [Real.pi_gt_three]
  have hsqrt_ge2 : 2 ≤ Real.sqrt lam := by
    nlinarith [Real.sq_sqrt hlam_pos.le, Real.sqrt_nonneg lam, Real.pi_gt_three]
  have hN1 : ((modalCutoffN lam + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt lam := by
    push_cast; linarith [modalCutoffN_le_sqrt hlam]
  have h2sqrt : 2 * Real.sqrt lam ≤ lam := by
    nlinarith [Real.sq_sqrt hlam_pos.le]
  exact (hN1.trans h2sqrt).trans (lam_le_exp_sqrt_mul_log hlam)

private lemma four_mul_lam_pow_le_exp {lam : ℝ} (hlam : 2 * Real.pi ^ 2 < lam) (k : ℕ) :
    (4 * lam) ^ k ≤ Real.exp (2 * (k : ℝ) * Real.log lam) := by
  have hlam_pos : 0 < lam := by nlinarith [Real.pi_gt_three]
  have hpi_sq : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have h4lam_le : 4 * lam ≤ lam ^ 2 := by nlinarith
  calc (4 * lam) ^ k ≤ (lam ^ 2) ^ k := pow_le_pow_left₀ (by linarith) h4lam_le k
    _ = ((Real.exp (Real.log lam)) ^ 2) ^ k := by rw [Real.exp_log hlam_pos]
    _ = Real.exp (2 * (k : ℝ) * Real.log lam) := by
        rw [← pow_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring

/-- **Quantitative estimate of `|K|_2` (Section 3.2, `\eqref{K-norm}`)**: there exists a universal
constant `D_K ≥ 1` such that for all `λ > 2 π^2`, `‖K‖_2 ≤ exp(D_K √λ ln λ)`. -/
theorem exists_norm_ackermannGainVec_le_exp :
    ∃ D_K : ℝ, 1 ≤ D_K ∧ ∀ {lam : ℝ}, 2 * Real.pi ^ 2 < lam →
      ‖(WithLp.toLp 2 (ackermannGainVec lam) :
        EuclideanSpace ℝ (Fin (modalCutoffN lam + 1)))‖ ≤
        Real.exp (D_K * Real.sqrt lam * Real.log lam) := by
  refine ⟨8, by norm_num, fun {lam} hlam ↦ ?_⟩
  set N := modalCutoffN lam
  have hlam_pos : 0 < lam := by nlinarith [Real.pi_gt_three]
  have hlog_pos : 0 < Real.log lam := zero_lt_one.trans (one_lt_log_of_two_pi_sq_lt hlam)
  have hsqrt_nn : 0 ≤ Real.sqrt lam := Real.sqrt_nonneg lam
  have hack :
      ‖(WithLp.toLp 2 (ackermannGainVec lam) : EuclideanSpace ℝ (Fin (N + 1)))‖ ≤
        ‖(sisoControllabilityMatrix (openLoopMatrix N) (openLoopInputVec N))⁻¹‖ *
          ∏ i : Fin (N + 1),
            ‖openLoopMatrix N -
              targetPole lam N i • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)‖ := by
    rw [ackermannGainVec_eq_sisoAckermannGainVec, desiredCharPoly_def]
    exact norm_toLp_sisoAckermannGainVec_prod_le (openLoopMatrix N) (openLoopInputVec N)
      (targetPole lam N)
  have hC_inv :
      ‖(sisoControllabilityMatrix (openLoopMatrix N) (openLoopInputVec N))⁻¹‖ ≤
        (((N + 1 : ℕ) : ℝ) * (4 / 3 : ℝ) ^ N) * (Real.pi * ((N + 1 : ℕ) : ℝ)) := by
    rw [openLoopMatrix_def, inv_sisoControllabilityMatrix_diagonal (openLoopEigenvalue_injective N)
      (openLoopInputVec_ne_zero N)]
    have hvdm : ‖(Matrix.vandermonde (openLoopEigenvalue N))⁻¹‖ ≤
        ((N + 1 : ℕ) : ℝ) * (4 / 3 : ℝ) ^ N :=
      vandermonde_inv_l2_opNorm_le (openLoopEigenvalue_injective N) (by positivity)
        (prod_vandermonde_factor_openLoopEigenvalue_le N)
    exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul hvdm (l2_opNorm_diagonal_inv_openLoopInputVec_le N)
        (norm_nonneg _) (by positivity))
  have hE := lam_le_exp_sqrt_mul_log hlam
  have hN1_exp := modalCutoffN_add_one_le_exp hlam
  have h43_exp : (4 / 3 : ℝ) ^ N ≤ Real.exp (Real.sqrt lam * Real.log lam) := by
    have hbase : (4 / 3 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hN_le : (N : ℝ) ≤ Real.sqrt lam := modalCutoffN_le_sqrt hlam
    have hlog_gt1 : 1 < Real.log lam := one_lt_log_of_two_pi_sq_lt hlam
    calc (4 / 3 : ℝ) ^ N ≤ (Real.exp 1) ^ N := pow_le_pow_left₀ (by norm_num) hbase N
      _ = Real.exp (N : ℝ) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (Real.sqrt lam * Real.log lam) := Real.exp_le_exp.mpr (by nlinarith)
  have hpi_exp : Real.pi ≤ Real.exp (Real.sqrt lam * Real.log lam) :=
    (by nlinarith [Real.pi_gt_three] : Real.pi ≤ lam).trans hE
  have h4lam_pow : (4 * lam) ^ (N + 1) ≤ Real.exp (4 * Real.sqrt lam * Real.log lam) := by
    refine (four_mul_lam_pow_le_exp hlam (N + 1)).trans (Real.exp_le_exp.mpr ?_)
    have hN1_2sqrt : ((N + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt lam := by
      have hsqrt_ge : 1 ≤ Real.sqrt lam := by
        nlinarith [Real.sq_sqrt hlam_pos.le, Real.sqrt_nonneg lam, Real.pi_gt_three]
      push_cast; linarith [modalCutoffN_le_sqrt hlam]
    nlinarith
  have hprod_bound : ∏ i : Fin (N + 1),
      ‖openLoopMatrix N - targetPole lam N i • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)‖ ≤
      (4 * lam) ^ (N + 1) := prod_l2_opNorm_openLoopMatrix_sub_targetPole_le hlam
  calc ‖(WithLp.toLp 2 (ackermannGainVec lam) : EuclideanSpace ℝ (Fin (N + 1)))‖
      ≤ ‖(sisoControllabilityMatrix (openLoopMatrix N) (openLoopInputVec N))⁻¹‖ *
          ∏ i : Fin (N + 1),
            ‖openLoopMatrix N - targetPole lam N i • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)‖ :=
        hack
    _ ≤ ((((N + 1 : ℕ) : ℝ) * (4 / 3 : ℝ) ^ N) * (Real.pi * ((N + 1 : ℕ) : ℝ))) *
          (4 * lam) ^ (N + 1) :=
        mul_le_mul hC_inv hprod_bound (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
    _ ≤ ((Real.exp (Real.sqrt lam * Real.log lam) * Real.exp (Real.sqrt lam * Real.log lam)) *
          (Real.exp (Real.sqrt lam * Real.log lam) * Real.exp (Real.sqrt lam * Real.log lam))) *
          Real.exp (4 * Real.sqrt lam * Real.log lam) :=
        mul_le_mul
          (mul_le_mul (mul_le_mul hN1_exp h43_exp (by positivity) (by positivity))
            (mul_le_mul hpi_exp hN1_exp (by positivity) (by positivity))
            (by positivity) (by positivity))
          h4lam_pow (by positivity) (by positivity)
    _ = Real.exp (8 * Real.sqrt lam * Real.log lam) := by
        simp only [← Real.exp_add]; congr 1; ring

end GainNormEstimate

/-! ### 3. Section 3.3 Lemma 3.1 and Closed-Loop Semigroup Estimate `‖e^{Ft}‖_2` -/

section ClosedLoopSemigroupEstimate

private lemma openLoopEigenvalue_sub_targetPole_pos {lam : ℝ} (hlam : 2 * Real.pi ^ 2 < lam)
    (k j : Fin (modalCutoffN lam + 1)) :
    lam ≤ openLoopEigenvalue (modalCutoffN lam) k - targetPole lam (modalCutoffN lam) j ∧
      0 < openLoopEigenvalue (modalCutoffN lam) k - targetPole lam (modalCutoffN lam) j := by
  have hlam_pos : 0 < lam := by nlinarith [Real.pi_gt_three]
  have hμ := neg_two_mul_le_openLoopEigenvalue hlam k
  have hpole := (targetPole_bounds hlam j).2
  exact ⟨by linarith, by linarith⟩

/-- **Lemma 3.1**: for `λ > 2 π^2` and each `j = 0, ..., N`, the vector
`v_j = (A_0 - λ̂_j I)^{-1} B_0` (`closedLoopEigenvector lam j`) is an eigenvector of
`F = A_0 + B_0 K` with eigenvalue `λ̂_j`. -/
theorem closedLoopMatrix_mulVec_eigenvector {lam : ℝ} (hlam : 2 * Real.pi ^ 2 < lam)
    (j : Fin (modalCutoffN lam + 1)) :
    closedLoopMatrix lam *ᵥ closedLoopEigenvector lam j =
      targetPole lam (modalCutoffN lam) j • closedLoopEigenvector lam j := by
  set z := targetPole lam (modalCutoffN lam) j
  have hShift_eq : openLoopMatrix (modalCutoffN lam) -
      z • (1 : Matrix (Fin (modalCutoffN lam + 1)) (Fin (modalCutoffN lam + 1)) ℝ) =
      Matrix.diagonal (fun k ↦ openLoopEigenvalue (modalCutoffN lam) k - z) := by
    ext r s; rw [openLoopMatrix_def]; by_cases hrs : r = s <;> simp [hrs]
  have hAz : IsUnit (openLoopMatrix (modalCutoffN lam) -
      z • (1 : Matrix (Fin (modalCutoffN lam + 1)) (Fin (modalCutoffN lam + 1)) ℝ)) := by
    rw [hShift_eq]; refine (Matrix.isUnit_iff_isUnit_det _).mpr ?_; rw [Matrix.det_diagonal]
    exact (Finset.prod_ne_zero_iff.mpr fun k _ ↦
      (openLoopEigenvalue_sub_targetPole_pos hlam k j).2.ne').isUnit
  have hShift_inv : (openLoopMatrix (modalCutoffN lam) -
      z • (1 : Matrix (Fin (modalCutoffN lam + 1)) (Fin (modalCutoffN lam + 1)) ℝ))⁻¹ =
      Matrix.diagonal (fun k ↦ (openLoopEigenvalue (modalCutoffN lam) k - z)⁻¹) := by
    rw [hShift_eq]; refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext k
    exact mul_inv_cancel₀ (openLoopEigenvalue_sub_targetPole_pos hlam k j).2.ne'
  have hv_eq : closedLoopEigenvector lam j =
      ((openLoopMatrix (modalCutoffN lam) -
        z • (1 : Matrix (Fin (modalCutoffN lam + 1)) (Fin (modalCutoffN lam + 1)) ℝ))⁻¹) *ᵥ
        openLoopInputVec (modalCutoffN lam) := by
    ext k
    rw [hShift_inv, Matrix.mulVec_diagonal, closedLoopEigenvector_def, div_eq_mul_inv, mul_comm]
  have hdet : (closedLoopMatrix lam -
      z • (1 : Matrix (Fin (modalCutoffN lam + 1)) (Fin (modalCutoffN lam + 1)) ℝ)).det = 0 := by
    have heval : (closedLoopMatrix lam).charpoly.eval z = 0 := by
      rw [charpoly_closedLoopMatrix hlam, desiredCharPoly_def, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [z])
    rw [Matrix.eval_charpoly] at heval
    have hscal : Matrix.scalar (Fin (modalCutoffN lam + 1)) z =
        z • (1 : Matrix (Fin (modalCutoffN lam + 1)) (Fin (modalCutoffN lam + 1)) ℝ) := by
      ext r s; by_cases hrs : r = s <;> simp [hrs]
    rw [hscal] at heval
    have hneg : closedLoopMatrix lam -
        z • (1 : Matrix (Fin (modalCutoffN lam + 1)) (Fin (modalCutoffN lam + 1)) ℝ) =
        -(z • (1 : Matrix (Fin (modalCutoffN lam + 1)) (Fin (modalCutoffN lam + 1)) ℝ) -
          closedLoopMatrix lam) := by abel
    rw [hneg, Matrix.det_neg, heval, mul_zero]
  rw [closedLoopMatrix_def] at hdet
  rw [hv_eq, closedLoopMatrix_def]
  exact (closedLoop_eigenvector_of_det_eq_zero (openLoopMatrix (modalCutoffN lam))
    (openLoopInputVec (modalCutoffN lam)) (ackermannGainVec lam) z hAz hdet).2

/-- **Closed-loop diagonalization (Section 3.3, `\eqref{S-sec}`)**: for `λ > 2 π^2`, the
eigenvector matrix `S = eigenvectorMatrix lam` is invertible and satisfies
`F = S diag(λ̂_0, ..., λ̂_N) S^{-1}`. -/
theorem closedLoopMatrix_eq_conj_diagonal {lam : ℝ} (hlam : 2 * Real.pi ^ 2 < lam) :
    IsUnit (eigenvectorMatrix lam) ∧
      closedLoopMatrix lam =
        eigenvectorMatrix lam * Matrix.diagonal (targetPole lam (modalCutoffN lam)) *
          (eigenvectorMatrix lam)⁻¹ := by
  have hN_pos : 0 < modalCutoffN lam := zero_lt_one.trans (one_lt_modalCutoffN hlam)
  have hchar : (Matrix.diagonal (openLoopEigenvalue (modalCutoffN lam)) +
      Matrix.vecMulVec (openLoopInputVec (modalCutoffN lam)) (ackermannGainVec lam)).charpoly =
      ∏ j : Fin (modalCutoffN lam + 1), (X - C (targetPole lam (modalCutoffN lam) j)) := by
    rw [← openLoopMatrix_def, ← closedLoopMatrix_def, charpoly_closedLoopMatrix hlam,
      desiredCharPoly_def]
  have hsim := closedLoop_similarity_cauchy
    (openLoopEigenvalue_injective (modalCutoffN lam))
    (targetPole_strictAnti hlam hN_pos).injective
    (openLoopInputVec_ne_zero (modalCutoffN lam))
    (fun i j ↦ (openLoopEigenvalue_sub_targetPole_pos hlam i j).2.ne')
    hchar
  have hS_eq : eigenvectorMatrix lam =
      Matrix.diagonal (openLoopInputVec (modalCutoffN lam)) *
        Matrix.cauchySubMatrix (openLoopEigenvalue (modalCutoffN lam))
          (targetPole lam (modalCutoffN lam)) := by
    rw [eigenvectorMatrix_eq_diagonal_mul_cauchyModalMatrix]; congr 1; ext k j
    rw [cauchyModalMatrix_def, Matrix.cauchySubMatrix_apply, Matrix.of_apply, one_div]
  rw [hS_eq, closedLoopMatrix_def, openLoopMatrix_def]
  exact ⟨hsim.1, hsim.2.2⟩

/-- **Eigenvector matrix upper bound (Section 3.3, `\eqref{T-2}`)**: for `λ > 2 π^2`,
`‖S‖_2 ≤ √(3 / 2) (N + 1)`. -/
theorem l2_opNorm_eigenvectorMatrix_le {lam : ℝ} (hlam : 2 * Real.pi ^ 2 < lam) :
    ‖eigenvectorMatrix lam‖ ≤ Real.sqrt (3 / 2) * ((modalCutoffN lam + 1 : ℕ) : ℝ) := by
  have hlam_gt1 : 1 < lam := by nlinarith [Real.pi_gt_three]
  have hdiag_le : ‖Matrix.diagonal (openLoopInputVec (modalCutoffN lam))‖ ≤ Real.sqrt (3 / 2) := by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ ?_
    have h1_le : (1 : ℝ) ≤ Real.sqrt (3 / 2) := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2), Real.sqrt_nonneg (3 / 2)]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [openLoopInputVec_zero, Real.norm_eq_abs, abs_one]; exact h1_le
    · rw [openLoopInputVec_succ, modalInputCoeff_def, Real.norm_eq_abs, abs_neg]
      have hcs := abs_real_inner_le_norm boundaryProfileL2 (dirichletSineL2 j.1)
      rw [MeasureTheory.orthonormal_dirichletSineL2.1 j.1, mul_one] at hcs
      exact hcs.trans (norm_boundaryProfileL2_le_one.trans h1_le)
  have hcauchy_le : ‖cauchyModalMatrix lam‖ ≤ ((modalCutoffN lam + 1 : ℕ) : ℝ) := by
    have hcard : (Fintype.card (Fin (modalCutoffN lam + 1)) : ℝ) =
        ((modalCutoffN lam + 1 : ℕ) : ℝ) := by simp
    rw [← mul_one ((modalCutoffN lam + 1 : ℕ) : ℝ), ← hcard]
    refine l2_opNorm_le_card_mul_of_entry_le (cauchyModalMatrix lam) zero_le_one fun k j ↦ ?_
    rw [cauchyModalMatrix_def, Matrix.of_apply]
    have hdiff := openLoopEigenvalue_sub_targetPole_pos hlam k j
    rw [abs_of_pos (one_div_pos.mpr hdiff.2), one_div_le hdiff.2 zero_lt_one, div_one]
    exact hlam_gt1.le.trans hdiff.1
  rw [eigenvectorMatrix_eq_diagonal_mul_cauchyModalMatrix]
  exact (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul hdiag_le hcauchy_le (norm_nonneg _) (Real.sqrt_nonneg _))

/-- **Inverse eigenvector matrix upper bound (Section 3.3, `\eqref{T-1-2}`)**: for `λ > 2 π^2`,
`‖S^{-1}‖_2 ≤ π (N + 1)^2 (4 λ)^{2 N + 2}`. -/
theorem l2_opNorm_inv_eigenvectorMatrix_le {lam : ℝ} (hlam : 2 * Real.pi ^ 2 < lam) :
    ‖(eigenvectorMatrix lam)⁻¹‖ ≤
      Real.pi * ((modalCutoffN lam + 1 : ℕ) : ℝ) ^ 2 * (4 * lam) ^ (2 * modalCutoffN lam + 2) := by
  set N := modalCutoffN lam
  have hlam_pos : 0 < lam := by nlinarith [Real.pi_gt_three]
  have hpi_sq_gt : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hN_pos : 0 < N := zero_lt_one.trans (one_lt_modalCutoffN hlam)
  have hμ_inj := openLoopEigenvalue_injective N
  have hpole_inj := (targetPole_strictAnti hlam hN_pos).injective
  have hdisj : ∀ i j : Fin (N + 1), openLoopEigenvalue N i - targetPole lam N j ≠ 0 :=
    fun i j ↦ (openLoopEigenvalue_sub_targetPole_pos hlam i j).2.ne'
  have hcauchy_eq : cauchyModalMatrix lam =
      Matrix.cauchySubMatrix (openLoopEigenvalue N) (targetPole lam N) := by
    ext k j; rw [cauchyModalMatrix_def, Matrix.cauchySubMatrix_apply, Matrix.of_apply, one_div]
  have hinv_split : (eigenvectorMatrix lam)⁻¹ =
      (cauchyModalMatrix lam)⁻¹ *
        Matrix.diagonal (fun i : Fin (N + 1) ↦ (openLoopInputVec N i)⁻¹) := by
    rw [eigenvectorMatrix_eq_diagonal_mul_cauchyModalMatrix]
    refine Matrix.inv_eq_right_inv ?_
    have hc_det : IsUnit (cauchyModalMatrix lam).det := (Matrix.isUnit_iff_isUnit_det _).mp
      (by rw [hcauchy_eq]; exact (Matrix.isUnit_cauchySubMatrix_iff hdisj).mpr ⟨hμ_inj, hpole_inj⟩)
    have hd_inv : Matrix.diagonal (openLoopInputVec N) *
        Matrix.diagonal (fun i : Fin (N + 1) ↦ (openLoopInputVec N i)⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
      exact mul_inv_cancel₀ (openLoopInputVec_ne_zero N i)
    calc Matrix.diagonal (openLoopInputVec N) * cauchyModalMatrix lam *
          ((cauchyModalMatrix lam)⁻¹ *
            Matrix.diagonal (fun i : Fin (N + 1) ↦ (openLoopInputVec N i)⁻¹))
        = Matrix.diagonal (openLoopInputVec N) *
            (cauchyModalMatrix lam * (cauchyModalMatrix lam)⁻¹) *
            Matrix.diagonal (fun i : Fin (N + 1) ↦ (openLoopInputVec N i)⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv _ hc_det, Matrix.mul_one, hd_inv]
  have hA_ge : ∀ j : Fin (N + 1), 1 ≤ |schechterProdLeft (openLoopEigenvalue N) j| := by
    intro j; rw [schechterProdLeft_def, Finset.abs_prod]
    refine one_le_prod_of_one_le (Finset.univ.erase j) _ fun l hl ↦ ?_
    have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
    revert hlj
    refine Fin.cases ?_ (fun j' ↦ ?_) j <;> refine Fin.cases ?_ (fun l' ↦ ?_) l <;> intro hlj
    · exact absurd rfl hlj
    · rw [openLoopEigenvalue_zero, openLoopEigenvalue_succ, dirichletEigenvalue_def]
      have hl1 : (1 : ℝ) ≤ ((l'.1 : ℝ) + 1) ^ 2 := by
        have : (1 : ℝ) ≤ (l'.1 : ℝ) + 1 := by linarith [(Nat.cast_nonneg l'.1 : (0 : ℝ) ≤ l'.1)]
        nlinarith
      rw [abs_of_pos (by nlinarith)]; nlinarith
    · rw [openLoopEigenvalue_succ, openLoopEigenvalue_zero, dirichletEigenvalue_def]
      have hj1 : (1 : ℝ) ≤ ((j'.1 : ℝ) + 1) ^ 2 := by
        have : (1 : ℝ) ≤ (j'.1 : ℝ) + 1 := by linarith [(Nat.cast_nonneg j'.1 : (0 : ℝ) ≤ j'.1)]
        nlinarith
      rw [abs_of_neg (by nlinarith)]; nlinarith
    · rw [openLoopEigenvalue_succ, openLoopEigenvalue_succ, dirichletEigenvalue_def,
        dirichletEigenvalue_def]
      have hcast : (1 : ℝ) ≤ |((j'.1 : ℝ) + 1) ^ 2 - ((l'.1 : ℝ) + 1) ^ 2| := by
        rw [← cast_modeSqNatDiff]
        exact_mod_cast modeSqNatDiff_pos (fun h ↦ hlj (congrArg Fin.succ (Fin.ext h.symm)))
      have hsub : (1 - (((j'.1 : ℝ) + 1) * Real.pi) ^ 2) -
          (1 - (((l'.1 : ℝ) + 1) * Real.pi) ^ 2) =
          -((((j'.1 : ℝ) + 1) ^ 2 - ((l'.1 : ℝ) + 1) ^ 2) * Real.pi ^ 2) := by ring
      rw [hsub, abs_neg, abs_mul, abs_of_pos (sq_pos_of_pos Real.pi_pos)]; nlinarith
  have hB_ge : ∀ k : Fin (N + 1), 1 ≤ |schechterProdRight (targetPole lam N) k| := by
    intro k; rw [schechterProdRight_def, Finset.abs_prod]
    have hfl_ge : (N : ℝ) ≤ (Int.floor lam : ℝ) := by
      have hN_le : (N : ℝ) ≤ Real.sqrt lam := modalCutoffN_le_sqrt hlam
      have hsqrt_le : Real.sqrt lam ≤ lam - 1 := by
        nlinarith [Real.sq_sqrt hlam_pos.le, Real.sqrt_nonneg lam, Real.pi_gt_three]
      have hlt_fl : lam - 1 < (Int.floor lam : ℝ) := Int.sub_one_lt_floor lam
      linarith
    have hstep_ge : (1 : ℝ) ≤ (Int.floor lam : ℝ) / (N : ℝ) :=
      (one_le_div (Nat.cast_pos.mpr hN_pos)).mpr hfl_ge
    refine one_le_prod_of_one_le (Finset.univ.erase k) _ fun l hl ↦ ?_
    have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
    rw [targetPole_def, targetPole_def]
    have hsub : -(-3 * lam - (Int.floor lam : ℝ) / (N : ℝ) * (k.1 : ℝ)) +
        (-3 * lam - (Int.floor lam : ℝ) / (N : ℝ) * (l.1 : ℝ)) =
        ((Int.floor lam : ℝ) / (N : ℝ)) * ((k.1 : ℝ) - (l.1 : ℝ)) := by ring
    rw [hsub, abs_mul, abs_of_pos (zero_lt_one.trans_le hstep_ge)]
    have hdiff_ge : (1 : ℝ) ≤ |(k.1 : ℝ) - (l.1 : ℝ)| := by
      rcases lt_or_gt_of_ne (fun h ↦ hlk.symm (Fin.ext h)) with hlt | hgt
      · have : (k.1 : ℝ) + 1 ≤ (l.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have : (l.1 : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        rw [abs_of_pos (by linarith)]; linarith
    nlinarith
  have hschechter_bound : ∀ k j : Fin (N + 1),
      |schechterCauchyInv (openLoopEigenvalue N) (targetPole lam N) k j| ≤
        (4 * lam) ^ (2 * N + 2) := by
    intro k j; rw [schechterCauchyInv_apply, abs_div, abs_mul, abs_mul, Finset.abs_prod]
    have hnum_le : (∏ l : Fin (N + 1),
        |(openLoopEigenvalue N j - targetPole lam N l) *
          (openLoopEigenvalue N l - targetPole lam N k)|) ≤ (4 * lam) ^ (2 * N + 2) := by
      have hterm : ∀ l : Fin (N + 1),
          |(openLoopEigenvalue N j - targetPole lam N l) *
            (openLoopEigenvalue N l - targetPole lam N k)| ≤ (4 * lam) ^ 2 := by
        intro l
        have h1_pos := (openLoopEigenvalue_sub_targetPole_pos hlam j l).2
        have h2_pos := (openLoopEigenvalue_sub_targetPole_pos hlam l k).2
        have h1_le : openLoopEigenvalue N j - targetPole lam N l ≤ 4 * lam := by
          have hμ := (openLoopEigenvalue_lt_zero N j).1.trans (openLoopEigenvalue_lt_zero N j).2.le
          have hp := (targetPole_bounds hlam l).1; linarith
        have h2_le : openLoopEigenvalue N l - targetPole lam N k ≤ 4 * lam := by
          have hμ := (openLoopEigenvalue_lt_zero N l).1.trans (openLoopEigenvalue_lt_zero N l).2.le
          have hp := (targetPole_bounds hlam k).1; linarith
        rw [abs_mul, abs_of_pos h1_pos, abs_of_pos h2_pos]; nlinarith
      calc (∏ l : Fin (N + 1),
            |(openLoopEigenvalue N j - targetPole lam N l) *
              (openLoopEigenvalue N l - targetPole lam N k)|)
          ≤ ∏ _l : Fin (N + 1), (4 * lam) ^ 2 :=
            prod_le_prod_of_nonneg Finset.univ _ _ (fun _ _ ↦ abs_nonneg _) fun l _ ↦ hterm l
        _ = (4 * lam) ^ (2 * N + 2) := by simp [← pow_mul]; ring_nf
    have hden_ge : 1 ≤ |schechterProdLeft (openLoopEigenvalue N) j| *
        |schechterProdRight (targetPole lam N) k| *
        |openLoopEigenvalue N j - targetPole lam N k| := by
      have hjk := openLoopEigenvalue_sub_targetPole_pos hlam j k
      have hjk1 : (1 : ℝ) ≤ |openLoopEigenvalue N j - targetPole lam N k| := by
        rw [abs_of_pos hjk.2]
        have hlam1 : (1 : ℝ) ≤ lam := by nlinarith
        exact hlam1.trans hjk.1
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (hA_ge j) (hB_ge k)) hjk1
    exact (div_le_self (by positivity) hden_ge).trans hnum_le
  have hcauchy_inv_le : ‖(cauchyModalMatrix lam)⁻¹‖ ≤
      ((N + 1 : ℕ) : ℝ) * (4 * lam) ^ (2 * N + 2) := by
    rw [hcauchy_eq]
    simpa only [Fintype.card_fin] using
      cauchySubMatrix_inv_l2_opNorm_le hμ_inj hpole_inj hdisj (by positivity) hschechter_bound
  rw [hinv_split]
  calc ‖(cauchyModalMatrix lam)⁻¹ *
        Matrix.diagonal (fun i : Fin (N + 1) ↦ (openLoopInputVec N i)⁻¹)‖
      ≤ ‖(cauchyModalMatrix lam)⁻¹‖ *
          ‖Matrix.diagonal (fun i : Fin (N + 1) ↦ (openLoopInputVec N i)⁻¹)‖ :=
        Matrix.l2_opNorm_mul _ _
    _ ≤ (((N + 1 : ℕ) : ℝ) * (4 * lam) ^ (2 * N + 2)) * (Real.pi * ((N + 1 : ℕ) : ℝ)) :=
        mul_le_mul hcauchy_inv_le (l2_opNorm_diagonal_inv_openLoopInputVec_le N)
          (norm_nonneg _) (by positivity)
    _ = Real.pi * ((N + 1 : ℕ) : ℝ) ^ 2 * (4 * lam) ^ (2 * N + 2) := by ring

/-- **Closed-loop matrix exponential decay estimate (Section 3.3, `\eqref{F-NORM}`)**: there
exists a universal constant `D_F ≥ 1` such that for all `λ > 2 π^2` and all `t ≥ 0`,
`‖e^{F t}‖_2 ≤ exp(D_F √λ ln λ) e^{-3 λ t}`. -/
theorem exists_l2_opNorm_exp_closedLoopMatrix_le :
    ∃ D_F : ℝ, 1 ≤ D_F ∧ ∀ {lam : ℝ}, 2 * Real.pi ^ 2 < lam → ∀ {t : ℝ}, 0 ≤ t →
      ‖NormedSpace.exp (t • closedLoopMatrix lam)‖ ≤
        Real.exp (D_F * Real.sqrt lam * Real.log lam) * Real.exp (-3 * lam * t) := by
  refine ⟨14, by norm_num, fun {lam} hlam {t} ht ↦ ?_⟩
  set N := modalCutoffN lam
  have hlam_pos : 0 < lam := by nlinarith [Real.pi_gt_three]
  obtain ⟨hS_unit, hF_diag⟩ := closedLoopMatrix_eq_conj_diagonal hlam
  have hexp_le : ‖NormedSpace.exp (t • closedLoopMatrix lam)‖ ≤
      ‖(eigenvectorMatrix lam)⁻¹‖ * ‖eigenvectorMatrix lam‖ * Real.exp (-(3 * lam) * t) :=
    l2_opNorm_exp_smul_le_of_conj_diagonal hS_unit hF_diag
      (fun i ↦ by linarith [(targetPole_bounds hlam i).2]) ht
  have hE := lam_le_exp_sqrt_mul_log hlam
  have hN1_exp := modalCutoffN_add_one_le_exp hlam
  have hpi_exp : Real.pi ≤ Real.exp (Real.sqrt lam * Real.log lam) :=
    (by nlinarith [Real.pi_gt_three] : Real.pi ≤ lam).trans hE
  have hsqrt32_exp : Real.sqrt (3 / 2) ≤ Real.exp (Real.sqrt lam * Real.log lam) := by
    have h32 : Real.sqrt (3 / 2) ≤ 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2), Real.sqrt_nonneg (3 / 2)]
    exact (by nlinarith [Real.pi_gt_three] : Real.sqrt (3 / 2) ≤ lam).trans hE
  have h4lam_pow : (4 * lam) ^ (2 * N + 2) ≤ Real.exp (8 * Real.sqrt lam * Real.log lam) := by
    refine (four_mul_lam_pow_le_exp hlam (2 * N + 2)).trans (Real.exp_le_exp.mpr ?_)
    have hN1_2sqrt : ((N + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt lam := by
      have hsqrt_ge : 1 ≤ Real.sqrt lam := by
        nlinarith [Real.sq_sqrt hlam_pos.le, Real.sqrt_nonneg lam, Real.pi_gt_three]
      push_cast; linarith [modalCutoffN_le_sqrt hlam]
    have hlog_pos : 0 < Real.log lam := zero_lt_one.trans (one_lt_log_of_two_pi_sq_lt hlam)
    have hcast : ((2 * N + 2 : ℕ) : ℝ) = 2 * ((N + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]; nlinarith
  have hS_inv_prod : ‖(eigenvectorMatrix lam)⁻¹‖ * ‖eigenvectorMatrix lam‖ ≤
      Real.exp (14 * Real.sqrt lam * Real.log lam) := by
    have hlog_pos : 0 < Real.log lam := zero_lt_one.trans (one_lt_log_of_two_pi_sq_lt hlam)
    calc ‖(eigenvectorMatrix lam)⁻¹‖ * ‖eigenvectorMatrix lam‖
        ≤ (Real.pi * ((N + 1 : ℕ) : ℝ) ^ 2 * (4 * lam) ^ (2 * N + 2)) *
            (Real.sqrt (3 / 2) * ((N + 1 : ℕ) : ℝ)) :=
          mul_le_mul (l2_opNorm_inv_eigenvectorMatrix_le hlam) (l2_opNorm_eigenvectorMatrix_le hlam)
            (norm_nonneg _) (by positivity)
      _ = Real.pi * Real.sqrt (3 / 2) *
            (((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ))) *
            (4 * lam) ^ (2 * N + 2) := by ring
      _ ≤ (Real.exp (Real.sqrt lam * Real.log lam) * Real.exp (Real.sqrt lam * Real.log lam)) *
            (Real.exp (Real.sqrt lam * Real.log lam) *
              (Real.exp (Real.sqrt lam * Real.log lam) * Real.exp (Real.sqrt lam * Real.log lam))) *
            Real.exp (8 * Real.sqrt lam * Real.log lam) :=
          mul_le_mul
            (mul_le_mul
              (mul_le_mul hpi_exp hsqrt32_exp (Real.sqrt_nonneg _) (by positivity))
              (mul_le_mul hN1_exp (mul_le_mul hN1_exp hN1_exp (by positivity) (by positivity))
                (by positivity) (by positivity))
              (by positivity) (by positivity))
            h4lam_pow (by positivity) (by positivity)
      _ = Real.exp (13 * Real.sqrt lam * Real.log lam) := by
          simp only [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (14 * Real.sqrt lam * Real.log lam) :=
          Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg lam])
  calc ‖NormedSpace.exp (t • closedLoopMatrix lam)‖
      ≤ ‖(eigenvectorMatrix lam)⁻¹‖ * ‖eigenvectorMatrix lam‖ * Real.exp (-(3 * lam) * t) := hexp_le
    _ ≤ Real.exp (14 * Real.sqrt lam * Real.log lam) * Real.exp (-3 * lam * t) := by
        rw [show -(3 * lam) * t = -3 * lam * t by ring]
        exact mul_le_mul_of_nonneg_right hS_inv_prod (Real.exp_nonneg _)

end ClosedLoopSemigroupEstimate

/-! ### 4. Section 3.1 Shifted Lyapunov Equation and Proposition 3.2 Bounds -/

section LyapunovBounds

/-- **Hurwitz stability of the shifted closed-loop matrix (Section 3.1)**: for `λ > 2 π^2`,
`F + λ I` is Hurwitz stable (`(closedLoopMatrix lam + lam • 1).IsHurwitzStable`). -/
theorem isHurwitzStable_closedLoopMatrix_add_smul {lam : ℝ} (hlam : 2 * Real.pi ^ 2 < lam) :
    (closedLoopMatrix lam +
      lam • (1 : Matrix (Fin (modalCutoffN lam + 1))
        (Fin (modalCutoffN lam + 1)) ℝ)).IsHurwitzStable := by
  set N := modalCutoffN lam
  have hlam_pos : 0 < lam := by nlinarith [Real.pi_gt_three]
  obtain ⟨hS_unit, hF_diag⟩ := closedLoopMatrix_eq_conj_diagonal hlam
  have hS_det : IsUnit (eigenvectorMatrix lam).det := (Matrix.isUnit_iff_isUnit_det _).mp hS_unit
  have hshift_diag : closedLoopMatrix lam +
      lam • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) =
      eigenvectorMatrix lam * Matrix.diagonal (fun i ↦ targetPole lam N i + lam) *
        (eigenvectorMatrix lam)⁻¹ := by
    have hone_conj : lam • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) =
        eigenvectorMatrix lam * Matrix.diagonal (fun _ : Fin (N + 1) ↦ lam) *
          (eigenvectorMatrix lam)⁻¹ := by
      have hdiag : Matrix.diagonal (fun _ : Fin (N + 1) ↦ lam) =
          lam • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hdiag, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_nonsing_inv _ hS_det]
    rw [hF_diag, hone_conj, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
  have hchar : (closedLoopMatrix lam +
      lam • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)).charpoly =
      ∏ i : Fin (N + 1), (X - C (targetPole lam N i + lam)) := by
    rw [hshift_diag, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hS_det, Matrix.one_mul, Matrix.charpoly_diagonal]
  rw [Matrix.isHurwitzStable_iff]
  intro z hz
  rw [hchar, map_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨i, _, hi⟩ := hz
  simp only [map_sub, aeval_X, aeval_C, sub_eq_zero] at hi
  rw [hi]
  have hpole : targetPole lam N i ≤ -3 * lam := (targetPole_bounds hlam i).2
  change (↑(targetPole lam N i + lam) : ℂ).re < 0
  rw [Complex.ofReal_re]
  linarith

/-- **Shifted Lyapunov equation (Section 3.1, `\eqref{ly-eq}`)**: for `λ > 2 π^2`,
`P = lyapunovMatrix lam` satisfies `F^⊤ P + P F + 2 λ P = -I`. -/
theorem lyapunov_eq_closedLoopMatrix {lam : ℝ} (hlam : 2 * Real.pi ^ 2 < lam) :
    (closedLoopMatrix lam)ᵀ * lyapunovMatrix lam + lyapunovMatrix lam * closedLoopMatrix lam +
      (2 * lam) • lyapunovMatrix lam = -1 := by
  have hP_eq : lyapunovMatrix lam = shiftedLyapunovGramian (closedLoopMatrix lam) lam := by
    rw [lyapunovMatrix_def, shiftedLyapunovGramian_def]
  rw [hP_eq]
  exact (lyapunov_eq_shiftedLyapunovGramian (isHurwitzStable_closedLoopMatrix_add_smul hlam)).2

/-- **Positive definiteness of `P` (Section 3.1)**: for `λ > 2 π^2`, `P = lyapunovMatrix lam`
is positive definite (`(lyapunovMatrix lam).PosDef`). -/
theorem posDef_lyapunovMatrix {lam : ℝ} (hlam : 2 * Real.pi ^ 2 < lam) :
    (lyapunovMatrix lam).PosDef := by
  have hP_eq : lyapunovMatrix lam = shiftedLyapunovGramian (closedLoopMatrix lam) lam := by
    rw [lyapunovMatrix_def, shiftedLyapunovGramian_def]
  rw [hP_eq]
  exact posDef_shiftedLyapunovGramian (isHurwitzStable_closedLoopMatrix_add_smul hlam)

/-- **Proposition 3.2**: there exist universal constants `D₁, D₂ > 1` such
that for every `λ > 2 π^2`, the extreme eigenvalues of `P = lyapunovMatrix lam` satisfy
`σ_max(P) ≤ exp(D₁ √λ ln λ)` and `σ_min(P) ≥ exp(-D₂ √λ ln λ)`. -/
theorem exists_lyapunov_eigenvalue_bounds :
    ∃ D₁ D₂ : ℝ, 1 < D₁ ∧ 1 < D₂ ∧ ∀ {lam : ℝ}, 2 * Real.pi ^ 2 < lam →
      (isHermitian_lyapunovMatrix lam).eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤
        Real.exp (D₁ * Real.sqrt lam * Real.log lam) ∧
      Real.exp (-D₂ * Real.sqrt lam * Real.log lam) ≤
        (isHermitian_lyapunovMatrix lam).eigenvalues₀
          ⟨Fintype.card (Fin (modalCutoffN lam + 1)) - 1,
            Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  obtain ⟨D_F, hDF_ge, hF_decay⟩ := exists_l2_opNorm_exp_closedLoopMatrix_le
  obtain ⟨D_K, hDK_ge, hK_bound⟩ := exists_norm_ackermannGainVec_le_exp
  refine ⟨2 * D_F, D_K + 6, by linarith, by linarith, fun {lam} hlam ↦ ?_⟩
  set N := modalCutoffN lam
  have hlam_pos : 0 < lam := by nlinarith [Real.pi_gt_three]
  have hHurw := isHurwitzStable_closedLoopMatrix_add_smul hlam
  have hP_eq : lyapunovMatrix lam = shiftedLyapunovGramian (closedLoopMatrix lam) lam := by
    rw [lyapunovMatrix_def, shiftedLyapunovGramian_def]
  refine ⟨?_, ?_⟩
  · have hmax_eq : (isHermitian_lyapunovMatrix lam).eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
        ‖lyapunovMatrix lam‖ :=
      eigenvalues₀_zero_eq_l2_opNorm (posSemidef_lyapunovMatrix lam)
    rw [hmax_eq, hP_eq]
    have hint_le := l2_opNorm_shiftedLyapunovGramian_le_of_exp_decay hHurw hlam_pos
      (fun τ hτ ↦ hF_decay hlam hτ)
    have h4lam_ge : 1 ≤ 4 * lam := by nlinarith [Real.pi_gt_three]
    calc ‖shiftedLyapunovGramian (closedLoopMatrix lam) lam‖
        ≤ (Real.exp (D_F * Real.sqrt lam * Real.log lam)) ^ 2 / (4 * lam) := hint_le
      _ ≤ (Real.exp (D_F * Real.sqrt lam * Real.log lam)) ^ 2 := div_le_self (sq_nonneg _) h4lam_ge
      _ = Real.exp ((2 * D_F) * Real.sqrt lam * Real.log lam) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
  · have hmin_lt := lt_eigenvalues₀_last_shiftedLyapunovGramian hHurw
      (posSemidef_shiftedLyapunovGramian (closedLoopMatrix lam) lam)
    have hmin_congr : (isHermitian_lyapunovMatrix lam).eigenvalues₀
        ⟨Fintype.card (Fin (N + 1)) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
        (posSemidef_shiftedLyapunovGramian (closedLoopMatrix lam) lam).isHermitian.eigenvalues₀
          ⟨Fintype.card (Fin (N + 1)) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
      congr 1
    rw [hmin_congr]
    have hA0_le : ‖openLoopMatrix N‖ ≤ 2 * lam := by
      rw [openLoopMatrix_def, Matrix.l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun i ↦ ?_
      rw [Real.norm_eq_abs, abs_le]
      have h1 := neg_two_mul_le_openLoopEigenvalue hlam i
      have h2 := (openLoopEigenvalue_lt_zero N i).1.trans (openLoopEigenvalue_lt_zero N i).2.le
      exact ⟨by linarith, by linarith⟩
    have hB0_le : ‖(WithLp.toLp 2 (openLoopInputVec N) : EuclideanSpace ℝ (Fin (N + 1)))‖ ≤
        ((N + 1 : ℕ) : ℝ) := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [PiLp.norm_sq_eq_of_L2]
      have hterm : ∀ i : Fin (N + 1), ‖openLoopInputVec N i‖ ^ 2 ≤ 1 := by
        intro i; refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp [openLoopInputVec_zero]
        · rw [openLoopInputVec_succ, modalInputCoeff_def, Real.norm_eq_abs, abs_neg]
          have hcs := abs_real_inner_le_norm boundaryProfileL2 (dirichletSineL2 j.1)
          rw [MeasureTheory.orthonormal_dirichletSineL2.1 j.1, mul_one] at hcs
          have h1 := hcs.trans norm_boundaryProfileL2_le_one
          nlinarith [abs_nonneg ⟪boundaryProfileL2, dirichletSineL2 j.1⟫_ℝ]
      calc (∑ i : Fin (N + 1), ‖openLoopInputVec N i‖ ^ 2)
          ≤ ∑ _i : Fin (N + 1), (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = ((N + 1 : ℕ) : ℝ) := by simp
        _ ≤ ((N + 1 : ℕ) : ℝ) ^ 2 := by
            have h1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
            nlinarith
    have hBK_le : ‖Matrix.vecMulVec (openLoopInputVec N) (ackermannGainVec lam)‖ ≤
        ((N + 1 : ℕ) : ℝ) * Real.exp (D_K * Real.sqrt lam * Real.log lam) :=
      (l2_opNorm_vecMulVec_le (openLoopInputVec N) (ackermannGainVec lam)).trans
        (mul_le_mul hB0_le (hK_bound hlam) (norm_nonneg _) (by positivity))
    have hlamI_le : ‖lam • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)‖ ≤ lam := by
      have hdiag : lam • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) =
          Matrix.diagonal (fun _ : Fin (N + 1) ↦ lam) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hdiag, Matrix.l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg hlam_pos.le).mpr fun _ ↦ ?_
      rw [Real.norm_eq_abs, abs_of_pos hlam_pos]
    have hshift_le : ‖closedLoopMatrix lam +
        lam • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)‖ ≤
        2 * lam + ((N + 1 : ℕ) : ℝ) * Real.exp (D_K * Real.sqrt lam * Real.log lam) + lam := by
      rw [closedLoopMatrix_def, add_assoc]
      refine (norm_add_le _ _).trans ?_
      have h2 := norm_add_le (Matrix.vecMulVec (openLoopInputVec N) (ackermannGainVec lam))
        (lam • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ))
      linarith
    have hE := lam_le_exp_sqrt_mul_log hlam
    have hN1_exp := modalCutoffN_add_one_le_exp hlam
    have h4_exp : (4 : ℝ) ≤ Real.exp (Real.sqrt lam * Real.log lam) :=
      (by nlinarith [Real.pi_gt_three] : (4 : ℝ) ≤ lam).trans hE
    have hlog_pos : 0 < Real.log lam := zero_lt_one.trans (one_lt_log_of_two_pi_sq_lt hlam)
    have h4norm_le : 4 * ‖closedLoopMatrix lam +
        lam • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)‖ ≤
        Real.exp ((D_K + 6) * Real.sqrt lam * Real.log lam) := by
      have hsum_le : 2 * lam + ((N + 1 : ℕ) : ℝ) * Real.exp (D_K * Real.sqrt lam * Real.log lam) +
          lam ≤ 4 * (Real.exp (Real.sqrt lam * Real.log lam) *
            Real.exp (D_K * Real.sqrt lam * Real.log lam)) := by
        have h1 : lam ≤ Real.exp (Real.sqrt lam * Real.log lam) *
            Real.exp (D_K * Real.sqrt lam * Real.log lam) := by
          have : 1 ≤ Real.exp (D_K * Real.sqrt lam * Real.log lam) :=
            Real.one_le_exp (by positivity : (0 : ℝ) ≤ D_K * Real.sqrt lam * Real.log lam)
          nlinarith
        have h2 := mul_le_mul_of_nonneg_right hN1_exp
          (Real.exp_nonneg (D_K * Real.sqrt lam * Real.log lam))
        linarith
      calc 4 * ‖closedLoopMatrix lam +
            lam • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)‖
          ≤ 4 * (4 * (Real.exp (Real.sqrt lam * Real.log lam) *
              Real.exp (D_K * Real.sqrt lam * Real.log lam))) := by linarith
        _ = (4 * 4) * (Real.exp (Real.sqrt lam * Real.log lam) *
              Real.exp (D_K * Real.sqrt lam * Real.log lam)) := by ring
        _ ≤ (Real.exp (Real.sqrt lam * Real.log lam) * Real.exp (Real.sqrt lam * Real.log lam)) *
              (Real.exp (Real.sqrt lam * Real.log lam) *
                Real.exp (D_K * Real.sqrt lam * Real.log lam)) :=
            mul_le_mul (mul_le_mul h4_exp h4_exp (by norm_num) (by positivity))
              (le_refl _) (by positivity) (by positivity)
        _ = Real.exp ((D_K + 3) * Real.sqrt lam * Real.log lam) := by
            simp only [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp ((D_K + 6) * Real.sqrt lam * Real.log lam) :=
            Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg lam])
    have hrecip : Real.exp (-(D_K + 6) * Real.sqrt lam * Real.log lam) ≤
        1 / (4 * ‖closedLoopMatrix lam +
          lam • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)‖) := by
      have hneg_eq : -(D_K + 6) * Real.sqrt lam * Real.log lam =
          -((D_K + 6) * Real.sqrt lam * Real.log lam) := by ring
      rw [hneg_eq, Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by linarith [hmin_lt.1]) h4norm_le
    exact hrecip.trans hmin_lt.2.le

end LyapunovBounds

end Papers.arxiv_2607_03031
