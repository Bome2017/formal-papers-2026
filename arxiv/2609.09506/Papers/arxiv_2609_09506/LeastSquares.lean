module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Bělík, Akil Narayan, John Turnage,
   "Constructive Tchakaloff results and well-conditioned quadrature through randomized least
   squares", arXiv:2609.09506, https://arxiv.org/abs/2609.09506. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09506.Admissibility
public import TauCeti.Probability.StrongLaw
public import TauCeti.Topology.Instances.Matrix

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Weighted Least Squares Approximations, Weights, Reality, and Asymptotics

This module formalizes Section 3 (`sec:ls`) and the proof of `lemma:real-ls-weights` in Appendix B
(`app:Real-ls-weights`) of Filip Bělík, Akil Narayan, and John Turnage, *"Constructive Tchakaloff
results and well-conditioned quadrature through randomized least squares"* (`arXiv:2609.09506`).

## Main declarations

- `evalMatrix`, `lsWeightMatrix`, `empGramian`, `empGramian_apply`,
  `empGramian_eq_conjTranspose_mul`, `empGramian_eq_sum_rankOne`, `empGramian_isHermitian`,
  `empGramian_posSemidef`.
- `lsCoeffs`, `lsApprox`, `lsApprox_mem`, `lsWeights`, `lsWeights_apply`, `lsWeights_eq_vecMul`,
  `quadEval_lsWeights_eq`, `lsCoeffs_of_basis_eq`, `lsApprox_eq_self`, `isExactOnV_lsWeights`,
  `lsApprox_minimizer`.
- `real_lsWeights_of_isRealPreserving` (`lemma:real-ls-weights`).
- `refQuadEval`, `integral_refQuadEval_pi`, `quadCondNum_refQuadEval_le`,
  `quadCondNum_refQuadEval_eq`, `quadCondNum_refQuadEval_eq_of_injective`,
  `integral_mean_refWeightMag_pi`.
- `integral_empGramian_pi`, `empGramian_tendsto_one_ae`, `lsWeights_tendsto_refWeight_ae`
  (`lemma:wm-asymptotic`).

## Source correspondence

- `ls.tex` (`\label{sec:ls}`, `\label{eq:wls-functional}`–
  `\label{eq:reference-weight-rule}`).
- `lemmas.tex`.

## Formalization Notes

None for the declarations in this file.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_09506

open MeasureTheory Filter ProbabilityTheory Matrix
open scoped ENNReal NNReal Topology BigOperators Matrix ComplexOrder

/-! ### 1. Evaluation Matrix, Weight Matrix, and Empirical Gramian -/

section Matrices

variable {D : Type*}

/-- Evaluation matrix `V` with entries `(V)_{m, n} = φ_n(x_m)`. -/
def evalMatrix {N M : ℕ} (φ : Fin N → D → ℂ) (x : Fin M → D) : Matrix (Fin M) (Fin N) ℂ :=
  Matrix.of fun m n ↦ φ n (x m)

lemma evalMatrix_def {N M : ℕ} (φ : Fin N → D → ℂ) (x : Fin M → D) :
    evalMatrix φ x = Matrix.of fun m n ↦ φ n (x m) := by rfl

@[simp]
lemma evalMatrix_apply {N M : ℕ} (φ : Fin N → D → ℂ) (x : Fin M → D) (m : Fin M) (n : Fin N) :
    evalMatrix φ x m n = φ n (x m) := by rfl

/-- Diagonal least-squares weight matrix `W` with diagonal entries `1 / (M * τ²(x_m))`. -/
def lsWeightMatrix {M : ℕ} (τsq : D → ℝ) (x : Fin M → D) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.diagonal fun m ↦ ((((M : ℝ) * τsq (x m))⁻¹ : ℝ) : ℂ)

lemma lsWeightMatrix_def {M : ℕ} (τsq : D → ℝ) (x : Fin M → D) :
    lsWeightMatrix τsq x = Matrix.diagonal fun m ↦ ((((M : ℝ) * τsq (x m))⁻¹ : ℝ) : ℂ) := by
  rfl

@[simp]
lemma lsWeightMatrix_apply {M : ℕ} (τsq : D → ℝ) (x : Fin M → D) (m k : Fin M) :
    lsWeightMatrix τsq x m k =
      if m = k then ((((M : ℝ) * τsq (x m))⁻¹ : ℝ) : ℂ) else 0 := by
  simp [lsWeightMatrix_def, Matrix.diagonal_apply]

/-- Empirical Gramian matrix `G^{(M)} = V^* W V`. -/
def empGramian {N M : ℕ} (φ : Fin N → D → ℂ) (τsq : D → ℝ) (x : Fin M → D) :
    Matrix (Fin N) (Fin N) ℂ :=
  (evalMatrix φ x)ᴴ * lsWeightMatrix τsq x * evalMatrix φ x

lemma empGramian_def {N M : ℕ} (φ : Fin N → D → ℂ) (τsq : D → ℝ) (x : Fin M → D) :
    empGramian φ τsq x = (evalMatrix φ x)ᴴ * lsWeightMatrix τsq x * evalMatrix φ x := by rfl

lemma empGramian_eq_conjTranspose_mul {N M : ℕ} (φ : Fin N → D → ℂ) (τsq : D → ℝ)
    (x : Fin M → D) :
    empGramian φ τsq x = (evalMatrix φ x)ᴴ * lsWeightMatrix τsq x * evalMatrix φ x := by rfl

lemma empGramian_apply {N M : ℕ} (φ : Fin N → D → ℂ) (τsq : D → ℝ) (x : Fin M → D)
    (j k : Fin N) :
    empGramian φ τsq x j k =
      ∑ m : Fin M, ((((M : ℝ) * τsq (x m))⁻¹ : ℝ) : ℂ) * (star (φ j (x m)) * φ k (x m)) := by
  rw [empGramian_def, Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Matrix.conjTranspose_apply, evalMatrix_apply, lsWeightMatrix_def,
    Matrix.diagonal_mul, evalMatrix_apply]
  ring

lemma empGramian_eq_sum_rankOne {N M : ℕ} (φ : Fin N → D → ℂ) (τsq : D → ℝ) (x : Fin M → D) :
    empGramian φ τsq x =
      ∑ m : Fin M, ((((M : ℝ) * τsq (x m))⁻¹ : ℝ) : ℂ) •
        Matrix.vecMulVec (fun j ↦ star (φ j (x m))) (fun k ↦ φ k (x m)) := by
  ext j k
  rw [empGramian_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]

private lemma lsWeightMatrix_conjTranspose {M : ℕ} (τsq : D → ℝ) (x : Fin M → D) :
    (lsWeightMatrix τsq x)ᴴ = lsWeightMatrix τsq x := by
  rw [lsWeightMatrix_def, Matrix.diagonal_conjTranspose]
  congr 1
  ext m
  simp

lemma empGramian_isHermitian {N M : ℕ} (φ : Fin N → D → ℂ) (τsq : D → ℝ) (x : Fin M → D) :
    (empGramian φ τsq x).IsHermitian := by
  rw [Matrix.IsHermitian, empGramian_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, lsWeightMatrix_conjTranspose, Matrix.mul_assoc]

lemma empGramian_posSemidef {N M : ℕ} (φ : Fin N → D → ℂ) {τsq : D → ℝ} {x : Fin M → D}
    (hτ : ∀ m, 0 ≤ τsq (x m)) : (empGramian φ τsq x).PosSemidef := by
  let S : Matrix (Fin M) (Fin M) ℂ :=
    Matrix.diagonal fun m ↦ ((Real.sqrt (((M : ℝ) * τsq (x m))⁻¹) : ℝ) : ℂ)
  have hS_conj : Sᴴ = S := by rw [Matrix.diagonal_conjTranspose]; congr 1; ext m; simp
  have hW : lsWeightMatrix τsq x = Sᴴ * S := by
    rw [hS_conj, lsWeightMatrix_def, Matrix.diagonal_mul_diagonal]
    congr 1; ext m
    rw [← Complex.ofReal_mul,
      Real.mul_self_sqrt (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg M) (hτ m)))]
  have hG : empGramian φ τsq x = (S * evalMatrix φ x)ᴴ * (S * evalMatrix φ x) := by
    rw [empGramian_def, hW, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [hG]
  exact Matrix.posSemidef_conjTranspose_mul_self (S * evalMatrix φ x)

end Matrices

/-! ### 2. Least-Squares Coefficients, Approximant, and Weights -/

section LeastSquaresSolution

variable {D : Type*}

/-- Weighted least-squares coefficient vector `c = (G^{(M)})⁻¹ V^* W u`. -/
def lsCoeffs {N M : ℕ} (φ : Fin N → D → ℂ) (τsq : D → ℝ) (x : Fin M → D) (u : D → ℂ) :
    Fin N → ℂ :=
  (empGramian φ τsq x)⁻¹ *ᵥ ((evalMatrix φ x)ᴴ *ᵥ (lsWeightMatrix τsq x *ᵥ fun m ↦ u (x m)))

lemma lsCoeffs_def {N M : ℕ} (φ : Fin N → D → ℂ) (τsq : D → ℝ) (x : Fin M → D) (u : D → ℂ) :
    lsCoeffs φ τsq x u =
      (empGramian φ τsq x)⁻¹ *ᵥ
        ((evalMatrix φ x)ᴴ *ᵥ (lsWeightMatrix τsq x *ᵥ fun m ↦ u (x m))) := by rfl

/-- Weighted least-squares approximant `u_V^{(M)} = ∑ c_n φ_n`. -/
def lsApprox {N M : ℕ} (φ : Fin N → D → ℂ) (τsq : D → ℝ) (x : Fin M → D) (u : D → ℂ) :
    D → ℂ :=
  ∑ n : Fin N, lsCoeffs φ τsq x u n • φ n

lemma lsApprox_def {N M : ℕ} (φ : Fin N → D → ℂ) (τsq : D → ℝ) (x : Fin M → D) (u : D → ℂ) :
    lsApprox φ τsq x u = ∑ n : Fin N, lsCoeffs φ τsq x u n • φ n := by rfl

lemma lsApprox_mem {N M : ℕ} (φ : Fin N → D → ℂ) (τsq : D → ℝ) (x : Fin M → D) (u : D → ℂ) :
    lsApprox φ τsq x u ∈ trialSubmodule φ := by
  rw [lsApprox_def]
  exact Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (basis_mem_trialSubmodule φ n)

/-- Least-squares quadrature weights `wᵀ = ℓᵀ (G^{(M)})⁻¹ V^* W`. -/
def lsWeights {N M : ℕ} (φ : Fin N → D → ℂ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
    (τsq : D → ℝ) (x : Fin M → D) : Fin M → ℂ :=
  momentVector φ Lfn ᵥ* ((empGramian φ τsq x)⁻¹ * (evalMatrix φ x)ᴴ * lsWeightMatrix τsq x)

lemma lsWeights_def {N M : ℕ} (φ : Fin N → D → ℂ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
    (τsq : D → ℝ) (x : Fin M → D) :
    lsWeights φ Lfn τsq x =
      momentVector φ Lfn ᵥ*
        ((empGramian φ τsq x)⁻¹ * (evalMatrix φ x)ᴴ * lsWeightMatrix τsq x) := by rfl

lemma lsWeights_eq_vecMul {N M : ℕ} (φ : Fin N → D → ℂ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
    (τsq : D → ℝ) (x : Fin M → D) :
    lsWeights φ Lfn τsq x =
      momentVector φ Lfn ᵥ*
        ((empGramian φ τsq x)⁻¹ * (evalMatrix φ x)ᴴ * lsWeightMatrix τsq x) := by rfl

lemma lsWeights_apply {N M : ℕ} (φ : Fin N → D → ℂ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
    (τsq : D → ℝ) (x : Fin M → D) (m : Fin M) :
    lsWeights φ Lfn τsq x m =
      ((((M : ℝ) * τsq (x m))⁻¹ : ℝ) : ℂ) *
        ((momentVector φ Lfn ᵥ* (empGramian φ τsq x)⁻¹) ⬝ᵥ (fun n ↦ star (φ n (x m)))) := by
  rw [lsWeights_def, Matrix.mul_assoc, ← Matrix.vecMul_vecMul]
  change ((momentVector φ Lfn ᵥ* (empGramian φ τsq x)⁻¹) ᵥ*
      ((evalMatrix φ x)ᴴ * lsWeightMatrix τsq x)) m = _
  rw [Matrix.vecMul_apply, dotProduct, dotProduct]
  have hterm : ∀ k : Fin N,
      (momentVector φ Lfn ᵥ* (empGramian φ τsq x)⁻¹) k *
        ((evalMatrix φ x)ᴴ * lsWeightMatrix τsq x).col m k =
      ((((M : ℝ) * τsq (x m))⁻¹ : ℝ) : ℂ) *
        ((momentVector φ Lfn ᵥ* (empGramian φ τsq x)⁻¹) k * star (φ k (x m))) := fun k ↦ by
    rw [Matrix.col_apply, lsWeightMatrix_def, Matrix.mul_diagonal, Matrix.conjTranspose_apply,
      evalMatrix_apply]
    ring
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.mul_sum]

theorem quadEval_lsWeights_eq {N M : ℕ} (φ : Fin N → D → ℂ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
    (τsq : D → ℝ) (x : Fin M → D) (u : D → ℂ) :
    quadEval x (lsWeights φ Lfn τsq x) u =
      Lfn ⟨lsApprox φ τsq x u, lsApprox_mem φ τsq x u⟩ := by
  have hL : Lfn ⟨lsApprox φ τsq x u, lsApprox_mem φ τsq x u⟩ =
      momentVector φ Lfn ⬝ᵥ lsCoeffs φ τsq x u := by
    have heq : (⟨lsApprox φ τsq x u, lsApprox_mem φ τsq x u⟩ : trialSubmodule φ) =
        ∑ n : Fin N, lsCoeffs φ τsq x u n • ⟨φ n, basis_mem_trialSubmodule φ n⟩ := by
      ext y
      simp only [lsApprox_def, Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
    rw [heq, map_sum, dotProduct]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_smul, smul_eq_mul, momentVector_def, mul_comm]
  rw [hL, lsCoeffs_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← lsWeights_def, quadEval_def, dotProduct]

private lemma evalMatrix_mulVec_eq {N M : ℕ} (φ : Fin N → D → ℂ) (x : Fin M → D) (c : Fin N → ℂ) :
    evalMatrix φ x *ᵥ c = fun m ↦ (∑ n : Fin N, c n • φ n) (x m) := by
  ext m
  simp only [Matrix.mulVec, dotProduct, evalMatrix_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mul_comm]

theorem lsCoeffs_of_basis_eq {N M : ℕ} {φ : Fin N → D → ℂ} {τsq : D → ℝ} {x : Fin M → D}
    (hG : IsUnit (empGramian φ τsq x)) (c : Fin N → ℂ) :
    lsCoeffs φ τsq x (∑ n : Fin N, c n • φ n) = c := by
  have hdet : IsUnit (empGramian φ τsq x).det := (Matrix.isUnit_iff_isUnit_det _).mp hG
  have hgram : (evalMatrix φ x)ᴴ *ᵥ (lsWeightMatrix τsq x *ᵥ (evalMatrix φ x *ᵥ c)) =
      empGramian φ τsq x *ᵥ c := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← empGramian_def]
  rw [lsCoeffs_def, ← evalMatrix_mulVec_eq, hgram, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

theorem lsApprox_eq_self {N M : ℕ} {φ : Fin N → D → ℂ} {τsq : D → ℝ} {x : Fin M → D}
    (hG : IsUnit (empGramian φ τsq x)) {v : D → ℂ} (hv : v ∈ trialSubmodule φ) :
    lsApprox φ τsq x v = v := by
  rw [trialSubmodule_def, Submodule.mem_span_range_iff_exists_fun] at hv
  obtain ⟨c, rfl⟩ := hv
  rw [lsApprox_def, lsCoeffs_of_basis_eq hG c]

theorem isExactOnV_lsWeights {N M : ℕ} {φ : Fin N → D → ℂ} (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
    {τsq : D → ℝ} {x : Fin M → D} (hG : IsUnit (empGramian φ τsq x)) :
    IsExactOnV φ Lfn x (lsWeights φ Lfn τsq x) := by
  rw [isExactOnV_def]
  intro v
  have hsub : (⟨lsApprox φ τsq x v.1, lsApprox_mem φ τsq x v.1⟩ : trialSubmodule φ) = v :=
    Subtype.ext (lsApprox_eq_self hG v.2)
  rw [quadEval_lsWeights_eq, hsub]

/-- Weighted least-squares minimization property of `lsApprox` on `trialSubmodule φ`. -/
theorem lsApprox_minimizer {N M : ℕ} {φ : Fin N → D → ℂ} {τsq : D → ℝ} {x : Fin M → D}
    (hG : IsUnit (empGramian φ τsq x)) (hτ : ∀ m, 0 ≤ τsq (x m)) (u : D → ℂ)
    {v : D → ℂ} (hv : v ∈ trialSubmodule φ) :
    (M : ℝ)⁻¹ * ∑ m : Fin M, ‖lsApprox φ τsq x u (x m) - u (x m)‖ ^ 2 / τsq (x m) ≤
      (M : ℝ)⁻¹ * ∑ m : Fin M, ‖v (x m) - u (x m)‖ ^ 2 / τsq (x m) := by
  have hdet : IsUnit (empGramian φ τsq x).det := (Matrix.isUnit_iff_isUnit_det _).mp hG
  have hdiff := (trialSubmodule φ).sub_mem hv (lsApprox_mem φ τsq x u)
  rw [trialSubmodule_def, Submodule.mem_span_range_iff_exists_fun] at hdiff
  obtain ⟨d, hd⟩ := hdiff
  let y : Fin M → ℂ := fun m ↦ lsApprox φ τsq x u (x m) - u (x m)
  let z : Fin M → ℂ := fun m ↦ v (x m) - lsApprox φ τsq x u (x m)
  have hz_eq : z = evalMatrix φ x *ᵥ d := by rw [evalMatrix_mulVec_eq, hd]; rfl
  have hy_eq : y = evalMatrix φ x *ᵥ lsCoeffs φ τsq x u - fun m ↦ u (x m) := by
    ext m
    change lsApprox φ τsq x u (x m) - u (x m) = _
    rw [lsApprox_def, evalMatrix_mulVec_eq]; rfl
  have horth_vec : (evalMatrix φ x)ᴴ *ᵥ (lsWeightMatrix τsq x *ᵥ y) = 0 := by
    have hnormal : empGramian φ τsq x *ᵥ lsCoeffs φ τsq x u =
        (evalMatrix φ x)ᴴ *ᵥ (lsWeightMatrix τsq x *ᵥ fun m ↦ u (x m)) := by
      rw [lsCoeffs_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    have hgram : (evalMatrix φ x)ᴴ *ᵥ (lsWeightMatrix τsq x *ᵥ
        (evalMatrix φ x *ᵥ lsCoeffs φ τsq x u)) = empGramian φ τsq x *ᵥ lsCoeffs φ τsq x u := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← empGramian_def]
    rw [hy_eq, Matrix.mulVec_sub, Matrix.mulVec_sub, hgram, hnormal, sub_self]
  have horth_sum : ∑ m : Fin M, ((((M : ℝ) * τsq (x m))⁻¹ : ℝ) : ℂ) * star (z m) * y m = 0 := by
    have hsum_eq : ∑ m : Fin M, ((((M : ℝ) * τsq (x m))⁻¹ : ℝ) : ℂ) * star (z m) * y m =
        ∑ n : Fin N, star (d n) * ((evalMatrix φ x)ᴴ *ᵥ (lsWeightMatrix τsq x *ᵥ y)) n := by
      have hzm : ∀ m, star (z m) = ∑ n : Fin N, star (d n) * star (φ n (x m)) := fun m ↦ by
        rw [hz_eq, Matrix.mulVec, dotProduct, star_sum]
        exact Finset.sum_congr rfl fun n _ ↦ by rw [evalMatrix_apply, star_mul, mul_comm]
      have hWy : ∀ m, (lsWeightMatrix τsq x *ᵥ y) m =
          ((((M : ℝ) * τsq (x m))⁻¹ : ℝ) : ℂ) * y m := fun m ↦ by
        rw [lsWeightMatrix_def, Matrix.mulVec_diagonal]
      calc
        ∑ m : Fin M, ((((M : ℝ) * τsq (x m))⁻¹ : ℝ) : ℂ) * star (z m) * y m
            = ∑ m : Fin M, ∑ n : Fin N, star (d n) *
                (star (φ n (x m)) * (((((M : ℝ) * τsq (x m))⁻¹ : ℝ) : ℂ) * y m)) :=
              Finset.sum_congr rfl fun m _ ↦ by
                rw [hzm m, mul_assoc, Finset.sum_mul, Finset.mul_sum]
                exact Finset.sum_congr rfl fun n _ ↦ by ring
        _ = ∑ n : Fin N, star (d n) *
              ∑ m : Fin M, (evalMatrix φ x)ᴴ n m * (lsWeightMatrix τsq x *ᵥ y) m := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun m _ ↦ by
              rw [Matrix.conjTranspose_apply, evalMatrix_apply, hWy m]
    rw [hsum_eq, horth_vec]
    simp
  have hre_sum : ∑ m : Fin M, ((M : ℝ) * τsq (x m))⁻¹ * (star (z m) * y m).re = 0 := by
    simpa [Complex.re_sum, mul_assoc] using congrArg Complex.re horth_sum
  have hdecomp : ∀ m : Fin M, ‖v (x m) - u (x m)‖ ^ 2 =
      ‖y m‖ ^ 2 + 2 * (star (z m) * y m).re + ‖z m‖ ^ 2 := fun m ↦ by
    rw [show v (x m) - u (x m) = y m + z m by simp only [y, z]; ring,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, mul_comm (y m) ((starRingEnd ℂ) (z m)), ← Complex.star_def]
    ring
  have hrew : ∀ w : D → ℂ, (M : ℝ)⁻¹ * ∑ m : Fin M, ‖w (x m) - u (x m)‖ ^ 2 / τsq (x m) =
      ∑ m : Fin M, ((M : ℝ) * τsq (x m))⁻¹ * ‖w (x m) - u (x m)‖ ^ 2 := fun w ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [div_eq_inv_mul, mul_inv]; ring
  rw [hrew (lsApprox φ τsq x u), hrew v]
  have hsplit : ∑ m : Fin M, ((M : ℝ) * τsq (x m))⁻¹ * ‖v (x m) - u (x m)‖ ^ 2 =
      (∑ m : Fin M, ((M : ℝ) * τsq (x m))⁻¹ * ‖y m‖ ^ 2) +
        2 * (∑ m : Fin M, ((M : ℝ) * τsq (x m))⁻¹ * (star (z m) * y m).re) +
        ∑ m : Fin M, ((M : ℝ) * τsq (x m))⁻¹ * ‖z m‖ ^ 2 := by
    simp_rw [hdecomp, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 2; exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hsplit, hre_sum, mul_zero, add_zero]
  have hz_nn : 0 ≤ ∑ m : Fin M, ((M : ℝ) * τsq (x m))⁻¹ * ‖z m‖ ^ 2 :=
    Finset.sum_nonneg fun m _ ↦
      mul_nonneg (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg M) (hτ m))) (sq_nonneg _)
  change (∑ m : Fin M, ((M : ℝ) * τsq (x m))⁻¹ * ‖y m‖ ^ 2) ≤ _
  linarith

end LeastSquaresSolution

/-! ### 3. Reality of Least-Squares Weights (`lemma:real-ls-weights`) -/

section RealWeights

variable {D : Type*} [MeasurableSpace D]

private lemma integral_conj_sum_sum {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) (a b : Fin N → ℂ) :
    ∫ y, star ((∑ j : Fin N, a j • φ j) y) * (∑ i : Fin N, b i • φ i) y ∂μ =
      ∑ j : Fin N, star (a j) * b j := by
  have hint : ∀ j i : Fin N,
      Integrable (fun y ↦ (star (a j) * b i) * (star (φ j y) * φ i y)) μ := fun j i ↦
    (trialSubmodule_integrable_conj_mul hφ (basis_mem_trialSubmodule φ j)
      (basis_mem_trialSubmodule φ i)).const_mul _
  have hfun : (fun y ↦ star ((∑ j : Fin N, a j • φ j) y) * (∑ i : Fin N, b i • φ i) y) =
      fun y ↦ ∑ j : Fin N, ∑ i : Fin N, (star (a j) * b i) * (star (φ j y) * φ i y) := by
    ext y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_sum, star_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hfun, integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun i _ ↦ hint j i]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum _ fun i _ ↦ hint j i]
  have hterm : ∀ i : Fin N,
      ∫ y, (star (a j) * b i) * (star (φ j y) * φ i y) ∂μ =
        if j = i then star (a j) * b j else 0 := fun i ↦ by
    rw [integral_const_mul, hφ.integral_conj_mul j i]; split_ifs with h <;> simp [h]
  simp_rw [hterm]; simp

/-- When `V` is conjugate-closed and `L` is real-preserving, the least-squares weights are real
whenever the empirical Gramian is invertible. -/
theorem real_lsWeights_of_isRealPreserving {μ : Measure D} {N M : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) {Lfn : trialSubmodule φ →ₗ[ℂ] ℂ}
    (hpres : IsRealPreserving φ Lfn) {τsq : D → ℝ} {x : Fin M → D}
    (hG : IsUnit (empGramian φ τsq x)) (m : Fin M) :
    (lsWeights φ Lfn τsq x m).im = 0 := by
  have hpres' := (isRealPreserving_def φ Lfn).mp hpres
  have hdet : IsUnit (empGramian φ τsq x).det := (Matrix.isUnit_iff_isUnit_det _).mp hG
  obtain ⟨ψ, _, _, _, hψ_orth, hspan, _⟩ := exists_real_orthonormal_basis hφ hpres'.1
  let ψc : Fin N → D → ℂ := fun k y ↦ (ψ k y : ℂ)
  have hψ_mem : ∀ k : Fin N, ψc k ∈ trialSubmodule φ := fun k ↦ by
    rw [← hspan]; exact basis_mem_trialSubmodule ψc k
  let A : Matrix (Fin N) (Fin N) ℂ := fun j k ↦ ∫ y, star (φ j y) * ψc k y ∂μ
  have hψ_exp : ∀ k : Fin N, ψc k = ∑ j : Fin N, A j k • φ j := fun k ↦
    eq_sum_integral_conj_mul_of_mem hφ (hψ_mem k)
  have hAhA : Aᴴ * A = 1 := by
    ext k l; rw [Matrix.mul_apply, Matrix.one_apply]
    have horth := hψ_orth.integral_conj_mul k l
    change ∫ y, star (ψc k y) * ψc l y ∂μ = if k = l then 1 else 0 at horth
    rw [hψ_exp k, hψ_exp l, integral_conj_sum_sum hφ (fun j ↦ A j k) (fun i ↦ A i l)] at horth
    simp only [A]; exact horth
  have hAAh : A * Aᴴ = 1 := mul_eq_one_comm.mp hAhA
  have hV : evalMatrix ψc x = evalMatrix φ x * A := by
    ext r k; rw [evalMatrix_apply, Matrix.mul_apply, hψ_exp k]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, evalMatrix_apply]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hGψ : empGramian ψc τsq x = Aᴴ * empGramian φ τsq x * A := by
    rw [empGramian_def, hV, Matrix.conjTranspose_mul, empGramian_def]; simp only [Matrix.mul_assoc]
  have hGψ_inv_right : empGramian ψc τsq x * (Aᴴ * (empGramian φ τsq x)⁻¹ * A) = 1 := by
    calc
      empGramian ψc τsq x * (Aᴴ * (empGramian φ τsq x)⁻¹ * A)
          = Aᴴ * empGramian φ τsq x * (A * Aᴴ) * (empGramian φ τsq x)⁻¹ * A := by
            rw [hGψ]; simp only [Matrix.mul_assoc]
      _ = Aᴴ * (empGramian φ τsq x * (empGramian φ τsq x)⁻¹) * A := by
            rw [hAAh, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one, hAhA]
  have hGψ_unit : IsUnit (empGramian ψc τsq x) :=
    ⟨⟨empGramian ψc τsq x, Aᴴ * (empGramian φ τsq x)⁻¹ * A, hGψ_inv_right,
      mul_eq_one_comm.mp hGψ_inv_right⟩, rfl⟩
  have hGψ_det : IsUnit (empGramian ψc τsq x).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hGψ_unit
  have hGψ_inv : (empGramian ψc τsq x)⁻¹ = Aᴴ * (empGramian φ τsq x)⁻¹ * A :=
    Matrix.inv_eq_right_inv hGψ_inv_right
  let Lfn' : trialSubmodule ψc →ₗ[ℂ] ℂ :=
    { toFun v := Lfn ⟨v.1, hspan ▸ v.2⟩
      map_add' u v := Lfn.map_add ⟨u.1, hspan ▸ u.2⟩ ⟨v.1, hspan ▸ v.2⟩
      map_smul' c v := Lfn.map_smul c ⟨v.1, hspan ▸ v.2⟩ }
  have hη : momentVector ψc Lfn' = momentVector φ Lfn ᵥ* A := by
    ext k; rw [momentVector_def, Matrix.vecMul_apply, dotProduct]
    change Lfn ⟨ψc k, hψ_mem k⟩ = _
    have hsum_sub : (⟨ψc k, hψ_mem k⟩ : trialSubmodule φ) =
        ∑ j : Fin N, A j k • ⟨φ j, basis_mem_trialSubmodule φ j⟩ := by
      ext y; simpa only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] using congrFun (hψ_exp k) y
    rw [hsum_sub, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_smul, smul_eq_mul, momentVector_def, Matrix.col_apply, mul_comm]
  have hw_eq : lsWeights ψc Lfn' τsq x = lsWeights φ Lfn τsq x := by
    rw [lsWeights_def, lsWeights_def, hη, hGψ_inv, hV, Matrix.conjTranspose_mul,
      Matrix.vecMul_vecMul]
    congr 1
    calc
      A * (Aᴴ * (empGramian φ τsq x)⁻¹ * A * (Aᴴ * (evalMatrix φ x)ᴴ) * lsWeightMatrix τsq x)
          = (A * Aᴴ) * (empGramian φ τsq x)⁻¹ * (A * Aᴴ) * (evalMatrix φ x)ᴴ *
              lsWeightMatrix τsq x := by simp only [Matrix.mul_assoc]
      _ = (empGramian φ τsq x)⁻¹ * (evalMatrix φ x)ᴴ * lsWeightMatrix τsq x := by
            rw [hAAh, Matrix.one_mul, Matrix.mul_one]
  let VR : Matrix (Fin M) (Fin N) ℝ := Matrix.of fun r k ↦ ψ k (x r)
  let WR : Matrix (Fin M) (Fin M) ℝ := Matrix.diagonal fun r ↦ ((M : ℝ) * τsq (x r))⁻¹
  let GR : Matrix (Fin N) (Fin N) ℝ := VRᵀ * WR * VR
  have hVh_real : (evalMatrix ψc x)ᴴ = VRᵀ.map Complex.ofReal := by ext k r; simp [VR, ψc]
  have hW_real : lsWeightMatrix τsq x = WR.map Complex.ofReal := by
    ext r s; rw [lsWeightMatrix_apply, Matrix.map_apply]; simp only [WR, Matrix.diagonal_apply]
    split_ifs <;> simp
  have hG_real : empGramian ψc τsq x = GR.map Complex.ofReal := by
    have hV_real : evalMatrix ψc x = VR.map Complex.ofReal := by ext r k; simp [VR, ψc]
    rw [empGramian_def, hVh_real, hW_real, hV_real]
    change (VRᵀ.map Complex.ofRealHom) * (WR.map Complex.ofRealHom) * (VR.map Complex.ofRealHom) =
      GR.map Complex.ofRealHom
    rw [← Matrix.map_mul, ← Matrix.map_mul]
  have hGR_det : GR.det ≠ 0 := fun h0 ↦ hGψ_det.ne_zero (by
    rw [hG_real]; change (Complex.ofRealHom.mapMatrix GR).det = 0
    rw [← RingHom.map_det, h0, map_zero])
  have hGinv_real : (empGramian ψc τsq x)⁻¹ = GR⁻¹.map Complex.ofReal := by
    refine Matrix.inv_eq_right_inv ?_; rw [hG_real]
    change (GR.map Complex.ofRealHom) * (GR⁻¹.map Complex.ofRealHom) = 1
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv GR (Ne.isUnit hGR_det),
      Matrix.map_one _ (map_zero Complex.ofRealHom) (map_one Complex.ofRealHom)]
  let ηR : Fin N → ℝ := fun k ↦ (momentVector ψc Lfn' k).re
  have hη_real : momentVector ψc Lfn' = fun k ↦ (ηR k : ℂ) := by
    ext k
    have hk_rp : ψc k ∈ realPartSubmodule (trialSubmodule φ) :=
      (mem_realPartSubmodule_iff _).mpr ⟨hψ_mem k, fun y ↦ by simp [ψc]⟩
    have him : (momentVector ψc Lfn' k).im = 0 := by
      rw [momentVector_def]; exact hpres'.2 ⟨ψc k, hk_rp⟩
    exact Complex.ext rfl (by simp [him])
  let wR : Fin M → ℝ := ηR ᵥ* (GR⁻¹ * VRᵀ * WR)
  have hw_real : lsWeights ψc Lfn' τsq x = fun r ↦ (wR r : ℂ) := by
    rw [lsWeights_def, hη_real, hGinv_real, hVh_real, hW_real]
    change (fun k ↦ (ηR k : ℂ)) ᵥ*
      ((GR⁻¹.map Complex.ofRealHom) * (VRᵀ.map Complex.ofRealHom) *
        (WR.map Complex.ofRealHom)) = fun r ↦ (wR r : ℂ)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    ext r; simp only [wR, Matrix.vecMul_apply, dotProduct, Matrix.col_apply, Matrix.map_apply,
      Complex.ofRealHom_eq_coe, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [← hw_eq, hw_real]
  exact Complex.ofReal_im (wR m)

end RealWeights

/-! ### 4. Idealized Reference Quadrature Rule (`eq:reference-weight-rule`) -/

section ReferenceRule

variable {D : Type*} [MeasurableSpace D]

/-- Idealized reference quadrature rule
`Q_M^{ref}(u) = (1 / M) ∑_{m=1}^M ω_{L, ρ}(x_m) u(x_m)`. -/
def refQuadEval {N M : ℕ} (φ : Fin N → D → ℂ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
    (τsq : D → ℝ) (x : Fin M → D) (u : D → ℂ) : ℂ :=
  quadEval x (fun m ↦ (M : ℂ)⁻¹ * refWeight φ Lfn τsq (x m)) u

omit [MeasurableSpace D] in
lemma refQuadEval_def {N M : ℕ} (φ : Fin N → D → ℂ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
    (τsq : D → ℝ) (x : Fin M → D) (u : D → ℂ) :
    refQuadEval φ Lfn τsq x u =
      quadEval x (fun m ↦ (M : ℂ)⁻¹ * refWeight φ Lfn τsq (x m)) u := by rfl

private lemma integral_pi_avg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ : Measure D} [IsProbabilityMeasure ρ] {M : ℕ} (hM : 0 < M)
    {f : D → E} (hf : Integrable f ρ) :
    ∫ x : Fin M → D, (M : ℝ)⁻¹ • ∑ m : Fin M, f (x m) ∂(Measure.pi fun _ : Fin M ↦ ρ) =
      ∫ y, f y ∂ρ := by
  let π : Measure (Fin M → D) := Measure.pi fun _ : Fin M ↦ ρ
  have hint : ∀ m : Fin M, Integrable (fun x : Fin M → D ↦ f (x m)) π := fun m ↦
    ((measurePreserving_eval (fun _ : Fin M ↦ ρ) m).integrable_comp hf.1).2 hf
  have hev : ∀ m : Fin M, ∫ x : Fin M → D, f (x m) ∂π = ∫ y, f y ∂ρ := fun m ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin M ↦ ρ) m
    rw [← hmp.map_eq, integral_map (measurable_pi_apply m).aemeasurable
      (by rw [hmp.map_eq]; exact hf.1)]
  rw [integral_smul, integral_finsetSum _ fun m _ ↦ hint m]
  simp_rw [hev, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ M]
  rw [← smul_assoc, smul_eq_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hM.ne'), one_smul]

private lemma integrable_refWeight_mul {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) {τsq : D → ℝ}
    (hτ : IsSamplingDensity μ φ τsq) (v : trialSubmodule φ) :
    Integrable (fun y ↦ refWeight φ Lfn τsq y * v.1 y) (samplingMeasure μ τsq) ∧
      ∫ y, refWeight φ Lfn τsq y * v.1 y ∂samplingMeasure μ τsq = Lfn v := by
  have hae : (fun y ↦ τsq y • (refWeight φ Lfn τsq y * v.1 y)) =ᵐ[μ]
      fun y ↦ star (rieszRep φ Lfn y) * v.1 y := by
    filter_upwards [hτ.ae_coverage] with y hy
    by_cases h0 : τsq y = 0
    · have hk0 : christoffel φ y = 0 := hy h0
      have hL0 : rieszRep φ Lfn y = 0 := by
        have hle := norm_rieszRep_eval_le hφ Lfn y
        rw [hk0, Real.sqrt_zero, mul_zero] at hle
        exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
      simp [h0, hL0]
    · rw [Complex.real_smul, refWeight_def]
      field_simp [Complex.ofReal_ne_zero.mpr h0]
  have hint_μ : Integrable (fun y ↦ star (rieszRep φ Lfn y) * v.1 y) μ :=
    trialSubmodule_integrable_conj_mul hφ (rieszRep_mem φ Lfn) v.2
  have hint_ρ : Integrable (fun y ↦ refWeight φ Lfn τsq y * v.1 y) (samplingMeasure μ τsq) := by
    rw [integrable_samplingMeasure_iff hτ]; exact hint_μ.congr hae.symm
  refine ⟨hint_ρ, ?_⟩
  rw [integral_samplingMeasure hτ, integral_congr_ae hae, rieszRep_pairing hφ Lfn v]

/-- Unbiasedness of the reference quadrature rule on `trialSubmodule φ`. -/
theorem integral_refQuadEval_pi {μ : Measure D} {N M : ℕ} (hM : 0 < M)
    {φ : Fin N → D → ℂ} (hφ : IsL2Orthonormal μ φ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
    {τsq : D → ℝ} (hτ : IsSamplingDensity μ φ τsq) (v : trialSubmodule φ) :
    ∫ x, refQuadEval φ Lfn τsq x v.1 ∂(Measure.pi fun _ : Fin M ↦ samplingMeasure μ τsq) =
      Lfn v := by
  have : IsProbabilityMeasure (samplingMeasure μ τsq) := isProbabilityMeasure_samplingMeasure hτ
  obtain ⟨hint_ρ, hint_eq⟩ := integrable_refWeight_mul hφ Lfn hτ v
  have hfun : (fun x : Fin M → D ↦ refQuadEval φ Lfn τsq x v.1) = fun x ↦
      (M : ℝ)⁻¹ • ∑ m : Fin M, refWeight φ Lfn τsq (x m) * v.1 (x m) := by
    ext x
    rw [refQuadEval_def, quadEval_def, Complex.real_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by simp [mul_assoc]
  rw [hfun, integral_pi_avg hM hint_ρ, hint_eq]

theorem quadCondNum_refQuadEval_le {N M : ℕ} (φ : Fin N → D → ℂ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
    (τsq : D → ℝ) {W : D → ℝ} (hW : ∀ y, 0 < W y) (x : Fin M → D) :
    quadCondNum W x (fun m ↦ (M : ℂ)⁻¹ * refWeight φ Lfn τsq (x m)) ≤
      (M : ℝ)⁻¹ * ∑ m : Fin M, refWeightMag φ Lfn τsq W (x m) := by
  refine (quadCondNum_le_sum_div hW x _).trans_eq ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [norm_mul, norm_inv, Complex.norm_natCast, refWeightMag_def, mul_div_assoc]

/-- Exact weighted condition number of the reference rule even with repeated nodes. -/
theorem quadCondNum_refQuadEval_eq [MeasurableSingletonClass D] {N M : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (τsq : D → ℝ) {W : D → ℝ} (hW : ∀ y, 0 < W y)
    (x : Fin M → D) :
    quadCondNum W x (fun m ↦ (M : ℂ)⁻¹ * refWeight φ Lfn τsq (x m)) =
      (M : ℝ)⁻¹ * ∑ m : Fin M, refWeightMag φ Lfn τsq W (x m) := by
  refine le_antisymm (quadCondNum_refQuadEval_le φ Lfn τsq hW x) ?_
  classical
  let w : Fin M → ℂ := fun m ↦ (M : ℂ)⁻¹ * refWeight φ Lfn τsq (x m)
  let c : D → ℂ := fun y ↦
    (if refWeight φ Lfn τsq y = 0 then 0
      else star (refWeight φ Lfn τsq y) / (‖refWeight φ Lfn τsq y‖ : ℂ)) / (W y : ℂ)
  let u : D → ℂ := fun y ↦ ∑ z ∈ Finset.image x Finset.univ, if y = z then c z else 0
  have hu_meas : Measurable u := Finset.measurable_sum _ fun z _ ↦
    Measurable.ite (measurableSet_singleton z) measurable_const measurable_const
  have hu_eval : ∀ y : D, u y = if y ∈ Finset.image x Finset.univ then c y else 0 := fun y ↦
    Finset.sum_ite_eq (Finset.image x Finset.univ) y c
  have hu_val : ∀ m : Fin M, u (x m) = c (x m) := fun m ↦ by
    have hm : x m ∈ Finset.image x Finset.univ := Finset.mem_image_of_mem x (Finset.mem_univ m)
    rw [hu_eval (x m)]; split_ifs; rfl
  have hu_bound : ∀ y : D, W y * ‖u y‖ ≤ 1 := fun y ↦ by
    rw [hu_eval y]; split_ifs with hy
    · by_cases hω : refWeight φ Lfn τsq y = 0
      · simp [c, hω]
      · have hpos : 0 < ‖refWeight φ Lfn τsq y‖ := norm_pos_iff.mpr hω
        have hphase : ‖star (refWeight φ Lfn τsq y) / (‖refWeight φ Lfn τsq y‖ : ℂ)‖ = 1 := by
          rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg hpos.le,
            div_self hpos.ne']
        simp only [c, hω, ↓reduceIte, norm_div, hphase, Complex.norm_real,
          Real.norm_of_nonneg (hW y).le, one_div, mul_inv_cancel₀ (hW y).ne', le_refl]
    · simp
  have hu_mem : WeightedSupMem W u :=
    (weightedSupMem_def W u).mpr ⟨hu_meas, ⟨1, by rintro _ ⟨y, rfl⟩; exact hu_bound y⟩⟩
  have hu_norm : weightedSupNorm W u ≤ 1 := by
    rw [weightedSupNorm_def]
    by_cases hE : IsEmpty D
    · simp [Set.range_eq_empty]
    · obtain ⟨y₀⟩ := not_isEmpty_iff.mp hE
      exact csSup_le ⟨_, ⟨y₀, rfl⟩⟩ (by rintro _ ⟨y, rfl⟩; exact hu_bound y)
  have heval : quadEval x w u = (((M : ℝ)⁻¹ * ∑ m : Fin M, refWeightMag φ Lfn τsq W (x m) : ℝ) :
      ℂ) := by
    rw [quadEval_def, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [hu_val m]
    by_cases hω : refWeight φ Lfn τsq (x m) = 0
    · simp [w, c, hω, refWeightMag_def]
    · have hpos : 0 < ‖refWeight φ Lfn τsq (x m)‖ := norm_pos_iff.mpr hω
      simp only [w, c, hω, ↓reduceIte, refWeightMag_def, Complex.ofReal_inv,
        Complex.ofReal_natCast, Complex.ofReal_div]
      rw [show (M : ℂ)⁻¹ * refWeight φ Lfn τsq (x m) *
          (star (refWeight φ Lfn τsq (x m)) / (‖refWeight φ Lfn τsq (x m)‖ : ℂ) / (W (x m) : ℂ)) =
          (M : ℂ)⁻¹ * ((refWeight φ Lfn τsq (x m) * star (refWeight φ Lfn τsq (x m))) /
            ((‖refWeight φ Lfn τsq (x m)‖ : ℂ) * (W (x m) : ℂ))) by ring,
        Complex.star_def, Complex.mul_conj']
      field_simp [hpos.ne', (hW (x m)).ne']
  have hnorm_eval : ‖quadEval x w u‖ = (M : ℝ)⁻¹ * ∑ m : Fin M, refWeightMag φ Lfn τsq W (x m) := by
    rw [heval, Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))
        (Finset.sum_nonneg fun m _ ↦ refWeightMag_nonneg φ Lfn (fun y ↦ (hW y).le) (x m)))]
  have hbd : BddAbove { r : ℝ | ∃ v : D → ℂ,
      WeightedSupMem W v ∧ weightedSupNorm W v ≤ 1 ∧ r = ‖quadEval x w v‖ } := by
    refine ⟨∑ m : Fin M, ‖w m‖ / W (x m), ?_⟩
    rintro _ ⟨v, hv, hv1, rfl⟩
    calc
      ‖quadEval x w v‖ ≤ ∑ m : Fin M, ‖w m‖ * ‖v (x m)‖ := by
          simpa only [quadEval_def, norm_mul] using
            norm_sum_le Finset.univ (fun m : Fin M ↦ w m * v (x m))
      _ ≤ ∑ m : Fin M, ‖w m‖ / W (x m) := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          rw [← mul_one_div]
          exact mul_le_mul_of_nonneg_left ((norm_le_weightedSupNorm_div hW hv (x m)).trans
            (div_le_div_of_nonneg_right hv1 (hW (x m)).le)) (norm_nonneg _)
  rw [quadCondNum_def]; exact hnorm_eval ▸ le_csSup hbd ⟨u, hu_mem, hu_norm, rfl⟩

theorem quadCondNum_refQuadEval_eq_of_injective [MeasurableSingletonClass D] {N M : ℕ}
    (φ : Fin N → D → ℂ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (τsq : D → ℝ) {W : D → ℝ}
    (hW : ∀ y, 0 < W y) {x : Fin M → D} (_hx : Function.Injective x) :
    quadCondNum W x (fun m ↦ (M : ℂ)⁻¹ * refWeight φ Lfn τsq (x m)) =
      (M : ℝ)⁻¹ * ∑ m : Fin M, refWeightMag φ Lfn τsq W (x m) :=
  quadCondNum_refQuadEval_eq φ Lfn τsq hW x

theorem integral_mean_refWeightMag_pi {μ : Measure D} {N M : ℕ} (hM : 0 < M)
    {φ : Fin N → D → ℂ} (hφ : IsL2Orthonormal μ φ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
    {τsq W : D → ℝ} (hτ : IsSamplingDensity μ φ τsq)
    (hint : Integrable (fun y ↦ ‖rieszRep φ Lfn y‖ / W y) μ) :
    ∫ x, (M : ℝ)⁻¹ * ∑ m : Fin M, refWeightMag φ Lfn τsq W (x m)
        ∂(Measure.pi fun _ : Fin M ↦ samplingMeasure μ τsq) =
      ∫ y, ‖rieszRep φ Lfn y‖ / W y ∂μ := by
  have : IsProbabilityMeasure (samplingMeasure μ τsq) := isProbabilityMeasure_samplingMeasure hτ
  have hint_ρ : Integrable (refWeightMag φ Lfn τsq W) (samplingMeasure μ τsq) :=
    (integrable_refWeightMag_iff hφ Lfn hτ).mpr hint
  simpa only [smul_eq_mul, integral_refWeightMag hφ Lfn hτ] using integral_pi_avg hM hint_ρ

end ReferenceRule

/-! ### 5. Empirical Gramian and Weight Asymptotics (`eq:G-asymptotic`, `lemma:wm-asymptotic`) -/

section Asymptotics

variable {D : Type*} [MeasurableSpace D]

private lemma integrable_empGramian_entry {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) {τsq : D → ℝ} (hτ : IsSamplingDensity μ φ τsq) (j k : Fin N) :
    Integrable (fun y ↦ (τsq y : ℂ)⁻¹ * (star (φ j y) * φ k y)) (samplingMeasure μ τsq) ∧
      ∫ y, (τsq y : ℂ)⁻¹ * (star (φ j y) * φ k y) ∂samplingMeasure μ τsq =
        if j = k then 1 else 0 := by
  have hae : (fun y ↦ τsq y • ((τsq y : ℂ)⁻¹ * (star (φ j y) * φ k y))) =ᵐ[μ]
      fun y ↦ star (φ j y) * φ k y := by
    filter_upwards [hτ.ae_coverage] with y hy
    by_cases h0 : τsq y = 0
    · have hk0 : christoffel φ y = 0 := hy h0
      have hsq : ‖φ j y‖ ^ 2 = 0 := by
        have hle : ‖φ j y‖ ^ 2 ≤ 0 := by
          rw [← hk0, christoffel_def]
          exact Finset.single_le_sum (f := fun i : Fin N ↦ ‖φ i y‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
        exact le_antisymm hle (sq_nonneg _)
      simp [h0, norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)]
    · rw [Complex.real_smul, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h0), one_mul]
  have hint_μ : Integrable (fun y ↦ star (φ j y) * φ k y) μ :=
    trialSubmodule_integrable_conj_mul hφ (basis_mem_trialSubmodule φ j)
      (basis_mem_trialSubmodule φ k)
  have hint_ρ : Integrable (fun y ↦ (τsq y : ℂ)⁻¹ * (star (φ j y) * φ k y))
      (samplingMeasure μ τsq) := by
    rw [integrable_samplingMeasure_iff hτ]; exact hint_μ.congr hae.symm
  refine ⟨hint_ρ, ?_⟩
  rw [integral_samplingMeasure hτ, integral_congr_ae hae, hφ.integral_conj_mul j k]

omit [MeasurableSpace D] in
private lemma empGramian_entry_eq_smul {N M : ℕ} (φ : Fin N → D → ℂ) (τsq : D → ℝ)
    (x : Fin M → D) (j k : Fin N) :
    empGramian φ τsq x j k =
      (M : ℝ)⁻¹ • ∑ m : Fin M, (τsq (x m) : ℂ)⁻¹ * (star (φ j (x m)) * φ k (x m)) := by
  rw [empGramian_apply, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by
    simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_natCast, mul_inv, mul_assoc]

/-- Unbiasedness `E_ρ[G^{(M)}] = I` of the empirical Gramian (`0 < M`). -/
theorem integral_empGramian_pi {μ : Measure D} {N M : ℕ} (hM : 0 < M)
    {φ : Fin N → D → ℂ} (hφ : IsL2Orthonormal μ φ) {τsq : D → ℝ}
    (hτ : IsSamplingDensity μ φ τsq) (j k : Fin N) :
    ∫ x, empGramian φ τsq x j k ∂(Measure.pi fun _ : Fin M ↦ samplingMeasure μ τsq) =
      if j = k then 1 else 0 := by
  have : IsProbabilityMeasure (samplingMeasure μ τsq) := isProbabilityMeasure_samplingMeasure hτ
  obtain ⟨hint_ρ, hint_eq⟩ := integrable_empGramian_entry hφ hτ j k
  simp_rw [empGramian_entry_eq_smul]
  rw [integral_pi_avg hM hint_ρ, hint_eq]

/-- Almost-sure convergence `G^{(M)} → I` along i.i.d. samples from `samplingMeasure μ τsq`. -/
theorem empGramian_tendsto_one_ae {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) {τsq : D → ℝ} (hτ : IsSamplingDensity μ φ τsq) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ samplingMeasure μ τsq),
      Tendsto (fun M : ℕ ↦ empGramian φ τsq (fun m : Fin M ↦ ω m.1)) atTop (𝓝 1) := by
  let ρ : Measure D := samplingMeasure μ τsq
  have : IsProbabilityMeasure ρ := isProbabilityMeasure_samplingMeasure hτ
  have hentry : ∀ p : Fin N × Fin N, ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ρ),
      Tendsto (fun M : ℕ ↦ empGramian φ τsq (fun m : Fin M ↦ ω m.1) p.1 p.2)
        atTop (𝓝 ((1 : Matrix (Fin N) (Fin N) ℂ) p.1 p.2)) := by
    intro ⟨j, k⟩
    obtain ⟨hint_ρ, hint_eq⟩ := integrable_empGramian_entry hφ hτ j k
    filter_upwards [TauCeti.Probability.strong_law_ae_infinitePi ρ hint_ρ] with ω hω
    have heq : (fun M : ℕ ↦ empGramian φ τsq (fun m : Fin M ↦ ω m.1) j k) = fun M : ℕ ↦
        (M : ℝ)⁻¹ • ∑ i ∈ Finset.range M,
          (τsq (ω i) : ℂ)⁻¹ * (star (φ j (ω i)) * φ k (ω i)) := by
      ext M; rw [empGramian_entry_eq_smul, ← Fin.sum_univ_eq_sum_range]
    rw [heq, Matrix.one_apply, ← hint_eq]
    exact hω
  filter_upwards [ae_all_iff.mpr hentry] with ω hω
  exact tendsto_pi_nhds.mpr fun j ↦ tendsto_pi_nhds.mpr fun k ↦ hω (j, k)

/-- Almost-sure asymptotic limit `M w_m^{(M)} → ω_{L, ρ}(x_m)` for fixed sample index `m`. -/
theorem lsWeights_tendsto_refWeight_ae {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) {τsq : D → ℝ}
    (hτ : IsSamplingDensity μ φ τsq) (m : ℕ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ samplingMeasure μ τsq),
      0 < τsq (ω m) ∧
        (∀ᶠ M : ℕ in atTop, IsUnit (empGramian φ τsq (fun k : Fin M ↦ ω k.1))) ∧
        Tendsto (fun M : ℕ ↦
          if h : m < M then
            (M : ℂ) * lsWeights φ Lfn τsq (fun k : Fin M ↦ ω k.1) ⟨m, h⟩
          else 0) atTop (𝓝 (refWeight φ Lfn τsq (ω m))) := by
  let ρ : Measure D := samplingMeasure μ τsq
  have : IsProbabilityMeasure ρ := isProbabilityMeasure_samplingMeasure hτ
  have hm_pos : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ρ), 0 < τsq (ω m) :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ρ) m).quasiMeasurePreserving.ae
      (ae_samplingMeasure_density_pos hτ)
  filter_upwards [hm_pos, empGramian_tendsto_one_ae hφ hτ] with ω hτm hG_tend
  have hdet_tend : Tendsto (fun M : ℕ ↦
      (empGramian φ τsq (fun k : Fin M ↦ ω k.1)).det) atTop (𝓝 (1 : ℂ)) := by
    rw [← (Matrix.det_one : ((1 : Matrix (Fin N) (Fin N) ℂ).det) = 1)]
    exact ((continuous_id.matrix_det).continuousAt.tendsto).comp hG_tend
  have hunit : ∀ᶠ M : ℕ in atTop, IsUnit (empGramian φ τsq (fun k : Fin M ↦ ω k.1)) := by
    filter_upwards [hdet_tend.eventually (isOpen_ne.mem_nhds one_ne_zero)] with M hM
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hM)
  have hinv_tend : Tendsto (fun M : ℕ ↦
      (empGramian φ τsq (fun k : Fin M ↦ ω k.1))⁻¹) atTop (𝓝 1) := by
    have hinv_at1 : ContinuousAt (fun A : Matrix (Fin N) (Fin N) ℂ ↦ A⁻¹) 1 :=
      continuousAt_id.matrix_inv (by simp : (id (1 : Matrix (Fin N) (Fin N) ℂ)).det ≠ 0)
    rw [← (inv_one : ((1 : Matrix (Fin N) (Fin N) ℂ)⁻¹) = 1)]
    exact hinv_at1.tendsto.comp hG_tend
  let Φ : Matrix (Fin N) (Fin N) ℂ → ℂ := fun A ↦
    (τsq (ω m) : ℂ)⁻¹ * ((momentVector φ Lfn ᵥ* A) ⬝ᵥ (fun n ↦ star (φ n (ω m))))
  have hΦ_cont : Continuous Φ := by
    have hΦ_eq : Φ = fun A : Matrix (Fin N) (Fin N) ℂ ↦
        (τsq (ω m) : ℂ)⁻¹ * ∑ k : Fin N,
          (∑ j : Fin N, momentVector φ Lfn j * A j k) * star (φ k (ω m)) := by
      ext A; simp [Φ, dotProduct, Matrix.vecMul_apply]
    rw [hΦ_eq]
    refine continuous_const.mul (continuous_finsetSum _ fun k _ ↦
      Continuous.mul ?_ continuous_const)
    exact continuous_finsetSum _ fun j _ ↦
      continuous_const.mul ((continuous_id (X := Matrix (Fin N) (Fin N) ℂ)).matrix_elem j k)
  have hΦ1 : Φ 1 = refWeight φ Lfn τsq (ω m) := by
    simp only [Φ, Matrix.vecMul_one, dotProduct, refWeight_def, rieszRep_eval, star_sum,
      star_mul, star_star, div_eq_inv_mul]
    congr 1; exact Finset.sum_congr rfl fun n _ ↦ mul_comm _ _
  refine ⟨hτm, hunit, (hΦ1 ▸ hΦ_cont.continuousAt.tendsto.comp hinv_tend).congr' ?_⟩
  filter_upwards [eventually_gt_atTop m] with M hM
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_of_le_of_lt (Nat.zero_le m) hM).ne'
  split_ifs with h_lt
  · rw [lsWeights_apply]
    have hcoef : (M : ℂ) * ((((M : ℝ) * τsq (ω m))⁻¹ : ℝ) : ℂ) = (τsq (ω m) : ℂ)⁻¹ := by
      rw [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_natCast, mul_inv,
        ← mul_assoc, mul_inv_cancel₀ hM_ne, one_mul]
    dsimp only [Φ, Function.comp_apply]; rw [← mul_assoc, hcoef]
  · exact absurd hM h_lt

end Asymptotics

end Papers.arxiv_2609_09506

end
