module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nickson Golooba, Woldegebriel Assefa
   Woldegerima, "Resolving gradient pathology in physics-informed epidemiological models",
   arXiv:2603.23799 (v1), https://arxiv.org/abs/2603.23799v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_23799.CGGS
public import Papers.arxiv_2603_23799.SEIR

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# End-to-End SEIR PINN Instantiation, Pareto Deadlock, and Errata Witnesses

This module connects the SEIR compartmental PINN formulation (`Papers.arxiv_2603_23799.SEIR`)
with the gradient-conflict and CGGS convergence theorems (`GradientConflict` and `CGGS`) on an
explicit two-layer `Real.tanh`-activated `NeuralNetwork.ANN` over `EuclideanSpace ℝ (Fin 2)` with
benchmark epidemiological parameters `paperSEIRParams` (`N = 1000`, `β = 1`, `σ = 0.2`, `γ = 0.14`):

- **Concrete nonlinear SEIR PINN network family**: `seirHiddenTanhANN` (`dims = [1, 1, 4]`),
  its closed-form trajectory `annTrajectory_seirHiddenTanhANN`, and its time derivative at `t = 0`.
- **Exact data and physics loss evaluations**: `seirBenchDataLoss` (`seirInfectedDataLoss` on a
  two-point clinical grid) and `seirBenchODELoss` (`seirODELoss paperSEIRParams` at `t = 0`), with
  explicit Hilbert-space gradients `seirBenchDataGrad` and `seirBenchODEGrad` and global
  `4`-smoothness (`hasLipschitzGrad_seirBenchDataLoss`).
- **End-to-end CGGS convergence and Pareto deadlock on the SEIR PINN**:
  `exists_seir_pinn_cggs_convergence` (establishing `cggs_convergence` for `seirBenchDataLoss`
  under `paperSEIRParams`), `exists_seir_pinn_pareto_deadlock` (realizing
  `pareto_deadlock_fixed_weight` and `cggs_antiParallel_vs_pcgrad` on the SEIR PINN parameter
  space), and `exists_seir_pinn_bounded_weight_counterexample` (a compiling counterexample on
  the SEIR PINN landscape showing `cggsInstWeight = 0` when `g_data = 0`, refuting strict
  positivity `0 < λ(t)` in Lemma `\ref{lem:bounded}` while satisfying `cggsInstWeight_bounds`
  and `cggsInstWeight_pos_iff`).
- **Regularized cosine similarity sharpness**: `exists_regCosineSim_descent_sharpness`, showing
  that when `‖g_data‖ * ‖g_phy‖ < ε`, the `(1 - cggsMaxPenalty κ)` bound can fail while the
  unconditional `1 / 2` bound (`cggsRegCoreDir_inner_ge_half`) holds.

## Main declarations

- `seirHiddenTanhANN`, `annTrajectory_seirHiddenTanhANN`,
  `hasDerivAt_annTrajectory_seirHiddenTanhANN_zero`
- `seirBenchObsT`, `seirBenchObsI`, `seirBenchDataLoss`, `seirBenchDataLoss_eq`,
  `seirBenchDataGrad`, `hasLipschitzGrad_seirBenchDataLoss`
- `seirBenchODELoss`, `seirBenchODELoss_eq`, `seirBenchODEGrad`
- `exists_seir_pinn_cggs_convergence`, `exists_seir_pinn_pareto_deadlock`,
  `exists_seir_pinn_bounded_weight_counterexample`, `exists_regCosineSim_descent_sharpness`

## Source correspondence

Anchored to `Final_work.tex` (`arXiv:2603.23799v1`), Sections 2, 3.2, 4.2,
and Section 5 (`paperSEIRParams`).

## Formalization Notes

- `exists_seir_pinn_bounded_weight_counterexample` provides a concrete compiling counterexample on
  the SEIR PINN objective (`paperSEIRParams`) to the strict lower bound `0 < λ(t)` asserted in
  Lemma `\ref{lem:bounded}` (`arXiv:2603.23799v1`), demonstrating `λ(t) = 0` at a critical point of
  `seirInfectedDataLoss` where `g_data = 0` and `g_phy ≠ 0`.
- `exists_regCosineSim_descent_sharpness` confirms the necessity of `ε ≤ ‖g_data‖ * ‖g_phy‖` for
  the `(1 - M_κ)` bound on `cggsRegCoreDir` in Lemma `\ref{lem:descent}`.
-/

namespace Papers.arxiv_2603_23799

@[expose] public section

open scoped InnerProductSpace

/-! ### Two-layer `Real.tanh` SEIR neural network parameterization -/

section SEIRNetwork

/-- Two-layer `Real.tanh`-activated neural network (`dims = [1, 1, 4]`) parameterized by
`θ ∈ EuclideanSpace ℝ (Fin 2)`, predicting `I(t) = θ 0 * Real.tanh t + θ 1` and `0` on the
remaining compartments. -/
noncomputable def seirHiddenTanhANN (θ : EuclideanSpace ℝ (Fin 2)) : NeuralNetwork.ANN :=
  ⟨1, 4, NeuralNetwork.ANNChain.cons
    ⟨Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ℝ), 0⟩
    (NeuralNetwork.ANNChain.single
      ⟨Matrix.of fun (i : Fin 4) (_ : Fin 1) ↦ if i = 2 then θ 0 else 0,
       fun (i : Fin 4) ↦ if i = 2 then θ 1 else 0⟩)⟩

/-- Input dimension of `seirHiddenTanhANN θ` is `1`. -/
@[simp]
theorem inDim_seirHiddenTanhANN (θ : EuclideanSpace ℝ (Fin 2)) :
    (seirHiddenTanhANN θ).inDim = 1 :=
  rfl

/-- Output dimension of `seirHiddenTanhANN θ` is `4`. -/
@[simp]
theorem outDim_seirHiddenTanhANN (θ : EuclideanSpace ℝ (Fin 2)) :
    (seirHiddenTanhANN θ).outDim = 4 :=
  rfl

/-- Closed-form coordinate evaluation of `annTrajectory (seirHiddenTanhANN θ) Real.tanh`. -/
theorem annTrajectory_seirHiddenTanhANN (θ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    annTrajectory (seirHiddenTanhANN θ) Real.tanh rfl rfl t =
      WithLp.toLp 2 ![0, 0, θ 0 * Real.tanh t + θ 1, 0] := by
  rw [annTrajectory_def (seirHiddenTanhANN θ) Real.tanh rfl rfl t]
  refine congrArg (WithLp.toLp 2) ?_
  ext i
  fin_cases i <;>
    simp [seirHiddenTanhANN, Matrix.mulVec, dotProduct, mul_comm]

/-- Derivative of `annTrajectory (seirHiddenTanhANN θ) Real.tanh` at `t = 0`:
`u'(0) = (0, 0, θ 0, 0)`. -/
theorem hasDerivAt_annTrajectory_seirHiddenTanhANN_zero (θ : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (annTrajectory (seirHiddenTanhANN θ) Real.tanh rfl rfl)
      (WithLp.toLp 2 ![0, 0, θ 0, 0]) 0 := by
  let e₂ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 0, 1, 0]
  have hfun : annTrajectory (seirHiddenTanhANN θ) Real.tanh rfl rfl =
      fun t : ℝ ↦ (θ 0 * Real.tanh t + θ 1) • e₂ := by
    funext t
    rw [annTrajectory_seirHiddenTanhANN]
    refine PiLp.ext fun i ↦ ?_
    fin_cases i <;> simp [e₂]
  have hderiv_vec : θ 0 • e₂ = WithLp.toLp 2 ![0, 0, θ 0, 0] := by
    refine PiLp.ext fun i ↦ ?_
    fin_cases i <;> simp [e₂]
  rw [hfun, ← hderiv_vec]
  have htanh : HasDerivAt Real.tanh 1 0 := by
    have hdiv : HasDerivAt (Real.sinh / Real.cosh) 1 0 := by
      simpa using (Real.hasDerivAt_sinh 0).div (Real.hasDerivAt_cosh 0) (by simp)
    have heq : (Real.sinh / Real.cosh : ℝ → ℝ) = Real.tanh := by
      funext x
      exact (Real.tanh_eq_sinh_div_cosh x).symm
    rwa [heq] at hdiv
  have hcoord2 : HasDerivAt (fun t : ℝ ↦ θ 0 * Real.tanh t + θ 1) (θ 0) 0 := by
    simpa using (htanh.const_mul (θ 0)).add_const (θ 1)
  exact hcoord2.smul_const e₂

end SEIRNetwork

/-! ### Benchmark SEIR data and physics losses on `seirHiddenTanhANN` -/

section SEIRBenchLosses

/-- Two-point clinical observation timestamps `[0, 1]`. -/
def seirBenchObsT : Fin 2 → ℝ :=
  ![0, 1]

/-- Two-point infected-compartment clinical observations `[2, 1 - 0.14 * Real.tanh 1]`. -/
noncomputable def seirBenchObsI : Fin 2 → ℝ :=
  ![2, 1 - 0.14 * Real.tanh 1]

/-- Mean-squared infected-compartment data loss of `seirHiddenTanhANN θ` on
`(seirBenchObsT, seirBenchObsI)`. -/
noncomputable def seirBenchDataLoss (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  seirInfectedDataLoss seirBenchObsT seirBenchObsI
    (annTrajectory (seirHiddenTanhANN θ) Real.tanh rfl rfl)

/-- Closed-form quadratic expansion of `seirBenchDataLoss θ`. -/
theorem seirBenchDataLoss_eq (θ : EuclideanSpace ℝ (Fin 2)) :
    seirBenchDataLoss θ =
      ((θ 1 - 2) ^ 2 + (θ 0 * Real.tanh 1 + θ 1 - (1 - 0.14 * Real.tanh 1)) ^ 2) / 2 := by
  rw [seirBenchDataLoss, seirInfectedDataLoss_def, NeuralNetwork.dataLoss_def,
    Fin.sum_univ_two]
  simp only [Fintype.card_fin, Nat.cast_ofNat, seirBenchObsT, seirBenchObsI,
    Matrix.cons_val_zero, Matrix.cons_val_one, annTrajectory_seirHiddenTanhANN,
    Real.tanh_zero, mul_zero, zero_add, Real.norm_eq_abs, sq_abs]
  change ((θ 1 - 2) ^ 2 + (θ 0 * Real.tanh 1 + θ 1 - (1 - 0.14 * Real.tanh 1)) ^ 2) / 2 = _
  rfl

/-- Explicit Hilbert-space gradient of `seirBenchDataLoss` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def seirBenchDataGrad (θ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![(θ 0 * Real.tanh 1 + θ 1 - (1 - 0.14 * Real.tanh 1)) * Real.tanh 1,
      (θ 1 - 2) + (θ 0 * Real.tanh 1 + θ 1 - (1 - 0.14 * Real.tanh 1))]

/-- Helper bounding `|Real.tanh 1| ≤ 1`. -/
private lemma abs_tanh_one_le_one : |Real.tanh 1| ≤ 1 := by
  rw [abs_le]
  exact ⟨(Real.neg_one_lt_tanh 1).le, (Real.tanh_lt_one 1).le⟩

/-- `seirBenchDataLoss` has Fréchet derivative `innerSL ℝ (seirBenchDataGrad θ)` everywhere. -/
theorem hasGradientAt_seirBenchDataLoss (θ : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt seirBenchDataLoss (seirBenchDataGrad θ) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hf0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) p0 θ := p0.hasFDerivAt
  have hf1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) p1 θ := p1.hasFDerivAt
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 - 2) p1 θ :=
    hf1.sub_const 2
  have h2 : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        x 0 * Real.tanh 1 + x 1 - (1 - 0.14 * Real.tanh 1))
      (Real.tanh 1 • p0 + p1) θ := by
    have h0mul : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 * Real.tanh 1)
        (Real.tanh 1 • p0) θ := by
      simpa [mul_comm] using hf0.const_mul (Real.tanh 1)
    exact (h0mul.add hf1).sub_const (1 - 0.14 * Real.tanh 1)
  have hsq1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 1 - 2) ^ 2)
      ((2 * (θ 1 - 2)) • p1) θ := by
    simpa [pow_one] using h1.pow 2
  have hsq2 : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (x 0 * Real.tanh 1 + x 1 - (1 - 0.14 * Real.tanh 1)) ^ 2)
      ((2 * (θ 0 * Real.tanh 1 + θ 1 - (1 - 0.14 * Real.tanh 1))) •
        (Real.tanh 1 • p0 + p1)) θ := by
    simpa [pow_one] using h2.pow 2
  have htot : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ((x 1 - 2) ^ 2 +
          (x 0 * Real.tanh 1 + x 1 - (1 - 0.14 * Real.tanh 1)) ^ 2) / 2)
      ((2 : ℝ)⁻¹ • (((2 * (θ 1 - 2)) • p1) +
        ((2 * (θ 0 * Real.tanh 1 + θ 1 - (1 - 0.14 * Real.tanh 1))) •
          (Real.tanh 1 • p0 + p1)))) θ := by
    simpa [div_eq_inv_mul] using (hsq1.add hsq2).const_mul (2 : ℝ)⁻¹
  have hfun : seirBenchDataLoss = fun x : EuclideanSpace ℝ (Fin 2) ↦
      ((x 1 - 2) ^ 2 +
        (x 0 * Real.tanh 1 + x 1 - (1 - 0.14 * Real.tanh 1)) ^ 2) / 2 := by
    ext x
    exact seirBenchDataLoss_eq x
  rw [hfun]
  convert htot using 1
  ext v
  rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, smul_apply, add_apply, smul_eq_mul, p0, p1]
  change v 0 * ((θ 0 * Real.tanh 1 + θ 1 - (1 - 0.14 * Real.tanh 1)) * Real.tanh 1) +
      v 1 * ((θ 1 - 2) + (θ 0 * Real.tanh 1 + θ 1 - (1 - 0.14 * Real.tanh 1))) =
    (2 : ℝ)⁻¹ * (2 * (θ 1 - 2) * v 1 +
      2 * (θ 0 * Real.tanh 1 + θ 1 - (1 - 0.14 * Real.tanh 1)) * (Real.tanh 1 * v 0 + v 1))
  ring

/-- `seirBenchDataLoss` is globally `4`-smooth (`TauCeti.HasLipschitzGrad 4`). -/
theorem hasLipschitzGrad_seirBenchDataLoss :
    TauCeti.HasLipschitzGrad 4 seirBenchDataLoss seirBenchDataGrad := by
  refine ⟨by norm_num, fun θ ↦ (hasGradientAt_seirBenchDataLoss θ).hasFDerivAt, fun x y ↦ ?_⟩
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _)), mul_pow,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, seirBenchDataGrad, Matrix.cons_val_zero, Matrix.cons_val_one]
  set d0 : ℝ := x 0 - y 0
  set d1 : ℝ := x 1 - y 1
  set s : ℝ := Real.tanh 1
  have hs_sq : s ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_tanh_one_le_one, abs_nonneg s]
  have hdiff0 :
      (x 0 * s + x 1 - (1 - 0.14 * s)) * s - (y 0 * s + y 1 - (1 - 0.14 * s)) * s =
        (d0 * s + d1) * s := by
    dsimp [d0, d1]; ring
  have hdiff1 :
      (x 1 - 2 + (x 0 * s + x 1 - (1 - 0.14 * s))) -
        (y 1 - 2 + (y 0 * s + y 1 - (1 - 0.14 * s))) =
        2 * d1 + d0 * s := by
    dsimp [d0, d1]; ring
  change ((x 0 * s + x 1 - (1 - 0.14 * s)) * s - (y 0 * s + y 1 - (1 - 0.14 * s)) * s) ^ 2 +
      ((x 1 - 2 + (x 0 * s + x 1 - (1 - 0.14 * s))) -
        (y 1 - 2 + (y 0 * s + y 1 - (1 - 0.14 * s)))) ^ 2 ≤
      4 ^ 2 * (d0 ^ 2 + d1 ^ 2)
  rw [hdiff0, hdiff1]
  have hsq_a : ((d0 * s + d1) * s) ^ 2 ≤ 2 * d0 ^ 2 + 2 * d1 ^ 2 := by
    have h1 : (d0 * s + d1) ^ 2 ≤ 2 * (d0 * s) ^ 2 + 2 * d1 ^ 2 := by
      nlinarith [sq_nonneg (d0 * s - d1)]
    have h2 : (d0 * s) ^ 2 ≤ d0 ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg d0) hs_sq
    have h3 : ((d0 * s + d1) * s) ^ 2 ≤ (d0 * s + d1) ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) hs_sq
    linarith
  have hsq_b : (2 * d1 + d0 * s) ^ 2 ≤ 8 * d1 ^ 2 + 2 * d0 ^ 2 := by
    have h1 : (2 * d1 + d0 * s) ^ 2 ≤ 2 * (2 * d1) ^ 2 + 2 * (d0 * s) ^ 2 := by
      nlinarith [sq_nonneg (2 * d1 - d0 * s)]
    have h2 : (d0 * s) ^ 2 ≤ d0 ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg d0) hs_sq
    linarith
  have h16 : (4 : ℝ) ^ 2 = 16 := by norm_num
  rw [h16]
  linarith [sq_nonneg d0, sq_nonneg d1]

/-- Mean-squared SEIR ODE collocation loss of `seirHiddenTanhANN θ` under `paperSEIRParams`
at `t = 0`. -/
noncomputable def seirBenchODELoss (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  seirODELoss paperSEIRParams (fun _ : Fin 1 ↦ (0 : ℝ))
    (annTrajectory (seirHiddenTanhANN θ) Real.tanh rfl rfl)

/-- Closed-form quadratic expansion of `seirBenchODELoss θ` under `paperSEIRParams`. -/
theorem seirBenchODELoss_eq (θ : EuclideanSpace ℝ (Fin 2)) :
    seirBenchODELoss θ = (θ 0 + 0.14 * θ 1) ^ 2 + (0.14 * θ 1) ^ 2 := by
  rw [seirBenchODELoss, seirODELoss_eq_sum]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Fintype.card_fin,
    Nat.cast_one, div_one, Fin.sum_univ_four]
  have hd := hasDerivAt_annTrajectory_seirHiddenTanhANN_zero θ
  have hdiff : DifferentiableAt ℝ (annTrajectory (seirHiddenTanhANN θ) Real.tanh rfl rfl) 0 :=
    hd.differentiableAt
  rw [seirDiffOp_apply_zero _ hdiff, seirDiffOp_apply_one _ hdiff,
    seirDiffOp_apply_two _ hdiff, seirDiffOp_apply_three _ hdiff]
  have hd_coord : ∀ i : Fin 4,
      deriv (fun s : ℝ ↦ annTrajectory (seirHiddenTanhANN θ) Real.tanh rfl rfl s i) 0 =
        (![0, 0, θ 0, 0] : Fin 4 → ℝ) i := by
    intro i
    have hi : HasDerivAt (fun s : ℝ ↦ annTrajectory (seirHiddenTanhANN θ) Real.tanh rfl rfl s i)
        ((![0, 0, θ 0, 0] : Fin 4 → ℝ) i) 0 := by
      change HasDerivAt (EuclideanSpace.proj i ∘
        annTrajectory (seirHiddenTanhANN θ) Real.tanh rfl rfl)
        (EuclideanSpace.proj i (WithLp.toLp 2 (![0, 0, θ 0, 0] : Fin 4 → ℝ))) 0
      exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt 0 hd
    exact hi.deriv
  rw [hd_coord 0, hd_coord 1, hd_coord 2, hd_coord 3]
  simp only [annTrajectory_seirHiddenTanhANN,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    paperSEIRParams_N, paperSEIRParams_β, paperSEIRParams_σ, paperSEIRParams_γ,
    Real.tanh_zero]
  change (0 + 1 * 0 * (θ 0 * 0 + θ 1) / 1000) ^ 2 +
      (0 - 1 * 0 * (θ 0 * 0 + θ 1) / 1000 + 0.2 * 0) ^ 2 +
      (θ 0 - 0.2 * 0 + 0.14 * (θ 0 * 0 + θ 1)) ^ 2 +
      (0 - 0.14 * (θ 0 * 0 + θ 1)) ^ 2 = _
  ring

/-- Explicit Hilbert-space gradient of `seirBenchODELoss` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def seirBenchODEGrad (θ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![2 * (θ 0 + 0.14 * θ 1),
      2 * 0.14 * (θ 0 + 0.14 * θ 1) + 2 * 0.14 * (0.14 * θ 1)]

end SEIRBenchLosses

/-! ### End-to-end SEIR PINN convergence, deadlock, and errata witnesses -/

section EndToEndWitnesses

/-- **End-to-end SEIR PINN convergence witness (`thm:main` on `paperSEIRParams`)**:
For the two-layer `Real.tanh` network `seirHiddenTanhANN` with benchmark epidemiological parameters
`paperSEIRParams`, data loss `seirBenchDataLoss` (`L = 4`, `lStar = 0`), physics gradient
`seirBenchODEGrad`, gate sharpness `κ = 5`, regularization `ε = 1`, step size `η = 1 / 20`, and
initial parameters `θ0 = (0, 0)`, every horizon `0 < T` satisfies the `O(1/T)` CGGS stationarity
bound of Theorem `\ref{thm:main}`. -/
theorem exists_seir_pinn_cggs_convergence :
    ∃ (θ0 : EuclideanSpace ℝ (Fin 2)) (L lStar η κ ε : ℝ),
      TauCeti.HasLipschitzGrad L seirBenchDataLoss seirBenchDataGrad ∧
      (∀ θ, lStar ≤ seirBenchDataLoss θ) ∧
      0 < L ∧ 0 < η ∧ 0 ≤ ε ∧ η ≤ (1 - cggsMaxPenalty κ) / (4 * L) ∧
      ∀ T : ℕ, (hT : 0 < T) →
        (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
            (fun t ↦ ‖seirBenchDataGrad
              (cggsCoreTraj seirBenchDataGrad seirBenchODEGrad η κ ε θ0 t)‖ ^ 2) ≤
          2 * (seirBenchDataLoss θ0 - lStar) / ((1 - cggsMaxPenalty κ) * η * T) := by
  have hLow : ∀ θ, (0 : ℝ) ≤ seirBenchDataLoss θ := fun θ ↦
    seirInfectedDataLoss_nonneg seirBenchObsT seirBenchObsI _
  have hstep : (1 / 20 : ℝ) ≤ (1 - cggsMaxPenalty 5) / (4 * 4) := by
    have hM : cggsMaxPenalty 5 < 3 / 50 := cggsMaxPenalty_five_lt
    linarith
  refine ⟨0, 4, 0, 1 / 20, 5, 1,
    hasLipschitzGrad_seirBenchDataLoss, hLow, by norm_num, by norm_num, zero_le_one, hstep, ?_⟩
  intro T hT
  exact cggs_convergence hasLipschitzGrad_seirBenchDataLoss hLow (by norm_num) zero_le_one
    (by norm_num) hstep 0 hT

/-- **SEIR PINN Pareto deadlock and CGGS escape witness (`prop:deadlock`)**:
On the `seirHiddenTanhANN` SEIR PINN parameter space (`paperSEIRParams`), at `θ = (-0.14, 1)` the
gradients are `seirBenchDataGrad θ = (0, -1)` and `seirBenchODEGrad θ = (0, 0.0392)`, so
`seirBenchDataGrad θ = (-(1 / 0.0392)) • seirBenchODEGrad θ`, causing magnitude-balanced updates
and PCGrad to stall at zero (`g_data + (‖g_data‖ / ‖g_phy‖) • g_phy = 0`,
`pcgradDir g_data g_phy = 0`) while `cggsCoreDir g_data g_phy 5 1` remains nonzero and achieves
positive descent. -/
theorem exists_seir_pinn_pareto_deadlock :
    ∃ (θ : EuclideanSpace ℝ (Fin 2)) (c : ℝ),
      0 < c ∧
      seirBenchODEGrad θ ≠ 0 ∧
      seirBenchDataGrad θ = (-c) • seirBenchODEGrad θ ∧
      IsCompleteConflict (seirBenchDataGrad θ) (seirBenchODEGrad θ) ∧
      seirBenchDataGrad θ +
        (‖seirBenchDataGrad θ‖ / ‖seirBenchODEGrad θ‖) • seirBenchODEGrad θ = 0 ∧
      pcgradDir (seirBenchDataGrad θ) (seirBenchODEGrad θ) = 0 ∧
      cggsCoreDir (seirBenchDataGrad θ) (seirBenchODEGrad θ) 5 1 ≠ 0 := by
  let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(0.14 : ℝ), 1]
  let c : ℝ := 1 / 0.0392
  have hc_pos : 0 < c := by dsimp [c]; norm_num
  have hdata_eq : seirBenchDataGrad θ = WithLp.toLp 2 ![0, -(1 : ℝ)] := by
    refine PiLp.ext fun k ↦ ?_
    fin_cases k
    · change (-(0.14 : ℝ) * Real.tanh 1 + 1 - (1 - 0.14 * Real.tanh 1)) * Real.tanh 1 = 0
      ring
    · change (1 - 2) + (-(0.14 : ℝ) * Real.tanh 1 + 1 - (1 - 0.14 * Real.tanh 1)) = -1
      ring
  have hphy_eq : seirBenchODEGrad θ = WithLp.toLp 2 ![0, (0.0392 : ℝ)] := by
    refine PiLp.ext fun k ↦ ?_
    fin_cases k
    · change 2 * (-(0.14 : ℝ) + 0.14 * 1) = 0
      norm_num
    · change 2 * 0.14 * (-(0.14 : ℝ) + 0.14 * 1) + 2 * 0.14 * (0.14 * 1) = 0.0392
      norm_num
  have hphy_ne : seirBenchODEGrad θ ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (hphy_eq.symm.trans h0)
    change (0.0392 : ℝ) = 0 at h1
    norm_num at h1
  have hanti : seirBenchDataGrad θ = (-c) • seirBenchODEGrad θ := by
    rw [hdata_eq, hphy_eq]
    refine PiLp.ext fun k ↦ ?_
    fin_cases k
    · change (0 : ℝ) = -c * 0
      ring
    · change -(1 : ℝ) = -c * 0.0392
      dsimp [c]
      norm_num
  obtain ⟨_, _, hdead, hcos, _, _, _⟩ :=
    pareto_deadlock_fixed_weight (seirBenchDataGrad θ) (seirBenchODEGrad θ) hphy_ne hc_pos hanti
  obtain ⟨hpcgrad, hcggs_ne, _⟩ :=
    cggs_antiParallel_vs_pcgrad hphy_ne hc_pos hanti zero_le_one
  exact ⟨θ, c, hc_pos, hphy_ne, hanti, isCompleteConflict_iff.mpr hcos, hdead, hpcgrad, hcggs_ne⟩

/-- **Compiling source discrepancy counterexample for Lemma `\ref{lem:bounded}`
(`arXiv:2603.23799v1`)**:
On the `seirHiddenTanhANN` SEIR PINN objective (`paperSEIRParams`) at the global data minimizer
`θ* = (-(1 + 0.14 * Real.tanh 1) / Real.tanh 1, 2)`, both gradients are bounded (`‖g_data‖ ≤ G`,
`‖g_phy‖ ≤ G` with `G = 10`), `g_phy ≠ 0`, and `ε = 1 > 0`, yet `g_data = 0` forces
`cggsInstWeight g_data g_phy 5 1 = 0`, refuting strict positivity `0 < λ(t)` while confirming
`0 ≤ λ(t) < G / ε` and `0 < λ(t) ↔ g_data ≠ 0`. -/
theorem exists_seir_pinn_bounded_weight_counterexample :
    ∃ (θ : EuclideanSpace ℝ (Fin 2)) (G ε : ℝ),
      0 < G ∧ 0 < ε ∧
      ‖seirBenchDataGrad θ‖ ≤ G ∧
      ‖seirBenchODEGrad θ‖ ≤ G ∧
      seirBenchODEGrad θ ≠ 0 ∧
      cggsInstWeight (seirBenchDataGrad θ) (seirBenchODEGrad θ) 5 ε = 0 ∧
      ¬ (0 < cggsInstWeight (seirBenchDataGrad θ) (seirBenchODEGrad θ) 5 ε) := by
  let s : ℝ := Real.tanh 1
  have hs_pos : 0 < s := by
    dsimp [s]
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr zero_lt_one) (Real.cosh_pos 1)
  have hs_gt_half : (1 / 2 : ℝ) < s := by
    dsimp [s]
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hexp_neg : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
    have hexp1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    rw [hexp_neg]
    have hden_pos : 0 < (Real.exp 1 + (Real.exp 1)⁻¹) / 2 := by positivity
    rw [div_lt_div_iff₀ (by norm_num) hden_pos]
    have hinv_lt : (Real.exp 1)⁻¹ < 1 / 2 := by
      rw [inv_lt_comm₀ hexp_pos (by norm_num)]
      linarith
    linarith
  let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(1 + 0.14 * s) / s, 2]
  have hdata0 : seirBenchDataGrad θ = 0 := by
    refine PiLp.ext fun k ↦ ?_
    fin_cases k
    · change ((-(1 + 0.14 * s) / s) * s + 2 - (1 - 0.14 * s)) * s = 0
      field_simp [hs_pos.ne']
      ring
    · change (2 - 2) + ((-(1 + 0.14 * s) / s) * s + 2 - (1 - 0.14 * s)) = 0
      field_simp [hs_pos.ne']
      ring
  have hphy_coord0 : seirBenchODEGrad θ 0 = 2 * (-(1 + 0.14 * s) / s + 0.28) := by
    change 2 * (-(1 + 0.14 * s) / s + 0.14 * 2) = _
    ring
  have hphy_coord1 : seirBenchODEGrad θ 1 = 0.28 * (-(1 + 0.14 * s) / s + 0.28) + 0.0784 := by
    change 2 * 0.14 * (-(1 + 0.14 * s) / s + 0.14 * 2) + 2 * 0.14 * (0.14 * 2) = _
    ring
  have hquot_bounds : -(3 : ℝ) < -(1 + 0.14 * s) / s ∧ -(1 + 0.14 * s) / s < -(1 : ℝ) := by
    have hs_lt : s < 1 := Real.tanh_lt_one 1
    constructor
    · rw [lt_div_iff₀ hs_pos]
      linarith
    · rw [div_lt_iff₀ hs_pos]
      linarith
  have hphy_ne : seirBenchODEGrad θ ≠ 0 := by
    intro h0
    have h0' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    rw [hphy_coord0] at h0'
    change 2 * (-(1 + 0.14 * s) / s + 0.28) = 0 at h0'
    linarith [hquot_bounds.2]
  have hphy_norm : ‖seirBenchODEGrad θ‖ ≤ 10 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, hphy_coord0, hphy_coord1]
    nlinarith [hquot_bounds.1, hquot_bounds.2]
  refine ⟨θ, 10, 1, by norm_num, zero_lt_one, ?_, hphy_norm, hphy_ne, ?_, ?_⟩
  · simp [hdata0]
  · simp [hdata0]
  · simp [hdata0]

/-- **Sharpness witness for `regCosineSim` cutoff in Lemma `\ref{lem:descent}`**:
When `‖g_data‖ * ‖g_phy‖ < ε` (here `g_data = (-1/2, 0)`, `g_phy = (1/2, 0)`, `ε = 1`, `κ = 5`),
`regCosineSim g_data g_phy ε = -1/4` rather than `-1`, so
`⟪cggsRegCoreDir g_data g_phy 5 1, g_data⟫_ℝ` is strictly less than
`(1 - cggsMaxPenalty 5) * ‖g_data‖ ^ 2`, while remaining at least `(1 / 2) * ‖g_data‖ ^ 2` by
`cggsRegCoreDir_inner_ge_half`. -/
theorem exists_regCosineSim_descent_sharpness :
    ∃ (g_data g_phy : EuclideanSpace ℝ (Fin 2)) (κ ε : ℝ),
      0 < ε ∧ 0 ≤ κ ∧
      ‖g_data‖ * ‖g_phy‖ < ε ∧
      ⟪cggsRegCoreDir g_data g_phy κ ε, g_data⟫_ℝ <
        (1 - cggsMaxPenalty κ) * ‖g_data‖ ^ 2 ∧
      (1 / 2 : ℝ) * ‖g_data‖ ^ 2 ≤ ⟪cggsRegCoreDir g_data g_phy κ ε, g_data⟫_ℝ := by
  let g_data : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(1 / 2 : ℝ), 0]
  let g_phy : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), 0]
  have hnorm_d : ‖g_data‖ = 1 / 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    simp only [g_data, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hnorm_p : ‖g_phy‖ = 1 / 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    simp only [g_phy, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hinner_dp : ⟪g_data, g_phy⟫_ℝ = -(1 / 4 : ℝ) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two, g_data, g_phy, Matrix.cons_val_zero, Matrix.cons_val_one]
    change (1 / 2 : ℝ) * -(1 / 2 : ℝ) + 0 * 0 = -(1 / 4 : ℝ)
    norm_num
  have hreg_cos : regCosineSim g_data g_phy 1 = -(1 / 4 : ℝ) := by
    rw [regCosineSim_def, hinner_dp, hnorm_d, hnorm_p]
    norm_num
  have hsig_gt : (1 / 5 : ℝ) < Real.sigmoid (5 * regCosineSim g_data g_phy 1) := by
    rw [hreg_cos, Real.sigmoid_def]
    have hexp_lt : Real.exp (-(5 * -(1 / 4 : ℝ))) < 4 := by
      have harg : -(5 * -(1 / 4 : ℝ)) = 5 / 4 := by ring
      rw [harg]
      have hpow_lt : Real.exp (5 / 4 : ℝ) ^ 4 < 4 ^ 4 := by
        rw [← Real.exp_nat_mul]
        have h5 : ((4 : ℕ) : ℝ) * (5 / 4) = 5 := by norm_num
        rw [h5]
        have hexp1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
        have hexp5 : Real.exp 5 = (Real.exp 1) ^ 5 := by
          rw [← Real.exp_nat_mul 1 5]; norm_num
        rw [hexp5]
        calc (Real.exp 1) ^ 5 < (2.7182818286 : ℝ) ^ 5 :=
              pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)
          _ < 4 ^ 4 := by norm_num
      exact lt_of_pow_lt_pow_left₀ 4 (by norm_num) hpow_lt
    have hden_pos : 0 < 1 + Real.exp (-(5 * -(1 / 4 : ℝ))) := by positivity
    rw [← one_div, div_lt_div_iff₀ (by norm_num) hden_pos]
    linarith
  have hwt_gt : (1 / 15 : ℝ) < cggsRegInstWeight g_data g_phy 5 1 := by
    rw [cggsRegInstWeight_def, hnorm_d, hnorm_p]
    have hrat : (1 / 2 : ℝ) / ((1 / 2 : ℝ) + 1) = 1 / 3 := by norm_num
    rw [hrat]
    linarith
  have hinner_val :
      ⟪cggsRegCoreDir g_data g_phy 5 1, g_data⟫_ℝ =
        1 / 4 - cggsRegInstWeight g_data g_phy 5 1 * (1 / 4) := by
    rw [cggsRegCoreDir_def, inner_add_left, real_inner_self_eq_norm_sq, hnorm_d,
      real_inner_smul_left, real_inner_comm, hinner_dp]
    ring
  have hM5 : cggsMaxPenalty 5 < 3 / 50 := cggsMaxPenalty_five_lt
  refine ⟨g_data, g_phy, 5, 1, zero_lt_one, by norm_num, ?_, ?_,
    cggsRegCoreDir_inner_ge_half zero_le_one (by norm_num) g_data g_phy⟩
  · rw [hnorm_d, hnorm_p]; norm_num
  · rw [hinner_val, hnorm_d]
    linarith

end EndToEndWitnesses

end

end Papers.arxiv_2603_23799
