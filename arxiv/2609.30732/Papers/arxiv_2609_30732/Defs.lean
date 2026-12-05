module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoxuan Wang, Yuchen Fang, Sen Na,
   "TR-SSQP: A Trust-Region Method for Constrained Stochastic Optimization under Heavy-Tailed
   Noise", arXiv:2609.30732, https://arxiv.org/abs/2609.30732. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.NullSpaceProjection
public import PaperLib.Optimization.TrustRegion.CauchyReduction
public import PaperLib.Probability.StochasticApproximation.StepSize
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Probability.Independence.Conditional

/-!
# TR-SSQP Definitions, Step Decomposition, Algorithm 1, and Assumptions

Core definitions, KKT residuals, normal–tangential trust-region subproblem, Polyak-momentum
TR-SSQP trajectory (Algorithm 1), polynomial hyperparameter schedules, and Assumptions 1–2 for
*TR-SSQP: A Trust-Region Method for Constrained Stochastic Optimization under Heavy-Tailed Noise*
(`arXiv:2609.30732`).

## Main declarations

* **Jacobian bridge & null-space orthonormal basis**:
  `Papers.arxiv_2609_30732.matrixOfCLM`, `Papers.arxiv_2609_30732.jacobianMatrix`,
  `Papers.arxiv_2609_30732.IsNullSpaceBasis`.
* **Lagrangian multipliers, KKT residuals, and $\ell_2$-penalized Lyapunov model**:
  `Papers.arxiv_2609_30732.lagrangianMultiplier`, `Papers.arxiv_2609_30732.optResidual`,
  `Papers.arxiv_2609_30732.kktVector`, `Papers.arxiv_2609_30732.lyapunovFun`,
  `Papers.arxiv_2609_30732.localModel`, `Papers.arxiv_2609_30732.localModelReduction`.
* **Normal–tangential trust-region step & fractional Cauchy decrease**:
  `Papers.arxiv_2609_30732.minNormNormalDir`, `Papers.arxiv_2609_30732.relaxationFactor`,
  `Papers.arxiv_2609_30732.normalStep`, `Papers.arxiv_2609_30732.tangentialRadius`,
  `Papers.arxiv_2609_30732.tangentialSubQuad`, `Papers.arxiv_2609_30732.tangentialCauchyPoint`,
  `Papers.arxiv_2609_30732.IsFractionalCauchyDecrease`.
* **Schedules, Algorithm 1 trajectory, and Assumptions 1–2**:
  `Papers.arxiv_2609_30732.scheduleRadius`, `Papers.arxiv_2609_30732.scheduleMomentum`,
  `Papers.arxiv_2609_30732.scheduleBatch`, `Papers.arxiv_2609_30732.TrSsqpSchedule`,
  `Papers.arxiv_2609_30732.IsScheduleExponents`,
  `Papers.arxiv_2609_30732.EqualityConstrainedStochOpt`,
  `Papers.arxiv_2609_30732.TrSsqpTrajectory`,
  `Papers.arxiv_2609_30732.IsRegularity`, `Papers.arxiv_2609_30732.IsHeavyTailedOracle`.

## Source correspondence

* Section 1 (`\label{Intro_StoProb}`, Notation): Euclidean primal/constraint spaces,
  `jacobianMatrix`, `kerProjector`, `IsNullSpaceBasis`.
* Section 2 (`\label{equ:kkt}`, `\label{eq:Sto_normal_step}`–`\label{equ:reduction}`): KKT
  residuals, relaxed normal–tangential
  subproblem, fractional Cauchy decrease, and Polyak-momentum TR-SSQP trajectory.
* Section 3:
  regularity bounds, heavy-tailed oracle assumptions, $\ell_2$ Lyapunov function, and schedules.
-/

public section

open Filter Finset Matrix MeasureTheory Optimization ProbabilityTheory Set
open scoped BigOperators Gradient InnerProductSpace Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2609_30732

/-! ### 1. Jacobian Matrix Bridge and Orthonormal Null-Space Basis Predicate -/

section JacobianAndNullSpace

/-- Matrix representation of a continuous linear map
`T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)` in the standard bases. -/
noncomputable def matrixOfCLM {d m : ℕ}
    (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) : Matrix (Fin m) (Fin d) ℝ :=
  Matrix.of fun i j ↦ (T (EuclideanSpace.single j (1 : ℝ))).ofLp i

/-- Definitional expansion of `Papers.arxiv_2609_30732.matrixOfCLM`. -/
theorem matrixOfCLM_def {d m : ℕ}
    (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    matrixOfCLM T = Matrix.of fun i j ↦ (T (EuclideanSpace.single j (1 : ℝ))).ofLp i := by rfl

@[simp, grind =]
theorem matrixOfCLM_apply {d m : ℕ}
    (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) (i : Fin m) (j : Fin d) :
    matrixOfCLM T i j = (T (EuclideanSpace.single j (1 : ℝ))).ofLp i := by rfl

private lemma euclideanSpace_eq_sum_single {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    x = ∑ j : Fin d, x.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
  apply WithLp.ofLp_injective 2
  ext i
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i]
  · simp [PiLp.smul_apply]
  · intro j _ hji
    simp [PiLp.smul_apply, hji.symm]
  · simp

/-- `matrixOfCLM T` acts on `EuclideanSpace ℝ (Fin d)` identically to `T`. -/
@[simp, grind =]
theorem matrixOfCLM_mulVec_toLp {d m : ℕ}
    (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) :
    WithLp.toLp 2 (matrixOfCLM T *ᵥ x.ofLp) = T x := by
  apply WithLp.ofLp_injective 2
  ext i
  conv_rhs => rw [euclideanSpace_eq_sum_single x, map_sum]
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [mulVec, dotProduct, matrixOfCLM_apply, map_smul, PiLp.smul_apply, smul_eq_mul,
    mul_comm]

/-- `matrixOfCLM` is linear under subtraction. -/
theorem matrixOfCLM_sub {d m : ℕ}
    (T₁ T₂ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    matrixOfCLM (T₁ - T₂) = matrixOfCLM T₁ - matrixOfCLM T₂ := by
  ext i j
  simp [matrixOfCLM_apply]

/-- As continuous linear maps on `EuclideanSpace`, `(matrixOfCLM T).toEuclideanLin` equals `T`. -/
theorem toContinuousLinearMap_toEuclideanLin_matrixOfCLM {d m : ℕ}
    (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    (matrixOfCLM T).toEuclideanLin.toContinuousLinearMap = T := by
  ext x : 1
  exact matrixOfCLM_mulVec_toLp T x

/-- Euclidean `ℓ²`-operator norm of `matrixOfCLM T` equals `‖T‖`. -/
@[simp, grind =]
theorem l2_opNorm_matrixOfCLM {d m : ℕ}
    (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    ‖matrixOfCLM T‖ = ‖T‖ := by
  rw [Matrix.l2_opNorm_def]
  change ‖(matrixOfCLM T).toEuclideanLin.toContinuousLinearMap‖ = ‖T‖
  rw [toContinuousLinearMap_toEuclideanLin_matrixOfCLM]

/-- Jacobian matrix `G(x) = ∇c(x) ∈ ℝ^{m × d}` of `c : EuclideanSpace ℝ (Fin d) →
EuclideanSpace ℝ (Fin m)` at `x`, defined via `fderiv ℝ c x`. -/
noncomputable def jacobianMatrix {d m : ℕ}
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin m) (Fin d) ℝ :=
  matrixOfCLM (fderiv ℝ c x)

/-- Definitional expansion of `Papers.arxiv_2609_30732.jacobianMatrix`. -/
theorem jacobianMatrix_def {d m : ℕ}
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) :
    jacobianMatrix c x = matrixOfCLM (fderiv ℝ c x) := by rfl

/-- Evaluation of `jacobianMatrix c x` on `v : EuclideanSpace ℝ (Fin d)`. -/
@[simp, grind =]
theorem jacobianMatrix_mulVec_toLp {d m : ℕ}
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (x v : EuclideanSpace ℝ (Fin d)) :
    WithLp.toLp 2 (jacobianMatrix c x *ᵥ v.ofLp) = fderiv ℝ c x v :=
  matrixOfCLM_mulVec_toLp (fderiv ℝ c x) v

/-- Operator-norm difference of `jacobianMatrix c` equals the Fréchet derivative difference. -/
theorem l2_opNorm_jacobianMatrix_sub {d m : ℕ}
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖jacobianMatrix c x - jacobianMatrix c y‖ = ‖fderiv ℝ c x - fderiv ℝ c y‖ := by
  rw [jacobianMatrix_def, jacobianMatrix_def, ← matrixOfCLM_sub, l2_opNorm_matrixOfCLM]

/-- Orthonormal basis predicate for `ker(G)`: `Z ∈ ℝ^{d × (d - m)}` satisfies `Zᵀ * Z = 1` and
`Z * Zᵀ = kerProjector G`. -/
def IsNullSpaceBasis {d m : ℕ} (G : Matrix (Fin m) (Fin d) ℝ)
    (Z : Matrix (Fin d) (Fin (d - m)) ℝ) : Prop :=
  Zᵀ * Z = 1 ∧ Z * Zᵀ = kerProjector G

/-- Characterization of `Papers.arxiv_2609_30732.IsNullSpaceBasis`. -/
@[simp, grind =]
theorem isNullSpaceBasis_iff {d m : ℕ} (G : Matrix (Fin m) (Fin d) ℝ)
    (Z : Matrix (Fin d) (Fin (d - m)) ℝ) :
    IsNullSpaceBasis G Z ↔ Zᵀ * Z = 1 ∧ Z * Zᵀ = kerProjector G := by rfl

theorem IsNullSpaceBasis.transpose_mul_self {d m : ℕ} {G : Matrix (Fin m) (Fin d) ℝ}
    {Z : Matrix (Fin d) (Fin (d - m)) ℝ} (hZ : IsNullSpaceBasis G Z) : Zᵀ * Z = 1 := by
  exact hZ.1

theorem IsNullSpaceBasis.mul_transpose {d m : ℕ} {G : Matrix (Fin m) (Fin d) ℝ}
    {Z : Matrix (Fin d) (Fin (d - m)) ℝ} (hZ : IsNullSpaceBasis G Z) :
    Z * Zᵀ = kerProjector G := by
  exact hZ.2

end JacobianAndNullSpace

/-! ### 2. KKT Residuals, Lyapunov Function, and Normal–Tangential Step -/

section StepDefinitions

/-- Least-squares Lagrange multiplier `λ = -(G Gᵀ)⁻¹ G g`. -/
noncomputable def lagrangianMultiplier {d m : ℕ} (G : Matrix (Fin m) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (-(((G * Gᵀ)⁻¹ * G) *ᵥ g.ofLp))

/-- Definitional expansion of `Papers.arxiv_2609_30732.lagrangianMultiplier`. -/
theorem lagrangianMultiplier_def {d m : ℕ} (G : Matrix (Fin m) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) :
    lagrangianMultiplier G g = WithLp.toLp 2 (-(((G * Gᵀ)⁻¹ * G) *ᵥ g.ofLp)) := by rfl

/-- Optimality residual `r = P g` (`= g + Gᵀ λ` when `Gᵀ` is injective). -/
noncomputable def optResidual {d m : ℕ} (G : Matrix (Fin m) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (kerProjector G *ᵥ g.ofLp)

/-- Definitional expansion of `Papers.arxiv_2609_30732.optResidual`. -/
theorem optResidual_def {d m : ℕ} (G : Matrix (Fin m) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) :
    optResidual G g = WithLp.toLp 2 (kerProjector G *ᵥ g.ofLp) := by rfl

/-- Stacked KKT vector `(r, c)` equipped with the Euclidean `ℓ²` product norm
`‖(r, c)‖ = √(‖r‖² + ‖c‖²)`. -/
def kktVector {d m : ℕ} (r : EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin m)) :
    WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) :=
  WithLp.toLp 2 (r, c)

/-- Definitional expansion of `Papers.arxiv_2609_30732.kktVector`. -/
theorem kktVector_def {d m : ℕ} (r : EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin m)) :
    kktVector r c = WithLp.toLp 2 (r, c) := by rfl

/-- `ℓ²`-penalized Lyapunov merit function `ϕ_μ(x) = f(x) + μ * ‖c(x)‖`. -/
noncomputable def lyapunovFun {d m : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) (pen : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f x + pen * ‖c x‖

/-- Definitional expansion of `Papers.arxiv_2609_30732.lyapunovFun`. -/
theorem lyapunovFun_def {d m : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) (pen : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    lyapunovFun f c pen x = f x + pen * ‖c x‖ := by rfl

/-- First-order local model `ℓ_μ(d; x, g) = f_x + ⟪g, d⟫ + μ * ‖c_x + G d‖`. -/
noncomputable def localModel {d m : ℕ} (f_x : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (c_x : EuclideanSpace ℝ (Fin m)) (G : Matrix (Fin m) (Fin d) ℝ) (pen : ℝ)
    (dVec : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f_x + ⟪g, dVec⟫_ℝ + pen * ‖c_x + WithLp.toLp 2 (G *ᵥ dVec.ofLp)‖

/-- Definitional expansion of `Papers.arxiv_2609_30732.localModel`. -/
theorem localModel_def {d m : ℕ} (f_x : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (c_x : EuclideanSpace ℝ (Fin m)) (G : Matrix (Fin m) (Fin d) ℝ) (pen : ℝ)
    (dVec : EuclideanSpace ℝ (Fin d)) :
    localModel f_x g c_x G pen dVec =
      f_x + ⟪g, dVec⟫_ℝ + pen * ‖c_x + WithLp.toLp 2 (G *ᵥ dVec.ofLp)‖ := by rfl

/-- Local model reduction `Δℓ_μ(d; x, g) = -⟪g, d⟫ + μ * (‖c_x‖ - ‖c_x + G d‖)`. -/
noncomputable def localModelReduction {d m : ℕ} (g : EuclideanSpace ℝ (Fin d))
    (c_x : EuclideanSpace ℝ (Fin m)) (G : Matrix (Fin m) (Fin d) ℝ) (pen : ℝ)
    (dVec : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -⟪g, dVec⟫_ℝ + pen * (‖c_x‖ - ‖c_x + WithLp.toLp 2 (G *ᵥ dVec.ofLp)‖)

/-- Definitional expansion of `Papers.arxiv_2609_30732.localModelReduction`. -/
theorem localModelReduction_def {d m : ℕ} (g : EuclideanSpace ℝ (Fin d))
    (c_x : EuclideanSpace ℝ (Fin m)) (G : Matrix (Fin m) (Fin d) ℝ) (pen : ℝ)
    (dVec : EuclideanSpace ℝ (Fin d)) :
    localModelReduction g c_x G pen dVec =
      -⟪g, dVec⟫_ℝ + pen * (‖c_x‖ - ‖c_x + WithLp.toLp 2 (G *ᵥ dVec.ofLp)‖) := by rfl

/-- Identification `localModelReduction = localModel ... 0 - localModel ... dVec`. -/
theorem localModelReduction_eq_localModel_zero_sub {d m : ℕ} (f_x : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (c_x : EuclideanSpace ℝ (Fin m))
    (G : Matrix (Fin m) (Fin d) ℝ) (pen : ℝ) (dVec : EuclideanSpace ℝ (Fin d)) :
    localModelReduction g c_x G pen dVec =
      localModel f_x g c_x G pen 0 - localModel f_x g c_x G pen dVec := by
  simp [localModelReduction_def, localModel_def]; ring

/-- Minimum-norm linearized normal direction `v = -Gᵀ (G Gᵀ)⁻¹ c`. -/
noncomputable def minNormNormalDir {d m : ℕ} (G : Matrix (Fin m) (Fin d) ℝ)
    (c_x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (-((Gᵀ * (G * Gᵀ)⁻¹) *ᵥ c_x.ofLp))

/-- Definitional expansion of `Papers.arxiv_2609_30732.minNormNormalDir`. -/
theorem minNormNormalDir_def {d m : ℕ} (G : Matrix (Fin m) (Fin d) ℝ)
    (c_x : EuclideanSpace ℝ (Fin m)) :
    minNormNormalDir G c_x = WithLp.toLp 2 (-((Gᵀ * (G * Gᵀ)⁻¹) *ᵥ c_x.ofLp)) := by rfl

/-- Relaxation factor `γ = min {θ * Δ / ‖v‖, 1}` when `v ≠ 0`, and `γ = 1` when `v = 0`. -/
noncomputable def relaxationFactor {d : ℕ} (θ Δ : ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if v = 0 then 1 else min (θ * Δ / ‖v‖) 1

/-- Definitional expansion of `Papers.arxiv_2609_30732.relaxationFactor`. -/
theorem relaxationFactor_def {d : ℕ} (θ Δ : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    relaxationFactor θ Δ v = if v = 0 then 1 else min (θ * Δ / ‖v‖) 1 := by rfl

@[simp, grind =]
theorem relaxationFactor_zero {d : ℕ} (θ Δ : ℝ) :
    relaxationFactor θ Δ (0 : EuclideanSpace ℝ (Fin d)) = 1 := by
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- Relaxed normal step `w = γ * v`. -/
noncomputable def normalStep {d m : ℕ} (θ Δ : ℝ) (G : Matrix (Fin m) (Fin d) ℝ)
    (c_x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin d) :=
  relaxationFactor θ Δ (minNormNormalDir G c_x) • minNormNormalDir G c_x

/-- Definitional expansion of `Papers.arxiv_2609_30732.normalStep`. -/
theorem normalStep_def {d m : ℕ} (θ Δ : ℝ) (G : Matrix (Fin m) (Fin d) ℝ)
    (c_x : EuclideanSpace ℝ (Fin m)) :
    normalStep θ Δ G c_x =
      relaxationFactor θ Δ (minNormNormalDir G c_x) • minNormNormalDir G c_x := by rfl

/-- Tangential trust-region radius `Δ^t = √(Δ^2 - ‖w‖^2)`. -/
noncomputable def tangentialRadius (Δ : ℝ) {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (Δ ^ 2 - ‖w‖ ^ 2)

/-- Definitional expansion of `Papers.arxiv_2609_30732.tangentialRadius`. -/
theorem tangentialRadius_def (Δ : ℝ) {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    tangentialRadius Δ w = Real.sqrt (Δ ^ 2 - ‖w‖ ^ 2) := by rfl

/-- Reduced tangential quadratic objective
`q(u) = (1 / 2) uᵀ (Zᵀ B Z) u + (g + B w)ᵀ Z u` written via `Optimization.quadraticModel`. -/
noncomputable def tangentialSubQuad {d m : ℕ} (g : EuclideanSpace ℝ (Fin d))
    (B : Matrix (Fin d) (Fin d) ℝ) (Z : Matrix (Fin d) (Fin (d - m)) ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin (d - m))) : ℝ :=
  Optimization.quadraticModel 0
    (WithLp.toLp 2 (Zᵀ *ᵥ (g + WithLp.toLp 2 (B *ᵥ w.ofLp)).ofLp))
    (Zᵀ * B * Z).toEuclideanLin.toContinuousLinearMap 0 u

/-- Definitional expansion of `Papers.arxiv_2609_30732.tangentialSubQuad`. -/
theorem tangentialSubQuad_def {d m : ℕ} (g : EuclideanSpace ℝ (Fin d))
    (B : Matrix (Fin d) (Fin d) ℝ) (Z : Matrix (Fin d) (Fin (d - m)) ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin (d - m))) :
    tangentialSubQuad g B Z w u =
      Optimization.quadraticModel 0
        (WithLp.toLp 2 (Zᵀ *ᵥ (g + WithLp.toLp 2 (B *ᵥ w.ofLp)).ofLp))
        (Zᵀ * B * Z).toEuclideanLin.toContinuousLinearMap 0 u := by rfl

@[simp, grind =]
theorem tangentialSubQuad_zero {d m : ℕ} (g : EuclideanSpace ℝ (Fin d))
    (B : Matrix (Fin d) (Fin d) ℝ) (Z : Matrix (Fin d) (Fin (d - m)) ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    tangentialSubQuad g B Z w 0 = 0 := by
  rw [tangentialSubQuad_def, Optimization.quadraticModel_self]

/-- Closed-form Cauchy point `u^{CP}` for the reduced tangential trust-region subproblem. -/
noncomputable def tangentialCauchyPoint {d m : ℕ} (g : EuclideanSpace ℝ (Fin d))
    (B : Matrix (Fin d) (Fin d) ℝ) (Z : Matrix (Fin d) (Fin (d - m)) ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (Δt : ℝ) : EuclideanSpace ℝ (Fin (d - m)) :=
  Optimization.cauchyPoint (Zᵀ * B * Z).toEuclideanLin.toContinuousLinearMap
    (WithLp.toLp 2 (Zᵀ *ᵥ (g + WithLp.toLp 2 (B *ᵥ w.ofLp)).ofLp)) Δt

/-- Definitional expansion of `Papers.arxiv_2609_30732.tangentialCauchyPoint`. -/
theorem tangentialCauchyPoint_def {d m : ℕ} (g : EuclideanSpace ℝ (Fin d))
    (B : Matrix (Fin d) (Fin d) ℝ) (Z : Matrix (Fin d) (Fin (d - m)) ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (Δt : ℝ) :
    tangentialCauchyPoint g B Z w Δt =
      Optimization.cauchyPoint (Zᵀ * B * Z).toEuclideanLin.toContinuousLinearMap
        (WithLp.toLp 2 (Zᵀ *ᵥ (g + WithLp.toLp 2 (B *ᵥ w.ofLp)).ofLp)) Δt := by rfl

/-- Fractional Cauchy decrease condition: `‖u‖ ≤ Δt` and
`q(u) - q(0) ≤ η * (q(u^{CP}) - q(0))`. -/
def IsFractionalCauchyDecrease {d m : ℕ} (η : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (B : Matrix (Fin d) (Fin d) ℝ) (Z : Matrix (Fin d) (Fin (d - m)) ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (Δt : ℝ) (u : EuclideanSpace ℝ (Fin (d - m))) : Prop :=
  ‖u‖ ≤ Δt ∧
    tangentialSubQuad g B Z w u - tangentialSubQuad g B Z w 0 ≤
      η * (tangentialSubQuad g B Z w (tangentialCauchyPoint g B Z w Δt) -
        tangentialSubQuad g B Z w 0)

/-- Characterization of `Papers.arxiv_2609_30732.IsFractionalCauchyDecrease`. -/
@[simp, grind =]
theorem isFractionalCauchyDecrease_iff {d m : ℕ} {η : ℝ} {g : EuclideanSpace ℝ (Fin d)}
    {B : Matrix (Fin d) (Fin d) ℝ} {Z : Matrix (Fin d) (Fin (d - m)) ℝ}
    {w : EuclideanSpace ℝ (Fin d)} {Δt : ℝ} {u : EuclideanSpace ℝ (Fin (d - m))} :
    IsFractionalCauchyDecrease η g B Z w Δt u ↔
      ‖u‖ ≤ Δt ∧
        tangentialSubQuad g B Z w u ≤
          η * tangentialSubQuad g B Z w (tangentialCauchyPoint g B Z w Δt) := by
  simp [IsFractionalCauchyDecrease]

end StepDefinitions

/-! ### 3. Polynomial Schedules, Algorithm 1 Trajectory, and Assumptions 1–2 -/

section SchedulesAndAssumptions

/-- Trust-region radius schedule `Δ_k = Δ₀ / (k + 1) ^ a₁`. -/
noncomputable def scheduleRadius (Δ₀ a₁ : ℝ) (k : ℕ) : ℝ :=
  polyStepSize Δ₀ 1 a₁ k

/-- Polyak momentum weight schedule `ν_k = ν₀ / (k + 1) ^ a₂`. -/
noncomputable def scheduleMomentum (ν₀ a₂ : ℝ) (k : ℕ) : ℝ :=
  polyStepSize ν₀ 1 a₂ k

/-- Batch size schedule `N_k = ⌈N₀ * (k + 1) ^ a₃⌉`. -/
noncomputable def scheduleBatch (N₀ a₃ : ℝ) (k : ℕ) : ℕ :=
  Nat.ceil (N₀ * ((k : ℝ) + 1) ^ a₃)

/-- Definitional identification `scheduleRadius Δ₀ a₁ = polyStepSize Δ₀ 1 a₁`. -/
theorem scheduleRadius_eq_polyStepSize (Δ₀ a₁ : ℝ) :
    scheduleRadius Δ₀ a₁ = polyStepSize Δ₀ 1 a₁ := by rfl

/-- Definitional identification `scheduleMomentum ν₀ a₂ = polyStepSize ν₀ 1 a₂`. -/
theorem scheduleMomentum_eq_polyStepSize (ν₀ a₂ : ℝ) :
    scheduleMomentum ν₀ a₂ = polyStepSize ν₀ 1 a₂ := by rfl

@[simp, grind =]
theorem scheduleRadius_apply (Δ₀ a₁ : ℝ) (k : ℕ) :
    scheduleRadius Δ₀ a₁ k = Δ₀ / ((k : ℝ) + 1) ^ a₁ := by
  exact polyStepSize_apply Δ₀ 1 a₁ k

@[simp, grind =]
theorem scheduleMomentum_apply (ν₀ a₂ : ℝ) (k : ℕ) :
    scheduleMomentum ν₀ a₂ k = ν₀ / ((k : ℝ) + 1) ^ a₂ := by
  exact polyStepSize_apply ν₀ 1 a₂ k

theorem scheduleBatch_def (N₀ a₃ : ℝ) (k : ℕ) :
    scheduleBatch N₀ a₃ k = Nat.ceil (N₀ * ((k : ℝ) + 1) ^ a₃) := by rfl

theorem scheduleRadius_pos {Δ₀ : ℝ} (hΔ₀ : 0 < Δ₀) (a₁ : ℝ) (k : ℕ) :
    0 < scheduleRadius Δ₀ a₁ k := by
  exact polyStepSize_pos hΔ₀ one_pos k

theorem scheduleRadius_le {Δ₀ a₁ : ℝ} (hΔ₀ : 0 < Δ₀) (ha₁ : 0 ≤ a₁) (k : ℕ) :
    scheduleRadius Δ₀ a₁ k ≤ Δ₀ := by
  rw [scheduleRadius_apply]
  exact div_le_self hΔ₀.le (Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]) ha₁)

theorem scheduleMomentum_pos {ν₀ : ℝ} (hν₀ : 0 < ν₀) (a₂ : ℝ) (k : ℕ) :
    0 < scheduleMomentum ν₀ a₂ k := by
  exact polyStepSize_pos hν₀ one_pos k

theorem scheduleMomentum_le_one {ν₀ a₂ : ℝ} (hν₀1 : ν₀ ≤ 1) (ha₂ : 0 ≤ a₂)
    (k : ℕ) : scheduleMomentum ν₀ a₂ k ≤ 1 := by
  rw [scheduleMomentum_apply]
  exact (div_le_one (Real.rpow_pos_of_pos (by positivity) a₂)).mpr
    (hν₀1.trans (Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]) ha₂))

theorem scheduleBatch_pos {N₀ a₃ : ℝ} (hN₀ : 1 ≤ N₀) (ha₃ : 0 ≤ a₃) (k : ℕ) :
    0 < scheduleBatch N₀ a₃ k := by
  rw [scheduleBatch_def, Nat.lt_ceil, Nat.cast_zero]
  have h1 : 1 ≤ ((k : ℝ) + 1) ^ a₃ :=
    Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]) ha₃
  nlinarith

theorem le_scheduleBatch_cast {N₀ a₃ : ℝ} (k : ℕ) :
    N₀ * ((k : ℝ) + 1) ^ a₃ ≤ (scheduleBatch N₀ a₃ k : ℝ) := by
  exact Nat.le_ceil _

/-- Polynomial trust-region, Polyak-momentum, and batch-size schedule parameters for `TR-SSQP`. -/
@[ext]
structure TrSsqpSchedule where
  /-- Normal-step trust-region fraction `θ ∈ (0, 1)`. -/
  θ : ℝ
  /-- Fractional Cauchy decrease factor `η ∈ (0, 1]`. -/
  η : ℝ
  /-- Initial trust-region radius `Δ₀ > 0`. -/
  Δ₀ : ℝ
  /-- Initial Polyak momentum weight `ν₀ ∈ (0, 1]`. -/
  ν₀ : ℝ
  /-- Base batch-size multiplier `N₀ ≥ 1`. -/
  N₀ : ℝ
  /-- Trust-region radius decay exponent `a₁ > 0`. -/
  a₁ : ℝ
  /-- Polyak momentum weight decay exponent `a₂ > 0`. -/
  a₂ : ℝ
  /-- Batch-size growth exponent `a₃ ≥ 0`. -/
  a₃ : ℝ
  /-- Normal fraction positivity `0 < θ`. -/
  hθ_pos : 0 < θ
  /-- Normal fraction strict upper bound `θ < 1`. -/
  hθ_lt : θ < 1
  /-- Cauchy decrease positivity `0 < η`. -/
  hη_pos : 0 < η
  /-- Cauchy decrease upper bound `η ≤ 1`. -/
  hη_le : η ≤ 1
  /-- Initial radius positivity `0 < Δ₀`. -/
  hΔ₀_pos : 0 < Δ₀
  /-- Initial momentum positivity `0 < ν₀`. -/
  hν₀_pos : 0 < ν₀
  /-- Initial momentum upper bound `ν₀ ≤ 1`. -/
  hν₀_le : ν₀ ≤ 1
  /-- Base batch-size lower bound `1 ≤ N₀`. -/
  hN₀_ge : 1 ≤ N₀
  /-- Radius exponent positivity `0 < a₁`. -/
  ha₁_pos : 0 < a₁
  /-- Momentum exponent positivity `0 < a₂`. -/
  ha₂_pos : 0 < a₂
  /-- Batch exponent nonnegativity `0 ≤ a₃`. -/
  ha₃_nonneg : 0 ≤ a₃

/-- Admissible exponent conditions for polynomial schedules:
`1 / 2 < a₁ ≤ 1`, `0 < a₂ < 2 * a₁ - 1`, `0 ≤ a₃`, and `a₁ + (a₂ + a₃) * (p - 1) / p > 1`. -/
def IsScheduleExponents (a₁ a₂ a₃ p : ℝ) : Prop :=
  1 / 2 < a₁ ∧ a₁ ≤ 1 ∧ 0 < a₂ ∧ a₂ < 2 * a₁ - 1 ∧ 0 ≤ a₃ ∧
    1 < a₁ + (a₂ + a₃) * (p - 1) / p

@[simp, grind =]
theorem isScheduleExponents_iff (a₁ a₂ a₃ p : ℝ) :
    IsScheduleExponents a₁ a₂ a₃ p ↔
      1 / 2 < a₁ ∧ a₁ ≤ 1 ∧ 0 < a₂ ∧ a₂ < 2 * a₁ - 1 ∧ 0 ≤ a₃ ∧
        1 < a₁ + (a₂ + a₃) * (p - 1) / p := by rfl

/-- Stochastic equality-constrained nonlinear optimization problem on `ℝ^d` with `m` equality
constraints and stochastic gradient oracle `∇F(x; ξ)`. -/
@[ext]
structure EqualityConstrainedStochOpt (d m : ℕ) (Ξ : Type*) where
  /-- Deterministic population objective `f : ℝ^d → ℝ`. -/
  f : EuclideanSpace ℝ (Fin d) → ℝ
  /-- Deterministic equality constraint `c : ℝ^d → ℝ^m`. -/
  c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)
  /-- Stochastic gradient oracle `∇F(x; ξ) : ℝ^d`. -/
  gradF : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)

/-- Sample-path `TR-SSQP` trajectory on a filtered probability space `(Ω, ℱ, μ)`, where `ℱ k`
represents the history prior to iteration `k` (with `ℱ 0` pre-iteration and `ℱ (k + 1)`
incorporating iteration-`k` samples). -/
structure TrSsqpTrajectory {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : EqualityConstrainedStochOpt d m Ξ) (sched : TrSsqpSchedule)
    (Ω : Type*) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) where
  /-- Initial primal iterate `x₀`. -/
  x₀ : EuclideanSpace ℝ (Fin d)
  /-- Initial Polyak momentum vector `m_{-1}`. -/
  mInit : EuclideanSpace ℝ (Fin d)
  /-- Sample array `ξ_k^i` drawn at iteration `k` (`0 ≤ i < N_k`). -/
  ξ : (k : ℕ) → Fin (scheduleBatch sched.N₀ sched.a₃ k) → Ω → Ξ
  /-- Approximate Hessian matrices `B_k`. -/
  B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ
  /-- Null-space orthonormal bases `Z_k` of `ker(G_k)`. -/
  Z : ℕ → Ω → Matrix (Fin d) (Fin (d - m)) ℝ
  /-- Tangential subproblem solutions `ū_k`. -/
  u : ℕ → Ω → EuclideanSpace ℝ (Fin (d - m))
  /-- Primal iterates `x_k`. -/
  x : ℕ → Ω → EuclideanSpace ℝ (Fin d)
  /-- Polyak momentum vectors `m_k`. -/
  mVec : ℕ → Ω → EuclideanSpace ℝ (Fin d)
  /-- Initialization `x 0 ω = x₀`. -/
  x_zero : ∀ ω, x 0 ω = x₀
  /-- Adaptedness: before iteration `k`, `x_k` is `ℱ_k`-measurable. -/
  adapted_x : Adapted ℱ x
  /-- Null-space basis condition `IsNullSpaceBasis (jacobianMatrix prob.c (x k ω)) (Z k ω)`. -/
  isNullSpaceBasis_Z : ∀ k ω,
    IsNullSpaceBasis (jacobianMatrix prob.c (x k ω)) (Z k ω)
  /-- Initial Polyak momentum update `m_0 = (1 - ν_0) m_{-1} + ν_0 g_0`. -/
  mVec_zero : ∀ ω,
    mVec 0 ω =
      (1 - scheduleMomentum sched.ν₀ sched.a₂ 0) • mInit +
        scheduleMomentum sched.ν₀ sched.a₂ 0 •
          ((scheduleBatch sched.N₀ sched.a₃ 0 : ℝ)⁻¹ •
            ∑ i : Fin (scheduleBatch sched.N₀ sched.a₃ 0), prob.gradF (x 0 ω) (ξ 0 i ω))
  /-- Polyak momentum update `m_{k+1} = (1 - ν_{k+1}) m_k + ν_{k+1} g_{k+1}`. -/
  mVec_succ : ∀ k ω,
    mVec (k + 1) ω =
      (1 - scheduleMomentum sched.ν₀ sched.a₂ (k + 1)) • mVec k ω +
        scheduleMomentum sched.ν₀ sched.a₂ (k + 1) •
          ((scheduleBatch sched.N₀ sched.a₃ (k + 1) : ℝ)⁻¹ •
            ∑ i : Fin (scheduleBatch sched.N₀ sched.a₃ (k + 1)),
              prob.gradF (x (k + 1) ω) (ξ (k + 1) i ω))
  /-- Fractional Cauchy decrease for `u_k` on the stochastic tangential quadratic model. -/
  isFractionalCauchyDecrease_u : ∀ k ω,
    IsFractionalCauchyDecrease sched.η (mVec k ω) (B k ω) (Z k ω)
      (normalStep sched.θ (scheduleRadius sched.Δ₀ sched.a₁ k)
        (jacobianMatrix prob.c (x k ω)) (prob.c (x k ω)))
      (tangentialRadius (scheduleRadius sched.Δ₀ sched.a₁ k)
        (normalStep sched.θ (scheduleRadius sched.Δ₀ sched.a₁ k)
          (jacobianMatrix prob.c (x k ω)) (prob.c (x k ω))))
      (u k ω)
  /-- Iterate update `x_{k+1} = x_k + w_k + Z_k ū_k`. -/
  x_succ : ∀ k ω,
    x (k + 1) ω =
      x k ω +
        normalStep sched.θ (scheduleRadius sched.Δ₀ sched.a₁ k)
          (jacobianMatrix prob.c (x k ω)) (prob.c (x k ω)) +
        WithLp.toLp 2 (Z k ω *ᵥ (u k ω).ofLp)

/-- Mini-batch stochastic gradient `g_k = N_k⁻¹ ∑_{i=1}^{N_k} ∇F(x_k; ξ_k^i)`. -/
noncomputable def TrSsqpTrajectory.miniBatchGrad {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {prob : EqualityConstrainedStochOpt d m Ξ} {sched : TrSsqpSchedule}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    (traj : TrSsqpTrajectory prob sched Ω μ ℱ) (k : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  (scheduleBatch sched.N₀ sched.a₃ k : ℝ)⁻¹ •
    ∑ i : Fin (scheduleBatch sched.N₀ sched.a₃ k), prob.gradF (traj.x k ω) (traj.ξ k i ω)

/-- Definitional expansion of `Papers.arxiv_2609_30732.TrSsqpTrajectory.miniBatchGrad`. -/
theorem TrSsqpTrajectory.miniBatchGrad_def {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {prob : EqualityConstrainedStochOpt d m Ξ} {sched : TrSsqpSchedule}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    (traj : TrSsqpTrajectory prob sched Ω μ ℱ) (k : ℕ) (ω : Ω) :
    traj.miniBatchGrad k ω = (scheduleBatch sched.N₀ sched.a₃ k : ℝ)⁻¹ •
      ∑ i : Fin (scheduleBatch sched.N₀ sched.a₃ k), prob.gradF (traj.x k ω) (traj.ξ k i ω) := by
  rfl

/-- Tracking error `e_k = m_k - ∇f(x_k)`. -/
noncomputable def TrSsqpTrajectory.trackingError {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {prob : EqualityConstrainedStochOpt d m Ξ} {sched : TrSsqpSchedule}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    (traj : TrSsqpTrajectory prob sched Ω μ ℱ) (k : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  traj.mVec k ω - gradient prob.f (traj.x k ω)

/-- Definitional expansion of `Papers.arxiv_2609_30732.TrSsqpTrajectory.trackingError`. -/
theorem TrSsqpTrajectory.trackingError_def {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {prob : EqualityConstrainedStochOpt d m Ξ} {sched : TrSsqpSchedule}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    (traj : TrSsqpTrajectory prob sched Ω μ ℱ) (k : ℕ) (ω : Ω) :
    traj.trackingError k ω = traj.mVec k ω - gradient prob.f (traj.x k ω) := by rfl

/-- Full trial step `Δ̄x_k = w_k + t̄_k` at iteration `k`. -/
noncomputable def TrSsqpTrajectory.fullStep {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {prob : EqualityConstrainedStochOpt d m Ξ} {sched : TrSsqpSchedule}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    (traj : TrSsqpTrajectory prob sched Ω μ ℱ) (k : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  normalStep sched.θ (scheduleRadius sched.Δ₀ sched.a₁ k)
      (jacobianMatrix prob.c (traj.x k ω)) (prob.c (traj.x k ω)) +
    WithLp.toLp 2 (traj.Z k ω *ᵥ (traj.u k ω).ofLp)

/-- Definitional expansion of `Papers.arxiv_2609_30732.TrSsqpTrajectory.fullStep`. -/
theorem TrSsqpTrajectory.fullStep_def {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {prob : EqualityConstrainedStochOpt d m Ξ} {sched : TrSsqpSchedule}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    (traj : TrSsqpTrajectory prob sched Ω μ ℱ) (k : ℕ) (ω : Ω) :
    traj.fullStep k ω =
      normalStep sched.θ (scheduleRadius sched.Δ₀ sched.a₁ k)
          (jacobianMatrix prob.c (traj.x k ω)) (prob.c (traj.x k ω)) +
        WithLp.toLp 2 (traj.Z k ω *ᵥ (traj.u k ω).ofLp) := by rfl

/-- Trajectory regularity conditions: smooth objective and constraints on an open convex set `S`
containing all iterates, lower boundedness of `f`, Lipschitz continuity of `∇f` and `G = ∇c`,
and uniform bounds on `‖B_k‖`, `‖c_k‖`, `‖∇f_k‖`, and `κ₁_G I ⪯ G_k G_kᵀ ⪯ κ₂_G I`. -/
def IsRegularity {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {prob : EqualityConstrainedStochOpt d m Ξ} {sched : TrSsqpSchedule}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    (traj : TrSsqpTrajectory prob sched Ω μ ℱ)
    (S : Set (EuclideanSpace ℝ (Fin d))) (fInf : ℝ) (L_grad_f L_G : ℝ≥0)
    (κ_B κ_c κ_grad_f κ₁_G κ₂_G : ℝ) : Prop :=
  IsOpen S ∧ Convex ℝ S ∧ (∀ k ω, traj.x k ω ∈ S) ∧
  (∀ z ∈ S, DifferentiableAt ℝ prob.f z) ∧ (∀ z ∈ S, fInf ≤ prob.f z) ∧
  0 < L_grad_f ∧ LipschitzOnWith L_grad_f (gradient prob.f) S ∧
  (∀ z ∈ S, DifferentiableAt ℝ prob.c z) ∧ LipschitzOnWith L_G (fderiv ℝ prob.c) S ∧
  0 < κ_B ∧ 0 < κ_c ∧ 0 < κ_grad_f ∧ 0 < κ₁_G ∧ 0 < κ₂_G ∧
  (∀ k ω, ‖traj.B k ω‖ ≤ κ_B) ∧
  (∀ k ω, ‖prob.c (traj.x k ω)‖ ≤ κ_c) ∧
  (∀ k ω, ‖gradient prob.f (traj.x k ω)‖ ≤ κ_grad_f) ∧
  (∀ k ω, HasGramBounds (jacobianMatrix prob.c (traj.x k ω)) κ₁_G κ₂_G)

/-- Unfolding characterization of `Papers.arxiv_2609_30732.IsRegularity`. -/
theorem isRegularity_iff {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {prob : EqualityConstrainedStochOpt d m Ξ} {sched : TrSsqpSchedule}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    (traj : TrSsqpTrajectory prob sched Ω μ ℱ)
    (S : Set (EuclideanSpace ℝ (Fin d))) (fInf : ℝ) (L_grad_f L_G : ℝ≥0)
    (κ_B κ_c κ_grad_f κ₁_G κ₂_G : ℝ) :
    IsRegularity traj S fInf L_grad_f L_G κ_B κ_c κ_grad_f κ₁_G κ₂_G ↔
      IsOpen S ∧ Convex ℝ S ∧ (∀ k ω, traj.x k ω ∈ S) ∧
      (∀ z ∈ S, DifferentiableAt ℝ prob.f z) ∧ (∀ z ∈ S, fInf ≤ prob.f z) ∧
      0 < L_grad_f ∧ LipschitzOnWith L_grad_f (gradient prob.f) S ∧
      (∀ z ∈ S, DifferentiableAt ℝ prob.c z) ∧ LipschitzOnWith L_G (fderiv ℝ prob.c) S ∧
      0 < κ_B ∧ 0 < κ_c ∧ 0 < κ_grad_f ∧ 0 < κ₁_G ∧ 0 < κ₂_G ∧
      (∀ k ω, ‖traj.B k ω‖ ≤ κ_B) ∧
      (∀ k ω, ‖prob.c (traj.x k ω)‖ ≤ κ_c) ∧
      (∀ k ω, ‖gradient prob.f (traj.x k ω)‖ ≤ κ_grad_f) ∧
      (∀ k ω, HasGramBounds (jacobianMatrix prob.c (traj.x k ω)) κ₁_G κ₂_G) := by rfl

/-- Heavy-tailed stochastic gradient oracle conditions: `probLaw` is a probability measure,
conditional i.i.d. sampling given `ℱ_k`, unbiased stochastic gradients, and uniform conditional
`p`-th moment bound (`p ∈ (1, 2]`, `σ₀ ≥ 0`), with explicit `L¹` and `L^p` integrability guards. -/
def IsHeavyTailedOracle {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {prob : EqualityConstrainedStochOpt d m Ξ} {sched : TrSsqpSchedule}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (traj : TrSsqpTrajectory prob sched Ω μ ℱ)
    (probLaw : Measure Ξ) (p σ₀ : ℝ) : Prop :=
  IsProbabilityMeasure probLaw ∧
  1 < p ∧ p ≤ 2 ∧ 0 ≤ σ₀ ∧
  Measurable (Function.uncurry prob.gradF) ∧
  ∀ k : ℕ,
    (∀ i : Fin (scheduleBatch sched.N₀ sched.a₃ k), Measurable[ℱ (k + 1)] (traj.ξ k i)) ∧
    iCondIndepFun (ℱ k) (ℱ.le k) (fun i : Fin (scheduleBatch sched.N₀ sched.a₃ k) ↦
      traj.ξ k i) μ ∧
    (∀ i : Fin (scheduleBatch sched.N₀ sched.a₃ k), ∀ B : Set Ξ, MeasurableSet B →
      μ[(traj.ξ k i ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) | ℱ k] =ᵐ[μ]
        fun _ ↦ (probLaw B).toReal) ∧
    (∀ i : Fin (scheduleBatch sched.N₀ sched.a₃ k),
      Integrable (fun ω ↦ prob.gradF (traj.x k ω) (traj.ξ k i ω)) μ) ∧
    (∀ i : Fin (scheduleBatch sched.N₀ sched.a₃ k),
      Integrable (fun ω ↦
        ‖prob.gradF (traj.x k ω) (traj.ξ k i ω) - gradient prob.f (traj.x k ω)‖ ^ p) μ) ∧
    (∀ i : Fin (scheduleBatch sched.N₀ sched.a₃ k),
      μ[fun ω ↦ prob.gradF (traj.x k ω) (traj.ξ k i ω) | ℱ k] =ᵐ[μ]
        fun ω ↦ gradient prob.f (traj.x k ω)) ∧
    (∀ i : Fin (scheduleBatch sched.N₀ sched.a₃ k), ∀ᵐ ω ∂μ,
      μ[fun ω' ↦
        ‖prob.gradF (traj.x k ω') (traj.ξ k i ω') - gradient prob.f (traj.x k ω')‖ ^ p | ℱ k] ω ≤
          σ₀ ^ p)

/-- Unfolding characterization of `Papers.arxiv_2609_30732.IsHeavyTailedOracle`. -/
theorem isHeavyTailedOracle_iff {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {prob : EqualityConstrainedStochOpt d m Ξ} {sched : TrSsqpSchedule}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (traj : TrSsqpTrajectory prob sched Ω μ ℱ)
    (probLaw : Measure Ξ) (p σ₀ : ℝ) :
    IsHeavyTailedOracle traj probLaw p σ₀ ↔
      IsProbabilityMeasure probLaw ∧
      1 < p ∧ p ≤ 2 ∧ 0 ≤ σ₀ ∧
      Measurable (Function.uncurry prob.gradF) ∧
      ∀ k : ℕ,
        (∀ i : Fin (scheduleBatch sched.N₀ sched.a₃ k), Measurable[ℱ (k + 1)] (traj.ξ k i)) ∧
        iCondIndepFun (ℱ k) (ℱ.le k) (fun i : Fin (scheduleBatch sched.N₀ sched.a₃ k) ↦
          traj.ξ k i) μ ∧
        (∀ i : Fin (scheduleBatch sched.N₀ sched.a₃ k), ∀ B : Set Ξ, MeasurableSet B →
          μ[(traj.ξ k i ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) | ℱ k] =ᵐ[μ]
            fun _ ↦ (probLaw B).toReal) ∧
        (∀ i : Fin (scheduleBatch sched.N₀ sched.a₃ k),
          Integrable (fun ω ↦ prob.gradF (traj.x k ω) (traj.ξ k i ω)) μ) ∧
        (∀ i : Fin (scheduleBatch sched.N₀ sched.a₃ k),
          Integrable (fun ω ↦
            ‖prob.gradF (traj.x k ω) (traj.ξ k i ω) - gradient prob.f (traj.x k ω)‖ ^ p) μ) ∧
        (∀ i : Fin (scheduleBatch sched.N₀ sched.a₃ k),
          μ[fun ω ↦ prob.gradF (traj.x k ω) (traj.ξ k i ω) | ℱ k] =ᵐ[μ]
            fun ω ↦ gradient prob.f (traj.x k ω)) ∧
        (∀ i : Fin (scheduleBatch sched.N₀ sched.a₃ k), ∀ᵐ ω ∂μ,
          μ[fun ω' ↦
            ‖prob.gradF (traj.x k ω') (traj.ξ k i ω') - gradient prob.f (traj.x k ω')‖ ^ p |
              ℱ k] ω ≤ σ₀ ^ p) := by rfl

section OracleProjections

variable {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
  {prob : EqualityConstrainedStochOpt d m Ξ} {sched : TrSsqpSchedule}
  {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
  {traj : TrSsqpTrajectory prob sched Ω μ ℱ} {probLaw : Measure Ξ} {p σ₀ : ℝ}

theorem IsHeavyTailedOracle.isProbabilityMeasure
    (h : IsHeavyTailedOracle traj probLaw p σ₀) : IsProbabilityMeasure probLaw := by
  exact h.1

theorem IsHeavyTailedOracle.one_lt_p
    (h : IsHeavyTailedOracle traj probLaw p σ₀) : 1 < p := by
  exact h.2.1

theorem IsHeavyTailedOracle.p_le_two
    (h : IsHeavyTailedOracle traj probLaw p σ₀) : p ≤ 2 := by
  exact h.2.2.1

theorem IsHeavyTailedOracle.sigma_nonneg
    (h : IsHeavyTailedOracle traj probLaw p σ₀) : 0 ≤ σ₀ := by
  exact h.2.2.2.1

theorem IsHeavyTailedOracle.measurable_uncurry_gradF
    (h : IsHeavyTailedOracle traj probLaw p σ₀) : Measurable (Function.uncurry prob.gradF) := by
  exact h.2.2.2.2.1

theorem IsHeavyTailedOracle.measurable_xi
    (h : IsHeavyTailedOracle traj probLaw p σ₀) (k : ℕ)
    (i : Fin (scheduleBatch sched.N₀ sched.a₃ k)) : Measurable[ℱ (k + 1)] (traj.ξ k i) := by
  exact (h.2.2.2.2.2 k).1 i

theorem IsHeavyTailedOracle.condIndep_xi
    (h : IsHeavyTailedOracle traj probLaw p σ₀) (k : ℕ) :
    iCondIndepFun (ℱ k) (ℱ.le k) (fun i : Fin (scheduleBatch sched.N₀ sched.a₃ k) ↦
      traj.ξ k i) μ := by
  exact (h.2.2.2.2.2 k).2.1

theorem IsHeavyTailedOracle.condLaw_xi
    (h : IsHeavyTailedOracle traj probLaw p σ₀) (k : ℕ)
    (i : Fin (scheduleBatch sched.N₀ sched.a₃ k)) {B : Set Ξ} (hB : MeasurableSet B) :
    μ[(traj.ξ k i ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) | ℱ k] =ᵐ[μ]
      fun _ ↦ (probLaw B).toReal := by
  exact (h.2.2.2.2.2 k).2.2.1 i B hB

theorem IsHeavyTailedOracle.integrable_gradF
    (h : IsHeavyTailedOracle traj probLaw p σ₀) (k : ℕ)
    (i : Fin (scheduleBatch sched.N₀ sched.a₃ k)) :
    Integrable (fun ω ↦ prob.gradF (traj.x k ω) (traj.ξ k i ω)) μ := by
  exact (h.2.2.2.2.2 k).2.2.2.1 i

theorem IsHeavyTailedOracle.integrable_gradF_sub_rpow
    (h : IsHeavyTailedOracle traj probLaw p σ₀) (k : ℕ)
    (i : Fin (scheduleBatch sched.N₀ sched.a₃ k)) :
    Integrable (fun ω ↦
      ‖prob.gradF (traj.x k ω) (traj.ξ k i ω) - gradient prob.f (traj.x k ω)‖ ^ p) μ := by
  exact (h.2.2.2.2.2 k).2.2.2.2.1 i

theorem IsHeavyTailedOracle.condExp_gradF
    (h : IsHeavyTailedOracle traj probLaw p σ₀) (k : ℕ)
    (i : Fin (scheduleBatch sched.N₀ sched.a₃ k)) :
    μ[fun ω ↦ prob.gradF (traj.x k ω) (traj.ξ k i ω) | ℱ k] =ᵐ[μ]
      fun ω ↦ gradient prob.f (traj.x k ω) := by
  exact (h.2.2.2.2.2 k).2.2.2.2.2.1 i

theorem IsHeavyTailedOracle.condExp_rpow_le
    (h : IsHeavyTailedOracle traj probLaw p σ₀) (k : ℕ)
    (i : Fin (scheduleBatch sched.N₀ sched.a₃ k)) :
    ∀ᵐ ω ∂μ,
      μ[fun ω' ↦
        ‖prob.gradF (traj.x k ω') (traj.ξ k i ω') - gradient prob.f (traj.x k ω')‖ ^ p | ℱ k] ω ≤
          σ₀ ^ p := by
  exact (h.2.2.2.2.2 k).2.2.2.2.2.2 i

end OracleProjections

end SchedulesAndAssumptions

end Papers.arxiv_2609_30732
