module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeongjun Jang, "On the Invariance of
   Risk-Sensitive LQR Gain Under Input Randomization", arXiv:2609.02363,
   https://arxiv.org/abs/2609.02363. Original paper copyright (c) 2026 Yeongjun Jang, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchurLoewner
public import PaperLib.Optimization.Control.Riccati.Basic
public import PaperLib.Probability.Distributions.GaussianQuadratic

/-!
# Riccati Recursions, Dynamics, and Feasibility for Risk-Sensitive LQR (`arXiv:2609.02363`)

Foundational definitions, completion-of-squares identities, shifted Gaussian exponential quadratic
integral lemmas, discrete-time plant dynamics, quadratic trajectory costs, backward Riccati
recursions, and joint feasibility sets for standard and input-randomized risk-sensitive LQR
(LEQR), formalized under standard Lean axioms from Yeongjun Jang, *On the Invariance of
Risk-Sensitive LQR Gain Under Input Randomization* (`arXiv:2609.02363`).

## Main declarations

* **Shifted Gaussian integrals & pencils**: `leqrPrecisionPencil`, `leqrTiltedMatrix`,
  `two_mul_smul_leqrTiltedMatrix`, `leqr_adversarial_completeSquare`, `gaussInt_integral`,
  `gaussInt_lintegral`, `gaussInt_hasLaw`.
* **Dynamics & cost**: `leqrStep`, `leqrStep_add_control`, `leqrStateTraj`, `leqrQuadCost`.
* **Riccati recursion, gains & feasibility**: `leqrRiccatiP`, `leqrRiccatiS`, `leqrRiccatiPtilde`,
  `leqrRiccatiHtilde`, `leqrGain`, `leqrRiccatiEta`, `leqrGammaBlock`, `leqrRandXi`,
  `leqrRandGtilde`, `leqrRandEta`, `IsLEQRWellDefined`, `IsLEQRFeasible`, `IsRandLEQRFeasible`,
  `leqrJointFeasibleSet`, `isLEQRWellDefined_and_posSemidef_of_isLEQRFeasible`,
  `isLEQRFeasible_of_neg`, `isRandLEQRFeasible_of_neg`, `mem_leqrJointFeasibleSet_of_neg`.

## Source correspondence

* `\label{lem:GaussInt}`: `gaussInt_integral`, `gaussInt_lintegral`, `gaussInt_hasLaw`.
* `\label{eq:LEQR}`--`\label{eq:costQuad}`: `leqrStep`, `leqrStateTraj`, `leqrQuadCost`.
* `\label{eq:riccati}`--`\label{eq:Gamma}`: `leqrRiccatiP`..`leqrGain`, `leqrRiccatiEta`,
  `leqrGammaBlock`, `IsLEQRWellDefined`, `IsLEQRFeasible`,
  `isLEQRWellDefined_and_posSemidef_of_isLEQRFeasible`, `isLEQRFeasible_of_neg`.
* `\label{eq:inputDecomp}`--`\label{eq:feasibility2}`: `leqrStep_add_control`, `leqrRandXi`,
  `leqrRandGtilde`, `leqrRandEta`, `IsRandLEQRFeasible`, `leqrJointFeasibleSet`,
  `isRandLEQRFeasible_of_neg`, `mem_leqrJointFeasibleSet_of_neg`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2609_02363

/-! ### 1. Euclidean Quadratic Form Bridges -/

section EuclideanHelpers

/-- Coordinate-vector formula `⟪x, M.toEuclideanLin y⟫ = x.ofLp ⬝ᵥ M *ᵥ y.ofLp`. -/
theorem inner_toEuclideanLin_eq_dotProduct_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (x y : EuclideanSpace ℝ n) :
    ⟪x, M.toEuclideanLin y⟫ = x.ofLp ⬝ᵥ M *ᵥ y.ofLp := by
  change ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) M y⟫ = _; exact Matrix.inner_toEuclideanCLM M x y
/-- Coordinate-vector evaluation `⟪WithLp.toLp 2 x, M.toEuclideanLin (WithLp.toLp 2 y)⟫`. -/
lemma inner_toLp_toEuclideanLin_toLp {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (x y : n → ℝ) :
    ⟪WithLp.toLp 2 x, M.toEuclideanLin (WithLp.toLp 2 y)⟫ = x ⬝ᵥ M *ᵥ y :=
  inner_toEuclideanLin_eq_dotProduct_mulVec M (WithLp.toLp 2 x) (WithLp.toLp 2 y)
@[simp, grind =] lemma ofLp_toEuclideanLin_apply {n m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix n m ℝ) (u : EuclideanSpace ℝ m) : (M.toEuclideanLin u).ofLp = M *ᵥ u.ofLp :=
  Matrix.ofLp_toLpLin 2 2 M u
@[simp, grind =] lemma toEuclideanLin_toLp {n m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix n m ℝ) (u : m → ℝ) :
    M.toEuclideanLin (WithLp.toLp 2 u) = WithLp.toLp 2 (M *ᵥ u) := Matrix.toLpLin_toLp 2 2 M u

/-- Composition of `Matrix.toEuclideanLin` with matrix multiplication. -/
theorem toEuclideanLin_mul_apply {p n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (M : Matrix p n ℝ) (N : Matrix n m ℝ) (u : EuclideanSpace ℝ m) :
    (M * N).toEuclideanLin u = M.toEuclideanLin (N.toEuclideanLin u) := by
  ext i; simp [Matrix.mulVec_mulVec]
/-- Nonnegativity of `⟪x, M.toEuclideanLin x⟫` for a positive-semidefinite real matrix `M`. -/
theorem inner_toEuclideanLin_nonneg {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    (hM : M.PosSemidef) (x : EuclideanSpace ℝ n) : 0 ≤ ⟪x, M.toEuclideanLin x⟫ := by
  rw [inner_toEuclideanLin_eq_dotProduct_mulVec]
  simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg x.ofLp
/-- Strict positivity of `⟪x, M.toEuclideanLin x⟫` for `M.PosDef` and `x ≠ 0`. -/
theorem inner_toEuclideanLin_pos {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    (hM : M.PosDef) {x : EuclideanSpace ℝ n} (hx : x ≠ 0) : 0 < ⟪x, M.toEuclideanLin x⟫ := by
  rw [inner_toEuclideanLin_eq_dotProduct_mulVec]
  exact (by simpa only [star_trivial] using
    hM.dotProduct_mulVec_pos fun h ↦ hx (WithLp.ofLp_injective 2 h))
/-- Vanishing criterion `⟪x, M.toEuclideanLin x⟫ = 0 ↔ x = 0` for `M.PosDef`. -/
theorem inner_toEuclideanLin_eq_zero_iff {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    (hM : M.PosDef) (x : EuclideanSpace ℝ n) : ⟪x, M.toEuclideanLin x⟫ = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hx; exact (inner_toEuclideanLin_pos hM hx).ne' h
end EuclideanHelpers

/-! ### 2. Precision Pencils, Risk-Tilted Matrices, and Shifted Gaussian Quadratic Integrals -/

section GaussInt
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The risk-sensitive precision pencil $S(W, P, \theta) := W^{-1} - 2\theta P$. -/
def leqrPrecisionPencil (W P : Matrix n n ℝ) (θ : ℝ) : Matrix n n ℝ := W⁻¹ - (2 * θ) • P
theorem leqrPrecisionPencil_def (W P : Matrix n n ℝ) (θ : ℝ) :
    leqrPrecisionPencil W P θ = W⁻¹ - (2 * θ) • P := rfl
/-- Symmetry of `leqrPrecisionPencil W P θ` when `W` and `P` are symmetric. -/
theorem isSymm_leqrPrecisionPencil {W P : Matrix n n ℝ} (hW : W.IsSymm) (hP : P.IsSymm)
    (θ : ℝ) : (leqrPrecisionPencil W P θ).IsSymm := hW.inv.sub (hP.smul (2 * θ))
/-- For `θ < 0`, `leqrPrecisionPencil W P θ` is positive definite when `W.PosDef`, `P.PosSemidef`.
-/
theorem posDef_leqrPrecisionPencil_of_neg {W P : Matrix n n ℝ} {θ : ℝ}
    (hW : W.PosDef) (hP : P.PosSemidef) (hθ : θ < 0) : (leqrPrecisionPencil W P θ).PosDef := by
  have h_eq : leqrPrecisionPencil W P θ = W⁻¹ + (-2 * θ) • P := by
    rw [leqrPrecisionPencil_def]; ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [h_eq]; exact hW.inv.add_posSemidef (hP.smul (by linarith))
/-- Strict positivity of `(leqrPrecisionPencil W P θ * W).det`. -/
theorem det_leqrPrecisionPencil_mul_pos {W P : Matrix n n ℝ} {θ : ℝ}
    (hW : W.PosDef) (hS : (leqrPrecisionPencil W P θ).PosDef) :
    0 < (leqrPrecisionPencil W P θ * W).det := by
  rw [Matrix.det_mul]; exact mul_pos hS.det_pos hW.det_pos

/-- The risk-tilted quadratic matrix
$\widetilde{P}(W, P, \theta) := P + 2\theta\, P (W^{-1} - 2\theta P)^{-1} P$. -/
def leqrTiltedMatrix (W P : Matrix n n ℝ) (θ : ℝ) : Matrix n n ℝ :=
  P + (2 * θ) • (P * (leqrPrecisionPencil W P θ)⁻¹ * P)
theorem leqrTiltedMatrix_def (W P : Matrix n n ℝ) (θ : ℝ) :
    leqrTiltedMatrix W P θ = P + (2 * θ) • (P * (leqrPrecisionPencil W P θ)⁻¹ * P) := rfl
/-- Symmetry of `leqrTiltedMatrix W P θ` when `W` and `P` are symmetric. -/
theorem isSymm_leqrTiltedMatrix {W P : Matrix n n ℝ} (hW : W.IsSymm) (hP : P.IsSymm)
    (θ : ℝ) : (leqrTiltedMatrix W P θ).IsSymm := by
  rw [leqrTiltedMatrix_def]
  have hS : ((leqrPrecisionPencil W P θ)⁻¹).IsSymm := (isSymm_leqrPrecisionPencil hW hP θ).inv
  have hPSP : (P * (leqrPrecisionPencil W P θ)⁻¹ * P).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hP.eq, hS.eq, Matrix.mul_assoc]
  exact hP.add (hPSP.smul (2 * θ))
/-- Positive semidefiniteness of `leqrTiltedMatrix W P θ`. -/
theorem posSemidef_leqrTiltedMatrix {W P : Matrix n n ℝ} {θ : ℝ}
    (hP : P.PosSemidef) (hW : W.PosDef) (hS : (leqrPrecisionPencil W P θ).PosDef) :
    (leqrTiltedMatrix W P θ).PosSemidef := by
  rw [leqrTiltedMatrix_def, leqrPrecisionPencil_def]
  exact Matrix.posSemidef_add_two_mul_smul_inv_mul hP hW hS
/-- Positive definiteness of `leqrTiltedMatrix W P θ`. -/
theorem posDef_leqrTiltedMatrix {W P : Matrix n n ℝ} {θ : ℝ}
    (hP : P.PosDef) (hW : W.PosDef) (hS : (leqrPrecisionPencil W P θ).PosDef) :
    (leqrTiltedMatrix W P θ).PosDef := by
  rw [leqrTiltedMatrix_def, leqrPrecisionPencil_def]
  exact Matrix.posDef_add_two_mul_smul_inv_mul hP hW hS

/-- Resolvent identity $(2\theta)\,\widetilde{P} = -W^{-1} + W^{-1} S^{-1} W^{-1}$. -/
theorem two_mul_smul_leqrTiltedMatrix {W P : Matrix n n ℝ} {θ : ℝ}
    (hS : IsUnit (leqrPrecisionPencil W P θ)) :
    (2 * θ) • leqrTiltedMatrix W P θ = -W⁻¹ + W⁻¹ * (leqrPrecisionPencil W P θ)⁻¹ * W⁻¹ := by
  set S := leqrPrecisionPencil W P θ
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  have h2θP : (2 * θ) • P = W⁻¹ - S := by
    change (2 * θ) • P = W⁻¹ - leqrPrecisionPencil W P θ; rw [leqrPrecisionPencil_def]; abel
  calc (2 * θ) • leqrTiltedMatrix W P θ
      = (2 * θ) • P + ((2 * θ) • P) * S⁻¹ * ((2 * θ) • P) := by
          rw [leqrTiltedMatrix_def, smul_add]
          change (2 * θ) • P + (2 * θ) • ((2 * θ) • (P * S⁻¹ * P)) = _
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    _ = (W⁻¹ - S) + (W⁻¹ - S) * S⁻¹ * (W⁻¹ - S) := by rw [h2θP]
    _ = (W⁻¹ - S) + (W⁻¹ * S⁻¹ * W⁻¹ - S * S⁻¹ * W⁻¹ - W⁻¹ * (S⁻¹ * S) + S * S⁻¹ * S) := by
          congr 1; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
    _ = -W⁻¹ + W⁻¹ * S⁻¹ * W⁻¹ := by
          rw [Matrix.mul_nonsing_inv S hS_det, Matrix.nonsing_inv_mul S hS_det,
            Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]; abel

/-- Adversarial completion of squares for nonzero `θ`, symmetric `P, W`, and invertible
`S = leqrPrecisionPencil W P θ`. -/
theorem leqr_adversarial_completeSquare {P W : Matrix n n ℝ} {θ : ℝ}
    (hθ : θ ≠ 0) (hP : P.IsSymm) (hW : W.IsSymm)
    (hS : IsUnit (leqrPrecisionPencil W P θ)) (z v : EuclideanSpace ℝ n) :
    ⟪z + v, P.toEuclideanLin (z + v)⟫ - (1 / (2 * θ)) * ⟪v, W⁻¹.toEuclideanLin v⟫ =
      -(1 / (2 * θ)) *
          ⟪v - (2 * θ) • ((leqrPrecisionPencil W P θ)⁻¹.toEuclideanLin (P.toEuclideanLin z)),
            (leqrPrecisionPencil W P θ).toEuclideanLin (v - (2 * θ) •
              ((leqrPrecisionPencil W P θ)⁻¹.toEuclideanLin (P.toEuclideanLin z)))⟫ +
        ⟪z, (leqrTiltedMatrix W P θ).toEuclideanLin z⟫ := by
  have hsq := Matrix.inner_toEuclideanLin_add_completeSquare hP hW hS z v
  rw [leqrPrecisionPencil_def, leqrTiltedMatrix_def, leqrPrecisionPencil_def]
  apply mul_left_cancel₀ hθ
  have hmul : θ * (1 / (2 * θ)) = 1 / 2 := by field_simp
  calc θ * (⟪z + v, P.toEuclideanLin (z + v)⟫ - (1 / (2 * θ)) * ⟪v, W⁻¹.toEuclideanLin v⟫)
      = -(1 / 2) * ⟪v, W⁻¹.toEuclideanLin v⟫ + θ * ⟪z + v, P.toEuclideanLin (z + v)⟫ := by
          linear_combination -⟪v, W⁻¹.toEuclideanLin v⟫ * hmul
    _ = -(1 / 2) * ⟪v - (2 * θ) • ((W⁻¹ - (2 * θ) • P)⁻¹.toEuclideanLin (P.toEuclideanLin z)),
          (W⁻¹ - (2 * θ) • P).toEuclideanLin
            (v - (2 * θ) • ((W⁻¹ - (2 * θ) • P)⁻¹.toEuclideanLin (P.toEuclideanLin z)))⟫ +
          θ * ⟪z, (P + (2 * θ) • (P * (W⁻¹ - (2 * θ) • P)⁻¹ * P)).toEuclideanLin z⟫ := hsq
    _ = _ := by
          linear_combination ⟪v - (2 * θ) •
            ((W⁻¹ - (2 * θ) • P)⁻¹.toEuclideanLin (P.toEuclideanLin z)),
            (W⁻¹ - (2 * θ) • P).toEuclideanLin (v - (2 * θ) •
              ((W⁻¹ - (2 * θ) • P)⁻¹.toEuclideanLin (P.toEuclideanLin z)))⟫ * hmul

/-- **Shifted Gaussian exponential quadratic integral (Measure form, Appendix A Lemma 3)**. -/
theorem gaussInt_integral {P W : Matrix n n ℝ} {θ : ℝ}
    (hP : P.PosSemidef) (hW : W.PosDef) (hS : (W⁻¹ - (2 * θ) • P).PosDef) :
    (P + (2 * θ) • (P * (W⁻¹ - (2 * θ) • P)⁻¹ * P)).PosSemidef ∧
      ∀ z : EuclideanSpace ℝ n,
        Integrable (fun w ↦ Real.exp (θ * ⟪z + w, P.toEuclideanLin (z + w)⟫))
          (multivariateGaussian 0 W) ∧
        ∫ w, Real.exp (θ * ⟪z + w, P.toEuclideanLin (z + w)⟫) ∂(multivariateGaussian 0 W) =
          Real.exp (θ * ⟪z, (P + (2 * θ) • (P * (W⁻¹ - (2 * θ) • P)⁻¹ * P)).toEuclideanLin z⟫) /
            Real.sqrt (((W⁻¹ - (2 * θ) • P) * W).det) :=
  ⟨Matrix.posSemidef_add_two_mul_smul_inv_mul hP hW hS, fun z ↦
    ⟨ProbabilityTheory.integrable_exp_mul_quad_add_multivariateGaussian hP hW hS z,
      ProbabilityTheory.integral_exp_mul_quad_add_multivariateGaussian hP hW hS z⟩⟩
/-- Extended-nonnegative Lebesgue integral form of `gaussInt_integral`. -/
theorem gaussInt_lintegral {P W : Matrix n n ℝ} {θ : ℝ}
    (hP : P.PosSemidef) (hW : W.PosDef) (hS : (leqrPrecisionPencil W P θ).PosDef)
    (z : EuclideanSpace ℝ n) :
    ∫⁻ w, ENNReal.ofReal (Real.exp (θ * ⟪z + w, P.toEuclideanLin (z + w)⟫))
        ∂(multivariateGaussian 0 W) =
      ENNReal.ofReal (Real.exp (θ * ⟪z, (leqrTiltedMatrix W P θ).toEuclideanLin z⟫) /
        Real.sqrt ((leqrPrecisionPencil W P θ * W).det)) := by
  rw [leqrTiltedMatrix_def, leqrPrecisionPencil_def]
  exact ProbabilityTheory.lintegral_ofReal_exp_mul_quad_add_multivariateGaussian hP hW hS z
/-- **Shifted Gaussian exponential quadratic integral (`HasLaw` form, Appendix A Lemma 3)**. -/
theorem gaussInt_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P_meas : Measure Ω}
    {w : Ω → EuclideanSpace ℝ n} {P W : Matrix n n ℝ} {θ : ℝ}
    (hw : HasLaw w (multivariateGaussian 0 W) P_meas)
    (hP : P.PosSemidef) (hW : W.PosDef) (hS : (W⁻¹ - (2 * θ) • P).PosDef) :
    (P + (2 * θ) • (P * (W⁻¹ - (2 * θ) • P)⁻¹ * P)).PosSemidef ∧
      ∀ z : EuclideanSpace ℝ n,
        Integrable (fun ω ↦ Real.exp (θ * ⟪z + w ω, P.toEuclideanLin (z + w ω)⟫)) P_meas ∧
        ∫ ω, Real.exp (θ * ⟪z + w ω, P.toEuclideanLin (z + w ω)⟫) ∂P_meas =
          Real.exp (θ * ⟪z, (P + (2 * θ) • (P * (W⁻¹ - (2 * θ) • P)⁻¹ * P)).toEuclideanLin z⟫) /
            Real.sqrt (((W⁻¹ - (2 * θ) • P) * W).det) :=
  ⟨Matrix.posSemidef_add_two_mul_smul_inv_mul hP hW hS, fun z ↦
    ⟨hw.integrable_exp_mul_quad_add_multivariateGaussian hP hW hS z,
      hw.integral_exp_mul_quad_add_multivariateGaussian hP hW hS z⟩⟩
end GaussInt

/-! ### 3. Discrete-Time Plant Dynamics, State Trajectories, and Quadratic Cost -/

section DynamicsAndCost
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Single-step linear plant transition $x_{t+1} = A x + B u + w$ on `EuclideanSpace ℝ n`. -/
def leqrStep (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x : EuclideanSpace ℝ n)
    (u : EuclideanSpace ℝ m) (w : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  A.toEuclideanLin x + B.toEuclideanLin u + w
theorem leqrStep_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x : EuclideanSpace ℝ n)
    (u : EuclideanSpace ℝ m) (w : EuclideanSpace ℝ n) :
    leqrStep A B x u w = A.toEuclideanLin x + B.toEuclideanLin u + w := rfl
@[simp, grind =] lemma ofLp_leqrStep (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x : EuclideanSpace ℝ n)
    (u : EuclideanSpace ℝ m) (w : EuclideanSpace ℝ n) :
    (leqrStep A B x u w).ofLp = A *ᵥ x.ofLp + B *ᵥ u.ofLp + w.ofLp := by simp [leqrStep_def]
@[simp, grind =] lemma leqrStep_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x : EuclideanSpace ℝ n)
    (u : EuclideanSpace ℝ m) (w : EuclideanSpace ℝ n) (i : n) :
    (leqrStep A B x u w).ofLp i = (A *ᵥ x.ofLp + B *ᵥ u.ofLp + w.ofLp) i := by
  simp [leqrStep_def]

/-- Under $u = \bar{u} + e$, `leqrStep A B x (ū + e) w` shifts input noise `e` into `w + B e`. -/
theorem leqrStep_add_control (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x : EuclideanSpace ℝ n)
    (ū e : EuclideanSpace ℝ m) (w : EuclideanSpace ℝ n) :
    leqrStep A B x (ū + e) w =
      A.toEuclideanLin x + B.toEuclideanLin ū + (w + B.toEuclideanLin e) := by
  rw [leqrStep_def, map_add]; abel

/-- Continuity of `leqrStep` in `(x, u, w)`. -/
theorem continuous_leqrStep (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    Continuous fun p : EuclideanSpace ℝ n × EuclideanSpace ℝ m × EuclideanSpace ℝ n ↦
      leqrStep A B p.1 p.2.1 p.2.2 :=
  Continuous.add (Continuous.add
    ((LinearMap.continuous_of_finiteDimensional A.toEuclideanLin).comp continuous_fst)
    ((LinearMap.continuous_of_finiteDimensional B.toEuclideanLin).comp
      (continuous_fst.comp continuous_snd))) (continuous_snd.comp continuous_snd)

/-- Measurability of `leqrStep` composed with arbitrary measurable maps. -/
theorem measurable_leqrStep {Ω : Type*} [MeasurableSpace Ω] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {fx : Ω → EuclideanSpace ℝ n} {fu : Ω → EuclideanSpace ℝ m} {fw : Ω → EuclideanSpace ℝ n}
    (hx : Measurable fx) (hu : Measurable fu) (hw : Measurable fw) :
    Measurable fun ω ↦ leqrStep A B (fx ω) (fu ω) (fw ω) :=
  ((LinearMap.continuous_of_finiteDimensional A.toEuclideanLin).measurable.comp hx).add
    ((LinearMap.continuous_of_finiteDimensional B.toEuclideanLin).measurable.comp hu) |>.add hw

/-- State trajectory `x_k` starting from `x_t = x` at initial step `t`. -/
def leqrStateTraj (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (t : ℕ)
    (x : EuclideanSpace ℝ n) (u : ℕ → EuclideanSpace ℝ m) (w : ℕ → EuclideanSpace ℝ n) :
    ℕ → EuclideanSpace ℝ n
  | 0 => x
  | k + 1 => if k < t then x else leqrStep (A k) (B k) (leqrStateTraj A B t x u w k) (u k) (w k)
theorem leqrStateTraj_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (t : ℕ)
    (x : EuclideanSpace ℝ n) (u : ℕ → EuclideanSpace ℝ m) (w : ℕ → EuclideanSpace ℝ n) :
    leqrStateTraj A B t x u w =
      Nat.rec x (fun k xk ↦ if k < t then x else leqrStep (A k) (B k) xk (u k) (w k)) := by
  funext k; induction k with | zero => rfl | succ k ih => simp [leqrStateTraj, ih]
@[simp, grind =] lemma leqrStateTraj_zero (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (t : ℕ)
    (x : EuclideanSpace ℝ n) (u : ℕ → EuclideanSpace ℝ m) (w : ℕ → EuclideanSpace ℝ n) :
    leqrStateTraj A B t x u w 0 = x := rfl

/-- For every `k ≤ t`, `leqrStateTraj A B t x u w k` equals the initial state `x`. -/
theorem leqrStateTraj_of_le (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) {t k : ℕ} (hk : k ≤ t)
    (x : EuclideanSpace ℝ n) (u : ℕ → EuclideanSpace ℝ m) (w : ℕ → EuclideanSpace ℝ n) :
    leqrStateTraj A B t x u w k = x := by
  cases k with | zero => rfl | succ k => simp [leqrStateTraj, Nat.lt_of_succ_le hk]
@[simp, grind =] lemma leqrStateTraj_self (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (t : ℕ)
    (x : EuclideanSpace ℝ n) (u : ℕ → EuclideanSpace ℝ m) (w : ℕ → EuclideanSpace ℝ n) :
    leqrStateTraj A B t x u w t = x := leqrStateTraj_of_le A B le_rfl x u w
@[simp, grind =] lemma leqrStateTraj_succ_of_ge (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {t k : ℕ} (hk : t ≤ k) (x : EuclideanSpace ℝ n) (u : ℕ → EuclideanSpace ℝ m)
    (w : ℕ → EuclideanSpace ℝ n) :
    leqrStateTraj A B t x u w (k + 1) =
      leqrStep (A k) (B k) (leqrStateTraj A B t x u w k) (u k) (w k) := by
  simp [leqrStateTraj, Nat.not_lt.mpr hk]

/-- Rollout semigroup property for `t < k`. -/
theorem leqrStateTraj_eq_succ_of_gt (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) {t k : ℕ}
    (hk : t < k) (x : EuclideanSpace ℝ n) (u : ℕ → EuclideanSpace ℝ m)
    (w : ℕ → EuclideanSpace ℝ n) :
    leqrStateTraj A B t x u w k =
      leqrStateTraj A B (t + 1) (leqrStep (A t) (B t) x (u t) (w t)) u w k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hk
  induction d with
  | zero =>
    rw [Nat.add_zero, leqrStateTraj_succ_of_ge A B le_rfl, leqrStateTraj_self, leqrStateTraj_self]
  | succ d ih =>
    have hge1 : t ≤ t + d + 1 := by omega
    have hge2 : t + 1 ≤ t + d + 1 := by omega
    rw [show t + (d + 1) + 1 = (t + d + 1) + 1 by ring,
      leqrStateTraj_succ_of_ge A B hge1, leqrStateTraj_succ_of_ge A B hge2, ih (by omega)]

/-- Causality of `leqrStateTraj`: depends only on `(u j, w j)` for `t ≤ j < k`. -/
theorem leqrStateTraj_congr (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (t : ℕ)
    (x : EuclideanSpace ℝ n) {u₁ u₂ : ℕ → EuclideanSpace ℝ m} {w₁ w₂ : ℕ → EuclideanSpace ℝ n}
    (k : ℕ) (h : ∀ j, t ≤ j → j < k → u₁ j = u₂ j ∧ w₁ j = w₂ j) :
    leqrStateTraj A B t x u₁ w₁ k = leqrStateTraj A B t x u₂ w₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases htk : k < t
    · simp [leqrStateTraj_of_le A B (Nat.succ_le_of_lt htk)]
    · have hge : t ≤ k := Nat.le_of_not_lt htk
      obtain ⟨hu, hw⟩ := h k hge (Nat.lt_succ_self k)
      rw [leqrStateTraj_succ_of_ge A B hge, leqrStateTraj_succ_of_ge A B hge,
        ih (fun j hj hjk ↦ h j hj (Nat.lt_succ_of_lt hjk)), hu, hw]

/-- Finite-horizon quadratic trajectory cost functional
$L_t(x_{t:N}, u_{t:N-1}) := \langle x_N, Q_N x_N\rangle +
\sum_{k=t}^{N-1} (\langle x_k, Q_k x_k\rangle + \langle u_k, R_k u_k\rangle)$. -/
def leqrQuadCost (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (t N : ℕ)
    (x : ℕ → EuclideanSpace ℝ n) (u : ℕ → EuclideanSpace ℝ m) : ℝ :=
  ⟪x N, (Q N).toEuclideanLin (x N)⟫ +
    ∑ k ∈ Finset.Ico t N, (⟪x k, (Q k).toEuclideanLin (x k)⟫ + ⟪u k, (R k).toEuclideanLin (u k)⟫)
theorem leqrQuadCost_def (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (t N : ℕ)
    (x : ℕ → EuclideanSpace ℝ n) (u : ℕ → EuclideanSpace ℝ m) :
    leqrQuadCost Q R t N x u = ⟪x N, (Q N).toEuclideanLin (x N)⟫ +
      ∑ k ∈ Finset.Ico t N,
        (⟪x k, (Q k).toEuclideanLin (x k)⟫ + ⟪u k, (R k).toEuclideanLin (u k)⟫) := rfl
@[simp, grind =] lemma leqrQuadCost_self (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (N : ℕ)
    (x : ℕ → EuclideanSpace ℝ n) (u : ℕ → EuclideanSpace ℝ m) :
    leqrQuadCost Q R N N x u = ⟪x N, (Q N).toEuclideanLin (x N)⟫ := by simp [leqrQuadCost_def]

/-- One-step Bellman decomposition of `leqrQuadCost` for `t < N`. -/
theorem leqrQuadCost_of_lt (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) {t N : ℕ} (ht : t < N)
    (x : ℕ → EuclideanSpace ℝ n) (u : ℕ → EuclideanSpace ℝ m) :
    leqrQuadCost Q R t N x u =
      ⟪x t, (Q t).toEuclideanLin (x t)⟫ + ⟪u t, (R t).toEuclideanLin (u t)⟫ +
        leqrQuadCost Q R (t + 1) N x u := by
  rw [leqrQuadCost_def, leqrQuadCost_def, Finset.sum_eq_sum_Ico_succ_bot ht]; ring

/-- Trajectory congruence for `leqrQuadCost`. -/
theorem leqrQuadCost_congr (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (t N : ℕ)
    {x₁ x₂ : ℕ → EuclideanSpace ℝ n} {u₁ u₂ : ℕ → EuclideanSpace ℝ m}
    (hN : x₁ N = x₂ N) (h : ∀ k, t ≤ k → k < N → x₁ k = x₂ k ∧ u₁ k = u₂ k) :
    leqrQuadCost Q R t N x₁ u₁ = leqrQuadCost Q R t N x₂ u₂ := by
  rw [leqrQuadCost_def, leqrQuadCost_def, hN]; congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Ico] at hk; obtain ⟨hx, hu⟩ := h k hk.1 hk.2; rw [hx, hu]

/-- Combined one-step dynamic programming decomposition of `leqrQuadCost` along `leqrStateTraj`.
-/
theorem leqrQuadCost_leqrStateTraj_of_lt (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) {t N : ℕ} (ht : t < N)
    (x : EuclideanSpace ℝ n) (u : ℕ → EuclideanSpace ℝ m) (w : ℕ → EuclideanSpace ℝ n) :
    leqrQuadCost Q R t N (leqrStateTraj A B t x u w) u =
      ⟪x, (Q t).toEuclideanLin x⟫ + ⟪u t, (R t).toEuclideanLin (u t)⟫ +
        leqrQuadCost Q R (t + 1) N
          (leqrStateTraj A B (t + 1) (leqrStep (A t) (B t) x (u t) (w t)) u w) u := by
  rw [leqrQuadCost_of_lt Q R ht, leqrStateTraj_self]; congr 1
  refine leqrQuadCost_congr Q R (t + 1) N (leqrStateTraj_eq_succ_of_gt A B ht x u w) ?_
  intro k hk _; exact ⟨leqrStateTraj_eq_succ_of_gt A B (by omega) x u w, rfl⟩

/-- Nonnegativity of `leqrQuadCost` when `Q k` and `R k` are positive semidefinite.
-/
theorem leqrQuadCost_nonneg {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} {t N : ℕ}
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosSemidef)
    (x : ℕ → EuclideanSpace ℝ n) (u : ℕ → EuclideanSpace ℝ m) :
    0 ≤ leqrQuadCost Q R t N x u := by
  rw [leqrQuadCost_def]
  refine add_nonneg (inner_toEuclideanLin_nonneg (hQ N le_rfl) (x N))
    (Finset.sum_nonneg fun k hk ↦ ?_)
  rw [Finset.mem_Ico] at hk
  exact add_nonneg (inner_toEuclideanLin_nonneg (hQ k hk.2.le) (x k))
    (inner_toEuclideanLin_nonneg (hR k hk.2) (u k))

end DynamicsAndCost

/-! ### 4. Backward Risk-Sensitive Riccati Recursion, Gain, Block Schur Form, and Feasibility -/

section RiccatiAndFeasibility
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

section RiccatiDefs
variable (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (Q : ℕ → Matrix n n ℝ)
  (R : ℕ → Matrix m m ℝ) (W : ℕ → Matrix n n ℝ)

/-- Backward risk-sensitive Riccati matrix sequence $P_t \in M_n(\mathbb{R})$ initialized by
$P_N = Q_N$ (for `N ≤ t`). -/
def leqrRiccatiP (N : ℕ) (θ : ℝ) (t : ℕ) : Matrix n n ℝ :=
  Nat.rec (Q N) (fun k Pnext ↦ let s := N - 1 - k
    Matrix.riccatiStep (A s) (B s) (Q s) (R s) (leqrTiltedMatrix (W s) Pnext θ)) (N - t)
/-- For `N ≤ t`, `leqrRiccatiP A B Q R W N θ t = Q N`. -/
theorem leqrRiccatiP_of_ge {N t : ℕ} (ht : N ≤ t) (θ : ℝ) :
    leqrRiccatiP A B Q R W N θ t = Q N := by simp [leqrRiccatiP, Nat.sub_eq_zero_of_le ht]
@[simp, grind =] lemma leqrRiccatiP_terminal (N : ℕ) (θ : ℝ) :
    leqrRiccatiP A B Q R W N θ N = Q N := leqrRiccatiP_of_ge A B Q R W le_rfl θ

section StepMatrices
variable (N : ℕ) (θ : ℝ) (t : ℕ)

/-- Process-noise precision pencil $S_t := W_t^{-1} - 2\theta P_{t+1}$ at step `t`. -/
def leqrRiccatiS : Matrix n n ℝ := leqrPrecisionPencil (W t) (leqrRiccatiP A B Q R W N θ (t + 1)) θ
theorem leqrRiccatiS_def :
    leqrRiccatiS A B Q R W N θ t = (W t)⁻¹ - (2 * θ) • leqrRiccatiP A B Q R W N θ (t + 1) := rfl
theorem leqrRiccatiS_eq_leqrPrecisionPencil :
    leqrRiccatiS A B Q R W N θ t =
      leqrPrecisionPencil (W t) (leqrRiccatiP A B Q R W N θ (t + 1)) θ := rfl

/-- Risk-tilted matrix $\widetilde{P}_{t+1} := P_{t+1} + 2\theta P_{t+1} S_t^{-1} P_{t+1}$. -/
def leqrRiccatiPtilde : Matrix n n ℝ :=
  leqrTiltedMatrix (W t) (leqrRiccatiP A B Q R W N θ (t + 1)) θ
theorem leqrRiccatiPtilde_def :
    leqrRiccatiPtilde A B Q R W N θ t = leqrRiccatiP A B Q R W N θ (t + 1) +
      (2 * θ) • (leqrRiccatiP A B Q R W N θ (t + 1) * (leqrRiccatiS A B Q R W N θ t)⁻¹ *
        leqrRiccatiP A B Q R W N θ (t + 1)) := rfl
theorem leqrRiccatiPtilde_eq_leqrTiltedMatrix :
    leqrRiccatiPtilde A B Q R W N θ t =
      leqrTiltedMatrix (W t) (leqrRiccatiP A B Q R W N θ (t + 1)) θ := rfl

/-- Risk-sensitive control-Hessian $\widetilde{H}_t := R_t + B_t^\top \widetilde{P}_{t+1} B_t$. -/
def leqrRiccatiHtilde : Matrix m m ℝ := R t + (B t)ᵀ * leqrRiccatiPtilde A B Q R W N θ t * B t
theorem leqrRiccatiHtilde_def :
    leqrRiccatiHtilde A B Q R W N θ t = R t + (B t)ᵀ * leqrRiccatiPtilde A B Q R W N θ t * B t :=
  rfl
/-- Bridge identifying `leqrRiccatiHtilde` with `Matrix.lqrControlHessian`. -/
theorem leqrRiccatiHtilde_eq_lqrControlHessian :
    leqrRiccatiHtilde A B Q R W N θ t =
      Matrix.lqrControlHessian (B t) (R t) (leqrRiccatiPtilde A B Q R W N θ t) := rfl

/-- Optimal risk-sensitive linear state-feedback gain
$\widetilde{K}_t := -(R_t + B_t^\top \widetilde{P}_{t+1} B_t)^{-1}
B_t^\top \widetilde{P}_{t+1} A_t$. -/
def leqrGain : Matrix m n ℝ :=
  -(leqrRiccatiHtilde A B Q R W N θ t)⁻¹ * ((B t)ᵀ * leqrRiccatiPtilde A B Q R W N θ t * A t)
theorem leqrGain_def :
    leqrGain A B Q R W N θ t = -(leqrRiccatiHtilde A B Q R W N θ t)⁻¹ *
      ((B t)ᵀ * leqrRiccatiPtilde A B Q R W N θ t * A t) := rfl
/-- Bridge identifying `leqrGain` with `-Matrix.lqrGain`. -/
theorem leqrGain_eq_neg_lqrGain :
    leqrGain A B Q R W N θ t =
      -Matrix.lqrGain (A t) (B t) (R t) (leqrRiccatiPtilde A B Q R W N θ t) := by
  rw [leqrGain_def, Matrix.lqrGain_def, leqrRiccatiHtilde_eq_lqrControlHessian, Matrix.neg_mul]

/-- Block matrix $\Gamma_t$ whose bottom-right Schur complement is $P_t$. -/
def leqrGammaBlock : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  Matrix.fromBlocks (Q t + (A t)ᵀ * leqrRiccatiPtilde A B Q R W N θ t * A t)
    ((A t)ᵀ * leqrRiccatiPtilde A B Q R W N θ t * B t)
    ((B t)ᵀ * leqrRiccatiPtilde A B Q R W N θ t * A t) (leqrRiccatiHtilde A B Q R W N θ t)
theorem leqrGammaBlock_def :
    leqrGammaBlock A B Q R W N θ t =
      Matrix.fromBlocks (Q t + (A t)ᵀ * leqrRiccatiPtilde A B Q R W N θ t * A t)
        ((A t)ᵀ * leqrRiccatiPtilde A B Q R W N θ t * B t)
        ((B t)ᵀ * leqrRiccatiPtilde A B Q R W N θ t * A t) (leqrRiccatiHtilde A B Q R W N θ t) :=
  rfl
end StepMatrices

section RandStepMatrices
variable (SigmaE : ℕ → Matrix m m ℝ) (N : ℕ) (θ : ℝ) (t : ℕ)

/-- Input-randomization precision pencil $\Xi_t := \Sigma_t^{-1} - 2\theta \widetilde{H}_t$. -/
def leqrRandXi : Matrix m m ℝ :=
  leqrPrecisionPencil (SigmaE t) (leqrRiccatiHtilde A B Q R W N θ t) θ
theorem leqrRandXi_def : leqrRandXi A B Q R W SigmaE N θ t =
    (SigmaE t)⁻¹ - (2 * θ) • leqrRiccatiHtilde A B Q R W N θ t := rfl
theorem leqrRandXi_eq_leqrPrecisionPencil : leqrRandXi A B Q R W SigmaE N θ t =
    leqrPrecisionPencil (SigmaE t) (leqrRiccatiHtilde A B Q R W N θ t) θ := rfl

/-- Input-randomization curvature matrix
$\widetilde{G}_t := \widetilde{H}_t + 2\theta \widetilde{H}_t \Xi_t^{-1} \widetilde{H}_t$. -/
def leqrRandGtilde : Matrix m m ℝ :=
  leqrTiltedMatrix (SigmaE t) (leqrRiccatiHtilde A B Q R W N θ t) θ
theorem leqrRandGtilde_def : leqrRandGtilde A B Q R W SigmaE N θ t =
    leqrRiccatiHtilde A B Q R W N θ t + (2 * θ) • (leqrRiccatiHtilde A B Q R W N θ t *
      (leqrRandXi A B Q R W SigmaE N θ t)⁻¹ * leqrRiccatiHtilde A B Q R W N θ t) := rfl
theorem leqrRandGtilde_eq_leqrTiltedMatrix : leqrRandGtilde A B Q R W SigmaE N θ t =
    leqrTiltedMatrix (SigmaE t) (leqrRiccatiHtilde A B Q R W N θ t) θ := rfl
end RandStepMatrices

/-- Bridge expressing `leqrRiccatiP` at `t < N` via `Matrix.riccatiStep`. -/
theorem leqrRiccatiP_eq_riccatiStep {N t : ℕ} (ht : t < N) (θ : ℝ) :
    leqrRiccatiP A B Q R W N θ t =
      Matrix.riccatiStep (A t) (B t) (Q t) (R t) (leqrRiccatiPtilde A B Q R W N θ t) := by
  dsimp only [leqrRiccatiP, leqrRiccatiPtilde]
  rw [show N - t = (N - (t + 1)) + 1 by omega]
  simp only [show N - 1 - (N - (t + 1)) = t by omega]

/-- Backward Riccati step equation for `leqrRiccatiP` at `t < N`. -/
theorem leqrRiccatiP_of_lt {N t : ℕ} (ht : t < N) (θ : ℝ) :
    leqrRiccatiP A B Q R W N θ t = Q t + (A t)ᵀ * leqrRiccatiPtilde A B Q R W N θ t * A t -
      (A t)ᵀ * leqrRiccatiPtilde A B Q R W N θ t * B t * (leqrRiccatiHtilde A B Q R W N θ t)⁻¹ *
        ((B t)ᵀ * leqrRiccatiPtilde A B Q R W N θ t * A t) := by
  rw [leqrRiccatiP_eq_riccatiStep A B Q R W ht θ, Matrix.riccatiStep_def,
    ← leqrRiccatiHtilde_eq_lqrControlHessian]

/-- Single-step Bellman completion of squares on `EuclideanSpace` at step `t < N`. -/
theorem leqr_step_completion_of_squares {N t : ℕ} (ht : t < N) {θ : ℝ} (hR : (R t).PosDef)
    (hPtil : (leqrRiccatiPtilde A B Q R W N θ t).PosSemidef)
    (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    ⟪x, (Q t).toEuclideanLin x⟫ + ⟪u, (R t).toEuclideanLin u⟫ +
        ⟪(A t).toEuclideanLin x + (B t).toEuclideanLin u,
          (leqrRiccatiPtilde A B Q R W N θ t).toEuclideanLin
            ((A t).toEuclideanLin x + (B t).toEuclideanLin u)⟫ =
      ⟪x, (leqrRiccatiP A B Q R W N θ t).toEuclideanLin x⟫ +
        ⟪u - (leqrGain A B Q R W N θ t).toEuclideanLin x,
          (leqrRiccatiHtilde A B Q R W N θ t).toEuclideanLin
            (u - (leqrGain A B Q R W N θ t).toEuclideanLin x)⟫ := by
  simp only [inner_toEuclideanLin_eq_dotProduct_mulVec, WithLp.ofLp_add, WithLp.ofLp_sub,
    ofLp_toEuclideanLin_apply]
  rw [leqrRiccatiP_eq_riccatiStep A B Q R W ht θ, leqrRiccatiHtilde_eq_lqrControlHessian,
    leqrGain_eq_neg_lqrGain, Matrix.neg_mulVec, sub_neg_eq_add]
  exact Matrix.lqr_step_completion_of_squares (A t) (B t) (Q t) hR hPtil x.ofLp u.ofLp

/-- When `leqrRiccatiPtilde` is symmetric and `t < N`, the Schur complement of `leqrRiccatiHtilde`
in `leqrGammaBlock` equals `leqrRiccatiP`. -/
theorem schurComplement_leqrGammaBlock {N t : ℕ} (ht : t < N) {θ : ℝ}
    (hPtil : (leqrRiccatiPtilde A B Q R W N θ t).IsSymm) :
    Matrix.schurComplement (Q t + (A t)ᵀ * leqrRiccatiPtilde A B Q R W N θ t * A t)
        ((A t)ᵀ * leqrRiccatiPtilde A B Q R W N θ t * B t) (leqrRiccatiHtilde A B Q R W N θ t) =
      leqrRiccatiP A B Q R W N θ t := by
  rw [Matrix.schurComplement_eq_sub_transpose, leqrRiccatiP_of_lt A B Q R W ht θ]
  have htr : ((A t)ᵀ * leqrRiccatiPtilde A B Q R W N θ t * B t)ᵀ =
      (B t)ᵀ * leqrRiccatiPtilde A B Q R W N θ t * A t := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hPtil.eq,
      Matrix.mul_assoc]
  rw [htr]

private lemma eta_eq_sum_helper (f : ℕ → ℝ) (N : ℕ) {t : ℕ} (ht : t ≤ N) (c : ℝ) :
    Nat.rec (0 : ℝ) (fun k ηnext ↦ ηnext - c * f (N - 1 - k)) (N - t) =
      -c * ∑ k ∈ Finset.Ico t N, f k := by
  have haux : ∀ d ≤ N, Nat.rec (0 : ℝ) (fun k ηnext ↦ ηnext - c * f (N - 1 - k)) d =
      -c * ∑ k ∈ Finset.Ico (N - d) N, f k := by
    intro d hd; induction d with
    | zero => simp
    | succ d ih =>
      have ht₀ : N - (d + 1) < N := by omega
      change Nat.rec (0 : ℝ) (fun k ηnext ↦ ηnext - c * f (N - 1 - k)) d - c * f (N - 1 - d) = _
      rw [ih (by omega), show N - 1 - d = N - (d + 1) by omega,
        Finset.sum_eq_sum_Ico_succ_bot ht₀, show N - (d + 1) + 1 = N - d by omega]; ring
  have hsub : N - (N - t) = t := by omega
  simpa only [hsub] using haux (N - t) (Nat.sub_le N t)

/-- Backward scalar offset sequence $\eta_t \in \mathbb{R}$ for standard risk-sensitive LQR. -/
def leqrRiccatiEta (N : ℕ) (θ : ℝ) (t : ℕ) : ℝ :=
  Nat.rec (0 : ℝ) (fun k ηnext ↦ let s := N - 1 - k
    ηnext - (1 / (2 * θ)) * Real.log ((leqrRiccatiS A B Q R W N θ s * W s).det)) (N - t)
/-- For `N ≤ t`, `leqrRiccatiEta A B Q R W N θ t = 0`. -/
theorem leqrRiccatiEta_of_ge {N t : ℕ} (ht : N ≤ t) (θ : ℝ) :
    leqrRiccatiEta A B Q R W N θ t = 0 := by simp [leqrRiccatiEta, Nat.sub_eq_zero_of_le ht]
@[simp, grind =] lemma leqrRiccatiEta_terminal (N : ℕ) (θ : ℝ) :
    leqrRiccatiEta A B Q R W N θ N = 0 := leqrRiccatiEta_of_ge A B Q R W le_rfl θ
/-- Backward step equation for `leqrRiccatiEta` at `t < N`. -/
theorem leqrRiccatiEta_of_lt {N t : ℕ} (ht : t < N) (θ : ℝ) :
    leqrRiccatiEta A B Q R W N θ t = leqrRiccatiEta A B Q R W N θ (t + 1) -
      (1 / (2 * θ)) * Real.log ((leqrRiccatiS A B Q R W N θ t * W t).det) := by
  dsimp only [leqrRiccatiEta]; rw [show N - t = (N - (t + 1)) + 1 by omega]
  simp only [show N - 1 - (N - (t + 1)) = t by omega]
/-- Closed-form sum representation of `leqrRiccatiEta` for `t ≤ N`. -/
theorem leqrRiccatiEta_eq_sum {N t : ℕ} (ht : t ≤ N) (θ : ℝ) :
    leqrRiccatiEta A B Q R W N θ t = -(1 / (2 * θ)) *
      ∑ k ∈ Finset.Ico t N, Real.log ((leqrRiccatiS A B Q R W N θ k * W k).det) :=
  eta_eq_sum_helper (fun k ↦ Real.log ((leqrRiccatiS A B Q R W N θ k * W k).det)) N ht (1 / (2 * θ))

/-- Backward scalar offset sequence $\bar{\eta}_t \in \mathbb{R}$ for input-randomized LEQR. -/
def leqrRandEta (SigmaE : ℕ → Matrix m m ℝ) (N : ℕ) (θ : ℝ) (t : ℕ) : ℝ :=
  Nat.rec (0 : ℝ) (fun k ηnext ↦ let s := N - 1 - k
    ηnext - (1 / (2 * θ)) * Real.log ((leqrRiccatiS A B Q R W N θ s * W s).det *
      (leqrRandXi A B Q R W SigmaE N θ s * SigmaE s).det)) (N - t)
/-- For `N ≤ t`, `leqrRandEta A B Q R W SigmaE N θ t = 0`. -/
theorem leqrRandEta_of_ge (SigmaE : ℕ → Matrix m m ℝ) {N t : ℕ} (ht : N ≤ t) (θ : ℝ) :
    leqrRandEta A B Q R W SigmaE N θ t = 0 := by simp [leqrRandEta, Nat.sub_eq_zero_of_le ht]
@[simp, grind =] lemma leqrRandEta_terminal (SigmaE : ℕ → Matrix m m ℝ) (N : ℕ) (θ : ℝ) :
    leqrRandEta A B Q R W SigmaE N θ N = 0 := leqrRandEta_of_ge A B Q R W SigmaE le_rfl θ
/-- Backward step equation for `leqrRandEta` at `t < N`. -/
theorem leqrRandEta_of_lt (SigmaE : ℕ → Matrix m m ℝ) {N t : ℕ} (ht : t < N) (θ : ℝ) :
    leqrRandEta A B Q R W SigmaE N θ t = leqrRandEta A B Q R W SigmaE N θ (t + 1) -
      (1 / (2 * θ)) * Real.log ((leqrRiccatiS A B Q R W N θ t * W t).det *
        (leqrRandXi A B Q R W SigmaE N θ t * SigmaE t).det) := by
  dsimp only [leqrRandEta]; rw [show N - t = (N - (t + 1)) + 1 by omega]
  simp only [show N - 1 - (N - (t + 1)) = t by omega]
/-- Closed-form sum representation of `leqrRandEta` for `t ≤ N`. -/
theorem leqrRandEta_eq_sum (SigmaE : ℕ → Matrix m m ℝ) {N t : ℕ} (ht : t ≤ N) (θ : ℝ) :
    leqrRandEta A B Q R W SigmaE N θ t = -(1 / (2 * θ)) * ∑ k ∈ Finset.Ico t N,
      Real.log ((leqrRiccatiS A B Q R W N θ k * W k).det *
        (leqrRandXi A B Q R W SigmaE N θ k * SigmaE k).det) :=
  eta_eq_sum_helper (fun k ↦ Real.log ((leqrRiccatiS A B Q R W N θ k * W k).det *
    (leqrRandXi A B Q R W SigmaE N θ k * SigmaE k).det)) N ht (1 / (2 * θ))

/-- Difference formula
$\bar{\eta}_t - \eta_t = -\frac{1}{2\theta} \sum_{k=t}^{N-1} \log \det(\Xi_k \Sigma_k)$. -/
theorem leqrRandEta_sub_leqrRiccatiEta (SigmaE : ℕ → Matrix m m ℝ) {N t : ℕ} (ht : t ≤ N) (θ : ℝ)
    (hSW : ∀ k, t ≤ k → k < N → 0 < (leqrRiccatiS A B Q R W N θ k * W k).det)
    (hXiSigma : ∀ k, t ≤ k → k < N → 0 < (leqrRandXi A B Q R W SigmaE N θ k * SigmaE k).det) :
    leqrRandEta A B Q R W SigmaE N θ t - leqrRiccatiEta A B Q R W N θ t =
      -(1 / (2 * θ)) *
        ∑ k ∈ Finset.Ico t N, Real.log ((leqrRandXi A B Q R W SigmaE N θ k * SigmaE k).det) := by
  rw [leqrRandEta_eq_sum A B Q R W SigmaE ht θ, leqrRiccatiEta_eq_sum A B Q R W ht θ]
  have hlog_sum : ∑ k ∈ Finset.Ico t N, Real.log ((leqrRiccatiS A B Q R W N θ k * W k).det *
        (leqrRandXi A B Q R W SigmaE N θ k * SigmaE k).det) =
      (∑ k ∈ Finset.Ico t N, Real.log ((leqrRiccatiS A B Q R W N θ k * W k).det)) +
        ∑ k ∈ Finset.Ico t N, Real.log ((leqrRandXi A B Q R W SigmaE N θ k * SigmaE k).det) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk; exact Real.log_mul (hSW k hk.1 hk.2).ne' (hXiSigma k hk.1 hk.2).ne'
  rw [hlog_sum]; ring

/-- Well-definedness of the backward risk-sensitive Riccati recursion across `t < N`. -/
def IsLEQRWellDefined (N : ℕ) (θ : ℝ) : Prop :=
  ∀ t < N, IsUnit (leqrRiccatiS A B Q R W N θ t) ∧
    IsUnit (leqrRiccatiHtilde A B Q R W N θ t) ∧ 0 < (leqrRiccatiS A B Q R W N θ t * W t).det
/-- Process-noise feasibility condition $S_t = W_t^{-1} - 2\theta P_{t+1} \succ 0$ for `t < N`. -/
def IsLEQRFeasible (N : ℕ) (θ : ℝ) : Prop := ∀ t < N, (leqrRiccatiS A B Q R W N θ t).PosDef
/-- Input-randomization feasibility condition
$\Xi_t = \Sigma_t^{-1} - 2\theta \widetilde{H}_t \succ 0$ for all `t < N`. -/
def IsRandLEQRFeasible (SigmaE : ℕ → Matrix m m ℝ) (N : ℕ) (θ : ℝ) : Prop :=
  ∀ t < N, (leqrRandXi A B Q R W SigmaE N θ t).PosDef
/-- The joint feasibility set $\Theta \subseteq \mathbb{R} \setminus \{0\}$. -/
def leqrJointFeasibleSet (SigmaE : ℕ → Matrix m m ℝ) (N : ℕ) : Set ℝ :=
  {θ : ℝ | θ ≠ 0 ∧ IsLEQRWellDefined A B Q R W N θ ∧
    IsLEQRFeasible A B Q R W N θ ∧ IsRandLEQRFeasible A B Q R W SigmaE N θ}
theorem leqrJointFeasibleSet_def (SigmaE : ℕ → Matrix m m ℝ) (N : ℕ) :
    leqrJointFeasibleSet A B Q R W SigmaE N = {θ : ℝ | θ ≠ 0 ∧ IsLEQRWellDefined A B Q R W N θ ∧
      IsLEQRFeasible A B Q R W N θ ∧ IsRandLEQRFeasible A B Q R W SigmaE N θ} := rfl
end RiccatiDefs

section FeasibilityProps
variable {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ}
  {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ} {SigmaE : ℕ → Matrix m m ℝ} {N : ℕ} {θ : ℝ}

@[simp, grind =] lemma isLEQRWellDefined_iff : IsLEQRWellDefined A B Q R W N θ ↔ ∀ t < N,
    IsUnit (leqrRiccatiS A B Q R W N θ t) ∧ IsUnit (leqrRiccatiHtilde A B Q R W N θ t) ∧
      0 < (leqrRiccatiS A B Q R W N θ t * W t).det := Iff.rfl
@[simp, grind =] lemma isLEQRFeasible_iff :
    IsLEQRFeasible A B Q R W N θ ↔ ∀ t < N, (leqrRiccatiS A B Q R W N θ t).PosDef := Iff.rfl
@[simp, grind =] lemma isRandLEQRFeasible_iff : IsRandLEQRFeasible A B Q R W SigmaE N θ ↔
    ∀ t < N, (leqrRandXi A B Q R W SigmaE N θ t).PosDef := Iff.rfl
@[simp, grind =] lemma mem_leqrJointFeasibleSet_iff :
    θ ∈ leqrJointFeasibleSet A B Q R W SigmaE N ↔ θ ≠ 0 ∧ IsLEQRWellDefined A B Q R W N θ ∧
      IsLEQRFeasible A B Q R W N θ ∧ IsRandLEQRFeasible A B Q R W SigmaE N θ := Iff.rfl

/-- Under standing weight and covariance positivity, `IsLEQRFeasible` implies `IsLEQRWellDefined`,
positive semidefiniteness of `P_t` and `P̃_{t+1}`, and positive definiteness of `H̃_t`. -/
theorem isLEQRWellDefined_and_posSemidef_of_isLEQRFeasible
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) (hfeas : IsLEQRFeasible A B Q R W N θ) :
    IsLEQRWellDefined A B Q R W N θ ∧ (∀ t ≤ N, (leqrRiccatiP A B Q R W N θ t).PosSemidef) ∧
      (∀ t < N, (leqrRiccatiPtilde A B Q R W N θ t).PosSemidef) ∧
      (∀ t < N, (leqrRiccatiHtilde A B Q R W N θ t).PosDef) := by
  have hP : ∀ k ≤ N, (leqrRiccatiP A B Q R W N θ (N - k)).PosSemidef := by
    intro k hk; induction k with
    | zero => rw [Nat.sub_zero, leqrRiccatiP_terminal]; exact hQ N le_rfl
    | succ k ih =>
      set t := N - (k + 1); have ht_lt : t < N := by omega
      have hPnext : (leqrRiccatiP A B Q R W N θ (t + 1)).PosSemidef := by
        rw [show t + 1 = N - k by omega]; exact ih (by omega)
      rw [leqrRiccatiP_eq_riccatiStep A B Q R W ht_lt θ]
      exact Matrix.posSemidef_riccatiStep (A t) (B t) (hQ t ht_lt.le) (hR t ht_lt)
        (posSemidef_leqrTiltedMatrix hPnext (hW t ht_lt) (hfeas t ht_lt))
  have hP_all : ∀ t ≤ N, (leqrRiccatiP A B Q R W N θ t).PosSemidef := fun t ht ↦ by
    have hsub : N - (N - t) = t := by omega
    rw [← hsub]; exact hP (N - t) (Nat.sub_le N t)
  have hPtil_all : ∀ t < N, (leqrRiccatiPtilde A B Q R W N θ t).PosSemidef := fun t ht ↦
    posSemidef_leqrTiltedMatrix (hP_all (t + 1) ht) (hW t ht) (hfeas t ht)
  have hH_all : ∀ t < N, (leqrRiccatiHtilde A B Q R W N θ t).PosDef := fun t ht ↦ by
    rw [leqrRiccatiHtilde_eq_lqrControlHessian]
    exact Matrix.posDef_lqrControlHessian (B t) (hR t ht) (hPtil_all t ht)
  exact ⟨fun t ht ↦ ⟨(hfeas t ht).isUnit, (hH_all t ht).isUnit,
    det_leqrPrecisionPencil_mul_pos (hW t ht) (hfeas t ht)⟩, hP_all, hPtil_all, hH_all⟩

/-- Strict positive definiteness of `leqrRandGtilde` under joint feasibility. -/
theorem posDef_leqrRandGtilde_of_feasible
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) (hSigma : ∀ k < N, (SigmaE k).PosDef)
    (hS : IsLEQRFeasible A B Q R W N θ) (hXi : IsRandLEQRFeasible A B Q R W SigmaE N θ)
    {t : ℕ} (ht : t < N) : (leqrRandGtilde A B Q R W SigmaE N θ t).PosDef :=
  posDef_leqrTiltedMatrix
    ((isLEQRWellDefined_and_posSemidef_of_isLEQRFeasible hQ hR hW hS).2.2.2 t ht)
    (hSigma t ht) (hXi t ht)

/-- Unconditional feasibility of `IsLEQRFeasible` in the risk-seeking regime `θ < 0`. -/
theorem isLEQRFeasible_of_neg (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) (hθ : θ < 0) : IsLEQRFeasible A B Q R W N θ := by
  have hback : ∀ k ≤ N, (leqrRiccatiP A B Q R W N θ (N - k)).PosSemidef ∧
      (∀ t, N - k ≤ t → t < N → (leqrRiccatiS A B Q R W N θ t).PosDef) := by
    intro k hk; induction k with
    | zero =>
      refine ⟨?_, fun t ht₁ ht₂ ↦ by omega⟩
      rw [Nat.sub_zero, leqrRiccatiP_terminal]; exact hQ N le_rfl
    | succ k ih =>
      set t₀ := N - (k + 1); have ht₀_lt : t₀ < N := by omega
      have hPnext : (leqrRiccatiP A B Q R W N θ (t₀ + 1)).PosSemidef := by
        rw [show t₀ + 1 = N - k by omega]; exact (ih (by omega)).1
      have hSt₀ : (leqrRiccatiS A B Q R W N θ t₀).PosDef :=
        posDef_leqrPrecisionPencil_of_neg (hW t₀ ht₀_lt) hPnext hθ
      have hPt₀ : (leqrRiccatiP A B Q R W N θ t₀).PosSemidef := by
        rw [leqrRiccatiP_eq_riccatiStep A B Q R W ht₀_lt θ]
        exact Matrix.posSemidef_riccatiStep (A t₀) (B t₀) (hQ t₀ ht₀_lt.le) (hR t₀ ht₀_lt)
          (posSemidef_leqrTiltedMatrix hPnext (hW t₀ ht₀_lt) hSt₀)
      refine ⟨hPt₀, fun t ht₁ ht₂ ↦ ?_⟩
      rcases eq_or_lt_of_le ht₁ with rfl | hgt; exacts [hSt₀, (ih (by omega)).2 t (by omega) ht₂]
  intro t ht; exact (hback N le_rfl).2 t (by omega) ht

/-- Unconditional feasibility of `IsRandLEQRFeasible` in the risk-seeking regime `θ < 0`. -/
theorem isRandLEQRFeasible_of_neg (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) (hSigma : ∀ k < N, (SigmaE k).PosDef) (hθ : θ < 0) :
    IsRandLEQRFeasible A B Q R W SigmaE N θ :=
  fun t ht ↦ posDef_leqrPrecisionPencil_of_neg (hSigma t ht)
    ((isLEQRWellDefined_and_posSemidef_of_isLEQRFeasible hQ hR hW
      (isLEQRFeasible_of_neg hQ hR hW hθ)).2.2.2 t ht).posSemidef hθ

/-- Membership of every `θ < 0` in `leqrJointFeasibleSet` under standing positivity. -/
theorem mem_leqrJointFeasibleSet_of_neg (hQ : ∀ k ≤ N, (Q k).PosSemidef)
    (hR : ∀ k < N, (R k).PosDef) (hW : ∀ k < N, (W k).PosDef)
    (hSigma : ∀ k < N, (SigmaE k).PosDef) (hθ : θ < 0) :
    θ ∈ leqrJointFeasibleSet A B Q R W SigmaE N := by
  have hS : IsLEQRFeasible A B Q R W N θ := isLEQRFeasible_of_neg hQ hR hW hθ
  exact ⟨hθ.ne, (isLEQRWellDefined_and_posSemidef_of_isLEQRFeasible hQ hR hW hS).1, hS,
    isRandLEQRFeasible_of_neg hQ hR hW hSigma hθ⟩
end FeasibilityProps
end RiccatiAndFeasibility

end Papers.arxiv_2609_02363
