module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umesh Vaidya, "Discovering the
   Kalman-Bucy-Koopman Filter", arXiv:2606.30487v1, https://arxiv.org/abs/2606.30487. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2606_30487.KBKHessianAndLTI
public import Papers.arxiv_2606_30487.LiftedKMDBounds
public import Papers.arxiv_2606_30487.PathIntegralEigenfunctions

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Analytical Examples and Section V Simulation Models

Formalization of Section V (*Simulation Results*, lines 1642–2435) of Umesh Vaidya,
*"Discovering the Kalman-Bucy-Koopman Filter"* (`arXiv:2606.30487v1`):

* **Example 1 (lines 1677–1718)**: 2D nonlinear system `ex1Drift`, global closed-form flow
  `ex1Flow`, exact principal Koopman eigenfunctions `ex1Phi` with corrected coefficient
  `ex1CorrectedCoeff = (ρ² - μ) c / (μ - 2 ρ)`, disproof of the paper's printed coefficient
  `ex1PaperCoeff = (μ - ρ²) c / (μ - 2 ρ)` (`erratum_example1_eigenfunction_sign`), failure of
  the unlifted output spanning assumption (`ex1_not_in_principal_span`, contradicting line 1677),
  3D KMD lifted representation (`ex1LiftPhi`, `ex1LamBar`, `ex1CBar`), invertible Jacobian, and
  explicit state-dependent `kbkHessian`.
* **Example 2 (lines 1935–2161)**: 3D quadrotor vertical dynamics `quadrotorDrift`, excitation
  signal `quadrotorExcitation`, saturating output `quadrotorOutput`, positive-definite noise
  covariances `R_quad` and `Q_quad`, exact characteristic factorization and `IsHurwitzStable` of
  the origin linearization `quadrotorA`, integrability and Riemann quadrature `quadrotorHQuad` of
  `quadrotorH`, and exact path-integral Koopman eigenfunctions `quadrotorPhi` for any global flow
  along with the exponential mode `φ₃(x) = ξ`.
* **Example 3 (lines 2338–2425)**: lateral–yaw vehicle dynamics with Pacejka tire forces
  `pacejkaForce`, steering input `vehicleSteering`, static normal-load conservation
  (`vehicleNormalLoadF_add_R`), positive-definite measurement covariance `Q_vehicle`, zero-steering
  equilibria, scaling linearity in the tire–road friction coefficient `μ`, and disproof of the
  printed normal-load numbers (`8829 N` and `6622 N` under `m = 1500 kg`) in
  `erratum_example3_normal_loads`.

## Source correspondence

Corresponds to `NonlinearEstimation.tex`, Section V: Example 1
(Eqs. (86)–(87), lines 1677–1756), Example 2
(Eqs. (88)–(90), lines 1935–2160), and
Example 3 (Eqs. (91)–(93), lines 2338–2425).

## Formalization Notes

* Lines 1677 & 1683 (Example 1): line 1683 prints `d = (\mu - \rho^2) c / (\mu - 2\rho)` instead
  of `d = (\rho^2 - \mu) c / (\mu - 2\rho)` (disproved in `erratum_example1_eigenfunction_sign`);
  line 1677 prose claims Assumption 3 holds while lines 1700–1703 note it
  fails for Eq. (87) (proved in `ex1_not_in_principal_span`).
* Lines 2379–2380 (Example 3): under `m = 1500`, `g = 9.81`, `l_f = 1.2`, `l_r = 1.6`, the
  formulas yield `F_{z,f} = 58860/7 ≠ 8829` and `F_{z,r} = 44145/7 ≠ 6622` (proved in
  `erratum_example3_normal_loads`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Gradient InnerProductSpace Matrix

namespace Papers.arxiv_2606_30487

private noncomputable def coordCLM (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toContinuousLinearMap

private lemma coordCLM_apply {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    coordCLM n i x = x.ofLp i := rfl

private lemma hasFDerivAt_coord {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp i) (coordCLM n i) x :=
  (coordCLM n i).hasFDerivAt

private lemma hasFDerivAt_toLp {n m : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {L : Fin m → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hg : ∀ i : Fin m, HasFDerivAt (g i) (L i) x) :
    HasFDerivAt (fun y ↦ WithLp.toLp 2 (fun i ↦ g i y))
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi L)) x :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp
    x (hasFDerivAt_pi.mpr hg)

private lemma posDef_diagonal_of_pos {d : ℕ} {v : Fin d → ℝ} (hv : ∀ i, 0 < v i) :
    (Matrix.diagonal v).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; by_cases hij : i = j <;> simp [hij, Ne.symm], fun x hx ↦ ?_⟩
  have hdot : star x ⬝ᵥ (Matrix.diagonal v *ᵥ x) = ∑ i : Fin d, v i * x i ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdot]
  have hne : ∃ i : Fin d, x i ≠ 0 := by
    by_contra h0; push Not at h0; exact hx (funext h0)
  obtain ⟨i₀, hi₀⟩ := hne
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hv i).le (sq_nonneg _))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (hv i₀) (sq_pos_of_ne_zero hi₀)⟩

/-! ### Example 1: Analytical 2D System (`NonlinearEstimation.tex:1677–1718`) -/

section Example1

/-- Drift vector field of Example 1 (`eq:example1`, lines 1679–1680):
`f(x₁, x₂) = (ρ x₁, μ x₂ - (ρ² - μ) c x₁²)`. -/
def ex1Drift (ρ μ c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![ρ * x.ofLp 0, μ * x.ofLp 1 - (ρ ^ 2 - μ) * c * x.ofLp 0 ^ 2]

@[simp, grind =]
theorem ex1Drift_apply (ρ μ c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ex1Drift ρ μ c x =
      WithLp.toLp 2 ![ρ * x.ofLp 0, μ * x.ofLp 1 - (ρ ^ 2 - μ) * c * x.ofLp 0 ^ 2] := rfl

/-- Corrected second-component eigenfunction coefficient `d = (ρ² - μ) c / (μ - 2 ρ)`. -/
noncomputable def ex1CorrectedCoeff (ρ μ c : ℝ) : ℝ := ((ρ ^ 2 - μ) * c) / (μ - 2 * ρ)

/-- Paper's printed second-component eigenfunction coefficient `d = (μ - ρ²) c / (μ - 2 ρ)`
(line 1683). -/
noncomputable def ex1PaperCoeff (ρ μ c : ℝ) : ℝ := ((μ - ρ ^ 2) * c) / (μ - 2 * ρ)

/-- Principal Koopman eigenfunction map `Φ(x₁, x₂) = (x₁, x₂ - d x₁²)` (lines 1685–1694). -/
def ex1Phi (d : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x.ofLp 0, x.ofLp 1 - d * x.ofLp 0 ^ 2]

@[simp, grind =]
theorem ex1Phi_apply (d : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ex1Phi d x = WithLp.toLp 2 ![x.ofLp 0, x.ofLp 1 - d * x.ofLp 0 ^ 2] := rfl

/-- Diagonal eigenvalue matrix `Λ = diag(ρ, μ)` of Example 1 (line 1698). -/
def ex1Lambda (ρ μ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![ρ, μ]

/-- Explicit global autonomous flow `s_t(x)` of `ex1Drift ρ μ c` for `μ ≠ 2 ρ`. -/
noncomputable def ex1Flow (ρ μ c t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.exp (ρ * t) * x.ofLp 0, Real.exp (μ * t) * x.ofLp 1 +
    ex1CorrectedCoeff ρ μ c * (Real.exp (2 * ρ * t) - Real.exp (μ * t)) * x.ofLp 0 ^ 2]

/-- Output map `h(x) = x₂ - d x₁² + x₁²` of Example 1 (`eq:example1output`, line 1681). -/
def ex1Output (d : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![x.ofLp 1 - d * x.ofLp 0 ^ 2 + x.ofLp 0 ^ 2]

/-- Auxiliary lifting map `q₁(z) = (z₁²)` for Example 1 (lines 1702–1703). -/
def ex1LiftQ1 (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![z.ofLp 0 ^ 2]

/-- 3D lifted Koopman eigenfunction map `ΦBar = (ϕ₁, ϕ₂, ϕ₁²)` (line 1703). -/
def ex1LiftPhi (d : ℝ) : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
  blockLift (ex1Phi d) ex1LiftQ1

/-- Lifted output matrix `CBar = [0, 1, 1]` (line 1717). -/
def ex1CBar : Matrix (Fin 1) (Fin 3) ℝ := !![0, 1, 1]

/-- Lifted diagonal eigenvalue matrix `ΛBar = diag(ρ, μ, 2 ρ)` (line 1717). -/
def ex1LamBar (ρ μ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![ρ, μ, 2 * ρ]

/-- Process noise covariance `R = 10⁻⁴ I₂` for Example 1 (line 1708). -/
noncomputable def ex1R : Matrix (Fin 2) (Fin 2) ℝ :=
  ((10 : ℝ)⁻¹ ^ 4) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Measurement noise covariance `Q = 10⁻¹` for Example 1 (line 1709). -/
noncomputable def ex1Q : Matrix (Fin 1) (Fin 1) ℝ := !![(10 : ℝ)⁻¹]

theorem ex1R_posDef : ex1R.PosDef := by
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal (fun _ ↦ 1) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hsmul : ex1R = Matrix.diagonal (fun _ : Fin 2 ↦ (10 : ℝ)⁻¹ ^ 4) := by
    rw [ex1R, h1]; ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hsmul]; exact posDef_diagonal_of_pos fun _ ↦ by norm_num

theorem ex1Q_posDef : ex1Q.PosDef := by
  have hdiag : ex1Q = Matrix.diagonal (fun _ : Fin 1 ↦ (10 : ℝ)⁻¹) := by
    ext i j; fin_cases i; fin_cases j; simp [ex1Q]
  rw [hdiag]; exact posDef_diagonal_of_pos fun _ ↦ by norm_num

private lemma ex1Phi_comp1_fderiv (d : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (ex1Phi d y).ofLp 1)
      (coordCLM 2 1 - (2 * d * x.ofLp 0) • coordCLM 2 0) x := by
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 0 ^ 2)
      ((2 * x.ofLp 0) • coordCLM 2 0) x := by
    refine ((hasFDerivAt_coord 0 x).pow 2).congr_fderiv ?_; ext v; simp [mul_assoc]
  refine ((hasFDerivAt_coord 1 x).sub (hsq.const_mul d)).congr_fderiv ?_; ext v; simp; ring

private lemma ex1Phi_fderiv (d : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (ex1Phi d)
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi
          ![coordCLM 2 0, coordCLM 2 1 - (2 * d * x.ofLp 0) • coordCLM 2 0])) x := by
  let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
    ![fun y ↦ y.ofLp 0, fun y ↦ (ex1Phi d y).ofLp 1]
  have heq : ex1Phi d = fun y ↦ WithLp.toLp 2 (fun i ↦ g i y) := by
    ext y i; fin_cases i <;> rfl
  rw [heq]
  refine hasFDerivAt_toLp fun i ↦ ?_; fin_cases i
  · exact hasFDerivAt_coord 0 x
  · exact ex1Phi_comp1_fderiv d x

/-- Exact Jacobian matrix and global invertibility of `ex1Phi d` (`det J_Φ(x) = 1`). -/
theorem ex1_jacobianMatrix (d : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    jacobianMatrix (ex1Phi d) x = !![1, 0; -2 * d * x.ofLp 0, 1] := by
  ext i j
  rw [jacobianMatrix_apply, (ex1Phi_fderiv d x).fderiv]
  fin_cases i <;> fin_cases j <;> simp [coordCLM_apply, EuclideanSpace.single]

theorem ex1_invertible_jacobian (d : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    IsUnit (jacobianMatrix (ex1Phi d) x) := by
  rw [Matrix.isUnit_iff_isUnit_det, ex1_jacobianMatrix, Matrix.det_fin_two]; norm_num

/-- `ex1Flow ρ μ c` is a global autonomous flow of `ex1Drift ρ μ c` whenever `μ ≠ 2 ρ`. -/
theorem ex1_isFlowOf {ρ μ c : ℝ} (hres : μ ≠ 2 * ρ) :
    IsFlowOf (ex1Drift ρ μ c) (ex1Flow ρ μ c) := by
  rw [isFlowOf_iff]
  refine ⟨fun x ↦ ?_, fun t₁ t₂ x ↦ ?_, fun t x ↦ ?_⟩
  · ext i; fin_cases i <;> simp [ex1Flow]
  · ext i; fin_cases i
    · change Real.exp (ρ * (t₁ + t₂)) * x.ofLp 0 =
          Real.exp (ρ * t₁) * (Real.exp (ρ * t₂) * x.ofLp 0)
      rw [mul_add, Real.exp_add]; ring
    · change Real.exp (μ * (t₁ + t₂)) * x.ofLp 1 +
          ex1CorrectedCoeff ρ μ c * (Real.exp (2 * ρ * (t₁ + t₂)) - Real.exp (μ * (t₁ + t₂))) *
            x.ofLp 0 ^ 2 =
          Real.exp (μ * t₁) * (Real.exp (μ * t₂) * x.ofLp 1 +
            ex1CorrectedCoeff ρ μ c * (Real.exp (2 * ρ * t₂) - Real.exp (μ * t₂)) * x.ofLp 0 ^ 2) +
          ex1CorrectedCoeff ρ μ c * (Real.exp (2 * ρ * t₁) - Real.exp (μ * t₁)) *
            (Real.exp (ρ * t₂) * x.ofLp 0) ^ 2
      have h2r : 2 * ρ * (t₁ + t₂) = 2 * ρ * t₁ + 2 * ρ * t₂ := by ring
      have hm : μ * (t₁ + t₂) = μ * t₁ + μ * t₂ := by ring
      have hsq : Real.exp (ρ * t₂) ^ 2 = Real.exp (2 * ρ * t₂) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [h2r, hm, Real.exp_add, Real.exp_add, mul_pow, hsq]; ring
  · let g : Fin 2 → ℝ → ℝ :=
      ![fun τ ↦ Real.exp (ρ * τ) * x.ofLp 0,
        fun τ ↦ Real.exp (μ * τ) * x.ofLp 1 +
          ex1CorrectedCoeff ρ μ c * (Real.exp (2 * ρ * τ) - Real.exp (μ * τ)) * x.ofLp 0 ^ 2]
    have hcomp : (fun τ ↦ ex1Flow ρ μ c τ x) =
        ⇑(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap ∘
          (fun τ i ↦ g i τ) := by
      ext τ i; fin_cases i <;> rfl
    have hg0 : HasDerivAt (g 0) (ρ * (Real.exp (ρ * t) * x.ofLp 0)) t := by
      refine (((Real.hasDerivAt_exp (ρ * t)).comp t
        ((hasDerivAt_id t).const_mul ρ)).mul_const (x.ofLp 0)).congr_deriv ?_
      dsimp only [Function.comp_def, id_eq]; ring
    have hcoeff : ex1CorrectedCoeff ρ μ c * (μ - 2 * ρ) = (ρ ^ 2 - μ) * c := by
      rw [ex1CorrectedCoeff, div_mul_cancel₀ _ (sub_ne_zero.mpr hres)]
    have hg1 : HasDerivAt (g 1) (μ * (g 1 t) - (ρ ^ 2 - μ) * c * (g 0 t) ^ 2) t := by
      have hd1 := ((Real.hasDerivAt_exp (μ * t)).comp t
        ((hasDerivAt_id t).const_mul μ)).mul_const (x.ofLp 1)
      have hd2 := ((Real.hasDerivAt_exp (2 * ρ * t)).comp t
        ((hasDerivAt_id t).const_mul (2 * ρ))).sub
        ((Real.hasDerivAt_exp (μ * t)).comp t ((hasDerivAt_id t).const_mul μ))
      have hd3 := (hd2.const_mul (ex1CorrectedCoeff ρ μ c)).mul_const (x.ofLp 0 ^ 2)
      refine (hd1.add hd3).congr_deriv ?_
      dsimp only [g, Function.comp_def, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h2exp : Real.exp (2 * ρ * t) = (Real.exp (ρ * t)) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [h2exp]
      linear_combination -(x.ofLp 0 ^ 2 * Real.exp (ρ * t) ^ 2) * hcoeff
    have hpi : HasDerivAt (fun τ i ↦ g i τ) ![ρ * (Real.exp (ρ * t) * x.ofLp 0),
        μ * (g 1 t) - (ρ ^ 2 - μ) * c * (g 0 t) ^ 2] t := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · exact hg0
      · exact hg1
    have hfinal :=
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt
        ).comp_hasDerivAt t hpi
    rw [← hcomp] at hfinal
    refine hfinal.congr_deriv ?_; ext i; fin_cases i <;> rfl

/-- Exact characterization: `ex1Phi d` satisfies the principal Koopman eigenfunction PDE for
`ex1Drift ρ μ c` and `ex1Lambda ρ μ` iff `d = ex1CorrectedCoeff ρ μ c`. -/
theorem ex1_isKoopmanPrincipalEigOn_iff {ρ μ c d : ℝ} (hres : μ ≠ 2 * ρ) :
    IsKoopmanPrincipalEigOn (ex1Drift ρ μ c) Set.univ (ex1Lambda ρ μ) (ex1Phi d) ↔
      d = ex1CorrectedCoeff ρ μ c := by
  have hfd_all : ∀ x, DifferentiableAt ℝ (ex1Phi d) x ∧
      fderiv ℝ (ex1Phi d) x (ex1Drift ρ μ c x) =
        WithLp.toLp 2 ![ρ * x.ofLp 0,
          μ * x.ofLp 1 - (2 * d * ρ + (ρ ^ 2 - μ) * c) * x.ofLp 0 ^ 2] := fun x ↦ by
    refine ⟨(ex1Phi_fderiv d x).differentiableAt, ?_⟩
    rw [(ex1Phi_fderiv d x).fderiv]
    ext i; fin_cases i
    · simp [coordCLM_apply, ex1Drift]
    · simp [coordCLM_apply, ex1Drift]; ring
  constructor
  · intro heig
    have h10 := (heig (WithLp.toLp 2 ![1, 0]) (mem_univ _)).2
    rw [(hfd_all _).2] at h10
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h10
    simp only [ex1Lambda, matCLM_ofLp, ex1Phi_apply, Matrix.mulVec_diagonal,
      Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero, zero_sub, one_pow, mul_one] at hcoord
    rw [ex1CorrectedCoeff, eq_div_iff (sub_ne_zero.mpr hres)]; linarith
  · rintro rfl x _
    refine ⟨(hfd_all x).1, ?_⟩
    rw [(hfd_all x).2]
    have hcoeff : ex1CorrectedCoeff ρ μ c * (μ - 2 * ρ) = (ρ ^ 2 - μ) * c := by
      rw [ex1CorrectedCoeff, div_mul_cancel₀ _ (sub_ne_zero.mpr hres)]
    ext i; fin_cases i
    · simp [ex1Lambda, matCLM_ofLp, Matrix.mulVec_diagonal]
    · change μ * x.ofLp 1 - (2 * ex1CorrectedCoeff ρ μ c * ρ + (ρ ^ 2 - μ) * c) * x.ofLp 0 ^ 2 =
        ((matCLM (Matrix.diagonal ![ρ, μ])) (ex1Phi (ex1CorrectedCoeff ρ μ c) x)).ofLp
          (Fin.mk 1 (by decide))
      rw [matCLM_ofLp, Matrix.mulVec_diagonal]
      change μ * x.ofLp 1 - (2 * ex1CorrectedCoeff ρ μ c * ρ + (ρ ^ 2 - μ) * c) * x.ofLp 0 ^ 2 =
        μ * (x.ofLp 1 - ex1CorrectedCoeff ρ μ c * x.ofLp 0 ^ 2)
      linear_combination x.ofLp 0 ^ 2 * hcoeff

/-- Each coordinate of `ex1Phi (ex1CorrectedCoeff ρ μ c)` is a Koopman operator eigenfunction
along `ex1Flow ρ μ c`. -/
theorem ex1_isKoopmanEigenfunctionOn {ρ μ c : ℝ} (hres : μ ≠ 2 * ρ) :
    IsKoopmanEigenfunctionOn (ex1Flow ρ μ c) Set.univ ρ
        (fun x ↦ (ex1Phi (ex1CorrectedCoeff ρ μ c) x).ofLp 0) ∧
      IsKoopmanEigenfunctionOn (ex1Flow ρ μ c) Set.univ μ
        (fun x ↦ (ex1Phi (ex1CorrectedCoeff ρ μ c) x).ofLp 1) := by
  have heig : IsKoopmanPrincipalEigOn (ex1Drift ρ μ c) Set.univ (ex1Lambda ρ μ)
      (ex1Phi (ex1CorrectedCoeff ρ μ c)) :=
    (ex1_isKoopmanPrincipalEigOn_iff hres).mpr rfl
  rw [ex1Lambda, isKoopmanPrincipalEigOn_diagonal_iff] at heig
  have hflow := ex1_isFlowOf (c := c) hres
  exact ⟨(heig 0).isKoopmanEigenfunctionOn hflow, (heig 1).isKoopmanEigenfunctionOn hflow⟩

/-- **Erratum 7 disproof (Example 1, Eqs. (86)–(87), line 1683)**: at the paper's parameters
`ρ = -0.1, μ = -0.3, c = 1`, `ex1PaperCoeff = 3.1` fails the Koopman principal eigenfunction
PDE, whereas `ex1CorrectedCoeff = -3.1` satisfies it. -/
theorem erratum_example1_eigenfunction_sign :
    let ρ : ℝ := -0.1
    let μ : ℝ := -0.3
    let c : ℝ := 1
    ex1PaperCoeff ρ μ c = 3.1 ∧
      ex1CorrectedCoeff ρ μ c = -3.1 ∧
      ¬ IsKoopmanPrincipalEigOn (ex1Drift ρ μ c) Set.univ (ex1Lambda ρ μ)
          (ex1Phi (ex1PaperCoeff ρ μ c)) ∧
      IsKoopmanPrincipalEigOn (ex1Drift ρ μ c) Set.univ (ex1Lambda ρ μ)
          (ex1Phi (ex1CorrectedCoeff ρ μ c)) := by
  intro ρ μ c
  have hres : μ ≠ 2 * ρ := by norm_num [ρ, μ]
  have hp : ex1PaperCoeff ρ μ c = 3.1 := by simp only [ex1PaperCoeff, ρ, μ, c]; norm_num
  have hc : ex1CorrectedCoeff ρ μ c = -3.1 := by simp only [ex1CorrectedCoeff, ρ, μ, c]; norm_num
  have hne : ex1PaperCoeff ρ μ c ≠ ex1CorrectedCoeff ρ μ c := by rw [hp, hc]; norm_num
  refine ⟨hp, hc, ?_, (ex1_isKoopmanPrincipalEigOn_iff hres).mpr rfl⟩
  rw [ex1_isKoopmanPrincipalEigOn_iff hres]; exact hne

/-- Unlifted output `ex1Output d` is never in the span of `ex1Phi d` (contradicting line 1677,
confirming line 1700). -/
theorem ex1_not_in_principal_span (d : ℝ) (C : Matrix (Fin 1) (Fin 2) ℝ) :
    ¬ IsInEigenfunctionSpanOn (ex1Phi d) (ex1Output d) Set.univ C := by
  intro hspan
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0)
    (hspan (WithLp.toLp 2 ![1, d]) (mem_univ _))
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0)
    (hspan (WithLp.toLp 2 ![-1, d]) (mem_univ _))
  simp only [ex1Output, matCLM_ofLp, ex1Phi_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one, sub_self, mul_zero, add_zero,
    neg_one_sq] at h1 h2
  linarith

/-- Example 1 KMD lifting: `ex1Output d` lies exactly in the span of `ex1LiftPhi d` via `ex1CBar`,
and for `d = ex1CorrectedCoeff ρ μ c` (`μ ≠ 2 ρ`), `ex1LiftPhi d` satisfies the 3D eigenfunction
PDE with `ex1LamBar ρ μ`. -/
theorem ex1_lifted_span_and_eig {ρ μ c : ℝ} (hres : μ ≠ 2 * ρ) (d : ℝ) :
    (∀ x, ex1Output d x = matCLM ex1CBar (ex1LiftPhi d x)) ∧
      (∀ x, DifferentiableAt ℝ (ex1LiftPhi (ex1CorrectedCoeff ρ μ c)) x ∧
        fderiv ℝ (ex1LiftPhi (ex1CorrectedCoeff ρ μ c)) x (ex1Drift ρ μ c x) =
          matCLM (ex1LamBar ρ μ) (ex1LiftPhi (ex1CorrectedCoeff ρ μ c) x)) := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · ext i; fin_cases i
    rw [ex1LiftPhi, blockLift_apply, ex1CBar, matCLM_ofLp, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
    change x.ofLp 1 - d * x.ofLp 0 ^ 2 + x.ofLp 0 ^ 2 =
      0 * (blockPairCLM (ex1Phi d x, ex1LiftQ1 (ex1Phi d x))).ofLp (Fin.castAdd 1 0) +
      1 * (blockPairCLM (ex1Phi d x, ex1LiftQ1 (ex1Phi d x))).ofLp (Fin.castAdd 1 1) +
      1 * (blockPairCLM (ex1Phi d x, ex1LiftQ1 (ex1Phi d x))).ofLp (Fin.natAdd 2 0)
    rw [blockPairCLM_ofLp_castAdd, blockPairCLM_ofLp_castAdd, blockPairCLM_ofLp_natAdd]
    change x.ofLp 1 - d * x.ofLp 0 ^ 2 + x.ofLp 0 ^ 2 =
      0 * x.ofLp 0 + 1 * (x.ofLp 1 - d * x.ofLp 0 ^ 2) + 1 * (x.ofLp 0 ^ 2)
    ring
  · set d₀ := ex1CorrectedCoeff ρ μ c
    have heig : IsKoopmanPrincipalEigOn (ex1Drift ρ μ c) Set.univ (ex1Lambda ρ μ) (ex1Phi d₀) :=
      (ex1_isKoopmanPrincipalEigOn_iff hres).mpr rfl
    rw [ex1Lambda, isKoopmanPrincipalEigOn_diagonal_iff] at heig
    have hq_gen : IsKoopmanGenEigenfunctionOn (ex1Drift ρ μ c) Set.univ (2 * ρ)
        (fun y ↦ (ex1Phi d₀ y).ofLp 0 ^ 2) := by
      have hp := isKoopmanGenEigenfunctionOn_koopmanMonomial (𝕜 := ℝ)
        (f := ex1Drift ρ μ c) (Ω := Set.univ) (lam := ![ρ, μ])
        (ϕ := fun i y ↦ (ex1Phi d₀ y).ofLp i) (fun i ↦ heig i) ![2, 0]
      have hev : (∑ i : Fin 2, ((![2, 0] : Fin 2 → ℕ) i : ℝ) * (![ρ, μ] : Fin 2 → ℝ) i) =
          2 * ρ := by simp [Fin.sum_univ_two]
      have hfn : koopmanMonomial (𝕜 := ℝ) (fun i y ↦ (ex1Phi d₀ y).ofLp i) ![2, 0] =
          fun y ↦ (ex1Phi d₀ y).ofLp 0 ^ 2 := by ext y; simp [koopmanMonomial_apply]
      rwa [hev, hfn] at hp
    have hcomp_eig : ∀ k : Fin 3,
        IsKoopmanGenEigenfunctionOn (ex1Drift ρ μ c) Set.univ
          ((![ρ, μ, 2 * ρ] : Fin 3 → ℝ) k) (fun y ↦ (ex1LiftPhi d₀ y).ofLp k) := by
      intro k; fin_cases k
      · exact heig 0
      · exact heig 1
      · intro y hy
        have heq : (fun z ↦ (ex1LiftPhi d₀ z).ofLp (Fin.natAdd 2 (0 : Fin 1))) =
            fun z ↦ (ex1Phi d₀ z).ofLp 0 ^ 2 := by
          ext z; rw [ex1LiftPhi, blockLift_apply, blockPairCLM_ofLp_natAdd]; rfl
        change DifferentiableAt ℝ (fun z ↦ (ex1LiftPhi d₀ z).ofLp (Fin.natAdd 2 (0 : Fin 1))) y ∧
          koopmanGen (ex1Drift ρ μ c)
            (fun z ↦ (ex1LiftPhi d₀ z).ofLp (Fin.natAdd 2 (0 : Fin 1))) y =
            (2 * ρ) * (ex1LiftPhi d₀ y).ofLp (Fin.natAdd 2 (0 : Fin 1))
        rw [heq]; exact hq_gen y hy
    have hdiff : DifferentiableAt ℝ (ex1LiftPhi d₀) x :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.differentiableAt.comp x
        (differentiableAt_pi.mpr fun k ↦ (hcomp_eig k x (mem_univ x)).1)
    refine ⟨hdiff, ?_⟩; ext k
    have hp : HasFDerivAt (fun y ↦ (ex1LiftPhi d₀ y).ofLp k)
        ((coordCLM 3 k).comp (fderiv ℝ (ex1LiftPhi d₀) x)) x :=
      (coordCLM 3 k).hasFDerivAt.comp x hdiff.hasFDerivAt
    have hk := (hcomp_eig k x (mem_univ x)).2
    rw [koopmanGen_apply, hp.fderiv, ContinuousLinearMap.comp_apply] at hk
    simpa [coordCLM_apply, ex1LamBar, matCLM_ofLp, Matrix.mulVec_diagonal] using hk

/-- Explicit nonlinear KBK Hessian `Π_Φ(x, t)` for Example 1 (`ex1Phi d`). -/
theorem ex1_kbkHessian (d : ℝ) (P : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (s : ℝ → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    kbkHessian (ex1Phi d) P s x t =
      (jacobianMatrix (ex1Phi d) x)ᵀ * P t * jacobianMatrix (ex1Phi d) x +
        ((matCLM (P t) (ex1Phi d x) + s t).ofLp 1) • !![-2 * d, 0; 0, 0] := by
  have hc0 : TauCeti.PDE.hessianMatrix (fun y ↦ (ex1Phi d y).ofLp 0) x = 0 := by
    ext i j
    have hconst : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (ex1Phi d y).ofLp 0) =
        fun _ ↦ coordCLM 2 0 := funext fun y ↦ (coordCLM 2 0).fderiv
    rw [TauCeti.PDE.hessianMatrix_apply, hconst, fderiv_const_apply]
    simp
  have hc1 : TauCeti.PDE.hessianMatrix (fun y ↦ (ex1Phi d y).ofLp 1) x = !![-2 * d, 0; 0, 0] := by
    have hfd : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ (ex1Phi d z).ofLp 1) =
        fun y ↦ coordCLM 2 1 - (2 * d * y.ofLp 0) • coordCLM 2 0 :=
      funext fun y ↦ (ex1Phi_comp1_fderiv d y).fderiv
    have hfd2 : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ coordCLM 2 1 - (2 * d * y.ofLp 0) • coordCLM 2 0)
        (-(((2 * d) • coordCLM 2 0).smulRight (coordCLM 2 0))) x := by
      have hsc : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * d * y.ofLp 0)
          ((2 * d) • coordCLM 2 0) x := (hasFDerivAt_coord 0 x).const_mul (2 * d)
      have h1 := (hasFDerivAt_const (coordCLM 2 1) x).fun_sub (hsc.smul_const (coordCLM 2 0))
      simpa only [zero_sub] using h1
    ext i j
    rw [TauCeti.PDE.hessianMatrix_apply, hfd, hfd2.fderiv]
    fin_cases i <;> fin_cases j <;> simp [coordCLM_apply, EuclideanSpace.single]
  rw [kbkHessian_def, Fin.sum_univ_two, hc0, hc1, smul_zero, zero_add]

end Example1

/-! ### Example 2: Quadrotor Vertical Dynamics (`NonlinearEstimation.tex:1935–2161`) -/

section Example2

/-- Quadrotor vertical dynamics drift (`eq:quad_model`, lines 1956–1960). -/
noncomputable def quadrotorDrift (k c_base alpha b theta_d u : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![x.ofLp 1,
      -k * x.ofLp 0 - theta_d * c_base * x.ofLp 1 + 1.2 * Real.tanh (x.ofLp 2) + b * u,
      -alpha * x.ofLp 2]

/-- Quadrotor saturating altitude measurement `y = tanh(θ_m z)` (line 1966). -/
noncomputable def quadrotorOutput (theta_m : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![Real.tanh (theta_m * x.ofLp 0)]

/-- Quadrotor process noise covariance `R = diag(0.02², 0.06², 0.05²)` (line 1979). -/
def R_quad : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![0.02 ^ 2, 0.06 ^ 2, 0.05 ^ 2]

/-- Quadrotor measurement noise variance `Q = 0.03²` (line 1983). -/
def Q_quad : Matrix (Fin 1) (Fin 1) ℝ := !![0.03 ^ 2]

theorem R_quad_posDef : R_quad.PosDef := by
  refine posDef_diagonal_of_pos fun i ↦ ?_; fin_cases i <;> norm_num

theorem Q_quad_posDef : Q_quad.PosDef := by
  have hdiag : Q_quad = Matrix.diagonal (fun _ : Fin 1 ↦ 0.03 ^ 2) := by
    ext i j; fin_cases i; fin_cases j; simp [Q_quad]
  rw [hdiag]; exact posDef_diagonal_of_pos fun _ ↦ by norm_num

/-- Linearization of unforced quadrotor dynamics at the origin (`k=2, c_base=2, θ_d=1.6, α=3`). -/
def quadrotorA : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; -2, -3.2, 1.2; 0, 0, -3]

/-- Hurwitz stability of `quadrotorA` via exact cubic characteristic factorization
`(λ + 3)(λ² + 3.2 λ + 2) = 0`. -/
theorem quadrotorA_isHurwitzStable : (matCLM quadrotorA).IsHurwitzStable := by
  rw [ContinuousLinearMap.isHurwitzStable_iff]
  intro z hz
  have hmat : matCLM quadrotorA = Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) quadrotorA := by
    ext x i; simp [matCLM_apply, Matrix.mulVec, dotProduct]
  change (matCLM quadrotorA : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin 3)).charpoly.aeval z = 0 at hz
  rw [hmat, Matrix.charpoly_toEuclideanCLM, ← Polynomial.eval_map_algebraMap,
    ← Matrix.charpoly_map, Matrix.eval_charpoly] at hz
  have hdet : (Matrix.scalar (Fin 3) z - quadrotorA.map (algebraMap ℝ ℂ)).det =
      (z + 3) * (z ^ 2 + (3.2 : ℂ) * z + 2) := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.map_apply, RCLike.algebraMap_eq_ofReal,
      quadrotorA, Matrix.diagonal_apply, Matrix.of_apply, Fin.isValue]
    norm_num; ring
  rw [hdet, mul_eq_zero] at hz
  rcases hz with hz1 | hz2
  · have hre := congrArg Complex.re hz1
    simp only [Complex.add_re, Complex.zero_re] at hre; norm_num at hre; linarith
  · have hre := congrArg Complex.re hz2
    have him := congrArg Complex.im hz2
    simp only [Complex.add_re, Complex.mul_re, sq, Complex.zero_re, Complex.add_im,
      Complex.mul_im, Complex.zero_im] at hre him
    norm_num at hre him
    have him' : (2 * z.re + 3.2) * z.im = 0 := by linarith
    rcases mul_eq_zero.mp him' with hlin | him0
    · linarith
    · rw [him0, mul_zero, sub_zero] at hre
      by_contra hge; push Not at hge; nlinarith

/-- Both quadratic roots of `λ² + 3.2 λ + 2 = 0` satisfy `λ > -3` (validating path-integral
integrability for `α = 3`). -/
theorem quadrotor_roots_gt_neg_alpha {lam : ℝ} (hroot : lam ^ 2 + 3.2 * lam + 2 = 0) :
    -3 < lam := by by_contra hle; push Not at hle; nlinarith

/-- Path-integral nonlinear correction `h_λ(ξ) = ∫₀^∞ e^{-λ t} 1.2 tanh(ξ e^{-α t}) dt`
(line 2065). -/
noncomputable def quadrotorH (alpha lam xi : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (1.2 * Real.tanh (xi * Real.exp (-alpha * t)))

/-- Exact unforced quadrotor eigenfunction `ϕ_i(z, v, ξ) = (c + λ_i) z + v + h_{λ_i}(ξ)`
(lines 2050–2060). -/
noncomputable def quadrotorPhi (c alpha lam : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (c + lam) * x.ofLp 0 + x.ofLp 1 + quadrotorH alpha lam (x.ofLp 2)

private lemma continuous_real_tanh : Continuous Real.tanh := by
  rw [show Real.tanh = fun u ↦ Real.sinh u / Real.cosh u from funext Real.tanh_eq_sinh_div_cosh]
  exact Real.continuous_sinh.div Real.continuous_cosh fun u ↦ (Real.cosh_pos u).ne'

private lemma hasDerivAt_real_tanh (t : ℝ) : HasDerivAt Real.tanh ((Real.cosh t)⁻¹ ^ 2) t := by
  rw [show Real.tanh = fun u ↦ Real.sinh u / Real.cosh u from funext Real.tanh_eq_sinh_div_cosh]
  refine ((Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne').congr_deriv
    ?_
  have hsq : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
  field_simp [(Real.cosh_pos t).ne']; linarith

private lemma abs_tanh_le_abs (u : ℝ) : |Real.tanh u| ≤ |u| := by
  have hbound : ∀ t : ℝ, ‖(Real.cosh t)⁻¹ ^ 2‖ ≤ (1 : ℝ) := fun t ↦ by
    have hc : 1 ≤ Real.cosh t := Real.one_le_cosh t
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), inv_pow, inv_le_one_iff₀]
    exact Or.inr (by nlinarith)
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hasDerivAt_real_tanh t).hasDerivWithinAt)
    (fun t _ ↦ hbound t) (mem_univ u) (mem_univ 0)
  have ht0 : Real.tanh 0 = 0 := by simp [Real.tanh_eq_sinh_div_cosh]
  simpa [Real.norm_eq_abs, ht0] using h

private lemma integrableOn_exp_Ioi_of_neg {a c : ℝ} (ha : a < 0) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (a * t)) (Ioi c) :=
  MeasureTheory.integrableOn_Ioi_deriv_of_nonneg'
    (fun t _ ↦ (((Real.hasDerivAt_exp (a * t)).comp t
      ((hasDerivAt_id t).const_mul a)).const_mul a⁻¹).congr_deriv (by field_simp [ha.ne]))
    (fun _ _ ↦ (Real.exp_pos _).le)
    (by simpa only [Function.comp_def, id_eq, mul_zero] using
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg ha)).const_mul a⁻¹)

/-- Improper integrability of the quadrotor path-integral integrand whenever `-α < λ`. -/
theorem quadrotorH_integrableOn {alpha lam : ℝ} (hlam : -alpha < lam) (xi : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-lam * t) * (1.2 * Real.tanh (xi * Real.exp (-alpha * t))))
      (Ioi 0) := by
  have hcont : Continuous
      (fun t : ℝ ↦ Real.exp (-lam * t) * (1.2 * Real.tanh (xi * Real.exp (-alpha * t)))) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_const.mul (continuous_real_tanh.comp
        (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))))
  have hrate : (-lam - alpha) < 0 := by linarith
  refine ((integrableOn_exp_Ioi_of_neg hrate).const_mul (1.2 * |xi|)).mono'
    hcont.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  have hle : |Real.exp (-lam * t) * (1.2 * Real.tanh (xi * Real.exp (-alpha * t)))| ≤
      1.2 * |xi| * Real.exp ((-lam - alpha) * t) := by
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1.2)]
    have htanh : |Real.tanh (xi * Real.exp (-alpha * t))| ≤ |xi| * Real.exp (-alpha * t) := by
      refine (abs_tanh_le_abs _).trans_eq ?_; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-lam * t) * (1.2 * |Real.tanh (xi * Real.exp (-alpha * t))|)
        ≤ Real.exp (-lam * t) * (1.2 * (|xi| * Real.exp (-alpha * t))) := by gcongr
      _ = 1.2 * |xi| * (Real.exp (-lam * t) * Real.exp (-alpha * t)) := by ring
      _ = 1.2 * |xi| * Real.exp ((-lam - alpha) * t) := by rw [← Real.exp_add]; ring_nf
  simpa [Real.norm_eq_abs] using hle

/-- Quadrotor input excitation signal `u(t) = 2 sin(0.5 t) + 1.4 sin(1.6 t + 0.7)` (line 1987). -/
noncomputable def quadrotorExcitation (t : ℝ) : ℝ :=
  2 * Real.sin (0.5 * t) + 1.4 * Real.sin (1.6 * t + 0.7)

/-- Finite-horizon Riemann quadrature approximation to `quadrotorH` over `n_int` uniform steps of
size `dt_int` (lines 2079–2088):
`∑_{k=0}^{n_int - 1} exp(-λ k dt_int) g_hat(ξ exp(-α k dt_int)) dt_int`. -/
noncomputable def quadrotorHQuad (g_hat : ℝ → ℝ) (alpha lam dt_int : ℝ) (n_int : ℕ) (xi : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n_int,
    Real.exp (-lam * ((k : ℝ) * dt_int)) *
      g_hat (xi * Real.exp (-alpha * ((k : ℝ) * dt_int))) * dt_int

/-- Exact eigenfunction property of `quadrotorPhi` (and of `φ₃(x) = ξ`) along any global flow of
the unforced quadrotor dynamics (`u = 0`, `θ_d c_base = c`). -/
theorem quadrotorPhi_isKoopmanEigenfunctionOn {k c alpha lam : ℝ}
    {s : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hs : IsFlowOf (quadrotorDrift k c alpha 0 1 0) s)
    (hchar : lam ^ 2 + c * lam + k = 0) (hlam : -alpha < lam) :
    IsKoopmanEigenfunctionOn s Set.univ lam (quadrotorPhi c alpha lam) ∧
      IsKoopmanEigenfunctionOn s Set.univ (-alpha) (fun x ↦ x.ofLp 2) := by
  have hs_coord : ∀ (x : EuclideanSpace ℝ (Fin 3)) (τ : ℝ) (i : Fin 3),
      HasDerivAt (fun t ↦ (s t x).ofLp i) ((quadrotorDrift k c alpha 0 1 0 (s τ x)).ofLp i) τ :=
    fun x τ i ↦ (coordCLM 3 i).hasFDerivAt.comp_hasDerivAt τ (hs.hasDerivAt τ (mem_univ x))
  have hd0 (y : EuclideanSpace ℝ (Fin 3)) : (quadrotorDrift k c alpha 0 1 0 y).ofLp 0 = y.ofLp 1 :=
    rfl
  have hd1 (y : EuclideanSpace ℝ (Fin 3)) :
      (quadrotorDrift k c alpha 0 1 0 y).ofLp 1 =
        -k * y.ofLp 0 - 1 * c * y.ofLp 1 + 1.2 * Real.tanh (y.ofLp 2) + 0 * 0 := rfl
  have hd2 (y : EuclideanSpace ℝ (Fin 3)) :
      (quadrotorDrift k c alpha 0 1 0 y).ofLp 2 = -alpha * y.ofLp 2 := rfl
  have hxi : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)),
      (s t x).ofLp 2 = Real.exp (-alpha * t) * x.ofLp 2 := fun t x ↦ by
    have hconst : ∀ τ : ℝ, HasDerivAt
        (fun u ↦ (s u x).ofLp 2 * Real.exp (alpha * u)) 0 τ := fun τ ↦ by
      have hd := (hs_coord x τ 2).mul ((Real.hasDerivAt_exp (alpha * τ)).comp τ
        ((hasDerivAt_id τ).const_mul alpha))
      refine hd.congr_deriv ?_; dsimp only [Function.comp_def, id_eq]; rw [hd2]; ring
    have heq := is_const_of_deriv_eq_zero (fun τ ↦ (hconst τ).differentiableAt)
      (fun τ ↦ (hconst τ).deriv) t 0
    have h0 : (s 0 x).ofLp 2 * Real.exp (alpha * 0) = x.ofLp 2 := by
      rw [hs.map_zero (mem_univ x)]; simp
    rw [h0] at heq
    calc (s t x).ofLp 2
        = ((s t x).ofLp 2 * Real.exp (alpha * t)) * Real.exp (-alpha * t) := by
            rw [mul_assoc, ← Real.exp_add, show alpha * t + -alpha * t = 0 by ring, Real.exp_zero,
              mul_one]
      _ = Real.exp (-alpha * t) * x.ofLp 2 := by rw [heq]; ring
  refine ⟨?_, ?_⟩
  · rw [isKoopmanEigenfunctionOn_real_iff]
    intro t x _
    let wlin : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ (c + lam) * y.ofLp 0 + y.ofLp 1
    have hw_deriv : ∀ τ : ℝ, HasDerivAt
        (fun u ↦ Real.exp (-lam * u) * wlin (s u x))
        (Real.exp (-lam * τ) * (1.2 * Real.tanh (x.ofLp 2 * Real.exp (-alpha * τ)))) τ :=
      fun τ ↦ by
        have hlin : HasDerivAt (fun u ↦ wlin (s u x))
            ((c + lam) * (quadrotorDrift k c alpha 0 1 0 (s τ x)).ofLp 0 +
              (quadrotorDrift k c alpha 0 1 0 (s τ x)).ofLp 1) τ :=
          ((hs_coord x τ 0).const_mul (c + lam)).add (hs_coord x τ 1)
        have hd := ((Real.hasDerivAt_exp (-lam * τ)).comp τ
          ((hasDerivAt_id τ).const_mul (-lam))).mul hlin
        refine hd.congr_deriv ?_; dsimp only [Function.comp_def, id_eq, wlin]
        rw [hd0, hd1, hxi τ x, mul_comm (Real.exp (-alpha * τ)) (x.ofLp 2)]
        linear_combination -(Real.exp (-lam * τ) * (s τ x).ofLp 0) * hchar
    let g : ℝ → ℝ := fun u ↦
      Real.exp (-lam * u) * (1.2 * Real.tanh (x.ofLp 2 * Real.exp (-alpha * u)))
    have hg_cont : Continuous g :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_const.mul (continuous_real_tanh.comp
          (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))))
    have hg_int := quadrotorH_integrableOn hlam (x.ofLp 2)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hw_deriv τ)
      (hg_cont.intervalIntegrable 0 t)
    have h0 : Real.exp (-lam * 0) * wlin (s 0 x) = wlin x := by
      rw [hs.map_zero (mem_univ x)]; simp
    rw [h0] at hftc
    have hshift : ∫ u in Ioi (0 : ℝ), Real.exp (-lam * u) *
        (1.2 * Real.tanh ((s t x).ofLp 2 * Real.exp (-alpha * u))) =
        Real.exp (lam * t) * ((∫ u in Ioi (0 : ℝ), g u) - ∫ u in (0 : ℝ)..t, g u) := by
      have h1 : (fun u : ℝ ↦ Real.exp (-lam * u) *
          (1.2 * Real.tanh ((s t x).ofLp 2 * Real.exp (-alpha * u)))) =
          fun u ↦ Real.exp (lam * t) * g (u + t) := funext fun u ↦ by
        dsimp only [g]
        have hexp1 : Real.exp (-lam * u) = Real.exp (lam * t) * Real.exp (-lam * (u + t)) := by
          rw [← Real.exp_add]; congr 1; ring
        have hexp2 : Real.exp (-alpha * t) * x.ofLp 2 * Real.exp (-alpha * u) =
            x.ofLp 2 * Real.exp (-alpha * (u + t)) := by
          rw [mul_assoc, mul_comm (Real.exp (-alpha * t)), mul_assoc, ← Real.exp_add]
          congr 2; ring
        rw [hxi t x, hexp2, hexp1]; ring
      have hshift0 : ∫ u in Ioi (0 : ℝ), g (u + t) = ∫ u in Ioi t, g u := by
        rw [show Ioi (0 : ℝ) = (fun u : ℝ ↦ u + t) ⁻¹' Ioi t by ext u; simp]
        exact (measurePreserving_add_right volume t).setIntegral_preimage_emb
          (measurableEmbedding_addRight t) g (Ioi t)
      rw [h1, integral_const_mul, hshift0]
      rcases le_total 0 t with ht | ht
      · linear_combination Real.exp (lam * t) *
          intervalIntegral.integral_interval_add_Ioi hg_int (hg_int.mono_set (Ioi_subset_Ioi ht))
      · have hIoc : IntegrableOn g (Ioc t 0) :=
          hg_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
        have hIoit : IntegrableOn g (Ioi t) :=
          (hIoc.union hg_int).mono_set fun u hu ↦ (le_or_gt u 0).imp (fun h ↦ ⟨hu, h⟩) id
        have hadd := intervalIntegral.integral_interval_add_Ioi hIoit hg_int
        rw [intervalIntegral.integral_symm 0 t] at hadd
        linear_combination -Real.exp (lam * t) * hadd
    have hexp_cancel : Real.exp (lam * t) * Real.exp (-lam * t) = 1 := by
      rw [← Real.exp_add, show lam * t + -lam * t = 0 by ring, Real.exp_zero]
    have hw_sol : wlin (s t x) = Real.exp (lam * t) * (wlin x + ∫ u in (0 : ℝ)..t, g u) := by
      calc wlin (s t x)
          = Real.exp (lam * t) * (Real.exp (-lam * t) * wlin (s t x)) := by
              rw [← mul_assoc, hexp_cancel, one_mul]
        _ = Real.exp (lam * t) * (wlin x + ∫ u in (0 : ℝ)..t, g u) := by
              congr 1; dsimp only [g]; linarith [hftc]
    rw [quadrotorPhi, quadrotorPhi, show (c + lam) * (s t x).ofLp 0 + (s t x).ofLp 1 =
        wlin (s t x) from rfl, hw_sol, quadrotorH, quadrotorH, hshift]
    dsimp only [wlin, g]; ring
  · rw [isKoopmanEigenfunctionOn_real_iff]; intro t x _; exact hxi t x

end Example2

/-! ### Example 3: Vehicle Lateral–Yaw Dynamics (`NonlinearEstimation.tex:2338–2425`) -/

section Example3

/-- Front tire slip angle `α_f = δ - (v + l_f r) / u₀` (line 2353). -/
noncomputable def vehicleSlipAngleF (delta l_f u₀ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  delta - (x.ofLp 0 + l_f * x.ofLp 1) / u₀

/-- Rear tire slip angle `α_r = -(v - l_r r) / u₀` (line 2354). -/
noncomputable def vehicleSlipAngleR (l_r u₀ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -((x.ofLp 0 - l_r * x.ofLp 1) / u₀)

/-- Pacejka magic-formula lateral tire force (lines 2358–2361). -/
noncomputable def pacejkaForce (μ F_z B C E alpha : ℝ) : ℝ :=
  μ * F_z * Real.sin (C * Real.arctan (B * alpha - E * (B * alpha - Real.arctan (B * alpha))))

/-- Front static normal load `F_{z,f} = m g l_r / (l_f + l_r)` (line 2365). -/
noncomputable def vehicleNormalLoadF (m g l_f l_r : ℝ) : ℝ := m * g * l_r / (l_f + l_r)

/-- Rear static normal load `F_{z,r} = m g l_f / (l_f + l_r)` (line 2366). -/
noncomputable def vehicleNormalLoadR (m g l_f l_r : ℝ) : ℝ := m * g * l_f / (l_f + l_r)

/-- Deterministic lateral–yaw–friction vehicle drift (`vehicle_dynamics`, lines 2347–2349). -/
noncomputable def vehicleDrift (m I_z l_f l_r u₀ g B C E delta : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let Fzf := vehicleNormalLoadF m g l_f l_r
  let Fzr := vehicleNormalLoadR m g l_f l_r
  let Fyf := pacejkaForce (x.ofLp 2) Fzf B C E (vehicleSlipAngleF delta l_f u₀ x)
  let Fyr := pacejkaForce (x.ofLp 2) Fzr B C E (vehicleSlipAngleR l_r u₀ x)
  WithLp.toLp 2 ![(Fyf + Fyr) / m - u₀ * x.ofLp 1, (l_f * Fyf - l_r * Fyr) / I_z, 0]

/-- Vehicle measurement vector `h(x) = [a_y, r]ᵀ` (lines 2370–2371). -/
noncomputable def vehicleOutput (m l_f l_r u₀ g B C E delta : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  let Fzf := vehicleNormalLoadF m g l_f l_r
  let Fzr := vehicleNormalLoadR m g l_f l_r
  let Fyf := pacejkaForce (x.ofLp 2) Fzf B C E (vehicleSlipAngleF delta l_f u₀ x)
  let Fyr := pacejkaForce (x.ofLp 2) Fzr B C E (vehicleSlipAngleR l_r u₀ x)
  WithLp.toLp 2 ![(Fyf + Fyr) / m, x.ofLp 1]

/-- Measurement noise covariance `Q = 4 diag(0.1², 0.01²)` (line 2384). -/
def Q_vehicle : Matrix (Fin 2) (Fin 2) ℝ :=
  (4 : ℝ) • Matrix.diagonal ![0.1 ^ 2, 0.01 ^ 2]

/-- Steering excitation input `δ(t) = 4 sin(1.2 π t)` (lines 2384–2385). -/
noncomputable def vehicleSteering (t : ℝ) : ℝ :=
  4 * Real.sin (1.2 * Real.pi * t)

theorem Q_vehicle_posDef : Q_vehicle.PosDef := by
  have hdiag : Q_vehicle = Matrix.diagonal ![4 * 0.1 ^ 2, 4 * 0.01 ^ 2] := by
    rw [Q_vehicle]; ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hdiag]; exact posDef_diagonal_of_pos fun i ↦ by fin_cases i <;> norm_num

/-- Static normal loads sum to total weight `m g` whenever `l_f + l_r ≠ 0`. -/
theorem vehicleNormalLoadF_add_R (m g l_f l_r : ℝ) (hl : l_f + l_r ≠ 0) :
    vehicleNormalLoadF m g l_f l_r + vehicleNormalLoadR m g l_f l_r = m * g := by
  rw [vehicleNormalLoadF, vehicleNormalLoadR]; field_simp; ring

/-- **Erratum 8 disproof (Example 3, lines 2375–2380)**: with the stated vehicle
parameters `m = 1500, g = 9.81, l_f = 1.2, l_r = 1.6`, the formulas give `F_{z,f} = 58860 / 7 ≠
8829` and `F_{z,r} = 44145 / 7 ≠ 6622` (and `8829 + 6622 ≠ 1500 * 9.81`). -/
theorem erratum_example3_normal_loads :
    vehicleNormalLoadF 1500 9.81 1.2 1.6 = 58860 / 7 ∧
      vehicleNormalLoadF 1500 9.81 1.2 1.6 ≠ 8829 ∧
      vehicleNormalLoadR 1500 9.81 1.2 1.6 = 44145 / 7 ∧
      vehicleNormalLoadR 1500 9.81 1.2 1.6 ≠ 6622 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [vehicleNormalLoadF, vehicleNormalLoadR] <;> norm_num

/-- Under zero steering `δ = 0`, every pure-friction state `(0, 0, μ₀)` is an equilibrium of
`vehicleDrift` with zero lateral acceleration and yaw rate output. -/
theorem vehicle_zero_steering_eq (m I_z l_f l_r u₀ g B C E μ₀ : ℝ) :
    vehicleDrift m I_z l_f l_r u₀ g B C E 0 (WithLp.toLp 2 ![0, 0, μ₀]) = 0 ∧
      vehicleOutput m l_f l_r u₀ g B C E 0 (WithLp.toLp 2 ![0, 0, μ₀]) = 0 := by
  constructor <;> ext i <;> fin_cases i <;>
    simp [vehicleDrift, vehicleOutput, pacejkaForce, vehicleSlipAngleF, vehicleSlipAngleR]

/-- Lateral acceleration output `a_y = (vehicleOutput ... x).ofLp 0` scales linearly in the
tire–road friction coefficient `μ`. -/
theorem vehicleOutput_linear_in_mu (m l_f l_r u₀ g B C E delta v r c μ : ℝ) :
    (vehicleOutput m l_f l_r u₀ g B C E delta (WithLp.toLp 2 ![v, r, c * μ])).ofLp 0 =
      c * (vehicleOutput m l_f l_r u₀ g B C E delta (WithLp.toLp 2 ![v, r, μ])).ofLp 0 := by
  simp only [vehicleOutput, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, pacejkaForce,
    vehicleSlipAngleF, vehicleSlipAngleR]
  ring

end Example3

end Papers.arxiv_2606_30487
