module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastien Andre-Sloan, Dibyakanti Kumar,
   Alejandro F Frangi, Anirbit Mukherjee, "Generalization Bounds for Physics-Informed Neural
   Networks for the Incompressible Navier-Stokes Equations", arXiv:2603.23072 (v1),
   https://arxiv.org/abs/2603.23072. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Generalization
public import Papers.arxiv_2603_23072.Defs
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Navier–Stokes PINN Differential Operator Identities and Loss Regularity

Formalizes the partial-derivative and differential-operator identities
(`\label{lem:partialderivatives}`, `\label{prf:lem:partialderivatives}`) expanding the
incompressible Navier–Stokes momentum residual, divergence, and pointwise PINN losses of the
depth-2 neural network architecture of Andre-Sloan, Kumar, Frangi, and Mukherjee
(`arXiv:2603.23072v1`), together with parameter continuity, countable pointwise separability
(`HasCountablePointwiseDense`), Borel measurability, and uniform $L^1$ integrable envelopes over
row-bounded weight classes.

## Main declarations

- `Papers.«arxiv-2603.23072».pressureGrad_netPress_apply`,
  `Papers.«arxiv-2603.23072».timeDerivVel_netVel_apply`,
  `Papers.«arxiv-2603.23072».fderiv_spatial_netVel_apply`,
  `Papers.«arxiv-2603.23072».gradient_spatial_netVel_apply`,
  `Papers.«arxiv-2603.23072».spatialDiv_netVel`,
  `Papers.«arxiv-2603.23072».spatialDiv_netVel_eq_inner_weightFun5`,
  `Papers.«arxiv-2603.23072».convectiveDeriv_netVel_apply`,
  `Papers.«arxiv-2603.23072».spatialLaplacianVel_netVel_apply`: closed-form spatial and temporal
  derivatives of the depth-2 velocity and pressure predictors (`\label{lem:partialderivatives}`).
- `Papers.«arxiv-2603.23072».nsMomentumResidual_pinnNet_apply`,
  `Papers.«arxiv-2603.23072».nsMomentumResidual_pinnNet_apply_coordWeightFun`,
  `Papers.«arxiv-2603.23072».residualLoss_pinnNet_eq`,
  `Papers.«arxiv-2603.23072».residualLoss_pinnNet_eq_coordWeightFun`,
  `Papers.«arxiv-2603.23072».initialLoss_pinnNet_eq`,
  `Papers.«arxiv-2603.23072».sum_nsMomentumResidual_pinnNet`: coordinatewise and summed expansions
  of the Navier–Stokes residual and initial losses.
- `Papers.«arxiv-2603.23072».continuous_residualLoss_pinnNet_weight`,
  `Papers.«arxiv-2603.23072».continuous_initialLoss_pinnNet_weight`,
  `Papers.«arxiv-2603.23072».hasCountablePointwiseDense_residualLoss_pinnNet`,
  `Papers.«arxiv-2603.23072».hasCountablePointwiseDense_initialLoss_pinnNet`,
  `Papers.«arxiv-2603.23072».measurable_residualLoss_pinnNet`,
  `Papers.«arxiv-2603.23072».measurable_initialLoss_pinnNet`,
  `Papers.«arxiv-2603.23072».exists_integrable_envelope_residualLoss`,
  `Papers.«arxiv-2603.23072».exists_integrable_envelope_initialLoss`: regularity, pointwise
  separability, measurability, and uniform $L^1$ envelopes for empirical-process symmetrization.

## Source correspondence

- `Sections/NSMainProof.tex` `\label{lem:partialderivatives}` and
  `Sections/NSSupportingLemmas.tex` `\label{prf:lem:partialderivatives}`:
  `pressureGrad_netPress_apply`, `timeDerivVel_netVel_apply`, `fderiv_spatial_netVel_apply`,
  `gradient_spatial_netVel_apply`, `spatialDiv_netVel`, `spatialDiv_netVel_eq_inner_weightFun5`,
  `convectiveDeriv_netVel_apply`, `spatialLaplacianVel_netVel_apply`.
- `Sections/NSMainProof.tex` (residual and initial loss expansions, lines 106–146):
  `nsMomentumResidual_pinnNet_apply`, `nsMomentumResidual_pinnNet_apply_coordWeightFun`,
  `residualLoss_pinnNet_eq`, `residualLoss_pinnNet_eq_coordWeightFun`, `initialLoss_pinnNet_eq`,
  `sum_nsMomentumResidual_pinnNet`.
- Regularity, countable pointwise separability, measurability, and integrable envelopes supporting
  `\label{lem:genbound}` and `\label{thm:NSRad}`:
  `continuous_residualLoss_pinnNet_weight`, `continuous_initialLoss_pinnNet_weight`,
  `hasCountablePointwiseDense_residualLoss_pinnNet`,
  `hasCountablePointwiseDense_initialLoss_pinnNet`, `measurable_residualLoss_pinnNet`,
  `measurable_initialLoss_pinnNet`, `exists_integrable_envelope_residualLoss`,
  `exists_integrable_envelope_initialLoss`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2603_23072

open InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped BigOperators Gradient Laplacian RealInnerProductSpace

/-! ### 1. Definitional Equations for Weight Combinations and Internal Spatial Calculus -/

lemma weightFun1_def {d p : ℕ} (A₁ : Matrix (Fin d) (Fin p) ℝ)
    (W : Matrix (Fin p) (Fin (d + 1)) ℝ) :
    weightFun1 A₁ W = hadamard (velRowSum A₁) (timeWeightCol W) := rfl

lemma weightFun2_def {d p : ℕ} (A₁ : Matrix (Fin d) (Fin p) ℝ)
    (W : Matrix (Fin p) (Fin (d + 1)) ℝ) (m : Fin d) :
    weightFun2 A₁ W m = hadamard (velRowSum A₁) (spatialWeightCol W m) := rfl

lemma weightFun3_def {d p : ℕ} (a₂ : HiddenVec p) (W : Matrix (Fin p) (Fin (d + 1)) ℝ) :
    weightFun3 a₂ W = hadamard a₂ (spatialWeightSum W) := rfl

lemma weightFun4_def {d p : ℕ} (A₁ : Matrix (Fin d) (Fin p) ℝ)
    (W : Matrix (Fin p) (Fin (d + 1)) ℝ) :
    weightFun4 A₁ W = ∑ m : Fin d,
      hadamard (hadamard (velRowSum A₁) (spatialWeightCol W m)) (spatialWeightCol W m) := rfl

lemma weightFun5_def {d p : ℕ} (A₁ : Matrix (Fin d) (Fin p) ℝ)
    (W : Matrix (Fin p) (Fin (d + 1)) ℝ) :
    weightFun5 A₁ W = ∑ m : Fin d, hadamard (velRow A₁ m) (spatialWeightCol W m) := rfl

lemma coordWeightFun1_def {d p : ℕ} (A₁ : Matrix (Fin d) (Fin p) ℝ) (k : Fin d)
    (W : Matrix (Fin p) (Fin (d + 1)) ℝ) :
    coordWeightFun1 A₁ k W = hadamard (velRow A₁ k) (timeWeightCol W) := rfl

lemma coordWeightFun2_def {d p : ℕ} (A₁ : Matrix (Fin d) (Fin p) ℝ) (k m : Fin d)
    (W : Matrix (Fin p) (Fin (d + 1)) ℝ) :
    coordWeightFun2 A₁ k m W = hadamard (velRow A₁ k) (spatialWeightCol W m) := rfl

lemma coordWeightFun3_def {d p : ℕ} (a₂ : HiddenVec p) (k : Fin d)
    (W : Matrix (Fin p) (Fin (d + 1)) ℝ) :
    coordWeightFun3 a₂ k W = hadamard a₂ (spatialWeightCol W k) := rfl

lemma coordWeightFun4_def {d p : ℕ} (A₁ : Matrix (Fin d) (Fin p) ℝ) (k : Fin d)
    (W : Matrix (Fin p) (Fin (d + 1)) ℝ) :
    coordWeightFun4 A₁ k W = ∑ m : Fin d,
      hadamard (hadamard (velRow A₁ k) (spatialWeightCol W m)) (spatialWeightCol W m) := rfl

private def spatialRowVec {p d : ℕ} (W : Matrix (Fin p) (Fin (d + 1)) ℝ) (q : Fin p) :
    SpacePoint d := WithLp.toLp 2 (fun m : Fin d ↦ W q (Fin.castSucc m))

private lemma spatialRowVec_apply {p d : ℕ} (W : Matrix (Fin p) (Fin (d + 1)) ℝ) (q : Fin p)
    (m : Fin d) : spatialRowVec W q m = W q (Fin.castSucc m) := rfl

private lemma inner_rowVec_toSpaceTime_eq {p d : ℕ} (W : Matrix (Fin p) (Fin (d + 1)) ℝ)
    (q : Fin p) (y : SpacePoint d) (t : ℝ) :
    ⟪rowVec W q, toSpaceTime y t⟫ = ⟪spatialRowVec W q, y⟫ + W q (Fin.last d) * t := by
  rw [inner_toSpaceTime, PiLp.inner_apply]; simp [spatialRowVec_apply, mul_comm]

private lemma hasFDerivAt_inner_rowVec_spatial {p d : ℕ} (W : Matrix (Fin p) (Fin (d + 1)) ℝ)
    (q : Fin p) (y : SpacePoint d) (t : ℝ) :
    HasFDerivAt (fun y' : SpacePoint d ↦ ⟪rowVec W q, toSpaceTime y' t⟫)
      (innerSL ℝ (spatialRowVec W q)) y := by
  have heq : (fun y' : SpacePoint d ↦ ⟪rowVec W q, toSpaceTime y' t⟫) =
      fun y' ↦ (innerSL ℝ (spatialRowVec W q)) y' + W q (Fin.last d) * t := by
    funext y'; simpa [innerSL_apply_apply] using inner_rowVec_toSpaceTime_eq W q y' t
  rw [heq]; exact (innerSL ℝ (spatialRowVec W q)).hasFDerivAt.add_const _

private lemma hasDerivAt_inner_rowVec_time {p d : ℕ} (W : Matrix (Fin p) (Fin (d + 1)) ℝ)
    (q : Fin p) (x : SpacePoint d) (s : ℝ) :
    HasDerivAt (fun s' : ℝ ↦ ⟪rowVec W q, toSpaceTime x s'⟫) (W q (Fin.last d)) s := by
  have heq : (fun s' : ℝ ↦ ⟪rowVec W q, toSpaceTime x s'⟫) =
      fun s' ↦ ⟪spatialRowVec W q, x⟫ + W q (Fin.last d) * s' :=
    funext fun s' ↦ inner_rowVec_toSpaceTime_eq W q x s'
  rw [heq]
  simpa using ((hasDerivAt_id s).const_mul (W q (Fin.last d))).const_add ⟪spatialRowVec W q, x⟫

private lemma hasFDerivAt_spatial_inner_hiddenAct {p d : ℕ} {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ)
    (c : HiddenVec p) (W : Matrix (Fin p) (Fin (d + 1)) ℝ) (y : SpacePoint d) (t : ℝ) :
    HasFDerivAt (fun y' : SpacePoint d ↦ ⟪c, hiddenAct φ W (toSpaceTime y' t)⟫)
      (∑ q : Fin p, (c q * deriv φ ⟪rowVec W q, toSpaceTime y t⟫) •
        innerSL ℝ (spatialRowVec W q)) y := by
  have heq : (fun y' : SpacePoint d ↦ ⟪c, hiddenAct φ W (toSpaceTime y' t)⟫) =
      fun y' ↦ ∑ q : Fin p, c q * φ ⟪rowVec W q, toSpaceTime y' t⟫ := by
    funext y'; simp [PiLp.inner_apply, mul_comm]
  rw [heq]
  refine HasFDerivAt.fun_sum fun q _ ↦ ?_
  have hcomp := (hφ ⟪rowVec W q, toSpaceTime y t⟫).hasDerivAt.comp_hasFDerivAt y
    (hasFDerivAt_inner_rowVec_spatial W q y t)
  simpa [smul_smul, mul_assoc] using hcomp.const_mul (c q)

private lemma inner_single_one_right {d : ℕ} (v : SpacePoint d) (m : Fin d) :
    ⟪v, EuclideanSpace.single m (1 : ℝ)⟫ = v m := by
  rw [PiLp.inner_apply]; simp

private lemma gradient_apply_eq_fderiv_single {d : ℕ} (f : SpacePoint d → ℝ) (x : SpacePoint d)
    (m : Fin d) : ∇ f x m = fderiv ℝ f x (EuclideanSpace.single m 1) := by
  rw [← inner_single_one_right (∇ f x) m, inner_gradient_left]

private lemma fderiv_spatial_inner_hiddenAct_single {p d : ℕ} {φ : ℝ → ℝ}
    (hφ : Differentiable ℝ φ) (c : HiddenVec p) (W : Matrix (Fin p) (Fin (d + 1)) ℝ)
    (y : SpacePoint d) (t : ℝ) (m : Fin d) :
    fderiv ℝ (fun y' : SpacePoint d ↦ ⟪c, hiddenAct φ W (toSpaceTime y' t)⟫) y
        (EuclideanSpace.single m 1) =
      ⟪hadamard c (spatialWeightCol W m), hiddenAct (deriv φ) W (toSpaceTime y t)⟫ := by
  rw [(hasFDerivAt_spatial_inner_hiddenAct hφ c W y t).fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    innerSL_apply_apply, inner_single_one_right, spatialRowVec_apply]
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, hadamard_apply, spatialWeightCol_apply,
    hiddenAct_apply]; ring

private lemma laplacian_spatial_inner_hiddenAct {p d : ℕ} {σ : ℝ → ℝ}
    (hσ : Differentiable ℝ σ) (hσ' : Differentiable ℝ (deriv σ))
    (c : HiddenVec p) (W : Matrix (Fin p) (Fin (d + 1)) ℝ) (x : SpacePoint d) (t : ℝ) :
    Δ (fun y : SpacePoint d ↦ ⟪c, hiddenAct σ W (toSpaceTime y t)⟫) x =
      ∑ m : Fin d,
        ⟪hadamard (hadamard c (spatialWeightCol W m)) (spatialWeightCol W m),
          hiddenAct (deriv (deriv σ)) W (toSpaceTime x t)⟫ := by
  let F : SpacePoint d → ℝ := fun y ↦ ⟪c, hiddenAct σ W (toSpaceTime y t)⟫
  have hfderiv : fderiv ℝ F = fun y ↦ ∑ q : Fin p,
      (c q * deriv σ ⟪rowVec W q, toSpaceTime y t⟫) • innerSL ℝ (spatialRowVec W q) :=
    funext fun y ↦ (hasFDerivAt_spatial_inner_hiddenAct hσ c W y t).fderiv
  have hdiff : DifferentiableAt ℝ (fderiv ℝ F) x := by
    rw [hfderiv]
    refine DifferentiableAt.fun_sum fun q _ ↦ ?_
    exact (((hσ' _).comp x (hasFDerivAt_inner_rowVec_spatial W q x t).differentiableAt).const_mul
      (c q)).smul_const (innerSL ℝ (spatialRowVec W q))
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ) hdiff]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [EuclideanSpace.basisFun_apply]
  have hdir : (fun y ↦ fderiv ℝ F y (EuclideanSpace.single m 1)) =
      fun y ↦ ⟪hadamard c (spatialWeightCol W m), hiddenAct (deriv σ) W (toSpaceTime y t)⟫ :=
    funext fun y ↦ fderiv_spatial_inner_hiddenAct_single hσ c W y t m
  rw [hdir]
  exact fderiv_spatial_inner_hiddenAct_single hσ' (hadamard c (spatialWeightCol W m)) W x t m

/-! ### 2. Partial Derivatives and Navier–Stokes Residual Identities (`lem:partialderivatives`) -/

/-- Spatial partial derivative of the depth-2 pressure predictor (`\label{lem:partialderivatives}`,
`\label{prf:lem:partialderivatives}`):
$\partial_{x_k} \mathcal{N}_{\bm{w}, p}(\bm{z}) =
\langle \bm{a}_2 \odot \bm{w}_{\bm{x}_k}, \sigma'(\bm{W} \bm{z}) \rangle$. -/
theorem pressureGrad_netPress_apply {p d : ℕ} {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (a₂ : HiddenVec p) (W : Matrix (Fin p) (Fin (d + 1)) ℝ) (xt : SpacePoint d × ℝ) (k : Fin d) :
    pressureGrad (netPress σ a₂ W) xt k =
      ⟪hadamard a₂ (spatialWeightCol W k), hiddenAct (deriv σ) W (toSpaceTime xt.1 xt.2)⟫ := by
  rw [pressureGrad_apply, gradient_apply_eq_fderiv_single]
  simp only [netPress_def]
  exact fderiv_spatial_inner_hiddenAct_single hσ a₂ W xt.1 xt.2 k

/-- Coordinatewise `coordWeightFun3` form of `pressureGrad_netPress_apply`. -/
theorem pressureGrad_netPress_apply_coordWeightFun3 {p d : ℕ} {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (a₂ : HiddenVec p) (W : Matrix (Fin p) (Fin (d + 1)) ℝ) (xt : SpacePoint d × ℝ) (k : Fin d) :
    pressureGrad (netPress σ a₂ W) xt k =
      ⟪coordWeightFun3 a₂ k W, hiddenAct (deriv σ) W (toSpaceTime xt.1 xt.2)⟫ := by
  rw [coordWeightFun3_def, pressureGrad_netPress_apply hσ]

/-- Temporal partial derivative of the depth-2 velocity predictor (`\label{lem:partialderivatives}`,
`\label{prf:lem:partialderivatives}`):
$(\partial_t \mathcal{N}_{\bm{w}, u}(\bm{z}))_k =
\langle \bm{a}_{1k} \odot \bm{w}_t, \sigma'(\bm{W} \bm{z}) \rangle$. -/
theorem timeDerivVel_netVel_apply {p d : ℕ} {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (A₁ : Matrix (Fin d) (Fin p) ℝ) (W : Matrix (Fin p) (Fin (d + 1)) ℝ) (xt : SpacePoint d × ℝ)
    (k : Fin d) :
    timeDerivVel (netVel σ A₁ W) xt k =
      ⟪hadamard (velRow A₁ k) (timeWeightCol W),
        hiddenAct (deriv σ) W (toSpaceTime xt.1 xt.2)⟫ := by
  rw [timeDerivVel_apply]
  have heq : (fun s : ℝ ↦ netVel σ A₁ W (xt.1, s) k) =
      fun s ↦ ∑ q : Fin p, A₁ k q * σ ⟪rowVec W q, toSpaceTime xt.1 s⟫ := by
    funext s; simp [netVel_apply, PiLp.inner_apply, mul_comm]
  rw [heq]
  have hd : HasDerivAt (fun s : ℝ ↦ ∑ q : Fin p, A₁ k q * σ ⟪rowVec W q, toSpaceTime xt.1 s⟫)
      (∑ q : Fin p, A₁ k q *
        (deriv σ ⟪rowVec W q, toSpaceTime xt.1 xt.2⟫ * W q (Fin.last d))) xt.2 :=
    HasDerivAt.fun_sum fun q _ ↦
      ((hσ _).hasDerivAt.comp xt.2 (hasDerivAt_inner_rowVec_time W q xt.1 xt.2)).const_mul
        (A₁ k q)
  rw [hd.deriv, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, hadamard_apply, velRow_apply, timeWeightCol_apply,
    hiddenAct_apply]; ring

/-- Coordinatewise `coordWeightFun1` form of `timeDerivVel_netVel_apply`. -/
theorem timeDerivVel_netVel_apply_coordWeightFun1 {p d : ℕ} {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (A₁ : Matrix (Fin d) (Fin p) ℝ) (W : Matrix (Fin p) (Fin (d + 1)) ℝ) (xt : SpacePoint d × ℝ)
    (k : Fin d) :
    timeDerivVel (netVel σ A₁ W) xt k =
      ⟪coordWeightFun1 A₁ k W, hiddenAct (deriv σ) W (toSpaceTime xt.1 xt.2)⟫ := by
  rw [coordWeightFun1_def, timeDerivVel_netVel_apply hσ]

/-- Directional spatial partial derivative $(\partial_{x_m} \mathcal{N}_{\bm{w}, u}(\bm{z}))_k$ of
the depth-2 velocity predictor (`\label{prf:lem:partialderivatives}`). -/
theorem fderiv_spatial_netVel_apply {p d : ℕ} {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (A₁ : Matrix (Fin d) (Fin p) ℝ) (W : Matrix (Fin p) (Fin (d + 1)) ℝ) (xt : SpacePoint d × ℝ)
    (k m : Fin d) :
    fderiv ℝ (fun y ↦ netVel σ A₁ W (y, xt.2) k) xt.1 (EuclideanSpace.single m 1) =
      ⟪hadamard (velRow A₁ k) (spatialWeightCol W m),
        hiddenAct (deriv σ) W (toSpaceTime xt.1 xt.2)⟫ := by
  simp only [netVel_apply]
  exact fderiv_spatial_inner_hiddenAct_single hσ (velRow A₁ k) W xt.1 xt.2 m

/-- Spatial gradient coordinate $(\nabla (\mathcal{N}_{\bm{w}, u})_k(\bm{z}))_m$ of the depth-2
velocity predictor (`\label{prf:lem:partialderivatives}`). -/
theorem gradient_spatial_netVel_apply {p d : ℕ} {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (A₁ : Matrix (Fin d) (Fin p) ℝ) (W : Matrix (Fin p) (Fin (d + 1)) ℝ) (xt : SpacePoint d × ℝ)
    (k m : Fin d) :
    ∇ (fun y ↦ netVel σ A₁ W (y, xt.2) k) xt.1 m =
      ⟪hadamard (velRow A₁ k) (spatialWeightCol W m),
        hiddenAct (deriv σ) W (toSpaceTime xt.1 xt.2)⟫ := by
  rw [gradient_apply_eq_fderiv_single, fderiv_spatial_netVel_apply hσ]

/-- Spatial divergence of the depth-2 velocity predictor (`\label{lem:partialderivatives}`,
`\label{prf:lem:partialderivatives}`):
$\nabla \cdot \mathcal{N}_{\bm{w}, u}(\bm{z}) =
\sum_{m=1}^d \langle \bm{a}_{1m} \odot \bm{w}_{\bm{x}_m}, \sigma'(\bm{W} \bm{z}) \rangle$. -/
theorem spatialDiv_netVel {p d : ℕ} {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (A₁ : Matrix (Fin d) (Fin p) ℝ) (W : Matrix (Fin p) (Fin (d + 1)) ℝ) (xt : SpacePoint d × ℝ) :
    spatialDiv (netVel σ A₁ W) xt =
      ∑ m : Fin d,
        ⟪hadamard (velRow A₁ m) (spatialWeightCol W m),
          hiddenAct (deriv σ) W (toSpaceTime xt.1 xt.2)⟫ := by
  rw [spatialDiv_def]
  exact Finset.sum_congr rfl fun m _ ↦ fderiv_spatial_netVel_apply hσ A₁ W xt m m

/-- Single-inner-product representation $\nabla \cdot \mathcal{N}_{\bm{w}, u}(\bm{z}) =
\langle f_5(\bm{W}), \sigma'(\bm{W} \bm{z}) \rangle$ via `weightFun5`. -/
theorem spatialDiv_netVel_eq_inner_weightFun5 {p d : ℕ} {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (A₁ : Matrix (Fin d) (Fin p) ℝ) (W : Matrix (Fin p) (Fin (d + 1)) ℝ) (xt : SpacePoint d × ℝ) :
    spatialDiv (netVel σ A₁ W) xt =
      ⟪weightFun5 A₁ W, hiddenAct (deriv σ) W (toSpaceTime xt.1 xt.2)⟫ := by
  rw [spatialDiv_netVel hσ, weightFun5_def, sum_inner]

/-- Nonlinear convective derivative of the depth-2 velocity predictor
(`\label{lem:partialderivatives}`, `\label{prf:lem:partialderivatives}`):
$((\mathcal{N}_{\bm{w}, u} \cdot \nabla) \mathcal{N}_{\bm{w}, u}(\bm{z}))_k =
\sum_{m=1}^d \langle \bm{a}_{1m}, \sigma(\bm{W} \bm{z}) \rangle
\langle \bm{a}_{1k} \odot \bm{w}_{\bm{x}_m}, \sigma'(\bm{W} \bm{z}) \rangle$. -/
theorem convectiveDeriv_netVel_apply {p d : ℕ} {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (A₁ : Matrix (Fin d) (Fin p) ℝ) (W : Matrix (Fin p) (Fin (d + 1)) ℝ) (xt : SpacePoint d × ℝ)
    (k : Fin d) :
    convectiveDeriv (netVel σ A₁ W) xt k =
      ∑ m : Fin d,
        ⟪velRow A₁ m, hiddenAct σ W (toSpaceTime xt.1 xt.2)⟫ *
          ⟪hadamard (velRow A₁ k) (spatialWeightCol W m),
            hiddenAct (deriv σ) W (toSpaceTime xt.1 xt.2)⟫ := by
  rw [convectiveDeriv_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, netVel_apply, gradient_spatial_netVel_apply hσ, mul_comm]

/-- Coordinatewise `coordWeightFun2` form of `convectiveDeriv_netVel_apply`. -/
theorem convectiveDeriv_netVel_apply_coordWeightFun2 {p d : ℕ} {σ : ℝ → ℝ}
    (hσ : Differentiable ℝ σ) (A₁ : Matrix (Fin d) (Fin p) ℝ)
    (W : Matrix (Fin p) (Fin (d + 1)) ℝ) (xt : SpacePoint d × ℝ) (k : Fin d) :
    convectiveDeriv (netVel σ A₁ W) xt k =
      ∑ m : Fin d,
        ⟪coordWeightFun2 A₁ k m W, hiddenAct (deriv σ) W (toSpaceTime xt.1 xt.2)⟫ *
          ⟪velRow A₁ m, hiddenAct σ W (toSpaceTime xt.1 xt.2)⟫ := by
  rw [convectiveDeriv_netVel_apply hσ]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [coordWeightFun2_def, mul_comm]

/-- Spatial Laplacian of the depth-2 velocity predictor (`\label{lem:partialderivatives}`,
`\label{prf:lem:partialderivatives}`):
$(\nabla^2 \mathcal{N}_{\bm{w}, u}(\bm{z}))_k =
\sum_{m=1}^d \langle \bm{a}_{1k} \odot \bm{w}_{\bm{x}_m} \odot \bm{w}_{\bm{x}_m},
\sigma''(\bm{W} \bm{z}) \rangle$. -/
theorem spatialLaplacianVel_netVel_apply {p d : ℕ} {σ : ℝ → ℝ}
    (hσ : Differentiable ℝ σ) (hσ' : Differentiable ℝ (deriv σ))
    (A₁ : Matrix (Fin d) (Fin p) ℝ) (W : Matrix (Fin p) (Fin (d + 1)) ℝ) (xt : SpacePoint d × ℝ)
    (k : Fin d) :
    spatialLaplacianVel (netVel σ A₁ W) xt k =
      ∑ m : Fin d,
        ⟪hadamard (hadamard (velRow A₁ k) (spatialWeightCol W m)) (spatialWeightCol W m),
          hiddenAct (deriv (deriv σ)) W (toSpaceTime xt.1 xt.2)⟫ := by
  rw [spatialLaplacianVel_apply]; simp only [netVel_apply]
  exact laplacian_spatial_inner_hiddenAct hσ hσ' (velRow A₁ k) W xt.1 xt.2

/-- Coordinatewise `coordWeightFun4` form of `spatialLaplacianVel_netVel_apply`. -/
theorem spatialLaplacianVel_netVel_apply_coordWeightFun4 {p d : ℕ} {σ : ℝ → ℝ}
    (hσ : Differentiable ℝ σ) (hσ' : Differentiable ℝ (deriv σ))
    (A₁ : Matrix (Fin d) (Fin p) ℝ) (W : Matrix (Fin p) (Fin (d + 1)) ℝ) (xt : SpacePoint d × ℝ)
    (k : Fin d) :
    spatialLaplacianVel (netVel σ A₁ W) xt k =
      ⟪coordWeightFun4 A₁ k W, hiddenAct (deriv (deriv σ)) W (toSpaceTime xt.1 xt.2)⟫ := by
  rw [spatialLaplacianVel_netVel_apply hσ hσ', coordWeightFun4_def, sum_inner]

/-- Closed-form coordinate expansion of the incompressible Navier–Stokes momentum residual for the
depth-2 PINN predictor (`\label{lem:partialderivatives}`). -/
theorem nsMomentumResidual_pinnNet_apply {p d : ℕ} {σ : ℝ → ℝ}
    (hσ : Differentiable ℝ σ) (hσ' : Differentiable ℝ (deriv σ)) (ν : ℝ)
    (A₁ : Matrix (Fin d) (Fin p) ℝ) (a₂ : HiddenVec p)
    (W : Matrix (Fin p) (Fin (d + 1)) ℝ) (xt : SpacePoint d × ℝ) (k : Fin d) :
    nsMomentumResidual ν (netVel σ A₁ W) (netPress σ a₂ W) xt k =
      ⟪hadamard (velRow A₁ k) (timeWeightCol W),
          hiddenAct (deriv σ) W (toSpaceTime xt.1 xt.2)⟫ +
        (∑ m : Fin d,
          ⟪velRow A₁ m, hiddenAct σ W (toSpaceTime xt.1 xt.2)⟫ *
            ⟪hadamard (velRow A₁ k) (spatialWeightCol W m),
              hiddenAct (deriv σ) W (toSpaceTime xt.1 xt.2)⟫) +
        ⟪hadamard a₂ (spatialWeightCol W k), hiddenAct (deriv σ) W (toSpaceTime xt.1 xt.2)⟫ -
        ν * ∑ m : Fin d,
          ⟪hadamard (hadamard (velRow A₁ k) (spatialWeightCol W m)) (spatialWeightCol W m),
            hiddenAct (deriv (deriv σ)) W (toSpaceTime xt.1 xt.2)⟫ := by
  rw [nsMomentumResidual_apply, timeDerivVel_netVel_apply hσ, convectiveDeriv_netVel_apply hσ,
    pressureGrad_netPress_apply hσ, spatialLaplacianVel_netVel_apply hσ hσ']

/-- Coordinatewise `coordWeightFun1..4` expansion of `nsMomentumResidual` for the depth-2 PINN. -/
theorem nsMomentumResidual_pinnNet_apply_coordWeightFun {p d : ℕ} {σ : ℝ → ℝ}
    (hσ : Differentiable ℝ σ) (hσ' : Differentiable ℝ (deriv σ)) (ν : ℝ)
    (A₁ : Matrix (Fin d) (Fin p) ℝ) (a₂ : HiddenVec p)
    (W : Matrix (Fin p) (Fin (d + 1)) ℝ) (xt : SpacePoint d × ℝ) (k : Fin d) :
    nsMomentumResidual ν (netVel σ A₁ W) (netPress σ a₂ W) xt k =
      ⟪coordWeightFun1 A₁ k W, hiddenAct (deriv σ) W (toSpaceTime xt.1 xt.2)⟫ +
        (∑ m : Fin d,
          ⟪coordWeightFun2 A₁ k m W, hiddenAct (deriv σ) W (toSpaceTime xt.1 xt.2)⟫ *
            ⟪velRow A₁ m, hiddenAct σ W (toSpaceTime xt.1 xt.2)⟫) +
        ⟪coordWeightFun3 a₂ k W, hiddenAct (deriv σ) W (toSpaceTime xt.1 xt.2)⟫ -
        ν * ⟪coordWeightFun4 A₁ k W, hiddenAct (deriv (deriv σ)) W (toSpaceTime xt.1 xt.2)⟫ := by
  rw [nsMomentumResidual_apply, timeDerivVel_netVel_apply_coordWeightFun1 hσ,
    convectiveDeriv_netVel_apply_coordWeightFun2 hσ,
    pressureGrad_netPress_apply_coordWeightFun3 hσ,
    spatialLaplacianVel_netVel_apply_coordWeightFun4 hσ hσ']

/-- Closed-form expansion of the interior PDE residual loss `residualLoss` on `pinnNet σ A₁ a₂ W`
(`\label{def:lossclass}`, `\label{lem:partialderivatives}`). -/
theorem residualLoss_pinnNet_eq {p d : ℕ} {σ : ℝ → ℝ}
    (hσ : Differentiable ℝ σ) (hσ' : Differentiable ℝ (deriv σ))
    (ell : ℝ → ℝ) (ν lam0 : ℝ) (A₁ : Matrix (Fin d) (Fin p) ℝ) (a₂ : HiddenVec p)
    (W : Matrix (Fin p) (Fin (d + 1)) ℝ) (xt : SpacePoint d × ℝ) :
    residualLoss ell ν lam0 (pinnNet σ A₁ a₂ W) xt =
      (∑ k : Fin d,
        ell (⟪hadamard (velRow A₁ k) (timeWeightCol W),
              hiddenAct (deriv σ) W (toSpaceTime xt.1 xt.2)⟫ +
            (∑ m : Fin d,
              ⟪velRow A₁ m, hiddenAct σ W (toSpaceTime xt.1 xt.2)⟫ *
                ⟪hadamard (velRow A₁ k) (spatialWeightCol W m),
                  hiddenAct (deriv σ) W (toSpaceTime xt.1 xt.2)⟫) +
            ⟪hadamard a₂ (spatialWeightCol W k),
              hiddenAct (deriv σ) W (toSpaceTime xt.1 xt.2)⟫ -
            ν * ∑ m : Fin d,
              ⟪hadamard (hadamard (velRow A₁ k) (spatialWeightCol W m)) (spatialWeightCol W m),
                hiddenAct (deriv (deriv σ)) W (toSpaceTime xt.1 xt.2)⟫)) +
        lam0 * ell (∑ m : Fin d,
          ⟪hadamard (velRow A₁ m) (spatialWeightCol W m),
            hiddenAct (deriv σ) W (toSpaceTime xt.1 xt.2)⟫) := by
  rw [residualLoss_def]; simp only [pinnNet_fst, pinnNet_snd]
  have h1 : (fun y ↦ netVel σ A₁ W y) = netVel σ A₁ W := rfl
  have h2 : (fun y ↦ netPress σ a₂ W y) = netPress σ a₂ W := rfl
  rw [h1, h2, spatialDiv_netVel hσ]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [nsMomentumResidual_pinnNet_apply hσ hσ']

/-- Coordinatewise `coordWeightFun1..4` and `weightFun5` expansion of `residualLoss` on
`pinnNet σ A₁ a₂ W`. -/
theorem residualLoss_pinnNet_eq_coordWeightFun {p d : ℕ} {σ : ℝ → ℝ}
    (hσ : Differentiable ℝ σ) (hσ' : Differentiable ℝ (deriv σ))
    (ell : ℝ → ℝ) (ν lam0 : ℝ) (A₁ : Matrix (Fin d) (Fin p) ℝ) (a₂ : HiddenVec p)
    (W : Matrix (Fin p) (Fin (d + 1)) ℝ) (xt : SpacePoint d × ℝ) :
    residualLoss ell ν lam0 (pinnNet σ A₁ a₂ W) xt =
      (∑ k : Fin d,
        ell (⟪coordWeightFun1 A₁ k W, hiddenAct (deriv σ) W (toSpaceTime xt.1 xt.2)⟫ +
            (∑ m : Fin d,
              ⟪coordWeightFun2 A₁ k m W, hiddenAct (deriv σ) W (toSpaceTime xt.1 xt.2)⟫ *
                ⟪velRow A₁ m, hiddenAct σ W (toSpaceTime xt.1 xt.2)⟫) +
            ⟪coordWeightFun3 a₂ k W, hiddenAct (deriv σ) W (toSpaceTime xt.1 xt.2)⟫ -
            ν * ⟪coordWeightFun4 A₁ k W,
              hiddenAct (deriv (deriv σ)) W (toSpaceTime xt.1 xt.2)⟫)) +
        lam0 * ell ⟪weightFun5 A₁ W, hiddenAct (deriv σ) W (toSpaceTime xt.1 xt.2)⟫ := by
  rw [residualLoss_def]; simp only [pinnNet_fst, pinnNet_snd]
  have h1 : (fun y ↦ netVel σ A₁ W y) = netVel σ A₁ W := rfl
  have h2 : (fun y ↦ netPress σ a₂ W y) = netPress σ a₂ W := rfl
  rw [h1, h2, spatialDiv_netVel_eq_inner_weightFun5 hσ]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [nsMomentumResidual_pinnNet_apply_coordWeightFun hσ hσ']

/-- Closed-form expansion of `initialLoss` on `pinnNet σ A₁ a₂ W` (`\label{def:lossclass}`). -/
theorem initialLoss_pinnNet_eq {p d : ℕ} (σ : ℝ → ℝ) (ell : ℝ → ℝ) (lam1 : ℝ)
    (f₀ : SpacePoint d → SpacePoint d) (A₁ : Matrix (Fin d) (Fin p) ℝ) (a₂ : HiddenVec p)
    (W : Matrix (Fin p) (Fin (d + 1)) ℝ) (x₀ : SpacePoint d) :
    initialLoss ell lam1 f₀ (pinnNet σ A₁ a₂ W) x₀ =
      lam1 * ∑ k : Fin d, ell (⟪velRow A₁ k, hiddenAct σ W (toSpaceTime x₀ 0)⟫ - f₀ x₀ k) := by
  simp [initialLoss_def]

/-- Coordinate-summed identity connecting `nsMomentumResidual` of `pinnNet` to `weightFun1..4`
(`\label{def:Wspace}`). -/
theorem sum_nsMomentumResidual_pinnNet {p d : ℕ} {σ : ℝ → ℝ}
    (hσ : Differentiable ℝ σ) (hσ' : Differentiable ℝ (deriv σ)) (ν : ℝ)
    (A₁ : Matrix (Fin d) (Fin p) ℝ) (a₂ : HiddenVec p)
    (W : Matrix (Fin p) (Fin (d + 1)) ℝ) (xt : SpacePoint d × ℝ) :
    ∑ k : Fin d, nsMomentumResidual ν (netVel σ A₁ W) (netPress σ a₂ W) xt k =
      ⟪weightFun1 A₁ W, hiddenAct (deriv σ) W (toSpaceTime xt.1 xt.2)⟫ +
        (∑ m : Fin d,
          ⟪weightFun2 A₁ W m, hiddenAct (deriv σ) W (toSpaceTime xt.1 xt.2)⟫ *
            ⟪velRow A₁ m, hiddenAct σ W (toSpaceTime xt.1 xt.2)⟫) +
        ⟪weightFun3 a₂ W, hiddenAct (deriv σ) W (toSpaceTime xt.1 xt.2)⟫ -
        ν * ⟪weightFun4 A₁ W, hiddenAct (deriv (deriv σ)) W (toSpaceTime xt.1 xt.2)⟫ := by
  set z := toSpaceTime xt.1 xt.2
  have hhad_l : ∀ (u : Fin d → HiddenVec p) (v : HiddenVec p),
      ∑ k : Fin d, hadamard (u k) v = hadamard (∑ k : Fin d, u k) v := fun u v ↦ by
    ext q; simp [Finset.sum_mul]
  have hhad_r : ∀ (u : HiddenVec p) (v : Fin d → HiddenVec p),
      ∑ k : Fin d, hadamard u (v k) = hadamard u (∑ k : Fin d, v k) := fun u v ↦ by
    ext q; simp [Finset.mul_sum]
  have ht : (∑ k : Fin d, ⟪hadamard (velRow A₁ k) (timeWeightCol W), hiddenAct (deriv σ) W z⟫) =
      ⟪weightFun1 A₁ W, hiddenAct (deriv σ) W z⟫ := by
    rw [← sum_inner, hhad_l, weightFun1_def]; rfl
  have hc : (∑ k : Fin d, ∑ m : Fin d,
      ⟪velRow A₁ m, hiddenAct σ W z⟫ *
        ⟪hadamard (velRow A₁ k) (spatialWeightCol W m), hiddenAct (deriv σ) W z⟫) =
      ∑ m : Fin d,
        ⟪weightFun2 A₁ W m, hiddenAct (deriv σ) W z⟫ * ⟪velRow A₁ m, hiddenAct σ W z⟫ := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.mul_sum, ← sum_inner, hhad_l, weightFun2_def, mul_comm]; rfl
  have hp : (∑ k : Fin d, ⟪hadamard a₂ (spatialWeightCol W k), hiddenAct (deriv σ) W z⟫) =
      ⟪weightFun3 a₂ W, hiddenAct (deriv σ) W z⟫ := by
    rw [← sum_inner, hhad_r, weightFun3_def]; rfl
  have hl : (∑ k : Fin d, ν * ∑ m : Fin d,
      ⟪hadamard (hadamard (velRow A₁ k) (spatialWeightCol W m)) (spatialWeightCol W m),
        hiddenAct (deriv (deriv σ)) W z⟫) =
      ν * ⟪weightFun4 A₁ W, hiddenAct (deriv (deriv σ)) W z⟫ := by
    rw [← Finset.mul_sum, Finset.sum_comm, weightFun4_def, sum_inner]; congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← sum_inner, hhad_l, hhad_l]; rfl
  have hsum : ∑ k : Fin d, nsMomentumResidual ν (netVel σ A₁ W) (netPress σ a₂ W) xt k =
      (∑ k : Fin d, ⟪hadamard (velRow A₁ k) (timeWeightCol W), hiddenAct (deriv σ) W z⟫) +
        (∑ k : Fin d, ∑ m : Fin d, ⟪velRow A₁ m, hiddenAct σ W z⟫ *
          ⟪hadamard (velRow A₁ k) (spatialWeightCol W m), hiddenAct (deriv σ) W z⟫) +
        (∑ k : Fin d, ⟪hadamard a₂ (spatialWeightCol W k), hiddenAct (deriv σ) W z⟫) -
        ∑ k : Fin d, ν * ∑ m : Fin d,
          ⟪hadamard (hadamard (velRow A₁ k) (spatialWeightCol W m)) (spatialWeightCol W m),
            hiddenAct (deriv (deriv σ)) W z⟫ := by
    simp only [nsMomentumResidual_pinnNet_apply hσ hσ', Finset.sum_sub_distrib,
      Finset.sum_add_distrib]; rfl
  rw [hsum, ht, hc, hp, hl]

/-! ### 3. Parameter Continuity, Pointwise Separability, Measurability, and $L^1$ Envelopes -/

private lemma continuous_sum_univ {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {f : ι → X → ℝ} (hf : ∀ i, Continuous (f i)) : Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  refine Finset.univ.induction_on continuous_const fun a s ha ih ↦ ?_
  simp_rw [Finset.sum_insert ha]; exact (hf a).add ih

private lemma measurable_sum_univ {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    {f : ι → X → ℝ} (hf : ∀ i, Measurable (f i)) : Measurable (fun x ↦ ∑ i : ι, f i x) := by
  classical
  refine Finset.univ.induction_on measurable_const fun a s ha ih ↦ ?_
  simp_rw [Finset.sum_insert ha]; exact (hf a).add ih

private lemma continuous_of_abs_sub_le {f : ℝ → ℝ} {L : ℝ}
    (hf : ∀ a b, |f a - f b| ≤ L * |a - b|) : Continuous f := by
  have h01 : |f 1 - f 0| ≤ L := by simpa using hf 1 0
  have hL : 0 ≤ L := (abs_nonneg _).trans h01
  have hlip : LipschitzWith L.toNNReal f := by
    rw [lipschitzWith_iff_dist_le_mul]; intro a b
    simpa [Real.dist_eq, Real.coe_toNNReal L hL] using hf a b
  exact hlip.continuous

private lemma abs_apply_of_abs_sub_le {f : ℝ → ℝ} {L : ℝ}
    (hf : ∀ a b, |f a - f b| ≤ L * |a - b|) (u : ℝ) : |f u| ≤ |f 0| + max L 0 * |u| := by
  have hdiff : |f u - f 0| ≤ max L 0 * |u| :=
    (hf u 0).trans ((by simp : L * |u - 0| = L * |u|).trans_le
      (mul_le_mul_of_nonneg_right (le_max_left L 0) (abs_nonneg u)))
  have htri : |f u| ≤ |f 0| + |f u - f 0| := by
    simpa using abs_add_le (f 0) (f u - f 0)
  linarith

private lemma abs_euclidean_apply_le_norm {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    |v j| ≤ ‖v‖ := by
  have hsq : (v j) ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [Real.norm_eq_abs, sq_abs] using
      Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖v i‖) (Finset.mem_univ j)
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (norm_nonneg v))

private lemma continuous_inner_hadamard_weight {p d : ℕ} {φ : ℝ → ℝ} (hφ : Continuous φ)
    {g : Matrix (Fin p) (Fin (d + 1)) ℝ → HiddenVec p}
    (hg : ∀ q : Fin p, Continuous (fun W ↦ g W q)) (z : SpaceTimeVec d) :
    Continuous (fun W : Matrix (Fin p) (Fin (d + 1)) ℝ ↦ ⟪g W, hiddenAct φ W z⟫) := by
  have heq : (fun W : Matrix (Fin p) (Fin (d + 1)) ℝ ↦ ⟪g W, hiddenAct φ W z⟫) =
      fun W ↦ ∑ q : Fin p, φ (∑ j : Fin (d + 1), z j * W q j) * g W q := by
    funext W; simp [PiLp.inner_apply]
  rw [heq]
  exact continuous_sum_univ fun q ↦
    (hφ.comp (continuous_sum_univ fun j ↦
      continuous_const.mul ((continuous_apply j).comp (continuous_apply q)))).mul (hg q)

/-- Continuity of `W ↦ residualLoss ell ν lam0 (pinnNet σ A₁ a₂ W) xt` at any fixed space-time
point `xt` when `ell` and `deriv (deriv σ)` are continuous and `σ` is twice differentiable. -/
theorem continuous_residualLoss_pinnNet_weight {p d : ℕ} {ell σ : ℝ → ℝ} (hell : Continuous ell)
    (hσ : Differentiable ℝ σ) (hσ' : Differentiable ℝ (deriv σ))
    (hσ'' : Continuous (deriv (deriv σ))) (ν lam0 : ℝ)
    (A₁ : Matrix (Fin d) (Fin p) ℝ) (a₂ : HiddenVec p) (xt : SpacePoint d × ℝ) :
    Continuous (fun W : Matrix (Fin p) (Fin (d + 1)) ℝ ↦
      residualLoss ell ν lam0 (pinnNet σ A₁ a₂ W) xt) := by
  simp_rw [residualLoss_pinnNet_eq hσ hσ']
  set z := toSpaceTime xt.1 xt.2
  have hc_wt : ∀ k q, Continuous (fun W : Matrix (Fin p) (Fin (d + 1)) ℝ ↦
      hadamard (velRow A₁ k) (timeWeightCol W) q) := fun _ q ↦
    continuous_const.mul ((continuous_apply (Fin.last d)).comp (continuous_apply q))
  have hc_wx : ∀ (u : HiddenVec p) m q, Continuous (fun W : Matrix (Fin p) (Fin (d + 1)) ℝ ↦
      hadamard u (spatialWeightCol W m) q) := fun _ m q ↦
    continuous_const.mul ((continuous_apply (Fin.castSucc m)).comp (continuous_apply q))
  have hc_wxx : ∀ k m q, Continuous (fun W : Matrix (Fin p) (Fin (d + 1)) ℝ ↦
      hadamard (hadamard (velRow A₁ k) (spatialWeightCol W m)) (spatialWeightCol W m) q) :=
    fun k m q ↦ (hc_wx (velRow A₁ k) m q).mul
      ((continuous_apply (Fin.castSucc m)).comp (continuous_apply q))
  refine (continuous_sum_univ fun k ↦ hell.comp ?_).add
    (continuous_const.mul (hell.comp (continuous_sum_univ fun m ↦
      continuous_inner_hadamard_weight hσ'.continuous (hc_wx (velRow A₁ m) m) z)))
  exact (((continuous_inner_hadamard_weight hσ'.continuous (hc_wt k) z).add
    (continuous_sum_univ fun m ↦
      (continuous_inner_hadamard_weight hσ.continuous (fun _ ↦ continuous_const) z).mul
        (continuous_inner_hadamard_weight hσ'.continuous (hc_wx (velRow A₁ k) m) z))).add
      (continuous_inner_hadamard_weight hσ'.continuous (hc_wx a₂ k) z)).sub
    (continuous_const.mul (continuous_sum_univ fun m ↦
      continuous_inner_hadamard_weight hσ'' (hc_wxx k m) z))

/-- Continuity of `W ↦ initialLoss ell lam1 f₀ (pinnNet σ A₁ a₂ W) x₀` at any fixed initial
spatial point `x₀` when `ell` and `σ` are continuous. -/
theorem continuous_initialLoss_pinnNet_weight {p d : ℕ} {ell σ : ℝ → ℝ} (hell : Continuous ell)
    (hσ : Continuous σ) (lam1 : ℝ) (f₀ : SpacePoint d → SpacePoint d)
    (A₁ : Matrix (Fin d) (Fin p) ℝ) (a₂ : HiddenVec p) (x₀ : SpacePoint d) :
    Continuous (fun W : Matrix (Fin p) (Fin (d + 1)) ℝ ↦
      initialLoss ell lam1 f₀ (pinnNet σ A₁ a₂ W) x₀) := by
  simp_rw [initialLoss_pinnNet_eq]
  exact continuous_const.mul (continuous_sum_univ fun _ ↦ hell.comp
    ((continuous_inner_hadamard_weight hσ (fun _ ↦ continuous_const) (toSpaceTime x₀ 0)).sub
      continuous_const))

private lemma hasCountablePointwiseDense_image_matrix {p d : ℕ} {α : Type*}
    (𝒞 : Set (Matrix (Fin p) (Fin (d + 1)) ℝ))
    (Φ : Matrix (Fin p) (Fin (d + 1)) ℝ → α → ℝ)
    (hcont : ∀ a, Continuous (fun W ↦ Φ W a)) :
    HasCountablePointwiseDense (Φ '' 𝒞) := by
  have hof : Continuous (Matrix.of :
      (Fin p → Fin (d + 1) → ℝ) → Matrix (Fin p) (Fin (d + 1)) ℝ) :=
    continuous_pi fun q ↦ continuous_pi fun j ↦ (continuous_apply j).comp (continuous_apply q)
  have himg : Φ '' 𝒞 = (fun M ↦ Φ (Matrix.of M)) '' (Matrix.of ⁻¹' 𝒞) := by
    ext f; simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨W, hW, hf⟩ ↦ ⟨Matrix.of.symm W,
        by rw [Equiv.apply_symm_apply]; exact hW,
        by rw [Equiv.apply_symm_apply]; exact hf⟩,
      fun ⟨M, hM, hf⟩ ↦ ⟨Matrix.of M, hM, hf⟩⟩
  rw [himg]
  exact hasCountablePointwiseDense_image_of_continuous (Matrix.of ⁻¹' 𝒞)
    (fun M a ↦ Φ (Matrix.of M) a) fun a ↦ (hcont a).comp hof

/-- Countable pointwise separability (`HasCountablePointwiseDense`) of the interior residual loss
class over `pinnNet σ A₁ a₂ '' 𝒞` for any weight set `𝒞`. -/
theorem hasCountablePointwiseDense_residualLoss_pinnNet {p d : ℕ} {ell σ : ℝ → ℝ}
    (hell : Continuous ell) (hσ : Differentiable ℝ σ) (hσ' : Differentiable ℝ (deriv σ))
    (hσ'' : Continuous (deriv (deriv σ))) (ν lam0 : ℝ)
    (A₁ : Matrix (Fin d) (Fin p) ℝ) (a₂ : HiddenVec p)
    (𝒞 : Set (Matrix (Fin p) (Fin (d + 1)) ℝ)) :
    HasCountablePointwiseDense
      ((fun h ↦ residualLoss ell ν lam0 h) '' (pinnNet σ A₁ a₂ '' 𝒞)) := by
  rw [← Set.image_comp]
  exact hasCountablePointwiseDense_image_matrix 𝒞
    (fun W xt ↦ residualLoss ell ν lam0 (pinnNet σ A₁ a₂ W) xt)
    (continuous_residualLoss_pinnNet_weight hell hσ hσ' hσ'' ν lam0 A₁ a₂)

/-- Lipschitz-hypothesis specialization of `hasCountablePointwiseDense_residualLoss_pinnNet`. -/
theorem hasCountablePointwiseDense_residualLoss_pinnNet_of_lipschitz {p d : ℕ} {ell σ : ℝ → ℝ}
    {L_ell Lσ'' : ℝ} (hell : ∀ a b, |ell a - ell b| ≤ L_ell * |a - b|)
    (hσ : Differentiable ℝ σ) (hσ' : Differentiable ℝ (deriv σ))
    (hσ'' : ∀ a b, |deriv (deriv σ) a - deriv (deriv σ) b| ≤ Lσ'' * |a - b|) (ν lam0 : ℝ)
    (A₁ : Matrix (Fin d) (Fin p) ℝ) (a₂ : HiddenVec p)
    (𝒞 : Set (Matrix (Fin p) (Fin (d + 1)) ℝ)) :
    HasCountablePointwiseDense
      ((fun h ↦ residualLoss ell ν lam0 h) '' (pinnNet σ A₁ a₂ '' 𝒞)) :=
  hasCountablePointwiseDense_residualLoss_pinnNet
    (continuous_of_abs_sub_le hell) hσ hσ' (continuous_of_abs_sub_le hσ'') ν lam0 A₁ a₂ 𝒞

/-- Countable pointwise separability (`HasCountablePointwiseDense`) of the initial-condition loss
class over `pinnNet σ A₁ a₂ '' 𝒞` for any weight set `𝒞`. -/
theorem hasCountablePointwiseDense_initialLoss_pinnNet {p d : ℕ} {ell σ : ℝ → ℝ}
    (hell : Continuous ell) (hσ : Continuous σ) (lam1 : ℝ) (f₀ : SpacePoint d → SpacePoint d)
    (A₁ : Matrix (Fin d) (Fin p) ℝ) (a₂ : HiddenVec p)
    (𝒞 : Set (Matrix (Fin p) (Fin (d + 1)) ℝ)) :
    HasCountablePointwiseDense
      ((fun h ↦ initialLoss ell lam1 f₀ h) '' (pinnNet σ A₁ a₂ '' 𝒞)) := by
  rw [← Set.image_comp]
  exact hasCountablePointwiseDense_image_matrix 𝒞
    (fun W x₀ ↦ initialLoss ell lam1 f₀ (pinnNet σ A₁ a₂ W) x₀)
    (continuous_initialLoss_pinnNet_weight hell hσ lam1 f₀ A₁ a₂)

/-- Lipschitz-hypothesis specialization of `hasCountablePointwiseDense_initialLoss_pinnNet`. -/
theorem hasCountablePointwiseDense_initialLoss_pinnNet_of_lipschitz {p d : ℕ} {ell σ : ℝ → ℝ}
    {L_ell : ℝ} (hell : ∀ a b, |ell a - ell b| ≤ L_ell * |a - b|) (hσ : Continuous σ) (lam1 : ℝ)
    (f₀ : SpacePoint d → SpacePoint d) (A₁ : Matrix (Fin d) (Fin p) ℝ) (a₂ : HiddenVec p)
    (𝒞 : Set (Matrix (Fin p) (Fin (d + 1)) ℝ)) :
    HasCountablePointwiseDense
      ((fun h ↦ initialLoss ell lam1 f₀ h) '' (pinnNet σ A₁ a₂ '' 𝒞)) :=
  hasCountablePointwiseDense_initialLoss_pinnNet
    (continuous_of_abs_sub_le hell) hσ lam1 f₀ A₁ a₂ 𝒞

private lemma continuous_inner_hiddenAct_spacetime {p d : ℕ} {φ : ℝ → ℝ} (hφ : Continuous φ)
    (u : HiddenVec p) (W : Matrix (Fin p) (Fin (d + 1)) ℝ) :
    Continuous (fun xt : SpacePoint d × ℝ ↦ ⟪u, hiddenAct φ W (toSpaceTime xt.1 xt.2)⟫) := by
  have heq : (fun xt : SpacePoint d × ℝ ↦ ⟪u, hiddenAct φ W (toSpaceTime xt.1 xt.2)⟫) =
      fun xt ↦ ∑ q : Fin p, u q * φ ⟪rowVec W q, toSpaceTime xt.1 xt.2⟫ := by
    funext xt; simp [PiLp.inner_apply, mul_comm]
  rw [heq]
  exact continuous_sum_univ fun q ↦ continuous_const.mul
    (hφ.comp ((innerSL ℝ (rowVec W q)).continuous.comp continuous_toSpaceTime))

/-- Joint space-time continuity of `xt ↦ residualLoss ell ν lam0 (pinnNet σ A₁ a₂ W) xt`. -/
theorem continuous_residualLoss_pinnNet {p d : ℕ} {ell σ : ℝ → ℝ} (hell : Continuous ell)
    (hσ : Differentiable ℝ σ) (hσ' : Differentiable ℝ (deriv σ))
    (hσ'' : Continuous (deriv (deriv σ))) (ν lam0 : ℝ)
    (A₁ : Matrix (Fin d) (Fin p) ℝ) (a₂ : HiddenVec p)
    (W : Matrix (Fin p) (Fin (d + 1)) ℝ) :
    Continuous (residualLoss ell ν lam0 (pinnNet σ A₁ a₂ W)) := by
  change Continuous (fun xt ↦ residualLoss ell ν lam0 (pinnNet σ A₁ a₂ W) xt)
  simp_rw [residualLoss_pinnNet_eq_coordWeightFun hσ hσ']
  refine (continuous_sum_univ fun k ↦ hell.comp ?_).add
    (continuous_const.mul (hell.comp
      (continuous_inner_hiddenAct_spacetime hσ'.continuous (weightFun5 A₁ W) W)))
  exact (((continuous_inner_hiddenAct_spacetime hσ'.continuous (coordWeightFun1 A₁ k W) W).add
    (continuous_sum_univ fun m ↦
      (continuous_inner_hiddenAct_spacetime hσ'.continuous (coordWeightFun2 A₁ k m W) W).mul
        (continuous_inner_hiddenAct_spacetime hσ.continuous (velRow A₁ m) W))).add
      (continuous_inner_hiddenAct_spacetime hσ'.continuous (coordWeightFun3 a₂ k W) W)).sub
    (continuous_const.mul
      (continuous_inner_hiddenAct_spacetime hσ'' (coordWeightFun4 A₁ k W) W))

/-- Borel measurability of `xt ↦ residualLoss ell ν lam0 (pinnNet σ A₁ a₂ W) xt`. -/
theorem measurable_residualLoss_pinnNet {p d : ℕ} {ell σ : ℝ → ℝ} (hell : Continuous ell)
    (hσ : Differentiable ℝ σ) (hσ' : Differentiable ℝ (deriv σ))
    (hσ'' : Continuous (deriv (deriv σ))) (ν lam0 : ℝ)
    (A₁ : Matrix (Fin d) (Fin p) ℝ) (a₂ : HiddenVec p)
    (W : Matrix (Fin p) (Fin (d + 1)) ℝ) :
    Measurable (residualLoss ell ν lam0 (pinnNet σ A₁ a₂ W)) :=
  (continuous_residualLoss_pinnNet hell hσ hσ' hσ'' ν lam0 A₁ a₂ W).measurable

/-- Lipschitz-hypothesis specialization of `measurable_residualLoss_pinnNet`. -/
theorem measurable_residualLoss_pinnNet_of_lipschitz {p d : ℕ} {ell σ : ℝ → ℝ} {L_ell Lσ'' : ℝ}
    (hell : ∀ a b, |ell a - ell b| ≤ L_ell * |a - b|)
    (hσ : Differentiable ℝ σ) (hσ' : Differentiable ℝ (deriv σ))
    (hσ'' : ∀ a b, |deriv (deriv σ) a - deriv (deriv σ) b| ≤ Lσ'' * |a - b|) (ν lam0 : ℝ)
    (A₁ : Matrix (Fin d) (Fin p) ℝ) (a₂ : HiddenVec p)
    (W : Matrix (Fin p) (Fin (d + 1)) ℝ) :
    Measurable (residualLoss ell ν lam0 (pinnNet σ A₁ a₂ W)) :=
  measurable_residualLoss_pinnNet
    (continuous_of_abs_sub_le hell) hσ hσ' (continuous_of_abs_sub_le hσ'') ν lam0 A₁ a₂ W

/-- Borel measurability of `x₀ ↦ initialLoss ell lam1 f₀ (pinnNet σ A₁ a₂ W) x₀` for any Borel
measurable initial velocity field `f₀`. -/
theorem measurable_initialLoss_pinnNet {p d : ℕ} {ell σ : ℝ → ℝ} (hell : Continuous ell)
    (hσ : Continuous σ) {f₀ : SpacePoint d → SpacePoint d} (hf₀ : Measurable f₀) (lam1 : ℝ)
    (A₁ : Matrix (Fin d) (Fin p) ℝ) (a₂ : HiddenVec p)
    (W : Matrix (Fin p) (Fin (d + 1)) ℝ) :
    Measurable (initialLoss ell lam1 f₀ (pinnNet σ A₁ a₂ W)) := by
  change Measurable (fun x₀ ↦ initialLoss ell lam1 f₀ (pinnNet σ A₁ a₂ W) x₀)
  simp_rw [initialLoss_pinnNet_eq]
  refine measurable_const.mul (measurable_sum_univ fun k ↦ hell.measurable.comp ?_)
  have hnet : Continuous (fun x₀ : SpacePoint d ↦
      ⟪velRow A₁ k, hiddenAct σ W (toSpaceTime x₀ 0)⟫) := by
    have heq : (fun x₀ : SpacePoint d ↦ ⟪velRow A₁ k, hiddenAct σ W (toSpaceTime x₀ 0)⟫) =
        fun x₀ ↦ ∑ q : Fin p, A₁ k q * σ ((innerSL ℝ (spatialRowVec W q)) x₀) := by
      funext x₀
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp [inner_rowVec_toSpaceTime_eq, mul_comm]
    rw [heq]
    exact continuous_sum_univ fun q ↦
      continuous_const.mul (hσ.comp (innerSL ℝ (spatialRowVec W q)).continuous)
  have hf₀k : Measurable (fun x₀ : SpacePoint d ↦ (f₀ x₀).ofLp k) :=
    (EuclideanSpace.proj k : SpacePoint d →L[ℝ] ℝ).continuous.measurable.comp hf₀
  exact hnet.measurable.sub hf₀k

/-- Lipschitz-hypothesis specialization of `measurable_initialLoss_pinnNet`. -/
theorem measurable_initialLoss_pinnNet_of_lipschitz {p d : ℕ} {ell σ : ℝ → ℝ} {L_ell : ℝ}
    (hell : ∀ a b, |ell a - ell b| ≤ L_ell * |a - b|) (hσ : Continuous σ)
    {f₀ : SpacePoint d → SpacePoint d} (hf₀ : Measurable f₀) (lam1 : ℝ)
    (A₁ : Matrix (Fin d) (Fin p) ℝ) (a₂ : HiddenVec p)
    (W : Matrix (Fin p) (Fin (d + 1)) ℝ) :
    Measurable (initialLoss ell lam1 f₀ (pinnNet σ A₁ a₂ W)) :=
  measurable_initialLoss_pinnNet (continuous_of_abs_sub_le hell) hσ hf₀ lam1 A₁ a₂ W

private lemma abs_inner_hiddenAct_le_const {p d : ℕ} {φ : ℝ → ℝ} {Bφ : ℝ}
    (hBφ : ∀ x, |φ x| ≤ Bφ) (u : HiddenVec p) (W : Matrix (Fin p) (Fin (d + 1)) ℝ)
    (z : SpaceTimeVec d) :
    |⟪u, hiddenAct φ W z⟫| ≤ (∑ q : Fin p, |u q|) * max Bφ 0 := by
  rw [PiLp.inner_apply, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, hiddenAct_apply, abs_mul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left ((hBφ _).trans (le_max_left Bφ 0)) (abs_nonneg _)

private lemma integrable_norm_toSpaceTime {d : ℕ} {D₁ : Measure (SpacePoint d × ℝ)}
    [IsProbabilityMeasure D₁] {Cz : ℝ} (hMom : HasInteriorMomentBound D₁ Cz) :
    Integrable (fun xt : SpacePoint d × ℝ ↦ ‖toSpaceTime xt.1 xt.2‖) D₁ := by
  refine ((integrable_const (1 : ℝ)).add hMom.2.1).mono'
    (continuous_norm.comp continuous_toSpaceTime).aestronglyMeasurable (ae_of_all D₁ fun xt ↦ ?_)
  simp only [Pi.add_apply, Real.norm_of_nonneg (norm_nonneg _)]
  nlinarith [sq_nonneg (‖toSpaceTime xt.1 xt.2‖ - 1 / 2)]

private lemma abs_nsMomentumResidual_pinnNet_le {p d : ℕ} {σ : ℝ → ℝ} {Bσ Bσ' Lσ'' Bw : ℝ}
    (hσ : Differentiable ℝ σ) (hσ' : Differentiable ℝ (deriv σ))
    (hBσ : ∀ x, |σ x| ≤ Bσ) (hBσ' : ∀ x, |deriv σ x| ≤ Bσ')
    (hLσ'' : ∀ a b, |deriv (deriv σ) a - deriv (deriv σ) b| ≤ Lσ'' * |a - b|)
    (ν : ℝ) (A₁ : Matrix (Fin d) (Fin p) ℝ) (a₂ : HiddenVec p)
    {W : Matrix (Fin p) (Fin (d + 1)) ℝ} (hW : ∀ q : Fin p, ‖rowVec W q‖ ≤ Bw)
    (xt : SpacePoint d × ℝ) (k : Fin d) :
    |nsMomentumResidual ν (netVel σ A₁ W) (netPress σ a₂ W) xt k| ≤
      ((∑ q : Fin p, |A₁ k q|) * max Bw 0 * max Bσ' 0 +
        (∑ m : Fin d, ∑ q : Fin p, |A₁ m q|) * max Bσ 0 *
          ((∑ q : Fin p, |A₁ k q|) * max Bw 0 * max Bσ' 0) +
        (∑ q : Fin p, |a₂ q|) * max Bw 0 * max Bσ' 0 +
        |ν| * (d : ℝ) * (∑ q : Fin p, |A₁ k q|) * max Bw 0 ^ 2 * |deriv (deriv σ) 0|) +
      (|ν| * (d : ℝ) * (∑ q : Fin p, |A₁ k q|) * max Bw 0 ^ 3 * max Lσ'' 0) *
        ‖toSpaceTime xt.1 xt.2‖ := by
  set z := toSpaceTime xt.1 xt.2
  let B_w := max Bw 0
  have hW_entry : ∀ q j, |W q j| ≤ B_w := fun q j ↦
    (abs_euclidean_apply_le_norm (rowVec W q) j).trans ((hW q).trans (le_max_left Bw 0))
  have hW_inner : ∀ q, |⟪rowVec W q, z⟫| ≤ B_w * ‖z‖ := fun q ↦
    (abs_real_inner_le_norm (rowVec W q) z).trans
      (mul_le_mul_of_nonneg_right ((hW q).trans (le_max_left Bw 0)) (norm_nonneg z))
  have hhad_bd : ∀ (u : HiddenVec p) (j : Fin (d + 1)),
      ∑ q : Fin p, |u q * W q j| ≤ (∑ q : Fin p, |u q|) * B_w := fun u j ↦ by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun q _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hW_entry q j) (abs_nonneg _)
  have ht_le : |⟪hadamard (velRow A₁ k) (timeWeightCol W), hiddenAct (deriv σ) W z⟫| ≤
      (∑ q : Fin p, |A₁ k q|) * B_w * max Bσ' 0 :=
    (abs_inner_hiddenAct_le_const hBσ' _ W z).trans
      (mul_le_mul_of_nonneg_right (hhad_bd (velRow A₁ k) (Fin.last d)) (le_max_right Bσ' 0))
  have hc_le : |∑ m : Fin d, ⟪velRow A₁ m, hiddenAct σ W z⟫ *
      ⟪hadamard (velRow A₁ k) (spatialWeightCol W m), hiddenAct (deriv σ) W z⟫| ≤
      (∑ m : Fin d, ∑ q : Fin p, |A₁ m q|) * max Bσ 0 *
        ((∑ q : Fin p, |A₁ k q|) * B_w * max Bσ' 0) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ m : Fin d, |⟪velRow A₁ m, hiddenAct σ W z⟫ *
            ⟪hadamard (velRow A₁ k) (spatialWeightCol W m), hiddenAct (deriv σ) W z⟫|
        ≤ ∑ m : Fin d, ((∑ q : Fin p, |A₁ m q|) * max Bσ 0) *
            ((∑ q : Fin p, |A₁ k q|) * B_w * max Bσ' 0) :=
          Finset.sum_le_sum fun m _ ↦ by
            rw [abs_mul]
            exact mul_le_mul (abs_inner_hiddenAct_le_const hBσ (velRow A₁ m) W z)
              ((abs_inner_hiddenAct_le_const hBσ' _ W z).trans
                (mul_le_mul_of_nonneg_right (hhad_bd (velRow A₁ k) (Fin.castSucc m))
                  (le_max_right Bσ' 0)))
              (abs_nonneg _)
              (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (le_max_right Bσ 0))
      _ = (∑ m : Fin d, ∑ q : Fin p, |A₁ m q|) * max Bσ 0 *
            ((∑ q : Fin p, |A₁ k q|) * B_w * max Bσ' 0) := by
          simp only [Finset.sum_mul]
  have hp_le : |⟪hadamard a₂ (spatialWeightCol W k), hiddenAct (deriv σ) W z⟫| ≤
      (∑ q : Fin p, |a₂ q|) * B_w * max Bσ' 0 :=
    (abs_inner_hiddenAct_le_const hBσ' _ W z).trans
      (mul_le_mul_of_nonneg_right (hhad_bd a₂ (Fin.castSucc k)) (le_max_right Bσ' 0))
  have hl_le : |ν * ∑ m : Fin d,
      ⟪hadamard (hadamard (velRow A₁ k) (spatialWeightCol W m)) (spatialWeightCol W m),
        hiddenAct (deriv (deriv σ)) W z⟫| ≤
      |ν| * (d : ℝ) * (∑ q : Fin p, |A₁ k q|) * B_w ^ 2 * |deriv (deriv σ) 0| +
        (|ν| * (d : ℝ) * (∑ q : Fin p, |A₁ k q|) * B_w ^ 3 * max Lσ'' 0) * ‖z‖ := by
    rw [abs_mul]
    have hsum_m : |∑ m : Fin d,
        ⟪hadamard (hadamard (velRow A₁ k) (spatialWeightCol W m)) (spatialWeightCol W m),
          hiddenAct (deriv (deriv σ)) W z⟫| ≤
        (d : ℝ) * ((∑ q : Fin p, |A₁ k q|) * B_w ^ 2 *
          (|deriv (deriv σ) 0| + max Lσ'' 0 * (B_w * ‖z‖))) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ m : Fin d,
            |⟪hadamard (hadamard (velRow A₁ k) (spatialWeightCol W m)) (spatialWeightCol W m),
              hiddenAct (deriv (deriv σ)) W z⟫|
          ≤ ∑ _m : Fin d, (∑ q : Fin p, |A₁ k q|) * B_w ^ 2 *
              (|deriv (deriv σ) 0| + max Lσ'' 0 * (B_w * ‖z‖)) :=
            Finset.sum_le_sum fun m _ ↦ by
              rw [PiLp.inner_apply, Finset.sum_mul, Finset.sum_mul]
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
              simp only [RCLike.inner_apply, conj_trivial, hadamard_apply, velRow_apply,
                spatialWeightCol_apply, hiddenAct_apply, abs_mul]
              have hw2 : |W q (Fin.castSucc m)| * |W q (Fin.castSucc m)| ≤ B_w ^ 2 := by
                rw [sq]
                exact mul_le_mul (hW_entry q _) (hW_entry q _) (abs_nonneg _) (le_max_right Bw 0)
              have hd2 : |deriv (deriv σ) ⟪rowVec W q, z⟫| ≤
                  |deriv (deriv σ) 0| + max Lσ'' 0 * (B_w * ‖z‖) :=
                (abs_apply_of_abs_sub_le hLσ'' _).trans (add_le_add le_rfl
                  (mul_le_mul_of_nonneg_left (hW_inner q) (le_max_right Lσ'' 0)))
              calc |deriv (deriv σ) ⟪rowVec W q, z⟫| *
                    (|A₁ k q| * |W q (Fin.castSucc m)| * |W q (Fin.castSucc m)|)
                  = (|A₁ k q| * (|W q (Fin.castSucc m)| * |W q (Fin.castSucc m)|)) *
                      |deriv (deriv σ) ⟪rowVec W q, z⟫| := by ring
                _ ≤ (|A₁ k q| * B_w ^ 2) * (|deriv (deriv σ) 0| + max Lσ'' 0 * (B_w * ‖z‖)) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hw2 (abs_nonneg _)) hd2 (abs_nonneg _)
                      (mul_nonneg (abs_nonneg _) (sq_nonneg _))
        _ = (d : ℝ) * ((∑ q : Fin p, |A₁ k q|) * B_w ^ 2 *
              (|deriv (deriv σ) 0| + max Lσ'' 0 * (B_w * ‖z‖))) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_left hsum_m (abs_nonneg ν)).trans_eq (by ring)
  rw [nsMomentumResidual_pinnNet_apply hσ hσ']
  have htri : ∀ a b c e : ℝ, |a + b + c - e| ≤ |a| + |b| + |c| + |e| := fun a b c e ↦ by
    linarith [abs_sub (a + b + c) e, abs_add_le (a + b) c, abs_add_le a b]
  exact (htri _ _ _ _).trans (by dsimp only [B_w] at ht_le hc_le hp_le hl_le; linarith)

/-- Uniform affine-in-$\|\bm{z}\|_2$ integrable envelope $M_1(\bm{x}, t) = C_0 + C_1 \|\bm{z}\|_2$
for `residualLoss` over any row-bounded weight class `𝒞` (`\label{def:collocation}`). -/
theorem exists_integrable_envelope_residualLoss {p d : ℕ}
    {D₁ : Measure (SpacePoint d × ℝ)} [IsProbabilityMeasure D₁] {Cz : ℝ}
    (hMom : HasInteriorMomentBound D₁ Cz) {ell σ : ℝ → ℝ} {L_ell Bσ Bσ' Lσ'' Bw : ℝ}
    (hell : ∀ a b, |ell a - ell b| ≤ L_ell * |a - b|)
    (hσ : Differentiable ℝ σ) (hσ' : Differentiable ℝ (deriv σ))
    (hBσ : ∀ x, |σ x| ≤ Bσ) (hBσ' : ∀ x, |deriv σ x| ≤ Bσ')
    (hLσ'' : ∀ a b, |deriv (deriv σ) a - deriv (deriv σ) b| ≤ Lσ'' * |a - b|)
    (ν lam0 : ℝ) (A₁ : Matrix (Fin d) (Fin p) ℝ) (a₂ : HiddenVec p)
    {𝒞 : Set (Matrix (Fin p) (Fin (d + 1)) ℝ)}
    (hBw : ∀ W ∈ 𝒞, ∀ q : Fin p, ‖rowVec W q‖ ≤ Bw) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      Integrable (fun xt : SpacePoint d × ℝ ↦ C₀ + C₁ * ‖toSpaceTime xt.1 xt.2‖) D₁ ∧
      ∀ W ∈ 𝒞, ∀ xt : SpacePoint d × ℝ,
        |residualLoss ell ν lam0 (pinnNet σ A₁ a₂ W) xt| ≤
          C₀ + C₁ * ‖toSpaceTime xt.1 xt.2‖ := by
  let L_e := max L_ell 0
  let B_w := max Bw 0
  let B_0 := max Bσ 0
  let B_1 := max Bσ' 0
  let L_2 := max Lσ'' 0
  let S_A := ∑ m : Fin d, ∑ q : Fin p, |A₁ m q|
  let S_a2 := ∑ q : Fin p, |a₂ q|
  let K₀ : Fin d → ℝ := fun k ↦
    (∑ q : Fin p, |A₁ k q|) * B_w * B_1 + S_A * B_0 * ((∑ q : Fin p, |A₁ k q|) * B_w * B_1) +
      S_a2 * B_w * B_1 + |ν| * (d : ℝ) * (∑ q : Fin p, |A₁ k q|) * B_w ^ 2 * |deriv (deriv σ) 0|
  let K₁ : Fin d → ℝ := fun k ↦ |ν| * (d : ℝ) * (∑ q : Fin p, |A₁ k q|) * B_w ^ 3 * L_2
  let C₀ : ℝ := (∑ k : Fin d, (|ell 0| + L_e * K₀ k)) +
    |lam0| * (|ell 0| + L_e * (S_A * B_w * B_1))
  let C₁ : ℝ := ∑ k : Fin d, L_e * K₁ k
  have hSA_nn : 0 ≤ S_A := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hSa2_nn : 0 ≤ S_a2 := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hAk_nn : ∀ k, 0 ≤ ∑ q : Fin p, |A₁ k q| := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hC₀_nn : 0 ≤ C₀ := by
    dsimp only [C₀, K₀, L_e, B_w, B_0, B_1]
    exact add_nonneg (Finset.sum_nonneg fun k _ ↦ by have := hAk_nn k; positivity) (by positivity)
  have hC₁_nn : 0 ≤ C₁ := by
    dsimp only [C₁, K₁, L_e, B_w, L_2]
    exact Finset.sum_nonneg fun k _ ↦ by have := hAk_nn k; positivity
  refine ⟨C₀, C₁, hC₀_nn, hC₁_nn,
    (integrable_const C₀).add ((integrable_norm_toSpaceTime hMom).const_mul C₁), ?_⟩
  intro W hW xt
  set z := toSpaceTime xt.1 xt.2
  have hdiv_le : |spatialDiv (netVel σ A₁ W) xt| ≤ S_A * B_w * B_1 := by
    rw [spatialDiv_netVel hσ]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ m : Fin d, |⟪hadamard (velRow A₁ m) (spatialWeightCol W m), hiddenAct (deriv σ) W z⟫|
        ≤ ∑ m : Fin d, ((∑ q : Fin p, |A₁ m q|) * B_w) * B_1 :=
          Finset.sum_le_sum fun m _ ↦ by
            refine (abs_inner_hiddenAct_le_const hBσ' _ W z).trans
              (mul_le_mul_of_nonneg_right ?_ (le_max_right Bσ' 0))
            rw [Finset.sum_mul]; refine Finset.sum_le_sum fun q _ ↦ ?_
            simp only [hadamard_apply, velRow_apply, spatialWeightCol_apply, abs_mul]
            exact mul_le_mul_of_nonneg_left
              ((abs_euclidean_apply_le_norm (rowVec W q) _).trans
                ((hBw W hW q).trans (le_max_left Bw 0))) (abs_nonneg _)
      _ = S_A * B_w * B_1 := by simp only [S_A, Finset.sum_mul]
  rw [residualLoss_def]; simp only [pinnNet_fst, pinnNet_snd]
  have h1 : (fun y ↦ netVel σ A₁ W y) = netVel σ A₁ W := rfl
  have h2 : (fun y ↦ netPress σ a₂ W y) = netPress σ a₂ W := rfl
  rw [h1, h2]
  have hsum_k : |∑ k : Fin d, ell (nsMomentumResidual ν (netVel σ A₁ W) (netPress σ a₂ W) xt k)| ≤
      (∑ k : Fin d, (|ell 0| + L_e * K₀ k)) + C₁ * ‖z‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k : Fin d, |ell (nsMomentumResidual ν (netVel σ A₁ W) (netPress σ a₂ W) xt k)|
        ≤ ∑ k : Fin d, ((|ell 0| + L_e * K₀ k) + L_e * K₁ k * ‖z‖) :=
          Finset.sum_le_sum fun k _ ↦ by
            have hlip := abs_apply_of_abs_sub_le hell
              (nsMomentumResidual ν (netVel σ A₁ W) (netPress σ a₂ W) xt k)
            have hmk : L_e * |nsMomentumResidual ν (netVel σ A₁ W) (netPress σ a₂ W) xt k| ≤
                L_e * (K₀ k + K₁ k * ‖z‖) :=
              mul_le_mul_of_nonneg_left
                (abs_nsMomentumResidual_pinnNet_le hσ hσ' hBσ hBσ' hLσ'' ν A₁ a₂ (hBw W hW) xt k)
                (le_max_right L_ell 0)
            linarith
      _ = (∑ k : Fin d, (|ell 0| + L_e * K₀ k)) + C₁ * ‖z‖ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  have hdiv_ell : |lam0 * ell (spatialDiv (netVel σ A₁ W) xt)| ≤
      |lam0| * (|ell 0| + L_e * (S_A * B_w * B_1)) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_apply_of_abs_sub_le hell _).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hdiv_le (le_max_right L_ell 0))))
      (abs_nonneg lam0)
  have htri := abs_add_le
    (∑ k : Fin d, ell (nsMomentumResidual ν (netVel σ A₁ W) (netPress σ a₂ W) xt k))
    (lam0 * ell (spatialDiv (netVel σ A₁ W) xt))
  have hgoal : (∑ k : Fin d, (|ell 0| + L_e * K₀ k)) + C₁ * ‖z‖ +
      |lam0| * (|ell 0| + L_e * (S_A * B_w * B_1)) = C₀ + C₁ * ‖z‖ := by
    dsimp only [C₀]; ring
  linarith

/-- Image-class corollary of `exists_integrable_envelope_residualLoss` matching empirical
symmetrization hypotheses on `(fun h ↦ residualLoss ell ν lam0 h) '' (pinnNet σ A₁ a₂ '' 𝒞)`. -/
theorem exists_integrable_envelope_residualLoss_image {p d : ℕ}
    {D₁ : Measure (SpacePoint d × ℝ)} [IsProbabilityMeasure D₁] {Cz : ℝ}
    (hMom : HasInteriorMomentBound D₁ Cz) {ell σ : ℝ → ℝ} {L_ell Bσ Bσ' Lσ'' Bw : ℝ}
    (hell : ∀ a b, |ell a - ell b| ≤ L_ell * |a - b|)
    (hσ : Differentiable ℝ σ) (hσ' : Differentiable ℝ (deriv σ))
    (hBσ : ∀ x, |σ x| ≤ Bσ) (hBσ' : ∀ x, |deriv σ x| ≤ Bσ')
    (hLσ'' : ∀ a b, |deriv (deriv σ) a - deriv (deriv σ) b| ≤ Lσ'' * |a - b|)
    (ν lam0 : ℝ) (A₁ : Matrix (Fin d) (Fin p) ℝ) (a₂ : HiddenVec p)
    {𝒞 : Set (Matrix (Fin p) (Fin (d + 1)) ℝ)}
    (hBw : ∀ W ∈ 𝒞, ∀ q : Fin p, ‖rowVec W q‖ ≤ Bw) :
    ∃ M₁ : SpacePoint d × ℝ → ℝ, Integrable M₁ D₁ ∧
      ∀ f ∈ (fun h ↦ residualLoss ell ν lam0 h) '' (pinnNet σ A₁ a₂ '' 𝒞),
        ∀ xt : SpacePoint d × ℝ, |f xt| ≤ M₁ xt := by
  obtain ⟨C₀, C₁, _, _, hint, hbd⟩ := exists_integrable_envelope_residualLoss
    hMom hell hσ hσ' hBσ hBσ' hLσ'' ν lam0 A₁ a₂ hBw
  refine ⟨fun xt ↦ C₀ + C₁ * ‖toSpaceTime xt.1 xt.2‖, hint, ?_⟩
  rintro _ ⟨_, ⟨W, hW, rfl⟩, rfl⟩ xt; exact hbd W hW xt

/-- Uniform $L^1(D_2)$ integrable envelope $M_2$ for `initialLoss` across all weight matrices `W`
when `σ` is bounded by `Bσ`, `ell` is Lipschitz, and `f₀` is `D₂`-integrable. -/
theorem exists_integrable_envelope_initialLoss {p d : ℕ}
    {D₂ : Measure (SpacePoint d)} [IsProbabilityMeasure D₂]
    {f₀ : SpacePoint d → SpacePoint d} (hf₀ : Integrable f₀ D₂)
    {ell σ : ℝ → ℝ} {L_ell Bσ : ℝ}
    (hell : ∀ a b, |ell a - ell b| ≤ L_ell * |a - b|) (hBσ : ∀ x, |σ x| ≤ Bσ)
    (lam1 : ℝ) (A₁ : Matrix (Fin d) (Fin p) ℝ) (a₂ : HiddenVec p) :
    ∃ M₂ : SpacePoint d → ℝ, Integrable M₂ D₂ ∧
      ∀ W : Matrix (Fin p) (Fin (d + 1)) ℝ, ∀ x₀ : SpacePoint d,
        |initialLoss ell lam1 f₀ (pinnNet σ A₁ a₂ W) x₀| ≤ M₂ x₀ := by
  let L_e := max L_ell 0
  let B_0 := max Bσ 0
  let D₀ : ℝ := |lam1| * ∑ k : Fin d, (|ell 0| + L_e * ((∑ q : Fin p, |A₁ k q|) * B_0))
  let D₁ : ℝ := |lam1| * (d : ℝ) * L_e
  refine ⟨fun x₀ ↦ D₀ + D₁ * ‖f₀ x₀‖,
    (integrable_const D₀).add (hf₀.norm.const_mul D₁), fun W x₀ ↦ ?_⟩
  rw [initialLoss_pinnNet_eq, abs_mul]
  have hsum : |∑ k : Fin d, ell (⟪velRow A₁ k, hiddenAct σ W (toSpaceTime x₀ 0)⟫ - f₀ x₀ k)| ≤
      (∑ k : Fin d, (|ell 0| + L_e * ((∑ q : Fin p, |A₁ k q|) * B_0))) +
        (d : ℝ) * L_e * ‖f₀ x₀‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k : Fin d, |ell (⟪velRow A₁ k, hiddenAct σ W (toSpaceTime x₀ 0)⟫ - f₀ x₀ k)|
        ≤ ∑ k : Fin d, ((|ell 0| + L_e * ((∑ q : Fin p, |A₁ k q|) * B_0)) + L_e * ‖f₀ x₀‖) :=
          Finset.sum_le_sum fun k _ ↦ by
            have hlip := abs_apply_of_abs_sub_le hell
              (⟪velRow A₁ k, hiddenAct σ W (toSpaceTime x₀ 0)⟫ - f₀ x₀ k)
            have hdiff : |⟪velRow A₁ k, hiddenAct σ W (toSpaceTime x₀ 0)⟫ - f₀ x₀ k| ≤
                (∑ q : Fin p, |A₁ k q|) * B_0 + ‖f₀ x₀‖ :=
              (abs_sub _ _).trans (add_le_add
                (abs_inner_hiddenAct_le_const hBσ (velRow A₁ k) W (toSpaceTime x₀ 0))
                (abs_euclidean_apply_le_norm (f₀ x₀) k))
            have hm := mul_le_mul_of_nonneg_left hdiff (le_max_right L_ell 0)
            linarith
      _ = (∑ k : Fin d, (|ell 0| + L_e * ((∑ q : Fin p, |A₁ k q|) * B_0))) +
            (d : ℝ) * L_e * ‖f₀ x₀‖ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  exact (mul_le_mul_of_nonneg_left hsum (abs_nonneg lam1)).trans_eq (by dsimp only [D₀, D₁]; ring)

/-- Image-class corollary of `exists_integrable_envelope_initialLoss` matching empirical
symmetrization hypotheses on `(fun h ↦ initialLoss ell lam1 f₀ h) '' (pinnNet σ A₁ a₂ '' 𝒞)`. -/
theorem exists_integrable_envelope_initialLoss_image {p d : ℕ}
    {D₂ : Measure (SpacePoint d)} [IsProbabilityMeasure D₂]
    {f₀ : SpacePoint d → SpacePoint d} (hf₀ : Integrable f₀ D₂)
    {ell σ : ℝ → ℝ} {L_ell Bσ : ℝ}
    (hell : ∀ a b, |ell a - ell b| ≤ L_ell * |a - b|) (hBσ : ∀ x, |σ x| ≤ Bσ)
    (lam1 : ℝ) (A₁ : Matrix (Fin d) (Fin p) ℝ) (a₂ : HiddenVec p)
    (𝒞 : Set (Matrix (Fin p) (Fin (d + 1)) ℝ)) :
    ∃ M₂ : SpacePoint d → ℝ, Integrable M₂ D₂ ∧
      ∀ f ∈ (fun h ↦ initialLoss ell lam1 f₀ h) '' (pinnNet σ A₁ a₂ '' 𝒞),
        ∀ x₀ : SpacePoint d, |f x₀| ≤ M₂ x₀ := by
  obtain ⟨M₂, hint, hbd⟩ := exists_integrable_envelope_initialLoss hf₀ hell hBσ lam1 A₁ a₂
  refine ⟨M₂, hint, ?_⟩
  rintro _ ⟨_, ⟨W, _, rfl⟩, rfl⟩ x₀; exact hbd W x₀

end Papers.arxiv_2603_23072
