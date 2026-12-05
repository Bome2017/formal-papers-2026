module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Goodman, Leonardo Colombo, Juan
   Giribet, "Observer-Based Estimation and Hydrostatic Inertia Modeling for Cooperative
   Transport of Variable-Inertia Loads with Quadrotors", arXiv:2602.24260 (v1),
   https://arxiv.org/abs/2602.24260. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2602_24260.Defs
public import Papers.arxiv_2602_24260.PersistentExcitation
public import PaperLib.Analysis.Matrix.MinEigenvalueViscosity
public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Online Load Mass Estimation, Error Dynamics, Energy Drift, and Proposition III.1

Formalizes Section III-A of Goodman, Colombo, and Giribet (`arXiv:2602.24260v1`) in the compiled
LaTeX numbering: disturbed mass regression and gradient update (Eqs. (15)–(16)), multivariable
chain-rule derivation and component/condensed/$2\times 2$ error dynamics (Eq. (17)), integral
concavity of $\lambda_{\min}$ and energy-drift excitation conditions (Eqs. (20)–(24)), and
Proposition III.1 (Eq. (28)) together with its estimator linkage and continuous-time eISS
corollary, under standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2602_24260
open Matrix Set Filter intervalIntegral
open MeasureTheory (volume)
open scoped Matrix Topology

/-! ## 1. Disturbed Mass Regression, Quadratic Cost, and Gradient-Descent Update -/
/-- Instantaneous mass-regression residual $r(\hat{\theta})$ (Eqs. (15)–(16)). -/
def massRegressionResidual {N : ℕ} (μ : Fin N → Fin 3 → ℝ) (mHat MHat : ℝ) (wL vL : Fin 3 → ℝ) :
    Fin 3 → ℝ := (∑ j : Fin N, μ j) - mHat • wL - MHat • vL
/-- Disturbed ideal mass regression relation Eq. (15) (`\label{eq: exact_mass_dyn}`). -/
def DisturbedMassRegression {N : ℕ} (μ : Fin N → Fin 3 → ℝ) (mθ Mθ : ℝ) (wL vL Δm : Fin 3 → ℝ) :
    Prop := (∑ j : Fin N, μ j) - mθ • wL - Mθ • vL + Δm = 0
theorem sum_mu_eq_of_disturbedMassRegression {N : ℕ} {μ : Fin N → Fin 3 → ℝ} {mθ Mθ : ℝ}
    {wL vL Δm : Fin 3 → ℝ} (h : DisturbedMassRegression μ mθ Mθ wL vL Δm) :
    (∑ j : Fin N, μ j) = mθ • wL + Mθ • vL - Δm := by
  ext k; have hk := congrFun h k; simp [Pi.add_apply, Pi.sub_apply] at hk ⊢; linarith
/-- Instantaneous quadratic mass-estimation cost $J(\hat{\theta})$ (line 387). -/
def massEstimationCost {N : ℕ} (μ : Fin N → Fin 3 → ℝ) (mHat MHat : ℝ) (wL vL : Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (massRegressionResidual μ mHat MHat wL vL ⬝ᵥ massRegressionResidual μ mHat MHat wL vL)
/-- Parameter sensitivity regressor vector
$\psi_i = \frac{\partial m_{\hat{\theta}}}{\partial \theta_i} w_L +
\frac{\partial M_{\hat{\theta}}}{\partial \theta_i} v_L$ (line 406). -/
def paramRegressorVec (dm_dθi dM_dθi : ℝ) (wL vL : Fin 3 → ℝ) : Fin 3 → ℝ :=
  dm_dθi • wL + dM_dθi • vL
/-- Gradient-descent parameter update law Eq. (16) (`\label{eq: theta_regressor}`, line 390). -/
def thetaUpdateLaw {N : ℕ} (γi dm_dθi dM_dθi : ℝ) (μ : Fin N → Fin 3 → ℝ) (mHat MHat : ℝ)
    (wL vL : Fin 3 → ℝ) : ℝ :=
  γi * (paramRegressorVec dm_dθi dM_dθi wL vL ⬝ᵥ massRegressionResidual μ mHat MHat wL vL)
theorem hasDerivAt_massEstimationCost {N : ℕ} (μ : Fin N → Fin 3 → ℝ) (mModel MModel : ℝ → ℝ)
    (dm_dθi dM_dθi θi₀ : ℝ) (wL vL : Fin 3 → ℝ) (hm : HasDerivAt mModel dm_dθi θi₀)
    (hM : HasDerivAt MModel dM_dθi θi₀) :
    HasDerivAt (fun θi ↦ massEstimationCost μ (mModel θi) (MModel θi) wL vL)
      (-(paramRegressorVec dm_dθi dM_dθi wL vL ⬝ᵥ
        massRegressionResidual μ (mModel θi₀) (MModel θi₀) wL vL)) θi₀ := by
  let r : ℝ → Fin 3 → ℝ := fun θi ↦ massRegressionResidual μ (mModel θi) (MModel θi) wL vL
  let ψ : Fin 3 → ℝ := paramRegressorVec dm_dθi dM_dθi wL vL
  have hr : ∀ k : Fin 3, HasDerivAt (fun θi ↦ r θi k) (-ψ k) θi₀ := fun k ↦
    ((((hasDerivAt_const θi₀ ((∑ j : Fin N, μ j) k)).sub (hm.mul_const (wL k))).sub
      (hM.mul_const (vL k))).congr_deriv (by simp [ψ, paramRegressorVec]; ring))
  have hsum : HasDerivAt (fun θi ↦ ∑ k : Fin 3, r θi k * r θi k)
      (∑ k : Fin 3, (-ψ k * r θi₀ k + r θi₀ k * -ψ k)) θi₀ :=
    HasDerivAt.fun_sum fun k _ ↦ (hr k).mul (hr k)
  change HasDerivAt (fun θi ↦ (1 / 2 : ℝ) * ∑ k : Fin 3, r θi k * r θi k) _ θi₀
  exact (hsum.const_mul (1 / 2 : ℝ)).congr_deriv
    (by simp only [dotProduct, ψ, r, Fin.sum_univ_three]; ring)
theorem neg_mul_deriv_massEstimationCost_eq_thetaUpdateLaw {N : ℕ} (γi : ℝ) (μ : Fin N → Fin 3 → ℝ)
    (mModel MModel : ℝ → ℝ) (dm_dθi dM_dθi θi₀ : ℝ) (wL vL : Fin 3 → ℝ)
    (hm : HasDerivAt mModel dm_dθi θi₀) (hM : HasDerivAt MModel dM_dθi θi₀) :
    -γi * deriv (fun θi ↦ massEstimationCost μ (mModel θi) (MModel θi) wL vL) θi₀ =
      thetaUpdateLaw γi dm_dθi dM_dθi μ (mModel θi₀) (MModel θi₀) wL vL := by
  rw [(hasDerivAt_massEstimationCost μ mModel MModel dm_dθi dM_dθi θi₀ wL vL hm hM).deriv,
    thetaUpdateLaw]; ring

/-! ## 2. Estimation Error Dynamics: Chain-Rule Derivation, Condensed, and $2 \times 2$ Forms -/
/-- Mass estimation error $e_m = m_{\hat{\theta}} - m_\theta$ (line 392). -/
def massEstError (mHat mθ : ℝ) : ℝ := mHat - mθ
/-- Mass-rate estimation error $e_M = M_{\hat{\theta}} - M_\theta$ (line 392). -/
def massRateEstError (MHat Mθ : ℝ) : ℝ := MHat - Mθ
/-- Model curvature difference term
$R_{\hat{\theta}} = \frac{\partial^2 m_{\hat{\theta}}}{\partial t^2} -
\frac{\partial^2 m_\theta}{\partial t^2}$ (line 410). -/
def massCurvatureTerm (dMHat_dt dMθ_dt : ℝ) : ℝ := dMHat_dt - dMθ_dt
/-- Error residual vector $\eta = e_m w_L + e_M v_L - \Delta_m$ (line 409). -/
def massErrorResidual (em eM : ℝ) (wL vL Δm : Fin 3 → ℝ) : Fin 3 → ℝ := em • wL + eM • vL - Δm
/-- Sign-exact error residual vector $\eta_+ = e_m w_L + e_M v_L + \Delta_m$ from Eq. (15). -/
def massErrorResidualExact (em eM : ℝ) (wL vL Δm : Fin 3 → ℝ) : Fin 3 → ℝ :=
  em • wL + eM • vL + Δm
theorem massRegressionResidual_eq_neg_exact {N : ℕ} {μ : Fin N → Fin 3 → ℝ} {mHat MHat mθ Mθ : ℝ}
    {wL vL Δm : Fin 3 → ℝ} (h : DisturbedMassRegression μ mθ Mθ wL vL Δm) :
    massRegressionResidual μ mHat MHat wL vL =
      -massErrorResidualExact (massEstError mHat mθ) (massRateEstError MHat Mθ) wL vL Δm := by
  ext k; rw [massRegressionResidual, sum_mu_eq_of_disturbedMassRegression h, massErrorResidualExact,
    massEstError, massRateEstError]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
/-- **Counterexample to the line-394 sign flip**: on $N = 4, k = 1$ with
`DisturbedMassRegression`, `thetaUpdateLaw` gives `-1`, whereas the printed line-394 formula
gives `+1 ≠ -1`. -/
theorem errata_theta_regressor_sign_counterexample :
    let μ : Fin 4 → Fin 3 → ℝ := fun _ ↦ (1 / 2 : ℝ) • e3Vec
    let γ : Fin 1 → ℝ := ![1]; let grad_m : Fin 1 → ℝ := ![1]; let grad_M : Fin 1 → ℝ := ![0]
    let wL : Fin 3 → ℝ := e3Vec; let vL : Fin 3 → ℝ := 0; let Δm : Fin 3 → ℝ := 0
    let em : ℝ := massEstError 3 2; let eM : ℝ := massRateEstError 0 0
    let ψ0 : Fin 3 → ℝ := paramRegressorVec (grad_m 0) (grad_M 0) wL vL
    DisturbedMassRegression μ 2 0 wL vL Δm ∧
      thetaUpdateLaw (γ 0) (grad_m 0) (grad_M 0) μ 3 0 wL vL = -1 ∧
      -(γ 0 * (ψ0 ⬝ᵥ massErrorResidualExact em eM wL vL Δm)) = -1 ∧
      γ 0 * (ψ0 ⬝ᵥ massErrorResidual em eM wL vL Δm) = 1 ∧
      thetaUpdateLaw (γ 0) (grad_m 0) (grad_M 0) μ 3 0 wL vL ≠
        γ 0 * (ψ0 ⬝ᵥ massErrorResidual em eM wL vL Δm) := by
  intro μ γ grad_m grad_M wL vL Δm em eM ψ0
  have hsum : (∑ j : Fin 4, μ j) = (2 : ℝ) • e3Vec := by ext i; fin_cases i <;> simp [μ]; norm_num
  have hreg : DisturbedMassRegression μ 2 0 wL vL Δm := by
    simp [DisturbedMassRegression, hsum, wL, vL, Δm]
  have hupd : thetaUpdateLaw (γ 0) (grad_m 0) (grad_M 0) μ 3 0 wL vL = -1 := by
    simp [thetaUpdateLaw, paramRegressorVec, massRegressionResidual, hsum, γ, grad_m, grad_M, wL,
      vL, dotProduct, Fin.sum_univ_three]; norm_num
  have hexact : -(γ 0 * (ψ0 ⬝ᵥ massErrorResidualExact em eM wL vL Δm)) = -1 := by
    simp [ψ0, paramRegressorVec, massErrorResidualExact, em, eM, massEstError, massRateEstError, γ,
      grad_m, grad_M, wL, vL, Δm]; norm_num
  have hprinted : γ 0 * (ψ0 ⬝ᵥ massErrorResidual em eM wL vL Δm) = 1 := by
    simp [ψ0, paramRegressorVec, massErrorResidual, em, eM, massEstError, massRateEstError, γ,
      grad_m, grad_M, wL, vL, Δm]; norm_num
  exact ⟨hreg, hupd, hexact, hprinted, by rw [hupd, hprinted]; norm_num⟩
/-- Regressor matrix $\Phi \in \mathbb{R}^{k \times 3}$ (line 415). -/
def regressorMatrix {k : ℕ} (grad_m grad_M : Fin k → ℝ) (wL vL : Fin 3 → ℝ) :
    Matrix (Fin k) (Fin 3) ℝ := vecMulVec grad_m wL + vecMulVec grad_M vL
@[simp] theorem regressorMatrix_mulVec_apply {k : ℕ} (grad_m grad_M : Fin k → ℝ)
    (wL vL η : Fin 3 → ℝ) (i : Fin k) :
    (regressorMatrix grad_m grad_M wL vL *ᵥ η) i =
      paramRegressorVec (grad_m i) (grad_M i) wL vL ⬝ᵥ η := by
  simp only [regressorMatrix, paramRegressorVec, mulVec, dotProduct, Matrix.add_apply,
    vecMulVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
/-- Continuous linear functional $v \mapsto g \cdot v$ on $\mathbb{R}^k$. -/
def dotProductCLM {k : ℕ} (g : Fin k → ℝ) : (Fin k → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin k, g i • ContinuousLinearMap.proj (R := ℝ) i
@[simp] theorem dotProductCLM_apply {k : ℕ} (g v : Fin k → ℝ) : dotProductCLM g v = g ⬝ᵥ v := by
  simp [dotProductCLM, dotProduct]
private theorem dotProduct_thetaUpdateLaw_eq_neg {N k : ℕ} {γ grad_m grad_M x : Fin k → ℝ}
    {μ : Fin N → Fin 3 → ℝ} {mHat MHat mθ Mθ : ℝ} {wL vL Δm : Fin 3 → ℝ}
    (hreg : DisturbedMassRegression μ mθ Mθ wL vL Δm) :
    x ⬝ᵥ (fun i ↦ thetaUpdateLaw (γ i) (grad_m i) (grad_M i) μ mHat MHat wL vL) =
      -(x ⬝ᵥ (diagonal γ *ᵥ (regressorMatrix grad_m grad_M wL vL *ᵥ
        massErrorResidualExact (massEstError mHat mθ) (massRateEstError MHat Mθ) wL vL Δm))) := by
  have hres := massRegressionResidual_eq_neg_exact (mHat := mHat) (MHat := MHat) hreg
  change ∑ i : Fin k, x i * thetaUpdateLaw (γ i) (grad_m i) (grad_M i) μ mHat MHat wL vL =
    -(∑ i : Fin k, x i * (diagonal γ *ᵥ (regressorMatrix grad_m grad_M wL vL *ᵥ
      massErrorResidualExact (massEstError mHat mθ) (massRateEstError MHat Mθ) wL vL Δm)) i)
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [thetaUpdateLaw, hres, dotProduct_neg, mulVec_diagonal, regressorMatrix_mulVec_apply]; ring
/-- **Multivariable chain-rule derivation of $\dot{e}_m$ from Eqs. (15)–(16)**. -/
theorem hasDerivAt_massEstError_of_thetaUpdateLaw {N k : ℕ}
    {mModel MModel : (Fin k → ℝ) → ℝ → ℝ} {θHat : ℝ → Fin k → ℝ} {θ γ grad_m grad_M : Fin k → ℝ}
    {μ : Fin N → Fin 3 → ℝ} {wL vL Δm : Fin 3 → ℝ} {t : ℝ}
    (hm_hat : HasFDerivAt (fun p : (Fin k → ℝ) × ℝ ↦ mModel p.1 p.2)
      (ContinuousLinearMap.coprod (dotProductCLM grad_m)
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (MModel (θHat t) t))) (θHat t, t))
    (hm_true : HasDerivAt (fun s ↦ mModel θ s) (MModel θ t) t)
    (hθHat : ∀ i : Fin k, HasDerivAt (fun s ↦ θHat s i)
      (thetaUpdateLaw (γ i) (grad_m i) (grad_M i) μ (mModel (θHat t) t) (MModel (θHat t) t) wL vL)
      t) (hreg : DisturbedMassRegression μ (mModel θ t) (MModel θ t) wL vL Δm) :
    HasDerivAt (fun s ↦ massEstError (mModel (θHat s) s) (mModel θ s))
      (massRateEstError (MModel (θHat t) t) (MModel θ t) -
        grad_m ⬝ᵥ (diagonal γ *ᵥ (regressorMatrix grad_m grad_M wL vL *ᵥ
          massErrorResidualExact (massEstError (mModel (θHat t) t) (mModel θ t))
            (massRateEstError (MModel (θHat t) t) (MModel θ t)) wL vL Δm))) t := by
  have hcomp := HasFDerivAt.comp_hasDerivAt (f := fun s ↦ (θHat s, s)) t hm_hat
    ((hasDerivAt_pi.mpr hθHat).prodMk (hasDerivAt_id' t))
  have hcomp' : HasDerivAt (fun s ↦ mModel (θHat s) s)
      (grad_m ⬝ᵥ (fun i ↦ thetaUpdateLaw (γ i) (grad_m i) (grad_M i) μ
        (mModel (θHat t) t) (MModel (θHat t) t) wL vL) + MModel (θHat t) t) t := by
    simpa [Function.comp_def, ContinuousLinearMap.coprod_apply] using hcomp
  refine (hcomp'.sub hm_true).congr_deriv ?_
  rw [dotProduct_thetaUpdateLaw_eq_neg hreg, massRateEstError]; ring
/-- **Multivariable chain-rule derivation of $\dot{e}_M$ from Eqs. (15)–(16)**. -/
theorem hasDerivAt_massRateEstError_of_thetaUpdateLaw {N k : ℕ}
    {mModel MModel : (Fin k → ℝ) → ℝ → ℝ} {θHat : ℝ → Fin k → ℝ} {θ γ grad_m grad_M : Fin k → ℝ}
    {μ : Fin N → Fin 3 → ℝ} {wL vL Δm : Fin 3 → ℝ} {dMHat_dt dMθ_dt t : ℝ}
    (hM_hat : HasFDerivAt (fun p : (Fin k → ℝ) × ℝ ↦ MModel p.1 p.2)
      (ContinuousLinearMap.coprod (dotProductCLM grad_M)
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) dMHat_dt)) (θHat t, t))
    (hM_true : HasDerivAt (fun s ↦ MModel θ s) dMθ_dt t)
    (hθHat : ∀ i : Fin k, HasDerivAt (fun s ↦ θHat s i)
      (thetaUpdateLaw (γ i) (grad_m i) (grad_M i) μ (mModel (θHat t) t) (MModel (θHat t) t) wL vL)
      t) (hreg : DisturbedMassRegression μ (mModel θ t) (MModel θ t) wL vL Δm) :
    HasDerivAt (fun s ↦ massRateEstError (MModel (θHat s) s) (MModel θ s))
      (massCurvatureTerm dMHat_dt dMθ_dt -
        grad_M ⬝ᵥ (diagonal γ *ᵥ (regressorMatrix grad_m grad_M wL vL *ᵥ
          massErrorResidualExact (massEstError (mModel (θHat t) t) (mModel θ t))
            (massRateEstError (MModel (θHat t) t) (MModel θ t)) wL vL Δm))) t := by
  have hcomp := HasFDerivAt.comp_hasDerivAt (f := fun s ↦ (θHat s, s)) t hM_hat
    ((hasDerivAt_pi.mpr hθHat).prodMk (hasDerivAt_id' t))
  have hcomp' : HasDerivAt (fun s ↦ MModel (θHat s) s)
      (grad_M ⬝ᵥ (fun i ↦ thetaUpdateLaw (γ i) (grad_m i) (grad_M i) μ
        (mModel (θHat t) t) (MModel (θHat t) t) wL vL) + dMHat_dt) t := by
    simpa [Function.comp_def, ContinuousLinearMap.coprod_apply] using hcomp
  refine (hcomp'.sub hM_true).congr_deriv ?_
  rw [dotProduct_thetaUpdateLaw_eq_neg hreg, massCurvatureTerm]; ring
/-- Componentwise right-hand side of $\dot{e}_m$ (line 398). -/
def massErrorDerivComponent {k : ℕ} (em eM : ℝ) (γ grad_m grad_M : Fin k → ℝ)
    (wL vL Δm : Fin 3 → ℝ) : ℝ :=
  eM - ∑ i : Fin k, γ i * grad_m i *
    (paramRegressorVec (grad_m i) (grad_M i) wL vL ⬝ᵥ massErrorResidual em eM wL vL Δm)
/-- Componentwise right-hand side of $\dot{e}_M$ (line 401). -/
def massRateErrorDerivComponent {k : ℕ} (em eM Rθ : ℝ) (γ grad_m grad_M : Fin k → ℝ)
    (wL vL Δm : Fin 3 → ℝ) : ℝ :=
  Rθ - ∑ i : Fin k, γ i * grad_M i *
    (paramRegressorVec (grad_m i) (grad_M i) wL vL ⬝ᵥ massErrorResidual em eM wL vL Δm)
/-- Condensed matrix-form right-hand side of $\dot{e}_m$ (line 412). -/
def massErrorDerivCondensed {k : ℕ} (em eM : ℝ) (γ grad_m grad_M : Fin k → ℝ)
    (wL vL Δm : Fin 3 → ℝ) : ℝ :=
  eM - grad_m ⬝ᵥ (diagonal γ *ᵥ (regressorMatrix grad_m grad_M wL vL *ᵥ
    massErrorResidual em eM wL vL Δm))
/-- Condensed matrix-form right-hand side of $\dot{e}_M$ (line 412). -/
def massRateErrorDerivCondensed {k : ℕ} (em eM Rθ : ℝ) (γ grad_m grad_M : Fin k → ℝ)
    (wL vL Δm : Fin 3 → ℝ) : ℝ :=
  Rθ - grad_M ⬝ᵥ (diagonal γ *ᵥ (regressorMatrix grad_m grad_M wL vL *ᵥ
    massErrorResidual em eM wL vL Δm))
theorem massErrorDerivComponent_eq_condensed {k : ℕ} (em eM : ℝ) (γ grad_m grad_M : Fin k → ℝ)
    (wL vL Δm : Fin 3 → ℝ) :
    massErrorDerivComponent em eM γ grad_m grad_M wL vL Δm =
      massErrorDerivCondensed em eM γ grad_m grad_M wL vL Δm := by
  unfold massErrorDerivComponent massErrorDerivCondensed; congr 1
  simp only [dotProduct, mulVec_diagonal, regressorMatrix_mulVec_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring
theorem massRateErrorDerivComponent_eq_condensed {k : ℕ} (em eM Rθ : ℝ)
    (γ grad_m grad_M : Fin k → ℝ) (wL vL Δm : Fin 3 → ℝ) :
    massRateErrorDerivComponent em eM Rθ γ grad_m grad_M wL vL Δm =
      massRateErrorDerivCondensed em eM Rθ γ grad_m grad_M wL vL Δm := by
  unfold massRateErrorDerivComponent massRateErrorDerivCondensed; congr 1
  simp only [dotProduct, mulVec_diagonal, regressorMatrix_mulVec_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring
theorem dotProduct_diagonal_mulVec_regressorMatrix {k : ℕ} (γ x grad_m grad_M : Fin k → ℝ)
    (wL vL u : Fin 3 → ℝ) :
    x ⬝ᵥ (diagonal γ *ᵥ (regressorMatrix grad_m grad_M wL vL *ᵥ u)) =
      gainInner γ x grad_m * (wL ⬝ᵥ u) + gainInner γ x grad_M * (vL ⬝ᵥ u) := by
  simp only [gainInner_eq_sum, dotProduct, mulVec_diagonal, regressorMatrix_mulVec_apply,
    paramRegressorVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring
/-- Entry $S_{11}$ of the $2 \times 2$ error matrix (line 426). -/
def errorMatS11 {k : ℕ} (γ grad_m grad_M : Fin k → ℝ) (wL vL : Fin 3 → ℝ) : ℝ :=
  gainNormSq γ grad_m * (wL ⬝ᵥ wL) + gainInner γ grad_m grad_M * (wL ⬝ᵥ vL)
/-- Entry $(A_{\mathrm{err}})_{12}$ of the $2 \times 2$ linear error matrix. -/
def errorMatA12 {k : ℕ} (γ grad_m grad_M : Fin k → ℝ) (wL vL : Fin 3 → ℝ) : ℝ :=
  gainNormSq γ grad_m * (wL ⬝ᵥ vL) + gainInner γ grad_m grad_M * (vL ⬝ᵥ vL) - 1
/-- Entry $(A_{\mathrm{err}})_{21}$ of the $2 \times 2$ linear error matrix. -/
def errorMatA21 {k : ℕ} (γ grad_m grad_M : Fin k → ℝ) (wL vL : Fin 3 → ℝ) : ℝ :=
  gainInner γ grad_m grad_M * (wL ⬝ᵥ wL) + gainNormSq γ grad_M * (wL ⬝ᵥ vL)
/-- Off-diagonal entry $S_{12}$ printed in lines 427–428. -/
def errorMatS12 {k : ℕ} (γ grad_m grad_M : Fin k → ℝ) (wL vL : Fin 3 → ℝ) : ℝ :=
  gainNormSq γ grad_m * (wL ⬝ᵥ vL) + gainInner γ grad_m grad_M * (vL ⬝ᵥ vL) +
    gainInner γ grad_m grad_M * (wL ⬝ᵥ wL) + gainNormSq γ grad_M * (wL ⬝ᵥ vL) - 1
/-- Entry $S_{22}$ of the $2 \times 2$ error matrix (line 429). -/
def errorMatS22 {k : ℕ} (γ grad_m grad_M : Fin k → ℝ) (wL vL : Fin 3 → ℝ) : ℝ :=
  gainInner γ grad_m grad_M * (wL ⬝ᵥ vL) + gainNormSq γ grad_M * (vL ⬝ᵥ vL)
theorem errorMatS12_eq_add {k : ℕ} (γ grad_m grad_M : Fin k → ℝ) (wL vL : Fin 3 → ℝ) :
    errorMatS12 γ grad_m grad_M wL vL =
      errorMatA12 γ grad_m grad_M wL vL + errorMatA21 γ grad_m grad_M wL vL := by
  unfold errorMatS12 errorMatA12 errorMatA21; ring
/-- The true $2 \times 2$ linear error matrix $A_{\mathrm{err}}$. -/
def errorDynamicsMatrix {k : ℕ} (γ grad_m grad_M : Fin k → ℝ) (wL vL : Fin 3 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  ![![errorMatS11 γ grad_m grad_M wL vL, errorMatA12 γ grad_m grad_M wL vL],
    ![errorMatA21 γ grad_m grad_M wL vL, errorMatS22 γ grad_m grad_M wL vL]]
/-- The symmetric matrix $S$ with unhalved off-diagonal entry $S_{12}$ in lines 425–430. -/
def paperSymmetricErrorMatrix {k : ℕ} (γ grad_m grad_M : Fin k → ℝ) (wL vL : Fin 3 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  ![![errorMatS11 γ grad_m grad_M wL vL, errorMatS12 γ grad_m grad_M wL vL],
    ![errorMatS12 γ grad_m grad_M wL vL, errorMatS22 γ grad_m grad_M wL vL]]
/-- The true symmetric part $S_{\mathrm{sym}}$ of $A_{\mathrm{err}}$. -/
def symmetricPartErrorMatrix {k : ℕ} (γ grad_m grad_M : Fin k → ℝ) (wL vL : Fin 3 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  ![![errorMatS11 γ grad_m grad_M wL vL, (1 / 2 : ℝ) * errorMatS12 γ grad_m grad_M wL vL],
    ![(1 / 2 : ℝ) * errorMatS12 γ grad_m grad_M wL vL, errorMatS22 γ grad_m grad_M wL vL]]
/-- Disturbance vector $\Delta$ for the condensed 2D error dynamics. -/
def errorDisturbanceVec {k : ℕ} (Rθ : ℝ) (γ grad_m grad_M : Fin k → ℝ) (wL vL Δm : Fin 3 → ℝ) :
    Fin 2 → ℝ :=
  ![grad_m ⬝ᵥ (diagonal γ *ᵥ (regressorMatrix grad_m grad_M wL vL *ᵥ Δm)),
    Rθ + grad_M ⬝ᵥ (diagonal γ *ᵥ (regressorMatrix grad_m grad_M wL vL *ᵥ Δm))]
/-- Disturbance vector $\Delta$ as written in lines 432–435. -/
def paperErrorDisturbanceVec {k : ℕ} (Rθ : ℝ) (γ grad_m grad_M : Fin k → ℝ)
    (wL vL Δm : Fin 3 → ℝ) : Fin 2 → ℝ :=
  ![-(grad_m ⬝ᵥ (diagonal γ *ᵥ (regressorMatrix grad_m grad_M wL vL *ᵥ Δm))),
    Rθ - grad_M ⬝ᵥ (diagonal γ *ᵥ (regressorMatrix grad_m grad_M wL vL *ᵥ Δm))]
/-- The condensed error dynamics of line 412 equals $-A_{\mathrm{err}} \xi + \Delta$. -/
theorem condensedErrorDynamics_eq_matrix_form {k : ℕ} (em eM Rθ : ℝ) (γ grad_m grad_M : Fin k → ℝ)
    (wL vL Δm : Fin 3 → ℝ) :
    ![massErrorDerivCondensed em eM γ grad_m grad_M wL vL Δm,
      massRateErrorDerivCondensed em eM Rθ γ grad_m grad_M wL vL Δm] =
      -(errorDynamicsMatrix γ grad_m grad_M wL vL *ᵥ ![em, eM]) +
        errorDisturbanceVec Rθ γ grad_m grad_M wL vL Δm := by
  ext i; fin_cases i
  · change massErrorDerivCondensed em eM γ grad_m grad_M wL vL Δm =
      (-(errorDynamicsMatrix γ grad_m grad_M wL vL *ᵥ ![em, eM]) +
        errorDisturbanceVec Rθ γ grad_m grad_M wL vL Δm) 0
    dsimp [massErrorDerivCondensed, errorDisturbanceVec]
    rw [dotProduct_diagonal_mulVec_regressorMatrix, dotProduct_diagonal_mulVec_regressorMatrix]
    simp only [massErrorResidual, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul,
      dotProduct_comm vL wL]
    simp only [errorDynamicsMatrix, errorMatS11, errorMatA12, gainNormSq_def, mulVec, dotProduct,
      Fin.sum_univ_two, cons_val_zero, cons_val_one]; ring
  · change massRateErrorDerivCondensed em eM Rθ γ grad_m grad_M wL vL Δm =
      (-(errorDynamicsMatrix γ grad_m grad_M wL vL *ᵥ ![em, eM]) +
        errorDisturbanceVec Rθ γ grad_m grad_M wL vL Δm) 1
    dsimp [massRateErrorDerivCondensed, errorDisturbanceVec]
    rw [dotProduct_diagonal_mulVec_regressorMatrix, dotProduct_diagonal_mulVec_regressorMatrix]
    simp only [massErrorResidual, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul,
      dotProduct_comm vL wL]
    simp only [gainInner_comm γ grad_M grad_m, errorDynamicsMatrix, errorMatA21, errorMatS22,
      gainNormSq_def, mulVec, dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one]; ring
/-- The exact Eq. (15)+Eq. (16) condensed error dynamics (using `massErrorResidualExact`) equals
$-A_{\mathrm{err}} \xi + \Delta_{\mathrm{paper}}$ with the disturbance signs of lines 432–435. -/
theorem condensedErrorDynamics_exact_eq_matrix_form {k : ℕ} (em eM Rθ : ℝ)
    (γ grad_m grad_M : Fin k → ℝ) (wL vL Δm : Fin 3 → ℝ) :
    ![eM - grad_m ⬝ᵥ (diagonal γ *ᵥ (regressorMatrix grad_m grad_M wL vL *ᵥ
          massErrorResidualExact em eM wL vL Δm)),
      Rθ - grad_M ⬝ᵥ (diagonal γ *ᵥ (regressorMatrix grad_m grad_M wL vL *ᵥ
          massErrorResidualExact em eM wL vL Δm))] =
      -(errorDynamicsMatrix γ grad_m grad_M wL vL *ᵥ ![em, eM]) +
        paperErrorDisturbanceVec Rθ γ grad_m grad_M wL vL Δm := by
  have hres : massErrorResidual em eM wL vL (-Δm) = massErrorResidualExact em eM wL vL Δm := by
    simp [massErrorResidual, massErrorResidualExact]
  have hdist : errorDisturbanceVec Rθ γ grad_m grad_M wL vL (-Δm) =
      paperErrorDisturbanceVec Rθ γ grad_m grad_M wL vL Δm := by
    ext i; fin_cases i <;>
      simp [errorDisturbanceVec, paperErrorDisturbanceVec, mulVec_neg, dotProduct_neg,
        sub_eq_add_neg]
  simpa [massErrorDerivCondensed, massRateErrorDerivCondensed, hres, hdist] using
    condensedErrorDynamics_eq_matrix_form em eM Rθ γ grad_m grad_M wL vL (-Δm)
theorem isSymm_paperSymmetricErrorMatrix {k : ℕ} (γ grad_m grad_M : Fin k → ℝ)
    (wL vL : Fin 3 → ℝ) : (paperSymmetricErrorMatrix γ grad_m grad_M wL vL).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem isSymm_symmetricPartErrorMatrix {k : ℕ} (γ grad_m grad_M : Fin k → ℝ)
    (wL vL : Fin 3 → ℝ) : (symmetricPartErrorMatrix γ grad_m grad_M wL vL).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem symmetricPartErrorMatrix_quadratic_eq {k : ℕ} (γ grad_m grad_M : Fin k → ℝ)
    (wL vL : Fin 3 → ℝ) (ξ : Fin 2 → ℝ) :
    symmetricPartErrorMatrix γ grad_m grad_M wL vL =
      (1 / 2 : ℝ) • (errorDynamicsMatrix γ grad_m grad_M wL vL +
          (errorDynamicsMatrix γ grad_m grad_M wL vL)ᵀ) ∧
      ξ ⬝ᵥ (errorDynamicsMatrix γ grad_m grad_M wL vL *ᵥ ξ) =
        ξ ⬝ᵥ (symmetricPartErrorMatrix γ grad_m grad_M wL vL *ᵥ ξ) := by
  refine ⟨?_, ?_⟩
  · ext i j
    change symmetricPartErrorMatrix γ grad_m grad_M wL vL i j =
      (1 / 2 : ℝ) * (errorDynamicsMatrix γ grad_m grad_M wL vL i j +
        errorDynamicsMatrix γ grad_m grad_M wL vL j i)
    fin_cases i <;> fin_cases j <;>
      simp [symmetricPartErrorMatrix, errorDynamicsMatrix, errorMatS12_eq_add] <;> ring
  · simp only [errorDynamicsMatrix, symmetricPartErrorMatrix, errorMatS12_eq_add, dotProduct,
      mulVec, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
/-- **Counterexample to Eq. (17) with unhalved symmetric $S_{12}$** (lines 421–430). -/
theorem errata_error_matrix_offDiag_counterexample :
    let γ : Fin 2 → ℝ := ![1, 1]
    let grad_m : Fin 2 → ℝ := ![deriv (fun m₀ ↦ viscousLeakMassModel m₀ 1 0) 1,
      deriv (fun lam ↦ viscousLeakMassModel 1 lam 0) 1]
    let grad_M : Fin 2 → ℝ := ![deriv (fun m₀ ↦ viscousLeakMassRate m₀ 1 0) 1,
      deriv (fun lam ↦ viscousLeakMassRate 1 lam 0) 1]
    let wL : Fin 3 → ℝ := ![1, 0, 0]; let vL : Fin 3 → ℝ := ![0, 1, 0]; let ξ : Fin 2 → ℝ := ![1, 1]
    grad_m = ![1, 0] ∧ grad_M = ![-1, -1] ∧
      ![massErrorDerivCondensed 1 1 γ grad_m grad_M wL vL 0,
        massRateErrorDerivCondensed 1 1 0 γ grad_m grad_M wL vL 0] = ![1, -1] ∧
      -(paperSymmetricErrorMatrix γ grad_m grad_M wL vL *ᵥ ξ) = ![2, 1] ∧
      ![massErrorDerivCondensed 1 1 γ grad_m grad_M wL vL 0,
        massRateErrorDerivCondensed 1 1 0 γ grad_m grad_M wL vL 0] ≠
        -(paperSymmetricErrorMatrix γ grad_m grad_M wL vL *ᵥ ξ) ∧
      ξ ⬝ᵥ (errorDynamicsMatrix γ grad_m grad_M wL vL *ᵥ ξ) = 0 ∧
      ξ ⬝ᵥ (paperSymmetricErrorMatrix γ grad_m grad_M wL vL *ᵥ ξ) = -3 := by
  intro γ grad_m grad_M wL vL ξ
  have hgm : grad_m = ![1, 0] := by ext i; fin_cases i <;> simp [grad_m]
  have hgM : grad_M = ![-1, -1] := by
    ext i; fin_cases i <;>
      { change deriv (fun x : ℝ ↦ _ * _ * Real.exp (_ * 0)) 1 = -1; simp }
  have hcond : ![massErrorDerivCondensed 1 1 γ grad_m grad_M wL vL 0,
      massRateErrorDerivCondensed 1 1 0 γ grad_m grad_M wL vL 0] = ![1, -1] := by
    rw [hgm, hgM]; ext i; fin_cases i <;>
      simp [massErrorDerivCondensed, massRateErrorDerivCondensed, regressorMatrix,
        massErrorResidual, dotProduct, mulVec, Fin.sum_univ_two, Fin.sum_univ_three, γ, wL, vL]
  have hpaper : -(paperSymmetricErrorMatrix γ grad_m grad_M wL vL *ᵥ ξ) = ![2, 1] := by
    rw [hgm, hgM]; ext i; fin_cases i <;>
      simp [paperSymmetricErrorMatrix, errorMatS11, errorMatS12, errorMatS22, gainNormSq_def,
        gainInner_def, dotProduct, mulVec, Fin.sum_univ_two, Fin.sum_univ_three, γ, wL, vL, ξ]
    norm_num
  refine ⟨hgm, hgM, hcond, hpaper, ?_, ?_, ?_⟩
  · rw [hcond, hpaper]; intro h; have h0 := congrFun h 0; norm_num at h0
  · rw [hgm, hgM]; simp [errorDynamicsMatrix, errorMatS11, errorMatA12, errorMatA21, errorMatS22,
      gainNormSq_def, gainInner_def, dotProduct, mulVec, Fin.sum_univ_two, Fin.sum_univ_three, γ,
      wL, vL, ξ]
  · rw [hgm, hgM]; simp [paperSymmetricErrorMatrix, errorMatS11, errorMatS12, errorMatS22,
      gainNormSq_def, gainInner_def, dotProduct, mulVec, Fin.sum_univ_two, Fin.sum_univ_three, γ,
      wL, vL, ξ]; norm_num

/-! ## 3. Concavity of $\lambda_{\min}$, Gradient Bounds, and Energy-Drift Condition -/
/-- Entrywise interval integral $\int_a^b S(\tau)\, d\tau$ of a time-varying matrix family. -/
def matrixIntervalIntegral {d : ℕ} (S : ℝ → Matrix (Fin d) (Fin d) ℝ) (a b : ℝ) :
    Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ ∫ τ in a..b, S τ i j
@[simp] theorem matrixIntervalIntegral_apply {d : ℕ} (S : ℝ → Matrix (Fin d) (Fin d) ℝ) (a b : ℝ)
    (i j : Fin d) : matrixIntervalIntegral S a b i j = ∫ τ in a..b, S τ i j := by
  rw [matrixIntervalIntegral]; rfl
theorem isSymm_matrixIntervalIntegral {d : ℕ} {S : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hSymm : ∀ τ, (S τ).IsSymm) (a b : ℝ) : (matrixIntervalIntegral S a b).IsSymm := by
  ext i j; simp only [transpose_apply, matrixIntervalIntegral_apply]
  exact integral_congr fun τ _ ↦ (hSymm τ).apply i j
/-- **Integral concavity of $\lambda_{\min}$** (Section III-A, p. 4, line 458). -/
theorem integral_minEigenvalue_le_minEigenvalue_matrixIntervalIntegral {d : ℕ} [NeZero d]
    {S : ℝ → Matrix (Fin d) (Fin d) ℝ} (hS : Continuous S) (t : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    (∫ τ in t..(t + T), Matrix.minEigenvalue (S τ)) ≤
      Matrix.minEigenvalue (matrixIntervalIntegral S t (t + T)) := by
  obtain ⟨v, hv, hveq⟩ :=
    Matrix.exists_unit_dotProduct_eq_minEigenvalue (matrixIntervalIntegral S t (t + T))
  rw [← hveq]
  let f : Fin d → Fin d → ℝ → ℝ := fun i j τ ↦ v i * (S τ i j * v j)
  have hf_cont : ∀ i j, Continuous (f i j) := fun i j ↦ by unfold f; fun_prop
  have hsum_cont : ∀ i, Continuous fun τ ↦ ∑ j : Fin d, f i j τ := fun i ↦ by unfold f; fun_prop
  have hquad_eq :
      v ⬝ᵥ (matrixIntervalIntegral S t (t + T) *ᵥ v) = ∫ τ in t..(t + T), v ⬝ᵥ (S τ *ᵥ v) := by
    calc v ⬝ᵥ (matrixIntervalIntegral S t (t + T) *ᵥ v)
        = ∑ i : Fin d, ∑ j : Fin d, ∫ τ in t..(t + T), f i j τ := by
          simp only [dotProduct, mulVec, matrixIntervalIntegral_apply, Finset.mul_sum, f]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [← integral_mul_const, ← integral_const_mul]
      _ = ∑ i : Fin d, ∫ τ in t..(t + T), ∑ j : Fin d, f i j τ := Finset.sum_congr rfl fun i _ ↦
          (integral_finsetSum fun j _ ↦ (hf_cont i j).intervalIntegrable t (t + T)).symm
      _ = ∫ τ in t..(t + T), ∑ i : Fin d, ∑ j : Fin d, f i j τ :=
          (integral_finsetSum fun i _ ↦ (hsum_cont i).intervalIntegrable t (t + T)).symm
      _ = ∫ τ in t..(t + T), v ⬝ᵥ (S τ *ᵥ v) :=
          integral_congr fun τ _ ↦ by simp only [dotProduct, mulVec, Finset.mul_sum, f]
  rw [hquad_eq]
  have hq_cont : Continuous fun τ ↦ v ⬝ᵥ (S τ *ᵥ v) := by
    change Continuous fun τ ↦ ∑ i, v i * ∑ j, S τ i j * v j; fun_prop
  exact integral_mono_on (by linarith : t ≤ t + T)
    ((Matrix.continuous_minEigenvalue.comp hS).intervalIntegrable t (t + T))
    (hq_cont.intervalIntegrable t (t + T)) fun τ _ ↦ Matrix.minEigenvalue_le_dotProduct (S τ) hv
/-- Diagonal and determinant positivity of $\int_t^{t+T} S(\tau)\, d\tau$ (lines 458–463). -/
theorem matrixIntervalIntegral_fin_two_pos_conditions {S : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hSymm : ∀ τ, (S τ).IsSymm) {t T μ : ℝ} (hμ : 0 < μ)
    (hmin : μ ≤ Matrix.minEigenvalue (matrixIntervalIntegral S t (t + T))) :
    μ ≤ ∫ τ in t..(t + T), S τ 0 0 ∧ μ ≤ ∫ τ in t..(t + T), S τ 1 1 ∧
      μ ^ 2 ≤ (matrixIntervalIntegral S t (t + T)).det ∧
      0 < (matrixIntervalIntegral S t (t + T)).det := by
  set M := matrixIntervalIntegral S t (t + T)
  have he0 : (![(1 : ℝ), 0] : Fin 2 → ℝ) ⬝ᵥ ![1, 0] = 1 := by simp [dotProduct, Fin.sum_univ_two]
  have he1 : (![(0 : ℝ), 1] : Fin 2 → ℝ) ⬝ᵥ ![0, 1] = 1 := by simp [dotProduct, Fin.sum_univ_two]
  have h00 : Matrix.minEigenvalue M ≤ ∫ τ in t..(t + T), S τ 0 0 := by
    simpa [M, dotProduct, mulVec, Fin.sum_univ_two] using Matrix.minEigenvalue_le_dotProduct M he0
  have h11 : Matrix.minEigenvalue M ≤ ∫ τ in t..(t + T), S τ 1 1 := by
    simpa [M, dotProduct, mulVec, Fin.sum_univ_two] using Matrix.minEigenvalue_le_dotProduct M he1
  have hH : M.IsHermitian :=
    isHermitian_iff_isSymm.mpr (isSymm_matrixIntervalIntegral hSymm t (t + T))
  have hdet_eq : hH.maxEigenvalue * hH.minEigenvalue = M.det := by
    simpa only [RCLike.re_to_real] using hH.mul_eigenvalues_fin_two
  have hμ_le_min : μ ≤ hH.minEigenvalue :=
    Matrix.minEigenvalue_eq_isHermitian_minEigenvalue hH ▸ hmin
  have hdet_ge : μ ^ 2 ≤ M.det := by
    rw [← hdet_eq, sq]
    exact mul_le_mul (hμ_le_min.trans hH.minEigenvalue_le_maxEigenvalue) hμ_le_min hμ.le
      (hμ.le.trans (hμ_le_min.trans hH.minEigenvalue_le_maxEigenvalue))
  exact ⟨hmin.trans h00, hmin.trans h11, hdet_ge, (sq_pos_of_pos hμ).trans_le hdet_ge⟩
/-- **Counterexample to line 462** ($\int \det S(\tau)\, d\tau$ vs. $\det \int S(\tau)\, d\tau$). -/
theorem errata_integral_det_counterexample :
    let S : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun τ ↦
      ![![(3 / 2 : ℝ), (3 / 2 : ℝ) * (τ - 1)], ![(3 / 2 : ℝ) * (τ - 1), (3 / 2 : ℝ) * (τ - 1) ^ 2]]
    (∀ τ, (S τ).IsSymm) ∧ matrixIntervalIntegral S 0 2 = Matrix.diagonal ![3, 1] ∧
      Matrix.minEigenvalue (matrixIntervalIntegral S 0 2) = 1 ∧
      (matrixIntervalIntegral S 0 2).det = 3 ∧
      (∀ τ, S τ 0 0 * S τ 1 1 - (S τ 0 1) ^ 2 = 0) ∧
      (∫ τ in (0 : ℝ)..2, (S τ 0 0 * S τ 1 1 - (S τ 0 1) ^ 2)) = 0 := by
  intro S
  have hsymm : ∀ τ, (S τ).IsSymm := fun τ ↦ by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hint00 : (∫ _ in (0 : ℝ)..2, (3 / 2 : ℝ)) = 3 := by simp
  have hint01 : (∫ τ in (0 : ℝ)..2, (3 / 2 : ℝ) * (τ - 1)) = 0 := by
    rw [integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ (3 / 4 : ℝ) * (s - 1) ^ 2)
      (fun τ _ ↦ ((((hasDerivAt_id' τ).sub_const 1).fun_pow 2).const_mul (3 / 4 : ℝ)).congr_deriv
        (by norm_num; ring)) ((by fun_prop : Continuous fun τ : ℝ ↦ _).intervalIntegrable 0 2)]
    norm_num
  have hint11 : (∫ τ in (0 : ℝ)..2, (3 / 2 : ℝ) * (τ - 1) ^ 2) = 1 := by
    rw [integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ (1 / 2 : ℝ) * (s - 1) ^ 3)
      (fun τ _ ↦ ((((hasDerivAt_id' τ).sub_const 1).fun_pow 3).const_mul (1 / 2 : ℝ)).congr_deriv
        (by norm_num; ring)) ((by fun_prop : Continuous fun τ : ℝ ↦ _).intervalIntegrable 0 2)]
    norm_num
  have hmat : matrixIntervalIntegral S 0 2 = Matrix.diagonal ![3, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [matrixIntervalIntegral, S, hint00, hint01,
      hint11]
  have hmin : Matrix.minEigenvalue (matrixIntervalIntegral S 0 2) = 1 := by
    rw [hmat, Matrix.minEigenvalue_diagonal]
    refine le_antisymm (Finset.inf'_le (![(3 : ℝ), 1]) (Finset.mem_univ 1)) ?_
    rw [Finset.le_inf'_iff]; intro i _; fin_cases i <;> norm_num
  have hpt : ∀ τ, S τ 0 0 * S τ 1 1 - (S τ 0 1) ^ 2 = 0 := fun τ ↦ by
    simp only [S, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  exact ⟨hsymm, hmat, hmin, by rw [hmat]; simp, hpt, by simp [hpt]⟩
/-- **Diagonal lower bounds Eq. (21) (`\label{eq:Sdiag_lower}`, lines 481–485)** from Eq. (20). -/
theorem errorMat_diag_lower_bounds {k : ℕ} {γ grad_m grad_M : Fin k → ℝ} {a_low b_low c_up : ℝ}
    (wL vL : Fin 3 → ℝ) (hm : a_low ^ 2 ≤ gainNormSq γ grad_m)
    (hM : b_low ^ 2 ≤ gainNormSq γ grad_M) (hcross : |gainInner γ grad_m grad_M| ≤ c_up) :
    a_low ^ 2 * (wL ⬝ᵥ wL) - c_up * |wL ⬝ᵥ vL| ≤ errorMatS11 γ grad_m grad_M wL vL ∧
      b_low ^ 2 * (vL ⬝ᵥ vL) - c_up * |wL ⬝ᵥ vL| ≤ errorMatS22 γ grad_m grad_M wL vL := by
  have habs : -(c_up * |wL ⬝ᵥ vL|) ≤ gainInner γ grad_m grad_M * (wL ⬝ᵥ vL) :=
    (abs_le.mp (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hcross (abs_nonneg _))).1
  have hw0 : 0 ≤ wL ⬝ᵥ wL := by rw [← euclidNorm_sq]; exact sq_nonneg _
  have hv0 : 0 ≤ vL ⬝ᵥ vL := by rw [← euclidNorm_sq]; exact sq_nonneg _
  unfold errorMatS11 errorMatS22
  exact ⟨by linarith [mul_le_mul_of_nonneg_right hm hw0],
    by linarith [mul_le_mul_of_nonneg_right hM hv0]⟩
/-- Windowed diagonal positivity from sufficient condition Eq. (22) (lines 489–493). -/
theorem windowed_diag_pos_of_sufficient {k : ℕ} {γ : Fin k → ℝ} {grad_m grad_M : ℝ → Fin k → ℝ}
    {wL vL : ℝ → Fin 3 → ℝ} {a_low b_low c_up t T : ℝ} (hT : 0 ≤ T) (hgrad_m : Continuous grad_m)
    (hgrad_M : Continuous grad_M) (hwL : Continuous wL) (hvL : Continuous vL)
    (hm : ∀ τ, a_low ^ 2 ≤ gainNormSq γ (grad_m τ)) (hM : ∀ τ, b_low ^ 2 ≤ gainNormSq γ (grad_M τ))
    (hcross : ∀ τ, |gainInner γ (grad_m τ) (grad_M τ)| ≤ c_up)
    (hsuff1 : 0 < ∫ τ in t..(t + T), (a_low ^ 2 * (wL τ ⬝ᵥ wL τ) - c_up * |wL τ ⬝ᵥ vL τ|))
    (hsuff2 : 0 < ∫ τ in t..(t + T), (b_low ^ 2 * (vL τ ⬝ᵥ vL τ) - c_up * |wL τ ⬝ᵥ vL τ|)) :
    0 < (∫ τ in t..(t + T), errorMatS11 γ (grad_m τ) (grad_M τ) (wL τ) (vL τ)) ∧
      0 < (∫ τ in t..(t + T), errorMatS22 γ (grad_m τ) (grad_M τ) (wL τ) (vL τ)) := by
  have hc1 : Continuous fun τ ↦ a_low ^ 2 * (wL τ ⬝ᵥ wL τ) - c_up * |wL τ ⬝ᵥ vL τ| := by
    simp only [dotProduct]; fun_prop
  have hc2 : Continuous fun τ ↦ b_low ^ 2 * (vL τ ⬝ᵥ vL τ) - c_up * |wL τ ⬝ᵥ vL τ| := by
    simp only [dotProduct]; fun_prop
  have hS1 : Continuous fun τ ↦ errorMatS11 γ (grad_m τ) (grad_M τ) (wL τ) (vL τ) := by
    simp only [errorMatS11, gainNormSq_eq_sum, gainInner_eq_sum, dotProduct]; fun_prop
  have hS2 : Continuous fun τ ↦ errorMatS22 γ (grad_m τ) (grad_M τ) (wL τ) (vL τ) := by
    simp only [errorMatS22, gainNormSq_eq_sum, gainInner_eq_sum, dotProduct]; fun_prop
  exact ⟨hsuff1.trans_le (integral_mono_on (by linarith) (hc1.intervalIntegrable t (t + T))
      (hS1.intervalIntegrable t (t + T)) fun τ _ ↦
        (errorMat_diag_lower_bounds (wL τ) (vL τ) (hm τ) (hM τ) (hcross τ)).1),
    hsuff2.trans_le (integral_mono_on (by linarith) (hc2.intervalIntegrable t (t + T))
      (hS2.intervalIntegrable t (t + T)) fun τ _ ↦
        (errorMat_diag_lower_bounds (wL τ) (vL τ) (hm τ) (hM τ) (hcross τ)).2)⟩
/-- Specific load mechanical energy $H := \frac{1}{2} \|v_L\|^2 + g e_3^T x_L$ (Eq. (23)). -/
def specificLoadEnergy (g : ℝ) (xL vL : Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (vL ⬝ᵥ vL) + g * (e3Vec ⬝ᵥ xL)
/-- **Energy-rate identity Eq. (23) (`\label{eq:energy_rate_identity}`, lines 499–505)**. -/
theorem hasDerivAt_specificLoadEnergy (g : ℝ) {xL vL dvL : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hx : ∀ i, HasDerivAt (fun s ↦ xL s i) (vL t i) t)
    (hv : ∀ i, HasDerivAt (fun s ↦ vL s i) (dvL t i) t) :
    HasDerivAt (fun s ↦ specificLoadEnergy g (xL s) (vL s))
      (effectiveLoadAccel (dvL t) g ⬝ᵥ vL t) t := by
  have hv2 := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ (hv i).mul (hv i)
  have hx3 := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ (hx i).const_mul (e3Vec i)
  change HasDerivAt
    (fun s ↦ (1 / 2 : ℝ) * (∑ i : Fin 3, vL s i * vL s i) + g * (∑ i : Fin 3, e3Vec i * xL s i))
    _ t
  exact ((hv2.const_mul (1 / 2 : ℝ)).add (hx3.const_mul g)).congr_deriv (by
    simp only [effectiveLoadAccel_def, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Fin.sum_univ_three]; ring)
/-- **Windowed energy-drift inequality and sufficient condition Eq. (24) (lines 509–522)**. -/
theorem abs_specificLoadEnergy_sub_lt_of_diag_sufficient (g : ℝ) {xL vL dvL : ℝ → Fin 3 → ℝ}
    {a_low b_low c_up t T : ℝ} (hc_up : 0 < c_up) (hT : 0 ≤ T)
    (hx : ∀ τ i, HasDerivAt (fun s ↦ xL s i) (vL τ i) τ)
    (hv : ∀ τ i, HasDerivAt (fun s ↦ vL s i) (dvL τ i) τ) (hvL_cont : Continuous vL)
    (hdvL_cont : Continuous dvL)
    (hsuff1 : 0 < ∫ τ in t..(t + T), (a_low ^ 2 * (effectiveLoadAccel (dvL τ) g ⬝ᵥ
      effectiveLoadAccel (dvL τ) g) - c_up * |effectiveLoadAccel (dvL τ) g ⬝ᵥ vL τ|))
    (hsuff2 : 0 < ∫ τ in t..(t + T), (b_low ^ 2 * (vL τ ⬝ᵥ vL τ) -
      c_up * |effectiveLoadAccel (dvL τ) g ⬝ᵥ vL τ|)) :
    |specificLoadEnergy g (xL (t + T)) (vL (t + T)) - specificLoadEnergy g (xL t) (vL t)| ≤
        ∫ τ in t..(t + T), |effectiveLoadAccel (dvL τ) g ⬝ᵥ vL τ| ∧
      |specificLoadEnergy g (xL (t + T)) (vL (t + T)) - specificLoadEnergy g (xL t) (vL t)| <
        (1 / c_up) * min (a_low ^ 2 * ∫ τ in t..(t + T), (effectiveLoadAccel (dvL τ) g ⬝ᵥ
            effectiveLoadAccel (dvL τ) g)) (b_low ^ 2 * ∫ τ in t..(t + T), (vL τ ⬝ᵥ vL τ)) := by
  let wL : ℝ → Fin 3 → ℝ := fun τ ↦ effectiveLoadAccel (dvL τ) g
  have hwL_cont : Continuous wL := by simp only [wL, effectiveLoadAccel_def]; fun_prop
  have hwv_cont := continuous_dotProduct hwL_cont hvL_cont
  have hftc : (∫ τ in t..(t + T), (wL τ ⬝ᵥ vL τ)) =
      specificLoadEnergy g (xL (t + T)) (vL (t + T)) - specificLoadEnergy g (xL t) (vL t) :=
    integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hasDerivAt_specificLoadEnergy g (hx τ) (hv τ))
      (hwv_cont.intervalIntegrable t (t + T))
  have habs_le :
      |specificLoadEnergy g (xL (t + T)) (vL (t + T)) - specificLoadEnergy g (xL t) (vL t)| ≤
        ∫ τ in t..(t + T), |wL τ ⬝ᵥ vL τ| := by
    rw [← hftc]; exact abs_integral_le_integral_abs (by linarith : t ≤ t + T)
  rw [integral_sub (((continuous_dotProduct hwL_cont hwL_cont).const_mul (a_low ^ 2)
      ).intervalIntegrable t (t + T))
    ((hwv_cont.abs.const_mul c_up).intervalIntegrable t (t + T)), integral_const_mul,
    integral_const_mul] at hsuff1
  rw [integral_sub (((continuous_dotProduct hvL_cont hvL_cont).const_mul (b_low ^ 2)
      ).intervalIntegrable t (t + T))
    ((hwv_cont.abs.const_mul c_up).intervalIntegrable t (t + T)), integral_const_mul,
    integral_const_mul] at hsuff2
  refine ⟨habs_le, habs_le.trans_lt ?_⟩
  rw [one_div, ← div_eq_inv_mul, lt_div_iff₀ hc_up, lt_min_iff]; exact ⟨by linarith, by linarith⟩

/-! ## 4. Constant Mass Model and Proposition III.1 (Eq. (28)) -/
/-- Constant-mass online estimation update law (Section III-A.1, p. 5, line 568). -/
def constMassUpdateLaw {N : ℕ} (γ : ℝ) (μ : Fin N → Fin 3 → ℝ) (mHat : ℝ) (wL : Fin 3 → ℝ) : ℝ :=
  γ * (wL ⬝ᵥ ((∑ j : Fin N, μ j) - mHat • wL))
theorem constMassUpdateLaw_eq_thetaUpdateLaw {N : ℕ} (γ : ℝ) (μ : Fin N → Fin 3 → ℝ) (mHat : ℝ)
    (wL vL : Fin 3 → ℝ) : constMassUpdateLaw γ μ mHat wL = thetaUpdateLaw γ 1 0 μ mHat 0 wL vL :=
  by simp [constMassUpdateLaw, thetaUpdateLaw, paramRegressorVec, massRegressionResidual]
/-- Right-hand side $-\gamma \|w_L\|^2 e_m + \gamma w_L^T \Delta_m$ of the 1D constant-mass error
ODE (line 569). -/
def constMassErrorDeriv (γ em : ℝ) (wL Δm : Fin 3 → ℝ) : ℝ :=
  -γ * (wL ⬝ᵥ wL) * em + γ * (wL ⬝ᵥ Δm)
/-- Deriving the 1D constant-mass error ODE from `constMassUpdateLaw` and
`DisturbedMassRegression` with $M_\theta = 0$. -/
theorem hasDerivAt_constMassError_of_updateLaw {N : ℕ} {mHat : ℝ → ℝ} {μ : ℝ → Fin N → Fin 3 → ℝ}
    {ddxL vL Δm : ℝ → Fin 3 → ℝ} {γ g m τ : ℝ}
    (hreg : DisturbedMassRegression (μ τ) m 0 (effectiveLoadAccel (ddxL τ) g) (vL τ) (Δm τ))
    (hmHat : HasDerivAt mHat
      (constMassUpdateLaw γ (μ τ) (mHat τ) (effectiveLoadAccel (ddxL τ) g)) τ) :
    HasDerivAt (fun s ↦ mHat s - m)
      (constMassErrorDeriv γ (mHat τ - m) (effectiveLoadAccel (ddxL τ) g) (-(Δm τ))) τ := by
  refine (hmHat.sub_const m).congr_deriv ?_
  have hsum := sum_mu_eq_of_disturbedMassRegression hreg
  simp only [constMassUpdateLaw, constMassErrorDeriv, hsum, zero_smul, add_zero, dotProduct_sub,
    dotProduct_neg, dotProduct_smul, smul_eq_mul]; ring
private theorem effectiveLoadAccel_norm_le {ddxL : Fin 3 → ℝ} {g B : ℝ}
    (hbdd : euclidNorm ddxL ≤ B) : euclidNorm (effectiveLoadAccel ddxL g) ≤ B + |g| := by
  have htri := euclidNorm_add_le ddxL (g • e3Vec)
  rw [euclidNorm_smul, show euclidNorm e3Vec = 1 by simp [euclidNorm_def], mul_one] at htri
  change euclidNorm (effectiveLoadAccel ddxL g) ≤ euclidNorm ddxL + |g| at htri; linarith
private theorem constMass_matrix_setup {em : ℝ → ℝ} {ddxL Δm : ℝ → Fin 3 → ℝ} {γ g B μ T : ℝ}
    (hγ : 0 < γ) (hT : 0 ≤ T) (hddxL_cont : Continuous ddxL) (hΔm_cont : Continuous Δm)
    (hem : ∀ τ, HasDerivAt em (constMassErrorDeriv γ (em τ) (effectiveLoadAccel (ddxL τ) g) (Δm τ))
      τ) (hbdd : ∀ τ, euclidNorm (ddxL τ) ≤ B)
    (hPE : ∀ t : ℝ, 0 ≤ t →
      μ ≤ ∫ τ in t..(t + T), (effectiveLoadAccel (ddxL τ) g ⬝ᵥ effectiveLoadAccel (ddxL τ) g)) :
    let wL : ℝ → Fin 3 → ℝ := fun τ ↦ effectiveLoadAccel (ddxL τ) g
    let ξ : ℝ → Fin 1 → ℝ := fun τ _ ↦ em τ
    let A : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun τ ↦ Matrix.diagonal fun _ ↦ γ * (wL τ ⬝ᵥ wL τ)
    let D : ℝ → Fin 1 → ℝ := fun τ _ ↦ γ * (wL τ ⬝ᵥ Δm τ)
    (∀ τ i, HasDerivAt (fun s ↦ ξ s i) ((-(A τ *ᵥ ξ τ) + D τ) i) τ) ∧ Continuous A ∧
      Continuous D ∧ (∀ s : ℝ, 0 ≤ s → γ * μ ≤ ∫ τ in s..(s + T), Matrix.minEigenvalue (A τ)) ∧
      (∀ s : ℝ, 0 ≤ s →
        (∫ τ in s..(s + T), max (Matrix.minEigenvalue (A τ)) 0) ≤ γ * (B + |g|) ^ 2 * T) ∧
      (∀ τ, euclidNorm (D τ) ≤ γ * (B + |g|) * euclidNorm (Δm τ)) ∧
      (∀ τ, euclidNorm (ξ τ) = |em τ|) := by
  intro wL ξ A D
  have hwL_cont : Continuous wL := by simp only [wL, effectiveLoadAccel_def]; fun_prop
  have hw2_cont := continuous_dotProduct hwL_cont hwL_cont
  have hminA : ∀ τ, Matrix.minEigenvalue (A τ) = γ * (wL τ ⬝ᵥ wL τ) := fun τ ↦ by
    simp [A, Matrix.minEigenvalue_diagonal]
  have hwL_norm : ∀ τ, euclidNorm (wL τ) ≤ B + |g| := fun τ ↦ effectiveLoadAccel_norm_le (hbdd τ)
  refine ⟨fun τ i ↦ by fin_cases i; exact (hem τ).congr_deriv (by
      simp only [A, D, ξ, constMassErrorDeriv, mulVec_diagonal, Pi.add_apply, Pi.neg_apply]; ring),
    continuous_matrix fun i j ↦ by fin_cases i; fin_cases j; simpa [A] using hw2_cont.const_mul γ,
    continuous_pi fun i ↦ by
      fin_cases i; exact (continuous_dotProduct hwL_cont hΔm_cont).const_mul γ,
    fun s hs ↦ by
      simp only [hminA, integral_const_mul]; exact mul_le_mul_of_nonneg_left (hPE s hs) hγ.le,
    fun s _ ↦ by
      simp only [hminA]
      have h1 : (∫ τ in s..(s + T), max (γ * (wL τ ⬝ᵥ wL τ)) 0) ≤
          ∫ _ in s..(s + T), γ * (B + |g|) ^ 2 := by
        refine integral_mono_on (by linarith : s ≤ s + T)
          (((hw2_cont.const_mul γ).max continuous_const).intervalIntegrable s (s + T))
          (continuous_const.intervalIntegrable s (s + T)) fun τ _ ↦ ?_
        rw [← euclidNorm_sq (wL τ), max_eq_left (mul_nonneg hγ.le (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (euclidNorm_nonneg (wL τ)) (hwL_norm τ) 2) hγ.le
      exact h1.trans_eq (by simp [mul_comm, mul_left_comm]),
    fun τ ↦ by
      have h0 : euclidNorm (D τ) = |γ * (wL τ ⬝ᵥ Δm τ)| := by
        simp [euclidNorm_def, D, dotProduct, ← sq, Real.sqrt_sq_eq_abs]
      rw [h0, abs_mul, abs_of_pos hγ, mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hγ.le
      have hcs1 := dotProduct_le_euclidNorm_mul (wL τ) (Δm τ)
      have hcs2 := dotProduct_le_euclidNorm_mul (-wL τ) (Δm τ)
      rw [neg_dotProduct, euclidNorm_neg] at hcs2
      exact (abs_le.mpr ⟨by linarith, hcs1⟩).trans
        (mul_le_mul_of_nonneg_right (hwL_norm τ) (euclidNorm_nonneg (Δm τ))),
    fun τ ↦ by simp [euclidNorm_def, ξ, dotProduct, ← sq, Real.sqrt_sq_eq_abs]⟩
/-- **Proposition III.1 (Eq. (28), `\label{eq: PE_constant_mass}`, Section III-A.1, p. 5, lines
571–577)**. -/
theorem constant_mass_error_eISS {em : ℝ → ℝ} {ddxL Δm : ℝ → Fin 3 → ℝ} {γ g B μ T : ℝ}
    (hγ : 0 < γ) (hT : 0 ≤ T) (hddxL_cont : Continuous ddxL) (hΔm_cont : Continuous Δm)
    (hem : ∀ τ, HasDerivAt em (constMassErrorDeriv γ (em τ) (effectiveLoadAccel (ddxL τ) g) (Δm τ))
      τ) (hbdd : ∀ τ, euclidNorm (ddxL τ) ≤ B)
    (hPE : ∀ t : ℝ, 0 ≤ t →
      μ ≤ ∫ τ in t..(t + T), (effectiveLoadAccel (ddxL τ) g ⬝ᵥ effectiveLoadAccel (ddxL τ) g))
    {t : ℝ} (ht : 0 ≤ t) :
    |em (t + T)| ≤ Real.exp (-(γ * μ)) * |em t| +
      γ * (B + |g|) * Real.exp (γ * (B + |g|) ^ 2 * T - γ * μ) *
        ∫ τ in t..(t + T), euclidNorm (Δm τ) := by
  obtain ⟨hξ, hA, hD, hPE_A, hSpike_A, hD_norm, hξ_norm⟩ :=
    constMass_matrix_setup hγ hT hddxL_cont hΔm_cont hem hbdd hPE
  have heISS := persistent_excitation_eISS hξ hA hD hT hPE_A hSpike_A ht
  have hint_D : (∫ τ in t..(t + T), euclidNorm (fun _ : Fin 1 ↦
      γ * (effectiveLoadAccel (ddxL τ) g ⬝ᵥ Δm τ))) ≤
      γ * (B + |g|) * ∫ τ in t..(t + T), euclidNorm (Δm τ) := by
    rw [← integral_const_mul]
    exact integral_mono_on (by linarith) ((continuous_euclidNorm hD).intervalIntegrable t (t + T))
      (((continuous_euclidNorm hΔm_cont).const_mul (γ * (B + |g|))).intervalIntegrable t (t + T))
      fun τ _ ↦ hD_norm τ
  rw [hξ_norm (t + T), hξ_norm t] at heISS
  linarith [mul_le_mul_of_nonneg_left hint_D (Real.exp_pos (γ * (B + |g|) ^ 2 * T - γ * μ)).le]
/-- Direct eISS bound for the constant-mass estimator `mHat` driven by `constMassUpdateLaw` and
`DisturbedMassRegression`. -/
theorem constant_mass_estimator_eISS {N : ℕ} {mHat : ℝ → ℝ} {μ_f : ℝ → Fin N → Fin 3 → ℝ}
    {ddxL vL Δm : ℝ → Fin 3 → ℝ} {γ g m B μ T : ℝ} (hγ : 0 < γ) (hT : 0 ≤ T)
    (hddxL_cont : Continuous ddxL) (hΔm_cont : Continuous Δm)
    (hreg : ∀ τ,
      DisturbedMassRegression (μ_f τ) m 0 (effectiveLoadAccel (ddxL τ) g) (vL τ) (Δm τ))
    (hmHat : ∀ τ, HasDerivAt mHat
      (constMassUpdateLaw γ (μ_f τ) (mHat τ) (effectiveLoadAccel (ddxL τ) g)) τ)
    (hbdd : ∀ τ, euclidNorm (ddxL τ) ≤ B)
    (hPE : ∀ t : ℝ, 0 ≤ t →
      μ ≤ ∫ τ in t..(t + T), (effectiveLoadAccel (ddxL τ) g ⬝ᵥ effectiveLoadAccel (ddxL τ) g))
    {t : ℝ} (ht : 0 ≤ t) :
    |mHat (t + T) - m| ≤ Real.exp (-(γ * μ)) * |mHat t - m| +
      γ * (B + |g|) * Real.exp (γ * (B + |g|) ^ 2 * T - γ * μ) *
        ∫ τ in t..(t + T), euclidNorm (Δm τ) := by
  have hem : ∀ τ, HasDerivAt (fun s ↦ mHat s - m)
      (constMassErrorDeriv γ (mHat τ - m) (effectiveLoadAccel (ddxL τ) g) (-(Δm τ))) τ :=
    fun τ ↦ hasDerivAt_constMassError_of_updateLaw (hreg τ) (hmHat τ)
  simpa only [Pi.neg_apply, euclidNorm_neg] using
    constant_mass_error_eISS hγ hT hddxL_cont hΔm_cont.neg hem hbdd hPE ht
/-- Continuous-time global eISS corollary of Proposition III.1 for all $t \ge 0$ when $\mu > 0$,
$T > 0$, and $\|\Delta_m(\tau)\| \le \Delta_{\max}$. -/
theorem constant_mass_error_eISS_all_time {em : ℝ → ℝ} {ddxL Δm : ℝ → Fin 3 → ℝ}
    {γ g B μ T Δmax : ℝ} (hγ : 0 < γ) (hμ : 0 < μ) (hT : 0 < T) (hΔmax : 0 ≤ Δmax)
    (hddxL_cont : Continuous ddxL) (hΔm_cont : Continuous Δm)
    (hem : ∀ τ, HasDerivAt em (constMassErrorDeriv γ (em τ) (effectiveLoadAccel (ddxL τ) g) (Δm τ))
      τ) (hbdd : ∀ τ, euclidNorm (ddxL τ) ≤ B)
    (hPE : ∀ t : ℝ, 0 ≤ t →
      μ ≤ ∫ τ in t..(t + T), (effectiveLoadAccel (ddxL τ) g ⬝ᵥ effectiveLoadAccel (ddxL τ) g))
    (hΔm_bdd : ∀ τ, 0 ≤ τ → euclidNorm (Δm τ) ≤ Δmax) :
    ∀ t : ℝ, 0 ≤ t →
      |em t| ≤ Real.exp (γ * (B + |g|) ^ 2 * T) * Real.exp (-(γ * μ / T) * t) * |em 0| +
          Real.exp (γ * (B + |g|) ^ 2 * T - γ * μ) * T *
            (1 + Real.exp (γ * (B + |g|) ^ 2 * T - γ * μ) / (1 - Real.exp (-(γ * μ)))) *
            (γ * (B + |g|) * Δmax) := by
  obtain ⟨hξ, hA, hD, hPE_A, hSpike_A, hD_norm, hξ_norm⟩ :=
    constMass_matrix_setup hγ hT.le hddxL_cont hΔm_cont hem hbdd hPE
  have hBg : 0 ≤ B + |g| :=
    (euclidNorm_nonneg (effectiveLoadAccel (ddxL 0) g)).trans (effectiveLoadAccel_norm_le (hbdd 0))
  have hD_bdd : ∀ τ, 0 ≤ τ →
      euclidNorm (fun _ : Fin 1 ↦ γ * (effectiveLoadAccel (ddxL τ) g ⬝ᵥ Δm τ)) ≤
        γ * (B + |g|) * Δmax := fun τ hτ ↦
    (hD_norm τ).trans (mul_le_mul_of_nonneg_left (hΔm_bdd τ hτ) (mul_nonneg hγ.le hBg))
  have hall := persistent_excitation_eISS_all_time hξ hA hD (mul_pos hγ hμ) hT
    (mul_nonneg (mul_nonneg hγ.le hBg) hΔmax) hPE_A hSpike_A hD_bdd
  intro t ht; simpa only [hξ_norm] using hall t ht

/-- Concrete non-degenerate $N = 4$ joint-hypothesis witness for `constant_mass_estimator_eISS`
modeling a $2\,\mathrm{kg}$ hovering load ($g = 9.8\,\mathrm{m/s^2}$, $\dot{v}_L = 0$, $v_L = 0$,
$\Delta_m = 0$) shared equally across $4$ quadrotors ($\mu_j = \frac{2 \cdot 9.8}{4} e_3$) with
learning rate $\gamma = 1$, persistent excitation window $T = 1$, $\mu = 9.8^2$, and exponentially
convergent mass estimate $\hat{m}(t) = 2 + e^{-9.8^2 t}$. -/
theorem exists_constant_mass_estimator_eISS_witness :
    ∃ (mHat : ℝ → ℝ) (μ_f : ℝ → Fin 4 → Fin 3 → ℝ) (ddxL vL Δm : ℝ → Fin 3 → ℝ)
      (γ g m B μ T : ℝ),
      0 < γ ∧ 0 < g ∧ 0 < m ∧ 0 ≤ B ∧ 0 < μ ∧ 0 < T ∧ mHat 0 ≠ m ∧
        Continuous ddxL ∧ Continuous Δm ∧
        (∀ τ, DisturbedMassRegression (μ_f τ) m 0
          (effectiveLoadAccel (ddxL τ) g) (vL τ) (Δm τ)) ∧
        (∀ τ, HasDerivAt mHat
          (constMassUpdateLaw γ (μ_f τ) (mHat τ) (effectiveLoadAccel (ddxL τ) g)) τ) ∧
        (∀ τ, euclidNorm (ddxL τ) ≤ B) ∧
        (∀ t : ℝ, 0 ≤ t →
          μ ≤ ∫ τ in t..(t + T),
            (effectiveLoadAccel (ddxL τ) g ⬝ᵥ effectiveLoadAccel (ddxL τ) g)) ∧
        (∀ t : ℝ, 0 ≤ t →
          |mHat (t + T) - m| ≤ Real.exp (-(γ * μ)) * |mHat t - m| +
            γ * (B + |g|) * Real.exp (γ * (B + |g|) ^ 2 * T - γ * μ) *
              ∫ τ in t..(t + T), euclidNorm (Δm τ)) ∧
        (∀ t : ℝ, 0 ≤ t →
          |mHat t - m| ≤ Real.exp (-(γ * μ / T) * t) * |mHat 0 - m|) := by
  let mHat : ℝ → ℝ := fun t ↦ 2 + Real.exp (-(9.8 : ℝ) ^ 2 * t)
  let μ_f : ℝ → Fin 4 → Fin 3 → ℝ := fun _ _ ↦ ((2 : ℝ) * 9.8 / 4) • e3Vec
  let ddxL : ℝ → Fin 3 → ℝ := fun _ ↦ 0
  let vL : ℝ → Fin 3 → ℝ := fun _ ↦ 0
  let Δm : ℝ → Fin 3 → ℝ := fun _ ↦ 0
  let γ : ℝ := 1
  let g : ℝ := 9.8
  let m : ℝ := 2
  let B : ℝ := 0
  let μ : ℝ := 9.8 ^ 2
  let T : ℝ := 1
  have hγ : 0 < γ := by norm_num [γ]
  have hg : 0 < g := by norm_num [g]
  have hm : 0 < m := by norm_num [m]
  have hB : 0 ≤ B := le_rfl
  have hμ : 0 < μ := by norm_num [μ]
  have hT : 0 < T := by norm_num [T]
  have hm0 : mHat 0 ≠ m := by simp [mHat, m]
  have hddxL_cont : Continuous ddxL := continuous_const
  have hΔm_cont : Continuous Δm := continuous_const
  have hreg : ∀ τ, DisturbedMassRegression (μ_f τ) m 0
      (effectiveLoadAccel (ddxL τ) g) (vL τ) (Δm τ) := by
    intro τ; ext i; fin_cases i <;> simp [μ_f, ddxL, vL, Δm, m, g]
  have hmHat : ∀ τ, HasDerivAt mHat
      (constMassUpdateLaw γ (μ_f τ) (mHat τ) (effectiveLoadAccel (ddxL τ) g)) τ := by
    intro τ
    have hlin : HasDerivAt (fun s : ℝ ↦ -(9.8 : ℝ) ^ 2 * s) (-(9.8 : ℝ) ^ 2) τ := by
      simpa using (hasDerivAt_id τ).const_mul (-(9.8 : ℝ) ^ 2)
    refine (hlin.exp.const_add 2).congr_deriv ?_
    simp [constMassUpdateLaw, γ, μ_f, mHat, ddxL, g, dotProduct, Fin.sum_univ_three]
    ring
  have hbdd : ∀ τ, euclidNorm (ddxL τ) ≤ B := fun τ ↦ by
    rw [euclidNorm_def]; simp [ddxL, B]
  have hPE : ∀ t : ℝ, 0 ≤ t →
      μ ≤ ∫ τ in t..(t + T),
        (effectiveLoadAccel (ddxL τ) g ⬝ᵥ effectiveLoadAccel (ddxL τ) g) := by
    intro t _
    have hconst : ∀ τ,
        effectiveLoadAccel (ddxL τ) g ⬝ᵥ effectiveLoadAccel (ddxL τ) g = μ := fun τ ↦ by
      simp [ddxL, g, μ, dotProduct_smul, smul_dotProduct, dotProduct_e3Vec_self]
      ring
    simp_rw [hconst]; simp [T]
  have heISS : ∀ t : ℝ, 0 ≤ t →
      |mHat (t + T) - m| ≤ Real.exp (-(γ * μ)) * |mHat t - m| +
        γ * (B + |g|) * Real.exp (γ * (B + |g|) ^ 2 * T - γ * μ) *
          ∫ τ in t..(t + T), euclidNorm (Δm τ) :=
    fun t ht ↦ constant_mass_estimator_eISS hγ hT.le hddxL_cont hΔm_cont hreg hmHat hbdd hPE ht
  have hdecay : ∀ t : ℝ, 0 ≤ t →
      |mHat t - m| ≤ Real.exp (-(γ * μ / T) * t) * |mHat 0 - m| := by
    intro t _
    have h0 : |mHat 0 - m| = 1 := by simp [mHat, m]
    have ht_eq : |mHat t - m| = Real.exp (-(9.8 : ℝ) ^ 2 * t) := by
      simp only [mHat, m, add_sub_cancel_left]
      exact abs_of_pos (Real.exp_pos _)
    rw [h0, ht_eq, mul_one]
    simp [γ, μ, T]
  exact ⟨mHat, μ_f, ddxL, vL, Δm, γ, g, m, B, μ, T,
    hγ, hg, hm, hB, hμ, hT, hm0, hddxL_cont, hΔm_cont, hreg, hmHat, hbdd, hPE, heISS, hdecay⟩

end Papers.arxiv_2602_24260
end
end
