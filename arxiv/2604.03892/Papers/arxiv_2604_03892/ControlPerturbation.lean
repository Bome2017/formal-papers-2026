module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Krstic, Iasson Karafyllis, Luke
   Bhan, Carina Veil, "Lotka-Sharpe Neural Operators for Control of Population PDEs",
   arXiv:2604.03892 (v1), https://arxiv.org/abs/2604.03892. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2604_03892.LotkaSharpeOperator

import Mathlib.Tactic.FinCases

/-!
# Control Perturbation, Lyapunov Matrix, and Error Bounds

This module formalizes the nominal and approximate feedback controllers, error-channel
decomposition, Lyapunov quadratic-form analysis, and perturbation norm bound of Krstic, Karafyllis,
Bhan, and Veil, *Lotka-Sharpe Neural Operators for Control of Population PDEs*
(`arXiv:2604.03892v1`, Section 4, Section 7.2, Appendix A.1, and Appendix A.3):

## Main declarations

- `PredatorPreyController`, `uStar`, `x₂StarZero`, `aParam`, `bParam`: Feedback configuration on a
  `PredatorPreyModel A` and derived equilibrium constants (`\ref{thm-spas}`).
- `ζHat₁`, `ζHat₂`, `κHat₁`, `κHat₂`, `γHat₁`, `γHat₂`, `πHat₁`, `πHat₂`, `Γ₁`, `Γ₂`, `K₁`, `K₂`,
  `P₁`, `P₂`, `aHat`, `m₁Const`, `m₁Hat`, `m₂Const`, `m₂Hat`, `SExact`, `SApprox`: Appendix A
  perturbed operators and constants (`\ref{eq-kappahat}`–`\ref{eq-pihat}`,
  `\ref{app-functions+constants}`).
- `uNomPDE`, `uApproxPDE`, `uNom`, `uApprox`, `uApproxPDE_eq_uApprox`, `uNomPDE_eq_uNom`, `deltaU`,
  `deltaU_eq`: Nominal and approximate PDE and reduced-coordinate controllers and error identity.
- `φ₁`, `φ₂`, `phiVec`, `rNorm`, `dStarDomain`, `V₁`, `Omega`, `QMatrix`, `QMatrix_isHermitian`,
  `QMatrix_posDef`, `lambdaStar`, `dotEtaNom`, `openLoopRHS`, `closedLoopRHS`, `hasDerivAt_V₁_comp`,
  `hasDerivAt_V₁_comp_le`, `lyapunov_deriv_le_young`: Lyapunov function, positive-definite matrix
  `Q`, repaired closed-loop ODE, and derivative inequality (`\ref{thm-spas}`).
- `deltaU_bound`, `deltaUGain`, `deltaUGain_pos`, `abs_deltaU_le_deltaUGain`: Linear bound
  `|\Delta_u(\eta, e_1, e_2)| \le C_{R,\delta} (|e_1| + |e_2|)` on compact `\mathcal{T}_R`
  (`\ref{lem-Delta_u}`).
-/

@[expose] public section

namespace Papers.arxiv_2604_03892

open MeasureTheory Filter Topology
open scoped Matrix

section ControllerSetup

/-- Feedback control parameters `(x_1^*(0), \varepsilon, \beta)` over an age-structured
predator-prey chemostat model. -/
@[ext]
structure PredatorPreyController (A : ℝ) where
  /-- Underlying age-structured predator-prey model `(k_i, \mu_i, g_i)`. -/
  model : PredatorPreyModel A
  /-- Commanded newborn prey birth setpoint `x_1^*(0)`. -/
  x₁StarZero : ℝ
  /-- Lyapunov weighting parameter `\varepsilon > 0`. -/
  ε : ℝ
  /-- Feedback gain parameter `\beta > \varepsilon / (4 (1 + \varepsilon))`. -/
  β : ℝ
  /-- Strict positivity `\varepsilon > 0`. -/
  ε_pos : 0 < ε
  /-- Gain lower bound `\beta > \varepsilon / (4 (1 + \varepsilon))`. -/
  β_gt : ε / (4 * (1 + ε)) < β
  /-- Positivity margin `x_1^*(0) > (\zeta_2 \gamma_2)^{-1}` ensuring `u^* > 0`. -/
  x₁StarZero_gt : (model.ζ₂ * model.γ₂)⁻¹ < x₁StarZero
  /-- Positivity condition `\zeta_1 - \zeta_2 + (x_1^*(0)\gamma_2)^{-1} > 0` (`x_2^*(0) > 0`). -/
  x₂StarZero_pos_cond : 0 < model.ζ₁ - model.ζ₂ + (x₁StarZero * model.γ₂)⁻¹

namespace PredatorPreyController

/-- Positivity of `1 + \varepsilon`. -/
theorem one_add_ε_pos {A : ℝ} (c : PredatorPreyController A) : 0 < 1 + c.ε := by linarith [c.ε_pos]

/-- Positivity of the feedback gain `\beta`. -/
theorem β_pos {A : ℝ} (c : PredatorPreyController A) : 0 < c.β :=
  lt_trans (div_pos c.ε_pos (mul_pos (by norm_num) c.one_add_ε_pos)) c.β_gt

/-- Positivity of the commanded newborn prey setpoint `x_1^*(0)`. -/
theorem x₁StarZero_pos {A : ℝ} (c : PredatorPreyController A) : 0 < c.x₁StarZero :=
  lt_trans (inv_pos.mpr (mul_pos c.model.ζ₂_pos c.model.γ₂_pos)) c.x₁StarZero_gt

/-- Equilibrium dilution setpoint `u^* = \zeta_2 - (x_1^*(0)\gamma_2)^{-1}`. -/
noncomputable def uStar {A : ℝ} (c : PredatorPreyController A) : ℝ :=
  c.model.ζ₂ - (c.x₁StarZero * c.model.γ₂)⁻¹

theorem uStar_def {A : ℝ} (c : PredatorPreyController A) :
    c.uStar = c.model.ζ₂ - (c.x₁StarZero * c.model.γ₂)⁻¹ := rfl

/-- Positivity of the equilibrium dilution setpoint `u^* > 0`. -/
theorem uStar_pos {A : ℝ} (c : PredatorPreyController A) : 0 < c.uStar := by
  rw [uStar_def, sub_pos]
  have h1 : 1 < c.x₁StarZero * (c.model.ζ₂ * c.model.γ₂) :=
    (inv_lt_iff_one_lt_mul₀ (mul_pos c.model.ζ₂_pos c.model.γ₂_pos)).mp c.x₁StarZero_gt
  exact (inv_lt_iff_one_lt_mul₀ (mul_pos c.x₁StarZero_pos c.model.γ₂_pos)).mpr (by linarith)

/-- Equilibrium newborn predator concentration `x_2^*(0)`. -/
noncomputable def x₂StarZero {A : ℝ} (c : PredatorPreyController A) : ℝ :=
  c.model.γ₁⁻¹ * (c.model.ζ₁ - c.model.ζ₂ + (c.x₁StarZero * c.model.γ₂)⁻¹)

theorem x₂StarZero_def {A : ℝ} (c : PredatorPreyController A) :
    c.x₂StarZero = c.model.γ₁⁻¹ * (c.model.ζ₁ - c.model.ζ₂ + (c.x₁StarZero * c.model.γ₂)⁻¹) := rfl

/-- Positivity of the equilibrium newborn predator concentration `x_2^*(0) > 0`. -/
theorem x₂StarZero_pos {A : ℝ} (c : PredatorPreyController A) : 0 < c.x₂StarZero :=
  mul_pos (inv_pos.mpr c.model.γ₁_pos) c.x₂StarZero_pos_cond

/-- Equilibrium parameter `a = (x_1^*(0)\gamma_2)^{-1}`. -/
noncomputable def aParam {A : ℝ} (c : PredatorPreyController A) : ℝ :=
  (c.x₁StarZero * c.model.γ₂)⁻¹

theorem aParam_def {A : ℝ} (c : PredatorPreyController A) :
    c.aParam = (c.x₁StarZero * c.model.γ₂)⁻¹ := rfl

/-- Positivity of `a > 0`. -/
theorem aParam_pos {A : ℝ} (c : PredatorPreyController A) : 0 < c.aParam :=
  inv_pos.mpr (mul_pos c.x₁StarZero_pos c.model.γ₂_pos)

/-- Equilibrium parameter `b = \zeta_1 - \zeta_2 + a = \gamma_1 x_2^*(0)`. -/
noncomputable def bParam {A : ℝ} (c : PredatorPreyController A) : ℝ :=
  c.model.ζ₁ - c.model.ζ₂ + c.aParam

theorem bParam_def {A : ℝ} (c : PredatorPreyController A) :
    c.bParam = c.model.ζ₁ - c.model.ζ₂ + c.aParam := rfl

/-- Positivity of `b > 0`. -/
theorem bParam_pos {A : ℝ} (c : PredatorPreyController A) : 0 < c.bParam := c.x₂StarZero_pos_cond

/-- Identity `b = \gamma_1 x_2^*(0)`. -/
theorem bParam_eq_γ₁_mul_x₂StarZero {A : ℝ} (c : PredatorPreyController A) :
    c.bParam = c.model.γ₁ * c.x₂StarZero := by
  rw [bParam_def, aParam_def, x₂StarZero_def]
  have hγ₁ : c.model.γ₁ ≠ 0 := c.model.γ₁_pos.ne'
  field_simp

/-- Steady-state identity `u^* = \zeta_2 - a`. -/
theorem uStar_eq_ζ₂_sub_aParam {A : ℝ} (c : PredatorPreyController A) :
    c.uStar = c.model.ζ₂ - c.aParam := rfl

/-- Steady-state identity `u^* = \zeta_1 - b`. -/
theorem uStar_eq_ζ₁_sub_bParam {A : ℝ} (c : PredatorPreyController A) :
    c.uStar = c.model.ζ₁ - c.bParam := by rw [uStar_def, bParam_def, aParam_def]; ring

end PredatorPreyController

end ControllerSetup

section ApproximateOperators

private lemma model_γ₁_eq {A : ℝ} (m : PredatorPreyModel A) :
    m.γ₁ = gammaOp A m.agePos.le m.g₁ m.ζ₂ m.μ₂ := rfl
private lemma model_γ₂_eq {A : ℝ} (m : PredatorPreyModel A) :
    m.γ₂ = gammaOp A m.agePos.le m.g₂ m.ζ₁ m.μ₁ := rfl
private lemma model_κ₁_eq {A : ℝ} (m : PredatorPreyModel A) :
    m.κ₁ = kappaOp A m.agePos.le m.k₁ m.μ₁ m.ζ₁ := rfl
private lemma model_κ₂_eq {A : ℝ} (m : PredatorPreyModel A) :
    m.κ₂ = kappaOp A m.agePos.le m.k₂ m.μ₂ m.ζ₂ := rfl
private lemma model_π₀₁_eq {A : ℝ} (m : PredatorPreyModel A) :
    m.π₀₁ = piOp A m.agePos.le m.k₁ m.μ₁ m.ζ₁ := rfl
private lemma model_π₀₂_eq {A : ℝ} (m : PredatorPreyModel A) :
    m.π₀₂ = piOp A m.agePos.le m.k₂ m.μ₂ m.ζ₂ := rfl
private lemma model_n₁_eq {A : ℝ} (m : PredatorPreyModel A) (a : ℝ) :
    m.n₁ a = Real.exp (-∫ s in (0 : ℝ)..a, (m.ζ₁ + extendProfile m.agePos.le m.μ₁ s)) := rfl
private lemma model_n₂_eq {A : ℝ} (m : PredatorPreyModel A) (a : ℝ) :
    m.n₂ a = Real.exp (-∫ s in (0 : ℝ)..a, (m.ζ₂ + extendProfile m.agePos.le m.μ₂ s)) := rfl

private lemma continuous_ageDist {A : ℝ} (hA : 0 ≤ A) (ζ : ℝ) (μ : AgeProfile A) :
    Continuous fun a ↦ Real.exp (-∫ s in (0 : ℝ)..a, (ζ + extendProfile hA μ s)) :=
  (intervalIntegral.continuous_primitive (fun u v ↦ intervalIntegrable_const.add
    (intervalIntegrable_extendProfile hA μ u v)) 0).neg.rexp

private lemma abs_ageDist_le_one {A : ℝ} (hA : 0 ≤ A) (μ : AgeProfile A) (hμ : ∀ s, 0 ≤ μ s)
    {ζ : ℝ} (hζ : 0 ≤ ζ) {a : ℝ} (ha : 0 ≤ a) :
    |Real.exp (-∫ s in (0 : ℝ)..a, (ζ + extendProfile hA μ s))| ≤ 1 := by
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
  exact intervalIntegral.integral_nonneg ha fun s _ ↦ add_nonneg hζ (nonneg_extendProfile hA hμ s)

private lemma inner_add_sub_eq {A : ℝ} (hA : 0 ≤ A) (p₁ p₀ : AgeProfile A) {n : ℝ → ℝ}
    (hn : Continuous n) :
    (∫ a in (0 : ℝ)..A, extendProfile hA p₀ a * n a) +
      (∫ a in (0 : ℝ)..A, (extendProfile hA p₁ a - extendProfile hA p₀ a) * n a) =
    ∫ a in (0 : ℝ)..A, extendProfile hA p₁ a * n a := by
  have hi (p : AgeProfile A) :
      IntervalIntegrable (fun a ↦ extendProfile hA p a * n a) volume 0 A :=
    ((continuous_extendProfile hA p).mul hn).intervalIntegrable 0 A
  rw [show (fun a ↦ (extendProfile hA p₁ a - extendProfile hA p₀ a) * n a) =
    fun a ↦ extendProfile hA p₁ a * n a - extendProfile hA p₀ a * n a by ext; ring,
    intervalIntegral.integral_sub (hi p₁) (hi p₀)]
  ring

namespace PredatorPreyController

/-- Approximate prey growth rate `\hat\zeta_1 = \zeta_1 - e_1`. -/
noncomputable def ζHat₁ {A : ℝ} (c : PredatorPreyController A) (e₁ : ℝ) : ℝ := c.model.ζ₁ - e₁

/-- Approximate predator growth rate `\hat\zeta_2 = \zeta_2 - e_2`. -/
noncomputable def ζHat₂ {A : ℝ} (c : PredatorPreyController A) (e₂ : ℝ) : ℝ := c.model.ζ₂ - e₂

/-- Perturbed prey generation time `\hat\kappa_1 = \mathcal{G}_\kappa(k_1, \mu_1, \hat\zeta_1)`. -/
noncomputable def κHat₁ {A : ℝ} (c : PredatorPreyController A) (e₁ : ℝ) : ℝ :=
  kappaOp A c.model.agePos.le c.model.k₁ c.model.μ₁ (c.ζHat₁ e₁)

/-- Strict positivity `\hat\kappa_1(e_1) > 0`. -/
theorem κHat₁_pos {A : ℝ} (c : PredatorPreyController A) (e₁ : ℝ) : 0 < c.κHat₁ e₁ :=
  kappaOp_pos c.model.agePos.le c.model.k₁_nonneg c.model.k₁_int_pos (c.ζHat₁ e₁)

/-- Perturbed predator mean generation time `\hat\kappa_2`. -/
noncomputable def κHat₂ {A : ℝ} (c : PredatorPreyController A) (e₂ : ℝ) : ℝ :=
  kappaOp A c.model.agePos.le c.model.k₂ c.model.μ₂ (c.ζHat₂ e₂)

/-- Strict positivity `\hat\kappa_2(e_2) > 0`. -/
theorem κHat₂_pos {A : ℝ} (c : PredatorPreyController A) (e₂ : ℝ) : 0 < c.κHat₂ e₂ :=
  kappaOp_pos c.model.agePos.le c.model.k₂_nonneg c.model.k₂_int_pos (c.ζHat₂ e₂)

/-- Perturbed interaction gain `\hat\gamma_1 = \mathcal{G}_\gamma(g_1, \hat\zeta_2, \mu_2)`. -/
noncomputable def γHat₁ {A : ℝ} (c : PredatorPreyController A) (e₂ : ℝ) : ℝ :=
  gammaOp A c.model.agePos.le c.model.g₁ (c.ζHat₂ e₂) c.model.μ₂

/-- Strict positivity `\hat\gamma_1(e_2) > 0`. -/
theorem γHat₁_pos {A : ℝ} (c : PredatorPreyController A) (e₂ : ℝ) : 0 < c.γHat₁ e₂ :=
  gammaOp_pos c.model.agePos.le c.model.g₁_nonneg c.model.g₁_int_pos (c.ζHat₂ e₂)

/-- Perturbed interaction gain `\hat\gamma_2 = \mathcal{G}_\gamma(g_2, \hat\zeta_1, \mu_1)`. -/
noncomputable def γHat₂ {A : ℝ} (c : PredatorPreyController A) (e₁ : ℝ) : ℝ :=
  gammaOp A c.model.agePos.le c.model.g₂ (c.ζHat₁ e₁) c.model.μ₁

/-- Strict positivity `\hat\gamma_2(e_1) > 0`. -/
theorem γHat₂_pos {A : ℝ} (c : PredatorPreyController A) (e₁ : ℝ) : 0 < c.γHat₂ e₁ :=
  gammaOp_pos c.model.agePos.le c.model.g₂_nonneg c.model.g₂_int_pos (c.ζHat₁ e₁)

/-- Perturbed prey adjoint weight `\hat\pi_{0,1} = \mathcal{G}_\pi(k_1, \mu_1, \hat\zeta_1)`. -/
noncomputable def πHat₁ {A : ℝ} (c : PredatorPreyController A) (e₁ : ℝ) : AgeProfile A :=
  piOp A c.model.agePos.le c.model.k₁ c.model.μ₁ (c.ζHat₁ e₁)

/-- Perturbed predator adjoint weight `\hat\pi_{0,2}`. -/
noncomputable def πHat₂ {A : ℝ} (c : PredatorPreyController A) (e₂ : ℝ) : AgeProfile A :=
  piOp A c.model.agePos.le c.model.k₂ c.model.μ₂ (c.ζHat₂ e₂)

/-- Operator error `\Gamma_1(e_2) = \hat\gamma_1(e_2) - \gamma_1`. -/
noncomputable def Γ₁ {A : ℝ} (c : PredatorPreyController A) (e₂ : ℝ) : ℝ :=
  c.γHat₁ e₂ - c.model.γ₁

/-- Operator error `\Gamma_2(e_1) = \hat\gamma_2(e_1) - \gamma_2`. -/
noncomputable def Γ₂ {A : ℝ} (c : PredatorPreyController A) (e₁ : ℝ) : ℝ :=
  c.γHat₂ e₁ - c.model.γ₂

/-- Operator error `K_1(e_1) = \hat\kappa_1(e_1) - \kappa_1`. -/
noncomputable def K₁ {A : ℝ} (c : PredatorPreyController A) (e₁ : ℝ) : ℝ :=
  c.κHat₁ e₁ - c.model.κ₁

/-- Operator error `K_2(e_2) = \hat\kappa_2(e_2) - \kappa_2`. -/
noncomputable def K₂ {A : ℝ} (c : PredatorPreyController A) (e₂ : ℝ) : ℝ :=
  c.κHat₂ e₂ - c.model.κ₂

/-- Projected adjoint error `P_1(e_1) = \langle \hat\pi_{0,1} - \pi_{0,1}, n_1 \rangle`. -/
noncomputable def P₁ {A : ℝ} (c : PredatorPreyController A) (e₁ : ℝ) : ℝ :=
  ∫ a in (0 : ℝ)..A,
    (extendProfile c.model.agePos.le (c.πHat₁ e₁) a -
      extendProfile c.model.agePos.le c.model.π₀₁ a) * c.model.n₁ a

/-- Projected adjoint error `P_2(e_2) = \langle \hat\pi_{0,2} - \pi_{0,2}, n_2 \rangle`. -/
noncomputable def P₂ {A : ℝ} (c : PredatorPreyController A) (e₂ : ℝ) : ℝ :=
  ∫ a in (0 : ℝ)..A,
    (extendProfile c.model.agePos.le (c.πHat₂ e₂) a -
      extendProfile c.model.agePos.le c.model.π₀₂ a) * c.model.n₂ a

private lemma γ₁_add_Γ₁ {A : ℝ} (c : PredatorPreyController A) (e₂ : ℝ) :
    c.model.γ₁ + c.Γ₁ e₂ = c.γHat₁ e₂ := by dsimp [Γ₁]; ring

private lemma γ₂_add_Γ₂ {A : ℝ} (c : PredatorPreyController A) (e₁ : ℝ) :
    c.model.γ₂ + c.Γ₂ e₁ = c.γHat₂ e₁ := by dsimp [Γ₂]; ring

private lemma κ₁_add_K₁ {A : ℝ} (c : PredatorPreyController A) (e₁ : ℝ) :
    c.model.κ₁ + c.K₁ e₁ = c.κHat₁ e₁ := by dsimp [K₁]; ring

private lemma κ₂_add_K₂ {A : ℝ} (c : PredatorPreyController A) (e₂ : ℝ) :
    c.model.κ₂ + c.K₂ e₂ = c.κHat₂ e₂ := by dsimp [K₂]; ring

private lemma inner_π₀₁_n₁_add_P₁ {A : ℝ} (c : PredatorPreyController A) (e₁ : ℝ) :
    (∫ a in (0 : ℝ)..A, extendProfile c.model.agePos.le c.model.π₀₁ a * c.model.n₁ a) +
      c.P₁ e₁ =
    ∫ a in (0 : ℝ)..A, extendProfile c.model.agePos.le (c.πHat₁ e₁) a * c.model.n₁ a :=
  inner_add_sub_eq c.model.agePos.le (c.πHat₁ e₁) c.model.π₀₁
    (by rw [show c.model.n₁ = _ from funext (model_n₁_eq c.model)]; exact continuous_ageDist _ _ _)

private lemma inner_π₀₂_n₂_add_P₂ {A : ℝ} (c : PredatorPreyController A) (e₂ : ℝ) :
    (∫ a in (0 : ℝ)..A, extendProfile c.model.agePos.le c.model.π₀₂ a * c.model.n₂ a) +
      c.P₂ e₂ =
    ∫ a in (0 : ℝ)..A, extendProfile c.model.agePos.le (c.πHat₂ e₂) a * c.model.n₂ a :=
  inner_add_sub_eq c.model.agePos.le (c.πHat₂ e₂) c.model.π₀₂
    (by rw [show c.model.n₂ = _ from funext (model_n₂_eq c.model)]; exact continuous_ageDist _ _ _)

/-- Strict positivity of `\langle \hat\pi_{0,1}(e_1), n_1 \rangle`. -/
theorem inner_πHat₁_n₁_pos {A : ℝ} (c : PredatorPreyController A) (e₁ : ℝ) :
    0 < ∫ a in (0 : ℝ)..A, extendProfile c.model.agePos.le (c.πHat₁ e₁) a * c.model.n₁ a :=
  inner_piOp_ageDist_pos c.model.agePos.le c.model.k₁_nonneg c.model.k₁_int_pos
    (c.ζHat₁ e₁) c.model.ζ₁

/-- Strict positivity of `\langle \hat\pi_{0,2}(e_2), n_2 \rangle`. -/
theorem inner_πHat₂_n₂_pos {A : ℝ} (c : PredatorPreyController A) (e₂ : ℝ) :
    0 < ∫ a in (0 : ℝ)..A, extendProfile c.model.agePos.le (c.πHat₂ e₂) a * c.model.n₂ a :=
  inner_piOp_ageDist_pos c.model.agePos.le c.model.k₂_nonneg c.model.k₂_int_pos
    (c.ζHat₂ e₂) c.model.ζ₂

/-- Perturbed parameter `\hat a = (x_1^*(0)(\gamma_2 + \Gamma_2(e_1)))^{-1}`. -/
noncomputable def aHat {A : ℝ} (c : PredatorPreyController A) (e₁ : ℝ) : ℝ :=
  (c.x₁StarZero * (c.model.γ₂ + c.Γ₂ e₁))⁻¹

/-- Evaluation of `\hat a(e_1)` in terms of `\hat\gamma_2(e_1)`. -/
theorem aHat_eq_inv {A : ℝ} (c : PredatorPreyController A) (e₁ : ℝ) :
    c.aHat e₁ = (c.x₁StarZero * c.γHat₂ e₁)⁻¹ := by dsimp [aHat]; rw [γ₂_add_Γ₂]

/-- Zero-error evaluation `\hat a(0) = a`. -/
@[simp] theorem aHat_zero {A : ℝ} (c : PredatorPreyController A) : c.aHat 0 = c.aParam := by
  rw [aHat_eq_inv, aParam_def]; dsimp [γHat₂, ζHat₁]; rw [sub_zero, ← model_γ₂_eq]

/-- Strict positivity `\hat a(e_1) > 0`. -/
theorem aHat_pos {A : ℝ} (c : PredatorPreyController A) (e₁ : ℝ) : 0 < c.aHat e₁ := by
  rw [aHat_eq_inv]; exact inv_pos.mpr (mul_pos c.x₁StarZero_pos (c.γHat₂_pos e₁))

/-- Nominal prey gain constant `m_1`. -/
noncomputable def m₁Const {A : ℝ} (c : PredatorPreyController A) : ℝ :=
  c.model.κ₁ / (c.x₁StarZero * c.model.γ₂ *
    (∫ a in (0 : ℝ)..A, extendProfile c.model.agePos.le c.model.π₀₁ a * c.model.n₁ a))

/-- Identity `m_1 = a`. -/
theorem m₁Const_eq_aParam {A : ℝ} (c : PredatorPreyController A) : c.m₁Const = c.aParam := by
  dsimp [m₁Const]; rw [c.model.inner_π₀₁_n₁, aParam_def]
  have hκ₁ : c.model.κ₁ ≠ 0 := c.model.κ₁_pos.ne'
  have hx₁ : c.x₁StarZero ≠ 0 := c.x₁StarZero_pos.ne'
  have hγ₂ : c.model.γ₂ ≠ 0 := c.model.γ₂_pos.ne'
  field_simp

/-- Perturbed prey gain constant `\hat m_1(e_1)`. -/
noncomputable def m₁Hat {A : ℝ} (c : PredatorPreyController A) (e₁ : ℝ) : ℝ :=
  (c.model.κ₁ + c.K₁ e₁) / (c.x₁StarZero * (c.model.γ₂ + c.Γ₂ e₁) *
    ((∫ a in (0 : ℝ)..A, extendProfile c.model.agePos.le c.model.π₀₁ a * c.model.n₁ a) +
      c.P₁ e₁))

/-- Zero-error evaluation `\hat m_1(0) = m_1`. -/
@[simp] theorem m₁Hat_zero {A : ℝ} (c : PredatorPreyController A) : c.m₁Hat 0 = c.m₁Const := by
  dsimp [m₁Hat, m₁Const, K₁, Γ₂, P₁, κHat₁, γHat₂, πHat₁, ζHat₁]
  simp [model_κ₁_eq, model_γ₂_eq, model_π₀₁_eq]

/-- Strict positivity `\hat m_1(e_1) > 0`. -/
theorem m₁Hat_pos {A : ℝ} (c : PredatorPreyController A) (e₁ : ℝ) : 0 < c.m₁Hat e₁ := by
  dsimp [m₁Hat]; rw [κ₁_add_K₁, γ₂_add_Γ₂, inner_π₀₁_n₁_add_P₁]
  exact div_pos (c.κHat₁_pos e₁)
    (mul_pos (mul_pos c.x₁StarZero_pos (c.γHat₂_pos e₁)) (c.inner_πHat₁_n₁_pos e₁))

/-- Nominal predator gain constant `m_2`. -/
noncomputable def m₂Const {A : ℝ} (c : PredatorPreyController A) : ℝ :=
  (c.model.γ₁ * c.x₂StarZero *
    (∫ a in (0 : ℝ)..A, extendProfile c.model.agePos.le c.model.π₀₂ a * c.model.n₂ a)) /
      c.model.κ₂

/-- Identity `m_2 = b`. -/
theorem m₂Const_eq_bParam {A : ℝ} (c : PredatorPreyController A) : c.m₂Const = c.bParam := by
  dsimp [m₂Const]; rw [c.model.inner_π₀₂_n₂, c.bParam_eq_γ₁_mul_x₂StarZero]
  have hκ₂ : c.model.κ₂ ≠ 0 := c.model.κ₂_pos.ne'
  field_simp

/-- Perturbed predator gain constant `\hat m_2(e_2)`. -/
noncomputable def m₂Hat {A : ℝ} (c : PredatorPreyController A) (e₂ : ℝ) : ℝ :=
  ((c.model.γ₁ + c.Γ₁ e₂) * c.x₂StarZero *
    ((∫ a in (0 : ℝ)..A, extendProfile c.model.agePos.le c.model.π₀₂ a * c.model.n₂ a) +
      c.P₂ e₂)) / (c.model.κ₂ + c.K₂ e₂)

/-- Zero-error evaluation `\hat m_2(0) = m_2`. -/
@[simp] theorem m₂Hat_zero {A : ℝ} (c : PredatorPreyController A) : c.m₂Hat 0 = c.m₂Const := by
  dsimp [m₂Hat, m₂Const, Γ₁, K₂, P₂, γHat₁, κHat₂, πHat₂, ζHat₂]
  simp [model_γ₁_eq, model_κ₂_eq, model_π₀₂_eq]

/-- Strict positivity `\hat m_2(e_2) > 0`. -/
theorem m₂Hat_pos {A : ℝ} (c : PredatorPreyController A) (e₂ : ℝ) : 0 < c.m₂Hat e₂ := by
  dsimp [m₂Hat]; rw [γ₁_add_Γ₁, κ₂_add_K₂, inner_π₀₂_n₂_add_P₂]
  exact div_pos (mul_pos (mul_pos (c.γHat₁_pos e₂) c.x₂StarZero_pos) (c.inner_πHat₂_n₂_pos e₂))
    (c.κHat₂_pos e₂)

/-- Exact state-dependent feedback function `S(\eta)`. -/
noncomputable def SExact {A : ℝ} (c : PredatorPreyController A)
    (η : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 + c.ε) * (c.model.ζ₂ - c.model.ζ₁) - c.ε * c.aParam -
    c.m₁Const * Real.exp (-η 0) + (1 + c.ε) * c.m₂Const * Real.exp (η 1)

/-- Defining formula for `SExact`. -/
theorem SExact_def {A : ℝ} (c : PredatorPreyController A) (η : EuclideanSpace ℝ (Fin 2)) :
    c.SExact η = (1 + c.ε) * (c.model.ζ₂ - c.model.ζ₁) - c.ε * c.aParam -
      c.m₁Const * Real.exp (-η 0) + (1 + c.ε) * c.m₂Const * Real.exp (η 1) := rfl

/-- Approximate state-dependent feedback function `\hat S(\eta)`. -/
noncomputable def SApprox {A : ℝ} (c : PredatorPreyController A) (e₁ e₂ : ℝ)
    (η : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 + c.ε) * (c.ζHat₂ e₂ - c.ζHat₁ e₁) - c.ε * c.aHat e₁ -
    c.m₁Hat e₁ * Real.exp (-η 0) + (1 + c.ε) * c.m₂Hat e₂ * Real.exp (η 1)

/-- Defining formula for `SApprox`. -/
theorem SApprox_def {A : ℝ} (c : PredatorPreyController A) (e₁ e₂ : ℝ)
    (η : EuclideanSpace ℝ (Fin 2)) :
    c.SApprox e₁ e₂ η = (1 + c.ε) * (c.ζHat₂ e₂ - c.ζHat₁ e₁) - c.ε * c.aHat e₁ -
      c.m₁Hat e₁ * Real.exp (-η 0) + (1 + c.ε) * c.m₂Hat e₂ * Real.exp (η 1) := rfl

/-- Zero-error evaluation `\hat S(\eta, 0, 0) = S(\eta)`. -/
@[simp] theorem SApprox_zero {A : ℝ} (c : PredatorPreyController A)
    (η : EuclideanSpace ℝ (Fin 2)) : c.SApprox 0 0 η = c.SExact η := by
  rw [SApprox_def, SExact_def]; dsimp [ζHat₁, ζHat₂]; simp

/-- Exact error identity for `\hat S(\eta) - S(\eta)`. -/
theorem SApprox_sub_SExact {A : ℝ} (c : PredatorPreyController A) (e₁ e₂ : ℝ)
    (η : EuclideanSpace ℝ (Fin 2)) :
    c.SApprox e₁ e₂ η - c.SExact η =
      (1 + c.ε) * (e₁ - e₂) - c.ε * (c.aHat e₁ - c.aParam) -
        (c.m₁Hat e₁ - c.m₁Const) * Real.exp (-η 0) +
        (1 + c.ε) * (c.m₂Hat e₂ - c.m₂Const) * Real.exp (η 1) := by
  rw [SApprox_def, SExact_def]; dsimp [ζHat₁, ζHat₂]; ring

end PredatorPreyController

end ApproximateOperators

section Controllers

namespace PredatorPreyController

/-- Nominal PDE feedback law `u_{\mathrm{nom}}(x_1, x_2)` in age-profile inner products. -/
noncomputable def uNomPDE {A : ℝ} (c : PredatorPreyController A)
    (x₁ x₂ : AgeProfile A) : ℝ :=
  c.model.ζ₂ - (c.x₁StarZero * c.model.γ₂)⁻¹ +
    c.β * ((1 + c.ε) * (c.model.ζ₂ - c.model.ζ₁) - c.ε / (c.x₁StarZero * c.model.γ₂) -
      c.model.κ₁ / (c.model.γ₂ * (∫ a in (0 : ℝ)..A,
        extendProfile c.model.agePos.le c.model.π₀₁ a *
          extendProfile c.model.agePos.le x₁ a)) +
      (1 + c.ε) * (c.model.γ₁ / c.model.κ₂) * (∫ a in (0 : ℝ)..A,
        extendProfile c.model.agePos.le c.model.π₀₂ a *
          extendProfile c.model.agePos.le x₂ a))

/-- Approximate PDE feedback law `\hat u(x_1, x_2, e_1, e_2)` expressed in approximate age-profile
inner products. -/
noncomputable def uApproxPDE {A : ℝ} (c : PredatorPreyController A)
    (e₁ e₂ : ℝ) (x₁ x₂ : AgeProfile A) : ℝ :=
  c.ζHat₂ e₂ - (c.x₁StarZero * c.γHat₂ e₁)⁻¹ +
    c.β * ((1 + c.ε) * (c.ζHat₂ e₂ - c.ζHat₁ e₁) - c.ε / (c.x₁StarZero * c.γHat₂ e₁) -
      c.κHat₁ e₁ / (c.γHat₂ e₁ * (∫ a in (0 : ℝ)..A,
        extendProfile c.model.agePos.le (c.πHat₁ e₁) a *
          extendProfile c.model.agePos.le x₁ a)) +
      (1 + c.ε) * (c.γHat₁ e₂ / c.κHat₂ e₂) * (∫ a in (0 : ℝ)..A,
        extendProfile c.model.agePos.le (c.πHat₂ e₂) a *
          extendProfile c.model.agePos.le x₂ a))

/-- Zero-error evaluation `\hat u(x_1, x_2, 0, 0) = u_{\mathrm{nom}}(x_1, x_2)`. -/
@[simp] theorem uApproxPDE_zero {A : ℝ} (c : PredatorPreyController A) (x₁ x₂ : AgeProfile A) :
    c.uApproxPDE 0 0 x₁ x₂ = c.uNomPDE x₁ x₂ := by
  dsimp [uApproxPDE, uNomPDE, ζHat₁, ζHat₂, κHat₁, γHat₁, γHat₂, κHat₂, πHat₁, πHat₂]
  simp [model_γ₁_eq, model_γ₂_eq, model_κ₁_eq, model_κ₂_eq, model_π₀₁_eq, model_π₀₂_eq]

/-- Approximate feedback law `\hat u(\eta, e_1, e_2)` in reduced logarithmic coordinates. -/
noncomputable def uApprox {A : ℝ} (c : PredatorPreyController A) (e₁ e₂ : ℝ)
    (η : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  c.ζHat₂ e₂ - c.aHat e₁ + c.β * c.SApprox e₁ e₂ η

/-- Defining formula for `uApprox`. -/
theorem uApprox_def {A : ℝ} (c : PredatorPreyController A) (e₁ e₂ : ℝ)
    (η : EuclideanSpace ℝ (Fin 2)) :
    c.uApprox e₁ e₂ η = c.ζHat₂ e₂ - c.aHat e₁ + c.β * c.SApprox e₁ e₂ η := rfl

/-- Nominal feedback law `u_{\mathrm{nom}}(\eta) = \hat u(\eta, 0, 0)` in reduced coordinates. -/
noncomputable def uNom {A : ℝ} (c : PredatorPreyController A)
    (η : EuclideanSpace ℝ (Fin 2)) : ℝ := c.uApprox 0 0 η

/-- Defining formula for `uNom`. -/
theorem uNom_def {A : ℝ} (c : PredatorPreyController A) (η : EuclideanSpace ℝ (Fin 2)) :
    c.uNom η = c.uApprox 0 0 η := rfl

private lemma inner_piHat_eq {A : ℝ} (hA : 0 ≤ A) {κ xStar ηi : ℝ}
    (hκ : κ ≠ 0) {n : ℝ → ℝ} {π₀ πHat x : AgeProfile A}
    (h_pos : 0 < ∫ a in (0 : ℝ)..A, extendProfile hA π₀ a * extendProfile hA x a)
    (hxStar : 0 < xStar) (hκ_pos : 0 < κ)
    (hx : ∀ a ∈ Set.Icc 0 A, κ * extendProfile hA x a =
      n a * (∫ s in (0 : ℝ)..A, extendProfile hA π₀ s * extendProfile hA x s))
    (hη : ηi = Real.log ((∫ a in (0 : ℝ)..A, extendProfile hA π₀ a * extendProfile hA x a) /
      (xStar * κ))) :
    (∫ a in (0 : ℝ)..A, extendProfile hA πHat a * extendProfile hA x a) =
      xStar * Real.exp ηi * (∫ a in (0 : ℝ)..A, extendProfile hA πHat a * n a) := by
  have hexp : Real.exp ηi = (∫ a in (0 : ℝ)..A, extendProfile hA π₀ a * extendProfile hA x a) /
      (xStar * κ) := by rw [hη]; exact Real.exp_log (div_pos h_pos (mul_pos hxStar hκ_pos))
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun a ha ↦ ?_
  rw [Set.uIcc_of_le hA] at ha
  have hmul := hx a ha
  have hx_a : extendProfile hA x a = xStar * Real.exp ηi * n a := by
    calc extendProfile hA x a = (κ * extendProfile hA x a) / κ := by field_simp
      _ = (n a * (∫ s in (0 : ℝ)..A, extendProfile hA π₀ s * extendProfile hA x s)) / κ := by
            rw [hmul]
      _ = xStar * Real.exp ηi * n a := by rw [hexp]; field_simp [hxStar.ne']
  rw [hx_a]; ring

/-- Equivalence between `uApproxPDE` and `uApprox` along the invariant subspace
`\kappa_i x_i(a) = n_i(a)\langle \pi_{0,i}, x_i \rangle` and logarithmic coordinates
`\eta_i = \ln(\langle \pi_{0,i}, x_i \rangle / (x_i^*(0) \kappa_i))`. -/
theorem uApproxPDE_eq_uApprox {A : ℝ} (c : PredatorPreyController A) (e₁ e₂ : ℝ)
    {x₁ x₂ : AgeProfile A} {η : EuclideanSpace ℝ (Fin 2)}
    (h₁_pos : 0 < ∫ a in (0 : ℝ)..A,
      extendProfile c.model.agePos.le c.model.π₀₁ a * extendProfile c.model.agePos.le x₁ a)
    (h₂_pos : 0 < ∫ a in (0 : ℝ)..A,
      extendProfile c.model.agePos.le c.model.π₀₂ a * extendProfile c.model.agePos.le x₂ a)
    (hx₁ : ∀ a ∈ Set.Icc 0 A, c.model.κ₁ * extendProfile c.model.agePos.le x₁ a =
      c.model.n₁ a * (∫ s in (0 : ℝ)..A,
        extendProfile c.model.agePos.le c.model.π₀₁ s * extendProfile c.model.agePos.le x₁ s))
    (hx₂ : ∀ a ∈ Set.Icc 0 A, c.model.κ₂ * extendProfile c.model.agePos.le x₂ a =
      c.model.n₂ a * (∫ s in (0 : ℝ)..A,
        extendProfile c.model.agePos.le c.model.π₀₂ s * extendProfile c.model.agePos.le x₂ s))
    (hη₁ : η 0 = Real.log ((∫ a in (0 : ℝ)..A,
      extendProfile c.model.agePos.le c.model.π₀₁ a * extendProfile c.model.agePos.le x₁ a) /
        (c.x₁StarZero * c.model.κ₁)))
    (hη₂ : η 1 = Real.log ((∫ a in (0 : ℝ)..A,
      extendProfile c.model.agePos.le c.model.π₀₂ a * extendProfile c.model.agePos.le x₂ a) /
        (c.x₂StarZero * c.model.κ₂))) :
    c.uApproxPDE e₁ e₂ x₁ x₂ = c.uApprox e₁ e₂ η := by
  have hA := c.model.agePos.le
  have hi₁ := inner_piHat_eq hA c.model.κ₁_pos.ne' (πHat := c.πHat₁ e₁) h₁_pos
    c.x₁StarZero_pos c.model.κ₁_pos hx₁ hη₁
  have hi₂ := inner_piHat_eq hA c.model.κ₂_pos.ne' (πHat := c.πHat₂ e₂) h₂_pos
    c.x₂StarZero_pos c.model.κ₂_pos hx₂ hη₂
  dsimp [uApproxPDE, m₁Hat, m₂Hat]; rw [uApprox_def, SApprox_def, aHat_eq_inv]
  dsimp [m₁Hat, m₂Hat]
  rw [κ₁_add_K₁, κ₂_add_K₂, γ₁_add_Γ₁, γ₂_add_Γ₂, inner_π₀₁_n₁_add_P₁, inner_π₀₂_n₂_add_P₂,
    hi₁, hi₂, Real.exp_neg]
  have hγ₂_ne : c.γHat₂ e₁ ≠ 0 := (c.γHat₂_pos e₁).ne'
  have hκ₂_ne : c.κHat₂ e₂ ≠ 0 := (c.κHat₂_pos e₂).ne'
  have hx₁₀_ne : c.x₁StarZero ≠ 0 := c.x₁StarZero_pos.ne'
  have hp₁_ne : (∫ a in (0 : ℝ)..A, extendProfile hA (c.πHat₁ e₁) a * c.model.n₁ a) ≠ 0 :=
    (c.inner_πHat₁_n₁_pos e₁).ne'
  have he₁_ne : Real.exp (η 0) ≠ 0 := (Real.exp_pos _).ne'
  field_simp

/-- Equivalence between `u_{\mathrm{nom}}(x_1, x_2)` and `u_{\mathrm{nom}}(\eta)` along the
invariant age-profile relation. -/
theorem uNomPDE_eq_uNom {A : ℝ} (c : PredatorPreyController A)
    {x₁ x₂ : AgeProfile A} {η : EuclideanSpace ℝ (Fin 2)}
    (h₁_pos : 0 < ∫ a in (0 : ℝ)..A,
      extendProfile c.model.agePos.le c.model.π₀₁ a * extendProfile c.model.agePos.le x₁ a)
    (h₂_pos : 0 < ∫ a in (0 : ℝ)..A,
      extendProfile c.model.agePos.le c.model.π₀₂ a * extendProfile c.model.agePos.le x₂ a)
    (hx₁ : ∀ a ∈ Set.Icc 0 A, c.model.κ₁ * extendProfile c.model.agePos.le x₁ a =
      c.model.n₁ a * (∫ s in (0 : ℝ)..A,
        extendProfile c.model.agePos.le c.model.π₀₁ s * extendProfile c.model.agePos.le x₁ s))
    (hx₂ : ∀ a ∈ Set.Icc 0 A, c.model.κ₂ * extendProfile c.model.agePos.le x₂ a =
      c.model.n₂ a * (∫ s in (0 : ℝ)..A,
        extendProfile c.model.agePos.le c.model.π₀₂ s * extendProfile c.model.agePos.le x₂ s))
    (hη₁ : η 0 = Real.log ((∫ a in (0 : ℝ)..A,
      extendProfile c.model.agePos.le c.model.π₀₁ a * extendProfile c.model.agePos.le x₁ a) /
        (c.x₁StarZero * c.model.κ₁)))
    (hη₂ : η 1 = Real.log ((∫ a in (0 : ℝ)..A,
      extendProfile c.model.agePos.le c.model.π₀₂ a * extendProfile c.model.agePos.le x₂ a) /
        (c.x₂StarZero * c.model.κ₂))) :
    c.uNomPDE x₁ x₂ = c.uNom η := by
  rw [← uApproxPDE_zero, uNom_def]
  exact c.uApproxPDE_eq_uApprox 0 0 h₁_pos h₂_pos hx₁ hx₂ hη₁ hη₂

/-- Controller approximation perturbation `\Delta_u(\eta, e_1, e_2) =
\hat u(\eta, e_1, e_2) - \hat u(\eta, 0, 0)`. -/
noncomputable def deltaU {A : ℝ} (c : PredatorPreyController A) (e₁ e₂ : ℝ)
    (η : EuclideanSpace ℝ (Fin 2)) : ℝ := c.uApprox e₁ e₂ η - c.uApprox 0 0 η

/-- Defining formula for `deltaU`. -/
theorem deltaU_def {A : ℝ} (c : PredatorPreyController A) (e₁ e₂ : ℝ)
    (η : EuclideanSpace ℝ (Fin 2)) :
    c.deltaU e₁ e₂ η = c.uApprox e₁ e₂ η - c.uApprox 0 0 η := rfl

/-- Zero-error evaluation `\Delta_u(\eta, 0, 0) = 0`. -/
@[simp] theorem deltaU_zero {A : ℝ} (c : PredatorPreyController A)
    (η : EuclideanSpace ℝ (Fin 2)) : c.deltaU 0 0 η = 0 := by simp [deltaU_def]

/-- Exact error decomposition `\Delta_u(\eta, e_1, e_2) = -e_2 - (\hat a - a) +
\beta (\hat S(\eta) - S(\eta))`. -/
theorem deltaU_eq {A : ℝ} (c : PredatorPreyController A) (e₁ e₂ : ℝ)
    (η : EuclideanSpace ℝ (Fin 2)) :
    c.deltaU e₁ e₂ η =
      -e₂ - (c.aHat e₁ - c.aParam) + c.β * (c.SApprox e₁ e₂ η - c.SExact η) := by
  rw [deltaU_def, uApprox_def, uApprox_def, aHat_zero, SApprox_zero]
  dsimp [ζHat₂]; ring

end PredatorPreyController

end Controllers

section LyapunovAndODE

namespace PredatorPreyController

/-- Nonlinear prey error coordinate `\phi_1(\eta_1) = a (1 - e^{-\eta_1})`. -/
noncomputable def φ₁ {A : ℝ} (c : PredatorPreyController A) (η₁ : ℝ) : ℝ :=
  c.aParam * (1 - Real.exp (-η₁))

/-- Defining formula for `φ₁`. -/
theorem φ₁_def {A : ℝ} (c : PredatorPreyController A) (η₁ : ℝ) :
    c.φ₁ η₁ = c.aParam * (1 - Real.exp (-η₁)) := rfl

/-- Origin value `\phi_1(0) = 0`. -/
@[simp] theorem φ₁_zero {A : ℝ} (c : PredatorPreyController A) : c.φ₁ 0 = 0 := by simp [φ₁_def]

/-- Nonlinear predator error coordinate `\phi_2(\eta_2) = b (e^{\eta_2} - 1)`. -/
noncomputable def φ₂ {A : ℝ} (c : PredatorPreyController A) (η₂ : ℝ) : ℝ :=
  c.bParam * (Real.exp η₂ - 1)

/-- Defining formula for `φ₂`. -/
theorem φ₂_def {A : ℝ} (c : PredatorPreyController A) (η₂ : ℝ) :
    c.φ₂ η₂ = c.bParam * (Real.exp η₂ - 1) := rfl

/-- Origin value `\phi_2(0) = 0`. -/
@[simp] theorem φ₂_zero {A : ℝ} (c : PredatorPreyController A) : c.φ₂ 0 = 0 := by simp [φ₂_def]

/-- Two-dimensional nonlinear coordinate vector `[\phi_1(\eta_1), \phi_2(\eta_2)]`. -/
noncomputable def phiVec {A : ℝ} (c : PredatorPreyController A)
    (η : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ := ![c.φ₁ (η 0), c.φ₂ (η 1)]

theorem phiVec_def {A : ℝ} (c : PredatorPreyController A) (η : EuclideanSpace ℝ (Fin 2)) :
    c.phiVec η = ![c.φ₁ (η 0), c.φ₂ (η 1)] := rfl

/-- Euclidean norm `r(\eta) = \sqrt{\phi_1(\eta_1)^2 + \phi_2(\eta_2)^2}`. -/
noncomputable def rNorm {A : ℝ} (c : PredatorPreyController A)
    (η : EuclideanSpace ℝ (Fin 2)) : ℝ := Real.sqrt (c.φ₁ (η 0) ^ 2 + c.φ₂ (η 1) ^ 2)

/-- Defining formula for `rNorm`. -/
theorem rNorm_def {A : ℝ} (c : PredatorPreyController A) (η : EuclideanSpace ℝ (Fin 2)) :
    c.rNorm η = Real.sqrt (c.φ₁ (η 0) ^ 2 + c.φ₂ (η 1) ^ 2) := rfl

/-- Nonnegativity `0 \le r(\eta)`. -/
theorem rNorm_nonneg {A : ℝ} (c : PredatorPreyController A) (η : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ c.rNorm η := Real.sqrt_nonneg _

/-- Squared norm identity `r(\eta)^2 = \phi_1(\eta_1)^2 + \phi_2(\eta_2)^2`. -/
theorem rNorm_sq {A : ℝ} (c : PredatorPreyController A) (η : EuclideanSpace ℝ (Fin 2)) :
    c.rNorm η ^ 2 = c.φ₁ (η 0) ^ 2 + c.φ₂ (η 1) ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Origin norm `r(0) = 0`. -/
@[simp] theorem rNorm_zero {A : ℝ} (c : PredatorPreyController A) : c.rNorm 0 = 0 := by
  simp [rNorm_def]

/-- Positive definiteness `r(\eta) = 0 \leftrightarrow \eta = 0`. -/
theorem rNorm_eq_zero_iff {A : ℝ} (c : PredatorPreyController A) (η : EuclideanSpace ℝ (Fin 2)) :
    c.rNorm η = 0 ↔ η = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ c.rNorm_zero⟩
  have hsq : c.φ₁ (η 0) ^ 2 + c.φ₂ (η 1) ^ 2 = 0 := by rw [← c.rNorm_sq η, h, sq, zero_mul]
  have h1 : c.φ₁ (η 0) = 0 := by nlinarith [sq_nonneg (c.φ₁ (η 0)), sq_nonneg (c.φ₂ (η 1))]
  have h2 : c.φ₂ (η 1) = 0 := by nlinarith [sq_nonneg (c.φ₁ (η 0)), sq_nonneg (c.φ₂ (η 1))]
  rw [φ₁_def, mul_eq_zero] at h1; rw [φ₂_def, mul_eq_zero] at h2
  have hη0 : η 0 = 0 := by
    have := congrArg Real.log
      (show Real.exp (-η 0) = 1 by linarith [h1.resolve_left c.aParam_pos.ne'])
    simp only [Real.log_exp, Real.log_one] at this; linarith
  have hη1 : η 1 = 0 := by
    have := congrArg Real.log
      (show Real.exp (η 1) = 1 by linarith [h2.resolve_left c.bParam_pos.ne'])
    simpa only [Real.log_exp, Real.log_one] using this
  ext i; fin_cases i <;> [exact hη0; exact hη1]

/-- Continuity of `r(\eta)`. -/
@[continuity, fun_prop] theorem continuous_rNorm {A : ℝ} (c : PredatorPreyController A) :
    Continuous c.rNorm := by
  have h0 : Continuous fun η : EuclideanSpace ℝ (Fin 2) ↦ η 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have h1 : Continuous fun η : EuclideanSpace ℝ (Fin 2) ↦ η 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  unfold rNorm φ₁ φ₂; fun_prop

/-- Boundedness domain `\mathcal{D}_* = \{\eta \in \mathbb{R}^2 : r(\eta) < \min\{a, b\}\}`. -/
def dStarDomain {A : ℝ} (c : PredatorPreyController A) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {η | c.rNorm η < min c.aParam c.bParam}

/-- Membership characterization for `\mathcal{D}_*`. -/
@[simp] theorem mem_dStarDomain_iff {A : ℝ} (c : PredatorPreyController A)
    {η : EuclideanSpace ℝ (Fin 2)} : η ∈ c.dStarDomain ↔ c.rNorm η < min c.aParam c.bParam :=
  Iff.rfl

/-- Origin membership `0 \in \mathcal{D}_*`. -/
theorem zero_mem_dStarDomain {A : ℝ} (c : PredatorPreyController A) : 0 ∈ c.dStarDomain := by
  rw [mem_dStarDomain_iff, rNorm_zero]; exact lt_min c.aParam_pos c.bParam_pos

/-- Lyapunov function `V_1(\eta) = a (e^{-\eta_1} + \eta_1 - 1) +
(1 + \varepsilon) b (e^{\eta_2} - \eta_2 - 1)`. -/
noncomputable def V₁ {A : ℝ} (c : PredatorPreyController A)
    (η : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  c.aParam * (Real.exp (-η 0) + η 0 - 1) +
    (1 + c.ε) * c.bParam * (Real.exp (η 1) - η 1 - 1)

/-- Defining formula for `V₁`. -/
theorem V₁_def {A : ℝ} (c : PredatorPreyController A) (η : EuclideanSpace ℝ (Fin 2)) :
    c.V₁ η = c.aParam * (Real.exp (-η 0) + η 0 - 1) +
      (1 + c.ε) * c.bParam * (Real.exp (η 1) - η 1 - 1) := rfl

/-- Nonnegativity `0 \le V_1(\eta)`. -/
theorem V₁_nonneg {A : ℝ} (c : PredatorPreyController A) (η : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ c.V₁ η := by
  rw [V₁_def]
  exact add_nonneg (mul_nonneg c.aParam_pos.le (by linarith [Real.add_one_le_exp (-η 0)]))
    (mul_nonneg (mul_nonneg c.one_add_ε_pos.le c.bParam_pos.le)
      (by linarith [Real.add_one_le_exp (η 1)]))

/-- Origin value `V_1(0) = 0`. -/
@[simp] theorem V₁_zero {A : ℝ} (c : PredatorPreyController A) : c.V₁ 0 = 0 := by simp [V₁_def]

/-- Continuity of `V_1`. -/
@[continuity, fun_prop] theorem continuous_V₁ {A : ℝ} (c : PredatorPreyController A) :
    Continuous c.V₁ := by
  have h0 : Continuous fun η : EuclideanSpace ℝ (Fin 2) ↦ η 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have h1 : Continuous fun η : EuclideanSpace ℝ (Fin 2) ↦ η 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  unfold V₁; fun_prop

/-- Sublevel set `\Omega_r = \{\eta \in \mathbb{R}^2 : V_1(\eta) \le r\}`. -/
def Omega {A : ℝ} (c : PredatorPreyController A) (r : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {η | c.V₁ η ≤ r}

/-- Membership characterization for `\Omega_r`. -/
@[simp] theorem mem_Omega_iff {A : ℝ} (c : PredatorPreyController A) {r : ℝ}
    {η : EuclideanSpace ℝ (Fin 2)} : η ∈ c.Omega r ↔ c.V₁ η ≤ r := Iff.rfl

/-- Closedness of `\Omega_r`. -/
theorem isClosed_Omega {A : ℝ} (c : PredatorPreyController A) (r : ℝ) : IsClosed (c.Omega r) :=
  isClosed_le c.continuous_V₁ continuous_const

/-- Origin membership `0 \in \Omega_r` for `0 \le r`. -/
theorem zero_mem_Omega {A : ℝ} (c : PredatorPreyController A) {r : ℝ} (hr : 0 ≤ r) :
    0 ∈ c.Omega r := by rw [mem_Omega_iff, V₁_zero]; exact hr

/-- Symmetric `2 \times 2` Lyapunov derivative matrix `Q` satisfying
`\dot V_1 = -\phi^T Q \phi - d(\eta)\Delta_u`. -/
noncomputable def QMatrix {A : ℝ} (c : PredatorPreyController A) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then c.β else (2 * c.β * (1 + c.ε) - c.ε) / 2)
    else (if j = 0 then (2 * c.β * (1 + c.ε) - c.ε) / 2 else c.β * (1 + c.ε) ^ 2)

/-- Defining formula for `QMatrix`. -/
theorem QMatrix_def {A : ℝ} (c : PredatorPreyController A) :
    c.QMatrix = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then c.β else (2 * c.β * (1 + c.ε) - c.ε) / 2)
      else (if j = 0 then (2 * c.β * (1 + c.ε) - c.ε) / 2 else c.β * (1 + c.ε) ^ 2) := rfl

/-- Hermitianness of `QMatrix`. -/
theorem QMatrix_isHermitian {A : ℝ} (c : PredatorPreyController A) : c.QMatrix.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i <;> fin_cases j <;> simp [QMatrix_def])

/-- Trace formula `\mathrm{tr}(Q) = \beta (1 + (1 + \varepsilon)^2)`. -/
theorem QMatrix_trace {A : ℝ} (c : PredatorPreyController A) :
    c.QMatrix.trace = c.β * (1 + (1 + c.ε) ^ 2) := by
  rw [Matrix.trace_fin_two, QMatrix_def]
  simp only [Matrix.of_apply, ↓reduceIte, Fin.isValue, one_ne_zero]; ring

/-- Determinant formula `\det(Q) = \varepsilon (4\beta(1 + \varepsilon) - \varepsilon) / 4`. -/
theorem QMatrix_det {A : ℝ} (c : PredatorPreyController A) :
    c.QMatrix.det = c.ε * (4 * c.β * (1 + c.ε) - c.ε) / 4 := by
  rw [Matrix.det_fin_two, QMatrix_def]
  simp only [Matrix.of_apply, ↓reduceIte, Fin.isValue, one_ne_zero]; ring

/-- Positivity of `\det(Q) > 0` under `\beta > \varepsilon / (4 (1 + \varepsilon))`. -/
theorem QMatrix_det_pos {A : ℝ} (c : PredatorPreyController A) : 0 < c.QMatrix.det := by
  rw [c.QMatrix_det]
  have h1 : c.ε < 4 * c.β * (1 + c.ε) := by
    have := (div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) c.one_add_ε_pos)).mp c.β_gt
    linarith
  exact div_pos (mul_pos c.ε_pos (sub_pos.mpr h1)) (by norm_num)

/-- Positive definiteness of `QMatrix`. -/
theorem QMatrix_posDef {A : ℝ} (c : PredatorPreyController A) : c.QMatrix.PosDef :=
  c.QMatrix_isHermitian.posDef_fin_two_iff_trace_pos_and_det_pos.mpr
    ⟨by rw [c.QMatrix_trace]; exact mul_pos c.β_pos (by positivity), c.QMatrix_det_pos⟩

/-- Minimum eigenvalue `\lambda_* = \lambda_{\min}(Q) > 0`. -/
noncomputable def lambdaStar {A : ℝ} (c : PredatorPreyController A) : ℝ :=
  c.QMatrix_isHermitian.minEigenvalue

/-- Defining formula for `lambdaStar`. -/
theorem lambdaStar_def {A : ℝ} (c : PredatorPreyController A) :
    c.lambdaStar = c.QMatrix_isHermitian.minEigenvalue := rfl

/-- Strict positivity `\lambda_* > 0`. -/
theorem lambdaStar_pos {A : ℝ} (c : PredatorPreyController A) : 0 < c.lambdaStar :=
  c.QMatrix_isHermitian.posDef_iff_minEigenvalue_pos.mp c.QMatrix_posDef

/-- Quadratic-form lower bound `\lambda_* r(\eta)^2 \le \phi(\eta)^T Q \phi(\eta)`. -/
theorem lambdaStar_mul_rNorm_sq_le {A : ℝ} (c : PredatorPreyController A)
    (η : EuclideanSpace ℝ (Fin 2)) :
    c.lambdaStar * c.rNorm η ^ 2 ≤ c.phiVec η ⬝ᵥ (c.QMatrix *ᵥ c.phiVec η) := by
  have hdot : c.phiVec η ⬝ᵥ c.phiVec η = c.rNorm η ^ 2 := by
    rw [c.rNorm_sq]; dsimp [phiVec]; rw [dotProduct, Fin.sum_univ_two]; simp [sq]
  rw [lambdaStar_def, ← hdot]
  exact c.QMatrix_isHermitian.minEigenvalue_mul_dotProduct_le (c.phiVec η)

/-- Explicit expression for `\phi(\eta)^T Q \phi(\eta)`. -/
theorem phiVec_quadForm_eq {A : ℝ} (c : PredatorPreyController A)
    (η : EuclideanSpace ℝ (Fin 2)) :
    c.phiVec η ⬝ᵥ (c.QMatrix *ᵥ c.phiVec η) =
      c.β * c.φ₁ (η 0) ^ 2 - (c.ε - 2 * c.β * (1 + c.ε)) * c.φ₁ (η 0) * c.φ₂ (η 1) +
        c.β * (1 + c.ε) ^ 2 * c.φ₂ (η 1) ^ 2 := by
  dsimp [phiVec]; rw [QMatrix_def]
  simp only [dotProduct, Fin.sum_univ_two, Matrix.mulVec, Matrix.of_apply,
    Fin.isValue, ↓reduceIte, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Nominal closed-loop prey drift `\dot\eta_1^{\mathrm{nom}}(\eta)`. -/
noncomputable def dotEta₁Nom {A : ℝ} (c : PredatorPreyController A)
    (η : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -c.β * c.φ₁ (η 0) - (1 + c.β * (1 + c.ε)) * c.φ₂ (η 1)

theorem dotEta₁Nom_def {A : ℝ} (c : PredatorPreyController A) (η : EuclideanSpace ℝ (Fin 2)) :
    c.dotEta₁Nom η = -c.β * c.φ₁ (η 0) - (1 + c.β * (1 + c.ε)) * c.φ₂ (η 1) := rfl

/-- Nominal closed-loop predator drift `\dot\eta_2^{\mathrm{nom}}(\eta)`. -/
noncomputable def dotEta₂Nom {A : ℝ} (c : PredatorPreyController A)
    (η : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 - c.β) * c.φ₁ (η 0) - c.β * (1 + c.ε) * c.φ₂ (η 1)

theorem dotEta₂Nom_def {A : ℝ} (c : PredatorPreyController A) (η : EuclideanSpace ℝ (Fin 2)) :
    c.dotEta₂Nom η = (1 - c.β) * c.φ₁ (η 0) - c.β * (1 + c.ε) * c.φ₂ (η 1) := rfl

/-- Nominal closed-loop `\eta`-vector field `\dot\eta^{\mathrm{nom}}(\eta)` in `\mathbb{R}^2`. -/
noncomputable def dotEtaNom {A : ℝ} (c : PredatorPreyController A)
    (η : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![c.dotEta₁Nom η, c.dotEta₂Nom η]

/-- Defining formula for `dotEtaNom`. -/
theorem dotEtaNom_def {A : ℝ} (c : PredatorPreyController A) (η : EuclideanSpace ℝ (Fin 2)) :
    c.dotEtaNom η = WithLp.toLp 2 ![c.dotEta₁Nom η, c.dotEta₂Nom η] := rfl

/-- Steady-state-consistent open-loop `\eta`-dynamics derived from the predator-prey PDE:
`\dot\eta_1 = \zeta_1 - b e^{\eta_2} - u`, `\dot\eta_2 = \zeta_2 - a e^{-\eta_1} - u`. -/
noncomputable def openLoopRHS {A : ℝ} (c : PredatorPreyController A) (u : ℝ)
    (η : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![c.model.ζ₁ - c.bParam * Real.exp (η 1) - u,
    c.model.ζ₂ - c.aParam * Real.exp (-η 0) - u]

/-- Defining formula for `openLoopRHS`. -/
theorem openLoopRHS_def {A : ℝ} (c : PredatorPreyController A) (u : ℝ)
    (η : EuclideanSpace ℝ (Fin 2)) :
    c.openLoopRHS u η = WithLp.toLp 2 ![c.model.ζ₁ - c.bParam * Real.exp (η 1) - u,
      c.model.ζ₂ - c.aParam * Real.exp (-η 0) - u] := rfl

/-- Equilibrium verification: `openLoopRHS u^* 0 = 0`. -/
@[simp] theorem openLoopRHS_zero {A : ℝ} (c : PredatorPreyController A) :
    c.openLoopRHS c.uStar 0 = 0 := by
  ext i; fin_cases i
  · simp [openLoopRHS_def, uStar_eq_ζ₁_sub_bParam]
  · simp [openLoopRHS_def, uStar_eq_ζ₂_sub_aParam]

/-- Closed-loop `\eta`-vector field under the approximate controller `\hat u(\eta, e_1, e_2)`. -/
noncomputable def closedLoopRHS {A : ℝ} (c : PredatorPreyController A) (e₁ e₂ : ℝ)
    (η : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  c.openLoopRHS (c.uApprox e₁ e₂ η) η

/-- Defining formula for `closedLoopRHS`. -/
theorem closedLoopRHS_def {A : ℝ} (c : PredatorPreyController A) (e₁ e₂ : ℝ)
    (η : EuclideanSpace ℝ (Fin 2)) :
    c.closedLoopRHS e₁ e₂ η = c.openLoopRHS (c.uApprox e₁ e₂ η) η := rfl

/-- Exact algebraic form of `u_{\mathrm{nom}}(\eta)` in terms of `\phi_1, \phi_2`. -/
theorem uNom_eq_phi {A : ℝ} (c : PredatorPreyController A) (η : EuclideanSpace ℝ (Fin 2)) :
    c.uNom η = c.model.ζ₂ - c.aParam + c.β * (c.φ₁ (η 0) + (1 + c.ε) * c.φ₂ (η 1)) := by
  rw [uNom_def, uApprox_def, aHat_zero, SApprox_zero, SExact_def,
    m₁Const_eq_aParam, m₂Const_eq_bParam, φ₁_def, φ₂_def, bParam_def]
  dsimp [ζHat₂]; ring

/-- Origin control value `u_{\mathrm{nom}}(0) = u^*`. -/
@[simp] theorem uNom_zero {A : ℝ} (c : PredatorPreyController A) : c.uNom 0 = c.uStar := by
  rw [c.uNom_eq_phi, uStar_eq_ζ₂_sub_aParam]; simp

/-- First coordinate of `closedLoopRHS`: `\dot\eta_1 = \dot\eta_1^{\mathrm{nom}} - \Delta_u`. -/
theorem closedLoopRHS_apply_zero {A : ℝ} (c : PredatorPreyController A) (e₁ e₂ : ℝ)
    (η : EuclideanSpace ℝ (Fin 2)) :
    c.closedLoopRHS e₁ e₂ η 0 = c.dotEta₁Nom η - c.deltaU e₁ e₂ η := by
  have hu : c.uApprox e₁ e₂ η = c.uNom η + c.deltaU e₁ e₂ η := by rw [deltaU_def, uNom_def]; ring
  rw [closedLoopRHS_def, openLoopRHS_def]
  change c.model.ζ₁ - c.bParam * Real.exp (η 1) - c.uApprox e₁ e₂ η =
    c.dotEta₁Nom η - c.deltaU e₁ e₂ η
  dsimp [dotEta₁Nom]; rw [hu, c.uNom_eq_phi, φ₁_def, φ₂_def, bParam_def]; ring

/-- Second coordinate of `closedLoopRHS`: `\dot\eta_2 = \dot\eta_2^{\mathrm{nom}} - \Delta_u`. -/
theorem closedLoopRHS_apply_one {A : ℝ} (c : PredatorPreyController A) (e₁ e₂ : ℝ)
    (η : EuclideanSpace ℝ (Fin 2)) :
    c.closedLoopRHS e₁ e₂ η 1 = c.dotEta₂Nom η - c.deltaU e₁ e₂ η := by
  have hu : c.uApprox e₁ e₂ η = c.uNom η + c.deltaU e₁ e₂ η := by rw [deltaU_def, uNom_def]; ring
  rw [closedLoopRHS_def, openLoopRHS_def]
  change c.model.ζ₂ - c.aParam * Real.exp (-η 0) - c.uApprox e₁ e₂ η =
    c.dotEta₂Nom η - c.deltaU e₁ e₂ η
  dsimp [dotEta₂Nom]; rw [hu, c.uNom_eq_phi, φ₁_def, φ₂_def]; ring

/-- Zero-error closed-loop vector field equals `dotEtaNom`. -/
@[simp] theorem closedLoopRHS_zero_err {A : ℝ} (c : PredatorPreyController A)
    (η : EuclideanSpace ℝ (Fin 2)) : c.closedLoopRHS 0 0 η = c.dotEtaNom η := by
  ext i; fin_cases i
  · simp [closedLoopRHS_apply_zero, dotEtaNom_def]
  · simp [closedLoopRHS_apply_one, dotEtaNom_def]

/-- Origin equilibrium under zero error: `closedLoopRHS 0 0 0 = 0`. -/
theorem closedLoopRHS_zero_eq {A : ℝ} (c : PredatorPreyController A) :
    c.closedLoopRHS 0 0 0 = 0 := by
  rw [closedLoopRHS_def, ← uNom_def, uNom_zero, openLoopRHS_zero]

/-- Lyapunov gradient projection `d(\eta) = \phi_1(\eta_1) + (1 + \varepsilon) \phi_2(\eta_2)`. -/
noncomputable def dFun {A : ℝ} (c : PredatorPreyController A)
    (η : EuclideanSpace ℝ (Fin 2)) : ℝ := c.φ₁ (η 0) + (1 + c.ε) * c.φ₂ (η 1)

theorem dFun_def {A : ℝ} (c : PredatorPreyController A) (η : EuclideanSpace ℝ (Fin 2)) :
    c.dFun η = c.φ₁ (η 0) + (1 + c.ε) * c.φ₂ (η 1) := rfl

/-- Constant `c_\varepsilon = \sqrt{1 + (1 + \varepsilon)^2}`. -/
noncomputable def cEps {A : ℝ} (c : PredatorPreyController A) : ℝ := Real.sqrt (1 + (1 + c.ε) ^ 2)

/-- Defining formula for `cEps`. -/
theorem cEps_def {A : ℝ} (c : PredatorPreyController A) :
    c.cEps = Real.sqrt (1 + (1 + c.ε) ^ 2) := rfl

/-- Positivity `c_\varepsilon > 0`. -/
theorem cEps_pos {A : ℝ} (c : PredatorPreyController A) : 0 < c.cEps := by
  rw [cEps_def]; exact Real.sqrt_pos.mpr (by positivity)

/-- Squared constant `c_\varepsilon^2 = 1 + (1 + \varepsilon)^2`. -/
theorem cEps_sq {A : ℝ} (c : PredatorPreyController A) :
    c.cEps ^ 2 = 1 + (1 + c.ε) ^ 2 := by rw [cEps_def]; exact Real.sq_sqrt (by positivity)

/-- Cauchy-Schwarz bound `|d(\eta)| \le c_\varepsilon r(\eta)`. -/
theorem abs_dFun_le {A : ℝ} (c : PredatorPreyController A) (η : EuclideanSpace ℝ (Fin 2)) :
    |c.dFun η| ≤ c.cEps * c.rNorm η := by
  calc |c.dFun η| = Real.sqrt (c.dFun η ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((c.cEps * c.rNorm η) ^ 2) := Real.sqrt_le_sqrt (by
        rw [mul_pow, c.cEps_sq, c.rNorm_sq]; dsimp [dFun]
        nlinarith [sq_nonneg ((1 + c.ε) * c.φ₁ (η 0) - c.φ₂ (η 1))])
    _ = c.cEps * c.rNorm η := Real.sqrt_sq (mul_nonneg c.cEps_pos.le (c.rNorm_nonneg η))

/-- Exact Lyapunov directional derivative along the perturbed closed-loop vector field. -/
theorem lyapunov_deriv_eq {A : ℝ} (c : PredatorPreyController A) (e₁ e₂ : ℝ)
    (η : EuclideanSpace ℝ (Fin 2)) :
    c.φ₁ (η 0) * c.closedLoopRHS e₁ e₂ η 0 +
        (1 + c.ε) * c.φ₂ (η 1) * c.closedLoopRHS e₁ e₂ η 1 =
      -(c.phiVec η ⬝ᵥ (c.QMatrix *ᵥ c.phiVec η)) - c.dFun η * c.deltaU e₁ e₂ η := by
  rw [c.closedLoopRHS_apply_zero, c.closedLoopRHS_apply_one, c.phiVec_quadForm_eq]
  dsimp [dotEta₁Nom, dotEta₂Nom, dFun]; ring

/-- Quadratic-form upper bound on the Lyapunov derivative. -/
theorem lyapunov_deriv_le {A : ℝ} (c : PredatorPreyController A) (e₁ e₂ : ℝ)
    (η : EuclideanSpace ℝ (Fin 2)) :
    c.φ₁ (η 0) * c.closedLoopRHS e₁ e₂ η 0 +
        (1 + c.ε) * c.φ₂ (η 1) * c.closedLoopRHS e₁ e₂ η 1 ≤
      -c.lambdaStar * c.rNorm η ^ 2 + c.cEps * |c.deltaU e₁ e₂ η| * c.rNorm η := by
  rw [c.lyapunov_deriv_eq]
  have hQ := c.lambdaStar_mul_rNorm_sq_le η
  have h1 : -(c.dFun η * c.deltaU e₁ e₂ η) ≤ |c.dFun η| * |c.deltaU e₁ e₂ η| := by
    rw [← abs_mul]; exact neg_le_abs _
  have h2 := mul_le_mul_of_nonneg_right (c.abs_dFun_le η) (abs_nonneg (c.deltaU e₁ e₂ η))
  linarith

/-- Young's-inequality Lyapunov derivative bound:
`\dot V_1 \le -(\lambda_* / 2) r(\eta)^2 + (c_\varepsilon^2 / (2 \lambda_*)) \Delta_u^2`. -/
theorem lyapunov_deriv_le_young {A : ℝ} (c : PredatorPreyController A) (e₁ e₂ : ℝ)
    (η : EuclideanSpace ℝ (Fin 2)) :
    c.φ₁ (η 0) * c.closedLoopRHS e₁ e₂ η 0 +
        (1 + c.ε) * c.φ₂ (η 1) * c.closedLoopRHS e₁ e₂ η 1 ≤
      -(c.lambdaStar / 2) * c.rNorm η ^ 2 +
        c.cEps ^ 2 / (2 * c.lambdaStar) * c.deltaU e₁ e₂ η ^ 2 := by
  have hbase := c.lyapunov_deriv_le e₁ e₂ η
  have hlam : 0 < c.lambdaStar := c.lambdaStar_pos
  have hdiff : c.lambdaStar / 2 * c.rNorm η ^ 2 +
      c.cEps ^ 2 / (2 * c.lambdaStar) * c.deltaU e₁ e₂ η ^ 2 -
      c.cEps * |c.deltaU e₁ e₂ η| * c.rNorm η =
      (c.lambdaStar * c.rNorm η - c.cEps * |c.deltaU e₁ e₂ η|) ^ 2 / (2 * c.lambdaStar) := by
    have hlam_ne : c.lambdaStar ≠ 0 := hlam.ne'
    rw [← sq_abs (c.deltaU e₁ e₂ η)]; field_simp; ring
  have hnonneg : 0 ≤ (c.lambdaStar * c.rNorm η - c.cEps * |c.deltaU e₁ e₂ η|) ^ 2 /
      (2 * c.lambdaStar) := div_nonneg (sq_nonneg _) (mul_pos (by norm_num) hlam).le
  linarith

/-- Chain rule for `V_1 \circ \eta` along a `HasDerivWithinAt` solution of `closedLoopRHS`. -/
theorem hasDerivWithinAt_V₁_comp {A : ℝ} (c : PredatorPreyController A) {e₁ e₂ : ℝ}
    {η : ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set ℝ} {t : ℝ}
    (hη : HasDerivWithinAt η (c.closedLoopRHS e₁ e₂ (η t)) s t) :
    HasDerivWithinAt (fun τ ↦ c.V₁ (η τ))
      (-(c.phiVec (η t) ⬝ᵥ (c.QMatrix *ᵥ c.phiVec (η t))) -
        c.dFun (η t) * c.deltaU e₁ e₂ (η t)) s t := by
  have h0 : HasDerivWithinAt (fun τ ↦ η τ 0) (c.closedLoopRHS e₁ e₂ (η t) 0) s t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt t hη
  have h0n : HasDerivWithinAt (fun τ ↦ -(η τ 0)) (-c.closedLoopRHS e₁ e₂ (η t) 0) s t := h0.neg
  have h1 : HasDerivWithinAt (fun τ ↦ η τ 1) (c.closedLoopRHS e₁ e₂ (η t) 1) s t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt t hη
  have hd0 : HasDerivWithinAt (fun τ ↦ c.aParam * (Real.exp (-η τ 0) + η τ 0 - 1))
      (c.φ₁ (η t 0) * c.closedLoopRHS e₁ e₂ (η t) 0) s t := by
    convert ((h0n.exp.add h0).sub_const 1).const_mul c.aParam using 1
    rw [φ₁_def]; ring
  have hd1 : HasDerivWithinAt (fun τ ↦ (1 + c.ε) * c.bParam * (Real.exp (η τ 1) - η τ 1 - 1))
      ((1 + c.ε) * c.φ₂ (η t 1) * c.closedLoopRHS e₁ e₂ (η t) 1) s t := by
    convert ((h1.exp.sub h1).sub_const 1).const_mul ((1 + c.ε) * c.bParam) using 1
    rw [φ₂_def]; ring
  have hsum : (fun τ ↦ c.V₁ (η τ)) = fun τ ↦
      c.aParam * (Real.exp (-η τ 0) + η τ 0 - 1) +
        (1 + c.ε) * c.bParam * (Real.exp (η τ 1) - η τ 1 - 1) := funext fun τ ↦ c.V₁_def (η τ)
  rw [hsum, ← c.lyapunov_deriv_eq e₁ e₂ (η t)]
  exact hd0.add hd1

/-- Chain rule for `V_1 \circ \eta` along a `HasDerivAt` solution of `closedLoopRHS`. -/
theorem hasDerivAt_V₁_comp {A : ℝ} (c : PredatorPreyController A) {e₁ e₂ : ℝ}
    {η : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hη : HasDerivAt η (c.closedLoopRHS e₁ e₂ (η t)) t) :
    HasDerivAt (fun τ ↦ c.V₁ (η τ))
      (-(c.phiVec (η t) ⬝ᵥ (c.QMatrix *ᵥ c.phiVec (η t))) -
        c.dFun (η t) * c.deltaU e₁ e₂ (η t)) t := by
  rw [← hasDerivWithinAt_univ] at hη ⊢; exact c.hasDerivWithinAt_V₁_comp hη

/-- Combined chain rule and Young-inequality derivative bound for `V_1 \circ \eta` on `s`. -/
theorem hasDerivWithinAt_V₁_comp_le {A : ℝ} (c : PredatorPreyController A) {e₁ e₂ : ℝ}
    {η : ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set ℝ} {t : ℝ}
    (hη : HasDerivWithinAt η (c.closedLoopRHS e₁ e₂ (η t)) s t) :
    ∃ v : ℝ, HasDerivWithinAt (fun τ ↦ c.V₁ (η τ)) v s t ∧
      v ≤ -(c.lambdaStar / 2) * c.rNorm (η t) ^ 2 +
        c.cEps ^ 2 / (2 * c.lambdaStar) * c.deltaU e₁ e₂ (η t) ^ 2 :=
  ⟨_, c.hasDerivWithinAt_V₁_comp hη,
    (c.lyapunov_deriv_eq e₁ e₂ (η t)).symm ▸ c.lyapunov_deriv_le_young e₁ e₂ (η t)⟩

/-- Combined chain rule and Young-inequality derivative bound for `V_1 \circ \eta`. -/
theorem hasDerivAt_V₁_comp_le {A : ℝ} (c : PredatorPreyController A) {e₁ e₂ : ℝ}
    {η : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hη : HasDerivAt η (c.closedLoopRHS e₁ e₂ (η t)) t) :
    ∃ v : ℝ, HasDerivAt (fun τ ↦ c.V₁ (η τ)) v t ∧
      v ≤ -(c.lambdaStar / 2) * c.rNorm (η t) ^ 2 +
        c.cEps ^ 2 / (2 * c.lambdaStar) * c.deltaU e₁ e₂ (η t) ^ 2 :=
  ⟨_, c.hasDerivAt_V₁_comp hη,
    (c.lyapunov_deriv_eq e₁ e₂ (η t)).symm ▸ c.lyapunov_deriv_le_young e₁ e₂ (η t)⟩

end PredatorPreyController

end LyapunovAndODE

section PerturbationBound

private lemma abs_exp_sub_exp_le {x y M : ℝ} (hx : x ≤ M) (hy : y ≤ M) :
    |Real.exp x - Real.exp y| ≤ Real.exp M * |x - y| := by
  have hbound : ∀ z ∈ Set.Iic M, ‖deriv Real.exp z‖ ≤ Real.exp M := fun z hz ↦ by
    rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos z)]
    exact Real.exp_le_exp.mpr hz
  simpa only [Real.norm_eq_abs] using
    (convex_Iic M).norm_image_sub_le_of_norm_deriv_le (fun _ _ ↦ Real.differentiableAt_exp)
      hbound hy hx

private lemma abs_exp_neg_shift_sub_le {A : ℝ} {μ : AgeProfile A} (hA : 0 ≤ A)
    (hμ : ∀ s, 0 ≤ μ s) {zMin zMax ζ₁ ζ₂ a b : ℝ}
    (hζ₁ : ζ₁ ∈ Set.Icc zMin zMax) (hζ₂ : ζ₂ ∈ Set.Icc zMin zMax)
    (hab : a ≤ b) (hbA : b - a ≤ A) :
    |Real.exp (-∫ s in a..b, (ζ₁ + extendProfile hA μ s)) -
      Real.exp (-∫ s in a..b, (ζ₂ + extendProfile hA μ s))| ≤
      A * Real.exp (max 0 (-zMin) * A) * |ζ₁ - ζ₂| := by
  let M : ℝ := max 0 (-zMin)
  have hsplit (ζ : ℝ) : -∫ s in a..b, (ζ + extendProfile hA μ s) =
      -ζ * (b - a) + (-∫ s in a..b, extendProfile hA μ s) := by
    rw [intervalIntegral.integral_add intervalIntegrable_const
      (intervalIntegrable_extendProfile hA μ a b), intervalIntegral.integral_const,
      smul_eq_mul]; ring
  rw [hsplit ζ₁, hsplit ζ₂, Real.exp_add, Real.exp_add, ← sub_mul, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  have hμ_exp : Real.exp (-∫ s in a..b, extendProfile hA μ s) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (intervalIntegral.integral_nonneg hab fun s _ ↦
      nonneg_extendProfile hA hμ s))
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hle₁ : -ζ₁ * (b - a) ≤ M * A := by
    have := (neg_le_neg hζ₁.1).trans (le_max_right 0 (-zMin)); nlinarith [le_max_left 0 (-zMin)]
  have hle₂ : -ζ₂ * (b - a) ≤ M * A := by
    have := (neg_le_neg hζ₂.1).trans (le_max_right 0 (-zMin)); nlinarith [le_max_left 0 (-zMin)]
  have hexp := abs_exp_sub_exp_le hle₁ hle₂
  rw [show -ζ₁ * (b - a) - -ζ₂ * (b - a) = (b - a) * (ζ₂ - ζ₁) by ring, abs_mul,
    abs_of_nonneg hba, abs_sub_comm ζ₂ ζ₁] at hexp
  refine (mul_le_mul hexp hμ_exp (Real.exp_pos _).le
    (mul_nonneg (Real.exp_pos _).le (mul_nonneg hba (abs_nonneg _)))).trans ?_
  rw [mul_one, ← mul_assoc, mul_comm (Real.exp (M * A)) (b - a)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbA (Real.exp_pos _).le)
    (abs_nonneg _)

private lemma integral_weight_exp_neg_sub_le {A : ℝ} (hA : 0 ≤ A) {w : ℝ → ℝ}
    (hw_cont : Continuous w) {M_w : ℝ} (hw : ∀ a ∈ Set.Icc 0 A, |w a| ≤ M_w)
    (hw_nn : 0 ≤ M_w) {μ : AgeProfile A} (hμ : ∀ a, 0 ≤ μ a) {zMin zMax ζ₁ ζ₂ : ℝ}
    (hζ₁ : ζ₁ ∈ Set.Icc zMin zMax) (hζ₂ : ζ₂ ∈ Set.Icc zMin zMax) :
    |(∫ a in (0 : ℝ)..A, w a * Real.exp (-∫ s in (0 : ℝ)..a, (ζ₁ + extendProfile hA μ s))) -
      (∫ a in (0 : ℝ)..A, w a * Real.exp (-∫ s in (0 : ℝ)..a, (ζ₂ + extendProfile hA μ s)))| ≤
      A ^ 2 * M_w * Real.exp (max 0 (-zMin) * A) * |ζ₁ - ζ₂| := by
  have hint (ζ : ℝ) : IntervalIntegrable (fun a ↦ w a *
      Real.exp (-∫ s in (0 : ℝ)..a, (ζ + extendProfile hA μ s))) volume 0 A :=
    (hw_cont.mul (continuous_ageDist hA ζ μ)).intervalIntegrable 0 A
  rw [← intervalIntegral.integral_sub (hint ζ₁) (hint ζ₂), ← Real.norm_eq_abs]
  have hconst : ∀ a ∈ Set.uIoc (0 : ℝ) A,
      ‖w a * Real.exp (-∫ s in (0 : ℝ)..a, (ζ₁ + extendProfile hA μ s)) -
        w a * Real.exp (-∫ s in (0 : ℝ)..a, (ζ₂ + extendProfile hA μ s))‖ ≤
        A * M_w * Real.exp (max 0 (-zMin) * A) * |ζ₁ - ζ₂| := fun a ha ↦ by
    rw [Set.uIoc_of_le hA] at ha; rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
    exact (mul_le_mul (hw a ⟨ha.1.le, ha.2⟩) (abs_exp_neg_shift_sub_le hA hμ hζ₁ hζ₂ ha.1.le
      (by linarith [ha.2])) (abs_nonneg _) hw_nn).trans_eq (by ring)
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hconst
  rw [sub_zero, abs_of_nonneg hA] at hnorm; linarith

private lemma gammaOp_lipschitz_on_Icc {A : ℝ} (hA : 0 ≤ A) {g μ : AgeProfile A}
    (hμ : ∀ a, 0 ≤ μ a) {zMin zMax : ℝ} :
    ∃ L ≥ 0, ∀ ζ₁ ∈ Set.Icc zMin zMax, ∀ ζ₂ ∈ Set.Icc zMin zMax,
      |gammaOp A hA g ζ₁ μ - gammaOp A hA g ζ₂ μ| ≤ L * |ζ₁ - ζ₂| :=
  ⟨A ^ 2 * ‖g‖ * Real.exp (max 0 (-zMin) * A), by positivity, fun ζ₁ hζ₁ ζ₂ hζ₂ ↦ by
    rw [gammaOp_def, gammaOp_def]
    exact integral_weight_exp_neg_sub_le hA (continuous_extendProfile hA g)
      (fun a _ ↦ abs_extendProfile_le_norm hA g a) (norm_nonneg g) hμ hζ₁ hζ₂⟩

private lemma kappaOp_lipschitz_on_Icc {A : ℝ} (hA : 0 ≤ A) {k μ : AgeProfile A}
    (hμ : ∀ a, 0 ≤ μ a) {zMin zMax : ℝ} :
    ∃ L ≥ 0, ∀ ζ₁ ∈ Set.Icc zMin zMax, ∀ ζ₂ ∈ Set.Icc zMin zMax,
      |kappaOp A hA k μ ζ₁ - kappaOp A hA k μ ζ₂| ≤ L * |ζ₁ - ζ₂| :=
  ⟨A ^ 2 * (A * ‖k‖) * Real.exp (max 0 (-zMin) * A), by positivity, fun ζ₁ hζ₁ ζ₂ hζ₂ ↦ by
    rw [kappaOp_def, kappaOp_def]
    exact integral_weight_exp_neg_sub_le hA (continuous_id.mul (continuous_extendProfile hA k))
      (fun a ha ↦ by
        change |a * extendProfile hA k a| ≤ A * ‖k‖; rw [abs_mul, abs_of_nonneg ha.1]
        exact mul_le_mul ha.2 (abs_extendProfile_le_norm hA k a) (abs_nonneg _) hA)
      (mul_nonneg hA (norm_nonneg k)) hμ hζ₁ hζ₂⟩

private lemma continuous_piIntegrand {A : ℝ} (hA : 0 ≤ A) (k μ : AgeProfile A) (ζ a : ℝ) :
    Continuous fun s ↦ extendProfile hA k s *
      Real.exp (∫ l in s..a, (ζ + extendProfile hA μ l)) := by
  have hint (u v : ℝ) : IntervalIntegrable (fun l ↦ ζ + extendProfile hA μ l) volume u v :=
    intervalIntegrable_const.add (intervalIntegrable_extendProfile hA μ u v)
  have hrew : (fun s ↦ extendProfile hA k s *
      Real.exp (∫ l in s..a, (ζ + extendProfile hA μ l))) = fun s ↦ extendProfile hA k s *
        Real.exp ((∫ l in (0 : ℝ)..a, (ζ + extendProfile hA μ l)) -
          (∫ l in (0 : ℝ)..s, (ζ + extendProfile hA μ l))) := by
    ext s; have hadj := intervalIntegral.integral_add_adjacent_intervals (hint 0 s) (hint s a)
    rw [show ∫ l in s..a, (ζ + extendProfile hA μ l) =
      (∫ l in (0 : ℝ)..a, (ζ + extendProfile hA μ l)) -
        (∫ l in (0 : ℝ)..s, (ζ + extendProfile hA μ l)) by linarith]
  rw [hrew]; exact (continuous_extendProfile hA k).mul
    (continuous_const.sub (intervalIntegral.continuous_primitive hint 0)).rexp

private lemma piOp_lipschitz_on_Icc {A : ℝ} (hA : 0 ≤ A) {k μ : AgeProfile A}
    (hμ : ∀ a, 0 ≤ μ a) {zMin zMax : ℝ} :
    ∃ L ≥ 0, ∀ ζ₁ ∈ Set.Icc zMin zMax, ∀ ζ₂ ∈ Set.Icc zMin zMax,
      ‖piOp A hA k μ ζ₁ - piOp A hA k μ ζ₂‖ ≤ L * |ζ₁ - ζ₂| := by
  refine ⟨A ^ 2 * ‖k‖ * Real.exp (max 0 (-zMin) * A), by positivity, fun ζ₁ hζ₁ ζ₂ hζ₂ ↦ ?_⟩
  refine BoundedContinuousFunction.norm_le (by positivity) |>.mpr fun a ↦ ?_
  change |piOp A hA k μ ζ₁ a - piOp A hA k μ ζ₂ a| ≤ _
  rw [piOp_apply, piOp_apply, piOpFun_def, piOpFun_def, ← intervalIntegral.integral_sub
    ((continuous_piIntegrand hA k μ ζ₁ a.1).intervalIntegrable _ _)
    ((continuous_piIntegrand hA k μ ζ₂ a.1).intervalIntegrable _ _), ← Real.norm_eq_abs]
  have hconst : ∀ s ∈ Set.uIoc a.1 A,
      ‖extendProfile hA k s * Real.exp (∫ l in s..a.1, (ζ₁ + extendProfile hA μ l)) -
        extendProfile hA k s * Real.exp (∫ l in s..a.1, (ζ₂ + extendProfile hA μ l))‖ ≤
        A * ‖k‖ * Real.exp (max 0 (-zMin) * A) * |ζ₁ - ζ₂| := fun s hs ↦ by
    rw [Set.uIoc_of_le a.2.2] at hs; rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
    simp_rw [intervalIntegral.integral_symm a.1 s]
    exact (mul_le_mul (abs_extendProfile_le_norm hA k s)
      (abs_exp_neg_shift_sub_le hA hμ hζ₁ hζ₂ hs.1.le (by linarith [a.2.1, hs.2]))
      (abs_nonneg _) (norm_nonneg k)).trans_eq (by ring)
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hconst
  rw [abs_of_nonneg (sub_nonneg.mpr a.2.2)] at hnorm
  exact hnorm.trans (by
    rw [show A ^ 2 * ‖k‖ * Real.exp (max 0 (-zMin) * A) * |ζ₁ - ζ₂| =
        A * ‖k‖ * Real.exp (max 0 (-zMin) * A) * |ζ₁ - ζ₂| * A by ring]
    exact mul_le_mul_of_nonneg_left (by linarith [a.2.1]) (by positivity))

private lemma inner_piOp_lipschitz_on_Icc {A : ℝ} (hA : 0 ≤ A) {k μ : AgeProfile A}
    (hμ : ∀ a, 0 ≤ μ a) {n : ℝ → ℝ} (hn_cont : Continuous n)
    (hn_bound : ∀ a ∈ Set.Icc 0 A, |n a| ≤ 1) {zMin zMax : ℝ} :
    ∃ L ≥ 0, ∀ ζ₁ ∈ Set.Icc zMin zMax, ∀ ζ₂ ∈ Set.Icc zMin zMax,
      |(∫ a in (0 : ℝ)..A, extendProfile hA (piOp A hA k μ ζ₁) a * n a) -
        (∫ a in (0 : ℝ)..A, extendProfile hA (piOp A hA k μ ζ₂) a * n a)| ≤
        L * |ζ₁ - ζ₂| := by
  obtain ⟨Lπ, hLπ_nn, hLπ⟩ := piOp_lipschitz_on_Icc hA hμ (k := k) (zMin := zMin) (zMax := zMax)
  refine ⟨A * Lπ, mul_nonneg hA hLπ_nn, fun ζ₁ hζ₁ ζ₂ hζ₂ ↦ ?_⟩
  have hint (ζ : ℝ) : IntervalIntegrable
      (fun a ↦ extendProfile hA (piOp A hA k μ ζ) a * n a) volume 0 A :=
    ((continuous_extendProfile hA (piOp A hA k μ ζ)).mul hn_cont).intervalIntegrable 0 A
  rw [← intervalIntegral.integral_sub (hint ζ₁) (hint ζ₂), ← Real.norm_eq_abs]
  have hconst : ∀ a ∈ Set.uIoc (0 : ℝ) A,
      ‖extendProfile hA (piOp A hA k μ ζ₁) a * n a -
        extendProfile hA (piOp A hA k μ ζ₂) a * n a‖ ≤ Lπ * |ζ₁ - ζ₂| := fun a ha ↦ by
    rw [Set.uIoc_of_le hA] at ha; have haIcc : a ∈ Set.Icc 0 A := ⟨ha.1.le, ha.2⟩
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul, extendProfile_apply_mem hA _ haIcc,
      extendProfile_apply_mem hA _ haIcc]
    exact (mul_le_mul (((piOp A hA k μ ζ₁ - piOp A hA k μ ζ₂).norm_coe_le_norm ⟨a, haIcc⟩).trans
      (hLπ ζ₁ hζ₁ ζ₂ hζ₂)) (hn_bound a haIcc) (abs_nonneg _)
      (mul_nonneg hLπ_nn (abs_nonneg _))).trans_eq (mul_one _)
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hconst
  rw [sub_zero, abs_of_nonneg hA] at hnorm; linarith

private lemma continuousOn_Icc_of_lipschitz {f : ℝ → ℝ} {a b L : ℝ}
    (hf : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f x - f y| ≤ L * |x - y|) :
    ContinuousOn f (Set.Icc a b) := by
  rw [Metric.continuousOn_iff]; intro x hx ε hε
  refine ⟨ε / (|L| + 1), div_pos hε (by positivity), fun y hy hxy ↦ ?_⟩
  rw [Real.dist_eq] at hxy ⊢
  have h2 := (hf y hy x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self L) (abs_nonneg _))
  have h3 := h2.trans (mul_le_mul_of_nonneg_left hxy.le (abs_nonneg L))
  have h4 : |L| * (ε / (|L| + 1)) < (|L| + 1) * (ε / (|L| + 1)) :=
    mul_lt_mul_of_pos_right (lt_add_one |L|) (div_pos hε (by positivity))
  linarith [mul_div_cancel₀ ε (show |L| + 1 ≠ 0 by positivity)]

private lemma prod_lipschitz_on_Icc {f g : ℝ → ℝ} {a b Lf Lg : ℝ} (hab : a ≤ b)
    (hLf : 0 ≤ Lf) (hLg : 0 ≤ Lg)
    (hf : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f x - f y| ≤ Lf * |x - y|)
    (hg : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |g x - g y| ≤ Lg * |x - y|) :
    ∃ L ≥ 0, ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f x * g x - f y * g y| ≤ L * |x - y| := by
  let Bf := |f a| + Lf * (b - a); let Bg := |g a| + Lg * (b - a)
  have hBf0 : 0 ≤ Bf := add_nonneg (abs_nonneg _) (mul_nonneg hLf (sub_nonneg.mpr hab))
  have hBg0 : 0 ≤ Bg := add_nonneg (abs_nonneg _) (mul_nonneg hLg (sub_nonneg.mpr hab))
  have hBf : ∀ x ∈ Set.Icc a b, |f x| ≤ Bf := fun x hx ↦ by
    have h1 := hf x hx a ⟨le_rfl, hab⟩; rw [abs_of_nonneg (sub_nonneg.mpr hx.1)] at h1
    dsimp [Bf]
    nlinarith [show |f x| ≤ |f x - f a| + |f a| by simpa using abs_add_le (f x - f a) (f a), hx.2]
  have hBg : ∀ x ∈ Set.Icc a b, |g x| ≤ Bg := fun x hx ↦ by
    have h1 := hg x hx a ⟨le_rfl, hab⟩; rw [abs_of_nonneg (sub_nonneg.mpr hx.1)] at h1
    dsimp [Bg]
    nlinarith [show |g x| ≤ |g x - g a| + |g a| by simpa using abs_add_le (g x - g a) (g a), hx.2]
  refine ⟨Lf * Bg + Bf * Lg, add_nonneg (mul_nonneg hLf hBg0) (mul_nonneg hBf0 hLg),
    fun x hx y hy ↦ ?_⟩
  rw [show f x * g x - f y * g y = (f x - f y) * g y + f x * (g x - g y) by ring]
  refine (show |(f x - f y) * g y + f x * (g x - g y)| ≤ |f x - f y| * |g y| + |f x| * |g x - g y|
    by simpa only [abs_mul] using abs_add_le ((f x - f y) * g y) (f x * (g x - g y))).trans ?_
  exact (add_le_add
    (mul_le_mul (hf x hx y hy) (hBg y hy) (abs_nonneg _) (mul_nonneg hLf (abs_nonneg _)))
    (mul_le_mul (hBf x hx) (hg x hx y hy) (abs_nonneg _)
      (le_trans (abs_nonneg _) (hBf x hx)))).trans_eq (by ring)

private lemma ratio_lipschitz_of_Icc {n d : ℝ → ℝ} {ζ₀ δ Ln Ld : ℝ} (hδ : 0 < δ)
    (hLn : 0 ≤ Ln) (hLd : 0 ≤ Ld)
    (hn : ∀ ζ ∈ Set.Icc (ζ₀ - δ) (ζ₀ + δ), |n ζ - n ζ₀| ≤ Ln * |ζ - ζ₀|)
    (hd : ∀ ζ₁ ∈ Set.Icc (ζ₀ - δ) (ζ₀ + δ), ∀ ζ₂ ∈ Set.Icc (ζ₀ - δ) (ζ₀ + δ),
      |d ζ₁ - d ζ₂| ≤ Ld * |ζ₁ - ζ₂|)
    (hd_pos : ∀ ζ ∈ Set.Icc (ζ₀ - δ) (ζ₀ + δ), 0 < d ζ) :
    ∃ L ≥ 0, ∀ e : ℝ, |e| ≤ δ → |n (ζ₀ - e) / d (ζ₀ - e) - n ζ₀ / d ζ₀| ≤ L * |e| := by
  have hζ₀ : ζ₀ ∈ Set.Icc (ζ₀ - δ) (ζ₀ + δ) := ⟨by linarith, by linarith⟩
  obtain ⟨zInf, hzInf, hz_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨ζ₀, hζ₀⟩ (continuousOn_Icc_of_lipschitz hd)
  have hd₀ : 0 < d ζ₀ := hd_pos ζ₀ hζ₀
  have hdInf : 0 < d zInf := hd_pos zInf hzInf
  refine ⟨(Ln * d ζ₀ + |n ζ₀| * Ld) / (d zInf * d ζ₀),
    div_nonneg (add_nonneg (mul_nonneg hLn hd₀.le) (mul_nonneg (abs_nonneg _) hLd))
      (mul_pos hdInf hd₀).le, fun e he ↦ ?_⟩
  have hζ : ζ₀ - e ∈ Set.Icc (ζ₀ - δ) (ζ₀ + δ) :=
    ⟨by linarith [(abs_le.mp he).2], by linarith [(abs_le.mp he).1]⟩
  have hd₂ : d zInf ≤ d (ζ₀ - e) := hz_min hζ
  have hd₂_pos : 0 < d (ζ₀ - e) := lt_of_lt_of_le hdInf hd₂
  have hsub : |ζ₀ - e - ζ₀| = |e| := by rw [sub_sub_cancel_left, abs_neg]
  have hnd : |n (ζ₀ - e) - n ζ₀| ≤ Ln * |e| := hsub ▸ hn (ζ₀ - e) hζ
  have hdd : |d (ζ₀ - e) - d ζ₀| ≤ Ld * |e| := hsub ▸ hd (ζ₀ - e) hζ ζ₀ hζ₀
  rw [show n (ζ₀ - e) / d (ζ₀ - e) - n ζ₀ / d ζ₀ =
      ((n (ζ₀ - e) - n ζ₀) * d ζ₀ - n ζ₀ * (d (ζ₀ - e) - d ζ₀)) / (d (ζ₀ - e) * d ζ₀) by
      field_simp [hd₂_pos.ne', hd₀.ne']; ring,
    abs_div, abs_of_pos (mul_pos hd₂_pos hd₀)]
  have hnum : |(n (ζ₀ - e) - n ζ₀) * d ζ₀ - n ζ₀ * (d (ζ₀ - e) - d ζ₀)| ≤
      (Ln * d ζ₀ + |n ζ₀| * Ld) * |e| := by
    refine (show |(n (ζ₀ - e) - n ζ₀) * d ζ₀ - n ζ₀ * (d (ζ₀ - e) - d ζ₀)| ≤
      |n (ζ₀ - e) - n ζ₀| * d ζ₀ + |n ζ₀| * |d (ζ₀ - e) - d ζ₀| by
        simpa only [abs_mul, abs_of_pos hd₀] using
          abs_sub ((n (ζ₀ - e) - n ζ₀) * d ζ₀) (n ζ₀ * (d (ζ₀ - e) - d ζ₀))).trans ?_
    exact (add_le_add (mul_le_mul_of_nonneg_right hnd hd₀.le)
      (mul_le_mul_of_nonneg_left hdd (abs_nonneg _))).trans_eq (by ring)
  exact (div_le_div₀ (mul_nonneg (add_nonneg (mul_nonneg hLn hd₀.le)
    (mul_nonneg (abs_nonneg _) hLd)) (abs_nonneg e)) hnum (mul_pos hdInf hd₀)
    (mul_le_mul_of_nonneg_right hd₂ hd₀.le)).trans_eq (by ring)

namespace PredatorPreyController

private lemma aHat_lipschitz_on_Icc {A : ℝ} (c : PredatorPreyController A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ La ≥ 0, ∀ e₁ : ℝ, |e₁| ≤ δ → |c.aHat e₁ - c.aParam| ≤ La * |e₁| := by
  have hA := c.model.agePos.le
  obtain ⟨Lγ, hLγ_nn, hLγ⟩ := gammaOp_lipschitz_on_Icc hA c.model.μ₁_nonneg (g := c.model.g₂)
    (zMin := c.model.ζ₁ - δ) (zMax := c.model.ζ₁ + δ)
  obtain ⟨L, hL, h⟩ := ratio_lipschitz_of_Icc (ζ₀ := c.model.ζ₁) (n := fun _ ↦ (1 : ℝ))
    (d := fun ζ ↦ c.x₁StarZero * gammaOp A hA c.model.g₂ ζ c.model.μ₁)
    hδ le_rfl (mul_nonneg c.x₁StarZero_pos.le hLγ_nn) (fun _ _ ↦ by simp) (fun ζ₁ h₁ ζ₂ h₂ ↦ by
      rw [← mul_sub, abs_mul, abs_of_pos c.x₁StarZero_pos, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hLγ ζ₁ h₁ ζ₂ h₂) c.x₁StarZero_pos.le)
    (fun ζ _ ↦ mul_pos c.x₁StarZero_pos (gammaOp_pos hA c.model.g₂_nonneg c.model.g₂_int_pos ζ))
  refine ⟨L, hL, fun e₁ he₁ ↦ ?_⟩
  simpa only [one_div, c.aHat_eq_inv, c.aParam_def, γHat₂, ζHat₁, model_γ₂_eq] using h e₁ he₁

private lemma m₁Hat_lipschitz_on_Icc {A : ℝ} (c : PredatorPreyController A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Lm₁ ≥ 0, ∀ e₁ : ℝ, |e₁| ≤ δ → |c.m₁Hat e₁ - c.m₁Const| ≤ Lm₁ * |e₁| := by
  have hA := c.model.agePos.le
  obtain ⟨LK₁, hLK₁_nn, hLK₁⟩ := kappaOp_lipschitz_on_Icc hA c.model.μ₁_nonneg (k := c.model.k₁)
    (zMin := c.model.ζ₁ - δ) (zMax := c.model.ζ₁ + δ)
  obtain ⟨Lγ₂, hLγ₂_nn, hLγ₂⟩ := gammaOp_lipschitz_on_Icc hA c.model.μ₁_nonneg (g := c.model.g₂)
    (zMin := c.model.ζ₁ - δ) (zMax := c.model.ζ₁ + δ)
  have hn₁_cont : Continuous c.model.n₁ := by
    rw [show c.model.n₁ = _ from funext (model_n₁_eq c.model)]; exact continuous_ageDist _ _ _
  obtain ⟨LP₁, hLP₁_nn, hLP₁⟩ := inner_piOp_lipschitz_on_Icc hA c.model.μ₁_nonneg
    (k := c.model.k₁) (n := c.model.n₁) hn₁_cont (fun a ha ↦ by
      rw [model_n₁_eq]; exact abs_ageDist_le_one hA _ c.model.μ₁_nonneg c.model.ζ₁_pos.le ha.1)
    (zMin := c.model.ζ₁ - δ) (zMax := c.model.ζ₁ + δ)
  obtain ⟨Ld, hLd_nn, hLd⟩ := prod_lipschitz_on_Icc (by linarith : c.model.ζ₁ - δ ≤ c.model.ζ₁ + δ)
    (mul_nonneg c.x₁StarZero_pos.le hLγ₂_nn) hLP₁_nn (fun ζ₁ h₁ ζ₂ h₂ ↦ by
      rw [← mul_sub, abs_mul, abs_of_pos c.x₁StarZero_pos, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hLγ₂ ζ₁ h₁ ζ₂ h₂) c.x₁StarZero_pos.le) hLP₁
  obtain ⟨L, hL, h⟩ := ratio_lipschitz_of_Icc (ζ₀ := c.model.ζ₁)
    (n := fun ζ ↦ kappaOp A hA c.model.k₁ c.model.μ₁ ζ)
    (d := fun ζ ↦ (c.x₁StarZero * gammaOp A hA c.model.g₂ ζ c.model.μ₁) *
      ∫ a in (0 : ℝ)..A, extendProfile hA (piOp A hA c.model.k₁ c.model.μ₁ ζ) a * c.model.n₁ a)
    hδ hLK₁_nn hLd_nn (fun ζ hζ ↦ hLK₁ ζ hζ c.model.ζ₁ ⟨by linarith, by linarith⟩) hLd
    (fun ζ _ ↦ mul_pos (mul_pos c.x₁StarZero_pos
      (gammaOp_pos hA c.model.g₂_nonneg c.model.g₂_int_pos ζ))
      (inner_piOp_ageDist_pos hA c.model.k₁_nonneg c.model.k₁_int_pos ζ c.model.ζ₁))
  refine ⟨L, hL, fun e₁ he₁ ↦ ?_⟩
  have hLHS : c.m₁Hat e₁ = kappaOp A hA c.model.k₁ c.model.μ₁ (c.ζHat₁ e₁) /
      ((c.x₁StarZero * gammaOp A hA c.model.g₂ (c.ζHat₁ e₁) c.model.μ₁) *
        ∫ a in (0 : ℝ)..A, extendProfile hA
          (piOp A hA c.model.k₁ c.model.μ₁ (c.ζHat₁ e₁)) a * c.model.n₁ a) := by
    dsimp [m₁Hat]; rw [c.κ₁_add_K₁, c.γ₂_add_Γ₂, c.inner_π₀₁_n₁_add_P₁]; rfl
  rw [hLHS]; simpa only [m₁Const, ζHat₁, model_κ₁_eq, model_γ₂_eq, model_π₀₁_eq] using h e₁ he₁

private lemma m₂Hat_lipschitz_on_Icc {A : ℝ} (c : PredatorPreyController A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Lm₂ ≥ 0, ∀ e₂ : ℝ, |e₂| ≤ δ → |c.m₂Hat e₂ - c.m₂Const| ≤ Lm₂ * |e₂| := by
  have hA := c.model.agePos.le
  obtain ⟨Lγ₁, hLγ₁_nn, hLγ₁⟩ := gammaOp_lipschitz_on_Icc hA c.model.μ₂_nonneg (g := c.model.g₁)
    (zMin := c.model.ζ₂ - δ) (zMax := c.model.ζ₂ + δ)
  obtain ⟨LK₂, hLK₂_nn, hLK₂⟩ := kappaOp_lipschitz_on_Icc hA c.model.μ₂_nonneg (k := c.model.k₂)
    (zMin := c.model.ζ₂ - δ) (zMax := c.model.ζ₂ + δ)
  have hn₂_cont : Continuous c.model.n₂ := by
    rw [show c.model.n₂ = _ from funext (model_n₂_eq c.model)]; exact continuous_ageDist _ _ _
  obtain ⟨LP₂, hLP₂_nn, hLP₂⟩ := inner_piOp_lipschitz_on_Icc hA c.model.μ₂_nonneg
    (k := c.model.k₂) (n := c.model.n₂) hn₂_cont (fun a ha ↦ by
      rw [model_n₂_eq]; exact abs_ageDist_le_one hA _ c.model.μ₂_nonneg c.model.ζ₂_pos.le ha.1)
    (zMin := c.model.ζ₂ - δ) (zMax := c.model.ζ₂ + δ)
  obtain ⟨Ln, hLn_nn, hLn⟩ := prod_lipschitz_on_Icc (by linarith : c.model.ζ₂ - δ ≤ c.model.ζ₂ + δ)
    (mul_nonneg hLγ₁_nn c.x₂StarZero_pos.le) hLP₂_nn (fun ζ₁ h₁ ζ₂ h₂ ↦ by
      rw [← sub_mul, abs_mul, abs_of_pos c.x₂StarZero_pos, mul_right_comm]
      exact mul_le_mul_of_nonneg_right (hLγ₁ ζ₁ h₁ ζ₂ h₂) c.x₂StarZero_pos.le) hLP₂
  obtain ⟨L, hL, h⟩ := ratio_lipschitz_of_Icc (ζ₀ := c.model.ζ₂)
    (n := fun ζ ↦ (gammaOp A hA c.model.g₁ ζ c.model.μ₂ * c.x₂StarZero) *
      ∫ a in (0 : ℝ)..A, extendProfile hA (piOp A hA c.model.k₂ c.model.μ₂ ζ) a * c.model.n₂ a)
    (d := fun ζ ↦ kappaOp A hA c.model.k₂ c.model.μ₂ ζ) hδ hLn_nn hLK₂_nn
    (fun ζ hζ ↦ hLn ζ hζ c.model.ζ₂ ⟨by linarith, by linarith⟩) hLK₂
    (fun ζ _ ↦ kappaOp_pos hA c.model.k₂_nonneg c.model.k₂_int_pos ζ)
  refine ⟨L, hL, fun e₂ he₂ ↦ ?_⟩
  have hLHS : c.m₂Hat e₂ =
      ((gammaOp A hA c.model.g₁ (c.ζHat₂ e₂) c.model.μ₂ * c.x₂StarZero) *
        ∫ a in (0 : ℝ)..A, extendProfile hA
          (piOp A hA c.model.k₂ c.model.μ₂ (c.ζHat₂ e₂)) a * c.model.n₂ a) /
        kappaOp A hA c.model.k₂ c.model.μ₂ (c.ζHat₂ e₂) := by
    dsimp [m₂Hat]; rw [c.γ₁_add_Γ₁, c.κ₂_add_K₂, c.inner_π₀₂_n₂_add_P₂]; rfl
  rw [hLHS]; simpa only [m₂Const, ζHat₂, model_γ₁_eq, model_κ₂_eq, model_π₀₂_eq] using h e₂ he₂

private lemma exp_neg_le_of_rNorm_le {A : ℝ} (c : PredatorPreyController A) {R : ℝ}
    {η : EuclideanSpace ℝ (Fin 2)} (hη : c.rNorm η ≤ R) :
    Real.exp (-η 0) ≤ 1 + R / c.aParam := by
  have hr2 : c.rNorm η ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (c.rNorm_nonneg η) hη 2
  have hsq : c.φ₁ (η 0) ^ 2 ≤ R ^ 2 := by rw [c.rNorm_sq] at hr2; linarith [sq_nonneg (c.φ₂ (η 1))]
  have hlow := (abs_le_of_sq_le_sq' hsq (le_trans (c.rNorm_nonneg η) hη)).1; rw [c.φ₁_def] at hlow
  refine le_of_mul_le_mul_left ?_ c.aParam_pos
  rw [mul_add, mul_one, mul_div_cancel₀ _ c.aParam_pos.ne']; linarith

private lemma exp_pos_le_of_rNorm_le {A : ℝ} (c : PredatorPreyController A) {R : ℝ}
    {η : EuclideanSpace ℝ (Fin 2)} (hη : c.rNorm η ≤ R) :
    Real.exp (η 1) ≤ 1 + R / c.bParam := by
  have hr2 : c.rNorm η ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (c.rNorm_nonneg η) hη 2
  have hsq : c.φ₂ (η 1) ^ 2 ≤ R ^ 2 := by rw [c.rNorm_sq] at hr2; linarith [sq_nonneg (c.φ₁ (η 0))]
  have hhi := (abs_le_of_sq_le_sq' hsq (le_trans (c.rNorm_nonneg η) hη)).2; rw [c.φ₂_def] at hhi
  refine le_of_mul_le_mul_left ?_ c.bParam_pos
  rw [mul_add, mul_one, mul_div_cancel₀ _ c.bParam_pos.ne']; linarith

/-- On every compact sublevel `r(\eta) \le R` with `R \in (0, \min\{a, b\})` and every error bound
`|e_1| + |e_2| \le \delta`, the controller perturbation satisfies
`|\Delta_u(\eta, e_1, e_2)| \le C_R (|e_1| + |e_2|)` for some `C_R > 0`. -/
theorem deltaU_bound {A : ℝ} (c : PredatorPreyController A) {δ R : ℝ}
    (hδ : 0 < δ) (hR : R ∈ Set.Ioo 0 (min c.aParam c.bParam)) :
    ∃ C > 0, ∀ η : EuclideanSpace ℝ (Fin 2), c.rNorm η ≤ R →
      ∀ e₁ e₂ : ℝ, |e₁| + |e₂| ≤ δ → |c.deltaU e₁ e₂ η| ≤ C * (|e₁| + |e₂|) := by
  obtain ⟨La, hLa_nn, ha_lip⟩ := aHat_lipschitz_on_Icc c hδ
  obtain ⟨Lm₁, hLm₁_nn, hm₁_lip⟩ := m₁Hat_lipschitz_on_Icc c hδ
  obtain ⟨Lm₂, hLm₂_nn, hm₂_lip⟩ := m₂Hat_lipschitz_on_Icc c hδ
  let E₁ := 1 + R / c.aParam; let E₂ := 1 + R / c.bParam
  let Lgain := (1 + c.ε) + max (c.ε * La + Lm₁ * E₁) ((1 + c.ε) * Lm₂ * E₂)
  let CR := max 1 La + c.β * Lgain
  have hE₁_nn : 0 ≤ E₁ := add_nonneg zero_le_one (div_nonneg hR.1.le c.aParam_pos.le)
  have hLgain_pos : 0 < Lgain := by
    have h2 : 0 ≤ max (c.ε * La + Lm₁ * E₁) ((1 + c.ε) * Lm₂ * E₂) :=
      le_max_of_le_left (add_nonneg (mul_nonneg c.ε_pos.le hLa_nn) (mul_nonneg hLm₁_nn hE₁_nn))
    dsimp [Lgain]; linarith [c.one_add_ε_pos]
  have hCR_pos : 0 < CR := by
    dsimp [CR]; linarith [le_max_left 1 La, mul_nonneg c.β_pos.le hLgain_pos.le]
  refine ⟨CR, hCR_pos, fun η hη e₁ e₂ he ↦ ?_⟩
  have ha := ha_lip e₁ (le_trans (le_add_of_nonneg_right (abs_nonneg e₂)) he)
  have hm₁ := hm₁_lip e₁ (le_trans (le_add_of_nonneg_right (abs_nonneg e₂)) he)
  have hm₂ := hm₂_lip e₂ (le_trans (le_add_of_nonneg_left (abs_nonneg e₁)) he)
  have hexp₁ : Real.exp (-η 0) ≤ E₁ := exp_neg_le_of_rNorm_le c hη
  have hexp₂ : Real.exp (η 1) ≤ E₂ := exp_pos_le_of_rNorm_le c hη
  have hS_bound : |c.SApprox e₁ e₂ η - c.SExact η| ≤ Lgain * (|e₁| + |e₂|) := by
    rw [c.SApprox_sub_SExact e₁ e₂ η]
    have h1 : |(1 + c.ε) * (e₁ - e₂)| ≤ (1 + c.ε) * (|e₁| + |e₂|) := by
      rw [abs_mul, abs_of_pos c.one_add_ε_pos]
      exact mul_le_mul_of_nonneg_left (abs_sub e₁ e₂) c.one_add_ε_pos.le
    have h2 : |c.ε * (c.aHat e₁ - c.aParam)| ≤ c.ε * La * |e₁| := by
      rw [abs_mul, abs_of_pos c.ε_pos, mul_assoc]; exact mul_le_mul_of_nonneg_left ha c.ε_pos.le
    have h3 : |(c.m₁Hat e₁ - c.m₁Const) * Real.exp (-η 0)| ≤ Lm₁ * E₁ * |e₁| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_right_comm]
      exact mul_le_mul hm₁ hexp₁ (Real.exp_pos _).le (mul_nonneg hLm₁_nn (abs_nonneg _))
    have h4 : |(1 + c.ε) * (c.m₂Hat e₂ - c.m₂Const) * Real.exp (η 1)| ≤
        (1 + c.ε) * Lm₂ * E₂ * |e₂| := by
      rw [abs_mul, abs_mul, abs_of_pos c.one_add_ε_pos, abs_of_pos (Real.exp_pos _),
        show (1 + c.ε) * Lm₂ * E₂ * |e₂| = (1 + c.ε) * (Lm₂ * |e₂|) * E₂ by ring]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hm₂ c.one_add_ε_pos.le) hexp₂
        (Real.exp_pos _).le (mul_nonneg c.one_add_ε_pos.le (mul_nonneg hLm₂_nn (abs_nonneg _)))
    have htri := abs_add_le ((1 + c.ε) * (e₁ - e₂) - c.ε * (c.aHat e₁ - c.aParam) -
        (c.m₁Hat e₁ - c.m₁Const) * Real.exp (-η 0))
      ((1 + c.ε) * (c.m₂Hat e₂ - c.m₂Const) * Real.exp (η 1))
    have htri2 := abs_sub ((1 + c.ε) * (e₁ - e₂) - c.ε * (c.aHat e₁ - c.aParam))
      ((c.m₁Hat e₁ - c.m₁Const) * Real.exp (-η 0))
    have htri3 := abs_sub ((1 + c.ε) * (e₁ - e₂)) (c.ε * (c.aHat e₁ - c.aParam))
    have hm_bound : (c.ε * La + Lm₁ * E₁) * |e₁| + ((1 + c.ε) * Lm₂ * E₂) * |e₂| ≤
        max (c.ε * La + Lm₁ * E₁) ((1 + c.ε) * Lm₂ * E₂) * (|e₁| + |e₂|) := by
      nlinarith [le_max_left (c.ε * La + Lm₁ * E₁) ((1 + c.ε) * Lm₂ * E₂),
        le_max_right (c.ε * La + Lm₁ * E₁) ((1 + c.ε) * Lm₂ * E₂), abs_nonneg e₁, abs_nonneg e₂]
    dsimp [Lgain]; linarith
  rw [c.deltaU_eq e₁ e₂ η]
  have htri_u := abs_add_le (-e₂ - (c.aHat e₁ - c.aParam)) (c.β * (c.SApprox e₁ e₂ η - c.SExact η))
  have htri_u2 := abs_sub (-e₂) (c.aHat e₁ - c.aParam)
  rw [abs_neg] at htri_u2; rw [abs_mul, abs_of_pos c.β_pos] at htri_u
  have hfirst : |e₂| + La * |e₁| ≤ max 1 La * (|e₁| + |e₂|) := by
    nlinarith [le_max_left 1 La, le_max_right 1 La, abs_nonneg e₁, abs_nonneg e₂]
  have hβS : c.β * |c.SApprox e₁ e₂ η - c.SExact η| ≤ c.β * Lgain * (|e₁| + |e₂|) :=
    (mul_le_mul_of_nonneg_left hS_bound c.β_pos.le).trans_eq (mul_assoc _ _ _).symm
  dsimp [CR]; linarith

/-- Explicit Lipschitz perturbation gain `C_{R,\delta} \ge 1` for `\Delta_u` on `r(\eta) \le R` and
`|e_1| + |e_2| \le \delta`. -/
noncomputable def deltaUGain {A : ℝ} (c : PredatorPreyController A) (δ R : ℝ) : ℝ :=
  max 1 (sInf {C : ℝ | 0 ≤ C ∧ ∀ η : EuclideanSpace ℝ (Fin 2), c.rNorm η ≤ R →
    ∀ e₁ e₂ : ℝ, |e₁| + |e₂| ≤ δ → |c.deltaU e₁ e₂ η| ≤ C * (|e₁| + |e₂|)})

/-- Defining formula for `deltaUGain`. -/
theorem deltaUGain_def {A : ℝ} (c : PredatorPreyController A) (δ R : ℝ) :
    c.deltaUGain δ R = max 1 (sInf {C : ℝ | 0 ≤ C ∧ ∀ η : EuclideanSpace ℝ (Fin 2),
      c.rNorm η ≤ R → ∀ e₁ e₂ : ℝ, |e₁| + |e₂| ≤ δ → |c.deltaU e₁ e₂ η| ≤ C * (|e₁| + |e₂|)}) := rfl

/-- Uniform lower bound `1 \le C_{R,\delta}`. -/
theorem one_le_deltaUGain {A : ℝ} (c : PredatorPreyController A) (δ R : ℝ) :
    1 ≤ c.deltaUGain δ R := le_max_left _ _

/-- Strict positivity `0 < C_{R,\delta}`. -/
theorem deltaUGain_pos {A : ℝ} (c : PredatorPreyController A) (δ R : ℝ) :
    0 < c.deltaUGain δ R := zero_lt_one.trans_le (c.one_le_deltaUGain δ R)

/-- Explicit perturbation bound `|\Delta_u(\eta, e_1, e_2)| \le C_{R,\delta} (|e_1| + |e_2|)` on
`r(\eta) \le R` and `|e_1| + |e_2| \le \delta`. -/
theorem abs_deltaU_le_deltaUGain {A : ℝ} (c : PredatorPreyController A) {δ R : ℝ}
    (hδ : 0 < δ) (hR : R ∈ Set.Ioo 0 (min c.aParam c.bParam))
    {η : EuclideanSpace ℝ (Fin 2)} (hη : c.rNorm η ≤ R)
    {e₁ e₂ : ℝ} (he : |e₁| + |e₂| ≤ δ) :
    |c.deltaU e₁ e₂ η| ≤ c.deltaUGain δ R * (|e₁| + |e₂|) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := c.deltaU_bound hδ hR
  let S := {C : ℝ | 0 ≤ C ∧ ∀ ξ : EuclideanSpace ℝ (Fin 2), c.rNorm ξ ≤ R →
    ∀ a₁ a₂ : ℝ, |a₁| + |a₂| ≤ δ → |c.deltaU a₁ a₂ ξ| ≤ C * (|a₁| + |a₂|)}
  have hne : S.Nonempty := ⟨C₀, hC₀_pos.le, hC₀⟩
  rcases eq_or_lt_of_le (show 0 ≤ |e₁| + |e₂| by positivity) with hs0 | hs_pos
  · exact (hC₀ η hη e₁ e₂ he).trans_eq (by rw [← hs0, mul_zero, mul_zero])
  · have hle : |c.deltaU e₁ e₂ η| / (|e₁| + |e₂|) ≤ sInf S :=
      le_csInf hne fun C hC ↦ (div_le_iff₀ hs_pos).mpr (hC.2 η hη e₁ e₂ he)
    exact (div_le_iff₀ hs_pos).mp (hle.trans (le_max_right 1 (sInf S)))

end PredatorPreyController

end PerturbationBound

end Papers.arxiv_2604_03892

end
