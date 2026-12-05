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

public import Papers.arxiv_2604_03892.NeuralApproximation
public import Papers.arxiv_2604_03892.Stabilization

import Mathlib.Tactic.FinCases

/-!
# End-to-End Neural-Operator Stabilization, PDE Reduction, and Concrete Instantiation

This module completes the end-to-end neural-operator stabilization synthesis, invariant-manifold
PDE-to-ODE reduction, adaptive mortality filter regression, and non-degenerate intended-domain
instantiation for Krstic, Karafyllis, Bhan, and Veil, *Lotka-Sharpe Neural Operators for Control
of Population PDEs* (`arXiv:2604.03892v1`, Sections 4, 6, 7.2, and 9.1):

## Main declarations

- **End-to-end stabilization via `LotkaSharpeNeuralOperator` (`NeuralNetwork.ANN`)**:
  `PredatorPreyController.exists_lotkaSharpeNeuralOperator_spas`,
  `PredatorPreyController.exists_sigmoid_lotkaSharpeNeuralOperator_spas`,
  `PredatorPreyController.spas_of_lotkaSharpeNeuralOperator_fixed_delta`.
- **PDE-to-`\eta`-ODE reduction and adaptive mortality filter regression**:
  `PredatorPreyController.pde_invariant_manifold_reduces_to_openLoopRHS`,
  `adaptive_mortality_filter_regression`, `adaptive_mortality_update_error_noninc`.
- **Non-degenerate intended-domain predator-prey instantiation**:
  `concreteAgeProfile`, `concreteKMin`, `concreteKMax`, `concreteMuMin`, `concreteMuMax`,
  `concreteInteraction`, `concretePredatorPreyModel`, `concretePredatorPreyModel_mem_SSet`,
  `concretePredatorPreyModel_ζ₂_lt_ζ₁`, `concretePredatorPreyController`,
  `concretePredatorPrey_endToEnd_spas`.

## Source correspondence

- `\label{cor-main}` (`main.tex:1941–1965`) chained with Section 5 Corollary
  (`main.tex:1832–1859`): `PredatorPreyController.exists_lotkaSharpeNeuralOperator_spas`,
  `PredatorPreyController.exists_sigmoid_lotkaSharpeNeuralOperator_spas`,
  `PredatorPreyController.spas_of_lotkaSharpeNeuralOperator_fixed_delta`,
  `concretePredatorPrey_endToEnd_spas`.
- `\label{eq-eta-sys}` and logarithmic reduced coordinates (`main.tex:602–609`, `727`):
  `PredatorPreyController.pde_invariant_manifold_reduces_to_openLoopRHS`.
- `\label{subsec-adaptive-design}`, `\label{eq-mu-parametrization}`, `\label{eq:uhat-update}`
  (`main.tex:2505–2538`): `adaptive_mortality_filter_regression`,
  `adaptive_mortality_update_error_noninc`.
-/

public section

namespace Papers.arxiv_2604_03892

open MeasureTheory Filter Set Topology
open scoped Matrix NNReal

/-! ### End-to-End Neural-Operator Stabilization -/

section EndToEndNeuralStabilization

namespace PredatorPreyController

/-- End-to-end semi-global practical asymptotic stability under a single learned feedforward
`LotkaSharpeNeuralOperator`: when both species' demographic profiles `(k₁, μ₁)` and `(k₂, μ₂)` lie
in the compact Lipschitz envelope `SSet A G kMin kMax μMin μMax`, for every admissible sublevel
`lv ∈ (0, c₀^*)` there exist an error threshold `δStar > 0` and perturbation gain `CR > 0` such
that for every target accuracy `δ ∈ (0, δStar]` and every continuous non-polynomial activation `σ`,
there exists a single-hidden-layer `LotkaSharpeNeuralOperator A M` (`0 < M`) uniformly approximating
`lotkaSharpeOp` within `< δ / 2` across all of `SSet` and rendering the closed-loop predator-prey
ODE globally forward well-posed, positively invariant on `Omega lv ⊆ dStarDomain`, non-negative in
dilution control, and `KL + K` practically asymptotically stable. -/
theorem exists_lotkaSharpeNeuralOperator_spas {A G : ℝ} (c : PredatorPreyController A)
    {kMin kMax μMin μMax : AgeProfile A}
    (hkMin : ∀ a, 0 ≤ kMin a) (hμMin : ∀ a, 0 ≤ μMin a)
    (hk_le : ∀ a, kMin a ≤ kMax a) (hμ_le : ∀ a, μMin a ≤ μMax a)
    (hadm : 1 < lotkaSharpeCharFn A c.model.agePos.le kMin μMax 0)
    (hS₁ : (c.model.k₁, c.model.μ₁) ∈ SSet A G kMin kMax μMin μMax)
    (hS₂ : (c.model.k₂, c.model.μ₂) ∈ SSet A G kMin kMax μMin μMax)
    {σ : ℝ → ℝ} (hσ : Continuous σ) (hnotpoly : ¬ NeuralNetwork.IsPolynomialFun σ)
    {lv : ℝ} (hlv : lv ∈ Ioo 0 c.cZeroStar) :
    ∃ δStar > 0, ∃ CR > 0,
      ODE.IsClassKL (c.betaC lv) ∧
      ODE.IsClassK (c.muC lv CR) ∧
      c.Omega lv ⊆ c.dStarDomain ∧
      ∀ δ ∈ Ioc 0 δStar,
        ∃ (M : ℕ) (op : LotkaSharpeNeuralOperator A M),
          0 < M ∧
          (∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin (2 * (M + 1))) ℝ) (b₁ w₂ : Fin N → ℝ) (b₂ : ℝ),
            op.ann = NeuralNetwork.ANN.singleHiddenLayer W₁ b₁ w₂ b₂) ∧
          (∀ k μ : AgeProfile A, (k, μ) ∈ SSet A G kMin kMax μMin μMax →
            |lotkaSharpeOp A c.model.agePos.le k μ - op.eval σ k μ| < δ / 2) ∧
          let e₁ := c.model.ζ₁ - op.eval σ c.model.k₁ c.model.μ₁
          let e₂ := c.model.ζ₂ - op.eval σ c.model.k₂ c.model.μ₂
          |e₁| < δ / 2 ∧ |e₂| < δ / 2 ∧ |e₁| + |e₂| < δ ∧
            ∀ η₀ ∈ c.Omega lv,
              ∃ η : ℝ → EuclideanSpace ℝ (Fin 2),
                ODE.IsGlobalForwardODESol (c.closedLoopRHS e₁ e₂) univ η₀ η ∧
                (∀ ξ : ℝ → EuclideanSpace ℝ (Fin 2),
                  ODE.IsGlobalForwardODESol (c.closedLoopRHS e₁ e₂) univ η₀ ξ →
                    EqOn ξ η (Ici 0)) ∧
                ∀ t : ℝ, 0 ≤ t →
                  η t ∈ c.Omega lv ∧ 0 ≤ c.uApprox e₁ e₂ (η t) ∧
                    c.rNorm (η t) ≤ c.betaC lv (c.rNorm η₀) t + c.muC lv CR δ := by
  obtain ⟨δStar, hδStar_pos, CR, hCR_pos, hKL, hK, hsub, hspas⟩ := c.spas_under_neural_operator hlv
  refine ⟨δStar, hδStar_pos, CR, hCR_pos, hKL, hK, hsub, fun δ hδ ↦ ?_⟩
  obtain ⟨M, op, hM_pos, hsingle, happrox⟩ :=
    lotkaSharpeOp_neural_approx (G := G) c.model.agePos hkMin hμMin hk_le hμ_le hadm hσ hnotpoly
      (half_pos hδ.1)
  have hunif : ∀ k μ : AgeProfile A, (k, μ) ∈ SSet A G kMin kMax μMin μMax →
      |lotkaSharpeOp A c.model.agePos.le k μ - op.eval σ k μ| < δ / 2 :=
    fun k μ hS ↦ (happrox k μ hS).1
  have h₁ := hunif c.model.k₁ c.model.μ₁ hS₁
  have h₂ := hunif c.model.k₂ c.model.μ₂ hS₂
  obtain ⟨hsum, htraj⟩ := hspas δ ⟨hδ.1.le, hδ.2⟩ (op.eval σ) h₁ h₂
  exact ⟨M, op, hM_pos, hsingle, hunif, h₁, h₂, hsum, htraj⟩

/-- Specialization of `exists_lotkaSharpeNeuralOperator_spas` to the logistic activation
`Real.sigmoid`. -/
theorem exists_sigmoid_lotkaSharpeNeuralOperator_spas {A G : ℝ} (c : PredatorPreyController A)
    {kMin kMax μMin μMax : AgeProfile A}
    (hkMin : ∀ a, 0 ≤ kMin a) (hμMin : ∀ a, 0 ≤ μMin a)
    (hk_le : ∀ a, kMin a ≤ kMax a) (hμ_le : ∀ a, μMin a ≤ μMax a)
    (hadm : 1 < lotkaSharpeCharFn A c.model.agePos.le kMin μMax 0)
    (hS₁ : (c.model.k₁, c.model.μ₁) ∈ SSet A G kMin kMax μMin μMax)
    (hS₂ : (c.model.k₂, c.model.μ₂) ∈ SSet A G kMin kMax μMin μMax)
    {lv : ℝ} (hlv : lv ∈ Ioo 0 c.cZeroStar) :
    ∃ δStar > 0, ∃ CR > 0,
      ODE.IsClassKL (c.betaC lv) ∧
      ODE.IsClassK (c.muC lv CR) ∧
      c.Omega lv ⊆ c.dStarDomain ∧
      ∀ δ ∈ Ioc 0 δStar,
        ∃ (M : ℕ) (op : LotkaSharpeNeuralOperator A M),
          0 < M ∧
          (∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin (2 * (M + 1))) ℝ) (b₁ w₂ : Fin N → ℝ) (b₂ : ℝ),
            op.ann = NeuralNetwork.ANN.singleHiddenLayer W₁ b₁ w₂ b₂) ∧
          (∀ k μ : AgeProfile A, (k, μ) ∈ SSet A G kMin kMax μMin μMax →
            |lotkaSharpeOp A c.model.agePos.le k μ - op.eval Real.sigmoid k μ| < δ / 2) ∧
          let e₁ := c.model.ζ₁ - op.eval Real.sigmoid c.model.k₁ c.model.μ₁
          let e₂ := c.model.ζ₂ - op.eval Real.sigmoid c.model.k₂ c.model.μ₂
          |e₁| < δ / 2 ∧ |e₂| < δ / 2 ∧ |e₁| + |e₂| < δ ∧
            ∀ η₀ ∈ c.Omega lv,
              ∃ η : ℝ → EuclideanSpace ℝ (Fin 2),
                ODE.IsGlobalForwardODESol (c.closedLoopRHS e₁ e₂) univ η₀ η ∧
                (∀ ξ : ℝ → EuclideanSpace ℝ (Fin 2),
                  ODE.IsGlobalForwardODESol (c.closedLoopRHS e₁ e₂) univ η₀ ξ →
                    EqOn ξ η (Ici 0)) ∧
                ∀ t : ℝ, 0 ≤ t →
                  η t ∈ c.Omega lv ∧ 0 ≤ c.uApprox e₁ e₂ (η t) ∧
                    c.rNorm (η t) ≤ c.betaC lv (c.rNorm η₀) t + c.muC lv CR δ := by
  obtain ⟨δStar, hδStar_pos, CR, hCR_pos, hKL, hK, hsub, hspas⟩ := c.spas_under_neural_operator hlv
  refine ⟨δStar, hδStar_pos, CR, hCR_pos, hKL, hK, hsub, fun δ hδ ↦ ?_⟩
  obtain ⟨M, op, hM_pos, hsingle, happrox⟩ :=
    lotkaSharpeOp_sigmoid_neural_approx (G := G) c.model.agePos hkMin hμMin hk_le hμ_le hadm
      (half_pos hδ.1)
  have hunif : ∀ k μ : AgeProfile A, (k, μ) ∈ SSet A G kMin kMax μMin μMax →
      |lotkaSharpeOp A c.model.agePos.le k μ - op.eval Real.sigmoid k μ| < δ / 2 :=
    fun k μ hS ↦ (happrox k μ hS).1
  have h₁ := hunif c.model.k₁ c.model.μ₁ hS₁
  have h₂ := hunif c.model.k₂ c.model.μ₂ hS₂
  obtain ⟨hsum, htraj⟩ := hspas δ ⟨hδ.1.le, hδ.2⟩ (op.eval Real.sigmoid) h₁ h₂
  exact ⟨M, op, hM_pos, hsingle, hunif, h₁, h₂, hsum, htraj⟩

/-- Fixed-`δ` closed-loop practical asymptotic stability directly for a deployed
`LotkaSharpeNeuralOperator A M` achieving `< δ / 2` accuracy on `(k₁, μ₁)` and `(k₂, μ₂)` under
`lv ∈ (0, c_δ^*)` and the sublevel invariance threshold
`(c_ε / λ_*) C_{R(lv),δ} δ < √(lv / M_lv)`. -/
theorem spas_of_lotkaSharpeNeuralOperator_fixed_delta {A : ℝ} {M : ℕ}
    (c : PredatorPreyController A) {δ lv : ℝ}
    (hδ : 0 < δ) (hlv : lv ∈ Ioo 0 (c.cDeltaStar δ))
    (hinv : (c.cEps / c.lambdaStar) * c.deltaUGain δ (c.rMax lv) * δ <
      Real.sqrt (lv / c.MC lv))
    (op : LotkaSharpeNeuralOperator A M) (σ : ℝ → ℝ)
    (h₁ : |lotkaSharpeOp A c.model.agePos.le c.model.k₁ c.model.μ₁ -
      op.eval σ c.model.k₁ c.model.μ₁| < δ / 2)
    (h₂ : |lotkaSharpeOp A c.model.agePos.le c.model.k₂ c.model.μ₂ -
      op.eval σ c.model.k₂ c.model.μ₂| < δ / 2) :
    let e₁ := c.model.ζ₁ - op.eval σ c.model.k₁ c.model.μ₁
    let e₂ := c.model.ζ₂ - op.eval σ c.model.k₂ c.model.μ₂
    |e₁| + |e₂| < δ ∧
      ODE.IsClassKL (c.betaC lv) ∧
      ODE.IsClassK (c.muC lv (c.deltaUGain δ (c.rMax lv))) ∧
      c.Omega lv ⊆ c.dStarDomain ∧
      ∀ η₀ ∈ c.Omega lv,
        ∃ η : ℝ → EuclideanSpace ℝ (Fin 2),
          ODE.IsGlobalForwardODESol (c.closedLoopRHS e₁ e₂) univ η₀ η ∧
          (∀ ξ : ℝ → EuclideanSpace ℝ (Fin 2),
            ODE.IsGlobalForwardODESol (c.closedLoopRHS e₁ e₂) univ η₀ ξ → EqOn ξ η (Ici 0)) ∧
          ∀ t : ℝ, 0 ≤ t →
            η t ∈ c.Omega lv ∧ 0 ≤ c.uApprox e₁ e₂ (η t) ∧
              c.rNorm (η t) ≤ c.betaC lv (c.rNorm η₀) t +
                c.muC lv (c.deltaUGain δ (c.rMax lv)) δ :=
  c.spas_under_neural_operator_fixed_delta hδ hlv hinv (op.eval σ) h₁ h₂

end PredatorPreyController

end EndToEndNeuralStabilization

/-! ### PDE-to-`\eta`-ODE Reduction and Adaptive Filter Regression -/

section PDEReductionAndAdaptiveFilter

namespace PredatorPreyController

private lemma hasDerivWithinAt_ageDist_zero {A : ℝ} (hA : 0 ≤ A) (ζ : ℝ) (μ : AgeProfile A) :
    HasDerivWithinAt
      (fun a ↦ Real.exp (-∫ s in (0 : ℝ)..a, (ζ + extendProfile hA μ s)))
      (-(ζ + extendProfile hA μ 0)) (Icc 0 A) 0 := by
  have hcont : Continuous (fun s ↦ ζ + extendProfile hA μ s) :=
    continuous_const.add (continuous_extendProfile hA μ)
  have hprim : HasDerivAt (fun a ↦ ∫ s in (0 : ℝ)..a, (ζ + extendProfile hA μ s))
      (ζ + extendProfile hA μ 0) 0 :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 0)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hexp := hprim.neg.exp.hasDerivWithinAt (s := Icc 0 A)
  simpa [intervalIntegral.integral_same] using hexp

/-- Exact reduction of the age-structured predator-prey PDE along the invariant age-profile
submanifold `κ_i x_i(a, s) = n_i(a) ⟨π_{0,i}, x_i(·, s)⟩` to the steady-state-consistent reduced
ODE `η̇ = openLoopRHS(u(t), η(t))`, proving `\dot\eta_1 = \zeta_1 - b e^{\eta_2} - u` and
`\dot\eta_2 = \zeta_2 - a e^{-\eta_1} - u` in logarithmic coordinates
`η_i(s) = ln(⟨π_{0,i}, x_i(·, s)⟩ / (x_i^*(0) κ_i))`. -/
theorem pde_invariant_manifold_reduces_to_openLoopRHS {A : ℝ} (c : PredatorPreyController A)
    {x₁ x₂ : ℝ → ℝ → ℝ} {proj₁ proj₂ : ℝ → ℝ} {dproj₁ dproj₂ : ℝ} {u : ℝ → ℝ}
    {η : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hproj₁_eq : ∀ᶠ s in 𝓝 t, proj₁ s =
      ∫ a in (0 : ℝ)..A, extendProfile c.model.agePos.le c.model.π₀₁ a * x₁ a s)
    (hproj₂_eq : ∀ᶠ s in 𝓝 t, proj₂ s =
      ∫ a in (0 : ℝ)..A, extendProfile c.model.agePos.le c.model.π₀₂ a * x₂ a s)
    (hproj₁_pos : 0 < proj₁ t) (hproj₂_pos : 0 < proj₂ t)
    (hd₁ : HasDerivAt proj₁ dproj₁ t) (hd₂ : HasDerivAt proj₂ dproj₂ t)
    (hman₁ : ∀ᶠ s in 𝓝 t, ∀ a ∈ Icc 0 A, c.model.κ₁ * x₁ a s = c.model.n₁ a * proj₁ s)
    (hman₂ : ∀ᶠ s in 𝓝 t, ∀ a ∈ Icc 0 A, c.model.κ₂ * x₂ a s = c.model.n₂ a * proj₂ s)
    (hpde₁ : ∀ a ∈ Icc 0 A, ∀ dt₁ da₁ : ℝ,
      HasDerivAt (fun s ↦ x₁ a s) dt₁ t →
      HasDerivWithinAt (fun α ↦ x₁ α t) da₁ (Icc 0 A) a →
      dt₁ + da₁ = -x₁ a t * (extendProfile c.model.agePos.le c.model.μ₁ a + u t +
        ∫ α in (0 : ℝ)..A, extendProfile c.model.agePos.le c.model.g₁ α * x₂ α t))
    (hpde₂ : ∀ a ∈ Icc 0 A, ∀ dt₂ da₂ : ℝ,
      HasDerivAt (fun s ↦ x₂ a s) dt₂ t →
      HasDerivWithinAt (fun α ↦ x₂ α t) da₂ (Icc 0 A) a →
      dt₂ + da₂ = -x₂ a t * (extendProfile c.model.agePos.le c.model.μ₂ a + u t +
        (∫ α in (0 : ℝ)..A, extendProfile c.model.agePos.le c.model.g₂ α * x₁ α t)⁻¹))
    (hη : ∀ᶠ s in 𝓝 t, η s = WithLp.toLp 2
      ![Real.log (proj₁ s / (c.x₁StarZero * c.model.κ₁)),
        Real.log (proj₂ s / (c.x₂StarZero * c.model.κ₂))]) :
    HasDerivAt η (c.openLoopRHS (u t) (η t)) t ∧
      proj₁ t = ∫ a in (0 : ℝ)..A, extendProfile c.model.agePos.le c.model.π₀₁ a * x₁ a t ∧
      proj₂ t = ∫ a in (0 : ℝ)..A, extendProfile c.model.agePos.le c.model.π₀₂ a * x₂ a t := by
  have hA := c.model.agePos
  have h0_mem : (0 : ℝ) ∈ Icc 0 A := ⟨le_rfl, hA.le⟩
  have hκ₁_pos := c.model.κ₁_pos
  have hκ₂_pos := c.model.κ₂_pos
  have hman₁_t : ∀ a ∈ Icc 0 A, x₁ a t = (proj₁ t / c.model.κ₁) * c.model.n₁ a := fun a ha ↦ by
    have h := hman₁.self_of_nhds a ha
    calc x₁ a t = (c.model.κ₁ * x₁ a t) / c.model.κ₁ := by field_simp [hκ₁_pos.ne']
      _ = (c.model.n₁ a * proj₁ t) / c.model.κ₁ := by rw [h]
      _ = (proj₁ t / c.model.κ₁) * c.model.n₁ a := by ring
  have hman₂_t : ∀ a ∈ Icc 0 A, x₂ a t = (proj₂ t / c.model.κ₂) * c.model.n₂ a := fun a ha ↦ by
    have h := hman₂.self_of_nhds a ha
    calc x₂ a t = (c.model.κ₂ * x₂ a t) / c.model.κ₂ := by field_simp [hκ₂_pos.ne']
      _ = (c.model.n₂ a * proj₂ t) / c.model.κ₂ := by rw [h]
      _ = (proj₂ t / c.model.κ₂) * c.model.n₂ a := by ring
  have hn₁_zero : c.model.n₁ 0 = 1 := by
    change Real.exp (-∫ s in (0 : ℝ)..0, (c.model.ζ₁ + extendProfile hA.le c.model.μ₁ s)) = 1
    simp
  have hn₂_zero : c.model.n₂ 0 = 1 := by
    change Real.exp (-∫ s in (0 : ℝ)..0, (c.model.ζ₂ + extendProfile hA.le c.model.μ₂ s)) = 1
    simp
  have hx₁_zero_ev : (fun s ↦ x₁ 0 s) =ᶠ[𝓝 t] fun s ↦ proj₁ s / c.model.κ₁ :=
    hman₁.mono fun s hs ↦ by
      have h := hs 0 h0_mem; rw [hn₁_zero, one_mul] at h
      calc x₁ 0 s = (c.model.κ₁ * x₁ 0 s) / c.model.κ₁ := by field_simp [hκ₁_pos.ne']
        _ = proj₁ s / c.model.κ₁ := by rw [h]
  have hx₂_zero_ev : (fun s ↦ x₂ 0 s) =ᶠ[𝓝 t] fun s ↦ proj₂ s / c.model.κ₂ :=
    hman₂.mono fun s hs ↦ by
      have h := hs 0 h0_mem; rw [hn₂_zero, one_mul] at h
      calc x₂ 0 s = (c.model.κ₂ * x₂ 0 s) / c.model.κ₂ := by field_simp [hκ₂_pos.ne']
        _ = proj₂ s / c.model.κ₂ := by rw [h]
  have hdt₁ : HasDerivAt (fun s ↦ x₁ 0 s) (dproj₁ / c.model.κ₁) t :=
    (hd₁.div_const c.model.κ₁).congr_of_eventuallyEq hx₁_zero_ev
  have hdt₂ : HasDerivAt (fun s ↦ x₂ 0 s) (dproj₂ / c.model.κ₂) t :=
    (hd₂.div_const c.model.κ₂).congr_of_eventuallyEq hx₂_zero_ev
  have hda₁ : HasDerivWithinAt (fun α ↦ x₁ α t)
      ((proj₁ t / c.model.κ₁) * (-(c.model.ζ₁ + extendProfile hA.le c.model.μ₁ 0)))
      (Icc 0 A) 0 := by
    have hn₁_d : HasDerivWithinAt c.model.n₁
        (-(c.model.ζ₁ + extendProfile hA.le c.model.μ₁ 0)) (Icc 0 A) 0 :=
      hasDerivWithinAt_ageDist_zero hA.le c.model.ζ₁ c.model.μ₁
    exact (hn₁_d.const_mul (proj₁ t / c.model.κ₁)).congr
      (fun α hα ↦ hman₁_t α hα) (hman₁_t 0 h0_mem)
  have hda₂ : HasDerivWithinAt (fun α ↦ x₂ α t)
      ((proj₂ t / c.model.κ₂) * (-(c.model.ζ₂ + extendProfile hA.le c.model.μ₂ 0)))
      (Icc 0 A) 0 := by
    have hn₂_d : HasDerivWithinAt c.model.n₂
        (-(c.model.ζ₂ + extendProfile hA.le c.model.μ₂ 0)) (Icc 0 A) 0 :=
      hasDerivWithinAt_ageDist_zero hA.le c.model.ζ₂ c.model.μ₂
    exact (hn₂_d.const_mul (proj₂ t / c.model.κ₂)).congr
      (fun α hα ↦ hman₂_t α hα) (hman₂_t 0 h0_mem)
  have hη_t : η t = WithLp.toLp 2
      ![Real.log (proj₁ t / (c.x₁StarZero * c.model.κ₁)),
        Real.log (proj₂ t / (c.x₂StarZero * c.model.κ₂))] := hη.self_of_nhds
  have hexp₁ : Real.exp (η t 0) = proj₁ t / (c.x₁StarZero * c.model.κ₁) := by
    rw [hη_t]; change Real.exp (Real.log (proj₁ t / (c.x₁StarZero * c.model.κ₁))) = _
    exact Real.exp_log (div_pos hproj₁_pos (mul_pos c.x₁StarZero_pos hκ₁_pos))
  have hexp₂ : Real.exp (η t 1) = proj₂ t / (c.x₂StarZero * c.model.κ₂) := by
    rw [hη_t]; change Real.exp (Real.log (proj₂ t / (c.x₂StarZero * c.model.κ₂))) = _
    exact Real.exp_log (div_pos hproj₂_pos (mul_pos c.x₂StarZero_pos hκ₂_pos))
  have hint_g₁ : (∫ α in (0 : ℝ)..A, extendProfile hA.le c.model.g₁ α * x₂ α t) =
      c.bParam * Real.exp (η t 1) := by
    calc (∫ α in (0 : ℝ)..A, extendProfile hA.le c.model.g₁ α * x₂ α t)
        = ∫ α in (0 : ℝ)..A, (proj₂ t / c.model.κ₂) *
            (extendProfile hA.le c.model.g₁ α * c.model.n₂ α) :=
          intervalIntegral.integral_congr fun α hα ↦ by
            rw [Set.uIcc_of_le hA.le] at hα; rw [hman₂_t α hα]; ring
      _ = (proj₂ t / c.model.κ₂) * c.model.γ₁ := intervalIntegral.integral_const_mul _ _
      _ = c.bParam * Real.exp (η t 1) := by
          rw [c.bParam_eq_γ₁_mul_x₂StarZero, hexp₂]
          field_simp [c.x₂StarZero_pos.ne', hκ₂_pos.ne']
  have hint_g₂ : (∫ α in (0 : ℝ)..A, extendProfile hA.le c.model.g₂ α * x₁ α t)⁻¹ =
      c.aParam * Real.exp (-η t 0) := by
    have hval : (∫ α in (0 : ℝ)..A, extendProfile hA.le c.model.g₂ α * x₁ α t) =
        (proj₁ t / c.model.κ₁) * c.model.γ₂ := by
      calc (∫ α in (0 : ℝ)..A, extendProfile hA.le c.model.g₂ α * x₁ α t)
          = ∫ α in (0 : ℝ)..A, (proj₁ t / c.model.κ₁) *
              (extendProfile hA.le c.model.g₂ α * c.model.n₁ α) :=
            intervalIntegral.integral_congr fun α hα ↦ by
              rw [Set.uIcc_of_le hA.le] at hα; rw [hman₁_t α hα]; ring
        _ = (proj₁ t / c.model.κ₁) * c.model.γ₂ := intervalIntegral.integral_const_mul _ _
    rw [hval, c.aParam_def, Real.exp_neg, hexp₁]
    field_simp [hproj₁_pos.ne', hκ₁_pos.ne', c.x₁StarZero_pos.ne', c.model.γ₂_pos.ne']
  have heq₁ := hpde₁ 0 h0_mem _ _ hdt₁ hda₁
  rw [hman₁_t 0 h0_mem, hn₁_zero, mul_one, hint_g₁] at heq₁
  have hrate₁ : dproj₁ / proj₁ t = c.model.ζ₁ - c.bParam * Real.exp (η t 1) - u t := by
    have hne : proj₁ t / c.model.κ₁ ≠ 0 := (div_pos hproj₁_pos hκ₁_pos).ne'
    have hmul : (dproj₁ / proj₁ t) * (proj₁ t / c.model.κ₁) =
        (c.model.ζ₁ - c.bParam * Real.exp (η t 1) - u t) * (proj₁ t / c.model.κ₁) := by
      have h1 : (dproj₁ / proj₁ t) * (proj₁ t / c.model.κ₁) = dproj₁ / c.model.κ₁ := by
        field_simp [hproj₁_pos.ne', hκ₁_pos.ne']
      linarith
    exact mul_right_cancel₀ hne hmul
  have heq₂ := hpde₂ 0 h0_mem _ _ hdt₂ hda₂
  rw [hman₂_t 0 h0_mem, hn₂_zero, mul_one, hint_g₂] at heq₂
  have hrate₂ : dproj₂ / proj₂ t = c.model.ζ₂ - c.aParam * Real.exp (-η t 0) - u t := by
    have hne : proj₂ t / c.model.κ₂ ≠ 0 := (div_pos hproj₂_pos hκ₂_pos).ne'
    have hmul : (dproj₂ / proj₂ t) * (proj₂ t / c.model.κ₂) =
        (c.model.ζ₂ - c.aParam * Real.exp (-η t 0) - u t) * (proj₂ t / c.model.κ₂) := by
      have h1 : (dproj₂ / proj₂ t) * (proj₂ t / c.model.κ₂) = dproj₂ / c.model.κ₂ := by
        field_simp [hproj₂_pos.ne', hκ₂_pos.ne']
      linarith
    exact mul_right_cancel₀ hne hmul
  have hlog₁ : HasDerivAt (fun s ↦ Real.log (proj₁ s / (c.x₁StarZero * c.model.κ₁)))
      (c.model.ζ₁ - c.bParam * Real.exp (η t 1) - u t) t := by
    have hq := (hd₁.div_const (c.x₁StarZero * c.model.κ₁)).log
      (div_pos hproj₁_pos (mul_pos c.x₁StarZero_pos hκ₁_pos)).ne'
    convert hq using 1
    rw [← hrate₁]
    field_simp [hproj₁_pos.ne', c.x₁StarZero_pos.ne', hκ₁_pos.ne']
  have hlog₂ : HasDerivAt (fun s ↦ Real.log (proj₂ s / (c.x₂StarZero * c.model.κ₂)))
      (c.model.ζ₂ - c.aParam * Real.exp (-η t 0) - u t) t := by
    have hq := (hd₂.div_const (c.x₂StarZero * c.model.κ₂)).log
      (div_pos hproj₂_pos (mul_pos c.x₂StarZero_pos hκ₂_pos)).ne'
    convert hq using 1
    rw [← hrate₂]
    field_simp [hproj₂_pos.ne', c.x₂StarZero_pos.ne', hκ₂_pos.ne']
  let vecFn : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦
    Real.log (proj₁ s / (c.x₁StarZero * c.model.κ₁)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      Real.log (proj₂ s / (c.x₂StarZero * c.model.κ₂)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hvec_deriv : HasDerivAt vecFn (c.openLoopRHS (u t) (η t)) t := by
    have hd := (hlog₁.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
      (hlog₂.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
    refine hd.congr_deriv ?_
    ext i; rw [c.openLoopRHS_def]; fin_cases i <;> simp
  have hη_eq_vec : η =ᶠ[𝓝 t] vecFn := hη.mono fun s hs ↦ by
    ext i; rw [hs]; fin_cases i <;> simp [vecFn]
  exact ⟨hvec_deriv.congr_of_eventuallyEq hη_eq_vec,
    hproj₁_eq.self_of_nhds, hproj₂_eq.self_of_nhds⟩

end PredatorPreyController

/-- Pointwise regression identity for the adaptive mortality estimator: if `x(t)` satisfies
`ẋ(t) = r(t) - μ x(t)` and the first-order filters `σ(t), ρ(t)` satisfy `σ(0) = 0`, `ρ(0) = 0`,
`σ̇(t) = -α σ(t) + x(t)`, and `ρ̇(t) = -α ρ(t) + r(t)` on `[0, ∞)`, then the measurable signal
`Y(t) = ρ(t) - x(t) + α σ(t) + e^{-α t} x(0)` satisfies `Y(t) = μ σ(t)` identically for all
`t ≥ 0`. -/
theorem adaptive_mortality_filter_regression {x σ ρ r : ℝ → ℝ} {μ α : ℝ}
    (hσ0 : σ 0 = 0) (hρ0 : ρ 0 = 0)
    (hx_cont : ContinuousOn x (Ici 0)) (hσ_cont : ContinuousOn σ (Ici 0))
    (hρ_cont : ContinuousOn ρ (Ici 0))
    (hx : ∀ t ≥ 0, HasDerivWithinAt x (r t - μ * x t) (Ici t) t)
    (hσ : ∀ t ≥ 0, HasDerivWithinAt σ (-α * σ t + x t) (Ici t) t)
    (hρ : ∀ t ≥ 0, HasDerivWithinAt ρ (-α * ρ t + r t) (Ici t) t) :
    ∀ t ≥ 0, ρ t - x t + α * σ t + Real.exp (-α * t) * x 0 = μ * σ t := by
  let z : ℝ → ℝ := fun t ↦ ρ t - x t + (α - μ) * σ t + Real.exp (-α * t) * x 0
  let w : ℝ → ℝ := fun t ↦ Real.exp (α * t) * z t
  have hz_cont : ContinuousOn z (Ici 0) :=
    (((hρ_cont.sub hx_cont).add (continuousOn_const.mul hσ_cont)).add
      (((continuous_const.mul continuous_id).rexp.mul continuous_const).continuousOn))
  have hw_cont : ContinuousOn w (Ici 0) :=
    ((continuous_const.mul continuous_id).rexp.continuousOn).mul hz_cont
  have hw_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt w 0 (Ici t) t := fun t ht ↦ by
    have hexp_neg : HasDerivWithinAt (fun s ↦ Real.exp (-α * s) * x 0)
        (-α * Real.exp (-α * t) * x 0) (Ici t) t :=
      (((hasDerivAt_id' t).const_mul (-α)).exp.mul_const (x 0)).hasDerivWithinAt.congr_deriv
        (by ring)
    have hz_d : HasDerivWithinAt z (-α * z t) (Ici t) t := by
      have h1 := (((hρ t ht).sub (hx t ht)).add ((hσ t ht).const_mul (α - μ))).add hexp_neg
      exact h1.congr_deriv (by dsimp [z]; ring)
    have hexp_pos : HasDerivWithinAt (fun s ↦ Real.exp (α * s))
        (α * Real.exp (α * t)) (Ici t) t :=
      (((hasDerivAt_id' t).const_mul α).exp).hasDerivWithinAt.congr_deriv (by ring)
    exact (hexp_pos.mul hz_d).congr_deriv (by ring)
  intro t ht
  have hw_const : ∀ s ∈ Icc 0 t, w s = w 0 := fun s hs ↦
    constant_of_has_deriv_right_zero (hw_cont.mono Icc_subset_Ici_self)
      (fun u hu ↦ hw_deriv u hu.1) s hs
  have hw_t : w t = 0 := by
    rw [hw_const t ⟨ht, le_rfl⟩]
    simp [w, z, hσ0, hρ0]
  have hz_t : z t = 0 := (mul_eq_zero.mp hw_t).resolve_left (Real.exp_pos _).ne'
  dsimp [z] at hz_t
  linarith

/-- Non-increasing estimation error under the normalized gradient mortality update law
`μ̂̇(t) = Γ_μ (σ(t) / (1 + σ(t)^2)) (Y(t) - μ̂(t) σ(t))` when `Y(t) = μ σ(t)` and `0 ≤ Γ_μ`. -/
theorem adaptive_mortality_update_error_noninc {μHat σ Y : ℝ → ℝ} {μ Γμ : ℝ}
    (hΓ : 0 ≤ Γμ) (hμHat_cont : ContinuousOn μHat (Ici 0))
    (hreg : ∀ t ≥ 0, Y t = μ * σ t)
    (hupd : ∀ t ≥ 0, HasDerivWithinAt μHat
      (Γμ * (σ t / (1 + σ t ^ 2)) * (Y t - μHat t * σ t)) (Ici t) t)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) :
    |μHat t₂ - μ| ≤ |μHat t₁ - μ| := by
  let g : ℝ → ℝ := fun z ↦ (z - μ) ^ 2
  let x : ℝ → ℝ := fun s ↦ μHat (t₁ + s)
  let g' : ℝ → ℝ := fun s ↦
    -2 * Γμ * (σ (t₁ + s) ^ 2 / (1 + σ (t₁ + s) ^ 2)) * (μHat (t₁ + s) - μ) ^ 2
  have hg_cont : ContinuousOn (g ∘ x) (Ici 0) := by
    have hx_c : ContinuousOn x (Ici 0) :=
      hμHat_cont.comp (continuous_const.add continuous_id).continuousOn
        (fun s (hs : 0 ≤ s) ↦ add_nonneg ht₁ hs)
    exact (hx_c.sub continuousOn_const).pow 2
  have hg_deriv : ∀ s, 0 ≤ s → HasDerivWithinAt (g ∘ x) (g' s) (Ici s) s := fun s hs ↦ by
    have hts : 0 ≤ t₁ + s := add_nonneg ht₁ hs
    have hshift : HasDerivWithinAt (fun u ↦ t₁ + u) 1 (Ici s) s :=
      ((hasDerivAt_id' s).const_add t₁).hasDerivWithinAt
    have hmaps : MapsTo (fun u ↦ t₁ + u) (Ici s) (Ici (t₁ + s)) :=
      fun u (hu : s ≤ u) ↦ add_le_add_right hu t₁
    have hc : HasDerivWithinAt x
        ((Γμ * (σ (t₁ + s) / (1 + σ (t₁ + s) ^ 2)) *
          (Y (t₁ + s) - μHat (t₁ + s) * σ (t₁ + s))) * 1) (Ici s) s :=
      HasDerivWithinAt.congr ((hupd (t₁ + s) hts).comp s hshift hmaps) (fun _ _ ↦ rfl) rfl
    have hx_d := hc.congr_deriv (mul_one _)
    have hsub_d := hx_d.sub_const μ
    have hpow_d := (hasDerivAt_pow 2 (x s - μ)).comp_hasDerivWithinAt s hsub_d
    refine hpow_d.congr_deriv ?_
    dsimp [x, g']
    rw [hreg (t₁ + s) hts]
    ring
  have hg_le : ∀ s, 0 ≤ s → g' s ≤ -(0 : ℝ) * g (x s) := fun s _ ↦ by
    have hnn : 0 ≤ 2 * Γμ * (σ (t₁ + s) ^ 2 / (1 + σ (t₁ + s) ^ 2)) *
        (μHat (t₁ + s) - μ) ^ 2 := by positivity
    dsimp [g']; linarith
  have hbar := ODE.barrier_le_mul_exp_of_hasDerivWithinAt hg_cont hg_deriv hg_le
    (sub_nonneg.mpr hle)
  have hsq : (μHat t₂ - μ) ^ 2 ≤ (μHat t₁ - μ) ^ 2 := by
    simpa [g, x, add_sub_cancel] using hbar.1
  simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq

end PDEReductionAndAdaptiveFilter

/-! ### Non-Degenerate Intended-Domain Predator-Prey Instantiation -/

section ConcreteInstantiation

/-- Affine age profile `a ↦ c₀ + c₁ a` on `[0, A]`. -/
noncomputable def concreteAgeProfile {A : ℝ} (c₀ c₁ : ℝ) : AgeProfile A :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun a : Icc (0 : ℝ) A ↦ c₀ + c₁ * a.1,
      continuous_const.add (continuous_const.mul continuous_subtype_val)⟩

@[simp]
theorem concreteAgeProfile_apply {A : ℝ} (c₀ c₁ : ℝ) (a : Icc (0 : ℝ) A) :
    concreteAgeProfile c₀ c₁ a = c₀ + c₁ * a.1 := by
  simp [concreteAgeProfile]

private lemma concreteAgeProfile_nonneg {A c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (a : Icc (0 : ℝ) A) : 0 ≤ concreteAgeProfile c₀ c₁ a := by
  rw [concreteAgeProfile_apply]
  exact add_nonneg hc₀ (mul_nonneg hc₁ a.2.1)

private lemma concreteAgeProfile_int_pos {A c₀ c₁ : ℝ} (hA : 0 < A) (hc₀ : 0 < c₀) (hc₁ : 0 ≤ c₁) :
    0 < ∫ a in (0 : ℝ)..A, extendProfile hA.le (concreteAgeProfile c₀ c₁) a := by
  have hlow : ∫ _a in (0 : ℝ)..A, c₀ ≤
      ∫ a in (0 : ℝ)..A, extendProfile hA.le (concreteAgeProfile c₀ c₁) a := by
    refine intervalIntegral.integral_mono_on hA.le intervalIntegrable_const
      (intervalIntegrable_extendProfile hA.le _ 0 A) fun a ha ↦ ?_
    rw [extendProfile_apply_mem hA.le _ ha, concreteAgeProfile_apply]
    linarith [mul_nonneg hc₁ ha.1]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hlow
  exact lt_of_lt_of_le (mul_pos hA hc₀) hlow

private lemma concreteAgeProfile_mem_HGSet {A G c₀ c₁ : ℝ} (hA : 0 ≤ A)
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hbound : c₀ + c₁ * A + c₁ ≤ G) :
    concreteAgeProfile (A := A) c₀ c₁ ∈ HGSet A G := by
  rw [mem_HGSet_iff]
  have hnn : ∀ a : Icc (0 : ℝ) A, 0 ≤ concreteAgeProfile c₀ c₁ a :=
    concreteAgeProfile_nonneg hc₀ hc₁
  let L : ℝ≥0 := ⟨c₁, hc₁⟩
  have hlip : LipschitzWith L (concreteAgeProfile (A := A) c₀ c₁ : Icc (0 : ℝ) A → ℝ) := by
    refine LipschitzWith.of_dist_le_mul fun a s ↦ ?_
    rw [Real.dist_eq, concreteAgeProfile_apply, concreteAgeProfile_apply,
      show c₀ + c₁ * a.1 - (c₀ + c₁ * s.1) = c₁ * (a.1 - s.1) by ring,
      abs_mul, abs_of_nonneg hc₁, Subtype.dist_eq, Real.dist_eq]
    exact le_rfl
  have hnorm : ‖concreteAgeProfile (A := A) c₀ c₁‖ ≤ c₀ + c₁ * A := by
    refine (BoundedContinuousFunction.norm_le (add_nonneg hc₀ (mul_nonneg hc₁ hA))).mpr fun a ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn a), concreteAgeProfile_apply]
    linarith [mul_le_mul_of_nonneg_left a.2.2 hc₁]
  have hsemi : Metric.lipschitzSeminorm
      (concreteAgeProfile (A := A) c₀ c₁ : Icc (0 : ℝ) A → ℝ) ≤ c₁ :=
    Metric.lipschitzSeminorm_le_coe hlip
  exact ⟨hnn, hlip.isLipschitz, by linarith⟩

/-- Strictly age-varying lower fertility envelope `k_{\min}(a) = 1 + a / 4` on `[0, 2]`. -/
noncomputable def concreteKMin : AgeProfile 2 := concreteAgeProfile 1 (1 / 4)

/-- Strictly age-varying upper fertility envelope `k_{\max}(a) = 2 + a / 2` on `[0, 2]`. -/
noncomputable def concreteKMax : AgeProfile 2 := concreteAgeProfile 2 (1 / 2)

/-- Strictly age-varying lower mortality envelope `μ_{\min}(a) = 1 / 40 + a / 40` on `[0, 2]`. -/
noncomputable def concreteMuMin : AgeProfile 2 := concreteAgeProfile (1 / 40) (1 / 40)

/-- Strictly age-varying upper mortality envelope `μ_{\max}(a) = 1 / 20 + a / 20` on `[0, 2]`. -/
noncomputable def concreteMuMax : AgeProfile 2 := concreteAgeProfile (1 / 20) (1 / 20)

/-- Strictly age-varying interaction profile `g(a) = 1 / 2 + a / 4` on `[0, 2]`. -/
noncomputable def concreteInteraction : AgeProfile 2 := concreteAgeProfile (1 / 2) (1 / 4)

@[simp]
theorem concreteKMin_apply (a : Icc (0 : ℝ) 2) : concreteKMin a = 1 + (1 / 4) * a.1 := by
  simp [concreteKMin]

@[simp]
theorem concreteKMax_apply (a : Icc (0 : ℝ) 2) : concreteKMax a = 2 + (1 / 2) * a.1 := by
  simp [concreteKMax]

@[simp]
theorem concreteMuMin_apply (a : Icc (0 : ℝ) 2) : concreteMuMin a = 1 / 40 + (1 / 40) * a.1 := by
  simp [concreteMuMin]

@[simp]
theorem concreteMuMax_apply (a : Icc (0 : ℝ) 2) : concreteMuMax a = 1 / 20 + (1 / 20) * a.1 := by
  simp [concreteMuMax]

@[simp]
theorem concreteInteraction_apply (a : Icc (0 : ℝ) 2) :
    concreteInteraction a = 1 / 2 + (1 / 4) * a.1 := by
  simp [concreteInteraction]

private lemma concreteKMin_le_concreteKMax (a : Icc (0 : ℝ) 2) :
    concreteKMin a ≤ concreteKMax a := by
  rw [concreteKMin_apply, concreteKMax_apply]; linarith [a.2.1]

private lemma concreteMuMin_le_concreteMuMax (a : Icc (0 : ℝ) 2) :
    concreteMuMin a ≤ concreteMuMax a := by
  rw [concreteMuMin_apply, concreteMuMax_apply]; linarith [a.2.1]

private lemma concreteKMin_charFn_gt_one :
    1 < lotkaSharpeCharFn 2 (by norm_num) concreteKMin concreteMuMax 0 := by
  have hA : (0 : ℝ) ≤ 2 := by norm_num
  rw [lotkaSharpeCharFn_def]
  have hcontR : Continuous (fun a : ℝ ↦ extendProfile hA concreteKMin a *
      Real.exp (-0 * a - ∫ s in (0 : ℝ)..a, extendProfile hA concreteMuMax s)) :=
    (continuous_extendProfile hA concreteKMin).mul ((continuous_const.mul continuous_id).sub
      (intervalIntegral.continuous_primitive
        (fun x y ↦ intervalIntegrable_extendProfile hA concreteMuMax x y) 0)).rexp
  have hlow : ∫ _a in (0 : ℝ)..2, (7 / 10 : ℝ) ≤
      ∫ a in (0 : ℝ)..2, extendProfile hA concreteKMin a *
        Real.exp (-0 * a - ∫ s in (0 : ℝ)..a, extendProfile hA concreteMuMax s) := by
    refine intervalIntegral.integral_mono_on hA intervalIntegrable_const
      (hcontR.intervalIntegrable 0 2) fun a ha ↦ ?_
    have hk1 : (1 : ℝ) ≤ extendProfile hA concreteKMin a := by
      rw [extendProfile_apply_mem hA concreteKMin ha, concreteKMin_apply]
      linarith [ha.1]
    have hμ_int : ∫ s in (0 : ℝ)..a, extendProfile hA concreteMuMax s ≤ 3 / 10 := by
      have hc := intervalIntegral.integral_mono_on ha.1
        (intervalIntegrable_extendProfile hA concreteMuMax 0 a)
        (intervalIntegrable_const (c := (3 / 20 : ℝ))) fun s hs ↦ by
          have hsm : s ∈ Icc (0 : ℝ) 2 := ⟨hs.1, hs.2.trans ha.2⟩
          rw [extendProfile_apply_mem hA concreteMuMax hsm, concreteMuMax_apply]
          change 1 / 20 + (1 / 20 : ℝ) * s ≤ 3 / 20; linarith [hsm.2]
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hc; linarith [ha.2]
    have hexp : (7 / 10 : ℝ) ≤
        Real.exp (-0 * a - ∫ s in (0 : ℝ)..a, extendProfile hA concreteMuMax s) :=
      (by linarith [Real.one_sub_le_exp_neg (3 / 10 : ℝ)] :
        (7 / 10 : ℝ) ≤ Real.exp (-(3 / 10 : ℝ))).trans (Real.exp_le_exp.mpr (by linarith))
    exact (by norm_num : (7 / 10 : ℝ) = 1 * (7 / 10)).trans_le
      (mul_le_mul hk1 hexp (by norm_num) (by linarith))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlow
  exact lt_of_lt_of_le (by norm_num) hlow

/-- Concrete non-degenerate age-structured predator-prey model on `[0, 2]` with strictly
age-varying birth, mortality, and interaction profiles. -/
noncomputable def concretePredatorPreyModel : PredatorPreyModel 2 where
  agePos := by norm_num
  k₁ := concreteKMax
  k₂ := concreteKMin
  μ₁ := concreteMuMin
  μ₂ := concreteMuMax
  g₁ := concreteInteraction
  g₂ := concreteInteraction
  k₁_nonneg := concreteAgeProfile_nonneg (by norm_num) (by norm_num)
  k₂_nonneg := concreteAgeProfile_nonneg (by norm_num) (by norm_num)
  μ₁_nonneg := concreteAgeProfile_nonneg (by norm_num) (by norm_num)
  μ₂_nonneg := concreteAgeProfile_nonneg (by norm_num) (by norm_num)
  g₁_nonneg := concreteAgeProfile_nonneg (by norm_num) (by norm_num)
  g₂_nonneg := concreteAgeProfile_nonneg (by norm_num) (by norm_num)
  μ₁_int_pos := concreteAgeProfile_int_pos (by norm_num) (by norm_num) (by norm_num)
  μ₂_int_pos := concreteAgeProfile_int_pos (by norm_num) (by norm_num) (by norm_num)
  g₁_int_pos := concreteAgeProfile_int_pos (by norm_num) (by norm_num) (by norm_num)
  g₂_int_pos := concreteAgeProfile_int_pos (by norm_num) (by norm_num) (by norm_num)
  k₁_int_pos := concreteAgeProfile_int_pos (by norm_num) (by norm_num) (by norm_num)
  k₂_int_pos := concreteAgeProfile_int_pos (by norm_num) (by norm_num) (by norm_num)
  adm₁ :=
    isLotkaSharpeAdmissible_of_bounds
      (concreteAgeProfile_nonneg (by norm_num) (by norm_num)) concreteKMin_charFn_gt_one
      (fun a ↦ ⟨concreteKMin_le_concreteKMax a, le_rfl⟩)
      (fun a ↦ ⟨le_rfl, concreteMuMin_le_concreteMuMax a⟩)
      (concreteAgeProfile_nonneg (by norm_num) (by norm_num))
  adm₂ := ⟨concreteAgeProfile_nonneg (by norm_num) (by norm_num),
    concreteAgeProfile_nonneg (by norm_num) (by norm_num), concreteKMin_charFn_gt_one⟩

@[simp]
theorem concretePredatorPreyModel_k₁ : concretePredatorPreyModel.k₁ = concreteKMax := by rfl

@[simp]
theorem concretePredatorPreyModel_k₂ : concretePredatorPreyModel.k₂ = concreteKMin := by rfl

@[simp]
theorem concretePredatorPreyModel_μ₁ : concretePredatorPreyModel.μ₁ = concreteMuMin := by rfl

@[simp]
theorem concretePredatorPreyModel_μ₂ : concretePredatorPreyModel.μ₂ = concreteMuMax := by rfl

/-- Both species' profiles in `concretePredatorPreyModel` belong to the compact Lipschitz envelope
`SSet 2 10 concreteKMin concreteKMax concreteMuMin concreteMuMax`. -/
theorem concretePredatorPreyModel_mem_SSet :
    (concretePredatorPreyModel.k₁, concretePredatorPreyModel.μ₁) ∈
      SSet 2 10 concreteKMin concreteKMax concreteMuMin concreteMuMax ∧
    (concretePredatorPreyModel.k₂, concretePredatorPreyModel.μ₂) ∈
      SSet 2 10 concreteKMin concreteKMax concreteMuMin concreteMuMax := by
  have hA : (0 : ℝ) ≤ 2 := by norm_num
  have hkMin : concreteKMin ∈ HGSet 2 10 :=
    concreteAgeProfile_mem_HGSet hA (by norm_num) (by norm_num) (by norm_num)
  have hkMax : concreteKMax ∈ HGSet 2 10 :=
    concreteAgeProfile_mem_HGSet hA (by norm_num) (by norm_num) (by norm_num)
  have hμMin : concreteMuMin ∈ HGSet 2 10 :=
    concreteAgeProfile_mem_HGSet hA (by norm_num) (by norm_num) (by norm_num)
  have hμMax : concreteMuMax ∈ HGSet 2 10 :=
    concreteAgeProfile_mem_HGSet hA (by norm_num) (by norm_num) (by norm_num)
  exact ⟨⟨hkMax, hμMin, fun a ↦ ⟨concreteKMin_le_concreteKMax a, le_rfl⟩,
      fun a ↦ ⟨le_rfl, concreteMuMin_le_concreteMuMax a⟩⟩,
    nonempty_SSet hkMin hμMax concreteKMin_le_concreteKMax concreteMuMin_le_concreteMuMax⟩

/-- Strict separation of species intrinsic growth rates `\zeta_2 < \zeta_1` in
`concretePredatorPreyModel`. -/
theorem concretePredatorPreyModel_ζ₂_lt_ζ₁ :
    concretePredatorPreyModel.ζ₂ < concretePredatorPreyModel.ζ₁ := by
  let m := concretePredatorPreyModel
  have hA : (0 : ℝ) ≤ 2 := m.agePos.le
  have hanti := lotkaSharpeCharFn_strictAnti m.adm₁.nonneg_k
    (zero_lt_one.trans m.adm₁.one_lt_charFn_zero)
  refine hanti.lt_iff_gt.mp ?_
  rw [show lotkaSharpeCharFn 2 hA m.k₁ m.μ₁ m.ζ₁ = 1 from lotkaSharpeOp_charFn m.adm₁]
  have hchar₂ : lotkaSharpeCharFn 2 hA m.k₂ m.μ₂ m.ζ₂ = 1 := lotkaSharpeOp_charFn m.adm₂
  have hcontL : Continuous (fun a : ℝ ↦ 2 * (extendProfile hA m.k₂ a *
      Real.exp (-m.ζ₂ * a - ∫ s in (0 : ℝ)..a, extendProfile hA m.μ₂ s))) :=
    continuous_const.mul ((continuous_extendProfile hA m.k₂).mul
      ((continuous_const.mul continuous_id).sub (intervalIntegral.continuous_primitive
        (fun x y ↦ intervalIntegrable_extendProfile hA m.μ₂ x y) 0)).rexp)
  have hcontR : Continuous (fun a : ℝ ↦ extendProfile hA m.k₁ a *
      Real.exp (-m.ζ₂ * a - ∫ s in (0 : ℝ)..a, extendProfile hA m.μ₁ s)) :=
    (continuous_extendProfile hA m.k₁).mul
      ((continuous_const.mul continuous_id).sub (intervalIntegral.continuous_primitive
        (fun x y ↦ intervalIntegrable_extendProfile hA m.μ₁ x y) 0)).rexp
  have htwo_le : 2 * lotkaSharpeCharFn 2 hA m.k₂ m.μ₂ m.ζ₂ ≤
      lotkaSharpeCharFn 2 hA m.k₁ m.μ₁ m.ζ₂ := by
    rw [lotkaSharpeCharFn_def, lotkaSharpeCharFn_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hA (hcontL.intervalIntegrable 0 2)
      (hcontR.intervalIntegrable 0 2) fun a ha ↦ ?_
    have hk_eq : extendProfile hA m.k₁ a = 2 * extendProfile hA m.k₂ a := by
      rw [extendProfile_apply_mem hA m.k₁ ha, extendProfile_apply_mem hA m.k₂ ha]
      simp [m]; ring
    have hμ_int : ∫ s in (0 : ℝ)..a, extendProfile hA m.μ₁ s ≤
        ∫ s in (0 : ℝ)..a, extendProfile hA m.μ₂ s := by
      refine intervalIntegral.integral_mono_on ha.1
        (intervalIntegrable_extendProfile hA m.μ₁ 0 a)
        (intervalIntegrable_extendProfile hA m.μ₂ 0 a) fun s hs ↦ ?_
      have hsm : s ∈ Icc (0 : ℝ) 2 := ⟨hs.1, hs.2.trans ha.2⟩
      rw [extendProfile_apply_mem hA m.μ₁ hsm, extendProfile_apply_mem hA m.μ₂ hsm]
      exact concreteMuMin_le_concreteMuMax ⟨s, hsm⟩
    have hexp_le : Real.exp (-m.ζ₂ * a - ∫ s in (0 : ℝ)..a, extendProfile hA m.μ₂ s) ≤
        Real.exp (-m.ζ₂ * a - ∫ s in (0 : ℝ)..a, extendProfile hA m.μ₁ s) :=
      Real.exp_le_exp.mpr (by linarith)
    have hk₂_nn : 0 ≤ 2 * extendProfile hA m.k₂ a :=
      mul_nonneg (by norm_num) (nonneg_extendProfile hA m.k₂_nonneg a)
    rw [hk_eq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hexp_le hk₂_nn
  linarith

/-- Concrete stabilizing feedback controller on `concretePredatorPreyModel` with distinct species
growth rates `\zeta_2 < \zeta_1`, positive equilibrium dilution `u^* > 0`, and positive newborn
predator setpoint `x_2^*(0) > 0`. -/
noncomputable def concretePredatorPreyController : PredatorPreyController 2 where
  model := concretePredatorPreyModel
  x₁StarZero := 2 * (concretePredatorPreyModel.ζ₂ * concretePredatorPreyModel.γ₂)⁻¹
  ε := 1
  β := 1
  ε_pos := by norm_num
  β_gt := by norm_num
  x₁StarZero_gt := by
    have hpos : 0 < (concretePredatorPreyModel.ζ₂ * concretePredatorPreyModel.γ₂)⁻¹ :=
      inv_pos.mpr (mul_pos concretePredatorPreyModel.ζ₂_pos concretePredatorPreyModel.γ₂_pos)
    linarith
  x₂StarZero_pos_cond := by
    have hlt := concretePredatorPreyModel_ζ₂_lt_ζ₁
    have hpos : 0 < (2 * (concretePredatorPreyModel.ζ₂ * concretePredatorPreyModel.γ₂)⁻¹ *
        concretePredatorPreyModel.γ₂)⁻¹ :=
      inv_pos.mpr (mul_pos (mul_pos (by norm_num)
        (inv_pos.mpr (mul_pos concretePredatorPreyModel.ζ₂_pos concretePredatorPreyModel.γ₂_pos)))
        concretePredatorPreyModel.γ₂_pos)
    linarith

@[simp]
theorem concretePredatorPreyController_model :
    concretePredatorPreyController.model = concretePredatorPreyModel := by rfl

@[simp]
theorem concretePredatorPreyController_x₁StarZero :
    concretePredatorPreyController.x₁StarZero =
      2 * (concretePredatorPreyModel.ζ₂ * concretePredatorPreyModel.γ₂)⁻¹ := by rfl

@[simp]
theorem concretePredatorPreyController_ε : concretePredatorPreyController.ε = 1 := by rfl

@[simp]
theorem concretePredatorPreyController_β : concretePredatorPreyController.β = 1 := by rfl

theorem concretePredatorPreyController_uStar_eq_aParam :
    concretePredatorPreyController.uStar = concretePredatorPreyController.aParam := by
  rw [concretePredatorPreyController.uStar_eq_ζ₂_sub_aParam,
    concretePredatorPreyController.aParam_def]
  simp only [concretePredatorPreyController_model, concretePredatorPreyController_x₁StarZero]
  have hζ₂ := concretePredatorPreyModel.ζ₂_pos.ne'
  have hγ₂ := concretePredatorPreyModel.γ₂_pos.ne'
  field_simp; ring

/-- Joint non-vacuity and end-to-end closed-loop neural-operator stabilization on the concrete
age-varying predator-prey system `concretePredatorPreyController`. -/
theorem concretePredatorPrey_endToEnd_spas :
    let c := concretePredatorPreyController
    let lv := c.cZeroStar / 2
    c.model.ζ₂ < c.model.ζ₁ ∧
      0 < c.uStar ∧
      0 < c.x₂StarZero ∧
      lv ∈ Ioo 0 c.cZeroStar ∧
      ∃ δStar > 0, ∃ CR > 0,
        ODE.IsClassKL (c.betaC lv) ∧
        ODE.IsClassK (c.muC lv CR) ∧
        c.Omega lv ⊆ c.dStarDomain ∧
        ∀ δ ∈ Ioc 0 δStar,
          ∃ (M : ℕ) (op : LotkaSharpeNeuralOperator 2 M),
            0 < M ∧
            (∀ k μ : AgeProfile 2,
              (k, μ) ∈ SSet 2 10 concreteKMin concreteKMax concreteMuMin concreteMuMax →
                |lotkaSharpeOp 2 c.model.agePos.le k μ - op.eval Real.sigmoid k μ| < δ / 2) ∧
            let e₁ := c.model.ζ₁ - op.eval Real.sigmoid c.model.k₁ c.model.μ₁
            let e₂ := c.model.ζ₂ - op.eval Real.sigmoid c.model.k₂ c.model.μ₂
            |e₁| + |e₂| < δ ∧
              ∀ η₀ ∈ c.Omega lv,
                ∃ η : ℝ → EuclideanSpace ℝ (Fin 2),
                  ODE.IsGlobalForwardODESol (c.closedLoopRHS e₁ e₂) univ η₀ η ∧
                  ∀ t : ℝ, 0 ≤ t →
                    η t ∈ c.Omega lv ∧ 0 ≤ c.uApprox e₁ e₂ (η t) ∧
                      c.rNorm (η t) ≤ c.betaC lv (c.rNorm η₀) t + c.muC lv CR δ := by
  let c := concretePredatorPreyController
  let lv := c.cZeroStar / 2
  have hlv : lv ∈ Ioo 0 c.cZeroStar := ⟨half_pos c.cZeroStar_pos, half_lt_self c.cZeroStar_pos⟩
  obtain ⟨hS₁, hS₂⟩ := concretePredatorPreyModel_mem_SSet
  obtain ⟨δStar, hδStar, CR, hCR, hKL, hK, hsub, hspas⟩ :=
    c.exists_sigmoid_lotkaSharpeNeuralOperator_spas
      (concreteAgeProfile_nonneg (by norm_num) (by norm_num))
      (concreteAgeProfile_nonneg (by norm_num) (by norm_num))
      concreteKMin_le_concreteKMax concreteMuMin_le_concreteMuMax
      concreteKMin_charFn_gt_one hS₁ hS₂ hlv
  refine ⟨concretePredatorPreyModel_ζ₂_lt_ζ₁, c.uStar_pos, c.x₂StarZero_pos, hlv,
    δStar, hδStar, CR, hCR, hKL, hK, hsub, fun δ hδ ↦ ?_⟩
  obtain ⟨M, op, hM, _, hunif, _, _, hsum, htraj⟩ := hspas δ hδ
  exact ⟨M, op, hM, hunif, hsum, fun η₀ hη₀ ↦
    let ⟨η, hsol, _, hprops⟩ := htraj η₀ hη₀; ⟨η, hsol, hprops⟩⟩

end ConcreteInstantiation

end Papers.arxiv_2604_03892

end
