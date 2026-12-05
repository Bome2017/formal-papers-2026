module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun Wang, Chun Liu, Wenrui Hao, "Learning
   the Energy Landscapes of Dynamical Systems via Energetic Variational Optimal Transport under
   Data Quantity--Quality Trade-offs", arXiv:2607.07919, https://arxiv.org/abs/2607.07919.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07919.FlowMap
public import TauCeti.MeasureTheory.OptimalTransport.Brenier
public import TauCeti.MeasureTheory.OptimalTransport.Monge
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.OptimalTransport.Cost.Quadratic

/-!
# Static Monge Formulation, Brenier's Theorem, and Benamou--Brenier Duality

This module formalizes the static Monge formulation, Brenier's polar factorization / optimal
transport theorem, linear displacement interpolation, the Benamou--Brenier dynamic action
identity and lower bound, the augmented Lagrangian integration-by-parts and completion-of-square
derivation, weak duality, and the Hamilton--Jacobi time-rescaling relation from
`arXiv:2607.07919` (`v1`, Section 1, equations `(1)`--`(3)`, and Appendix A.1, Theorem `1`).

## Main declarations

* `Papers.arxiv_2607_07919.mongePushforwardDensity` and
  `Papers.arxiv_2607_07919.staticMongeQuadraticCost`: density pushforward constraint
  `∫_{x ∈ A} p₂(x) dx = ∫_{M(X) ∈ A} p₁(X) dX` and static Monge quadratic transport cost.
* `Papers.arxiv_2607_07919.brenier_optimal_transport_map` and
  `Papers.arxiv_2607_07919.brenier_gradient_unique_ae`: Brenier's theorem
  producing a convex lower semicontinuous potential `Φ` whose gradient `M_bar = ∇Φ` is a
  Kantorovich-optimal Monge map attaining `W₂²`, induces the unique optimal coupling, and is
  unique `μ`-a.e.
* `Papers.arxiv_2607_07919.displacementFlowMap`,
  `Papers.arxiv_2607_07919.displacementVelocity`,
  `Papers.arxiv_2607_07919.action_displacementFlowMap_eq_monge_lagrangian`,
  `Papers.arxiv_2607_07919.action_displacementFlowMap_eq_monge_eulerian`, and
  `Papers.arxiv_2607_07919.benamou_brenier_lower_bound`: linear displacement interpolation
  `x(X, t) = X + (t / T)(M(X) - X)`, exact action-Wasserstein identities, and the
  Benamou--Brenier lower bound.
* `Papers.arxiv_2607_07919.benamouBrenierLagrangian`,
  `Papers.arxiv_2607_07919.benamouBrenierLagrangian_eq_completed_square`,
  `Papers.arxiv_2607_07919.benamouBrenier_dual_le_primal`,
  `Papers.arxiv_2607_07919.benamouBrenier_dual_eq_primal_of_hj`,
  `Papers.arxiv_2607_07919.hamiltonJacobi_timeRescale_iff`, and
  `Papers.arxiv_2607_07919.benamouBrenier_printed_hj_half_dual_le_primal`: augmented Lagrangian
  integration by parts and square completion, weak duality, Hamilton--Jacobi time rescaling, and
  sharpness/discrepancy analysis for printed `\label{eq:3}`.
* `Papers.arxiv_2607_07919.nonvacuity_translatingBumpDuality`: compactly supported `C¹`
  translating bump witness verifying joint satisfiability and the sharp factor of `1 / 2` in
  printed `\label{eq:3}`.

## Source correspondence

* Static Monge problem (`arXiv:2607.07919`, `ws-m3as.tex`, Section 1, lines
  66--71): `mongePushforwardDensity`, `staticMongeQuadraticCost`,
  `mongePushforwardDensity_iff_set_lintegral`, `mongePushforwardDensity_ofReal_iff_set_integral`.
* Brenier's theorem (`arXiv:2607.07919`, `ws-m3as.tex`, Appendix A.1, lines
  491--499): `brenier_optimal_transport_map`, `brenier_gradient_unique_ae`.
* Linear displacement interpolation and Benamou--Brenier formulation (`arXiv:2607.07919`,
  `ws-m3as.tex`, Section 1 `\label{eq:2}`, lines 72--83, and Appendix A.1, lines 500--510):
  `displacementFlowMap`, `displacementVelocity`, `hasDerivAt_displacementFlowMap`,
  `action_displacementFlowMap_eq_monge_lagrangian`,
  `action_displacementFlowMap_eq_monge_eulerian`, `benamou_brenier_lower_bound`.
* Benamou--Brenier Lagrangian, completion of square, weak duality, and Hamilton--Jacobi
  rescaling (`arXiv:2607.07919`, `ws-m3as.tex`, Section 1 `\label{eq:3}`, lines 87--96, and
  Appendix A.1, lines 511--548): `benamouBrenierLagrangian`,
  `benamouBrenierLagrangian_eq_completed_square`, `benamouBrenier_dual_le_primal`,
  `benamouBrenier_dual_eq_primal_of_hj`, `hamiltonJacobi_timeRescale_iff`,
  `benamouBrenier_printed_hj_half_dual_le_primal`, `nonvacuity_translatingBumpDuality`.

## Formalization Notes

* In `arXiv:2607.07919` (`v1`), Section 1, `\label{eq:3}` (lines 89--95) prints the dual
  objective `T ∫_Ω [φ(x, T) ρ(x, T) - φ(x, 0) ρ(x, 0)] dx` under the rescaled Hamilton--Jacobi
  constraint `∂_t φ + (1 / 2) |∇φ|² = 0` from Appendix A.1 (line 546). Without rescaling the
  dual objective by `2`, a solution `ψ` of `∂_t ψ + (1 / 2) |∇ψ|² = 0` bounds `(1 / 2) W₂²`
  rather than `W₂²` (`benamouBrenier_printed_hj_half_dual_le_primal`,
  `nonvacuity_translatingBumpDuality`).
-/

public section

namespace Papers.arxiv_2607_07919

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal Gradient RealInnerProductSpace

/-! ### 1. Static Monge Problem and Brenier's Theorem -/

section StaticMongeAndBrenier

variable {d : ℕ}

/-- Mass-preserving pushforward condition for the static Monge problem: `M`
pushes `volume.withDensity p₁` forward to `volume.withDensity p₂`. -/
def mongePushforwardDensity (p₁ p₂ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  HasLaw M (volume.withDensity p₂) (volume.withDensity p₁)

/-- Definitional formula for `mongePushforwardDensity`. -/
theorem mongePushforwardDensity_def (p₁ p₂ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    mongePushforwardDensity p₁ p₂ M =
      HasLaw M (volume.withDensity p₂) (volume.withDensity p₁) := by rfl

@[simp, grind =]
theorem mongePushforwardDensity_iff {p₁ p₂ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    {M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    mongePushforwardDensity p₁ p₂ M ↔
      HasLaw M (volume.withDensity p₂) (volume.withDensity p₁) := by rfl

/-- Equivalence of `mongePushforwardDensity p₁ p₂ M` with the set-wise density pushforward
`∫⁻ x in A, p₂ x = ∫⁻ X in M ⁻¹' A, p₁ X` for every measurable set `A`. -/
theorem mongePushforwardDensity_iff_set_lintegral
    {p₁ p₂ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    {M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    mongePushforwardDensity p₁ p₂ M ↔
      AEMeasurable M (volume.withDensity p₁) ∧
        ∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A →
          ∫⁻ x in A, p₂ x = ∫⁻ X in M ⁻¹' A, p₁ X := by
  refine ⟨fun hM ↦ ⟨hM.aemeasurable, fun A hA ↦ ?_⟩, fun ⟨hM_meas, hset⟩ ↦
    ⟨hM_meas, Measure.ext fun A hA ↦ ?_⟩⟩
  · have hmap : (volume.withDensity p₁).map M A = volume.withDensity p₂ A := by rw [hM.map_eq]
    rw [Measure.map_apply_of_aemeasurable hM.aemeasurable hA,
      withDensity_apply' p₁ (M ⁻¹' A), withDensity_apply' p₂ A] at hmap
    exact hmap.symm
  · rw [Measure.map_apply_of_aemeasurable hM_meas hA,
      withDensity_apply' p₁ (M ⁻¹' A), withDensity_apply' p₂ A, hset A hA]

/-- Real-valued density pushforward equivalence (`\label{eq:1}`, line 71): for nonnegative
integrable densities `p₁, p₂ : EuclideanSpace ℝ (Fin d) → ℝ`, `mongePushforwardDensity` is
equivalent to `AEMeasurable M` together with `∫ x in A, p₂ x = ∫ X in M ⁻¹' A, p₁ X` on all
measurable sets `A`. -/
theorem mongePushforwardDensity_ofReal_iff_set_integral
    {p₁ p₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hp₁_nonneg : ∀ X, 0 ≤ p₁ X) (hp₂_nonneg : ∀ x, 0 ≤ p₂ x)
    (hp₁_int : Integrable p₁ volume) (hp₂_int : Integrable p₂ volume) :
    mongePushforwardDensity (fun X ↦ ENNReal.ofReal (p₁ X)) (fun x ↦ ENNReal.ofReal (p₂ x)) M ↔
      AEMeasurable M (volume.withDensity (fun X ↦ ENNReal.ofReal (p₁ X))) ∧
        ∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A →
          ∫ x in A, p₂ x = ∫ X in M ⁻¹' A, p₁ X := by
  rw [mongePushforwardDensity_iff_set_lintegral]
  refine and_congr_right fun _ ↦ forall₂_congr fun A _ ↦ ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hp₂_int.integrableOn (Eventually.of_forall hp₂_nonneg),
    ← ofReal_integral_eq_lintegral_ofReal hp₁_int.integrableOn (Eventually.of_forall hp₁_nonneg),
    ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg_of_ae (Eventually.of_forall hp₂_nonneg))
      (setIntegral_nonneg_of_ae (Eventually.of_forall hp₁_nonneg))]

/-- Static Monge quadratic transport cost `∫⁻ X, ENNReal.ofReal (‖X - M X‖ ^ 2) * p₁ X`
(`\label{eq:1}`, line 69). -/
noncomputable def staticMongeQuadraticCost (p₁ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  TauCeti.transportMapCost
    (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2))
    (volume.withDensity p₁) M

/-- Definitional formula for `staticMongeQuadraticCost`. -/
theorem staticMongeQuadraticCost_def (p₁ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    staticMongeQuadraticCost p₁ M =
      TauCeti.transportMapCost
        (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (‖z.1 - z.2‖ ^ 2)) (volume.withDensity p₁) M := by rfl

/-- Expansion of `staticMongeQuadraticCost p₁ M` against Lebesgue measure when `p₁` and `M` are
measurable. -/
theorem staticMongeQuadraticCost_eq_lintegral {p₁ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hp₁ : Measurable p₁) {M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hM : Measurable M) :
    staticMongeQuadraticCost p₁ M = ∫⁻ X, ENNReal.ofReal (‖X - M X‖ ^ 2) * p₁ X := by
  rw [staticMongeQuadraticCost_def, TauCeti.transportMapCost_def]
  dsimp only
  have hf : Measurable fun X : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (‖X - M X‖ ^ 2) :=
    ENNReal.measurable_ofReal.comp ((measurable_id.sub hM).norm.pow_const 2)
  rw [lintegral_withDensity_eq_lintegral_mul volume hp₁ hf]
  exact lintegral_congr fun X ↦ by simp [mul_comm]

/-- Relation between `staticMongeQuadraticCost p₁ M` and `2 * transportMapCost` for the
half-squared Euclidean cost `‖X - M X‖ ^ 2 / 2`. -/
theorem staticMongeQuadraticCost_eq_two_mul_halfCost (p₁ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    staticMongeQuadraticCost p₁ M =
      (2 : ℝ≥0∞) * TauCeti.transportMapCost
        (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) (volume.withDensity p₁) M := by
  rw [staticMongeQuadraticCost_def, TauCeti.transportMapCost_def, TauCeti.transportMapCost_def,
    ← lintegral_const_mul' 2 _ (by simp)]
  dsimp only
  refine lintegral_congr fun X ↦ ?_
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [show (2 : ℝ≥0∞) * ENNReal.ofReal (‖X - M X‖ ^ 2 / 2) =
      ENNReal.ofReal 2 * ENNReal.ofReal (‖X - M X‖ ^ 2 / 2) by congr 1,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

/-- **Brenier's theorem (`\label{th1}`, Appendix A.1, lines 493--499)**: for probability densities
`p₁, p₂` on `EuclideanSpace ℝ (Fin d)` with finite quadratic transport cost, there exists a
convex, lower semicontinuous potential `Φ : EuclideanSpace ℝ (Fin d) → EReal` (never `⊥`, finite
and differentiable `μ`-a.e.) whose gradient `M_bar := ∇ (fun X ↦ (Φ X).toReal)` pushes `p₁` to
`p₂`, is a Kantorovich-optimal transport map and Monge minimizer attaining `W₂²`, induces the
unique optimal coupling `graphPlan M_bar μ`, and is unique `μ`-a.e. among all optimal transport
maps. -/
theorem brenier_optimal_transport_map {p₁ p₂ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hp₁_prob : IsProbabilityMeasure (volume.withDensity p₁))
    (hfin : TauCeti.transportCost
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      (volume.withDensity p₁) (volume.withDensity p₂) ≠ (∞ : ℝ≥0∞)) :
    ∃ Φ : EuclideanSpace ℝ (Fin d) → EReal,
      Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | Φ p.1 ≤ p.2} ∧
      LowerSemicontinuous Φ ∧ (∀ X, Φ X ≠ ⊥) ∧
      (∀ᵐ X ∂(volume.withDensity p₁),
        (∀ᶠ X' in 𝓝 X, Φ X' ≠ ⊤) ∧ DifferentiableAt ℝ (fun X' ↦ (Φ X').toReal) X) ∧
      let M_bar := ∇ (fun X ↦ (Φ X).toReal)
      mongePushforwardDensity p₁ p₂ M_bar ∧
      TauCeti.IsKantorovichOptimalTransportMap
        (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        (volume.withDensity p₁) (volume.withDensity p₂) M_bar ∧
      TauCeti.IsMongeMinimizer
        (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        (volume.withDensity p₁) (volume.withDensity p₂) M_bar ∧
      TauCeti.mongeCost
        (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        (volume.withDensity p₁) (volume.withDensity p₂) =
      TauCeti.transportCost
        (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        (volume.withDensity p₁) (volume.withDensity p₂) ∧
      TauCeti.wassersteinEDist 2 (volume.withDensity p₁) (volume.withDensity p₂) ^ (2 : ℝ) =
        staticMongeQuadraticCost p₁ M_bar ∧
      (∀ π, TauCeti.IsOptimalCoupling
        (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        π (volume.withDensity p₁) (volume.withDensity p₂) ↔
        π = TauCeti.graphPlan M_bar (volume.withDensity p₁)) ∧
      (∀ S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        TauCeti.IsKantorovichOptimalTransportMap
          (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
          (volume.withDensity p₁) (volume.withDensity p₂) S →
        S =ᵐ[volume.withDensity p₁] M_bar) := by
  let μ := volume.withDensity p₁
  let ν := volume.withDensity p₂
  let c : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)
  obtain ⟨Φ, hconv, hlsc, hbot, hdiff, hopt, hcoup_uniq, hmap_uniq⟩ :=
    TauCeti.exists_isKantorovichOptimalTransportMap_gradient
      (withDensity_absolutelyContinuous volume p₁) hfin
  refine ⟨Φ, hconv, hlsc, hbot, hdiff, ?_⟩
  dsimp only
  have hw2 : TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ) = staticMongeQuadraticCost p₁
      (∇ fun X ↦ (Φ X).toReal) := by
    have h2 : (2 : ℝ) = (2 : ℝ≥0∞).toReal := by norm_num
    rw [h2, TauCeti.wassersteinEDist_rpow_eq_transportCost
      continuous_edist.measurable (by norm_num) (by norm_num), ← h2]
    have hcost_eq : TauCeti.transportCost
        (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ edist z.1 z.2 ^ (2 : ℝ))
        μ ν = (2 : ℝ≥0∞) * TauCeti.transportCost c μ ν := by
      simp_rw [TauCeti.edist_rpow_two_eq_two_mul_ofReal_norm_sub_sq_div_two]
      exact TauCeti.transportCost_const_mul (by norm_num) (by norm_num)
    rw [hcost_eq, ← hopt.transportMapCost_eq, staticMongeQuadraticCost_eq_two_mul_halfCost]
  exact ⟨hopt.toHasLaw, hopt, hopt.isMongeMinimizer, hopt.mongeCost_eq_transportCost,
    hw2, hcoup_uniq, hmap_uniq⟩

/-- **Uniqueness of the Brenier gradient map (`\label{th1}`, second sentence)**: if two convex
potentials `Φ₁, Φ₂` have gradients pushing `volume.withDensity p₁` to `volume.withDensity p₂`
under finite second moments, then `∇Φ₁ = ∇Φ₂` `volume.withDensity p₁`-almost everywhere. -/
theorem brenier_gradient_unique_ae {p₁ p₂ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hp₁_fin : IsFiniteMeasure (volume.withDensity p₁))
    (hμ₁ : MemLp id 2 (volume.withDensity p₁)) (hμ₂ : MemLp id 2 (volume.withDensity p₂))
    {Φ₁ Φ₂ : EuclideanSpace ℝ (Fin d) → EReal}
    (hΦ₁ : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | Φ₁ p.1 ≤ p.2}) (hΦ₁_bot : ∀ X, Φ₁ X ≠ ⊥)
    (hΦ₁_diff : ∀ᵐ X ∂(volume.withDensity p₁),
      Φ₁ X ≠ ⊤ ∧ DifferentiableAt ℝ (fun X' ↦ (Φ₁ X').toReal) X)
    (hΦ₁_law : mongePushforwardDensity p₁ p₂ (∇ fun X ↦ (Φ₁ X).toReal))
    (hΦ₂ : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | Φ₂ p.1 ≤ p.2}) (hΦ₂_bot : ∀ X, Φ₂ X ≠ ⊥)
    (hΦ₂_diff : ∀ᵐ X ∂(volume.withDensity p₁),
      Φ₂ X ≠ ⊤ ∧ DifferentiableAt ℝ (fun X' ↦ (Φ₂ X').toReal) X)
    (hΦ₂_law : mongePushforwardDensity p₁ p₂ (∇ fun X ↦ (Φ₂ X).toReal)) :
    (∇ fun X ↦ (Φ₁ X).toReal) =ᵐ[volume.withDensity p₁] (∇ fun X ↦ (Φ₂ X).toReal) :=
  TauCeti.gradient_ae_eq_gradient_of_hasLaw hμ₁ hμ₂ (withDensity_absolutelyContinuous volume p₁)
    hΦ₁ hΦ₁_bot hΦ₁_diff hΦ₁_law hΦ₂ hΦ₂_bot hΦ₂_diff hΦ₂_law

end StaticMongeAndBrenier

/-! ### 2. Linear Displacement Interpolation and Benamou--Brenier Action Identity -/

section DisplacementInterpolation

variable {d : ℕ}

/-- Linear displacement interpolation flow map `x(X, t) = X + (t / T) • (M X - X)` connecting
the identity at `t = 0` to `M` at `t = T` (`arXiv:2607.07919`, Appendix A.1, line 502). -/
noncomputable def displacementFlowMap (T : ℝ)
    (M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  X + (t / T) • (M X - X)

/-- Definitional formula for `displacementFlowMap`. -/
theorem displacementFlowMap_def (T : ℝ) (M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    displacementFlowMap T M X t = X + (t / T) • (M X - X) := by rfl

@[simp, grind =]
theorem displacementFlowMap_apply (T : ℝ) (M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    displacementFlowMap T M X t = X + (t / T) • (M X - X) := by rfl

/-- Constant-in-time Lagrangian velocity `u(X) = (1 / T) • (M X - X)` along the linear
displacement interpolation (`arXiv:2607.07919`, Appendix A.1, line 502). -/
noncomputable def displacementVelocity (T : ℝ)
    (M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (1 / T) • (M X - X)

/-- Definitional formula for `displacementVelocity`. -/
theorem displacementVelocity_def (T : ℝ) (M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : EuclideanSpace ℝ (Fin d)) :
    displacementVelocity T M X = (1 / T) • (M X - X) := by rfl

@[simp, grind =]
theorem displacementVelocity_apply (T : ℝ) (M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : EuclideanSpace ℝ (Fin d)) :
    displacementVelocity T M X = (1 / T) • (M X - X) := by rfl

/-- Initial identity property `x(X, 0) = X` of linear displacement interpolation. -/
theorem displacementFlowMap_zero (T : ℝ) (M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : EuclideanSpace ℝ (Fin d)) : displacementFlowMap T M X 0 = X := by
  simp

/-- Terminal transport property `x(X, T) = M X` of linear displacement interpolation for
`T ≠ 0`. -/
theorem displacementFlowMap_end {T : ℝ} (hT : T ≠ 0)
    (M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : EuclideanSpace ℝ (Fin d)) : displacementFlowMap T M X T = M X := by
  simp [div_self hT]

/-- Time derivative `∂_t x(X, t) = u(X) = (1 / T) • (M X - X)` of linear displacement
interpolation (`arXiv:2607.07919`, Appendix A.1, line 502). -/
theorem hasDerivAt_displacementFlowMap (T : ℝ)
    (M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s ↦ displacementFlowMap T M X s) (displacementVelocity T M X) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ s / T) (1 / T) t := (hasDerivAt_id t).div_const T
  simpa [displacementFlowMap_def, displacementVelocity_def] using
    (hd.smul_const (M X - X)).const_add X

/-- `displacementFlowMap T M` is an `IsFlowMap` for any Eulerian velocity field `u` satisfying
`u(x(X, t), t) = displacementVelocity T M X`. -/
theorem isFlowMap_displacementFlowMap {Ω₀ : Set (EuclideanSpace ℝ (Fin d))} {I : Set ℝ} {T : ℝ}
    {M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hu : ∀ X ∈ Ω₀, ∀ t ∈ I, u (displacementFlowMap T M X t) t = displacementVelocity T M X) :
    IsFlowMap Ω₀ I (displacementFlowMap T M) u := by
  refine isFlowMap_iff.mpr ⟨fun X _ ↦ displacementFlowMap_zero T M X, fun X hX t ht ↦ ?_⟩
  rw [hu X hX t ht]; exact hasDerivAt_displacementFlowMap T M X t

/-- Pointwise kinetic energy identity `T² ‖u(X)‖² = ‖X - M X‖²` for `T ≠ 0`. -/
theorem sq_mul_norm_displacementVelocity_sq {T : ℝ} (hT : T ≠ 0)
    (M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : EuclideanSpace ℝ (Fin d)) :
    T ^ 2 * ‖displacementVelocity T M X‖ ^ 2 = ‖X - M X‖ ^ 2 := by
  rw [displacementVelocity_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_rev]
  field_simp [hT]

/-- **Lagrangian action-Wasserstein identity (`arXiv:2607.07919`, Appendix A.1, lines
506--507)**: for `T ≠ 0`, both `T² ∫_Ω ‖u(X)‖² p₁(X) dX` and `T ∫_0^T ∫_Ω ‖u(X)‖² p₁(X) dX dt`
equal the static Monge transport cost `∫_Ω ‖X - M(X)‖² p₁(X) dX`. -/
theorem action_displacementFlowMap_eq_monge_lagrangian {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {T : ℝ} (hT : T ≠ 0) (M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p₁ : EuclideanSpace ℝ (Fin d) → ℝ) :
    T ^ 2 * ∫ X in Ω, ‖displacementVelocity T M X‖ ^ 2 * p₁ X =
      ∫ X in Ω, ‖X - M X‖ ^ 2 * p₁ X ∧
    T * ∫ _ in 0..T, ∫ X in Ω, ‖displacementVelocity T M X‖ ^ 2 * p₁ X =
      ∫ X in Ω, ‖X - M X‖ ^ 2 * p₁ X := by
  have h1 : T ^ 2 * ∫ X in Ω, ‖displacementVelocity T M X‖ ^ 2 * p₁ X =
      ∫ X in Ω, ‖X - M X‖ ^ 2 * p₁ X := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun X ↦ ?_)
    dsimp only
    rw [← mul_assoc, sq_mul_norm_displacementVelocity_sq hT]
  refine ⟨h1, ?_⟩
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← mul_assoc, ← sq, h1]

/-- **Eulerian Benamou--Brenier action-Wasserstein identity (`arXiv:2607.07919`, Appendix A.1,
lines 506--508)**: under pushforward `ρ(x(X, t), t) = p₁(X) / det F(X, t)` along the linear
displacement interpolation `x = displacementFlowMap T M` (`T ≠ 0`) with velocity
`u(x(X, t), t) = displacementVelocity T M X`,
`T ∫_0^T ∫_{x(Ω, t)} ‖u(y, t)‖² ρ(y, t) dy dt = ∫_Ω ‖X - M(X)‖² p₁(X) dX`. -/
theorem action_displacementFlowMap_eq_monge_eulerian
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω) {T : ℝ} (hT : T ≠ 0)
    {M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {p₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hx_deriv : ∀ t ∈ Set.uIcc 0 T, ∀ X ∈ Ω,
      HasFDerivWithinAt (fun Y ↦ displacementFlowMap T M Y t)
        (fderiv ℝ (fun Y ↦ displacementFlowMap T M Y t) X) Ω X)
    (hx_inj : ∀ t ∈ Set.uIcc 0 T, Set.InjOn (fun X ↦ displacementFlowMap T M X t) Ω)
    (hdet_pos : ∀ t ∈ Set.uIcc 0 T, ∀ X ∈ Ω,
      0 < (deformationGradient (displacementFlowMap T M) X t).det)
    (hρ : ∀ t ∈ Set.uIcc 0 T, ∀ X ∈ Ω,
      ρ (displacementFlowMap T M X t) t =
        p₁ X / (deformationGradient (displacementFlowMap T M) X t).det)
    (hu : ∀ t ∈ Set.uIcc 0 T, ∀ X ∈ Ω,
      u (displacementFlowMap T M X t) t = displacementVelocity T M X) :
    T * ∫ t in 0..T,
      ∫ y in (fun X ↦ displacementFlowMap T M X t) '' Ω, ‖u y t‖ ^ 2 * ρ y t =
      ∫ X in Ω, ‖X - M X‖ ^ 2 * p₁ X := by
  have heuler : (∫ t in 0..T,
      ∫ y in (fun X ↦ displacementFlowMap T M X t) '' Ω, ‖u y t‖ ^ 2 * ρ y t) =
      ∫ _ in 0..T, ∫ X in Ω, ‖displacementVelocity T M X‖ ^ 2 * p₁ X := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have hpush := integral_image_flowMap_mul_density_eq hΩ (fun y ↦ ‖u y t‖ ^ 2)
      (hx_deriv t ht) (hx_inj t ht) (hdet_pos t ht) (hρ t ht)
    simp only [smul_eq_mul, mul_comm (ρ _ t)] at hpush
    rw [hpush]
    exact setIntegral_congr_fun hΩ fun X hX ↦ by rw [hu t ht X hX, mul_comm]
  rw [heuler]; exact (action_displacementFlowMap_eq_monge_lagrangian hT M p₁).2

/-- Cauchy--Schwarz inequality along a differentiable trajectory: if `x(X, 0) = X` and
`∂_t x(X, t) = v(t)` on `[0, T]` (`0 ≤ T`), then `‖X - x(X, T)‖² ≤ T ∫_0^T ‖v(t)‖² dt`. -/
theorem norm_sub_sq_le_mul_integral_norm_deriv_sq {T : ℝ} (hT : 0 ≤ T)
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} {v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : ∀ t ∈ Set.uIcc 0 T, HasDerivAt γ (v t) t)
    (hv_int : IntervalIntegrable v volume 0 T)
    (hv2_int : IntervalIntegrable (fun t ↦ ‖v t‖ ^ 2) volume 0 T) :
    ‖γ 0 - γ T‖ ^ 2 ≤ T * ∫ t in 0..T, ‖v t‖ ^ 2 := by
  have hftc : ∫ t in 0..T, v t = γ T - γ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hγ hv_int
  rw [norm_sub_rev, ← hftc]
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · simp
  · let w : EuclideanSpace ℝ (Fin d) := ∫ t in 0..T, v t
    let c : EuclideanSpace ℝ (Fin d) := (1 / T) • w
    have hnonneg : 0 ≤ ∫ t in 0..T, ‖v t - c‖ ^ 2 :=
      intervalIntegral.integral_nonneg hT fun t _ ↦ sq_nonneg _
    have hexp : (fun t ↦ ‖v t - c‖ ^ 2) =
        fun t ↦ ‖v t‖ ^ 2 - 2 * inner ℝ (v t) c + ‖c‖ ^ 2 := funext fun t ↦ norm_sub_sq_real _ _
    have hlin_int : IntervalIntegrable (fun t ↦ 2 * inner ℝ (v t) c) volume 0 T := by
      have h1 : IntervalIntegrable (fun t ↦ (innerSL ℝ c) (v t)) volume 0 T :=
        ⟨(innerSL ℝ c).integrable_comp hv_int.1, (innerSL ℝ c).integrable_comp hv_int.2⟩
      simpa [innerSL_apply_apply, real_inner_comm] using h1.const_mul 2
    have hsub_int : IntervalIntegrable (fun t ↦ ‖v t‖ ^ 2 - 2 * inner ℝ (v t) c) volume 0 T :=
      hv2_int.sub hlin_int
    have hcomm_inner : ∫ t in 0..T, inner ℝ (v t) c = inner ℝ w c := by
      simpa [innerSL_apply_apply, real_inner_comm] using
        (innerSL ℝ c).intervalIntegral_comp_comm hv_int
    rw [hexp, intervalIntegral.integral_add hsub_int intervalIntegrable_const,
      intervalIntegral.integral_sub hv2_int hlin_int, intervalIntegral.integral_const_mul,
      hcomm_inner, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hnonneg
    change 0 ≤ (∫ t in 0..T, ‖v t‖ ^ 2) - 2 * inner ℝ w c + T * ‖c‖ ^ 2 at hnonneg
    have hinner : inner ℝ w c = (1 / T) * ‖w‖ ^ 2 := by simp [c, inner_smul_right]
    have hcnorm : T * ‖c‖ ^ 2 = (1 / T) * ‖w‖ ^ 2 := by
      simp only [c, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; field_simp [hT_pos.ne']
    rw [hinner, hcnorm] at hnonneg
    have hdiv : (1 / T) * ‖w‖ ^ 2 ≤ ∫ t in 0..T, ‖v t‖ ^ 2 := by linarith
    calc ‖w‖ ^ 2 = T * ((1 / T) * ‖w‖ ^ 2) := by field_simp [hT_pos.ne']
      _ ≤ T * ∫ t in 0..T, ‖v t‖ ^ 2 := mul_le_mul_of_nonneg_left hdiv hT

/-- **Benamou--Brenier dynamic lower bound (`\label{eq:2}`, lines 72--83)**: for any flow map
`x(X, t)` solving `x(X, 0) = X`, `∂_t x(X, t) = u(x(X, t), t)` on `[0, T]` (`0 ≤ T`) and
transporting `μ₀` to `μ_T = μ₀.map (fun X ↦ x X T)`,
`W₂(μ₀, μ_T)² ≤ ENNReal.ofReal (T * ∫ X, (∫ t in 0..T, ‖u(x(X, t), t)‖²) ∂μ₀)`. -/
theorem benamou_brenier_lower_bound {T : ℝ} (hT : 0 ≤ T)
    {μ₀ : Measure (EuclideanSpace ℝ (Fin d))}
    {x u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hxT_meas : AEMeasurable (fun X ↦ x X T) μ₀) (hx0 : ∀ X, x X 0 = X)
    (hx_deriv : ∀ X, ∀ t ∈ Set.uIcc 0 T, HasDerivAt (fun s ↦ x X s) (u (x X t) t) t)
    (hu_int : ∀ X, IntervalIntegrable (fun t ↦ u (x X t) t) volume 0 T)
    (hu2_int : ∀ X, IntervalIntegrable (fun t ↦ ‖u (x X t) t‖ ^ 2) volume 0 T)
    (h_action_int : Integrable (fun X ↦ ∫ t in 0..T, ‖u (x X t) t‖ ^ 2) μ₀) :
    TauCeti.wassersteinEDist 2 μ₀ (μ₀.map fun X ↦ x X T) ^ (2 : ℝ) ≤
      ENNReal.ofReal (T * ∫ X, (∫ t in 0..T, ‖u (x X t) t‖ ^ 2) ∂μ₀) := by
  have hpt : ∀ X, ‖X - x X T‖ ^ 2 ≤ T * ∫ t in 0..T, ‖u (x X t) t‖ ^ 2 := fun X ↦ by
    simpa [hx0 X] using norm_sub_sq_le_mul_integral_norm_deriv_sq hT (hx_deriv X)
      (hu_int X) (hu2_int X)
  have hdisp_meas : AEStronglyMeasurable (fun X ↦ ‖X - x X T‖ ^ 2) μ₀ :=
    ((aemeasurable_id.sub hxT_meas).norm.pow_const 2).aestronglyMeasurable
  have hdisp_int : Integrable (fun X ↦ ‖X - x X T‖ ^ 2) μ₀ :=
    (h_action_int.const_mul T).mono' hdisp_meas
      (Eventually.of_forall fun X ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt X)
  have hint_le : ∫ X, ‖X - x X T‖ ^ 2 ∂μ₀ ≤ T * ∫ X, (∫ t in 0..T, ‖u (x X t) t‖ ^ 2) ∂μ₀ := by
    rw [← integral_const_mul]; exact integral_mono hdisp_int (h_action_int.const_mul T) hpt
  have hw_le : TauCeti.wassersteinEDist 2 μ₀ (μ₀.map fun X ↦ x X T) ^ (2 : ℝ) ≤
      eLpNorm (fun X ↦ edist X (x X T)) 2 μ₀ ^ (2 : ℝ) :=
    ENNReal.rpow_le_rpow
      (TauCeti.wassersteinEDist_map_le continuous_edist.measurable hxT_meas 2) (by norm_num)
  have hed_meas : AEStronglyMeasurable (fun X ↦ edist X (x X T)) μ₀ :=
    (continuous_edist.measurable.comp_aemeasurable
      (aemeasurable_id.prodMk hxT_meas)).aestronglyMeasurable
  have hulp : eLpNorm (fun X ↦ edist X (x X T)) 2 μ₀ ^ (2 : ℝ) =
      ENNReal.ofReal (∫ X, ‖X - x X T‖ ^ 2 ∂μ₀) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hed_meas]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [ENNReal.rpow_inv_rpow (by norm_num),
      ofReal_integral_eq_lintegral_ofReal hdisp_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun X ↦ ?_
    simp [edist_dist, dist_eq_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [hulp] at hw_le
  exact hw_le.trans (ENNReal.ofReal_le_ofReal hint_le)

end DisplacementInterpolation

/-! ### 3. Benamou--Brenier Lagrangian, Completion of Square, Weak Duality, and Hamilton--Jacobi -/

section BenamouBrenierDuality

variable {d : ℕ}

/-- Benamou--Brenier augmented Lagrangian functional
`ℒ[ρ, u, φ] = T * ∫ t in 0..T, ∫ y in Ω, (ρ y t * ‖u y t‖ ^ 2 + φ y t * (∂_t ρ + ∇ · (ρ u)))`
(`arXiv:2607.07919`, Appendix A.1, line 514). -/
noncomputable def benamouBrenierLagrangian (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : ℝ :=
  T * ∫ t in 0..T, ∫ y in Ω,
    (ρ y t * ‖u y t‖ ^ 2 +
      φ y t * (deriv (fun s ↦ ρ y s) t + euclideanDiv (fun z ↦ ρ z t • u z t) y))

/-- Definitional formula for `benamouBrenierLagrangian`. -/
theorem benamouBrenierLagrangian_def (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    benamouBrenierLagrangian Ω T ρ u φ = T * ∫ t in 0..T, ∫ y in Ω,
      (ρ y t * ‖u y t‖ ^ 2 +
        φ y t * (deriv (fun s ↦ ρ y s) t + euclideanDiv (fun z ↦ ρ z t • u z t) y)) := by rfl

@[simp, grind =]
theorem benamouBrenierLagrangian_apply (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    benamouBrenierLagrangian Ω T ρ u φ = T * ∫ t in 0..T, ∫ y in Ω,
      (ρ y t * ‖u y t‖ ^ 2 +
        φ y t * (deriv (fun s ↦ ρ y s) t + euclideanDiv (fun z ↦ ρ z t • u z t) y)) := by rfl

/-- When `(ρ, u)` solves the continuity equation `∂_t ρ + ∇ · (ρ u) = 0` on `Ω × uIcc 0 T`,
`benamouBrenierLagrangian Ω T ρ u φ` reduces to the kinetic action
`T * ∫ t in 0..T, ∫ y in Ω, ρ y t * ‖u y t‖ ^ 2`. -/
theorem benamouBrenierLagrangian_eq_action_of_continuity
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω) {T : ℝ}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (hcont : IsClassicalContinuitySolution Ω (Set.uIcc 0 T) ρ u) :
    benamouBrenierLagrangian Ω T ρ u φ = T * ∫ t in 0..T, ∫ y in Ω, ρ y t * ‖u y t‖ ^ 2 := by
  rw [benamouBrenierLagrangian_def]; congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ setIntegral_congr_fun hΩ fun y hy ↦ ?_
  rw [isClassicalContinuitySolution_iff.mp hcont y hy t ht, mul_zero, add_zero]

/-- Pointwise completion-of-square identity (`arXiv:2607.07919`, Appendix A.1, lines 525--530):
`r * (‖v‖² - dt - ⟨g, v⟩) = r * (‖v - (1 / 2) • g‖² - dt - (1 / 4) * ‖g‖²)`. -/
theorem density_mul_action_sub_eq_completed_square (r dt : ℝ) (v g : EuclideanSpace ℝ (Fin d)) :
    r * (‖v‖ ^ 2 - dt - inner ℝ g v) =
      r * (‖v - (1 / 2 : ℝ) • g‖ ^ 2 - dt - (1 / 4) * ‖g‖ ^ 2) := by
  congr 1; rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_comm g v]; ring

private lemma hasDerivAt_time_slice_of_contDiff {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s ↦ f y s) (fderiv ℝ (Function.uncurry f) (y, t) (0, 1)) t := by
  change HasDerivAt (Function.uncurry f ∘ fun s ↦ (y, s)) _ t
  exact (hf.differentiable one_ne_zero (y, t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t y).prodMk (hasDerivAt_id t))

private lemma continuous_deriv_time_of_contDiff {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) :
    Continuous (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ deriv (fun s ↦ f q.1 s) q.2) := by
  have heq : (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ deriv (fun s ↦ f q.1 s) q.2) =
      fun q ↦ fderiv ℝ (Function.uncurry f) q (0, 1) :=
    funext fun q ↦ (hasDerivAt_time_slice_of_contDiff hf q.1 q.2).deriv
  rw [heq]; exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma continuous_gradient_space_of_contDiff {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) :
    Continuous (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ gradient (fun z ↦ f z q.2) q.1) := by
  let inl := ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ
  have hgrad_eq : (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ gradient (fun z ↦ f z q.2) q.1) =
      fun q ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
        ((fderiv ℝ (Function.uncurry f) q).comp inl) := by
    ext q j
    have hspace : HasFDerivAt (fun z ↦ f z q.2)
        ((fderiv ℝ (Function.uncurry f) q).comp inl) q.1 := by
      have hinl : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (z, q.2)) inl q.1 :=
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).hasFDerivAt).prodMk
          (hasFDerivAt_const q.2 q.1)
      change HasFDerivAt (Function.uncurry f ∘ fun z ↦ (z, q.2)) _ q.1
      exact (hf.differentiable one_ne_zero q).hasFDerivAt.comp q.1 hinl
    simp [gradient, hspace.fderiv, inl]
  rw [hgrad_eq]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
    (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d) × ℝ) ℝ).flip inl).continuous.comp
      (hf.continuous_fderiv one_ne_zero))

private lemma continuous_euclideanDiv_space_of_contDiff
    {V : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hV : ContDiff ℝ 1 (Function.uncurry V)) :
    Continuous (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ euclideanDiv (fun z ↦ V z q.2) q.1) := by
  let inl := ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ
  have hdiv_eq : (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ euclideanDiv (fun z ↦ V z q.2) q.1) =
      fun q ↦ ∑ j : Fin d,
        (((fderiv ℝ (Function.uncurry V) q).comp inl) (EuclideanSpace.single j 1)) j := by
    ext q
    have hspace : HasFDerivAt (fun z ↦ V z q.2)
        ((fderiv ℝ (Function.uncurry V) q).comp inl) q.1 := by
      have hinl : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (z, q.2)) inl q.1 :=
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).hasFDerivAt).prodMk
          (hasFDerivAt_const q.2 q.1)
      change HasFDerivAt (Function.uncurry V ∘ fun z ↦ (z, q.2)) _ q.1
      exact (hV.differentiable one_ne_zero q).hasFDerivAt.comp q.1 hinl
    rw [euclideanDiv_eq_sum_fderiv, hspace.fderiv]
  rw [hdiv_eq]
  have hterm : ∀ j : Fin d, Continuous (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      (((fderiv ℝ (Function.uncurry V) q).comp inl) (EuclideanSpace.single j 1)) j) := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
      ((((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d) × ℝ) (EuclideanSpace ℝ (Fin d))).flip inl).continuous.comp
        (hV.continuous_fderiv one_ne_zero)).clm_apply continuous_const)
  fun_prop

private lemma intervalIntegral_box_integral_swap {a b : Fin d → ℝ} {T : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (euclideanBox a b ×ˢ Set.uIcc 0 T)) :
    ∫ t in 0..T, ∫ y in euclideanBox a b, g y t =
      ∫ y in euclideanBox a b, ∫ t in 0..T, g y t := by
  let K := euclideanBox a b
  have h_int_prod : IntegrableOn (Function.uncurry g) (K ×ˢ Set.uIcc 0 T) volume :=
    hg.integrableOn_compact ((isCompact_euclideanBox a b).prod isCompact_uIcc)
  by_cases hT : 0 ≤ T
  · rw [intervalIntegral.integral_of_le hT]; simp_rw [intervalIntegral.integral_of_le hT]
    have hsub : K ×ˢ Set.Ioc 0 T ⊆ K ×ˢ Set.uIcc 0 T :=
      Set.prod_mono_right (Set.Ioc_subset_Icc_self.trans Set.Icc_subset_uIcc)
    have hint : Integrable (Function.uncurry fun y t ↦ g y t)
        ((volume.restrict K).prod (volume.restrict (Set.Ioc 0 T))) := by
      rw [Measure.prod_restrict]; exact (h_int_prod.mono_set hsub).integrable
    exact (integral_integral_swap hint).symm
  · push Not at hT
    rw [intervalIntegral.integral_of_ge hT.le]; simp_rw [intervalIntegral.integral_of_ge hT.le]
    rw [integral_neg]; congr 1
    have hsub : K ×ˢ Set.Ioc T 0 ⊆ K ×ˢ Set.uIcc 0 T :=
      Set.prod_mono_right
        (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_uIcc.trans (Set.uIcc_comm T 0).subset))
    have hint : Integrable (Function.uncurry fun y t ↦ g y t)
        ((volume.restrict K).prod (volume.restrict (Set.Ioc T 0))) := by
      rw [Measure.prod_restrict]; exact (h_int_prod.mono_set hsub).integrable
    exact (integral_integral_swap hint).symm

private lemma integrableOn_box_slice_of_continuous {a b : Fin d → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hg : Continuous (Function.uncurry g)) (t : ℝ) :
    IntegrableOn (fun y ↦ g y t) (euclideanBox a b) volume :=
  (hg.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact
    (isCompact_euclideanBox a b)

private lemma intervalIntegrable_box_integral_of_continuous {a b : Fin d → ℝ} {T : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hg : Continuous (Function.uncurry g)) :
    IntervalIntegrable (fun t ↦ ∫ y in euclideanBox a b, g y t) volume 0 T := by
  let K := euclideanBox a b
  have hK_comp := isCompact_euclideanBox a b
  have hK_meas := measurableSet_euclideanBox a b
  obtain ⟨B, hB⟩ := (hK_comp.prod isCompact_uIcc).bddAbove_image hg.norm.continuousOn
  exact (continuousOn_of_dominated (bound := fun _ ↦ max B 0)
    (fun t _ ↦ (hg.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    (fun t ht ↦ ae_restrict_of_forall_mem hK_meas fun y hy ↦
      (hB ⟨(y, t), ⟨hy, ht⟩, rfl⟩).trans (le_max_left B 0))
    (integrableOn_const hK_comp.measure_lt_top.ne)
    (ae_restrict_of_forall_mem hK_meas fun y _ ↦
      (hg.comp (continuous_const.prodMk continuous_id)).continuousOn)).intervalIntegrable

/-- **Integration by parts and completion of square for the Benamou--Brenier Lagrangian
(`arXiv:2607.07919`, Appendix A.1, lines 517--531)**: on `euclideanBox a b` under vanishing
boundary flux `φ(y, t) * (ρ(y, t) • u(y, t))_j = 0` on all faces `y_j = a_j` or `y_j = b_j`,
`ℒ[ρ, u, φ] = T * (∫_0^T ∫_Ω ρ (‖u - (1/2)∇φ‖² - ∂_t φ - (1/4)‖∇φ‖²) dy dt) +`
`T * ((∫_Ω φ(T)ρ(T) dy) - (∫_Ω φ(0)ρ(0) dy))`. -/
theorem benamouBrenierLagrangian_eq_completed_square {a b : Fin d → ℝ} (hab : a ≤ b) {T : ℝ}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hρ_c1 : ContDiff ℝ 1 (Function.uncurry ρ)) (hu_c1 : ContDiff ℝ 1 (Function.uncurry u))
    (hφ_c1 : ContDiff ℝ 1 (Function.uncurry φ))
    (hbdy : ∀ t ∈ Set.uIcc 0 T, ∀ j : Fin d, ∀ y ∈ euclideanBox a b,
      (y j = a j ∨ y j = b j) → φ y t * (ρ y t • u y t) j = 0) :
    benamouBrenierLagrangian (euclideanBox a b) T ρ u φ =
      T * (∫ t in 0..T, ∫ y in euclideanBox a b,
        ρ y t * (‖u y t - (1 / 2 : ℝ) • gradient (fun z ↦ φ z t) y‖ ^ 2 -
          deriv (fun s ↦ φ y s) t - (1 / 4 : ℝ) * ‖gradient (fun z ↦ φ z t) y‖ ^ 2)) +
      T * ((∫ y in euclideanBox a b, φ y T * ρ y T) -
        (∫ y in euclideanBox a b, φ y 0 * ρ y 0)) := by
  let K := euclideanBox a b
  have hK_comp := isCompact_euclideanBox a b
  have hK_meas := measurableSet_euclideanBox a b
  have hρ_cont : Continuous (Function.uncurry ρ) := hρ_c1.continuous
  have hu_cont : Continuous (Function.uncurry u) := hu_c1.continuous
  have hφ_cont : Continuous (Function.uncurry φ) := hφ_c1.continuous
  have hdρ_cont := continuous_deriv_time_of_contDiff hρ_c1
  have hdφ_cont := continuous_deriv_time_of_contDiff hφ_c1
  have hgradφ_cont := continuous_gradient_space_of_contDiff hφ_c1
  have hV_c1 : ContDiff ℝ 1 (Function.uncurry fun z t ↦ ρ z t • u z t) := hρ_c1.smul hu_c1
  have hdivV_cont := continuous_euclideanDiv_space_of_contDiff hV_c1
  have hspatial : ∀ t ∈ Set.uIcc 0 T,
      ∫ y in K, φ y t * euclideanDiv (fun z ↦ ρ z t • u z t) y =
        -∫ y in K, ρ y t * inner ℝ (gradient (fun z ↦ φ z t) y) (u y t) := by
    intro t ht
    have hφt : ContDiff ℝ 1 (fun z ↦ φ z t) := hφ_c1.comp (contDiff_id.prodMk contDiff_const)
    have hVt : ContDiff ℝ 1 (fun z ↦ ρ z t • u z t) :=
      hV_c1.comp (contDiff_id.prodMk contDiff_const)
    rw [integral_euclideanBox_mul_euclideanDiv_eq_neg_integral_inner_grad hab hφt hVt (hbdy t ht)]
    congr 1; exact setIntegral_congr_fun hK_meas fun y _ ↦ by rw [inner_smul_right]
  have htime_pt : ∀ y ∈ K,
      ∫ t in 0..T, φ y t * deriv (fun s ↦ ρ y s) t =
        (φ y T * ρ y T - φ y 0 * ρ y 0) - ∫ t in 0..T, ρ y t * deriv (fun s ↦ φ y s) t := by
    intro y _
    have hc1 : Continuous (fun t ↦ deriv (fun s ↦ φ y s) t * ρ y t) :=
      (hdφ_cont.comp (continuous_const.prodMk continuous_id)).mul
        (hρ_cont.comp (continuous_const.prodMk continuous_id))
    have hc2 : Continuous (fun t ↦ φ y t * deriv (fun s ↦ ρ y s) t) :=
      (hφ_cont.comp (continuous_const.prodMk continuous_id)).mul
        (hdρ_cont.comp (continuous_const.prodMk continuous_id))
    have hftc : ∫ t in 0..T,
        (deriv (fun s ↦ φ y s) t * ρ y t + φ y t * deriv (fun s ↦ ρ y s) t) =
        φ y T * ρ y T - φ y 0 * ρ y 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ φ y s * ρ y s)
        (fun t _ ↦ ?_) ((hc1.add hc2).intervalIntegrable 0 T)
      have hd1 : HasDerivAt (fun s ↦ φ y s) (deriv (fun s ↦ φ y s) t) t :=
        (hasDerivAt_time_slice_of_contDiff hφ_c1 y t).differentiableAt.hasDerivAt
      have hd2 : HasDerivAt (fun s ↦ ρ y s) (deriv (fun s ↦ ρ y s) t) t :=
        (hasDerivAt_time_slice_of_contDiff hρ_c1 y t).differentiableAt.hasDerivAt
      exact hd1.mul hd2
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable 0 T) (hc2.intervalIntegrable 0 T)]
      at hftc
    have hcomm : ∫ t in 0..T, deriv (fun s ↦ φ y s) t * ρ y t =
        ∫ t in 0..T, ρ y t * deriv (fun s ↦ φ y s) t :=
      intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
    linarith
  have htemporal :
      (∫ t in 0..T, ∫ y in K, φ y t * deriv (fun s ↦ ρ y s) t) =
        ((∫ y in K, φ y T * ρ y T) - (∫ y in K, φ y 0 * ρ y 0)) -
          ∫ t in 0..T, ∫ y in K, ρ y t * deriv (fun s ↦ φ y s) t := by
    rw [intervalIntegral_box_integral_swap (hφ_cont.mul hdρ_cont).continuousOn,
      setIntegral_congr_fun hK_meas htime_pt]
    have hiT : IntegrableOn (fun y ↦ φ y T * ρ y T) K volume :=
      integrableOn_box_slice_of_continuous (a := a) (b := b) (g := fun y t ↦ φ y t * ρ y t)
        (hφ_cont.mul hρ_cont) T
    have hi0 : IntegrableOn (fun y ↦ φ y 0 * ρ y 0) K volume :=
      integrableOn_box_slice_of_continuous (a := a) (b := b) (g := fun y t ↦ φ y t * ρ y t)
        (hφ_cont.mul hρ_cont) 0
    have hiT0 : IntegrableOn (fun y ↦ φ y T * ρ y T - φ y 0 * ρ y 0) K volume := hiT.sub hi0
    have hi_dt : IntegrableOn (fun y ↦ ∫ t in 0..T, ρ y t * deriv (fun s ↦ φ y s) t) K volume := by
      have hint_prod :
          IntegrableOn (Function.uncurry fun y t ↦ ρ y t * deriv (fun s ↦ φ y s) t)
            (K ×ˢ Set.uIcc 0 T) (volume.prod volume) :=
        (hρ_cont.mul hdφ_cont).continuousOn.integrableOn_compact (hK_comp.prod isCompact_uIcc)
      by_cases hT : 0 ≤ T
      · simp_rw [intervalIntegral.integral_of_le hT]
        have hsub' : K ×ˢ Set.Ioc 0 T ⊆ K ×ˢ Set.uIcc 0 T :=
          Set.prod_mono_right (Set.Ioc_subset_Icc_self.trans Set.Icc_subset_uIcc)
        have hp : Integrable (Function.uncurry fun y t ↦ ρ y t * deriv (fun s ↦ φ y s) t)
            ((volume.restrict K).prod (volume.restrict (Set.Ioc 0 T))) := by
          rw [Measure.prod_restrict]; exact (hint_prod.mono_set hsub').integrable
        exact hp.integral_prod_left
      · push Not at hT
        simp_rw [intervalIntegral.integral_of_ge hT.le]
        have hsub' : K ×ˢ Set.Ioc T 0 ⊆ K ×ˢ Set.uIcc 0 T :=
          Set.prod_mono_right
            (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_uIcc.trans (Set.uIcc_comm T 0).subset))
        have hp : Integrable (Function.uncurry fun y t ↦ ρ y t * deriv (fun s ↦ φ y s) t)
            ((volume.restrict K).prod (volume.restrict (Set.Ioc T 0))) := by
          rw [Measure.prod_restrict]; exact (hint_prod.mono_set hsub').integrable
        exact hp.integral_prod_left.neg
    rw [integral_sub hiT0 hi_dt, integral_sub hiT hi0,
      ← intervalIntegral_box_integral_swap (hρ_cont.mul hdφ_cont).continuousOn]
  have hc_kin : Continuous (Function.uncurry fun y t ↦ ρ y t * ‖u y t‖ ^ 2) :=
    hρ_cont.mul (hu_cont.norm.pow 2)
  have hc_dt : Continuous (Function.uncurry fun y t ↦ φ y t * deriv (fun s ↦ ρ y s) t) :=
    hφ_cont.mul hdρ_cont
  have hc_div : Continuous
      (Function.uncurry fun y t ↦ φ y t * euclideanDiv (fun z ↦ ρ z t • u z t) y) :=
    hφ_cont.mul hdivV_cont
  have hc_rdt : Continuous (Function.uncurry fun y t ↦ ρ y t * deriv (fun s ↦ φ y s) t) :=
    hρ_cont.mul hdφ_cont
  have hc_rgu : Continuous
      (Function.uncurry fun y t ↦ ρ y t * inner ℝ (gradient (fun z ↦ φ z t) y) (u y t)) :=
    hρ_cont.mul (hgradφ_cont.inner hu_cont)
  have hsplit1 :
      (∫ t in 0..T, ∫ y in euclideanBox a b,
        (ρ y t * ‖u y t‖ ^ 2 +
          φ y t * (deriv (fun s ↦ ρ y s) t + euclideanDiv (fun z ↦ ρ z t • u z t) y))) =
      (∫ t in 0..T, ∫ y in euclideanBox a b, ρ y t * ‖u y t‖ ^ 2) +
        (∫ t in 0..T, ∫ y in euclideanBox a b, φ y t * deriv (fun s ↦ ρ y s) t) +
        (∫ t in 0..T, ∫ y in euclideanBox a b,
          φ y t * euclideanDiv (fun z ↦ ρ z t • u z t) y) := by
    have h_in : ∀ t ∈ Set.uIcc 0 T,
        (∫ y in euclideanBox a b,
          (ρ y t * ‖u y t‖ ^ 2 +
            φ y t * (deriv (fun s ↦ ρ y s) t + euclideanDiv (fun z ↦ ρ z t • u z t) y))) =
        (∫ y in euclideanBox a b, ρ y t * ‖u y t‖ ^ 2) +
          (∫ y in euclideanBox a b, φ y t * deriv (fun s ↦ ρ y s) t) +
          (∫ y in euclideanBox a b, φ y t * euclideanDiv (fun z ↦ ρ z t • u z t) y) := by
      intro t _
      have hik := integrableOn_box_slice_of_continuous (a := a) (b := b) hc_kin t
      have hid := integrableOn_box_slice_of_continuous (a := a) (b := b) hc_dt t
      have hiv := integrableOn_box_slice_of_continuous (a := a) (b := b) hc_div t
      have hikd : IntegrableOn (fun y ↦ ρ y t * ‖u y t‖ ^ 2 + φ y t * deriv (fun s ↦ ρ y s) t)
          (euclideanBox a b) volume := hik.add hid
      have hpt : (fun y ↦ ρ y t * ‖u y t‖ ^ 2 +
            φ y t * (deriv (fun s ↦ ρ y s) t + euclideanDiv (fun z ↦ ρ z t • u z t) y)) =
          fun y ↦ (ρ y t * ‖u y t‖ ^ 2 + φ y t * deriv (fun s ↦ ρ y s) t) +
            φ y t * euclideanDiv (fun z ↦ ρ z t • u z t) y := funext fun y ↦ by ring
      rw [hpt, integral_add hikd hiv, integral_add hik hid]
    rw [intervalIntegral.integral_congr h_in,
      intervalIntegral.integral_add
        ((intervalIntegrable_box_integral_of_continuous hc_kin).add
          (intervalIntegrable_box_integral_of_continuous hc_dt))
        (intervalIntegrable_box_integral_of_continuous hc_div),
      intervalIntegral.integral_add
        (intervalIntegrable_box_integral_of_continuous hc_kin)
        (intervalIntegrable_box_integral_of_continuous hc_dt)]
  have hspatial_int :
      (∫ t in 0..T, ∫ y in euclideanBox a b, φ y t * euclideanDiv (fun z ↦ ρ z t • u z t) y) =
        -∫ t in 0..T, ∫ y in euclideanBox a b,
          ρ y t * inner ℝ (gradient (fun z ↦ φ z t) y) (u y t) := by
    rw [intervalIntegral.integral_congr hspatial, intervalIntegral.integral_neg]
  dsimp only [K] at htemporal
  rw [benamouBrenierLagrangian_def, hsplit1, htemporal, hspatial_int]
  conv_rhs =>
    pattern (∫ t in 0..T, _)
    rw [intervalIntegral.integral_congr fun t _ ↦ by
      conv_lhs =>
        arg 2; ext y
        rw [← density_mul_action_sub_eq_completed_square]]
    rw [intervalIntegral.integral_congr fun t _ ↦ by
      have hik := integrableOn_box_slice_of_continuous (a := a) (b := b) hc_kin t
      have hird := integrableOn_box_slice_of_continuous (a := a) (b := b) hc_rdt t
      have hirg := integrableOn_box_slice_of_continuous (a := a) (b := b) hc_rgu t
      have hikrd : IntegrableOn (fun y ↦ ρ y t * ‖u y t‖ ^ 2 - ρ y t * deriv (fun s ↦ φ y s) t)
          (euclideanBox a b) volume := hik.sub hird
      have hpt : (fun y ↦ ρ y t * (‖u y t‖ ^ 2 - deriv (fun s ↦ φ y s) t -
            inner ℝ (gradient (fun z ↦ φ z t) y) (u y t))) =
          fun y ↦ (ρ y t * ‖u y t‖ ^ 2 - ρ y t * deriv (fun s ↦ φ y s) t) -
            ρ y t * inner ℝ (gradient (fun z ↦ φ z t) y) (u y t) := funext fun y ↦ by ring
      rw [hpt, integral_sub hikrd hirg, integral_sub hik hird],
      intervalIntegral.integral_sub
        ((intervalIntegrable_box_integral_of_continuous hc_kin).sub
          (intervalIntegrable_box_integral_of_continuous hc_rdt))
        (intervalIntegrable_box_integral_of_continuous hc_rgu),
      intervalIntegral.integral_sub
        (intervalIntegrable_box_integral_of_continuous hc_kin)
        (intervalIntegrable_box_integral_of_continuous hc_rdt)]
  ring

/-- Specialization of `benamouBrenierLagrangian_eq_completed_square` under vanishing normal mass
flux `(ρ(y, t) • u(y, t))_j = 0` on all faces `y_j = a_j` or `y_j = b_j`. -/
theorem benamouBrenierLagrangian_eq_completed_square_of_normal_zero {a b : Fin d → ℝ}
    (hab : a ≤ b) {T : ℝ} {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hρ_c1 : ContDiff ℝ 1 (Function.uncurry ρ)) (hu_c1 : ContDiff ℝ 1 (Function.uncurry u))
    (hφ_c1 : ContDiff ℝ 1 (Function.uncurry φ))
    (hbdy : ∀ t ∈ Set.uIcc 0 T, ∀ j : Fin d, ∀ y ∈ euclideanBox a b,
      (y j = a j ∨ y j = b j) → (ρ y t • u y t) j = 0) :
    benamouBrenierLagrangian (euclideanBox a b) T ρ u φ =
      T * (∫ t in 0..T, ∫ y in euclideanBox a b,
        ρ y t * (‖u y t - (1 / 2 : ℝ) • gradient (fun z ↦ φ z t) y‖ ^ 2 -
          deriv (fun s ↦ φ y s) t - (1 / 4) * ‖gradient (fun z ↦ φ z t) y‖ ^ 2)) +
      T * ((∫ y in euclideanBox a b, φ y T * ρ y T) -
        (∫ y in euclideanBox a b, φ y 0 * ρ y 0)) :=
  benamouBrenierLagrangian_eq_completed_square hab hρ_c1 hu_c1 hφ_c1
    fun t ht j y hy hface ↦ by rw [hbdy t ht j y hy hface, mul_zero]

/-- Specialization of `benamouBrenierLagrangian_eq_completed_square` under vanishing boundary
density `ρ(y, t) = 0` on all faces (`arXiv:2607.07919`, Appendix A.1, line 523). -/
theorem benamouBrenierLagrangian_eq_completed_square_of_density_zero {a b : Fin d → ℝ}
    (hab : a ≤ b) {T : ℝ} {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hρ_c1 : ContDiff ℝ 1 (Function.uncurry ρ)) (hu_c1 : ContDiff ℝ 1 (Function.uncurry u))
    (hφ_c1 : ContDiff ℝ 1 (Function.uncurry φ))
    (hbdy : ∀ t ∈ Set.uIcc 0 T, ∀ j : Fin d, ∀ y ∈ euclideanBox a b,
      (y j = a j ∨ y j = b j) → ρ y t = 0) :
    benamouBrenierLagrangian (euclideanBox a b) T ρ u φ =
      T * (∫ t in 0..T, ∫ y in euclideanBox a b,
        ρ y t * (‖u y t - (1 / 2 : ℝ) • gradient (fun z ↦ φ z t) y‖ ^ 2 -
          deriv (fun s ↦ φ y s) t - (1 / 4) * ‖gradient (fun z ↦ φ z t) y‖ ^ 2)) +
      T * ((∫ y in euclideanBox a b, φ y T * ρ y T) -
        (∫ y in euclideanBox a b, φ y 0 * ρ y 0)) :=
  benamouBrenierLagrangian_eq_completed_square hab hρ_c1 hu_c1 hφ_c1
    fun t ht j y hy hface ↦ by simp [hbdy t ht j y hy hface]

/-- **Benamou--Brenier weak duality (`arXiv:2607.07919`, Appendix A.1, lines 532--543)**: for
any `C¹` continuity solution `(ρ, u)` with `0 ≤ ρ` on `euclideanBox a b × uIcc 0 T` (`0 ≤ T`),
vanishing normal boundary flux, and any `C¹` Hamilton--Jacobi subsolution `φ` satisfying
`∂_t φ + (1 / 4) ‖∇φ‖² ≤ 0`,
`T * ((∫_Ω φ(T) ρ(T) dy) - (∫_Ω φ(0) ρ(0) dy)) ≤ T * ∫_0^T ∫_Ω ρ ‖u‖² dy dt`. -/
theorem benamouBrenier_dual_le_primal {a b : Fin d → ℝ} (hab : a ≤ b) {T : ℝ} (hT : 0 ≤ T)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hρ_c1 : ContDiff ℝ 1 (Function.uncurry ρ)) (hu_c1 : ContDiff ℝ 1 (Function.uncurry u))
    (hφ_c1 : ContDiff ℝ 1 (Function.uncurry φ))
    (hρ_nonneg : ∀ y ∈ euclideanBox a b, ∀ t ∈ Set.uIcc 0 T, 0 ≤ ρ y t)
    (hcont : IsClassicalContinuitySolution (euclideanBox a b) (Set.uIcc 0 T) ρ u)
    (hbdy : ∀ t ∈ Set.uIcc 0 T, ∀ j : Fin d, ∀ y ∈ euclideanBox a b,
      (y j = a j ∨ y j = b j) → φ y t * (ρ y t • u y t) j = 0)
    (hhj : ∀ y ∈ euclideanBox a b, ∀ t ∈ Set.uIcc 0 T,
      deriv (fun s ↦ φ y s) t + (1 / 4 : ℝ) * ‖gradient (fun z ↦ φ z t) y‖ ^ 2 ≤ 0) :
    T * ((∫ y in euclideanBox a b, φ y T * ρ y T) -
        (∫ y in euclideanBox a b, φ y 0 * ρ y 0)) ≤
      T * ∫ t in 0..T, ∫ y in euclideanBox a b, ρ y t * ‖u y t‖ ^ 2 := by
  rw [← benamouBrenierLagrangian_eq_action_of_continuity (measurableSet_euclideanBox a b) φ hcont,
    benamouBrenierLagrangian_eq_completed_square hab hρ_c1 hu_c1 hφ_c1 hbdy]
  conv_lhs =>
    rw [← zero_add (T * ((∫ y in euclideanBox a b, φ y T * ρ y T) -
      (∫ y in euclideanBox a b, φ y 0 * ρ y 0)))]
  refine add_le_add ?_ (le_rfl : T * ((∫ y in euclideanBox a b, φ y T * ρ y T) -
    (∫ y in euclideanBox a b, φ y 0 * ρ y 0)) ≤ _)
  refine mul_nonneg hT (intervalIntegral.integral_nonneg hT fun t ht ↦ ?_)
  refine setIntegral_nonneg (measurableSet_euclideanBox a b) fun y hy ↦ ?_
  have hsq : 0 ≤ ‖u y t - (1 / 2 : ℝ) • gradient (fun z ↦ φ z t) y‖ ^ 2 := sq_nonneg _
  have hsub := hhj y hy t (Set.Icc_subset_uIcc ht)
  exact mul_nonneg (hρ_nonneg y hy t (Set.Icc_subset_uIcc ht)) (by linarith)

/-- **Strong duality attainment (`arXiv:2607.07919`, Appendix A.1, lines 532--535)**: when
`u(y, t) = (1 / 2) • ∇_y φ(y, t)` and `φ` solves `∂_t φ + (1 / 4) ‖∇φ‖² = 0` on
`euclideanBox a b × uIcc 0 T`, the dual objective equals the primal kinetic action. -/
theorem benamouBrenier_dual_eq_primal_of_hj {a b : Fin d → ℝ} (hab : a ≤ b) {T : ℝ}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hρ_c1 : ContDiff ℝ 1 (Function.uncurry ρ)) (hu_c1 : ContDiff ℝ 1 (Function.uncurry u))
    (hφ_c1 : ContDiff ℝ 1 (Function.uncurry φ))
    (hcont : IsClassicalContinuitySolution (euclideanBox a b) (Set.uIcc 0 T) ρ u)
    (hbdy : ∀ t ∈ Set.uIcc 0 T, ∀ j : Fin d, ∀ y ∈ euclideanBox a b,
      (y j = a j ∨ y j = b j) → φ y t * (ρ y t • u y t) j = 0)
    (hu_grad : ∀ y ∈ euclideanBox a b, ∀ t ∈ Set.uIcc 0 T,
      u y t = (1 / 2 : ℝ) • gradient (fun z ↦ φ z t) y)
    (hhj : ∀ y ∈ euclideanBox a b, ∀ t ∈ Set.uIcc 0 T,
      deriv (fun s ↦ φ y s) t + (1 / 4 : ℝ) * ‖gradient (fun z ↦ φ z t) y‖ ^ 2 = 0) :
    T * ((∫ y in euclideanBox a b, φ y T * ρ y T) -
        (∫ y in euclideanBox a b, φ y 0 * ρ y 0)) =
      T * ∫ t in 0..T, ∫ y in euclideanBox a b, ρ y t * ‖u y t‖ ^ 2 := by
  rw [← benamouBrenierLagrangian_eq_action_of_continuity (measurableSet_euclideanBox a b) φ hcont,
    benamouBrenierLagrangian_eq_completed_square hab hρ_c1 hu_c1 hφ_c1 hbdy]
  conv_rhs =>
    pattern (∫ t in 0..T, _)
    rw [intervalIntegral.integral_congr fun t ht ↦
        setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
          rw [hu_grad y hy t ht, sub_self, norm_zero, sq, mul_zero, zero_sub]
          have h0 := hhj y hy t ht
          have hsub :
              -deriv (fun s ↦ φ y s) t - (1 / 4 : ℝ) * ‖gradient (fun z ↦ φ z t) y‖ ^ 2 = 0 := by
            linarith
          rw [hsub, mul_zero],
      intervalIntegral.integral_zero]
  rw [mul_zero, zero_add]

/-- Time-rescaled scalar potential `φ_tilde(y, s) = φ(y, 2 * s)` (`arXiv:2607.07919`, Appendix
A.1, line 544). -/
def hamiltonJacobiTimeRescale (φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (s : ℝ) : ℝ := φ y (2 * s)

/-- Definitional formula for `hamiltonJacobiTimeRescale`. -/
theorem hamiltonJacobiTimeRescale_def (φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    hamiltonJacobiTimeRescale φ y s = φ y (2 * s) := by rfl

@[simp, grind =]
theorem hamiltonJacobiTimeRescale_apply (φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    hamiltonJacobiTimeRescale φ y s = φ y (2 * s) := by rfl

/-- **Hamilton--Jacobi time-rescaling equivalence (`arXiv:2607.07919`, Appendix A.1, lines
544--547)**: for `φ_tilde(y, s) = φ(y, 2 * s)`,
`∂_s φ_tilde(y, t) + (1 / 2) ‖∇_y φ_tilde(y, t)‖² = 2 * (∂_t φ(y, 2t) + (1 / 4) ‖∇_y φ(y, 2t)‖²)`,
so `φ_tilde` solves `∂_s φ_tilde + (1 / 2) ‖∇ φ_tilde‖² = 0` at `(y, t)` iff `φ` solves
`∂_t φ + (1 / 4) ‖∇ φ‖² = 0` at `(y, 2t)`. -/
theorem hamiltonJacobi_timeRescale_iff {φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {y : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hφ_diff : DifferentiableAt ℝ (fun s ↦ φ y s) (2 * t)) :
    (deriv (fun s ↦ hamiltonJacobiTimeRescale φ y s) t +
        (1 / 2) * ‖gradient (fun z ↦ hamiltonJacobiTimeRescale φ z t) y‖ ^ 2 =
      2 * (deriv (fun s ↦ φ y s) (2 * t) +
        (1 / 4) * ‖gradient (fun z ↦ φ z (2 * t)) y‖ ^ 2)) ∧
    (deriv (fun s ↦ hamiltonJacobiTimeRescale φ y s) t +
        (1 / 2) * ‖gradient (fun z ↦ hamiltonJacobiTimeRescale φ z t) y‖ ^ 2 = 0 ↔
      deriv (fun s ↦ φ y s) (2 * t) +
        (1 / 4) * ‖gradient (fun z ↦ φ z (2 * t)) y‖ ^ 2 = 0) := by
  have hd_comp : HasDerivAt (fun s ↦ hamiltonJacobiTimeRescale φ y s)
      (deriv (fun s ↦ φ y s) (2 * t) * 2) t :=
    hφ_diff.hasDerivAt.comp t (by simpa using (hasDerivAt_id t).const_mul 2)
  have hderiv_eq : deriv (fun s ↦ hamiltonJacobiTimeRescale φ y s) t =
      2 * deriv (fun s ↦ φ y s) (2 * t) := by rw [hd_comp.deriv, mul_comm]
  have hid : deriv (fun s ↦ hamiltonJacobiTimeRescale φ y s) t +
      (1 / 2) * ‖gradient (fun z ↦ hamiltonJacobiTimeRescale φ z t) y‖ ^ 2 =
      2 * (deriv (fun s ↦ φ y s) (2 * t) +
        (1 / 4) * ‖gradient (fun z ↦ φ z (2 * t)) y‖ ^ 2) := by
    simp only [hamiltonJacobiTimeRescale_def] at hderiv_eq ⊢; rw [hderiv_eq]; ring
  refine ⟨hid, ?_⟩
  rw [hid]; exact ⟨fun h ↦ by linarith, fun h ↦ by rw [h, mul_zero]⟩

/-- **Factor-of-`1 / 2` bound for the printed Hamilton--Jacobi constraint (`arXiv:2607.07919`,
Section 1, lines 89--95)**: if `ψ` solves the printed Hamilton--Jacobi inequality
`∂_t ψ + (1 / 2) ‖∇ψ‖² ≤ 0` on `[0, T]` (`0 ≤ T`), then `φ := 2 • ψ` solves
`∂_t φ + (1 / 4) ‖∇φ‖² ≤ 0`, so the unrescaled dual functional evaluated at `ψ` is bounded by
`(1 / 2)` of the Benamou--Brenier kinetic action. -/
theorem benamouBrenier_printed_hj_half_dual_le_primal {a b : Fin d → ℝ} (hab : a ≤ b)
    {T : ℝ} (hT : 0 ≤ T) {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hρ_c1 : ContDiff ℝ 1 (Function.uncurry ρ)) (hu_c1 : ContDiff ℝ 1 (Function.uncurry u))
    (hψ_c1 : ContDiff ℝ 1 (Function.uncurry ψ))
    (hρ_nonneg : ∀ y ∈ euclideanBox a b, ∀ t ∈ Set.uIcc 0 T, 0 ≤ ρ y t)
    (hcont : IsClassicalContinuitySolution (euclideanBox a b) (Set.uIcc 0 T) ρ u)
    (hbdy : ∀ t ∈ Set.uIcc 0 T, ∀ j : Fin d, ∀ y ∈ euclideanBox a b,
      (y j = a j ∨ y j = b j) → ψ y t * (ρ y t • u y t) j = 0)
    (hhj_printed : ∀ y ∈ euclideanBox a b, ∀ t ∈ Set.uIcc 0 T,
      deriv (fun s ↦ ψ y s) t + (1 / 2) * ‖gradient (fun z ↦ ψ z t) y‖ ^ 2 ≤ 0) :
    T * ((∫ y in euclideanBox a b, ψ y T * ρ y T) -
        (∫ y in euclideanBox a b, ψ y 0 * ρ y 0)) ≤
      (1 / 2) * (T * ∫ t in 0..T, ∫ y in euclideanBox a b, ρ y t * ‖u y t‖ ^ 2) := by
  let φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun y t ↦ 2 * ψ y t
  have hφ_c1 : ContDiff ℝ 1 (Function.uncurry φ) := contDiff_const.mul hψ_c1
  have hbdy_φ : ∀ t ∈ Set.uIcc 0 T, ∀ j : Fin d, ∀ y ∈ euclideanBox a b,
      (y j = a j ∨ y j = b j) → φ y t * (ρ y t • u y t) j = 0 := fun t ht j y hy hface ↦ by
    simp only [φ, mul_assoc]; rw [hbdy t ht j y hy hface, mul_zero]
  have hhj_φ : ∀ y ∈ euclideanBox a b, ∀ t ∈ Set.uIcc 0 T,
      deriv (fun s ↦ φ y s) t + (1 / 4 : ℝ) * ‖gradient (fun z ↦ φ z t) y‖ ^ 2 ≤ 0 := by
    intro y hy t ht
    have hd_ψ : HasDerivAt (fun s ↦ ψ y s) (deriv (fun s ↦ ψ y s) t) t :=
      (hasDerivAt_time_slice_of_contDiff hψ_c1 y t).differentiableAt.hasDerivAt
    have hd_φ : deriv (fun s ↦ φ y s) t = 2 * deriv (fun s ↦ ψ y s) t := (hd_ψ.const_mul 2).deriv
    have hgrad_φ : gradient (fun z ↦ φ z t) y = (2 : ℝ) • gradient (fun z ↦ ψ z t) y := by
      ext j
      have hf : fderiv ℝ (fun z ↦ φ z t) y = (2 : ℝ) • fderiv ℝ (fun z ↦ ψ z t) y :=
        congrFun (fderiv_const_smul_field (2 : ℝ)) y
      simp [gradient, hf]
    rw [hd_φ, hgrad_φ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have h0 := hhj_printed y hy t ht; linarith
  have hweak := benamouBrenier_dual_le_primal hab hT hρ_c1 hu_c1 hφ_c1 hρ_nonneg hcont hbdy_φ hhj_φ
  have hT_int : ∫ y in euclideanBox a b, φ y T * ρ y T =
      2 * ∫ y in euclideanBox a b, ψ y T * ρ y T := by
    simp_rw [φ, mul_assoc]; exact integral_const_mul 2 _
  have h0_int : ∫ y in euclideanBox a b, φ y 0 * ρ y 0 =
      2 * ∫ y in euclideanBox a b, ψ y 0 * ρ y 0 := by
    simp_rw [φ, mul_assoc]; exact integral_const_mul 2 _
  rw [hT_int, h0_int] at hweak; linarith

end BenamouBrenierDuality

/-! ### 4. Compactly Supported `C¹` Witness and Sharp Factor-of-`1 / 2` Counterexample -/

section NonVacuityAndPrintedCounterexample

/-- Compactly supported `C¹` polynomial bump function `b(s) = (1 - s²)²` on `[-1, 1]` and `0`
outside `[-1, 1]`. -/
noncomputable def compactBump1D (s : ℝ) : ℝ := if |s| ≤ 1 then (1 - s ^ 2) ^ 2 else 0

/-- Definitional formula for `compactBump1D`. -/
theorem compactBump1D_def (s : ℝ) :
    compactBump1D s = if |s| ≤ 1 then (1 - s ^ 2) ^ 2 else 0 := by rfl

/-- `compactBump1D` is nonnegative everywhere. -/
theorem compactBump1D_nonneg (s : ℝ) : 0 ≤ compactBump1D s := by
  rw [compactBump1D_def]; split_ifs <;> positivity

/-- `compactBump1D s = 0` whenever `1 ≤ |s|`. -/
theorem compactBump1D_eq_zero_of_one_le_abs {s : ℝ} (hs : 1 ≤ |s|) : compactBump1D s = 0 := by
  rw [compactBump1D_def]; split_ifs with h
  · have hsq : s ^ 2 = 1 := by rw [← sq_abs, le_antisymm h hs, one_pow]
    rw [hsq, sub_self, zero_pow (by norm_num)]
  · rfl

private lemma intervalIntegral_eq_zero_of_forall {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.uIcc a b, f x = 0) : ∫ x in a..b, f x = 0 := by
  rw [intervalIntegral.integral_of_le hab]
  exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
    hf x (Set.Icc_subset_uIcc (Set.Ioc_subset_Icc_self hx))

private lemma hasDerivAt_compactBump1D (s : ℝ) :
    HasDerivAt compactBump1D (if |s| ≤ 1 then -4 * s * (1 - s ^ 2) else 0) s := by
  rcases lt_trichotomy |s| 1 with hlt | heq | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
    have hev : compactBump1D =ᶠ[𝓝 s] fun x ↦ (1 - x ^ 2) ^ 2 := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hlt] with x hx
      simp [compactBump1D_def, hx.le]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    convert (((hasDerivAt_pow 2 s).const_sub 1).pow 2) using 1; ring
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd heq.le h]
    have hsq : s ^ 2 = 1 := by rw [← sq_abs, heq, one_pow]
    have h0 : -4 * s * (1 - s ^ 2) = 0 := by rw [hsq]; ring
    rw [h0, hasDerivAt_iff_isLittleO_nhds_zero]
    have hs_val : compactBump1D s = 0 := compactBump1D_eq_zero_of_one_le_abs heq.ge
    have hbound : ∀ h : ℝ, ‖compactBump1D (s + h) - compactBump1D s - h • (0 : ℝ)‖ ≤
        (|h| * (2 * |s| + |h|) ^ 2) * ‖h‖ := by
      intro h
      rw [hs_val, smul_zero, sub_zero, sub_zero, Real.norm_eq_abs,
        abs_of_nonneg (compactBump1D_nonneg _), Real.norm_eq_abs, compactBump1D_def]
      split_ifs with hh
      · have hdiff : 1 - (s + h) ^ 2 = -h * (2 * s + h) := by linear_combination -hsq
        have hsq_eq : (-h * (2 * s + h)) ^ 2 = (|h| * (2 * s + h) ^ 2) * |h| := by
          calc (-h * (2 * s + h)) ^ 2 = h ^ 2 * (2 * s + h) ^ 2 := by ring
            _ = |h| ^ 2 * (2 * s + h) ^ 2 := by rw [sq_abs]
            _ = (|h| * (2 * s + h) ^ 2) * |h| := by ring
        rw [hdiff, hsq_eq]
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ?_ (abs_nonneg h)) (abs_nonneg h)
        have habs_le : |2 * s + h| ≤ 2 * |s| + |h| :=
          (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos (by norm_num)])
        calc (2 * s + h) ^ 2 = |2 * s + h| ^ 2 := (sq_abs _).symm
          _ ≤ (2 * |s| + |h|) ^ 2 := sq_le_sq.mpr (by
              rw [abs_of_nonneg (abs_nonneg _),
                abs_of_nonneg (add_nonneg (mul_nonneg (by norm_num) (abs_nonneg s)) (abs_nonneg h))]
              exact habs_le)
      · positivity
    refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
    have hcont_g : Continuous (fun h : ℝ ↦ |h| * (2 * |s| + |h|) ^ 2) :=
      continuous_abs.mul ((continuous_const.add continuous_abs).pow 2)
    filter_upwards [(hcont_g.tendsto 0).eventually (gt_mem_nhds (by simpa using hε))] with h hh
    exact (hbound h).trans (mul_le_mul_of_nonneg_right hh.le (norm_nonneg h))
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)]
    have hev : compactBump1D =ᶠ[𝓝 s] fun _ ↦ 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with x hx
      simp [compactBump1D_def, not_le.mpr hx]
    exact (hasDerivAt_const s 0).congr_of_eventuallyEq hev

/-- `compactBump1D` is continuously differentiable (`C¹`) on `ℝ`. -/
theorem contDiff_compactBump1D : ContDiff ℝ 1 compactBump1D := by
  let g : ℝ → ℝ := fun s ↦ if |s| ≤ 1 then -4 * s * (1 - s ^ 2) else 0
  have hg_cont : Continuous g := by
    have h1 : IsClosed {s : ℝ | |s| ≤ 1} := isClosed_le continuous_abs continuous_const
    have h2 : IsClosed {s : ℝ | 1 ≤ |s|} := isClosed_le continuous_const continuous_abs
    refine continuous_iff_isClosed.mpr fun U hU ↦ ?_
    have hpre : g ⁻¹' U = ({s : ℝ | |s| ≤ 1} ∩ ((fun s ↦ -4 * s * (1 - s ^ 2)) ⁻¹' U)) ∪
        ({s : ℝ | 1 ≤ |s|} ∩ ((fun _ : ℝ ↦ (0 : ℝ)) ⁻¹' U)) := by
      ext s; simp only [mem_preimage, mem_union, mem_inter_iff, mem_ofPred_eq, g]
      rcases lt_trichotomy |s| 1 with hlt | heq | hgt
      · simp [hlt.le, not_le.mpr hlt]
      · have hsq : s ^ 2 = 1 := by rw [← sq_abs, heq, one_pow]
        have hzero : -4 * s * (1 - s ^ 2) = 0 := by rw [hsq]; ring
        rw [hzero]; simp [heq.le]
      · simp [not_le.mpr hgt, hgt.le]
    rw [hpre]
    exact (h1.inter (hU.preimage (by fun_prop))).union (h2.inter (hU.preimage continuous_const))
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_compactBump1D s).differentiableAt, ?_⟩
  have heq : deriv compactBump1D = g := funext fun s ↦ (hasDerivAt_compactBump1D s).deriv
  rwa [heq]

/-- Integral of `compactBump1D` over `[-4, 4]` equals `16 / 15`. -/
theorem integral_compactBump1D_negFour_four :
    ∫ s in (-4 : ℝ)..4, compactBump1D s = 16 / 15 := by
  have hcont := contDiff_compactBump1D.continuous
  have h_split1 : ∫ s in (-4 : ℝ)..4, compactBump1D s =
      (∫ s in (-4 : ℝ)..(-1), compactBump1D s) + ∫ s in (-1 : ℝ)..4, compactBump1D s :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have h_split2 : ∫ s in (-1 : ℝ)..4, compactBump1D s =
      (∫ s in (-1 : ℝ)..1, compactBump1D s) + ∫ s in (1 : ℝ)..4, compactBump1D s :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have h_left : ∫ s in (-4 : ℝ)..(-1), compactBump1D s = 0 := by
    refine intervalIntegral_eq_zero_of_forall (by norm_num) fun s hs ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hs
    exact compactBump1D_eq_zero_of_one_le_abs (le_abs.mpr (Or.inr (by linarith [hs.2])))
  have h_right : ∫ s in (1 : ℝ)..4, compactBump1D s = 0 := by
    refine intervalIntegral_eq_zero_of_forall (by norm_num) fun s hs ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hs
    exact compactBump1D_eq_zero_of_one_le_abs (le_abs.mpr (Or.inl hs.1))
  have h_mid : ∫ s in (-1 : ℝ)..1, compactBump1D s = 16 / 15 := by
    have heq : ∫ s in (-1 : ℝ)..1, compactBump1D s = ∫ s in (-1 : ℝ)..1, (1 - s ^ 2) ^ 2 := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hs
      simp [compactBump1D_def, abs_le.mpr ⟨hs.1, hs.2⟩]
    rw [heq]
    have hftc : ∫ s in (-1 : ℝ)..1, (1 - s ^ 2) ^ 2 =
        ((1 : ℝ) - (2 / 3) * (1 : ℝ) ^ 3 + (1 / 5) * (1 : ℝ) ^ 5) -
        ((-1 : ℝ) - (2 / 3) * (-1 : ℝ) ^ 3 + (1 / 5) * (-1 : ℝ) ^ 5) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ ↦ s - (2 / 3) * s ^ 3 + (1 / 5) * s ^ 5) (fun s _ ↦ ?_)
        ((by fun_prop : Continuous fun s : ℝ ↦ (1 - s ^ 2) ^ 2).intervalIntegrable _ _)
      exact (((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).const_mul (2 / 3))).add
        ((hasDerivAt_pow 5 s).const_mul (1 / 5))).congr_deriv (by ring)
    rw [hftc]; norm_num
  rw [h_split1, h_split2, h_left, h_mid, h_right]; ring

/-- Normalized `1D` translating bump density `ρ(y, t) = (15 / 16) * compactBump1D (y 0 - t)`. -/
noncomputable def translatingBumpDensity1D (y : EuclideanSpace ℝ (Fin 1)) (t : ℝ) : ℝ :=
  (15 / 16 : ℝ) * compactBump1D (y 0 - t)

/-- Definitional formula for `translatingBumpDensity1D`. -/
theorem translatingBumpDensity1D_def (y : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    translatingBumpDensity1D y t = (15 / 16 : ℝ) * compactBump1D (y 0 - t) := by rfl

/-- **Intended-domain non-vacuity and sharp factor-of-`1 / 2` witness**: on the
box `Ω = [-4, 4] ⊆ EuclideanSpace ℝ (Fin 1)` over `[0, 1]` with unit translation velocity
`v = single 0 1`, `translatingBumpDensity1D` is a compactly supported `C¹` continuity solution
vanishing on `∂Ω` with unit total mass and Benamou--Brenier action `1`; the true dual potential
`φ(y, t) = 2 ⟨v, y⟩ - ‖v‖² t` solves `∂_t φ + (1 / 4) ‖∇φ‖² = 0` and attains `1`, whereas
`ψ(y, t) = ⟨v, y⟩ - (1 / 2) ‖v‖² t` solves the printed Hamilton--Jacobi equation
`∂_t ψ + (1 / 2) ‖∇ψ‖² = 0` (`ws-m3as.tex`, line 94) and attains `1 / 2` (half of the primal
cost `1`). -/
theorem nonvacuity_translatingBumpDuality :
    let a : Fin 1 → ℝ := fun _ ↦ -4
    let b : Fin 1 → ℝ := fun _ ↦ 4
    let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let u : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ v
    let φ : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun y t ↦ 2 * inner ℝ v y - ‖v‖ ^ 2 * t
    let ψ : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun y t ↦ inner ℝ v y - (1 / 2) * ‖v‖ ^ 2 * t
    IsClassicalContinuitySolution (euclideanBox a b) (Set.uIcc 0 1) translatingBumpDensity1D u ∧
    (∀ t ∈ Set.uIcc 0 1, ∀ j : Fin 1, ∀ y ∈ euclideanBox a b,
      (y j = a j ∨ y j = b j) → translatingBumpDensity1D y t = 0) ∧
    (∀ t ∈ Set.uIcc 0 1, ∫ y in euclideanBox a b, translatingBumpDensity1D y t = 1) ∧
    (1 * ∫ t in (0 : ℝ)..1, ∫ y in euclideanBox a b,
      translatingBumpDensity1D y t * ‖u y t‖ ^ 2 = 1) ∧
    (∀ y t, deriv (fun s ↦ φ y s) t + (1 / 4) * ‖gradient (fun z ↦ φ z t) y‖ ^ 2 = 0) ∧
    (1 * ((∫ y in euclideanBox a b, φ y 1 * translatingBumpDensity1D y 1) -
      (∫ y in euclideanBox a b, φ y 0 * translatingBumpDensity1D y 0)) = 1) ∧
    (∀ y t, deriv (fun s ↦ ψ y s) t + (1 / 2) * ‖gradient (fun z ↦ ψ z t) y‖ ^ 2 = 0) ∧
    (1 * ((∫ y in euclideanBox a b, ψ y 1 * translatingBumpDensity1D y 1) -
      (∫ y in euclideanBox a b, ψ y 0 * translatingBumpDensity1D y 0)) = 1 / 2) := by
  intro a b v u φ ψ
  have hv_norm : ‖v‖ ^ 2 = 1 := by simp [v]
  have hint_box : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      ∫ y in euclideanBox a b, translatingBumpDensity1D y t = 1 := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    let e := EuclideanSpace.equiv (Fin 1) ℝ
    let u1 := MeasurableEquiv.funUnique (Fin 1) ℝ
    have hcomp_vol : MeasurePreserving (u1 ∘ e) volume volume :=
      (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
    have hcomp_emb : MeasurableEmbedding (u1 ∘ e) :=
      u1.measurableEmbedding.comp e.toHomeomorph.measurableEmbedding
    have hpre : (u1 ∘ e) ⁻¹' Set.Icc (-4 : ℝ) 4 = euclideanBox a b := by
      ext y; simp [u1, e, a, b, mem_euclideanBox_iff]
    have hvol_eq : ∫ y in euclideanBox a b, translatingBumpDensity1D y t =
        ∫ s in Set.Icc (-4 : ℝ) 4, (15 / 16 : ℝ) * compactBump1D (s - t) := by
      rw [← hpre, ← hcomp_vol.setIntegral_preimage_emb hcomp_emb]
      exact setIntegral_congr_fun (hpre ▸ measurableSet_euclideanBox a b) fun _ _ ↦ rfl
    rw [hvol_eq, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-4 : ℝ) ≤ 4),
      intervalIntegral.integral_const_mul]
    have hshift : ∫ s in (-4 : ℝ)..4, compactBump1D (s - t) =
        ∫ s in (-4 : ℝ)..4, compactBump1D s := by
      rw [intervalIntegral.integral_comp_sub_right compactBump1D t]
      have hcont := contDiff_compactBump1D.continuous
      have h1 : ∫ s in (-4 - t)..(4 - t), compactBump1D s =
          (∫ s in (-4 - t)..(-4), compactBump1D s) + ∫ s in (-4 : ℝ)..(4 - t), compactBump1D s :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
      have h2 : ∫ s in (-4 : ℝ)..4, compactBump1D s =
          (∫ s in (-4 : ℝ)..(4 - t), compactBump1D s) + ∫ s in (4 - t)..4, compactBump1D s :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
      have hl : ∫ s in (-4 - t)..(-4), compactBump1D s = 0 := by
        refine intervalIntegral_eq_zero_of_forall (by linarith [ht.1]) fun s hs ↦ ?_
        rw [Set.uIcc_of_le (by linarith [ht.1])] at hs
        exact compactBump1D_eq_zero_of_one_le_abs (le_abs.mpr (Or.inr (by linarith [hs.2])))
      have hr : ∫ s in (4 - t)..4, compactBump1D s = 0 := by
        refine intervalIntegral_eq_zero_of_forall (by linarith [ht.1]) fun s hs ↦ ?_
        rw [Set.uIcc_of_le (by linarith [ht.1])] at hs
        exact compactBump1D_eq_zero_of_one_le_abs (le_abs.mpr (Or.inl (by linarith [hs.1, ht.2])))
      linarith
    rw [hshift, integral_compactBump1D_negFour_four]; norm_num
  have hρ_c1 : ContDiff ℝ 1 (Function.uncurry translatingBumpDensity1D) :=
    contDiff_const.mul (contDiff_compactBump1D.comp
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_fst).sub contDiff_snd))
  have hbdy_zero : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ∀ j : Fin 1, ∀ y ∈ euclideanBox a b,
      (y j = a j ∨ y j = b j) → translatingBumpDensity1D y t = 0 := by
    intro t ht j y _ hface
    rw [Set.uIcc_of_le (by norm_num)] at ht
    fin_cases j
    rcases hface with hy | hy
    · have hy0 : y 0 = -4 := hy
      have h1 : 1 ≤ |y 0 - t| := le_abs.mpr (Or.inr (by linarith [ht.1]))
      simp [translatingBumpDensity1D_def, compactBump1D_eq_zero_of_one_le_abs h1]
    · have hy0 : y 0 = 4 := hy
      have h1 : 1 ≤ |y 0 - t| := le_abs.mpr (Or.inl (by linarith [ht.2]))
      simp [translatingBumpDensity1D_def, compactBump1D_eq_zero_of_one_le_abs h1]
  have hcont_sol :
      IsClassicalContinuitySolution (euclideanBox a b) (Set.uIcc 0 1)
        translatingBumpDensity1D u := by
    rw [isClassicalContinuitySolution_iff]
    intro y _ t _
    have hdt : HasDerivAt (fun s ↦ translatingBumpDensity1D y s)
        ((15 / 16 : ℝ) * (deriv compactBump1D (y 0 - t) * (-1))) t :=
      ((contDiff_compactBump1D.differentiable one_ne_zero (y 0 - t)).hasDerivAt.comp t
        (by simpa using (hasDerivAt_id t).const_sub (y 0))).const_mul (15 / 16)
    have hdiv : euclideanDiv (fun z ↦ translatingBumpDensity1D z t • u z t) y =
        (15 / 16 : ℝ) * deriv compactBump1D (y 0 - t) := by
      rw [euclideanDiv_eq_sum_fderiv, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      have hcoord : HasDerivAt (fun s : ℝ ↦
          (translatingBumpDensity1D (y + s • EuclideanSpace.single 0 1) t • v) 0)
          ((15 / 16 : ℝ) * deriv compactBump1D (y 0 - t)) 0 := by
        have harg : (fun s : ℝ ↦
            (translatingBumpDensity1D (y + s • EuclideanSpace.single 0 1) t • v) 0) =
            fun s ↦ (15 / 16 : ℝ) * compactBump1D (y 0 - t + s) := by
          ext s; simp [translatingBumpDensity1D_def, v]; ring_nf
        rw [harg]
        have hd_in : HasDerivAt (fun s : ℝ ↦ y 0 - t + s) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add (y 0 - t)
        simpa using ((contDiff_compactBump1D.differentiable one_ne_zero
          (y 0 - t + 0)).hasDerivAt.comp 0 hd_in).const_mul (15 / 16)
      have hVt : ContDiff ℝ 1 (fun z ↦ translatingBumpDensity1D z t • u z t) :=
        (hρ_c1.comp (contDiff_id.prodMk contDiff_const)).smul contDiff_const
      have hline : HasDerivAt (fun s : ℝ ↦ y + s • EuclideanSpace.single (0 : Fin 1) 1)
          (EuclideanSpace.single 0 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single (0 : Fin 1) 1)).const_add y
      have hcomp_line : HasDerivAt (fun s : ℝ ↦
          translatingBumpDensity1D (y + s • EuclideanSpace.single 0 1) t • v)
          (fderiv ℝ (fun z ↦ translatingBumpDensity1D z t • u z t) y
            (EuclideanSpace.single 0 1)) 0 := by
        simpa [u, Function.comp_def] using
          (hVt.differentiable one_ne_zero y).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
      have hproj : ((fderiv ℝ (fun z ↦ translatingBumpDensity1D z t • u z t) y)
          (EuclideanSpace.single 0 1)) 0 =
          deriv (fun s : ℝ ↦
            (translatingBumpDensity1D (y + s • EuclideanSpace.single 0 1) t • v) 0) 0 :=
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.comp_hasDerivAt 0
          hcomp_line).deriv).symm
      rw [hproj, hcoord.deriv]
    rw [hdt.deriv, hdiv]; ring
  have hdual_v :
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm (innerSL ℝ v) = v := by
    refine ext_inner_right ℝ fun _ ↦ ?_; rw [InnerProductSpace.toDual_symm_apply]; rfl
  have hgrad_ψ : ∀ y t, gradient (fun z ↦ ψ z t) y = v := fun y t ↦ by
    have hf : HasFDerivAt (fun z ↦ ψ z t) (innerSL ℝ v) y :=
      (innerSL ℝ v).hasFDerivAt.sub_const ((1 / 2) * ‖v‖ ^ 2 * t)
    rw [gradient, hf.fderiv, hdual_v]
  have hgrad_φ : ∀ y t, gradient (fun z ↦ φ z t) y = (2 : ℝ) • v := fun y t ↦ by
    have hf : HasFDerivAt (fun z ↦ φ z t) ((2 : ℝ) • innerSL ℝ v) y :=
      ((innerSL ℝ v).hasFDerivAt.const_mul 2).sub_const (‖v‖ ^ 2 * t)
    rw [gradient, hf.fderiv, map_smul, hdual_v]
  have hhj_ψ : ∀ y t,
      deriv (fun s ↦ ψ y s) t + (1 / 2) * ‖gradient (fun z ↦ ψ z t) y‖ ^ 2 = 0 := fun y t ↦ by
    have hd : HasDerivAt (fun s ↦ ψ y s) (-((1 / 2) * ‖v‖ ^ 2)) t := by
      simpa [ψ] using (((hasDerivAt_id t).const_mul ((1 / 2) * ‖v‖ ^ 2)).const_sub (inner ℝ v y))
    rw [hd.deriv, hgrad_ψ]; ring
  have hhj_φ : ∀ y t,
      deriv (fun s ↦ φ y s) t + (1 / 4) * ‖gradient (fun z ↦ φ z t) y‖ ^ 2 = 0 := fun y t ↦ by
    have hd : HasDerivAt (fun s ↦ φ y s) (-(‖v‖ ^ 2)) t := by
      simpa [φ] using (((hasDerivAt_id t).const_mul (‖v‖ ^ 2)).const_sub (2 * inner ℝ v y))
    rw [hd.deriv, hgrad_φ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hprimal :
      1 * ∫ t in (0 : ℝ)..1, ∫ y in euclideanBox a b,
        translatingBumpDensity1D y t * ‖u y t‖ ^ 2 = 1 := by
    have h_inner : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        (∫ y in euclideanBox a b, translatingBumpDensity1D y t * ‖u y t‖ ^ 2) = 1 := fun t ht ↦ by
      simp only [u, hv_norm, mul_one]; exact hint_box t ht
    rw [one_mul, intervalIntegral.integral_congr h_inner, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_one]
  have hu_c1 : ContDiff ℝ 1 (Function.uncurry u) := contDiff_const
  have hψ_c1 : ContDiff ℝ 1 (Function.uncurry ψ) :=
    ((innerSL ℝ v).contDiff.comp contDiff_fst).sub (contDiff_const.mul contDiff_snd)
  have hφ_c1 : ContDiff ℝ 1 (Function.uncurry φ) :=
    (contDiff_const.mul ((innerSL ℝ v).contDiff.comp contDiff_fst)).sub
      (contDiff_const.mul contDiff_snd)
  have hψ_val :
      1 * ((∫ y in euclideanBox a b, ψ y 1 * translatingBumpDensity1D y 1) -
        (∫ y in euclideanBox a b, ψ y 0 * translatingBumpDensity1D y 0)) = 1 / 2 := by
    have heq := benamouBrenierLagrangian_eq_completed_square (T := (1 : ℝ))
      (by intro j; norm_num [a, b] : a ≤ b) hρ_c1 hu_c1 hψ_c1
      (fun t ht j y hy hface ↦ by simp [hbdy_zero t ht j y hy hface])
    rw [← benamouBrenierLagrangian_eq_action_of_continuity (T := (1 : ℝ))
      (measurableSet_euclideanBox a b) ψ hcont_sol, heq] at hprimal
    conv_lhs at hprimal =>
      pattern (∫ t in (0 : ℝ)..1, _)
      rw [intervalIntegral.integral_congr fun t _ ↦ by
        conv_lhs =>
          arg 2; ext y
          rw [← density_mul_action_sub_eq_completed_square]]
      rw [intervalIntegral.integral_congr fun t ht ↦ by
          have hpt : ∀ y ∈ euclideanBox a b,
              translatingBumpDensity1D y t *
                (‖u y t‖ ^ 2 - deriv (fun s ↦ ψ y s) t -
                  inner ℝ (gradient (fun z ↦ ψ z t) y) (u y t)) =
                translatingBumpDensity1D y t * (1 / 2) := fun y _ ↦ by
            have h0 := hhj_ψ y t; rw [hgrad_ψ] at h0 ⊢
            have hinner : inner ℝ v v = 1 := by
              rw [real_inner_self_eq_norm_sq, hv_norm]
            simp only [u, hinner, hv_norm]; congr 1; linarith
          rw [setIntegral_congr_fun (measurableSet_euclideanBox a b) hpt, integral_mul_const,
            hint_box t ht, one_mul],
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    linarith
  have hφ_val :
      1 * ((∫ y in euclideanBox a b, φ y 1 * translatingBumpDensity1D y 1) -
        (∫ y in euclideanBox a b, φ y 0 * translatingBumpDensity1D y 0)) = 1 := by
    have heq := benamouBrenier_dual_eq_primal_of_hj
      (by intro j; norm_num [a, b] : a ≤ b) hρ_c1 hu_c1 hφ_c1 hcont_sol
      (fun t ht j y hy hface ↦ by simp [hbdy_zero t ht j y hy hface])
      (fun y _ t _ ↦ by rw [hgrad_φ]; simp [u]) (fun y _ t _ ↦ hhj_φ y t)
    linarith
  exact ⟨hcont_sol, hbdy_zero, hint_box, hprimal, hhj_φ, hφ_val, hhj_ψ, hψ_val⟩
end NonVacuityAndPrintedCounterexample
end Papers.arxiv_2607_07919
