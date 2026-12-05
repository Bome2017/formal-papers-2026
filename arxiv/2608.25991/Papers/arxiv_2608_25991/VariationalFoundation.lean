module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huilong Ren, "Plasticity as Directional
   Stationarity: Yielding, Flow, and Hardening from One Functional", arXiv:2608.25991 (v1),
   https://arxiv.org/abs/2608.25991v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Complementarity.Basic
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2608_25991.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Directional Stationarity from One Generating Functional

Variational foundation for rate-independent small-strain plasticity from directional
stationarity of a single generating functional over one-sided admissible plastic paths,
formalizing Sections 2.1--2.3 of Huilong Ren (`arXiv:2608.25991v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_25991.scalarEquilibriumVar`,
  `Papers.arxiv_2608_25991.hasDerivAt_scalarFunctional`,
  `Papers.arxiv_2608_25991.scalar_plastic_variation_along_tangent`,
  `Papers.arxiv_2608_25991.isScalarKKT_iff_variational`,
  `Papers.arxiv_2608_25991.scalar_kkt_of_integral_variational`,
  `Papers.arxiv_2608_25991.hasDerivAt_scalarMixedYield_branch`,
  `Papers.arxiv_2608_25991.scalar_active_loading_multiplier`,
  `Papers.arxiv_2608_25991.isScalarKKT_unloading_iff`: one-dimensional Gâteaux first
  variation, directional path reduction, pointwise and integral KKT characterizations,
  mixed-hardening forces, and explicit elastoplastic branch multiplier formulas.
- `Papers.arxiv_2608_25991.convex_admissiblePlasticCone`,
  `Papers.arxiv_2608_25991.hasGradientAt_quadraticTensorEnergy`,
  `Papers.arxiv_2608_25991.continuumStrainField_add_smul`,
  `Papers.arxiv_2608_25991.continuumEquilibriumVar`,
  `Papers.arxiv_2608_25991.hasDerivAt_singleMechFunctional`,
  `Papers.arxiv_2608_25991.continuum_weak_equilibrium_iff`,
  `Papers.arxiv_2608_25991.continuum_plastic_variation_along_tangent`: convex cone properties
  of admissible plastic directions, tensorial quadratic energy gradients, continuum Gâteaux
  first variation, weak equilibrium, and single-mechanism reduced driving force.
- `Papers.arxiv_2608_25991.isDirectionalKKT_iff_isNCPSolution`,
  `Papers.arxiv_2608_25991.isDirectionalKKT_iff_isVariationalInequalitySol`,
  `Papers.arxiv_2608_25991.isDirectionalKKT_iff_variational_sum`,
  `Papers.arxiv_2608_25991.multi_internal_variation_along_tangent`,
  `Papers.arxiv_2608_25991.reparamDirection`,
  `Papers.arxiv_2608_25991.reparamResistance`,
  `Papers.arxiv_2608_25991.reparamReducedForce`,
  `Papers.arxiv_2608_25991.isDirectionalKKT_reparam_iff`,
  `Papers.arxiv_2608_25991.reducedJacobianMatrix`,
  `Papers.arxiv_2608_25991.externalForceVar`,
  `Papers.arxiv_2608_25991.reducedJacobian_consistency_iff_eq_neg_inv_mulVec`: multi-mechanism
  variational inequality equivalence, monotone activity reparameterization invariance, and
  active-set reduced Jacobian consistency.

## Source correspondence

- `main.tex` (`arXiv:2608.25991v1`), Sections 2.1--2.3:
  `\label{subsec:ss_1d_derivation}`, `\label{eq:ss_reduced_jacobian_multiplier}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_25991

open MeasureTheory Matrix Elasticity
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Scalar Prototype and Directional Stationarity -/

/-- Scalar equilibrium first variation
$\delta\Pi_{\mathrm{eq}} = \int_\Omega \sigma(x)\,(\delta u)'(x)\,\mathrm{d}x - \ell(\delta u)$
of the one-dimensional bar functional. -/
noncomputable def scalarEquilibriumVar (Ω : Set ℝ) (σ : ℝ → ℝ)
    (ℓ : (ℝ → ℝ) →L[ℝ] ℝ) (δu : ℝ → ℝ) : ℝ :=
  (∫ x in Ω, σ x * deriv δu x) - ℓ δu

theorem scalarEquilibriumVar_def (Ω : Set ℝ) (σ : ℝ → ℝ) (ℓ : (ℝ → ℝ) →L[ℝ] ℝ) :
    scalarEquilibriumVar Ω σ ℓ = fun δu ↦ (∫ x in Ω, σ x * deriv δu x) - ℓ δu := by rfl

@[simp, grind =]
theorem scalarEquilibriumVar_apply (Ω : Set ℝ) (σ : ℝ → ℝ)
    (ℓ : (ℝ → ℝ) →L[ℝ] ℝ) (δu : ℝ → ℝ) :
    scalarEquilibriumVar Ω σ ℓ δu = (∫ x in Ω, σ x * deriv δu x) - ℓ δu := by rfl

/-- Linearity of `deriv` along an affine displacement perturbation `u + s • δu`. -/
theorem deriv_add_smul {u δu : ℝ → ℝ} {x : ℝ} (s : ℝ)
    (hu : DifferentiableAt ℝ u x) (hδu : DifferentiableAt ℝ δu x) :
    deriv (fun y ↦ u y + s * δu y) x = deriv u x + s * deriv δu x := by
  have h : HasDerivAt (fun y ↦ u y + s * δu y) (deriv u x + s * deriv δu x) x :=
    hu.hasDerivAt.add (hδu.hasDerivAt.const_mul s)
  exact h.deriv

/-- Pointwise first variation of the scalar energy integrand
$\phi(u'(x) - \varepsilon^p(x)) + \psi^p(\varepsilon^p(x)) + W(\lambda(x))$. -/
private theorem hasDerivAt_scalarIntegrand
    {φ ψp W u δu εp δεp lam δlam : ℝ → ℝ} {x s : ℝ}
    (hu : DifferentiableAt ℝ u x) (hδu : DifferentiableAt ℝ δu x)
    (hφ : DifferentiableAt ℝ φ (deriv u x + s * deriv δu x - (εp x + s * δεp x)))
    (hψp : DifferentiableAt ℝ ψp (εp x + s * δεp x))
    (hW : DifferentiableAt ℝ W (lam x + s * δlam x)) :
    HasDerivAt
      (fun t : ℝ ↦
        φ (deriv (fun y ↦ u y + t * δu y) x - (εp x + t * δεp x)) +
          ψp (εp x + t * δεp x) + W (lam x + t * δlam x))
      (deriv φ (deriv u x + s * deriv δu x - (εp x + s * δεp x)) *
          (deriv δu x - δεp x) +
        deriv ψp (εp x + s * δεp x) * δεp x +
        deriv W (lam x + s * δlam x) * δlam x) s := by
  have hfun :
      (fun t : ℝ ↦
        φ (deriv (fun y ↦ u y + t * δu y) x - (εp x + t * δεp x)) +
          ψp (εp x + t * δεp x) + W (lam x + t * δlam x)) =
        (fun t : ℝ ↦
          φ (deriv u x + t * deriv δu x - (εp x + t * δεp x)) +
            ψp (εp x + t * δεp x) + W (lam x + t * δlam x)) := by
    funext t
    rw [deriv_add_smul t hu hδu]
  rw [hfun]
  have hε : HasDerivAt (fun t : ℝ ↦ deriv u x + t * deriv δu x - (εp x + t * δεp x))
      (deriv δu x - δεp x) s := by
    have hlin : (fun t : ℝ ↦ deriv u x + t * deriv δu x - (εp x + t * δεp x)) =
        fun t ↦ (deriv u x - εp x) + t * (deriv δu x - δεp x) := by
      funext t; ring
    rw [hlin]
    simpa using ((hasDerivAt_id s).mul_const (deriv δu x - δεp x)).const_add
      (deriv u x - εp x)
  have hεp : HasDerivAt (fun t : ℝ ↦ εp x + t * δεp x) (δεp x) s := by
    simpa using ((hasDerivAt_id s).mul_const (δεp x)).const_add (εp x)
  have hlam : HasDerivAt (fun t : ℝ ↦ lam x + t * δlam x) (δlam x) s := by
    simpa using ((hasDerivAt_id s).mul_const (δlam x)).const_add (lam x)
  exact ((hφ.hasDerivAt.comp s hε).add (hψp.hasDerivAt.comp s hεp)).add
    (hW.hasDerivAt.comp s hlam)

/-- Gâteaux first variation of the scalar generating functional `scalarFunctional Ω φ ψp W ℓ`
at `(u, εp, lam)` along `(δu, δεp, δlam)`, splitting into `scalarEquilibriumVar` and the
internal plastic work integral (Equation `eq:ss_1d_variation_chain_general`). -/
theorem hasDerivAt_scalarFunctional {Ω : Set ℝ} (hΩ : MeasurableSet Ω)
    {φ ψp W u δu εp δεp lam δlam : ℝ → ℝ}
    {ℓ : (ℝ → ℝ) →L[ℝ] ℝ} {r : ℝ} (hr : 0 < r) {bound : ℝ → ℝ}
    (hu : ∀ x ∈ Ω, DifferentiableAt ℝ u x)
    (hδu : ∀ x ∈ Ω, DifferentiableAt ℝ δu x)
    (hφ : ∀ x ∈ Ω, ∀ s ∈ Metric.ball (0 : ℝ) r,
      DifferentiableAt ℝ φ (deriv u x + s * deriv δu x - (εp x + s * δεp x)))
    (hψp : ∀ x ∈ Ω, ∀ s ∈ Metric.ball (0 : ℝ) r, DifferentiableAt ℝ ψp (εp x + s * δεp x))
    (hW : ∀ x ∈ Ω, ∀ s ∈ Metric.ball (0 : ℝ) r, DifferentiableAt ℝ W (lam x + s * δlam x))
    (hF_meas : ∀ᶠ s in nhds (0 : ℝ), AEStronglyMeasurable
      (fun x ↦ φ (deriv (fun y ↦ u y + s * δu y) x - (εp x + s * δεp x)) +
        ψp (εp x + s * δεp x) + W (lam x + s * δlam x)) (volume.restrict Ω))
    (hF_int : IntegrableOn
      (fun x ↦ φ (deriv u x - εp x) + ψp (εp x) + W (lam x)) Ω volume)
    (hF'_meas : AEStronglyMeasurable
      (fun x ↦ deriv φ (deriv u x - εp x) * (deriv δu x - δεp x) +
        deriv ψp (εp x) * δεp x + deriv W (lam x) * δlam x) (volume.restrict Ω))
    (h_bound : ∀ᵐ x ∂(volume.restrict Ω), ∀ s ∈ Metric.ball (0 : ℝ) r,
      ‖deriv φ (deriv u x + s * deriv δu x - (εp x + s * δεp x)) * (deriv δu x - δεp x) +
        deriv ψp (εp x + s * δεp x) * δεp x +
        deriv W (lam x + s * δlam x) * δlam x‖ ≤ bound x)
    (h_bound_int : IntegrableOn bound Ω volume)
    (hσ_int : IntegrableOn (fun x ↦ deriv φ (deriv u x - εp x) * deriv δu x) Ω volume)
    (hξ_int : IntegrableOn
      (fun x ↦ -(deriv φ (deriv u x - εp x) - deriv ψp (εp x)) * δεp x +
        deriv W (lam x) * δlam x) Ω volume) :
    let σ : ℝ → ℝ := fun x ↦ deriv φ (deriv u x - εp x)
    let σp : ℝ → ℝ := fun x ↦ deriv ψp (εp x)
    let R : ℝ → ℝ := fun x ↦ deriv W (lam x)
    let ξ : ℝ → ℝ := fun x ↦ σ x - σp x
    HasDerivAt
      (fun s : ℝ ↦ scalarFunctional Ω φ ψp W ℓ
        (fun x ↦ u x + s * δu x) (fun x ↦ εp x + s * δεp x) (fun x ↦ lam x + s * δlam x))
      (scalarEquilibriumVar Ω σ ℓ δu + ∫ x in Ω, (-ξ x * δεp x + R x * δlam x)) 0 := by
  intro σ σp R ξ
  let F : ℝ → ℝ → ℝ := fun s x ↦
    φ (deriv (fun y ↦ u y + s * δu y) x - (εp x + s * δεp x)) +
      ψp (εp x + s * δεp x) + W (lam x + s * δlam x)
  let F' : ℝ → ℝ → ℝ := fun s x ↦
    deriv φ (deriv u x + s * deriv δu x - (εp x + s * δεp x)) * (deriv δu x - δεp x) +
      deriv ψp (εp x + s * δεp x) * δεp x + deriv W (lam x + s * δlam x) * δlam x
  have hF₀ : Integrable (F 0) (volume.restrict Ω) := by
    have h0 : F 0 = fun x ↦ φ (deriv u x - εp x) + ψp (εp x) + W (lam x) := by
      funext x
      simp [F]
    rw [h0]
    exact hF_int
  have hF'₀ : AEStronglyMeasurable (F' 0) (volume.restrict Ω) := by
    have h'0 : F' 0 = fun x ↦ deriv φ (deriv u x - εp x) * (deriv δu x - δεp x) +
        deriv ψp (εp x) * δεp x + deriv W (lam x) * δlam x := by
      funext x
      simp [F']
    rw [h'0]
    exact hF'_meas
  have hderiv_ae : ∀ᵐ x ∂(volume.restrict Ω),
      ∀ s ∈ Metric.ball (0 : ℝ) r, HasDerivAt (fun t ↦ F t x) (F' s x) s := by
    filter_upwards [ae_restrict_mem hΩ] with x hx s hs
    exact hasDerivAt_scalarIntegrand (hu x hx) (hδu x hx) (hφ x hx s hs)
      (hψp x hx s hs) (hW x hx s hs)
  have hint_deriv :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0 hr)
      hF_meas hF₀ hF'₀ h_bound h_bound_int hderiv_ae).2
  have hℓ : HasDerivAt (fun s : ℝ ↦ ℓ (fun x ↦ u x + s * δu x)) (ℓ δu) 0 := by
    have hsum : (fun s : ℝ ↦ ℓ (fun x ↦ u x + s * δu x)) = fun s : ℝ ↦ ℓ u + s * ℓ δu := by
      funext s
      have hlin : (fun x ↦ u x + s * δu x) = u + s • δu := by funext x; simp
      rw [hlin, ℓ.map_add, ℓ.map_smul, smul_eq_mul]
    rw [hsum]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ℓ δu)).const_add (ℓ u)
  have hsplit :
      (∫ x in Ω, F' 0 x) - ℓ δu =
        scalarEquilibriumVar Ω σ ℓ δu + ∫ x in Ω, (-ξ x * δεp x + R x * δlam x) := by
    have hpoint :
        (fun x ↦ F' 0 x) =
          (fun x ↦ σ x * deriv δu x + (-ξ x * δεp x + R x * δlam x)) := by
      funext x
      simp only [F', σ, σp, R, ξ, zero_mul, add_zero]
      ring
    rw [hpoint, integral_add hσ_int hξ_int, scalarEquilibriumVar_apply]
    ring
  rw [← hsplit]
  have hsub := hint_deriv.sub hℓ
  have hfun :
      (fun s : ℝ ↦ scalarFunctional Ω φ ψp W ℓ
        (fun x ↦ u x + s * δu x) (fun x ↦ εp x + s * δεp x) (fun x ↦ lam x + s * δlam x)) =
      (fun s : ℝ ↦ (∫ x in Ω, F s x) - ℓ (fun x ↦ u x + s * δu x)) := by
    funext s
    simp [scalarFunctional_apply, F]
  rw [hfun]
  exact hsub

/-- Restricting the scalar plastic variation along `δεp x = M x * δlam x` yields the reduced
force integrand `-scalarReducedForce (ξ x) (M x) (R x) * δlam x`
(Equations `eq:ss_1d_general_tangent` and `eq:ss_1d_active_relation_direct`). -/
theorem scalar_plastic_variation_along_tangent {Ω : Set ℝ} (hΩ : MeasurableSet Ω)
    {ξ M R δεp δlam : ℝ → ℝ} (hpath : ∀ x ∈ Ω, δεp x = M x * δlam x) :
    (∫ x in Ω, (-ξ x * δεp x + R x * δlam x)) =
      -∫ x in Ω, scalarReducedForce (ξ x) (M x) (R x) * δlam x := by
  rw [← integral_neg]
  have hcongr : (fun x ↦ -ξ x * δεp x + R x * δlam x) =ᵐ[volume.restrict Ω]
      (fun x ↦ -(scalarReducedForce (ξ x) (M x) (R x) * δlam x)) := by
    filter_upwards [ae_restrict_mem hΩ] with x hx
    rw [hpath x hx, scalarReducedForce_apply]
    ring
  exact integral_congr_ae hcongr

/-- Variational inequality characterization of the pointwise one-dimensional KKT conditions
along an admissible plastic path `δεp = M * δlam` (`eq:ss_1d_kkt`). -/
theorem isScalarKKT_iff_variational {F δlam δεp M : ℝ} (hδεp : δεp = M * δlam) :
    IsScalarKKT F δlam δεp M ↔
      0 ≤ δlam ∧ ∀ η : ℝ, 0 ≤ η → 0 ≤ (-F) * (η - δlam) := by
  rw [isScalarKKT_iff]
  constructor
  · rintro ⟨hF, hlam, hcomp, _⟩
    refine ⟨hlam, fun η hη ↦ ?_⟩
    have h1 : (-F) * (η - δlam) = (-F) * η + F * δlam := by ring
    rw [h1, hcomp, add_zero]
    exact mul_nonneg (neg_nonneg.mpr hF) hη
  · rintro ⟨hlam, hvi⟩
    have hF : F ≤ 0 := by
      have h := hvi (δlam + 1) (by linarith)
      have h' : (-F) * ((δlam + 1) - δlam) = -F := by ring
      rw [h'] at h
      linarith
    have hcomp : F * δlam = 0 := by
      have h0 := hvi 0 le_rfl
      have h0' : (-F) * (0 - δlam) = F * δlam := by ring
      rw [h0'] at h0
      exact le_antisymm (mul_nonpos_of_nonpos_of_nonneg hF hlam) h0
    exact ⟨hF, hlam, hcomp, hδεp⟩

/-- Localization of the integral one-sided variational condition on an open set `Ω ⊆ ℝ`:
nonnegativity of `∫ Ω (-F * η)` against nonnegative compactly supported continuous test
functions `η` supported in `Ω`, combined with `0 ≤ δlam` and `∫ Ω (F * δlam) = 0`, implies
the pointwise KKT conditions `F x ≤ 0` and `F x * δlam x = 0` everywhere on `Ω`. -/
theorem scalar_kkt_of_integral_variational {Ω : Set ℝ} (hΩ : IsOpen Ω) {F δlam : ℝ → ℝ}
    (hF_cont : ContinuousOn F Ω) (hlam_cont : ContinuousOn δlam Ω)
    (hlam_nonneg : ∀ x ∈ Ω, 0 ≤ δlam x)
    (hF_lam_int : IntegrableOn (fun x ↦ F x * δlam x) Ω volume)
    (hvi : ∀ η : ℝ → ℝ, Continuous η → HasCompactSupport η →
      (∀ x, η x ≠ 0 → x ∈ Ω) → (∀ x, 0 ≤ η x) → 0 ≤ -∫ x in Ω, F x * η x)
    (hcomp : (∫ x in Ω, F x * δlam x) = 0) :
    ∀ x ∈ Ω, F x ≤ 0 ∧ F x * δlam x = 0 := by
  have hF_nonpos : ∀ x ∈ Ω, F x ≤ 0 := by
    intro x₀ hx₀
    by_contra hx₀_pos
    have hx₀_gt : 0 < F x₀ := not_le.mp hx₀_pos
    have hnhds : {x ∈ Ω | 0 < F x} ∈ nhds x₀ := by
      have hmem : Ω ∈ nhds x₀ := hΩ.mem_nhds hx₀
      have htend : ContinuousAt F x₀ := hF_cont.continuousAt hmem
      exact Filter.inter_mem hmem (htend.eventually (lt_mem_nhds hx₀_gt))
    rcases Metric.mem_nhds_iff.mp hnhds with ⟨ε, hε, hball⟩
    let r : ℝ := ε / 2
    have hr_pos : 0 < r := half_pos hε
    have hr_lt : r < ε := half_lt_self hε
    let η : ℝ → ℝ := fun y ↦ max 0 (r ^ 2 - (y - x₀) ^ 2)
    have hη_cont : Continuous η :=
      continuous_const.max (continuous_const.sub ((continuous_id.sub continuous_const).pow 2))
    have hη_nonneg : ∀ y, 0 ≤ η y := fun y ↦ le_max_left _ _
    have hη_zero_of_out : ∀ y, r ≤ dist y x₀ → η y = 0 := by
      intro y hy
      rw [Real.dist_eq] at hy
      have hsq : r ^ 2 ≤ (y - x₀) ^ 2 := by
        exact sq_le_sq.mpr (by rwa [abs_of_pos hr_pos])
      exact max_eq_left (sub_nonpos.mpr hsq)
    have hη_ball : ∀ y, η y ≠ 0 → y ∈ Metric.ball x₀ ε := by
      intro y hy
      by_contra hy_out
      have hy_ge : r ≤ dist y x₀ := by
        have hdist : ε ≤ dist y x₀ := by simpa [Metric.mem_ball] using hy_out
        linarith
      exact hy (hη_zero_of_out y hy_ge)
    have hsupp_ne : ∀ y, η y ≠ 0 → y ∈ Ω := fun y hy ↦ (hball (hη_ball y hy)).1
    have hη_supp : HasCompactSupport η := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ r) ?_
      intro y hy
      by_contra hy_out
      have hlt : r < dist y x₀ := by simpa [Metric.mem_closedBall] using hy_out
      exact hy (hη_zero_of_out y hlt.le)
    have hpos_int : 0 < ∫ y in Ω, F y * η y := by
      have h_eq : (∫ y in Ω, F y * η y) = ∫ y, F y * η y := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
        have hη0 : η y = 0 := by
          by_contra hne
          exact hy (hsupp_ne y hne)
        simp [hη0]
      rw [h_eq]
      let g : ℝ → ℝ := fun y ↦ F y * η y
      have hg_cont : Continuous g := by
        rw [continuous_iff_continuousAt]
        intro y
        by_cases hy : y ∈ Metric.ball x₀ ε
        · exact (hF_cont.continuousAt (hΩ.mem_nhds (hball hy).1)).mul
            hη_cont.continuousAt
        · have hη_zero : η =ᶠ[nhds y] 0 := by
            have hev : (Metric.closedBall x₀ r)ᶜ ∈ nhds y := by
              refine IsOpen.mem_nhds Metric.isClosed_closedBall.isOpen_compl ?_
              simp only [Set.mem_compl_iff, Metric.mem_closedBall, not_le]
              have hdist : ε ≤ dist y x₀ := by simpa [Metric.mem_ball] using hy
              linarith
            filter_upwards [hev] with z hz
            simp only [Set.mem_compl_iff, Metric.mem_closedBall, not_le] at hz
            exact hη_zero_of_out z hz.le
          have hzero : g =ᶠ[nhds y] 0 := by
            filter_upwards [hη_zero] with z hz
            simp [g, hz]
          exact (continuousAt_const : ContinuousAt (0 : ℝ → ℝ) y).congr hzero.symm
      have hg_supp : HasCompactSupport g := hη_supp.mul_left
      have hg_nonneg : 0 ≤ g := fun y ↦ by
        by_cases hy : y ∈ Metric.ball x₀ ε
        · exact mul_nonneg (hball hy).2.le (hη_nonneg y)
        · have hdist : r ≤ dist y x₀ := by
            have hd : ε ≤ dist y x₀ := by simpa [Metric.mem_ball] using hy
            linarith
          simp [g, hη_zero_of_out y hdist]
      have hg_x0 : g x₀ ≠ 0 := by
        have hη_x0 : η x₀ = r ^ 2 := by simp [η, max_eq_right (sq_nonneg r)]
        have hpos_x0 : 0 < g x₀ := by
          simp only [g, hη_x0]
          exact mul_pos hx₀_gt (sq_pos_of_pos hr_pos)
        exact ne_of_gt hpos_x0
      exact hg_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hg_supp hg_nonneg hg_x0
    have hneg_int := hvi η hη_cont hη_supp hsupp_ne hη_nonneg
    linarith
  have hprod_nonpos : ∀ x ∈ Ω, F x * δlam x ≤ 0 := fun x hx ↦
    mul_nonpos_of_nonpos_of_nonneg (hF_nonpos x hx) (hlam_nonneg x hx)
  have hae : (fun x ↦ -(F x * δlam x)) =ᵐ[volume.restrict Ω] 0 := by
    rw [← setIntegral_eq_zero_iff_of_nonneg_ae]
    · simp [integral_neg, hcomp]
    · filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
      exact neg_nonneg.mpr (hprod_nonpos x hx)
    · exact hF_lam_int.neg
  have hprod_zero : ∀ x ∈ Ω, F x * δlam x = 0 := by
    intro x₀ hx₀
    by_contra hne
    have hcont_prod : ContinuousAt (fun x ↦ -(F x * δlam x)) x₀ :=
      ((hF_cont.continuousAt (hΩ.mem_nhds hx₀)).mul
        (hlam_cont.continuousAt (hΩ.mem_nhds hx₀))).neg
    have hpos : 0 < -(F x₀ * δlam x₀) := lt_of_le_of_ne (neg_nonneg.mpr (hprod_nonpos x₀ hx₀))
      (fun h ↦ hne (neg_eq_zero.mp h.symm))
    have hmem : Ω ∩ {x | 0 < -(F x * δlam x)} ∈ nhds x₀ :=
      Filter.inter_mem (hΩ.mem_nhds hx₀) (hcont_prod.eventually (lt_mem_nhds hpos))
    rcases Metric.mem_nhds_iff.mp hmem with ⟨ε, hε, hball⟩
    have hzero_on_ball : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ ε)),
        -(F x * δlam x) = 0 := by
      rw [ae_restrict_iff' measurableSet_ball]
      have hae' : ∀ᵐ x ∂volume, x ∈ Ω → -(F x * δlam x) = 0 :=
        (ae_restrict_iff' hΩ.measurableSet).mp hae
      filter_upwards [hae'] with x hx hxball
      exact hx (hball hxball).1
    have hvol_ne : volume (Metric.ball x₀ ε) ≠ 0 :=
      ne_of_gt (Metric.measure_ball_pos volume x₀ hε)
    rcases Measure.exists_mem_of_measure_ne_zero_of_ae hvol_ne hzero_on_ball with
      ⟨x₁, hx₁_ball, hx₁_zero⟩
    have hx₁_pos : 0 < -(F x₁ * δlam x₁) := (hball hx₁_ball).2
    linarith
  exact fun x hx ↦ ⟨hF_nonpos x hx, hprod_zero x hx⟩

/-- Derivative formulas for the scalar mixed-hardening prototype densities (`eq:ss_1d_functional`,
`eq:ss_1d_forces`). -/
theorem hasDerivAt_quadElasticDensity (E εe : ℝ) :
    HasDerivAt (quadElasticDensity E) (E * εe) εe := by
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * εe) εe := by
    simpa using hasDerivAt_pow 2 εe
  have h : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * E * x ^ 2)
      ((1 / 2 : ℝ) * E * (2 * εe)) εe :=
    hsq.const_mul ((1 / 2 : ℝ) * E)
  rw [quadElasticDensity_def, show E * εe = (1 / 2 : ℝ) * E * (2 * εe) by ring]
  exact h

theorem hasDerivAt_quadKinematicDensity (Cp εp : ℝ) :
    HasDerivAt (quadKinematicDensity Cp) (Cp * εp) εp := by
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * εp) εp := by
    simpa using hasDerivAt_pow 2 εp
  have h : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * Cp * x ^ 2)
      ((1 / 2 : ℝ) * Cp * (2 * εp)) εp :=
    hsq.const_mul ((1 / 2 : ℝ) * Cp)
  rw [quadKinematicDensity_def, show Cp * εp = (1 / 2 : ℝ) * Cp * (2 * εp) by ring]
  exact h

theorem hasDerivAt_linearIsoResistanceDensity (σ₀ H lam : ℝ) :
    HasDerivAt (linearIsoResistanceDensity σ₀ H) (σ₀ + H * lam) lam := by
  have h1 : HasDerivAt (fun x : ℝ ↦ σ₀ * x) σ₀ lam := by
    simpa using (hasDerivAt_id lam).const_mul σ₀
  have h2 : HasDerivAt (quadKinematicDensity H) (H * lam) lam :=
    hasDerivAt_quadKinematicDensity H lam
  rw [quadKinematicDensity_def] at h2
  rw [linearIsoResistanceDensity_def]
  exact h1.add h2

/-- Away from `ξ = 0`, `|·|` has derivative `Real.sign ξ`, and the reduced force equals
`scalarMixedYield σ σp σ₀ H lam` (`eq:ss_1d_force_explicit`). -/
theorem hasDerivAt_abs_realSign {ξ : ℝ} (hξ : ξ ≠ 0) :
    HasDerivAt (|·|) (Real.sign ξ) ξ := by
  rcases lt_or_gt_of_ne hξ with hneg | hpos
  · rw [Real.sign_of_neg hneg]; exact hasDerivAt_abs_neg hneg
  · rw [Real.sign_of_pos hpos]; exact hasDerivAt_abs_pos hpos

theorem scalarReducedForce_mixed_eq {σ σp σ₀ H lam : ℝ} (hξ : σ - σp ≠ 0) :
    scalarReducedForce (σ - σp) (Real.sign (σ - σp)) (σ₀ + H * lam) =
      scalarMixedYield σ σp σ₀ H lam := by
  rw [scalarReducedForce_apply, scalarMixedYield_apply]
  have hsign : (σ - σp) * Real.sign (σ - σp) = |σ - σp| := by
    rcases lt_or_gt_of_ne hξ with hneg | hpos
    · rw [Real.sign_of_neg hneg, abs_of_neg hneg]; ring
    · rw [Real.sign_of_pos hpos, abs_of_pos hpos]; ring
  rw [hsign]
  ring

theorem abs_realSign_mul_nonneg {ξ δlam : ℝ} (hξ : ξ ≠ 0) (hlam : 0 ≤ δlam) :
    |Real.sign ξ * δlam| = δlam := by
  rw [abs_mul, abs_of_nonneg hlam]
  rcases lt_or_gt_of_ne hξ with hneg | hpos
  · rw [Real.sign_of_neg hneg]; simp
  · rw [Real.sign_of_pos hpos]; simp

/-- Smooth active-branch variation of the scalar mixed-hardening yield function
$\delta F = s E\,\delta\varepsilon - (E + C_p + H)\,\delta\lambda$ (`eq:ss_scalar_delta_F`). -/
theorem hasDerivAt_scalarMixedYield_branch {E Cp H σ₀ ε₀ εp₀ lam₀ δε δlam : ℝ}
    (hξ : E * (ε₀ - εp₀) - Cp * εp₀ ≠ 0) :
    let s : ℝ := Real.sign (E * (ε₀ - εp₀) - Cp * εp₀)
    HasDerivAt
      (fun t : ℝ ↦
        scalarMixedYield
          (E * ((ε₀ + t * δε) - (εp₀ + t * (s * δlam))))
          (Cp * (εp₀ + t * (s * δlam)))
          σ₀ H (lam₀ + t * δlam))
      (s * E * δε - (E + Cp + H) * δlam) 0 := by
  intro s
  let ξ0 : ℝ := E * (ε₀ - εp₀) - Cp * εp₀
  let ξt : ℝ → ℝ := fun t ↦
    E * ((ε₀ + t * δε) - (εp₀ + t * (s * δlam))) - Cp * (εp₀ + t * (s * δlam))
  have hs_sq : s * s = 1 := by
    rcases lt_or_gt_of_ne hξ with hneg | hpos
    · simp [s, Real.sign_of_neg hneg]
    · simp [s, Real.sign_of_pos hpos]
  have hξ_deriv : HasDerivAt ξt (E * (δε - s * δlam) - Cp * (s * δlam)) 0 := by
    have hlin : ξt = fun t ↦ ξ0 + t * (E * (δε - s * δlam) - Cp * (s * δlam)) := by
      funext t; simp only [ξt, ξ0]; ring
    rw [hlin]
    simpa using
      ((hasDerivAt_id (0 : ℝ)).mul_const (E * (δε - s * δlam) - Cp * (s * δlam))).const_add ξ0
  have habs : HasDerivAt (fun t : ℝ ↦ |ξt t|)
      (s * (E * (δε - s * δlam) - Cp * (s * δlam))) 0 := by
    have h0 : ξt 0 = ξ0 := by simp [ξt, ξ0]
    have hderiv_abs : HasDerivAt (|·|) s (ξt 0) := by
      rw [h0]
      exact hasDerivAt_abs_realSign hξ
    have hcomp := hderiv_abs.comp 0 hξ_deriv
    simpa [Function.comp_def, mul_comm] using hcomp
  have hlam : HasDerivAt (fun t : ℝ ↦ σ₀ + H * (lam₀ + t * δlam)) (H * δlam) 0 := by
    have hlin : (fun t : ℝ ↦ σ₀ + H * (lam₀ + t * δlam)) =
        fun t ↦ (σ₀ + H * lam₀) + t * (H * δlam) := by
      funext t; ring
    rw [hlin]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (H * δlam)).const_add (σ₀ + H * lam₀)
  have hfull := habs.sub hlam
  have hfun :
      (fun t : ℝ ↦
        scalarMixedYield
          (E * ((ε₀ + t * δε) - (εp₀ + t * (s * δlam))))
          (Cp * (εp₀ + t * (s * δlam)))
          σ₀ H (lam₀ + t * δlam)) =
        (fun t : ℝ ↦ |ξt t| - (σ₀ + H * (lam₀ + t * δlam))) := by
    funext t
    rw [scalarMixedYield_apply]
    simp only [ξt]
    ring
  have hderiv_eq :
      s * (E * (δε - s * δlam) - Cp * (s * δlam)) - H * δlam =
        s * E * δε - (E + Cp + H) * δlam := by
    linear_combination -(E + Cp) * δlam * hs_sq
  rw [hfun, ← hderiv_eq]
  exact hfull

/-- Active loading branch (`s * δε > 0`, `δF = 0`) solves uniquely for the positive multiplier
and elastoplastic stress increment (`eq:ss_scalar_explicit_multiplier`). -/
theorem scalar_active_loading_multiplier {E Cp H s δε δlam : ℝ}
    (hE : 0 < E) (hden : 0 < E + Cp + H) (hs : s = -1 ∨ s = 1) (hload : 0 < s * δε)
    (hδF : s * E * δε - (E + Cp + H) * δlam = 0) :
    δlam = (s * E / (E + Cp + H)) * δε ∧
      0 < δlam ∧
      E * (δε - s * δlam) = (E * (Cp + H) / (E + Cp + H)) * δε := by
  have hden0 : E + Cp + H ≠ 0 := ne_of_gt hden
  have hs_sq : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hδlam : δlam = (s * E / (E + Cp + H)) * δε := by
    have h1 : (E + Cp + H) * δlam = s * E * δε := by linarith
    field_simp [hden0]
    linarith
  have hpos : 0 < δlam := by
    rw [hδlam]
    have hnum : 0 < E * (s * δε) := mul_pos hE hload
    have hrewrite : (s * E / (E + Cp + H)) * δε = (E * (s * δε)) / (E + Cp + H) := by ring
    rw [hrewrite]
    exact div_pos hnum hden
  have hσ : E * (δε - s * δlam) = (E * (Cp + H) / (E + Cp + H)) * δε := by
    rw [hδlam]
    have hrel : s * (s * E / (E + Cp + H) * δε) = (s * s) * E / (E + Cp + H) * δε := by ring
    rw [hrel, hs_sq]
    field_simp [hden0]
    ring
  exact ⟨hδlam, hpos, hσ⟩

/-- Unloading or neutral branch (`s * δε ≤ 0`): the one-sided KKT conditions force `δlam = 0`
and purely elastic response `δσ = E * δε`. -/
theorem isScalarKKT_unloading_iff {E Cp H s δε δlam : ℝ}
    (hE : 0 < E) (hden : 0 < E + Cp + H) (_hs : s = -1 ∨ s = 1) (hunload : s * δε ≤ 0) :
    IsScalarKKT (s * E * δε - (E + Cp + H) * δlam) δlam (s * δlam) s ↔
      δlam = 0 ∧ E * (δε - s * δlam) = E * δε := by
  rw [isScalarKKT_iff]
  constructor
  · rintro ⟨hF, hlam, hcomp, _⟩
    have h0 : δlam = 0 := by
      by_contra hne
      have hpos : 0 < δlam := lt_of_le_of_ne hlam (Ne.symm hne)
      have hF0 : s * E * δε - (E + Cp + H) * δlam = 0 :=
        (mul_eq_zero.mp hcomp).resolve_right (ne_of_gt hpos)
      have hpos1 : 0 < (E + Cp + H) * δlam := mul_pos hden hpos
      have hle0 : s * E * δε ≤ 0 := by
        have h' : s * E * δε = E * (s * δε) := by ring
        rw [h']
        exact mul_nonpos_of_nonneg_of_nonpos hE.le hunload
      linarith
    refine ⟨h0, ?_⟩
    simp [h0]
  · rintro ⟨rfl, _⟩
    refine ⟨?_, le_rfl, by ring, by ring⟩
    have h' : s * E * δε - (E + Cp + H) * 0 = E * (s * δε) := by ring
    rw [h']
    exact mul_nonpos_of_nonneg_of_nonpos hE.le hunload

/-! ### 2. Multidimensional Functional and Admissible Directions -/

/-- Zero belongs to `admissiblePlasticCone M`. -/
theorem zero_mem_admissiblePlasticCone {ιI ιA : Type*} [Fintype ιA] {Z : ιI → Type*}
    [∀ I, AddCommMonoid (Z I)] [∀ I, Module ℝ (Z I)] (M : ∀ I, ιA → Z I) :
    ((0 : ∀ I, Z I), (0 : ιA → ℝ)) ∈ admissiblePlasticCone M := by
  rw [mem_admissiblePlasticCone_iff]
  refine ⟨fun I ↦ by simp, fun a ↦ le_rfl⟩

/-- `admissiblePlasticCone M` is closed under addition. -/
theorem add_mem_admissiblePlasticCone {ιI ιA : Type*} [Fintype ιA] {Z : ιI → Type*}
    [∀ I, AddCommMonoid (Z I)] [∀ I, Module ℝ (Z I)] {M : ∀ I, ιA → Z I}
    {p q : (∀ I, Z I) × (ιA → ℝ)}
    (hp : p ∈ admissiblePlasticCone M) (hq : q ∈ admissiblePlasticCone M) :
    p + q ∈ admissiblePlasticCone M := by
  rw [mem_admissiblePlasticCone_iff] at hp hq ⊢
  refine ⟨fun I ↦ ?_, fun a ↦ add_nonneg (hp.2 a) (hq.2 a)⟩
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, hp.1 I, hq.1 I, add_smul,
    Finset.sum_add_distrib]

/-- `admissiblePlasticCone M` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_admissiblePlasticCone {ιI ιA : Type*} [Fintype ιA] {Z : ιI → Type*}
    [∀ I, AddCommMonoid (Z I)] [∀ I, Module ℝ (Z I)] {M : ∀ I, ιA → Z I}
    {c : ℝ} (hc : 0 ≤ c) {p : (∀ I, Z I) × (ιA → ℝ)} (hp : p ∈ admissiblePlasticCone M) :
    c • p ∈ admissiblePlasticCone M := by
  rw [mem_admissiblePlasticCone_iff] at hp ⊢
  refine ⟨fun I ↦ ?_, fun a ↦ mul_nonneg hc (hp.2 a)⟩
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, hp.1 I,
    Finset.smul_sum, smul_smul]

/-- `admissiblePlasticCone M` is a convex cone (`eq:ss_admissible_tangent_general`). -/
theorem convex_admissiblePlasticCone {ιI ιA : Type*} [Fintype ιA] {Z : ιI → Type*}
    [∀ I, AddCommGroup (Z I)] [∀ I, Module ℝ (Z I)] (M : ∀ I, ιA → Z I) :
    Convex ℝ (admissiblePlasticCone M) := by
  intro p hp q hq a b ha hb _
  exact add_mem_admissiblePlasticCone (smul_mem_admissiblePlasticCone ha hp)
    (smul_mem_admissiblePlasticCone hb hq)

/-- Fréchet gradient of `quadraticTensorEnergy C` in the Frobenius inner product space when
`C` satisfies major symmetry `HasMajorSymm C` (`eq:standard_energy`). -/
theorem hasGradientAt_quadraticTensorEnergy {ι : Type*} [Fintype ι]
    {C : FourthOrderTensor ι} (hC : HasMajorSymm C) (A : Matrix ι ι ℝ) :
    HasGradientAt (quadraticTensorEnergy C) (applyMatrix C A) A := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  have hdiff : ∀ H : Matrix ι ι ℝ,
      quadraticTensorEnergy C (A + H) - quadraticTensorEnergy C A -
        ⟪applyMatrix C A, H⟫_ℝ = (1 / 2 : ℝ) * ⟪H, applyMatrix C H⟫_ℝ := by
    intro H
    rw [quadraticTensorEnergy_apply, quadraticTensorEnergy_apply, applyMatrix_add_right]
    simp only [inner_add_left, inner_add_right]
    have hsymm : ⟪H, applyMatrix C A⟫_ℝ = ⟪A, applyMatrix C H⟫_ℝ :=
      (frobenius_inner_applyMatrix_of_hasMajorSymm hC H A).trans (real_inner_comm _ _)
    have hcomm : ⟪applyMatrix C A, H⟫_ℝ = ⟪H, applyMatrix C A⟫_ℝ := real_inner_comm _ _
    rw [hcomm, hsymm]
    ring
  let K : ℝ := ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, |C i j k l|
  have hK : ∀ H : Matrix ι ι ℝ, |⟪H, applyMatrix C H⟫_ℝ| ≤ K * ‖H‖ * ‖H‖ := by
    intro H
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [applyMatrix_apply, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [K, Finset.sum_mul]
    gcongr with i _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; gcongr with j _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; gcongr with k _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; gcongr with l _
    rw [abs_mul, abs_mul]
    have h1 : |H i j| ≤ ‖H‖ := by
      simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_frobenius_norm H i j
    have h2 : |H k l| ≤ ‖H‖ := by
      simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_frobenius_norm H k l
    calc
      |H i j| * (|C i j k l| * |H k l|) ≤ ‖H‖ * (|C i j k l| * ‖H‖) := by gcongr
      _ = |C i j k l| * ‖H‖ * ‖H‖ := by ring
  have hquad : (fun H : Matrix ι ι ℝ ↦ (1 / 2 : ℝ) * ⟪H, applyMatrix C H⟫_ℝ) =o[nhds 0]
      fun H ↦ H := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hK0 : 0 ≤ K := by positivity
    have hδ : 0 < c / ((1 / 2 : ℝ) * K + 1) := div_pos hc (by positivity)
    filter_upwards [Metric.ball_mem_nhds (0 : Matrix ι ι ℝ) hδ] with H hH
    rw [Metric.mem_ball, dist_zero_right] at hH
    have h1 : ‖(1 / 2 : ℝ) * ⟪H, applyMatrix C H⟫_ℝ‖ ≤ (1 / 2 : ℝ) * (K * ‖H‖ * ‖H‖) := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact mul_le_mul_of_nonneg_left (hK H) (by norm_num)
    have h2 : (1 / 2 : ℝ) * (K * ‖H‖ * ‖H‖) ≤ c * ‖H‖ := by
      have hHle : ((1 / 2 : ℝ) * K) * ‖H‖ ≤ c := by
        have hlt : ((1 / 2 : ℝ) * K + 1) * ‖H‖ < c := (lt_div_iff₀' (by positivity)).mp hH
        nlinarith [norm_nonneg H]
      calc
        (1 / 2 : ℝ) * (K * ‖H‖ * ‖H‖) = (((1 / 2 : ℝ) * K) * ‖H‖) * ‖H‖ := by ring
        _ ≤ c * ‖H‖ := mul_le_mul_of_nonneg_right hHle (norm_nonneg H)
    exact h1.trans h2
  have heq : (fun H ↦ quadraticTensorEnergy C (A + H) - quadraticTensorEnergy C A -
      ⟪applyMatrix C A, H⟫_ℝ) = fun H ↦ (1 / 2 : ℝ) * ⟪H, applyMatrix C H⟫_ℝ := by
    funext H; exact hdiff H
  rw [heq]
  exact hquad

theorem gradient_quadraticTensorEnergy {ι : Type*} [Fintype ι]
    {C : FourthOrderTensor ι} (hC : HasMajorSymm C) (A : Matrix ι ι ℝ) :
    gradient (quadraticTensorEnergy C) A = applyMatrix C A :=
  (hasGradientAt_quadraticTensorEnergy hC A).gradient

/-- Derivative of the activity resistance `W(λ) = σ₀ λ + H₀(λ)` (`eq:standard_energy`). -/
theorem hasDerivAt_linearPlusHardening (σ₀ : ℝ) {H₀ : ℝ → ℝ} {H₀' lam : ℝ}
    (hH₀ : HasDerivAt H₀ H₀' lam) :
    HasDerivAt (fun l : ℝ ↦ σ₀ * l + H₀ l) (σ₀ + H₀') lam := by
  have h1 : HasDerivAt (fun l : ℝ ↦ σ₀ * l) σ₀ lam := by
    simpa using (hasDerivAt_id lam).const_mul σ₀
  exact h1.add hH₀

theorem deriv_linearPlusHardening (σ₀ : ℝ) {H₀ : ℝ → ℝ} {lam : ℝ}
    (hH₀ : DifferentiableAt ℝ H₀ lam) :
    deriv (fun l : ℝ ↦ σ₀ * l + H₀ l) lam = σ₀ + deriv H₀ lam :=
  (hasDerivAt_linearPlusHardening σ₀ hH₀.hasDerivAt).deriv

/-- Linearity of `continuumStrainField` along `u + s • δu`. -/
theorem continuumStrainField_add_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u δu : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ ι} (s : ℝ)
    (hu : DifferentiableAt ℝ u x) (hδu : DifferentiableAt ℝ δu x) :
    continuumStrainField (u + s • δu) x =
      continuumStrainField u x + s • continuumStrainField δu x := by
  rw [continuumStrainField_apply, continuumStrainField_apply, continuumStrainField_apply]
  have hfderiv : fderiv ℝ (u + s • δu) x = fderiv ℝ u x + s • fderiv ℝ δu x := by
    rw [fderiv_add hu (hδu.const_smul s), fderiv_const_smul hδu s]
  have hdef : Matrix.deformationMatrix (u + s • δu) x =
      Matrix.deformationMatrix u x + s • Matrix.deformationMatrix δu x := by
    rw [Matrix.deformationMatrix_def, Matrix.deformationMatrix_def, Matrix.deformationMatrix_def,
      hfderiv]
    have hlin : ((fderiv ℝ u x + s • fderiv ℝ δu x :
          EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
          EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) =
        (fderiv ℝ u x : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) +
          s • (fderiv ℝ δu x : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) := rfl
    rw [hlin, map_add, map_smul]
  rw [hdef]
  ext i j
  simp only [Matrix.infinitesimalStrain_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Continuum equilibrium first variation
$\delta\Pi_{\mathrm{eq}} = \int_\Omega \langle \sigma(x), \mathrm{sym}\,\nabla\delta u(x)
\rangle_{\mathbb{R}}\,\mathrm{d}x - \ell(\delta u)$ (`eq:ss_weak_equilibrium`). -/
noncomputable def continuumEquilibriumVar {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (ℓ : (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ)
    (δu : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∫ x in Ω, ⟪σ x, continuumStrainField δu x⟫_ℝ) - ℓ δu

theorem continuumEquilibriumVar_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (ℓ : (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) :
    continuumEquilibriumVar Ω σ ℓ =
      fun δu ↦ (∫ x in Ω, ⟪σ x, continuumStrainField δu x⟫_ℝ) - ℓ δu := by rfl

@[simp, grind =]
theorem continuumEquilibriumVar_apply {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (ℓ : (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ)
    (δu : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    continuumEquilibriumVar Ω σ ℓ δu =
      (∫ x in Ω, ⟪σ x, continuumStrainField δu x⟫_ℝ) - ℓ δu := by rfl

private lemma matrix_frob_tendsto_pi {d : ℕ} (y : Matrix (Fin d) (Fin d) ℝ) :
    Filter.Tendsto id
      (@nhds _ (inferInstance : NormedAddCommGroup
        (Matrix (Fin d) (Fin d) ℝ)).toUniformSpace.toTopologicalSpace y)
      (@nhds _ instTopologicalSpaceMatrix y) := by
  have hpi : ∀ i j : Fin d, Filter.Tendsto (fun x : Matrix (Fin d) (Fin d) ℝ ↦ x i j)
      (@nhds _ (inferInstance : NormedAddCommGroup
        (Matrix (Fin d) (Fin d) ℝ)).toUniformSpace.toTopologicalSpace y)
      (nhds (y i j)) := by
    intro i j
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds y hε] with x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    rw [Real.dist_eq]
    have hle : |x i j - y i j| ≤ ‖x - y‖ := by
      simpa [Matrix.sub_apply] using Matrix.norm_apply_le_frobenius_norm (x - y) i j
    exact hle.trans_lt hx
  exact tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hpi i j

private lemma matrix_norm_smul {d : ℕ} (a : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖a • A‖ = |a| * ‖A‖ := by
  have hsq : ‖a • A‖ ^ 2 = (|a| * ‖A‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_smul_left,
      RCLike.conj_to_real, real_inner_comm (a • A) A,
      Matrix.frobenius_inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, mul_pow, sq_abs]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))).mp hsq

private theorem hasDerivAt_matrix_add_smul {d : ℕ}
    {φ : Matrix (Fin d) (Fin d) ℝ → ℝ} {y₀ v : Matrix (Fin d) (Fin d) ℝ} {s : ℝ}
    (hφ : DifferentiableAt ℝ φ (y₀ + s • v)) :
    HasDerivAt (fun t : ℝ ↦ φ (y₀ + t • v)) ⟪gradient φ (y₀ + s • v), v⟫_ℝ s := by
  rcases hφ with ⟨f', hf'⟩
  let y : Matrix (Fin d) (Fin d) ℝ := y₀ + s • v
  let G : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ f' (Matrix.single i j (1 : ℝ))
  have hf'_eq : ∀ A : Matrix (Fin d) (Fin d) ℝ, f' A = ⟪G, A⟫_ℝ := by
    intro A
    have hA : A = ∑ i : Fin d, ∑ j : Fin d, A i j • Matrix.single i j (1 : ℝ) := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hj'; simp [hj']
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun j' _ ↦ ?_
        simp [hi']
      · intro hi; exact absurd (Finset.mem_univ i) hi
    conv_lhs => rw [hA]
    simp only [map_sum, map_smul, smul_eq_mul]
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [G, mul_comm]
  have hgrad : HasGradientAt φ G y := by
    rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    have h_tvs := hasFDerivAt_iff_isLittleOTVS.mp hf'
    rcases h_tvs.exists_eventuallyLE_mul (Metric.ball (0 : ℝ) 1)
        (Metric.ball_mem_nhds 0 one_pos) with ⟨V, hV₀, hV⟩
    have hV_frob : V ∈ @nhds (Matrix (Fin d) (Fin d) ℝ)
        (inferInstance : NormedAddCommGroup
          (Matrix (Fin d) (Fin d) ℝ)).toUniformSpace.toTopologicalSpace 0 :=
      (matrix_frob_tendsto_pi 0) hV₀
    rcases Metric.mem_nhds_iff.mp hV_frob with ⟨δ, hδ, hδV⟩
    let εval : ℝ := c * δ / 4
    have hε_pos : 0 < εval := by positivity
    let ε : NNReal := ⟨εval, hε_pos.le⟩
    have hε_ne : ε ≠ 0 := by
      intro h
      have : (ε : ℝ) = 0 := congrArg NNReal.toReal h
      linarith [show (ε : ℝ) = εval from rfl]
    have h_ev := (matrix_frob_tendsto_pi y).eventually (hV ε hε_ne)
    have hle_ball : ∀ t : ℝ, ‖t‖ₑ ≤ egauge ℝ (Metric.ball (0 : ℝ) 1) t := by
      intro t
      rw [le_egauge_iff]
      rintro a ⟨b, hb, rfl⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hb
      dsimp only
      rw [smul_eq_mul, eNorm_mul]
      exact mul_le_of_le_one_right' (by
        rw [eNorm_eq_nnNorm, ENNReal.coe_le_one_iff]
        exact mod_cast hb.le)
    filter_upwards [h_ev] with x' hx'
    dsimp only [id_eq] at hx'
    rw [← hf'_eq (x' - y)]
    by_cases hxy : x' = y
    · subst hxy
      simp
    · have hnorm_pos : 0 < ‖x' - y‖ := norm_sub_pos_iff.mpr hxy
      let a : ℝ := (δ / 2) / ‖x' - y‖
      have ha_pos : 0 < a := by positivity
      have ha_ne : a ≠ 0 := ne_of_gt ha_pos
      have ha_mem : a • (x' - y) ∈ V := by
        apply hδV
        rw [Metric.mem_ball, dist_zero_right, matrix_norm_smul, abs_of_pos ha_pos]
        dsimp [a]
        rw [div_mul_cancel₀ _ hnorm_pos.ne']
        linarith
      have heg_V : egauge ℝ V (x' - y) ≤ (‖a‖₊⁻¹ : NNReal) :=
        egauge_le_of_smul_mem_of_ne ha_mem ha_ne
      have hcomb : ‖φ x' - φ y - f' (x' - y)‖ₑ ≤ ↑(ε * ‖a‖₊⁻¹) := by
        refine (hle_ball _).trans (hx'.trans ?_)
        rw [ENNReal.coe_mul]
        exact mul_le_mul_right heg_V _
      rw [eNorm_eq_nnNorm, ENNReal.coe_le_coe] at hcomb
      have hreal : ‖φ x' - φ y - f' (x' - y)‖ ≤ (ε : ℝ) * (‖a‖₊ : ℝ)⁻¹ := by
        have hcoe := NNReal.coe_le_coe.mpr hcomb
        simpa [coe_nnNorm, NNReal.coe_mul, NNReal.coe_inv] using hcoe
      have ha_nn : (‖a‖₊ : ℝ) = a := by simp [coe_nnNorm, abs_of_pos ha_pos]
      rw [ha_nn] at hreal
      have hcalc : (ε : ℝ) * a⁻¹ = (c / 2) * ‖x' - y‖ := by
        change εval * ((δ / 2) / ‖x' - y‖)⁻¹ = (c / 2) * ‖x' - y‖
        dsimp [εval]
        field_simp [hδ.ne', hnorm_pos.ne']
        ring
      rw [hcalc] at hreal
      exact hreal.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hdiff : ∀ t : ℝ, (y₀ + t • v) - y = (t - s) • v := by
    intro t
    ext i j
    simp only [y, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have htend : Filter.Tendsto (fun t : ℝ ↦ y₀ + t • v) (nhds s)
      (@nhds _ (inferInstance : NormedAddCommGroup
        (Matrix (Fin d) (Fin d) ℝ)).toUniformSpace.toTopologicalSpace y) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hδ : 0 < ε / (‖v‖ + 1) := div_pos hε (by positivity)
    filter_upwards [Metric.ball_mem_nhds s hδ] with t ht
    rw [Metric.mem_ball, Real.dist_eq] at ht
    rw [dist_eq_norm, hdiff t, matrix_norm_smul]
    have hlt : |t - s| * (‖v‖ + 1) < ε := (lt_div_iff₀ (by positivity)).mp ht
    nlinarith [abs_nonneg (t - s)]
  have hO : (fun t : ℝ ↦ (y₀ + t • v) - y) =O[nhds s] fun t : ℝ ↦ t - s := by
    refine Asymptotics.IsBigO.of_bound ‖v‖ (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [hdiff t, matrix_norm_smul, Real.norm_eq_abs, mul_comm]
  have hcomp := (((hasGradientAt_iff_isLittleO).mp hgrad).comp_tendsto htend).trans_isBigO hO
  have heq :
      (fun t : ℝ ↦ φ (y₀ + t • v) - φ y - ⟪G, (y₀ + t • v) - y⟫_ℝ) =
      (fun t : ℝ ↦ φ (y₀ + t • v) - φ y - (t - s) • ⟪gradient φ y, v⟫_ℝ) := by
    funext t
    rw [hdiff t, real_inner_comm ((t - s) • v) G, Matrix.frobenius_inner_smul_left,
      RCLike.conj_to_real, real_inner_comm G v, ← hgrad.gradient, smul_eq_mul]
  rw [hasDerivAt_iff_isLittleO]
  change (fun t : ℝ ↦ φ (y₀ + t • v) - φ y - (t - s) • ⟪gradient φ y, v⟫_ℝ) =o[nhds s]
    fun t ↦ t - s
  rwa [← heq]

/-- Pointwise first variation of the single-mechanism continuum integrand
(`eq:ss_full_first_variation`). -/
private theorem hasDerivAt_singleMechIntegrand {d : ℕ}
    {φ ψp : Matrix (Fin d) (Fin d) ℝ → ℝ} {W : ℝ → ℝ}
    {u δu : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {εp δεp : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam δlam : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {s : ℝ}
    (hu : DifferentiableAt ℝ u x) (hδu : DifferentiableAt ℝ δu x)
    (hφ : DifferentiableAt ℝ φ
      (continuumStrainField u x + s • continuumStrainField δu x - (εp x + s • δεp x)))
    (hψp : DifferentiableAt ℝ ψp (εp x + s • δεp x))
    (hW : DifferentiableAt ℝ W (lam x + s * δlam x)) :
    HasDerivAt
      (fun t : ℝ ↦
        φ (continuumStrainField (u + t • δu) x - (εp x + t • δεp x)) +
          ψp (εp x + t • δεp x) + W (lam x + t * δlam x))
      (⟪gradient φ (continuumStrainField u x + s • continuumStrainField δu x -
            (εp x + s • δεp x)),
          continuumStrainField δu x - δεp x⟫_ℝ +
        ⟪gradient ψp (εp x + s • δεp x), δεp x⟫_ℝ +
        deriv W (lam x + s * δlam x) * δlam x) s := by
  have hcongr :
      (fun t : ℝ ↦
        φ (continuumStrainField (u + t • δu) x - (εp x + t • δεp x)) +
          ψp (εp x + t • δεp x) + W (lam x + t * δlam x)) =
        (fun t : ℝ ↦
          φ ((continuumStrainField u x - εp x) + t • (continuumStrainField δu x - δεp x)) +
            ψp (εp x + t • δεp x) + W (lam x + t * δlam x)) := by
    funext t
    rw [continuumStrainField_add_smul t hu hδu]
    have harg : continuumStrainField u x + t • continuumStrainField δu x - (εp x + t • δεp x) =
        (continuumStrainField u x - εp x) + t • (continuumStrainField δu x - δεp x) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [harg]
  rw [hcongr]
  have hpt :
      (continuumStrainField u x - εp x) + s • (continuumStrainField δu x - δεp x) =
        continuumStrainField u x + s • continuumStrainField δu x - (εp x + s • δεp x) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hφ' : DifferentiableAt ℝ φ
      ((continuumStrainField u x - εp x) + s • (continuumStrainField δu x - δεp x)) := by
    rw [hpt]
    exact hφ
  have h1 : HasDerivAt
      (fun t : ℝ ↦
        φ ((continuumStrainField u x - εp x) + t • (continuumStrainField δu x - δεp x)))
      ⟪gradient φ (continuumStrainField u x + s • continuumStrainField δu x -
        (εp x + s • δεp x)), continuumStrainField δu x - δεp x⟫_ℝ s := by
    have h1' := hasDerivAt_matrix_add_smul hφ'
    rw [hpt] at h1'
    exact h1'
  have h2 : HasDerivAt (fun t : ℝ ↦ ψp (εp x + t • δεp x))
      ⟪gradient ψp (εp x + s • δεp x), δεp x⟫_ℝ s :=
    hasDerivAt_matrix_add_smul hψp
  have hlam : HasDerivAt (fun t : ℝ ↦ lam x + t * δlam x) (δlam x) s := by
    simpa using ((hasDerivAt_id s).mul_const (δlam x)).const_add (lam x)
  exact (h1.add h2).add (hW.hasDerivAt.comp s hlam)

/-- Gâteaux first variation of `singleMechFunctional Ω φ ψp W ℓ` splitting into weak equilibrium
and the internal plastic work integral (`eq:ss_full_first_variation`). -/
theorem hasDerivAt_singleMechFunctional {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω)
    {φ ψp : Matrix (Fin d) (Fin d) ℝ → ℝ} {W : ℝ → ℝ}
    {u δu : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {εp δεp : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam δlam : EuclideanSpace ℝ (Fin d) → ℝ}
    {ℓ : (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ}
    {r : ℝ} (hr : 0 < r) {bound : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ∀ x ∈ Ω, DifferentiableAt ℝ u x)
    (hδu : ∀ x ∈ Ω, DifferentiableAt ℝ δu x)
    (hφ : ∀ x ∈ Ω, ∀ s ∈ Metric.ball (0 : ℝ) r, DifferentiableAt ℝ φ
      (continuumStrainField u x + s • continuumStrainField δu x - (εp x + s • δεp x)))
    (hψp : ∀ x ∈ Ω, ∀ s ∈ Metric.ball (0 : ℝ) r, DifferentiableAt ℝ ψp (εp x + s • δεp x))
    (hW : ∀ x ∈ Ω, ∀ s ∈ Metric.ball (0 : ℝ) r, DifferentiableAt ℝ W (lam x + s * δlam x))
    (hF_meas : ∀ᶠ s in nhds (0 : ℝ), AEStronglyMeasurable
      (fun x ↦ φ (continuumStrainField (u + s • δu) x - (εp x + s • δεp x)) +
        ψp (εp x + s • δεp x) + W (lam x + s * δlam x)) (volume.restrict Ω))
    (hF_int : IntegrableOn
      (fun x ↦ φ (continuumStrainField u x - εp x) + ψp (εp x) + W (lam x)) Ω volume)
    (hF'_meas : AEStronglyMeasurable
      (fun x ↦ ⟪gradient φ (continuumStrainField u x - εp x),
          continuumStrainField δu x - δεp x⟫_ℝ +
        ⟪gradient ψp (εp x), δεp x⟫_ℝ + deriv W (lam x) * δlam x) (volume.restrict Ω))
    (h_bound : ∀ᵐ x ∂(volume.restrict Ω), ∀ s ∈ Metric.ball (0 : ℝ) r,
      ‖⟪gradient φ (continuumStrainField u x + s • continuumStrainField δu x -
            (εp x + s • δεp x)),
          continuumStrainField δu x - δεp x⟫_ℝ +
        ⟪gradient ψp (εp x + s • δεp x), δεp x⟫_ℝ +
        deriv W (lam x + s * δlam x) * δlam x‖ ≤ bound x)
    (h_bound_int : IntegrableOn bound Ω volume)
    (hσ_int : IntegrableOn
      (fun x ↦ ⟪gradient φ (continuumStrainField u x - εp x), continuumStrainField δu x⟫_ℝ)
      Ω volume)
    (hξ_int : IntegrableOn
      (fun x ↦ -⟪gradient φ (continuumStrainField u x - εp x) - gradient ψp (εp x),
          δεp x⟫_ℝ + deriv W (lam x) * δlam x) Ω volume) :
    let σ := fun x ↦ gradient φ (continuumStrainField u x - εp x)
    let σp := fun x ↦ gradient ψp (εp x)
    let R := fun x ↦ deriv W (lam x)
    let ξ := fun x ↦ σ x - σp x
    HasDerivAt
      (fun s : ℝ ↦ singleMechFunctional Ω φ ψp W ℓ (u + s • δu) (εp + s • δεp)
        (fun x ↦ lam x + s * δlam x))
      (continuumEquilibriumVar Ω σ ℓ δu + ∫ x in Ω, (-⟪ξ x, δεp x⟫_ℝ + R x * δlam x)) 0 := by
  intro σ σp R ξ
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s x ↦
    φ (continuumStrainField (u + s • δu) x - (εp x + s • δεp x)) +
      ψp (εp x + s • δεp x) + W (lam x + s * δlam x)
  let F' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s x ↦
    ⟪gradient φ (continuumStrainField u x + s • continuumStrainField δu x -
        (εp x + s • δεp x)),
      continuumStrainField δu x - δεp x⟫_ℝ +
      ⟪gradient ψp (εp x + s • δεp x), δεp x⟫_ℝ +
      deriv W (lam x + s * δlam x) * δlam x
  have hF₀ : Integrable (F 0) (volume.restrict Ω) := by
    have h0 : F 0 = fun x ↦ φ (continuumStrainField u x - εp x) + ψp (εp x) + W (lam x) := by
      funext x
      simp [F]
    rw [h0]
    exact hF_int
  have hF'₀ : AEStronglyMeasurable (F' 0) (volume.restrict Ω) := by
    simpa [F', zero_smul, zero_mul, add_zero] using hF'_meas
  have hderiv_ae : ∀ᵐ x ∂(volume.restrict Ω),
      ∀ s ∈ Metric.ball (0 : ℝ) r, HasDerivAt (fun t ↦ F t x) (F' s x) s := by
    filter_upwards [ae_restrict_mem hΩ] with x hx s hs
    exact hasDerivAt_singleMechIntegrand (hu x hx) (hδu x hx) (hφ x hx s hs)
      (hψp x hx s hs) (hW x hx s hs)
  have hint_deriv :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0 hr)
      hF_meas hF₀ hF'₀ h_bound h_bound_int hderiv_ae).2
  have hℓ : HasDerivAt (fun s : ℝ ↦ ℓ (u + s • δu)) (ℓ δu) 0 := by
    have hsum : (fun s : ℝ ↦ ℓ (u + s • δu)) = fun s : ℝ ↦ ℓ u + s * ℓ δu := by
      funext s
      rw [ℓ.map_add, ℓ.map_smul, smul_eq_mul]
    rw [hsum]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ℓ δu)).const_add (ℓ u)
  have hsplit :
      (∫ x in Ω, F' 0 x) - ℓ δu =
        continuumEquilibriumVar Ω σ ℓ δu + ∫ x in Ω, (-⟪ξ x, δεp x⟫_ℝ + R x * δlam x) := by
    have hpoint :
        (fun x ↦ F' 0 x) =
          (fun x ↦ ⟪σ x, continuumStrainField δu x⟫_ℝ +
            (-⟪ξ x, δεp x⟫_ℝ + R x * δlam x)) := by
      funext x
      simp only [F', σ, σp, R, ξ, zero_smul, zero_mul, add_zero]
      rw [inner_sub_left, inner_sub_right]
      ring
    rw [hpoint, integral_add hσ_int hξ_int, continuumEquilibriumVar_apply]
    ring
  rw [← hsplit]
  have hsub := hint_deriv.sub hℓ
  have hfun :
      (fun s : ℝ ↦ singleMechFunctional Ω φ ψp W ℓ (u + s • δu) (εp + s • δεp)
        (fun x ↦ lam x + s * δlam x)) =
      (fun s : ℝ ↦ (∫ x in Ω, F s x) - ℓ (u + s • δu)) := by
    funext s
    simp [singleMechFunctional_apply, F]
  rw [hfun]
  exact hsub

/-- Weak equilibrium characterizes vanishing of `continuumEquilibriumVar Ω σ ℓ δu`
(`eq:ss_weak_equilibrium`). -/
theorem continuum_weak_equilibrium_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {ℓ : (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ}
    {δu : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    continuumEquilibriumVar Ω σ ℓ δu = 0 ↔
      (∫ x in Ω, ⟪σ x, continuumStrainField δu x⟫_ℝ) = ℓ δu := by
  rw [continuumEquilibriumVar_apply, sub_eq_zero]

/-- Restricting the continuum internal variation along `δεp x = δlam x • M x` produces
`-∫ x in Ω, reducedForce (ξ x) (M x) (R x) * δlam x` (`eq:ss_tangent_M`,
`eq:first_variation_direction`, `eq:obstruction`). -/
theorem continuum_plastic_variation_along_tangent {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    {ξ M δεp : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {R δlam : EuclideanSpace ℝ (Fin d) → ℝ}
    (hpath : ∀ x ∈ Ω, δεp x = δlam x • M x) :
    (∫ x in Ω, (-⟪ξ x, δεp x⟫_ℝ + R x * δlam x)) =
      -∫ x in Ω, reducedForce (ξ x) (M x) (R x) * δlam x := by
  rw [← integral_neg]
  have hcongr : (fun x ↦ -⟪ξ x, δεp x⟫_ℝ + R x * δlam x) =ᵐ[volume.restrict Ω]
      (fun x ↦ -(reducedForce (ξ x) (M x) (R x) * δlam x)) := by
    filter_upwards [ae_restrict_mem hΩ] with x hx
    rw [hpath x hx, real_inner_comm (δlam x • M x) (ξ x),
      Matrix.frobenius_inner_smul_left, RCLike.conj_to_real,
      real_inner_comm (ξ x) (M x), reducedForce_apply]
    ring
  exact integral_congr_ae hcongr

/-! ### 3. One-Sided Stationarity and Active Consistency -/

/-- `IsDirectionalKKT F δlam` is equivalent to `Complementarity.IsNCPSolution (fun _ ↦ -F) δlam`
(`eq:ss_variational_inequality` and `eq:KT`). -/
theorem isDirectionalKKT_iff_isNCPSolution {ιA : Type*} (F δlam : ιA → ℝ) :
    IsDirectionalKKT F δlam ↔ Complementarity.IsNCPSolution (fun _ ↦ -F) δlam := by
  rw [isDirectionalKKT_iff, Complementarity.isNCPSolution_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hF, hlam, hcomp⟩
    refine ⟨hlam, fun a ↦ neg_nonneg.mpr (hF a), fun a ↦ ?_⟩
    have h := hcomp a
    simp only [Pi.neg_apply, mul_neg]
    linarith
  · rintro ⟨hlam, hnegF, hcomp⟩
    refine ⟨fun a ↦ neg_nonneg.mp (hnegF a), hlam, fun a ↦ ?_⟩
    have h := hcomp a
    simp only [Pi.neg_apply, mul_neg] at h
    linarith

/-- `IsDirectionalKKT F δlam` is equivalent to Stampacchia variational inequality membership
on the nonnegative orthant in `EuclideanSpace ℝ ιA` (`eq:ss_variational_inequality`). -/
theorem isDirectionalKKT_iff_isVariationalInequalitySol {ιA : Type*} [Fintype ιA]
    (F δlam : ιA → ℝ) :
    IsDirectionalKKT F δlam ↔
      GameTheory.IsVariationalInequalitySol {η : EuclideanSpace ℝ ιA | ∀ a, 0 ≤ η a}
        (fun _ ↦ WithLp.toLp 2 (-F)) (WithLp.toLp 2 δlam) := by
  rw [isDirectionalKKT_iff_isNCPSolution]
  simpa using Complementarity.isNCPSolution_iff_isVariationalInequalitySol
    (fun _ : ιA → ℝ ↦ -F) (WithLp.toLp 2 δlam)

/-- Explicit finite-sum variational inequality characterization of `IsDirectionalKKT`
(`eq:ss_variational_inequality` ↔ `eq:KT`). -/
theorem isDirectionalKKT_iff_variational_sum {ιA : Type*} [Fintype ιA] (F δlam : ιA → ℝ) :
    IsDirectionalKKT F δlam ↔
      (∀ a, 0 ≤ δlam a) ∧ ∀ η : ιA → ℝ, (∀ a, 0 ≤ η a) →
        0 ≤ ∑ a, (-F a) * (η a - δlam a) := by
  rw [isDirectionalKKT_iff_isVariationalInequalitySol, GameTheory.isVariationalInequalitySol_iff]
  constructor
  · rintro ⟨hmem, hvi⟩
    refine ⟨fun a ↦ hmem a, fun η hη ↦ ?_⟩
    have h := hvi (WithLp.toLp 2 η) hη
    rw [PiLp.inner_apply] at h
    simpa [RCLike.inner_apply, conj_trivial, mul_comm] using h
  · rintro ⟨hlam, hvi⟩
    refine ⟨hlam, fun η hη ↦ ?_⟩
    have h := hvi η.ofLp hη
    rw [PiLp.inner_apply]
    simpa [RCLike.inner_apply, conj_trivial, mul_comm] using h

/-- Time-parameterization invariance of `IsDirectionalKKT` along `δlam a = dlam a * δt` with
`δt > 0`. -/
theorem isDirectionalKKT_smul_pos_iff {ιA : Type*} {F dlam : ιA → ℝ} {δt : ℝ} (hδt : 0 < δt) :
    IsDirectionalKKT F (fun a ↦ dlam a * δt) ↔ IsDirectionalKKT F dlam := by
  rw [isDirectionalKKT_iff, isDirectionalKKT_iff]
  have hne : δt ≠ 0 := ne_of_gt hδt
  refine ⟨?_, ?_⟩
  · rintro ⟨hF, hlam, hcomp⟩
    refine ⟨hF, fun a ↦ nonneg_of_mul_nonneg_left (hlam a) hδt, fun a ↦ ?_⟩
    have h := hcomp a
    rw [← mul_assoc] at h
    exact (mul_eq_zero.mp h).resolve_right hne
  · rintro ⟨hF, hlam, hcomp⟩
    refine ⟨hF, fun a ↦ mul_nonneg (hlam a) hδt.le, fun a ↦ ?_⟩
    rw [← mul_assoc, hcomp a, zero_mul]

/-- Multi-mechanism internal first-variation reduction along `δz I x = ∑ a, δlam a x • M I a x`
yielding `-∫ Ω, ∑ a, multiReducedForce (X x) (fun I a ↦ M I a x) (R x) a * δlam a x`
(`eq:ss_general_internal_variation_theorem`, `eq:ss_general_tangent_theorem`). -/
theorem multi_internal_variation_along_tangent {d : ℕ} {ιI ιA : Type*}
    [Fintype ιI] [Fintype ιA] {Z : ιI → Type*}
    [∀ I, NormedAddCommGroup (Z I)] [∀ I, InnerProductSpace ℝ (Z I)]
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (X : EuclideanSpace ℝ (Fin d) → ∀ I, Z I)
    (M : ∀ I, ιA → EuclideanSpace ℝ (Fin d) → Z I)
    (R : EuclideanSpace ℝ (Fin d) → ιA → ℝ)
    (δlam : ιA → EuclideanSpace ℝ (Fin d) → ℝ) :
    (∫ x in Ω,
      (-∑ I, ⟪X x I, ∑ a, δlam a x • M I a x⟫_ℝ + ∑ a, R x a * δlam a x)) =
      -∫ x in Ω, ∑ a, multiReducedForce (X x) (fun I b ↦ M I b x) (R x) a * δlam a x := by
  rw [← integral_neg]
  have hfun :
      (fun x ↦ -∑ I, ⟪X x I, ∑ a, δlam a x • M I a x⟫_ℝ + ∑ a, R x a * δlam a x) =
        (fun x ↦ -(∑ a, multiReducedForce (X x) (fun I b ↦ M I b x) (R x) a * δlam a x)) := by
    funext x
    simp only [multiReducedForce_apply, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    have hswap :
        (∑ I : ιI, ⟪X x I, ∑ a : ιA, δlam a x • M I a x⟫_ℝ) =
          ∑ a : ιA, (∑ I : ιI, ⟪X x I, M I a x⟫_ℝ) * δlam a x := by
      simp_rw [inner_sum, inner_smul_right, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun I _ ↦ by ring
    rw [hswap]
    have hsum_eq :
        (∑ a : ιA, ∑ I : ιI, ⟪X x I, M I a x⟫_ℝ * δlam a x) =
          ∑ a : ιA, (∑ I : ιI, ⟪X x I, M I a x⟫_ℝ) * δlam a x :=
      Finset.sum_congr rfl fun a _ ↦ (Finset.sum_mul _ _ _).symm
    rw [← hsum_eq]
    ring
  rw [hfun]

/-- Evaluating the multi-mechanism variation along a single direction `a₀` with scalar field
`η` isolates `-∫ Ω, multiReducedForce (X x) (fun I b ↦ M I b x) (R x) a₀ * η x`
(`eq:ss_directional_theorem_statement`). -/
theorem multi_internal_variation_single_direction {d : ℕ} {ιI ιA : Type*}
    [Fintype ιI] [Fintype ιA] [DecidableEq ιA] {Z : ιI → Type*}
    [∀ I, NormedAddCommGroup (Z I)] [∀ I, InnerProductSpace ℝ (Z I)]
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (X : EuclideanSpace ℝ (Fin d) → ∀ I, Z I)
    (M : ∀ I, ιA → EuclideanSpace ℝ (Fin d) → Z I)
    (R : EuclideanSpace ℝ (Fin d) → ιA → ℝ)
    (a₀ : ιA) (η : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∫ x in Ω,
      (-∑ I, ⟪X x I, ∑ a, (if a = a₀ then η x else 0) • M I a x⟫_ℝ +
        ∑ a, R x a * (if a = a₀ then η x else 0))) =
      -∫ x in Ω, multiReducedForce (X x) (fun I b ↦ M I b x) (R x) a₀ * η x := by
  rw [multi_internal_variation_along_tangent]
  congr 1
  have hfun :
      (fun x ↦ ∑ a, multiReducedForce (X x) (fun I b ↦ M I b x) (R x) a *
          (if a = a₀ then η x else 0)) =
        (fun x ↦ multiReducedForce (X x) (fun I b ↦ M I b x) (R x) a₀ * η x) := by
    funext x
    rw [Finset.sum_eq_single a₀]
    · simp
    · intro a _ ha
      simp [ha]
    · intro ha
      exact absurd (Finset.mem_univ a₀) ha
  rw [hfun]

/-- Reparameterized plastic direction $\widetilde{\mathcal{M}}_{Ia} = \mathcal{M}_{Ia} / h'_a$
(`eq:ss_reparameterized_direction_objects`). -/
noncomputable def reparamDirection {ιI ιA : Type*} {Z : ιI → Type*}
    [∀ I, SMul ℝ (Z I)] (h' : ιA → ℝ) (M : ∀ I, ιA → Z I) (I : ιI) (a : ιA) : Z I :=
  (h' a)⁻¹ • M I a

theorem reparamDirection_def {ιI ιA : Type*} {Z : ιI → Type*} [∀ I, SMul ℝ (Z I)]
    (h' : ιA → ℝ) (M : ∀ I, ιA → Z I) :
    reparamDirection h' M = fun I a ↦ (h' a)⁻¹ • M I a := by rfl

@[simp, grind =]
theorem reparamDirection_apply {ιI ιA : Type*} {Z : ιI → Type*} [∀ I, SMul ℝ (Z I)]
    (h' : ιA → ℝ) (M : ∀ I, ιA → Z I) (I : ιI) (a : ιA) :
    reparamDirection h' M I a = (h' a)⁻¹ • M I a := by rfl

/-- Reparameterized resistance $\widetilde{R}_a = R_a / h'_a$
(`eq:ss_reparameterized_direction_objects`). -/
noncomputable def reparamResistance {ιA : Type*} (h' R : ιA → ℝ) (a : ιA) : ℝ :=
  R a / h' a

theorem reparamResistance_def {ιA : Type*} (h' R : ιA → ℝ) :
    reparamResistance h' R = fun a ↦ R a / h' a := by rfl

@[simp, grind =]
theorem reparamResistance_apply {ιA : Type*} (h' R : ιA → ℝ) (a : ιA) :
    reparamResistance h' R a = R a / h' a := by rfl

/-- Reparameterized reduced driving force $\widetilde{F}_a = F_a / h'_a$
(`eq:ss_reparameterized_direction_objects`). -/
noncomputable def reparamReducedForce {ιI ιA : Type*} [Fintype ιI] {Z : ιI → Type*}
    [∀ I, NormedAddCommGroup (Z I)] [∀ I, InnerProductSpace ℝ (Z I)]
    (h' : ιA → ℝ) (X : ∀ I, Z I) (M : ∀ I, ιA → Z I) (R : ιA → ℝ) (a : ιA) : ℝ :=
  multiReducedForce X (reparamDirection h' M) (reparamResistance h' R) a

theorem reparamReducedForce_def {ιI ιA : Type*} [Fintype ιI] {Z : ιI → Type*}
    [∀ I, NormedAddCommGroup (Z I)] [∀ I, InnerProductSpace ℝ (Z I)]
    (h' : ιA → ℝ) (X : ∀ I, Z I) (M : ∀ I, ιA → Z I) (R : ιA → ℝ) :
    reparamReducedForce h' X M R =
      multiReducedForce X (reparamDirection h' M) (reparamResistance h' R) := by rfl

@[simp, grind =]
theorem reparamReducedForce_apply {ιI ιA : Type*} [Fintype ιI] {Z : ιI → Type*}
    [∀ I, NormedAddCommGroup (Z I)] [∀ I, InnerProductSpace ℝ (Z I)]
    (h' : ιA → ℝ) (X : ∀ I, Z I) (M : ∀ I, ιA → Z I) (R : ιA → ℝ) (a : ιA) :
    reparamReducedForce h' X M R a =
      multiReducedForce X (reparamDirection h' M) (reparamResistance h' R) a := by rfl

theorem reparamReducedForce_eq_div {ιI ιA : Type*} [Fintype ιI] {Z : ιI → Type*}
    [∀ I, NormedAddCommGroup (Z I)] [∀ I, InnerProductSpace ℝ (Z I)]
    (h' : ιA → ℝ) (X : ∀ I, Z I) (M : ∀ I, ιA → Z I) (R : ιA → ℝ) (a : ιA) :
    reparamReducedForce h' X M R a = multiReducedForce X M R a / h' a := by
  rw [reparamReducedForce_apply, multiReducedForce_apply, multiReducedForce_apply,
    reparamResistance_apply]
  simp only [reparamDirection_apply, inner_smul_right, ← Finset.mul_sum, div_eq_inv_mul]
  ring

theorem reparamReducedForce_nonpos_iff {ιI ιA : Type*} [Fintype ιI] {Z : ιI → Type*}
    [∀ I, NormedAddCommGroup (Z I)] [∀ I, InnerProductSpace ℝ (Z I)]
    {h' : ιA → ℝ} (hh' : ∀ a, 0 < h' a) (X : ∀ I, Z I) (M : ∀ I, ιA → Z I) (R : ιA → ℝ)
    (a : ιA) :
    reparamReducedForce h' X M R a ≤ 0 ↔ multiReducedForce X M R a ≤ 0 := by
  rw [reparamReducedForce_eq_div]
  have hpos : 0 < h' a := hh' a
  constructor
  · intro h
    by_contra hlt
    have hgt : 0 < multiReducedForce X M R a := not_le.mp hlt
    have hdiv : 0 < multiReducedForce X M R a / h' a := div_pos hgt hpos
    linarith
  · intro h
    exact div_nonpos_of_nonpos_of_nonneg h hpos.le

theorem reparamReducedForce_eq_zero_iff {ιI ιA : Type*} [Fintype ιI] {Z : ιI → Type*}
    [∀ I, NormedAddCommGroup (Z I)] [∀ I, InnerProductSpace ℝ (Z I)]
    {h' : ιA → ℝ} (hh' : ∀ a, h' a ≠ 0) (X : ∀ I, Z I) (M : ∀ I, ιA → Z I) (R : ιA → ℝ)
    (a : ιA) :
    reparamReducedForce h' X M R a = 0 ↔ multiReducedForce X M R a = 0 := by
  rw [reparamReducedForce_eq_div, div_eq_zero_iff, or_iff_left (hh' a)]

theorem reparamDirection_increment_eq {ιI ιA : Type*} [Fintype ιA] {Z : ιI → Type*}
    [∀ I, AddCommGroup (Z I)] [∀ I, Module ℝ (Z I)]
    {h' : ιA → ℝ} (hh' : ∀ a, h' a ≠ 0) (M : ∀ I, ιA → Z I) (δlam : ιA → ℝ) (I : ιI) :
    ∑ a, (h' a * δlam a) • reparamDirection h' M I a = ∑ a, δlam a • M I a := by
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [reparamDirection_apply, smul_smul, mul_assoc, mul_comm (δlam a) (h' a)⁻¹, ← mul_assoc,
    mul_inv_cancel₀ (hh' a), one_mul]

theorem isDirectionalKKT_reparam_iff {ιI ιA : Type*} [Fintype ιI] {Z : ιI → Type*}
    [∀ I, NormedAddCommGroup (Z I)] [∀ I, InnerProductSpace ℝ (Z I)]
    {h' : ιA → ℝ} (hh' : ∀ a, 0 < h' a) (X : ∀ I, Z I) (M : ∀ I, ιA → Z I)
    (R δlam : ιA → ℝ) :
    IsDirectionalKKT (reparamReducedForce h' X M R) (fun a ↦ h' a * δlam a) ↔
      IsDirectionalKKT (multiReducedForce X M R) δlam := by
  rw [isDirectionalKKT_iff, isDirectionalKKT_iff]
  constructor
  · rintro ⟨hF, hlam, hcomp⟩
    refine ⟨fun a ↦ (reparamReducedForce_nonpos_iff hh' X M R a).mp (hF a),
      fun a ↦ nonneg_of_mul_nonneg_right (hlam a) (hh' a), fun a ↦ ?_⟩
    have h := hcomp a
    rw [reparamReducedForce_eq_div] at h
    have hne : h' a ≠ 0 := ne_of_gt (hh' a)
    calc
      multiReducedForce X M R a * δlam a =
          (multiReducedForce X M R a / h' a) * (h' a * δlam a) := by field_simp [hne]
      _ = 0 := h
  · rintro ⟨hF, hlam, hcomp⟩
    refine ⟨fun a ↦ (reparamReducedForce_nonpos_iff hh' X M R a).mpr (hF a),
      fun a ↦ mul_nonneg (hh' a).le (hlam a), fun a ↦ ?_⟩
    rw [reparamReducedForce_eq_div]
    have hne : h' a ≠ 0 := ne_of_gt (hh' a)
    calc
      (multiReducedForce X M R a / h' a) * (h' a * δlam a) =
          multiReducedForce X M R a * δlam a := by field_simp [hne]
      _ = 0 := hcomp a

/-- Reduced active Jacobian matrix $\mathcal{J}^{\mathrm{red}}_{ab} = \mathrm{D} F_a[\bm v_b]$
indexed by the active mechanism subtype `{a // a ∈ A}`
(`eq:ss_reduced_jacobian_consistency`). -/
noncomputable def reducedJacobianMatrix {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {ιA : Type*} (F : ιA → Q → ℝ) (q : Q) (v : ιA → Q) (A : Finset ιA) :
    Matrix {a // a ∈ A} {a // a ∈ A} ℝ :=
  Matrix.of fun a b ↦ fderiv ℝ (F a.1) q (v b.1)

theorem reducedJacobianMatrix_def {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {ιA : Type*} (F : ιA → Q → ℝ) (q : Q) (v : ιA → Q) (A : Finset ιA) :
    reducedJacobianMatrix F q v A = Matrix.of fun a b ↦ fderiv ℝ (F a.1) q (v b.1) := by rfl

@[simp, grind =]
theorem reducedJacobianMatrix_apply {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {ιA : Type*} (F : ιA → Q → ℝ) (q : Q) (v : ιA → Q) (A : Finset ιA)
    (a b : {x // x ∈ A}) :
    reducedJacobianMatrix F q v A a b = fderiv ℝ (F a.1) q (v b.1) := by rfl

/-- External-state contribution
$\delta F_a^{\mathrm{ext}} = \mathrm{D} F_a[\delta\bm q^{\mathrm{ext}}]$
restricted to the active mechanism subtype (`eq:ss_reduced_jacobian_consistency`). -/
noncomputable def externalForceVar {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {ιA : Type*} (F : ιA → Q → ℝ) (q δq_ext : Q) (A : Finset ιA)
    (a : {x // x ∈ A}) : ℝ :=
  fderiv ℝ (F a.1) q δq_ext

theorem externalForceVar_def {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {ιA : Type*} (F : ιA → Q → ℝ) (q δq_ext : Q) (A : Finset ιA) :
    externalForceVar F q δq_ext A = fun a ↦ fderiv ℝ (F a.1) q δq_ext := by rfl

@[simp, grind =]
theorem externalForceVar_apply {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {ιA : Type*} (F : ιA → Q → ℝ) (q δq_ext : Q) (A : Finset ιA) (a : {x // x ∈ A}) :
    externalForceVar F q δq_ext A a = fderiv ℝ (F a.1) q δq_ext := by rfl

/-- Active consistency expansion
$\delta F_a = \delta F_a^{\mathrm{ext}} + \sum_{b \in \mathcal{A}} \mathcal{J}^{\mathrm{red}}_{ab}
\delta\lambda_b$ (`eq:ss_reduced_jacobian_consistency`). -/
theorem active_consistency_expansion {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {ιA : Type*} (F : ιA → Q → ℝ) (q δq_ext : Q) (v : ιA → Q) (A : Finset ιA)
    (δlam : {x // x ∈ A} → ℝ) (a : {x // x ∈ A}) :
    fderiv ℝ (F a.1) q (δq_ext + ∑ b : {x // x ∈ A}, δlam b • v b.1) =
      externalForceVar F q δq_ext A a +
        (reducedJacobianMatrix F q v A *ᵥ δlam) a := by
  rw [map_add, map_sum]
  simp only [map_smul, smul_eq_mul, externalForceVar_apply, Matrix.mulVec, dotProduct,
    reducedJacobianMatrix_apply]
  congr 1
  refine Finset.sum_congr rfl fun b _ ↦ mul_comm _ _

/-- Nonsingular active-set multiplier solution
$\delta\bm\lambda_{\mathcal{A}} = -(\bm J^{\mathrm{red}}_{\mathcal{A}})^{-1}
\delta\bm F^{\mathrm{ext}}_{\mathcal{A}}$ (`eq:ss_reduced_jacobian_multiplier`). -/
theorem reducedJacobian_consistency_iff_eq_neg_inv_mulVec {Q : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {ιA : Type*} [DecidableEq ιA]
    (F : ιA → Q → ℝ) (q δq_ext : Q) (v : ιA → Q) (A : Finset ιA)
    (hJ : IsUnit (reducedJacobianMatrix F q v A).det) (δlam : {x // x ∈ A} → ℝ) :
    (∀ a : {x // x ∈ A},
      fderiv ℝ (F a.1) q (δq_ext + ∑ b : {x // x ∈ A}, δlam b • v b.1) = 0) ↔
      δlam = -((reducedJacobianMatrix F q v A)⁻¹ *ᵥ externalForceVar F q δq_ext A) := by
  let J := reducedJacobianMatrix F q v A
  constructor
  · intro hcons
    have hsys : J *ᵥ δlam = -externalForceVar F q δq_ext A := by
      ext a
      have ha := hcons a
      rw [active_consistency_expansion] at ha
      simp only [Pi.neg_apply]
      linarith
    calc
      δlam = (1 : Matrix {x // x ∈ A} {x // x ∈ A} ℝ) *ᵥ δlam := by simp
      _ = (J⁻¹ * J) *ᵥ δlam := by rw [Matrix.nonsing_inv_mul J hJ]
      _ = J⁻¹ *ᵥ (J *ᵥ δlam) := by rw [Matrix.mulVec_mulVec]
      _ = J⁻¹ *ᵥ (-externalForceVar F q δq_ext A) := by rw [hsys]
      _ = -(J⁻¹ *ᵥ externalForceVar F q δq_ext A) := by rw [Matrix.mulVec_neg]
  · intro hδ a
    rw [active_consistency_expansion, hδ, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv J hJ, Matrix.one_mulVec]
    simp

/-- Concrete non-vacuity check on `Fin 2` for
`reducedJacobian_consistency_iff_eq_neg_inv_mulVec`. -/
theorem exists_nonsingular_reducedJacobian_fin_two :
    ∃ (F : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ) (q δq_ext : EuclideanSpace ℝ (Fin 2))
      (v : Fin 2 → EuclideanSpace ℝ (Fin 2)) (A : Finset (Fin 2)),
      IsUnit (reducedJacobianMatrix F q v A).det ∧
      ∃ δlam : {x // x ∈ A} → ℝ,
        (∀ a : {x // x ∈ A},
          fderiv ℝ (F a.1) q (δq_ext + ∑ b : {x // x ∈ A}, δlam b • v b.1) = 0) ∧
        (∀ a : {x // x ∈ A}, 0 < δlam a) := by
  let F : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x ↦ -(x i)
  let q : EuclideanSpace ℝ (Fin 2) := 0
  let δq_ext : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-2, -3]
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i 1
  let A : Finset (Fin 2) := Finset.univ
  have hF_fderiv : ∀ i : Fin 2, fderiv ℝ (F i) q = -(EuclideanSpace.proj i :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by
    intro i
    have hlin : F i = fun x ↦ -(EuclideanSpace.proj i x) := rfl
    rw [hlin]
    exact (-(EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).fderiv
  have hJ_eq : reducedJacobianMatrix F q v A = -(1 : Matrix {x // x ∈ A} {x // x ∈ A} ℝ) := by
    ext a b
    rw [reducedJacobianMatrix_apply, hF_fderiv a.1]
    simp only [neg_apply, EuclideanSpace.proj, v, Matrix.neg_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; simp [EuclideanSpace.single]
    · have hne : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
      simp [hab, hne, EuclideanSpace.single]
  have hdet : IsUnit (reducedJacobianMatrix F q v A).det := by
    rw [hJ_eq]
    have hcard : Fintype.card {x // x ∈ A} = 2 := by simp [A]
    rw [Matrix.det_neg, Matrix.det_one, hcard]
    norm_num
  refine ⟨F, q, δq_ext, v, A, hdet,
    -((reducedJacobianMatrix F q v A)⁻¹ *ᵥ externalForceVar F q δq_ext A), ?_, ?_⟩
  · exact (reducedJacobian_consistency_iff_eq_neg_inv_mulVec F q δq_ext v A hdet _).2 rfl
  · intro a
    have hinv : (reducedJacobianMatrix F q v A)⁻¹ =
        -(1 : Matrix {x // x ∈ A} {x // x ∈ A} ℝ) := by
      apply Matrix.inv_eq_left_inv
      rw [hJ_eq]
      simp
    rw [hinv, Matrix.neg_mulVec, neg_neg, Matrix.one_mulVec,
      externalForceVar_apply, hF_fderiv a.1]
    simp only [neg_apply, EuclideanSpace.proj, δq_ext]
    fin_cases a <;> norm_num

end Papers.arxiv_2608_25991
