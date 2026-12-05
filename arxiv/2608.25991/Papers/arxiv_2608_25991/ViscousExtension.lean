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

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Defs
public import Papers.arxiv_2608_25991.Defs
public import Papers.arxiv_2608_25991.VariationalFoundation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.ConjExponents
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Viscous Extension and the Rate-Independent Limit

Formalization of Section 5 (`\label{sec:ss_viscous}`, lines 2039--2158) of Huilong Ren
(`arXiv:2608.25991v1`) under standard Lean axioms: the continuous viscous rate functional,
normal-cone / variational-inequality stationarity, general overstress equality, Perzyna power-law
overstress inversion, Young--Fenchel duality and force-space dual differentiation, coupled
symmetric positive-definite quadratic viscosity, viscous dissipation nonnegativity, and the
vanishing-viscosity convergence to the rate-independent Kuhn--Tucker graph.

## Main declarations

- `reducedRateIntegrand`, `reducedRateFunctional`,
  `reducedRateFunctional_eq_internal_variation_add`, `hasDerivAt_reducedRateIntegrand`,
  `hasDerivAt_reducedRateIntegrand_of_hasFDerivAt`, `hasGradientAt_separable_of_hasDerivAt`,
  `hasDerivAt_reducedRateFunctional`, `isDirectionalKKT_viscous_iff_variational_sum`,
  `isDirectionalKKT_viscous_iff_isVariationalInequalitySol`,
  `isDirectionalKKT_viscous_iff_deriv_nonneg`, `viscous_overstress_eq_of_pos`,
  `viscous_threshold_le`, `viscous_rate_eq_zero_of_lt`: continuous rate functional, Gâteaux
  first variation, normal-cone KKT equivalence, and overstress/threshold dichotomy.
- `hasDerivAt_perzynaModePotential`, `hasDerivAt_perzynaModePotential_zero`,
  `hasDerivAt_perzynaPotential_coord`, `hasGradientAt_perzynaPotential`, `perzynaRate_nonneg`,
  `perzynaDualPotential_nonneg`, `perzyna_overstress_iff`, `isDirectionalKKT_perzyna_iff`,
  `perzyna_young_fenchel_le`, `perzyna_young_fenchel_eq_iff`, `isGreatest_perzynaDualPotential`,
  `hasDerivAt_perzynaDualPotential`: Perzyna potential differentiation, overstress inversion,
  Fenchel--Legendre duality, and dual derivative identity.
- `coupledViscousPotential`, `hasDerivAt_coupledViscousPotential`,
  `hasGradientAt_coupledViscousPotential`, `coupledViscous_overstress_eq_of_pos`,
  `coupledViscous_rate_eq_inv_mulVec`, `coupledViscousPotential_nonneg`,
  `coupledViscousPotential_pos`: coupled quadratic viscous potential and linear overstress law.
- `viscousDissipation`, `viscousDissipation_nonneg`, `viscousDissipation_eq_power_of_kkt`,
  `viscousDissipation_perzyna_nonneg`, `viscousDissipation_coupled_nonneg`,
  `perzyna_overstress_le_and_mul`, `tendsto_perzynaRate_kkt`,
  `tendsto_perzynaRate_isScalarKKT`, `tendsto_perzynaPotential_isDirectionalKKT`,
  `viscous_coupled_and_perzyna_witness_fin_two`: viscous dissipation nonnegativity, rate-independent
  vanishing-viscosity limit, and finite-dimensional non-vacuity witness.

## Source correspondence

- `main.tex` (`arXiv:2608.25991v1`, §5, lines 2039--2158):
  `\label{sec:ss_viscous}`, `\label{eq:ss_vp_dissipation}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_25991

open Filter Matrix MeasureTheory
open scoped InnerProductSpace Topology

/-! ### 1. Continuous Rate Functional and Normal-Cone Stationarity -/

/-- Pointwise integrand $-\bm F \cdot \dot{\bm\lambda} + \mathcal{V}(\dot{\bm\lambda})$ of
the internal reduced rate functional. -/
def reducedRateIntegrand {ιA : Type*} [Fintype ιA] (F : ιA → ℝ)
    (V : (ιA → ℝ) → ℝ) (dlam : ιA → ℝ) : ℝ :=
  -(∑ a, F a * dlam a) + V dlam

theorem reducedRateIntegrand_def {ιA : Type*} [Fintype ιA] (F : ιA → ℝ) (V : (ιA → ℝ) → ℝ) :
    reducedRateIntegrand F V = fun dlam ↦ -(∑ a, F a * dlam a) + V dlam := by rfl

@[simp, grind =]
theorem reducedRateIntegrand_apply {ιA : Type*} [Fintype ιA] (F : ιA → ℝ)
    (V : (ιA → ℝ) → ℝ) (dlam : ιA → ℝ) :
    reducedRateIntegrand F V dlam = -(∑ a, F a * dlam a) + V dlam := by rfl

/-- Internal reduced continuous rate functional
$\mathcal{P}_{t,\mathrm{int}} = \int_\Omega [-\bm F(x) \cdot \dot{\bm\lambda}(x) +
\mathcal{V}(\dot{\bm\lambda}(x))]\,\mathrm{d}x$ on a spatial domain $\Omega$. -/
noncomputable def reducedRateFunctional {d : ℕ} {ιA : Type*} [Fintype ιA]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (F : EuclideanSpace ℝ (Fin d) → ιA → ℝ)
    (V : (ιA → ℝ) → ℝ) (dlam : EuclideanSpace ℝ (Fin d) → ιA → ℝ) : ℝ :=
  ∫ x in Ω, reducedRateIntegrand (F x) V (dlam x)

theorem reducedRateFunctional_def {d : ℕ} {ιA : Type*} [Fintype ιA]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (F : EuclideanSpace ℝ (Fin d) → ιA → ℝ)
    (V : (ιA → ℝ) → ℝ) :
    reducedRateFunctional Ω F V =
      fun dlam ↦ ∫ x in Ω, reducedRateIntegrand (F x) V (dlam x) := by rfl

@[simp, grind =]
theorem reducedRateFunctional_apply {d : ℕ} {ιA : Type*} [Fintype ιA]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (F : EuclideanSpace ℝ (Fin d) → ιA → ℝ)
    (V : (ιA → ℝ) → ℝ) (dlam : EuclideanSpace ℝ (Fin d) → ιA → ℝ) :
    reducedRateFunctional Ω F V dlam =
      ∫ x in Ω, reducedRateIntegrand (F x) V (dlam x) := by rfl

/-- At mechanical equilibrium along $\dot z_I = \sum_a \dot\lambda_a \mathcal{M}_{Ia}$, adding
the viscous rate integral to the internal power variation yields `reducedRateFunctional`. -/
theorem reducedRateFunctional_eq_internal_variation_add {d : ℕ} {ιI ιA : Type*}
    [Fintype ιI] [Fintype ιA] {Z : ιI → Type*}
    [∀ I, NormedAddCommGroup (Z I)] [∀ I, InnerProductSpace ℝ (Z I)]
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (X : EuclideanSpace ℝ (Fin d) → ∀ I, Z I)
    (M : ∀ I, ιA → EuclideanSpace ℝ (Fin d) → Z I)
    (R : EuclideanSpace ℝ (Fin d) → ιA → ℝ) (V : (ιA → ℝ) → ℝ)
    (dlam : EuclideanSpace ℝ (Fin d) → ιA → ℝ)
    (hF_int : IntegrableOn
      (fun x ↦ -(∑ a, multiReducedForce (X x) (fun I b ↦ M I b x) (R x) a * dlam x a))
      Ω volume)
    (hV_int : IntegrableOn (fun x ↦ V (dlam x)) Ω volume) :
    (∫ x in Ω, (-∑ I, ⟪X x I, ∑ a, dlam x a • M I a x⟫_ℝ + ∑ a, R x a * dlam x a)) +
      (∫ x in Ω, V (dlam x)) =
      reducedRateFunctional Ω
        (fun x ↦ multiReducedForce (X x) (fun I b ↦ M I b x) (R x)) V dlam := by
  have hvar := multi_internal_variation_along_tangent (Ω := Ω) X M R (fun a x ↦ dlam x a)
  rw [hvar, ← integral_neg, ← integral_add hF_int hV_int, reducedRateFunctional_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [reducedRateIntegrand_apply]

private lemma hasDerivAt_neg_linear_sum {ιA : Type*} [Fintype ιA] (F dlam η : ιA → ℝ) :
    HasDerivAt (fun s : ℝ ↦ -(∑ a, F a * (dlam a + s * η a))) (-(∑ a, F a * η a)) 0 := by
  have hrew : (fun s : ℝ ↦ -(∑ a, F a * (dlam a + s * η a))) =
      fun s : ℝ ↦ -(∑ a, F a * dlam a) + s * (-(∑ a, F a * η a)) := by
    funext s
    simp only [mul_add, Finset.sum_add_distrib]
    have hmul : ∑ a, F a * (s * η a) = s * ∑ a, F a * η a := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    linarith
  rw [hrew]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (-(∑ a, F a * η a))).const_add
    (-(∑ a, F a * dlam a))

/-- Gâteaux derivative of `reducedRateIntegrand F V` at `dlam` along `η` when `V` has Euclidean
gradient `gradV` at `dlam`. -/
theorem hasDerivAt_reducedRateIntegrand {ιA : Type*} [Fintype ιA]
    (F : ιA → ℝ) {V : (ιA → ℝ) → ℝ} {gradV dlam : ιA → ℝ}
    (hV : HasGradientAt (fun v : EuclideanSpace ℝ ιA ↦ V v.ofLp)
      (WithLp.toLp 2 gradV) (WithLp.toLp 2 dlam)) (η : ιA → ℝ) :
    HasDerivAt (fun s : ℝ ↦ reducedRateIntegrand F V (fun a ↦ dlam a + s * η a))
      (∑ a, (-F a + gradV a) * η a) 0 := by
  let x₀ : EuclideanSpace ℝ ιA := WithLp.toLp 2 dlam
  let v₀ : EuclideanSpace ℝ ιA := WithLp.toLp 2 η
  have hline : HasDerivAt (fun s : ℝ ↦ x₀ + s • v₀) v₀ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v₀).const_add x₀
  have hV' : HasFDerivAt (fun v : EuclideanSpace ℝ ιA ↦ V v.ofLp)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ιA) (WithLp.toLp 2 gradV))
      (x₀ + (0 : ℝ) • v₀) := by simpa [x₀] using hV.hasFDerivAt
  have hV_comp : HasDerivAt (fun s : ℝ ↦ V (fun a ↦ dlam a + s * η a))
      (∑ a, gradV a * η a) 0 := by
    have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ιA)
        (WithLp.toLp 2 gradV)) v₀ = ∑ a, gradV a * η a := by
      rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [v₀, RCLike.inner_apply, conj_trivial, mul_comm]
    have hc := hV'.comp_hasDerivAt 0 hline
    rw [hdual] at hc
    refine hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only [Function.comp_def]
    congr 1
  have hderiv_eq : -(∑ a, F a * η a) + ∑ a, gradV a * η a = ∑ a, (-F a + gradV a) * η a := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [← hderiv_eq]
  exact (hasDerivAt_neg_linear_sum F dlam η).fun_add hV_comp

/-- Gâteaux derivative of `reducedRateIntegrand F V` at `dlam` along `η` from a Fréchet
derivative `HasFDerivAt V dV dlam` on `ιA → ℝ`. -/
theorem hasDerivAt_reducedRateIntegrand_of_hasFDerivAt {ιA : Type*} [Fintype ιA]
    [DecidableEq ιA] (F : ιA → ℝ) {V : (ιA → ℝ) → ℝ} {dV : (ιA → ℝ) →L[ℝ] ℝ}
    {dlam : ιA → ℝ} (hV : HasFDerivAt V dV dlam) (η : ιA → ℝ) :
    HasDerivAt (fun s : ℝ ↦ reducedRateIntegrand F V (fun a ↦ dlam a + s * η a))
      (∑ a, (-F a + dV (Pi.single a 1)) * η a) 0 := by
  have hline : HasDerivAt (fun s : ℝ ↦ dlam + s • η) η 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const η).const_add dlam
  have hV' : HasFDerivAt V dV (dlam + (0 : ℝ) • η) := by simpa using hV
  have hV_comp : HasDerivAt (fun s : ℝ ↦ V (fun a ↦ dlam a + s * η a))
      (∑ a, dV (Pi.single a 1) * η a) 0 := by
    have hη : η = ∑ a, η a • Pi.single a (1 : ℝ) := by
      ext a; simp [Finset.sum_apply, Pi.single_apply]
    have hdV : dV η = ∑ a, dV (Pi.single a 1) * η a := by
      conv_lhs => rw [hη]
      simp only [map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
    have hc := hV'.comp_hasDerivAt 0 hline
    rw [hdV] at hc
    refine hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only [Function.comp_def]
    congr 1
  have hderiv_eq : -(∑ a, F a * η a) + ∑ a, dV (Pi.single a 1) * η a =
      ∑ a, (-F a + dV (Pi.single a 1)) * η a := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [← hderiv_eq]
  exact (hasDerivAt_neg_linear_sum F dlam η).fun_add hV_comp

/-- Coordinatewise `HasDerivAt` of a separable potential $\sum_a V_a(v_a)$ implies Euclidean
`HasGradientAt`. -/
theorem hasGradientAt_separable_of_hasDerivAt {ιA : Type*} [Fintype ιA]
    {Va : ιA → ℝ → ℝ} {gradV dlam : ιA → ℝ}
    (hVa : ∀ a, HasDerivAt (Va a) (gradV a) (dlam a)) :
    HasGradientAt (fun v : EuclideanSpace ℝ ιA ↦ ∑ a, Va a (v a))
      (WithLp.toLp 2 gradV) (WithLp.toLp 2 dlam) := by
  have hterm : ∀ a : ιA, HasFDerivAt (fun v : EuclideanSpace ℝ ιA ↦ Va a (v a))
      (gradV a • (EuclideanSpace.proj a : EuclideanSpace ℝ ιA →L[ℝ] ℝ))
      (WithLp.toLp 2 dlam) := fun a ↦ by
    have hp : HasFDerivAt (fun v : EuclideanSpace ℝ ιA ↦ v a)
        (EuclideanSpace.proj a : EuclideanSpace ℝ ιA →L[ℝ] ℝ) (WithLp.toLp 2 dlam) :=
      (EuclideanSpace.proj a : EuclideanSpace ℝ ιA →L[ℝ] ℝ).hasFDerivAt
    convert (hVa a).comp_hasFDerivAt (WithLp.toLp 2 dlam) hp using 1
    ext v; simp
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun a _ ↦ hterm a
  have hdual : (∑ a, gradV a • (EuclideanSpace.proj a : EuclideanSpace ℝ ιA →L[ℝ] ℝ)) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ιA) (WithLp.toLp 2 gradV) := by
    ext v
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [EuclideanSpace.proj, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hasGradientAt_iff_hasFDerivAt, ← hdual]
  exact hsum

/-- Gâteaux first variation of `reducedRateFunctional Ω F V` along rate variation `η`. -/
theorem hasDerivAt_reducedRateFunctional {d : ℕ} {ιA : Type*} [Fintype ιA]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    {F : EuclideanSpace ℝ (Fin d) → ιA → ℝ}
    {V : (ιA → ℝ) → ℝ} {gradV : (ιA → ℝ) → ιA → ℝ}
    {dlam η : EuclideanSpace ℝ (Fin d) → ιA → ℝ}
    {r : ℝ} (hr : 0 < r) {bound : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : ∀ x ∈ Ω, ∀ s ∈ Metric.ball (0 : ℝ) r,
      HasGradientAt (fun v : EuclideanSpace ℝ ιA ↦ V v.ofLp)
        (WithLp.toLp 2 (gradV (fun a ↦ dlam x a + s * η x a)))
        (WithLp.toLp 2 (fun a ↦ dlam x a + s * η x a)))
    (hF_meas : ∀ᶠ s in nhds (0 : ℝ), AEStronglyMeasurable
      (fun x ↦ reducedRateIntegrand (F x) V (fun a ↦ dlam x a + s * η x a))
      (volume.restrict Ω))
    (hF_int : IntegrableOn (fun x ↦ reducedRateIntegrand (F x) V (dlam x)) Ω volume)
    (hF'_meas : AEStronglyMeasurable
      (fun x ↦ ∑ a, (-F x a + gradV (dlam x) a) * η x a) (volume.restrict Ω))
    (h_bound : ∀ᵐ x ∂(volume.restrict Ω), ∀ s ∈ Metric.ball (0 : ℝ) r,
      ‖∑ a, (-F x a + gradV (fun b ↦ dlam x b + s * η x b) a) * η x a‖ ≤ bound x)
    (h_bound_int : IntegrableOn bound Ω volume) :
    HasDerivAt
      (fun s : ℝ ↦ reducedRateFunctional Ω F V (fun x a ↦ dlam x a + s * η x a))
      (∫ x in Ω, ∑ a, (-F x a + gradV (dlam x) a) * η x a) 0 := by
  let G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun s x ↦ reducedRateIntegrand (F x) V (fun a ↦ dlam x a + s * η x a)
  let G' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun s x ↦ ∑ a, (-F x a + gradV (fun b ↦ dlam x b + s * η x b) a) * η x a
  have hG₀ : Integrable (G 0) (volume.restrict Ω) := by
    have heq : G 0 = fun x ↦ reducedRateIntegrand (F x) V (dlam x) := by
      funext x; simp only [G, zero_mul, add_zero]
    exact heq ▸ hF_int
  have hG'₀ : AEStronglyMeasurable (G' 0) (volume.restrict Ω) := by
    simpa [G', zero_mul, add_zero] using hF'_meas
  have hderiv_ae : ∀ᵐ x ∂(volume.restrict Ω), ∀ s ∈ Metric.ball (0 : ℝ) r,
      HasDerivAt (fun t ↦ G t x) (G' s x) s := by
    filter_upwards [ae_restrict_mem hΩ] with x hx s hs
    have hshift : HasDerivAt (fun t : ℝ ↦ reducedRateIntegrand (F x) V
        (fun a ↦ (dlam x a + s * η x a) + t * η x a)) (G' s x) 0 := by
      simpa [G'] using hasDerivAt_reducedRateIntegrand (F x) (hV x hx s hs) (η x)
    have ht : HasDerivAt (fun t : ℝ ↦ t - s) 1 s := (hasDerivAt_id s).sub_const s
    have hcomp := hshift.comp_of_eq s ht (sub_self s).symm
    have heq : (fun t ↦ G t x) =
        ((fun t : ℝ ↦ reducedRateIntegrand (F x) V
          (fun a ↦ (dlam x a + s * η x a) + t * η x a)) ∘ fun t ↦ t - s) := by
      funext t; simp only [Function.comp_def, G]; congr 1; funext a; ring
    rw [heq]; simpa only [mul_one] using hcomp
  have hint := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0 hr)
    hF_meas hG₀ hG'₀ h_bound h_bound_int hderiv_ae).2
  simpa [G, G', zero_mul, add_zero, reducedRateFunctional_apply] using hint

/-- Nonnegative-cone variational inequality equivalence with `IsDirectionalKKT` for the
viscous overstress force `F - gradV`. -/
theorem isDirectionalKKT_viscous_iff_variational_sum {ιA : Type*} [Fintype ιA]
    (F gradV dlam : ιA → ℝ) :
    IsDirectionalKKT (fun a ↦ F a - gradV a) dlam ↔
      (∀ a, 0 ≤ dlam a) ∧ ∀ η : ιA → ℝ, (∀ a, 0 ≤ η a) →
        0 ≤ ∑ a, (-F a + gradV a) * (η a - dlam a) := by
  rw [isDirectionalKKT_iff_variational_sum]
  constructor <;> rintro ⟨hlam, hvi⟩ <;> refine ⟨hlam, fun η hη ↦ ?_⟩ <;>
    simpa [neg_sub, sub_eq_add_neg, add_comm] using hvi η hη

/-- Equivalent Stampacchia variational inequality formulation on the nonnegative orthant in
`EuclideanSpace ℝ ιA`. -/
theorem isDirectionalKKT_viscous_iff_isVariationalInequalitySol {ιA : Type*} [Fintype ιA]
    (F gradV dlam : ιA → ℝ) :
    IsDirectionalKKT (fun a ↦ F a - gradV a) dlam ↔
      GameTheory.IsVariationalInequalitySol {η : EuclideanSpace ℝ ιA | ∀ a, 0 ≤ η a}
        (fun _ ↦ WithLp.toLp 2 (fun a ↦ -F a + gradV a)) (WithLp.toLp 2 dlam) := by
  have h := isDirectionalKKT_iff_isVariationalInequalitySol (fun a ↦ F a - gradV a) dlam
  have hneg : (-fun a ↦ F a - gradV a) = fun a ↦ -F a + gradV a := by
    ext a; simp [Pi.neg_apply]; ring
  rwa [hneg] at h

/-- Equivalence between `IsDirectionalKKT (fun a ↦ F a - gradV a) dlam` and nonnegative
directional derivatives of `reducedRateIntegrand F V` along all admissible variations
`η - dlam` with `η ≥ 0`. -/
theorem isDirectionalKKT_viscous_iff_deriv_nonneg {ιA : Type*} [Fintype ιA]
    (F : ιA → ℝ) {V : (ιA → ℝ) → ℝ} {gradV dlam : ιA → ℝ}
    (hV : HasGradientAt (fun v : EuclideanSpace ℝ ιA ↦ V v.ofLp)
      (WithLp.toLp 2 gradV) (WithLp.toLp 2 dlam)) :
    IsDirectionalKKT (fun a ↦ F a - gradV a) dlam ↔
      (∀ a, 0 ≤ dlam a) ∧ ∀ η : ιA → ℝ, (∀ a, 0 ≤ η a) →
        0 ≤ deriv (fun s : ℝ ↦
          reducedRateIntegrand F V (fun a ↦ dlam a + s * (η a - dlam a))) 0 := by
  rw [isDirectionalKKT_viscous_iff_variational_sum]
  refine and_congr_right fun _ ↦ forall₂_congr fun η _ ↦ ?_
  rw [(hasDerivAt_reducedRateIntegrand F hV (fun a ↦ η a - dlam a)).deriv]

/-- On any active positive-rate direction $\dot\lambda_a > 0$, viscous KKT stationarity forces
the overstress equality $F_a = \partial\mathcal{V}/\partial\dot\lambda_a$. -/
theorem viscous_overstress_eq_of_pos {ιA : Type*} {F gradV dlam : ιA → ℝ}
    (hKKT : IsDirectionalKKT (fun a ↦ F a - gradV a) dlam) {a : ιA} (hpos : 0 < dlam a) :
    F a = gradV a := by
  rw [isDirectionalKKT_iff] at hKKT
  linarith [(mul_eq_zero.mp (hKKT.2.2 a)).resolve_right (ne_of_gt hpos)]

/-- Viscous KKT admissibility enforces the overstress threshold bound
$F_a \le \partial\mathcal{V}/\partial\dot\lambda_a$ everywhere. -/
theorem viscous_threshold_le {ιA : Type*} {F gradV dlam : ιA → ℝ}
    (hKKT : IsDirectionalKKT (fun a ↦ F a - gradV a) dlam) (a : ιA) :
    F a ≤ gradV a := by
  rw [isDirectionalKKT_iff] at hKKT
  linarith [hKKT.1 a]

/-- When $F_a < \partial\mathcal{V}/\partial\dot\lambda_a$, viscous KKT stationarity forces
the mechanism rate to vanish ($\dot\lambda_a = 0$). -/
theorem viscous_rate_eq_zero_of_lt {ιA : Type*} {F gradV dlam : ιA → ℝ}
    (hKKT : IsDirectionalKKT (fun a ↦ F a - gradV a) dlam) {a : ιA} (hlt : F a < gradV a) :
    dlam a = 0 := by
  rw [isDirectionalKKT_iff] at hKKT
  exact (mul_eq_zero.mp (hKKT.2.2 a)).resolve_left (sub_ne_zero.mpr (ne_of_lt hlt))

/-! ### 2. Perzyna Power-Law Potential, Overstress Inversion, and Fenchel Dual -/

/-- Derivative of `perzynaModePotential η dlam₀ m` is $\eta (\dot\lambda / \dot\lambda_0)^m$
for all $\dot\lambda \in \mathbb{R}$ when $\dot\lambda_0 > 0$ and $m > 0$. -/
theorem hasDerivAt_perzynaModePotential (η : ℝ) {dlam₀ m : ℝ}
    (hdlam₀ : 0 < dlam₀) (hm : 0 < m) (dlam : ℝ) :
    HasDerivAt (perzynaModePotential η dlam₀ m) (η * (dlam / dlam₀) ^ m) dlam := by
  have hdiv : HasDerivAt (fun x : ℝ ↦ x / dlam₀) (1 / dlam₀) dlam := by
    simpa using (hasDerivAt_id dlam).div_const dlam₀
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ (m + 1))
      ((m + 1) * (dlam / dlam₀) ^ (m + 1 - 1)) (dlam / dlam₀) :=
    Real.hasDerivAt_rpow_const (Or.inr (by linarith))
  have hcomp := (hpow.comp dlam hdiv).const_mul (η * dlam₀ / (m + 1))
  have hfun : (fun y : ℝ ↦ (η * dlam₀ / (m + 1)) *
      ((fun z : ℝ ↦ z ^ (m + 1)) ∘ (fun x : ℝ ↦ x / dlam₀)) y) =
      perzynaModePotential η dlam₀ m := by
    funext x; simp [perzynaModePotential_apply]
  have hm1 : m + 1 ≠ 0 := by linarith
  have hd0 : dlam₀ ≠ 0 := hdlam₀.ne'
  have heq : (η * dlam₀ / (m + 1)) * ((m + 1) * (dlam / dlam₀) ^ (m + 1 - 1) * (1 / dlam₀)) =
      η * (dlam / dlam₀) ^ m := by
    have hexp : m + 1 - 1 = m := by ring
    rw [hexp]; field_simp [hm1, hd0]
  rw [hfun, heq] at hcomp
  exact hcomp

/-- At $\dot\lambda = 0$, the derivative of `perzynaModePotential η dlam₀ m` vanishes. -/
theorem hasDerivAt_perzynaModePotential_zero (η : ℝ) {dlam₀ m : ℝ}
    (hdlam₀ : 0 < dlam₀) (hm : 0 < m) :
    HasDerivAt (perzynaModePotential η dlam₀ m) 0 0 := by
  have h := hasDerivAt_perzynaModePotential η hdlam₀ hm 0
  rwa [zero_div, Real.zero_rpow hm.ne', mul_zero] at h

/-- Coordinate partial derivative of the multi-mechanism Perzyna potential `perzynaPotential`. -/
theorem hasDerivAt_perzynaPotential_coord {ιA : Type*} [Fintype ιA] [DecidableEq ιA]
    (η : ιA → ℝ) {dlam₀ m : ιA → ℝ} (hdlam₀ : ∀ a, 0 < dlam₀ a) (hm : ∀ a, 0 < m a)
    (dlam : ιA → ℝ) (a : ιA) :
    HasDerivAt (fun t ↦ perzynaPotential η dlam₀ m (Function.update dlam a t))
      (η a * (dlam a / dlam₀ a) ^ m a) (dlam a) := by
  have hfun : (fun t ↦ perzynaPotential η dlam₀ m (Function.update dlam a t)) =
      fun t ↦ ∑ b, if b = a then perzynaModePotential (η a) (dlam₀ a) (m a) t
        else perzynaModePotential (η b) (dlam₀ b) (m b) (dlam b) := by
    funext t; rw [perzynaPotential_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hba : b = a
    · subst hba; simp
    · simp [hba]
  rw [hfun]
  have hterm : ∀ b : ιA, HasDerivAt (fun t : ℝ ↦
      if b = a then perzynaModePotential (η a) (dlam₀ a) (m a) t
      else perzynaModePotential (η b) (dlam₀ b) (m b) (dlam b))
      (if b = a then η a * (dlam a / dlam₀ a) ^ m a else 0) (dlam a) := fun b ↦ by
    by_cases hba : b = a
    · subst hba; simp only [↓reduceIte]
      exact hasDerivAt_perzynaModePotential (η b) (hdlam₀ b) (hm b) (dlam b)
    · simp only [hba, ↓reduceIte]
      exact hasDerivAt_const (dlam a) (perzynaModePotential (η b) (dlam₀ b) (m b) (dlam b))
  simpa only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using
    HasDerivAt.fun_sum (u := Finset.univ) fun b _ ↦ hterm b

/-- Euclidean gradient of the multi-mechanism Perzyna potential `perzynaPotential`. -/
theorem hasGradientAt_perzynaPotential {ιA : Type*} [Fintype ιA]
    (η : ιA → ℝ) {dlam₀ m : ιA → ℝ} (hdlam₀ : ∀ a, 0 < dlam₀ a) (hm : ∀ a, 0 < m a)
    (dlam : ιA → ℝ) :
    HasGradientAt (fun v : EuclideanSpace ℝ ιA ↦ perzynaPotential η dlam₀ m v.ofLp)
      (WithLp.toLp 2 fun a ↦ η a * (dlam a / dlam₀ a) ^ m a) (WithLp.toLp 2 dlam) := by
  have hfun : (fun v : EuclideanSpace ℝ ιA ↦ perzynaPotential η dlam₀ m v.ofLp) =
      fun v : EuclideanSpace ℝ ιA ↦
        ∑ a, perzynaModePotential (η a) (dlam₀ a) (m a) (v a) := by
    funext v; simp only [perzynaPotential_apply]
  rw [hfun]
  exact hasGradientAt_separable_of_hasDerivAt fun a ↦
    hasDerivAt_perzynaModePotential (η a) (hdlam₀ a) (hm a) (dlam a)

/-- Nonnegativity of `perzynaRate η dlam₀ m F` whenever `0 ≤ dlam₀`. -/
theorem perzynaRate_nonneg (η : ℝ) {dlam₀ : ℝ} (hdlam₀ : 0 ≤ dlam₀) (m F : ℝ) :
    0 ≤ perzynaRate η dlam₀ m F := by
  rw [perzynaRate_apply]
  exact mul_nonneg hdlam₀ (Real.rpow_nonneg (le_max_right _ _) _)

/-- Nonnegativity of `perzynaDualPotential η dlam₀ m F` for `0 ≤ η`, `0 ≤ dlam₀`, and `0 < m`. -/
theorem perzynaDualPotential_nonneg {η dlam₀ m : ℝ} (hη : 0 ≤ η) (hdlam₀ : 0 ≤ dlam₀)
    (hm : 0 < m) (F : ℝ) :
    0 ≤ perzynaDualPotential η dlam₀ m F := by
  rw [perzynaDualPotential_apply]; positivity

/-- Overstress inversion for a single Perzyna mode: for `0 ≤ dlam`, the one-sided KKT
conditions for $F - \eta (\dot\lambda / \dot\lambda_0)^m$ hold if and only if
$\dot\lambda = \dot\lambda_0 \langle F / \eta \rangle_+^{1/m}$. -/
theorem perzyna_overstress_iff {η dlam₀ m dlam : ℝ} (hη : 0 < η) (hdlam₀ : 0 < dlam₀)
    (hm : 0 < m) (hdlam : 0 ≤ dlam) (F : ℝ) :
    (F - η * (dlam / dlam₀) ^ m ≤ 0 ∧ (F - η * (dlam / dlam₀) ^ m) * dlam = 0) ↔
      dlam = perzynaRate η dlam₀ m F := by
  rw [perzynaRate_apply]
  have hm_ne : m ≠ 0 := hm.ne'
  have hinv_ne : (1 / m) ≠ 0 := one_div_ne_zero hm_ne
  constructor
  · rintro ⟨hle, hcomp⟩
    rcases le_or_gt F 0 with hF | hF
    · have hmax : max (F / η) 0 = 0 := max_eq_right (div_nonpos_of_nonpos_of_nonneg hF hη.le)
      rw [hmax, Real.zero_rpow hinv_ne, mul_zero]
      rcases eq_or_lt_of_le hdlam with rfl | hdpos
      · rfl
      · have hpos_term : 0 < η * (dlam / dlam₀) ^ m :=
          mul_pos hη (Real.rpow_pos_of_pos (div_pos hdpos hdlam₀) m)
        have hlt : F - η * (dlam / dlam₀) ^ m < 0 := by linarith
        nlinarith [mul_neg_of_neg_of_pos hlt hdpos]
    · have hFη : 0 < F / η := div_pos hF hη
      rw [max_eq_left hFη.le]
      have hd_ne : dlam ≠ 0 := fun h0 ↦ by
        rw [h0, zero_div, Real.zero_rpow hm_ne, mul_zero, sub_zero] at hle; linarith
      have heq : F - η * (dlam / dlam₀) ^ m = 0 := (mul_eq_zero.mp hcomp).resolve_right hd_ne
      have hpow : (dlam / dlam₀) ^ m = F / η := eq_div_of_mul_eq hη.ne' (by linarith)
      have hr : dlam / dlam₀ = (F / η) ^ (1 / m) := by
        calc
          dlam / dlam₀ = ((dlam / dlam₀) ^ m) ^ (1 / m) := by
            rw [← Real.rpow_mul (div_nonneg hdlam hdlam₀.le), mul_one_div_cancel hm_ne,
              Real.rpow_one]
          _ = (F / η) ^ (1 / m) := by rw [hpow]
      exact ((div_eq_iff hdlam₀.ne').mp hr).trans (mul_comm _ _)
  · rintro rfl
    rcases le_or_gt F 0 with hF | hF
    · have hmax : max (F / η) 0 = 0 := max_eq_right (div_nonpos_of_nonpos_of_nonneg hF hη.le)
      rw [hmax, Real.zero_rpow hinv_ne, mul_zero, zero_div, Real.zero_rpow hm_ne, mul_zero,
        sub_zero, mul_zero]
      exact ⟨hF, rfl⟩
    · have hFη : 0 < F / η := div_pos hF hη
      rw [max_eq_left hFη.le, mul_div_cancel_left₀ _ hdlam₀.ne', ← Real.rpow_mul hFη.le,
        one_div_mul_cancel hm_ne, Real.rpow_one, mul_div_cancel₀ _ hη.ne', sub_self, zero_mul]
      exact ⟨le_rfl, rfl⟩

/-- Multi-mechanism Perzyna KKT characterization: directional KKT for `F - ∇V` holds if and
only if every mode obeys the Perzyna overstress law. -/
theorem isDirectionalKKT_perzyna_iff {ιA : Type*} {η dlam₀ m F dlam : ιA → ℝ}
    (hη : ∀ a, 0 < η a) (hdlam₀ : ∀ a, 0 < dlam₀ a) (hm : ∀ a, 0 < m a) :
    IsDirectionalKKT (fun a ↦ F a - η a * (dlam a / dlam₀ a) ^ m a) dlam ↔
      ∀ a, dlam a = perzynaRate (η a) (dlam₀ a) (m a) (F a) := by
  rw [isDirectionalKKT_iff]
  constructor
  · rintro ⟨hle, hd, hcomp⟩ a
    exact (perzyna_overstress_iff (hη a) (hdlam₀ a) (hm a) (hd a) (F a)).mp ⟨hle a, hcomp a⟩
  · intro hr
    have hd : ∀ a, 0 ≤ dlam a := fun a ↦ by
      rw [hr a]; exact perzynaRate_nonneg (η a) (hdlam₀ a).le (m a) (F a)
    have hpair := fun a ↦ (perzyna_overstress_iff (hη a) (hdlam₀ a) (hm a) (hd a) (F a)).mpr (hr a)
    exact ⟨fun a ↦ (hpair a).1, hd, fun a ↦ (hpair a).2⟩

private lemma holderConjugate_perzyna {m : ℝ} (hm : 0 < m) :
    (m + 1).HolderConjugate ((m + 1) / m) := by
  rw [Real.holderConjugate_iff]
  refine ⟨by linarith, ?_⟩
  have hm_ne : m ≠ 0 := hm.ne'
  have hm1_ne : m + 1 ≠ 0 := by linarith
  field_simp [hm_ne, hm1_ne]; ring

private lemma perzyna_young_sum_eq {η dlam₀ m dlam F : ℝ} (hm1_ne : m + 1 ≠ 0) :
    (η * dlam₀) * ((dlam / dlam₀) ^ (m + 1) / (m + 1) +
        (max (F / η) 0) ^ ((m + 1) / m) / ((m + 1) / m)) =
      perzynaModePotential η dlam₀ m dlam + perzynaDualPotential η dlam₀ m F := by
  rw [perzynaModePotential_apply, perzynaDualPotential_apply]
  field_simp [hm1_ne]

/-- Young--Fenchel inequality for the Perzyna viscous potential and its force-space dual:
$F \dot\lambda \le \mathcal{V}_a(\dot\lambda) + \mathcal{V}_a^*(F)$ for all $\dot\lambda \ge 0$
and $F \in \mathbb{R}$. -/
theorem perzyna_young_fenchel_le {η dlam₀ m dlam : ℝ} (hη : 0 < η) (hdlam₀ : 0 < dlam₀)
    (hm : 0 < m) (hdlam : 0 ≤ dlam) (F : ℝ) :
    F * dlam ≤ perzynaModePotential η dlam₀ m dlam + perzynaDualPotential η dlam₀ m F := by
  let a : ℝ := dlam / dlam₀
  let b : ℝ := max (F / η) 0
  have ha : 0 ≤ a := div_nonneg hdlam hdlam₀.le
  have hb : 0 ≤ b := le_max_right _ _
  have hyoung := Real.young_inequality_of_nonneg ha hb (holderConjugate_perzyna hm)
  have hηd : 0 < η * dlam₀ := mul_pos hη hdlam₀
  have hle_ab : F * dlam ≤ (η * dlam₀) * (a * b) := by
    have h1 : (F / η) * a ≤ b * a := mul_le_mul_of_nonneg_right (le_max_left _ _) ha
    have h2 := mul_le_mul_of_nonneg_left h1 hηd.le
    have hLHS : (η * dlam₀) * ((F / η) * a) = F * dlam := by
      dsimp [a]; field_simp [hη.ne', hdlam₀.ne']
    linarith
  have hmul := mul_le_mul_of_nonneg_left hyoung hηd.le
  have hsum := perzyna_young_sum_eq (η := η) (dlam₀ := dlam₀) (m := m) (dlam := dlam) (F := F)
    (by linarith)
  linarith

/-- Equality characterization in the Perzyna Young--Fenchel inequality: equality holds for
$\dot\lambda \ge 0$ if and only if $\dot\lambda$ satisfies the Perzyna overstress rate law. -/
theorem perzyna_young_fenchel_eq_iff {η dlam₀ m dlam : ℝ} (hη : 0 < η) (hdlam₀ : 0 < dlam₀)
    (hm : 0 < m) (hdlam : 0 ≤ dlam) (F : ℝ) :
    F * dlam = perzynaModePotential η dlam₀ m dlam + perzynaDualPotential η dlam₀ m F ↔
      dlam = perzynaRate η dlam₀ m F := by
  let a : ℝ := dlam / dlam₀
  let b : ℝ := max (F / η) 0
  have ha : 0 ≤ a := div_nonneg hdlam hdlam₀.le
  have hb : 0 ≤ b := le_max_right _ _
  have hm_ne : m ≠ 0 := hm.ne'
  have hm1_ne : m + 1 ≠ 0 := by linarith
  have hηd : 0 < η * dlam₀ := mul_pos hη hdlam₀
  rcases le_or_gt F 0 with hF | hF
  · have hb0 : b = 0 := max_eq_right (div_nonpos_of_nonpos_of_nonneg hF hη.le)
    have hdual0 : perzynaDualPotential η dlam₀ m F = 0 := by
      rw [perzynaDualPotential_apply]
      change (m / (m + 1)) * η * dlam₀ * b ^ ((m + 1) / m) = 0
      rw [hb0, Real.zero_rpow (div_ne_zero hm1_ne hm_ne), mul_zero]
    have hrate0 : perzynaRate η dlam₀ m F = 0 := by
      rw [perzynaRate_apply]; change dlam₀ * b ^ (1 / m) = 0
      rw [hb0, Real.zero_rpow (one_div_ne_zero hm_ne), mul_zero]
    rw [hdual0, hrate0, add_zero]
    constructor
    · intro heq
      have hpot0 : perzynaModePotential η dlam₀ m dlam ≤ 0 := by
        have hFd : F * dlam ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hF hdlam; linarith
      rw [perzynaModePotential_apply] at hpot0
      by_contra hd0
      have hdpos : 0 < dlam := lt_of_le_of_ne hdlam (Ne.symm hd0)
      have hpos : 0 < (η * dlam₀ / (m + 1)) * (dlam / dlam₀) ^ (m + 1) :=
        mul_pos (div_pos hηd (by linarith)) (Real.rpow_pos_of_pos (div_pos hdpos hdlam₀) _)
      linarith
    · rintro rfl
      rw [perzynaModePotential_apply, mul_zero, zero_div, Real.zero_rpow hm1_ne, mul_zero]
  · have hb_eq : b = F / η := max_eq_left (div_pos hF hη).le
    have hLHS : F * dlam = (η * dlam₀) * (a * b) := by
      dsimp [a]; rw [hb_eq]; field_simp [hη.ne', hdlam₀.ne']
    have hsum := perzyna_young_sum_eq (η := η) (dlam₀ := dlam₀) (dlam := dlam) (F := F) hm1_ne
    rw [hLHS, ← hsum, mul_right_inj' hηd.ne',
      Real.young_inequality_eq_iff_of_nonneg ha hb (holderConjugate_perzyna hm)]
    constructor
    · intro heq
      have hr : a = (b ^ ((m + 1) / m)) ^ (1 / (m + 1)) := by
        calc
          a = (a ^ (m + 1)) ^ (1 / (m + 1)) := by
            rw [← Real.rpow_mul ha, mul_one_div_cancel hm1_ne, Real.rpow_one]
          _ = (b ^ ((m + 1) / m)) ^ (1 / (m + 1)) := by rw [heq]
      have hexp : (m + 1) / m * (1 / (m + 1)) = 1 / m := by field_simp [hm_ne, hm1_ne]
      rw [← Real.rpow_mul hb, hexp] at hr
      rw [perzynaRate_apply]
      exact ((div_eq_iff hdlam₀.ne').mp hr).trans (mul_comm _ _)
    · intro hr
      have ha_eq : a = b ^ (1 / m) := by
        dsimp [a]; rw [hr, perzynaRate_apply, mul_div_cancel_left₀ _ hdlam₀.ne']
      rw [ha_eq, ← Real.rpow_mul hb, one_div_mul_eq_div]

/-- Force-space Fenchel--Legendre dual characterization: `perzynaDualPotential η dlam₀ m F` is
the maximum of $F \dot\lambda - \mathcal{V}_a(\dot\lambda)$ over $\dot\lambda \ge 0$. -/
theorem isGreatest_perzynaDualPotential {η dlam₀ m : ℝ} (hη : 0 < η) (hdlam₀ : 0 < dlam₀)
    (hm : 0 < m) (F : ℝ) :
    IsGreatest {r : ℝ | ∃ dlam ≥ 0, r = F * dlam - perzynaModePotential η dlam₀ m dlam}
      (perzynaDualPotential η dlam₀ m F) := by
  refine ⟨⟨perzynaRate η dlam₀ m F, perzynaRate_nonneg η hdlam₀.le m F, ?_⟩, ?_⟩
  · have heq := (perzyna_young_fenchel_eq_iff hη hdlam₀ hm
      (perzynaRate_nonneg η hdlam₀.le m F) F).mpr rfl
    linarith
  · rintro r ⟨dlam, hdlam, rfl⟩
    linarith [perzyna_young_fenchel_le hη hdlam₀ hm hdlam F]

/-- Derivative of the force-space dual potential:
$\frac{\mathrm{d}}{\mathrm{d}F} \mathcal{V}_a^*(F) = \dot\lambda_a(F)$
for all $F \in \mathbb{R}$. -/
theorem hasDerivAt_perzynaDualPotential {η dlam₀ m : ℝ} (hη : 0 < η) (hdlam₀ : 0 < dlam₀)
    (hm : 0 < m) (F : ℝ) :
    HasDerivAt (perzynaDualPotential η dlam₀ m) (perzynaRate η dlam₀ m F) F := by
  have hm_ne : m ≠ 0 := hm.ne'
  have hm1_ne : m + 1 ≠ 0 := by linarith
  rcases lt_trichotomy F 0 with hF | rfl | hF
  · have hev : perzynaDualPotential η dlam₀ m =ᶠ[nhds F] fun _ ↦ 0 :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hF) fun y hy ↦ by
        rw [perzynaDualPotential_apply,
          max_eq_right (div_nonpos_of_nonpos_of_nonneg (le_of_lt hy) hη.le),
          Real.zero_rpow (div_ne_zero hm1_ne hm_ne), mul_zero]
    have hrate : perzynaRate η dlam₀ m F = 0 := by
      rw [perzynaRate_apply, max_eq_right (div_nonpos_of_nonpos_of_nonneg hF.le hη.le),
        Real.zero_rpow (one_div_ne_zero hm_ne), mul_zero]
    rw [hrate]
    exact (hasDerivAt_const F 0).congr_of_eventuallyEq hev
  · have h0 : perzynaDualPotential η dlam₀ m 0 = 0 := by
      rw [perzynaDualPotential_apply, zero_div, max_self,
        Real.zero_rpow (div_ne_zero hm1_ne hm_ne), mul_zero]
    have hrate0 : perzynaRate η dlam₀ m 0 = 0 := by
      rw [perzynaRate_apply, zero_div, max_self, Real.zero_rpow (one_div_ne_zero hm_ne), mul_zero]
    rw [hrate0, hasDerivAt_iff_isLittleO_nhds_zero]
    have hrew : (fun y : ℝ ↦ perzynaDualPotential η dlam₀ m (0 + y) -
        perzynaDualPotential η dlam₀ m 0 - y • (0 : ℝ)) = perzynaDualPotential η dlam₀ m := by
      funext y; simp only [zero_add, h0, smul_zero, sub_zero]
    rw [hrew, Asymptotics.isLittleO_iff]
    intro c hc
    let f : ℝ → ℝ := fun y ↦ (m / (m + 1)) * dlam₀ * (|y| / η) ^ (1 / m)
    have hcont : Continuous f := continuous_const.mul
      ((Real.continuous_rpow_const (by positivity : 0 ≤ 1 / m)).comp (continuous_abs.div_const η))
    have hf0 : f 0 = 0 := by
      dsimp [f]; rw [abs_zero, zero_div, Real.zero_rpow (one_div_ne_zero hm_ne), mul_zero]
    have htend : Tendsto f (nhds 0) (nhds 0) := by
      simpa only [hf0] using (hcont.continuousAt (x := 0)).tendsto
    filter_upwards [htend (Iio_mem_nhds hc)] with y hy
    let u : ℝ := max (y / η) 0
    have hu0 : 0 ≤ u := le_max_right _ _
    have hu_le : u ≤ |y| / η := max_le (div_le_div_of_nonneg_right (le_abs_self y) hη.le)
      (div_nonneg (abs_nonneg y) hη.le)
    rw [Real.norm_of_nonneg (perzynaDualPotential_nonneg hη.le hdlam₀.le hm y),
      perzynaDualPotential_apply]
    change (m / (m + 1)) * η * dlam₀ * u ^ ((m + 1) / m) ≤ c * ‖y‖
    rcases eq_or_lt_of_le hu0 with hu_eq | hu_pos
    · rw [← hu_eq, Real.zero_rpow (div_ne_zero hm1_ne hm_ne), mul_zero]
      exact mul_nonneg hc.le (norm_nonneg y)
    · have hexp : (m + 1) / m = 1 + 1 / m := by field_simp [hm_ne]
      rw [hexp, Real.rpow_add hu_pos, Real.rpow_one]
      have hu_rpow : u ^ (1 / m) ≤ (|y| / η) ^ (1 / m) :=
        Real.rpow_le_rpow hu0 hu_le (by positivity)
      have hcoef : 0 ≤ (m / (m + 1)) * η * dlam₀ := by positivity
      calc
        (m / (m + 1)) * η * dlam₀ * (u * u ^ (1 / m))
            ≤ (m / (m + 1)) * η * dlam₀ * ((|y| / η) * (|y| / η) ^ (1 / m)) := by gcongr
        _ = f y * |y| := by dsimp [f]; field_simp [hη.ne']
        _ ≤ c * ‖y‖ := by
          rw [Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hy.le (abs_nonneg y)
  · have hev : perzynaDualPotential η dlam₀ m =ᶠ[nhds F]
        fun y ↦ (m / (m + 1)) * η * dlam₀ * (y / η) ^ ((m + 1) / m) :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hF) fun y hy ↦ by
        rw [perzynaDualPotential_apply, max_eq_left (div_pos hy hη).le]
    have hdiv : HasDerivAt (fun y : ℝ ↦ y / η) (1 / η) F := by
      simpa using (hasDerivAt_id F).div_const η
    have hpow : HasDerivAt (fun z : ℝ ↦ z ^ ((m + 1) / m))
        (((m + 1) / m) * (F / η) ^ ((m + 1) / m - 1)) (F / η) :=
      Real.hasDerivAt_rpow_const (Or.inl (div_pos hF hη).ne')
    have hcomp := (hpow.comp F hdiv).const_mul ((m / (m + 1)) * η * dlam₀)
    have hderiv_eq : (m / (m + 1)) * η * dlam₀ *
        (((m + 1) / m) * (F / η) ^ ((m + 1) / m - 1) * (1 / η)) =
        perzynaRate η dlam₀ m F := by
      have hexp : (m + 1) / m - 1 = 1 / m := by field_simp [hm_ne]; ring
      rw [hexp, perzynaRate_apply, max_eq_left (div_pos hF hη).le]
      field_simp [hm_ne, hm1_ne, hη.ne']
    exact (hderiv_eq ▸ hcomp).congr_of_eventuallyEq hev

/-! ### 3. Coupled Quadratic Viscosity -/

/-- Coupled quadratic viscous potential
$\mathcal{V}(\dot{\bm\lambda}) = \frac{1}{2}\dot{\bm\lambda}^{\mathsf{T}} \bm\eta
\dot{\bm\lambda}$ associated with a viscosity matrix $\bm\eta$. -/
noncomputable def coupledViscousPotential {ιA : Type*} [Fintype ιA] (ηMat : Matrix ιA ιA ℝ)
    (dlam : ιA → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct dlam (ηMat *ᵥ dlam)

theorem coupledViscousPotential_def {ιA : Type*} [Fintype ιA] (ηMat : Matrix ιA ιA ℝ) :
    coupledViscousPotential ηMat = fun dlam ↦ (1 / 2 : ℝ) * dotProduct dlam (ηMat *ᵥ dlam) := by
  rfl

@[simp, grind =]
theorem coupledViscousPotential_apply {ιA : Type*} [Fintype ιA] (ηMat : Matrix ιA ιA ℝ)
    (dlam : ιA → ℝ) :
    coupledViscousPotential ηMat dlam = (1 / 2 : ℝ) * dotProduct dlam (ηMat *ᵥ dlam) := by rfl

/-- Coordinate partial derivative
$\partial_{\dot\lambda_a} \mathcal{V}(\dot{\bm\lambda}) = (\bm\eta \dot{\bm\lambda})_a$ for a
symmetric viscosity matrix $\bm\eta$. -/
theorem hasDerivAt_coupledViscousPotential {ιA : Type*} [Fintype ιA] [DecidableEq ιA]
    {ηMat : Matrix ιA ιA ℝ} (hSymm : ηMat.IsSymm) (dlam : ιA → ℝ) (a : ιA) :
    HasDerivAt (fun t ↦ coupledViscousPotential ηMat (Function.update dlam a t))
      ((ηMat *ᵥ dlam) a) (dlam a) := by
  let e : ιA → ℝ := Pi.single a 1
  have hupd : ∀ t : ℝ, Function.update dlam a t = dlam + (t - dlam a) • e := fun t ↦ by
    ext b; by_cases hba : b = a <;> simp [e, hba]
  have hexp : ∀ t : ℝ, coupledViscousPotential ηMat (Function.update dlam a t) =
      coupledViscousPotential ηMat dlam + (t - dlam a) * (ηMat *ᵥ dlam) a +
        (1 / 2 : ℝ) * ηMat a a * (t - dlam a) ^ 2 := fun t ↦ by
    rw [coupledViscousPotential_apply, coupledViscousPotential_apply, hupd t]
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    have he_r : dotProduct e (ηMat *ᵥ dlam) = (ηMat *ᵥ dlam) a := by simp [e]
    have he_l : dotProduct dlam (ηMat *ᵥ e) = (ηMat *ᵥ dlam) a := by
      rw [dotProduct_mulVec, ← hSymm.eq]
      simp [e, vecMul, dotProduct, mulVec, Pi.single_apply, mul_comm, hSymm.apply]
    have hee : dotProduct e (ηMat *ᵥ e) = ηMat a a := by simp [e]
    rw [he_r, he_l, hee]; ring
  simp_rw [hexp]
  have hsub : HasDerivAt (fun t : ℝ ↦ t - dlam a) 1 (dlam a) :=
    (hasDerivAt_id (dlam a)).sub_const _
  have h1 : HasDerivAt (fun t : ℝ ↦ coupledViscousPotential ηMat dlam +
      (t - dlam a) * (ηMat *ᵥ dlam) a) ((ηMat *ᵥ dlam) a) (dlam a) := by
    simpa using (hsub.mul_const ((ηMat *ᵥ dlam) a)).const_add (coupledViscousPotential ηMat dlam)
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * ηMat a a * (t - dlam a) ^ 2) 0 (dlam a) := by
    simpa using (hsub.pow 2).const_mul ((1 / 2 : ℝ) * ηMat a a)
  convert h1.add h2 using 1
  simp

/-- Euclidean gradient of `coupledViscousPotential ηMat` when `ηMat` is symmetric. -/
theorem hasGradientAt_coupledViscousPotential {ιA : Type*} [Fintype ιA]
    {ηMat : Matrix ιA ιA ℝ} (hSymm : ηMat.IsSymm) (dlam : ιA → ℝ) :
    HasGradientAt (fun v : EuclideanSpace ℝ ιA ↦ coupledViscousPotential ηMat v.ofLp)
      (WithLp.toLp 2 (ηMat *ᵥ dlam)) (WithLp.toLp 2 dlam) := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  have hdiff : ∀ h : EuclideanSpace ℝ ιA,
      coupledViscousPotential ηMat (WithLp.toLp 2 dlam + h).ofLp -
        coupledViscousPotential ηMat (WithLp.toLp 2 dlam).ofLp -
        ⟪WithLp.toLp 2 (ηMat *ᵥ dlam), h⟫_ℝ =
        (1 / 2 : ℝ) * dotProduct h.ofLp (ηMat *ᵥ h.ofLp) := by
    intro h
    have hsym : dotProduct dlam (ηMat *ᵥ h.ofLp) = dotProduct h.ofLp (ηMat *ᵥ dlam) := by
      simp only [dotProduct, mulVec]
      calc
        ∑ a, dlam a * ∑ b, ηMat a b * h b = ∑ a, ∑ b, dlam a * (ηMat a b * h b) :=
          Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
        _ = ∑ b, ∑ a, h b * (ηMat b a * dlam a) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
          rw [hSymm.apply b a]; ring
        _ = ∑ b, h b * ∑ a, ηMat b a * dlam a :=
          Finset.sum_congr rfl fun b _ ↦ (Finset.mul_sum _ _ _).symm
    have hinner : ⟪WithLp.toLp 2 (ηMat *ᵥ dlam), h⟫_ℝ = dotProduct h.ofLp (ηMat *ᵥ dlam) := by
      rw [PiLp.inner_apply, dotProduct]
      exact Finset.sum_congr rfl fun a _ ↦ by simp [RCLike.inner_apply, conj_trivial]
    have hsum1 : (WithLp.toLp 2 dlam + h).ofLp = dlam + h.ofLp := rfl
    have hsum2 : (WithLp.toLp 2 dlam).ofLp = dlam := rfl
    rw [coupledViscousPotential_apply, coupledViscousPotential_apply, hsum1, hsum2]
    simp only [mulVec_add, add_dotProduct, dotProduct_add]
    rw [hsym, hinner]
    ring
  let K : ℝ := ∑ a : ιA, ∑ b : ιA, |ηMat a b|
  have hK : ∀ h : EuclideanSpace ℝ ιA, |dotProduct h.ofLp (ηMat *ᵥ h.ofLp)| ≤ K * ‖h‖ * ‖h‖ := by
    intro h
    rw [dotProduct]; simp only [mulVec, dotProduct, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [K, Finset.sum_mul]
    gcongr with a _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; gcongr with b _
    rw [abs_mul, abs_mul]
    have h1 : |h a| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h a
    have h2 : |h b| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h b
    calc |h a| * (|ηMat a b| * |h b|) ≤ ‖h‖ * (|ηMat a b| * ‖h‖) := by gcongr
      _ = |ηMat a b| * ‖h‖ * ‖h‖ := by ring
  have heq : (fun h : EuclideanSpace ℝ ιA ↦
      coupledViscousPotential ηMat (WithLp.toLp 2 dlam + h).ofLp -
        coupledViscousPotential ηMat (WithLp.toLp 2 dlam).ofLp -
        ⟪WithLp.toLp 2 (ηMat *ᵥ dlam), h⟫_ℝ) =
      fun h : EuclideanSpace ℝ ιA ↦ (1 / 2 : ℝ) * dotProduct h.ofLp (ηMat *ᵥ h.ofLp) :=
    funext hdiff
  rw [heq, Asymptotics.isLittleO_iff]
  intro c hc
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hδ : 0 < c / ((1 / 2 : ℝ) * K + 1) := div_pos hc (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ ιA) hδ] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have h1 : ‖(1 / 2 : ℝ) * dotProduct h.ofLp (ηMat *ᵥ h.ofLp)‖ ≤
      (1 / 2 : ℝ) * (K * ‖h‖ * ‖h‖) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact mul_le_mul_of_nonneg_left (hK h) (by norm_num)
  have hlt : ((1 / 2 : ℝ) * K + 1) * ‖h‖ < c := (lt_div_iff₀' (by positivity)).mp hh
  have hK' : ((1 / 2 : ℝ) * K) * ‖h‖ ≤ c := by nlinarith [norm_nonneg h]
  calc ‖(1 / 2 : ℝ) * dotProduct h.ofLp (ηMat *ᵥ h.ofLp)‖
      ≤ (((1 / 2 : ℝ) * K) * ‖h‖) * ‖h‖ := by linarith
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hK' (norm_nonneg h)

/-- On the positive-rate set $\dot\lambda_a > 0$ for all $a$, coupled quadratic viscous
stationarity reduces to $\bm F = \bm\eta \dot{\bm\lambda}$. -/
theorem coupledViscous_overstress_eq_of_pos {ιA : Type*} [Fintype ιA] {F dlam : ιA → ℝ}
    {ηMat : Matrix ιA ιA ℝ} (hKKT : IsDirectionalKKT (fun a ↦ F a - (ηMat *ᵥ dlam) a) dlam)
    (hpos : ∀ a, 0 < dlam a) :
    F = ηMat *ᵥ dlam :=
  funext fun a ↦ viscous_overstress_eq_of_pos hKKT (hpos a)

/-- When $\bm\eta \succ 0$ and $\dot\lambda_a > 0$ for all $a$, the coupled overstress law
inverts uniquely to $\dot{\bm\lambda} = \bm\eta^{-1} \bm F$. -/
theorem coupledViscous_rate_eq_inv_mulVec {ιA : Type*} [Fintype ιA] [DecidableEq ιA]
    {F dlam : ιA → ℝ} {ηMat : Matrix ιA ιA ℝ} (hPos : ηMat.PosDef)
    (hKKT : IsDirectionalKKT (fun a ↦ F a - (ηMat *ᵥ dlam) a) dlam)
    (hpos : ∀ a, 0 < dlam a) :
    dlam = ηMat⁻¹ *ᵥ F := by
  have hF := coupledViscous_overstress_eq_of_pos hKKT hpos
  have hdet : IsUnit ηMat.det := hPos.det_pos.ne'.isUnit
  calc
    dlam = (1 : Matrix ιA ιA ℝ) *ᵥ dlam := by simp
    _ = (ηMat⁻¹ * ηMat) *ᵥ dlam := by rw [Matrix.nonsing_inv_mul ηMat hdet]
    _ = ηMat⁻¹ *ᵥ (ηMat *ᵥ dlam) := by rw [Matrix.mulVec_mulVec]
    _ = ηMat⁻¹ *ᵥ F := by rw [← hF]

/-- Nonnegativity of `coupledViscousPotential ηMat dlam` for positive-definite `ηMat`. -/
theorem coupledViscousPotential_nonneg {ιA : Type*} [Fintype ιA]
    {ηMat : Matrix ιA ιA ℝ} (hPos : ηMat.PosDef) (dlam : ιA → ℝ) :
    0 ≤ coupledViscousPotential ηMat dlam := by
  rw [coupledViscousPotential_apply]
  by_cases hd : dlam = 0
  · subst hd; simp
  · have hstrict := hPos.dotProduct_mulVec_pos hd
    simp only [star_trivial] at hstrict; linarith

/-- Strict positivity of `coupledViscousPotential ηMat dlam` for nonzero rate vector `dlam ≠ 0`
when `ηMat.PosDef`. -/
theorem coupledViscousPotential_pos {ιA : Type*} [Fintype ιA]
    {ηMat : Matrix ιA ιA ℝ} (hPos : ηMat.PosDef) {dlam : ιA → ℝ} (hd : dlam ≠ 0) :
    0 < coupledViscousPotential ηMat dlam := by
  rw [coupledViscousPotential_apply]
  have hstrict := hPos.dotProduct_mulVec_pos hd
  simp only [star_trivial] at hstrict; linarith

/-! ### 4. Dissipation and the Rate-Independent Limit -/

/-- Total viscous plastic dissipation rate
$\mathcal{D} = \sum_a \sigma_{0a}\dot\lambda_a +
\sum_a (\partial\mathcal{V}/\partial\dot\lambda_a)\,\dot\lambda_a$. -/
def viscousDissipation {ιA : Type*} [Fintype ιA] (σ₀ gradV dlam : ιA → ℝ) : ℝ :=
  ∑ a, σ₀ a * dlam a + ∑ a, gradV a * dlam a

theorem viscousDissipation_def {ιA : Type*} [Fintype ιA] (σ₀ gradV : ιA → ℝ) :
    viscousDissipation σ₀ gradV = fun dlam ↦ ∑ a, σ₀ a * dlam a + ∑ a, gradV a * dlam a := by
  rfl

@[simp, grind =]
theorem viscousDissipation_apply {ιA : Type*} [Fintype ιA] (σ₀ gradV dlam : ιA → ℝ) :
    viscousDissipation σ₀ gradV dlam = ∑ a, σ₀ a * dlam a + ∑ a, gradV a * dlam a := by rfl

/-- Nonnegativity of viscous dissipation $\mathcal{D} \ge 0$ when $\sigma_{0a} \ge 0$,
$\dot\lambda_a \ge 0$, and $\partial\mathcal{V}/\partial\dot\lambda_a \ge 0$. -/
theorem viscousDissipation_nonneg {ιA : Type*} [Fintype ιA] {σ₀ gradV dlam : ιA → ℝ}
    (hσ₀ : ∀ a, 0 ≤ σ₀ a) (hgrad : ∀ a, 0 ≤ gradV a) (hd : ∀ a, 0 ≤ dlam a) :
    0 ≤ viscousDissipation σ₀ gradV dlam := by
  rw [viscousDissipation_apply]
  exact add_nonneg (Finset.sum_nonneg fun a _ ↦ mul_nonneg (hσ₀ a) (hd a))
    (Finset.sum_nonneg fun a _ ↦ mul_nonneg (hgrad a) (hd a))

/-- Under viscous KKT stationarity with $R_a = \sigma_{0a} + Q_a$, the dissipative power
$\sum_a (\mathcal{X}\cdot\mathcal{M}_a - Q_a)\dot\lambda_a$ equals `viscousDissipation`. -/
theorem viscousDissipation_eq_power_of_kkt {ιI ιA : Type*} [Fintype ιI] [Fintype ιA]
    {Z : ιI → Type*} [∀ I, NormedAddCommGroup (Z I)] [∀ I, InnerProductSpace ℝ (Z I)]
    (X : ∀ I, Z I) (M : ∀ I, ιA → Z I) (σ₀ Q gradV dlam : ιA → ℝ)
    (hKKT : IsDirectionalKKT (fun a ↦ multiReducedForce X M (fun b ↦ σ₀ b + Q b) a - gradV a)
      dlam) :
    ∑ a, ((∑ I, ⟪X I, M I a⟫_ℝ) - Q a) * dlam a = viscousDissipation σ₀ gradV dlam := by
  rw [isDirectionalKKT_iff] at hKKT
  rw [viscousDissipation_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hcomp := hKKT.2.2 a
  rw [multiReducedForce_apply] at hcomp; linarith

/-- Nonnegativity of viscous dissipation for the separable Perzyna power-law potential. -/
theorem viscousDissipation_perzyna_nonneg {ιA : Type*} [Fintype ιA]
    {σ₀ η dlam₀ m dlam : ιA → ℝ} (hσ₀ : ∀ a, 0 ≤ σ₀ a) (hη : ∀ a, 0 ≤ η a)
    (hdlam₀ : ∀ a, 0 < dlam₀ a) (hd : ∀ a, 0 ≤ dlam a) :
    0 ≤ viscousDissipation σ₀ (fun a ↦ η a * (dlam a / dlam₀ a) ^ m a) dlam :=
  viscousDissipation_nonneg hσ₀
    (fun a ↦ mul_nonneg (hη a) (Real.rpow_nonneg (div_nonneg (hd a) (hdlam₀ a).le) _)) hd

/-- Nonnegativity of viscous dissipation for a coupled positive-definite viscosity matrix. -/
theorem viscousDissipation_coupled_nonneg {ιA : Type*} [Fintype ιA]
    {σ₀ dlam : ιA → ℝ} {ηMat : Matrix ιA ιA ℝ}
    (hσ₀ : ∀ a, 0 ≤ σ₀ a) (hPos : ηMat.PosDef) (hd : ∀ a, 0 ≤ dlam a) :
    0 ≤ viscousDissipation σ₀ (ηMat *ᵥ dlam) dlam := by
  rw [viscousDissipation_apply]
  have hquad : ∑ a, (ηMat *ᵥ dlam) a * dlam a = 2 * coupledViscousPotential ηMat dlam := by
    rw [coupledViscousPotential_apply]
    have hcomm : dotProduct dlam (ηMat *ᵥ dlam) = ∑ a, (ηMat *ᵥ dlam) a * dlam a :=
      Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
    rw [hcomm]; ring
  rw [hquad]
  exact add_nonneg (Finset.sum_nonneg fun a _ ↦ mul_nonneg (hσ₀ a) (hd a))
    (mul_nonneg (by norm_num) (coupledViscousPotential_nonneg hPos dlam))

/-- Single-mode Perzyna overstress bound and power-dissipation identity: when
$\dot\lambda = \dot\lambda_0 \langle F / \eta \rangle_+^{1/m}$, one has
$F \le \eta (\dot\lambda/\dot\lambda_0)^m$ and
$F\dot\lambda = \eta \dot\lambda_0 (\dot\lambda/\dot\lambda_0)^{m+1} \ge 0$. -/
theorem perzyna_overstress_le_and_mul {η dlam₀ m dlam F : ℝ}
    (hη : 0 < η) (hdlam₀ : 0 < dlam₀) (hm : 0 < m) (hdlam : 0 ≤ dlam)
    (hr : dlam = perzynaRate η dlam₀ m F) :
    F ≤ η * (dlam / dlam₀) ^ m ∧
      F * dlam = η * dlam₀ * (dlam / dlam₀) ^ (m + 1) ∧ 0 ≤ F * dlam := by
  have hkkt := (perzyna_overstress_iff hη hdlam₀ hm hdlam F).mpr hr
  have hle : F ≤ η * (dlam / dlam₀) ^ m := by linarith [hkkt.1]
  have hmul : F * dlam = η * dlam₀ * (dlam / dlam₀) ^ (m + 1) := by
    rcases eq_or_lt_of_le hdlam with rfl | hdpos
    · rw [mul_zero, zero_div, Real.zero_rpow (by linarith), mul_zero]
    · have hF : F = η * (dlam / dlam₀) ^ m := by
        have h0 := (mul_eq_zero.mp hkkt.2).resolve_right hdpos.ne'; linarith
      rw [hF, Real.rpow_add (div_pos hdpos hdlam₀), Real.rpow_one]
      field_simp [hdlam₀.ne']
  have hnonneg : 0 ≤ F * dlam := by
    rw [hmul]
    exact mul_nonneg (mul_nonneg hη.le hdlam₀.le)
      (Real.rpow_nonneg (div_nonneg hdlam hdlam₀.le) _)
  exact ⟨hle, hmul, hnonneg⟩

/-- Rate-independent limit for a single Perzyna mode: as viscosity $\eta_k \to 0^+$ with
convergent forces $F_k \to F_{\lim}$ and rates $\dot\lambda_k \to \dot\lambda_{\lim}$, the
limit pair satisfies $F_{\lim} \le 0$, $\dot\lambda_{\lim} \ge 0$, and
$F_{\lim}\dot\lambda_{\lim} = 0$. -/
theorem tendsto_perzynaRate_kkt {dlam₀ m F_lim dlam_lim : ℝ}
    (hdlam₀ : 0 < dlam₀) (hm : 0 < m) {ηSeq FSeq dlamSeq : ℕ → ℝ}
    (hη_pos : ∀ k, 0 < ηSeq k) (hη_lim : Tendsto ηSeq atTop (nhds 0))
    (hseq : ∀ k, 0 ≤ dlamSeq k ∧ dlamSeq k = perzynaRate (ηSeq k) dlam₀ m (FSeq k))
    (hF_lim : Tendsto FSeq atTop (nhds F_lim))
    (hdlam_lim : Tendsto dlamSeq atTop (nhds dlam_lim)) :
    F_lim ≤ 0 ∧ 0 ≤ dlam_lim ∧ F_lim * dlam_lim = 0 := by
  have hd_nonneg : 0 ≤ dlam_lim :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hdlam_lim fun k ↦ (hseq k).1
  have hrhs_lim : Tendsto (fun k ↦ ηSeq k * (dlamSeq k / dlam₀) ^ m) atTop (nhds 0) := by
    have hpow := ((Real.continuous_rpow_const hm.le).continuousAt.tendsto).comp
      (hdlam_lim.div_const dlam₀)
    simpa using hη_lim.mul hpow
  have hF_nonpos : F_lim ≤ 0 := le_of_tendsto_of_tendsto' hF_lim hrhs_lim fun k ↦
    (perzyna_overstress_le_and_mul (hη_pos k) hdlam₀ hm (hseq k).1 (hseq k).2).1
  have hmul_nonneg : 0 ≤ F_lim * dlam_lim :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds (hF_lim.mul hdlam_lim) fun k ↦
      (perzyna_overstress_le_and_mul (hη_pos k) hdlam₀ hm (hseq k).1 (hseq k).2).2.2
  exact ⟨hF_nonpos, hd_nonneg,
    le_antisymm (mul_nonpos_of_nonpos_of_nonneg hF_nonpos hd_nonneg) hmul_nonneg⟩

/-- Scalar rate-independent limit packaged as `IsScalarKKT` along tangent direction `M`. -/
theorem tendsto_perzynaRate_isScalarKKT {dlam₀ m M F_lim dlam_lim : ℝ}
    (hdlam₀ : 0 < dlam₀) (hm : 0 < m) {ηSeq FSeq dlamSeq : ℕ → ℝ}
    (hη_pos : ∀ k, 0 < ηSeq k) (hη_lim : Tendsto ηSeq atTop (nhds 0))
    (hseq : ∀ k, 0 ≤ dlamSeq k ∧ dlamSeq k = perzynaRate (ηSeq k) dlam₀ m (FSeq k))
    (hF_lim : Tendsto FSeq atTop (nhds F_lim))
    (hdlam_lim : Tendsto dlamSeq atTop (nhds dlam_lim)) :
    IsScalarKKT F_lim dlam_lim (M * dlam_lim) M := by
  rcases tendsto_perzynaRate_kkt hdlam₀ hm hη_pos hη_lim hseq hF_lim hdlam_lim with
    ⟨hF, hd, hcomp⟩
  rw [isScalarKKT_iff]
  exact ⟨hF, hd, hcomp, rfl⟩

/-- Multi-mechanism rate-independent limit: componentwise Perzyna overstress graphs converge to
`IsDirectionalKKT F_lim dlam_lim` as every mode viscosity $\eta_{k,a} \to 0^+$. -/
theorem tendsto_perzynaPotential_isDirectionalKKT {ιA : Type*}
    {dlam₀ m F_lim dlam_lim : ιA → ℝ} (hdlam₀ : ∀ a, 0 < dlam₀ a) (hm : ∀ a, 0 < m a)
    {ηSeq FSeq dlamSeq : ℕ → ιA → ℝ} (hη_pos : ∀ k a, 0 < ηSeq k a)
    (hη_lim : ∀ a, Tendsto (fun k ↦ ηSeq k a) atTop (nhds 0))
    (hseq : ∀ k a, 0 ≤ dlamSeq k a ∧
      dlamSeq k a = perzynaRate (ηSeq k a) (dlam₀ a) (m a) (FSeq k a))
    (hF_lim : ∀ a, Tendsto (fun k ↦ FSeq k a) atTop (nhds (F_lim a)))
    (hdlam_lim : ∀ a, Tendsto (fun k ↦ dlamSeq k a) atTop (nhds (dlam_lim a))) :
    IsDirectionalKKT F_lim dlam_lim := by
  rw [isDirectionalKKT_iff]
  have hmode := fun a ↦ tendsto_perzynaRate_kkt (hdlam₀ a) (hm a) (fun k ↦ hη_pos k a)
    (hη_lim a) (fun k ↦ hseq k a) (hF_lim a) (hdlam_lim a)
  exact ⟨fun a ↦ (hmode a).1, fun a ↦ (hmode a).2.1, fun a ↦ (hmode a).2.2⟩

/-- Non-vacuity witness on `Fin 2` for coupled positive-definite viscosity and vanishing-viscosity
Perzyna convergence to both active and inactive rate-independent KKT limits. -/
theorem viscous_coupled_and_perzyna_witness_fin_two :
    ∃ (ηMat : Matrix (Fin 2) (Fin 2) ℝ) (F dlam : Fin 2 → ℝ),
      ηMat.PosDef ∧ (∀ a, 0 < dlam a) ∧
      IsDirectionalKKT (fun a ↦ F a - (ηMat *ᵥ dlam) a) dlam ∧
      0 < coupledViscousPotential ηMat dlam ∧
      ∃ (ηSeq FSeq dlamSeq : ℕ → Fin 2 → ℝ),
        (∀ k a, 0 < ηSeq k a) ∧ (∀ a, Tendsto (fun k ↦ ηSeq k a) atTop (nhds 0)) ∧
        (∀ k a, 0 ≤ dlamSeq k a ∧ dlamSeq k a = perzynaRate (ηSeq k a) 1 2 (FSeq k a)) ∧
        IsDirectionalKKT (![0, -1]) (![1, 0]) ∧
        (∀ a, Tendsto (fun k ↦ FSeq k a) atTop (nhds (![0, -1] a))) ∧
        (∀ a, Tendsto (fun k ↦ dlamSeq k a) atTop (nhds (![1, 0] a))) := by
  let ηMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  let dlam : Fin 2 → ℝ := ![1, 2]
  let F : Fin 2 → ℝ := ηMat *ᵥ dlam
  have hHerm : ηMat.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ηMat]
  have hPos : ηMat.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, ηMat, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsq : x 0 * (2 * x 0 + 1 * x 1) + x 1 * (1 * x 0 + 2 * x 1) =
        (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by ring
    rw [hsq]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
    rcases hne with h0 | h1 <;> positivity
  have hd_pos : ∀ a : Fin 2, 0 < dlam a := fun a ↦ by fin_cases a <;> norm_num [dlam]
  have hd_ne : dlam ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [dlam] at this
  have hKKT : IsDirectionalKKT (fun a ↦ F a - (ηMat *ᵥ dlam) a) dlam := by
    rw [isDirectionalKKT_iff]
    exact ⟨fun a ↦ by simp [F], fun a ↦ (hd_pos a).le, fun a ↦ by simp [F]⟩
  let ηSeq : ℕ → Fin 2 → ℝ := fun k _ ↦ 1 / ((k : ℝ) + 1)
  let FSeq : ℕ → Fin 2 → ℝ := fun k a ↦ ![1 / ((k : ℝ) + 1), -1] a
  let dlamSeq : ℕ → Fin 2 → ℝ := fun _ a ↦ ![1, 0] a
  have hη_pos : ∀ k a, 0 < ηSeq k a := fun k _ ↦ by positivity
  have h0_lim : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hη_lim : ∀ a, Tendsto (fun k ↦ ηSeq k a) atTop (nhds 0) := fun _ ↦ h0_lim
  have hseq : ∀ k a, 0 ≤ dlamSeq k a ∧
      dlamSeq k a = perzynaRate (ηSeq k a) 1 2 (FSeq k a) := fun k a ↦ by
    fin_cases a
    · refine ⟨by norm_num [dlamSeq], ?_⟩
      simp only [dlamSeq, perzynaRate_apply, ηSeq, FSeq, one_mul, Fin.zero_eta,
        Matrix.cons_val_zero]
      rw [div_self (by positivity : (1 / ((k : ℝ) + 1)) ≠ 0)]; norm_num
    · refine ⟨by norm_num [dlamSeq], ?_⟩
      simp only [dlamSeq, perzynaRate_apply, ηSeq, FSeq, one_mul, Fin.mk_one,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      have hneg : (-1 : ℝ) / (1 / ((k : ℝ) + 1)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
      rw [max_eq_right hneg, Real.zero_rpow (by norm_num)]
  have hF_lim : ∀ a, Tendsto (fun k ↦ FSeq k a) atTop (nhds (![0, -1] a)) := fun a ↦ by
    fin_cases a
    · simpa only [FSeq, Fin.zero_eta, Matrix.cons_val_zero] using h0_lim
    · simp [FSeq]
  have hdlam_lim : ∀ a, Tendsto (fun k ↦ dlamSeq k a) atTop (nhds (![1, 0] a)) := fun a ↦ by
    fin_cases a <;> simp [dlamSeq]
  have hkkt_lim := tendsto_perzynaPotential_isDirectionalKKT
    (fun _ ↦ one_pos) (fun _ ↦ by norm_num) hη_pos hη_lim hseq hF_lim hdlam_lim
  exact ⟨ηMat, F, dlam, hPos, hd_pos, hKKT, coupledViscousPotential_pos hPos hd_ne,
    ηSeq, FSeq, dlamSeq, hη_pos, hη_lim, hseq, hkkt_lim, hF_lim, hdlam_lim⟩

end Papers.arxiv_2608_25991
