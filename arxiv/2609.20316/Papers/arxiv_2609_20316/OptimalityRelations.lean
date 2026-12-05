module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chamila Malagoda Gamage, "Continuous Dual
   Maximizers for Fixed-Reference Entropy-Regularized Wasserstein Barycenters",
   arXiv:2609.20316, https://arxiv.org/abs/2609.20316. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.Basic
public import Papers.arxiv_2609_20316.Defs
public import Papers.arxiv_2609_20316.DualAttainment
public import Papers.arxiv_2609_20316.StrongDuality
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.ContinuousMap.Compact
import Papers.arxiv_2609_20316.PrimalExistence
import Papers.arxiv_2609_20316.SourceTransform
import Papers.arxiv_2609_20316.TargetTransform

/-!
# Primal--Dual Optimality Relations, Barycenter Density, and Gauge Uniqueness

Formalization of `thm:primal-dual-relations` (`eq:gibbs-plan`, `eq:first-marginal-system`,
`eq:target-potential-formula`, `eq:barycenter-density`), uniqueness of continuous dual maximizers
modulo additive gauge (`cor:gauge-uniqueness`), and a concrete non-degenerate 2-marginal
non-vacuity model (`exists_nontrivial_fixedRefBarycenter_model`).

## Main declarations

- `optimal_plan_eq_gibbsMeasure`, `optimal_plan_eq_gibbsProbabilityMeasure`,
  `optimal_plan_rnDeriv_eq_gibbsDensity`: exponential Gibbs characterization (`eq:gibbs-plan`).
- `first_marginal_schroedinger_system`: fiberwise first-marginal Schrödinger normalization
  (`eq:first-marginal-system`).
- `target_potential_formula`: explicit logarithmic formula for optimal target potentials
  (`eq:target-potential-formula`).
- `targetMarginalIntegral_pos`, `targetMarginalIntegral_continuous`,
  `barycenter_density_pos`, `barycenter_density_continuous`,
  `barycenter_eq_withDensity`, `barycenter_rnDeriv_eq`, `barycenter_equiv_eta`:
  explicit continuous strictly positive barycenter density `∏ⱼ Aⱼ*(y)^{λⱼ}` and mutual
  absolute continuity with the reference measure `η` (`eq:barycenter-density`).
- `continuous_dual_maximizer_unique_mod_gauge`: uniqueness of continuous dual maximizers up to
  weighted zero-sum constant shifts (`cor:gauge-uniqueness`).
- `exists_nontrivial_fixedRefBarycenter_model`: concrete non-degenerate 2-marginal model on
  `Bool` witnessing non-vacuity of all standing assumptions and primal--dual theorems.

## Source correspondence

- `entropy_regularized_barycenter.tex` (`arXiv:2609.20316`),
  Section 6 (`thm:primal-dual-relations`, `eq:gibbs-plan`, `eq:first-marginal-system`,
  `eq:target-potential-formula`, `eq:barycenter-density`, `cor:gauge-uniqueness`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_20316

open MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal

section Helpers

private theorem integrable_of_compact {Z : Type*}
    [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (μ : ProbabilityMeasure Z) {f : Z → ℝ} (hf : Continuous f) :
    Integrable f (μ : Measure Z) :=
  (ContinuousMap.equivBoundedOfCompact Z ℝ ⟨f, hf⟩).integrable (μ := (μ : Measure Z))

private theorem integral_pos_of_pos {Z : Type*}
    [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (μ : ProbabilityMeasure Z) {f : Z → ℝ} (hf : Continuous f) (hf_pos : ∀ z, 0 < f z) :
    0 < ∫ z : Z, f z ∂(μ : Measure Z) := by
  have hprob : IsProbabilityMeasure (μ : Measure Z) := μ.2
  rw [integral_pos_iff_support_of_nonneg (fun z ↦ (hf_pos z).le) (integrable_of_compact μ hf)]
  have hsupp : Function.support f = univ := eq_univ_of_forall fun z ↦ (hf_pos z).ne'
  rw [hsupp, measure_univ]
  exact zero_lt_one

private theorem integral_exp_pos {Z : Type*}
    [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (μ : ProbabilityMeasure Z) {f : Z → ℝ} (hf : Continuous f) :
    0 < ∫ z : Z, Real.exp (f z) ∂(μ : Measure Z) :=
  integral_pos_of_pos μ hf.rexp fun _ ↦ Real.exp_pos _

private theorem continuous_gibbsDensity {A Y : Type*}
    [TopologicalSpace A] [TopologicalSpace Y]
    (c : C(A × Y, ℝ)) (ε : ℝ) (φ : C(A, ℝ)) (ψ : C(Y, ℝ)) :
    Continuous (gibbsDensity c ε φ ψ) := by
  have heq : gibbsDensity c ε φ ψ = fun z : A × Y ↦ Real.exp ((φ z.1 + ψ z.2 - c z) / ε) := by
    ext z
    exact gibbsDensity_apply c ε φ ψ z
  rw [heq]
  exact (((φ.continuous.comp continuous_fst).add
    (ψ.continuous.comp continuous_snd)).sub c.continuous).div_const ε |>.rexp

private theorem isOpenPosMeasure_refProd {A Y : Type*}
    [TopologicalSpace A] [MeasurableSpace A]
    [TopologicalSpace Y] [MeasurableSpace Y]
    {ν : ProbabilityMeasure A} {η : ProbabilityMeasure Y}
    (hν : isFullSupport ν) (hη : isFullSupport η) :
    (refProd ν η : Measure (A × Y)).IsOpenPosMeasure where
  open_pos U hU hne := by
    obtain ⟨⟨x, y⟩, hxy⟩ := hne
    obtain ⟨V, W, hV, hW, hxV, hyW, hVW⟩ := isOpen_prod_iff.mp hU x y hxy
    have hν_open : (ν : Measure A).IsOpenPosMeasure := isOpenPosMeasure_of_isFullSupport hν
    have hη_open : (η : Measure Y).IsOpenPosMeasure := isOpenPosMeasure_of_isFullSupport hη
    have hV_ne : (ν : Measure A) V ≠ 0 := hV.measure_ne_zero (ν : Measure A) ⟨x, hxV⟩
    have hW_ne : (η : Measure Y) W ≠ 0 := hW.measure_ne_zero (η : Measure Y) ⟨y, hyW⟩
    have hprod_ne : (refProd ν η : Measure (A × Y)) (V ×ˢ W) ≠ 0 := by
      rw [coe_refProd, Measure.prod_prod]
      exact mul_ne_zero hV_ne hW_ne
    exact fun hU0 ↦ hprod_ne (measure_mono_null hVW hU0)

private theorem gibbsMeasure_rnDeriv_eq {A Y : Type*}
    [TopologicalSpace A] [MeasurableSpace A]
    [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace (A × Y)]
    (c : C(A × Y, ℝ)) (ε : ℝ) (ξ : ProbabilityMeasure (A × Y))
    (φ : C(A, ℝ)) (ψ : C(Y, ℝ)) :
    (gibbsMeasure c ε ξ φ ψ).rnDeriv (ξ : Measure (A × Y)) =ᵐ[(ξ : Measure (A × Y))]
      fun z ↦ ENNReal.ofReal (gibbsDensity c ε φ ψ z) := by
  let ξm : Measure (A × Y) := (ξ : Measure (A × Y))
  let f : A × Y → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (gibbsDensity c ε φ ψ z)
  have hf_meas : AEMeasurable f ξm :=
    (ENNReal.continuous_ofReal.comp (continuous_gibbsDensity c ε φ ψ)).aemeasurable
  have h1 := Measure.rnDeriv_withDensity_left_of_absolutelyContinuous
    (Measure.AbsolutelyContinuous.rfl (μ := ξm)) hf_meas
  have h2 := Measure.rnDeriv_self ξm
  rw [gibbsMeasure_def]
  change (ξm.withDensity f).rnDeriv ξm =ᵐ[ξm] f
  filter_upwards [h1, h2] with z hz1 hz2
  rw [hz1, hz2, mul_one]

end Helpers

section GibbsPlan

/-- **Theorem (`thm:primal-dual-relations`, `eq:gibbs-plan`)**: under the standing assumptions,
every optimal plan `γ*ᵢ` equals the Gibbs probability measure induced by any continuous dual
maximizer `(φ*, ψ*)`. -/
theorem optimal_plan_eq_gibbsProbabilityMeasure {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {c : ∀ i, C(X i × Y, ℝ)} {lam : Fin p → ℝ} {ε : ℝ}
    {ν : ∀ i, ProbabilityMeasure (X i)} {η : ProbabilityMeasure Y}
    {γStar : ∀ i, ProbabilityMeasure (X i × Y)}
    {potStar : AdmissiblePotentials X Y lam}
    (hε : 0 < ε) (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = 1)
    (hν_supp : ∀ i, isFullSupport (ν i)) (hη_supp : isFullSupport η)
    (hopt : IsOptimalPlan c lam ε ν η γStar)
    (hmax : IsContinuousDualMaximizer c lam ε ν η potStar) (i : Fin p) :
    γStar i = gibbsProbabilityMeasure (c i) hε (ν i) η (potStar.phi i) (potStar.psi i)
      ((maximizer_transform_identities hε hlam_pos hlam_sum hν_supp hη_supp hmax).1 i) := by
  obtain ⟨hφ, hψ⟩ := maximizer_transform_identities hε hlam_pos hlam_sum hν_supp hη_supp hmax
  obtain ⟨_, _, huniq⟩ := existsUnique_optimalPlan c lam ε ν η hε hlam_pos
  have hg_opt := gibbsProbabilityMeasure_isOptimalPlan c lam hε ν η hlam_pos hlam_sum potStar hφ hψ
  exact congrFun ((huniq γStar hopt).trans (huniq _ hg_opt).symm) i

/-- **Theorem (`thm:primal-dual-relations`, `eq:gibbs-plan`)**: under the standing assumptions, the
underlying measure of every optimal plan `γ*ᵢ` equals `gibbsMeasure` relative to `νᵢ ⊗ η`. -/
theorem optimal_plan_eq_gibbsMeasure {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {c : ∀ i, C(X i × Y, ℝ)} {lam : Fin p → ℝ} {ε : ℝ}
    {ν : ∀ i, ProbabilityMeasure (X i)} {η : ProbabilityMeasure Y}
    {γStar : ∀ i, ProbabilityMeasure (X i × Y)}
    {potStar : AdmissiblePotentials X Y lam}
    (hε : 0 < ε) (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = 1)
    (hν_supp : ∀ i, isFullSupport (ν i)) (hη_supp : isFullSupport η)
    (hopt : IsOptimalPlan c lam ε ν η γStar)
    (hmax : IsContinuousDualMaximizer c lam ε ν η potStar) (i : Fin p) :
    (γStar i : Measure (X i × Y)) =
      gibbsMeasure (c i) ε (refProd (ν i) η) (potStar.phi i) (potStar.psi i) := by
  rw [optimal_plan_eq_gibbsProbabilityMeasure hε hlam_pos hlam_sum hν_supp hη_supp hopt hmax i,
    coe_gibbsProbabilityMeasure]

/-- **Theorem (`thm:primal-dual-relations`, `eq:gibbs-plan`)**: the Radon--Nikodym derivative
`dγ*ᵢ / d(νᵢ ⊗ η)` agrees `(νᵢ ⊗ η)`-a.e. with `exp((φ*ᵢ(x) + ψ*ᵢ(y) - cᵢ(x, y)) / ε)`. -/
theorem optimal_plan_rnDeriv_eq_gibbsDensity {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {c : ∀ i, C(X i × Y, ℝ)} {lam : Fin p → ℝ} {ε : ℝ}
    {ν : ∀ i, ProbabilityMeasure (X i)} {η : ProbabilityMeasure Y}
    {γStar : ∀ i, ProbabilityMeasure (X i × Y)}
    {potStar : AdmissiblePotentials X Y lam}
    (hε : 0 < ε) (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = 1)
    (hν_supp : ∀ i, isFullSupport (ν i)) (hη_supp : isFullSupport η)
    (hopt : IsOptimalPlan c lam ε ν η γStar)
    (hmax : IsContinuousDualMaximizer c lam ε ν η potStar) :
    ∀ i, (γStar i : Measure (X i × Y)).rnDeriv (refProd (ν i) η : Measure (X i × Y)) =ᵐ[
      (refProd (ν i) η : Measure (X i × Y))]
      fun z ↦ ENNReal.ofReal (gibbsDensity (c i) ε (potStar.phi i) (potStar.psi i) z) := by
  intro i
  rw [optimal_plan_eq_gibbsMeasure hε hlam_pos hlam_sum hν_supp hη_supp hopt hmax i]
  exact gibbsMeasure_rnDeriv_eq (c i) ε (refProd (ν i) η) (potStar.phi i) (potStar.psi i)

end GibbsPlan

section SchroedingerSystem

/-- **Theorem (`thm:primal-dual-relations`, `eq:first-marginal-system`)**: for every continuous
dual maximizer `(φ*, ψ*)`, every index `i`, and every `x ∈ Xᵢ`, the `Y`-marginal integral of the
Gibbs density equals `1`. -/
theorem first_marginal_schroedinger_system {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {c : ∀ i, C(X i × Y, ℝ)} {lam : Fin p → ℝ} {ε : ℝ}
    {ν : ∀ i, ProbabilityMeasure (X i)} {η : ProbabilityMeasure Y}
    {potStar : AdmissiblePotentials X Y lam}
    (hε : 0 < ε) (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = 1)
    (hν_supp : ∀ i, isFullSupport (ν i)) (hη_supp : isFullSupport η)
    (hmax : IsContinuousDualMaximizer c lam ε ν η potStar)
    (i : Fin p) (x : X i) :
    ∫ y, Real.exp ((potStar.phi i x + potStar.psi i y - c i (x, y)) / ε) ∂(η : Measure Y) = 1 := by
  obtain ⟨hφ, _⟩ := maximizer_transform_identities hε hlam_pos hlam_sum hν_supp hη_supp hmax
  rw [hφ i]
  exact integral_exp_sourceTransform_fiber_eq_one (c i) hε.ne' η (potStar.psi i) x

/-- **Theorem (`thm:primal-dual-relations`, `eq:target-potential-formula`)**: every optimal target
potential satisfies `ψ*ᵢ(y) = ε (∑ⱼ λⱼ log A*ⱼ(y) - log A*ᵢ(y))`. -/
theorem target_potential_formula {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {c : ∀ i, C(X i × Y, ℝ)} {lam : Fin p → ℝ} {ε : ℝ}
    {ν : ∀ i, ProbabilityMeasure (X i)} {η : ProbabilityMeasure Y}
    {potStar : AdmissiblePotentials X Y lam}
    (hε : 0 < ε) (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = 1)
    (hν_supp : ∀ i, isFullSupport (ν i)) (hη_supp : isFullSupport η)
    (hmax : IsContinuousDualMaximizer c lam ε ν η potStar)
    (i : Fin p) (y : Y) :
    potStar.psi i y =
      ε * (∑ j, lam j * Real.log (targetMarginalIntegral (c j) ε (ν j) (potStar.phi j) y) -
        Real.log (targetMarginalIntegral (c i) ε (ν i) (potStar.phi i) y)) := by
  obtain ⟨_, hψ⟩ := maximizer_transform_identities hε hlam_pos hlam_sum hν_supp hη_supp hmax
  rw [hψ i, targetTransform_apply]
  simp only [reverseTransform_apply, ← targetMarginalIntegral_def]
  have hsum_rew :
      ∑ j, lam j * (-ε * Real.log (targetMarginalIntegral (c j) ε (ν j) (potStar.phi j) y)) =
      -(ε * ∑ j, lam j * Real.log (targetMarginalIntegral (c j) ε (ν j) (potStar.phi j) y)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_rew]
  ring

end SchroedingerSystem

section BarycenterDensity

/-- Strict positivity of the target marginal integral `A*(y) = ∫_X exp((φ(x) - c(x, y)) / ε) dν(x)`
for continuous potentials and costs on compact spaces. -/
theorem targetMarginalIntegral_pos {A Y : Type*}
    [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    [TopologicalSpace Y]
    (c : C(A × Y, ℝ)) (ε : ℝ) (ν : ProbabilityMeasure A) (φ : C(A, ℝ)) (y : Y) :
    0 < targetMarginalIntegral c ε ν φ y := by
  rw [targetMarginalIntegral_def]
  exact integral_exp_pos ν
    ((φ.continuous.sub (c.continuous.comp (continuous_id.prodMk continuous_const))).div_const ε)

/-- Continuity of the target marginal integral `y ↦ A*(y)` on `Y`. -/
theorem targetMarginalIntegral_continuous {A Y : Type*}
    [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    [TopologicalSpace Y]
    (c : C(A × Y, ℝ)) {ε : ℝ} (hε : ε ≠ 0) (ν : ProbabilityMeasure A) (φ : C(A, ℝ)) :
    Continuous (targetMarginalIntegral c ε ν φ) := by
  have heq : targetMarginalIntegral c ε ν φ =
      fun y ↦ Real.exp (-((reverseTransform c ε ν φ y) / ε)) := by
    ext y
    have hpos : 0 < targetMarginalIntegral c ε ν φ y := targetMarginalIntegral_pos c ε ν φ y
    rw [reverseTransform_apply, ← targetMarginalIntegral_def]
    have hd : (-ε * Real.log (targetMarginalIntegral c ε ν φ y)) / ε =
        -Real.log (targetMarginalIntegral c ε ν φ y) := by
      field_simp [hε]
    rw [hd, neg_neg, Real.exp_log hpos]
  rw [heq]
  exact ((reverseTransform c ε ν φ).continuous.div_const ε).neg.rexp

/-- Strict positivity of the barycenter density `∏ⱼ Aⱼ(y)^{λⱼ}` for all `y ∈ Y`. -/
theorem barycenter_density_pos {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, OpensMeasurableSpace (X i)]
    [TopologicalSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) (ε : ℝ)
    (ν : ∀ i, ProbabilityMeasure (X i)) (φ : ∀ i, C(X i, ℝ)) (y : Y) :
    0 < ∏ j, targetMarginalIntegral (c j) ε (ν j) (φ j) y ^ lam j :=
  Finset.prod_pos fun j _ ↦
    Real.rpow_pos_of_pos (targetMarginalIntegral_pos (c j) ε (ν j) (φ j) y) _

/-- Continuity of the barycenter density `y ↦ ∏ⱼ Aⱼ(y)^{λⱼ}` on `Y`. -/
theorem barycenter_density_continuous {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, OpensMeasurableSpace (X i)]
    [TopologicalSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (ν : ∀ i, ProbabilityMeasure (X i)) (φ : ∀ i, C(X i, ℝ)) :
    Continuous fun y ↦ ∏ j, targetMarginalIntegral (c j) ε (ν j) (φ j) y ^ lam j := by
  induction (Finset.univ : Finset (Fin p)) using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have heq :
        (fun y : Y ↦ ∏ j ∈ insert a s, targetMarginalIntegral (c j) ε (ν j) (φ j) y ^ lam j) =
        fun y ↦ (targetMarginalIntegral (c a) ε (ν a) (φ a) y ^ lam a) *
          ∏ j ∈ s, targetMarginalIntegral (c j) ε (ν j) (φ j) y ^ lam j := by
      ext y
      exact Finset.prod_insert ha
    rw [heq]
    exact ((targetMarginalIntegral_continuous (c a) hε (ν a) (φ a)).rpow_const fun y ↦
      Or.inl (targetMarginalIntegral_pos (c a) ε (ν a) (φ a) y).ne').mul ih

private theorem gibbs_col_integral_eq_barycenterDensity' {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, OpensMeasurableSpace (X i)]
    [TopologicalSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) {ε : ℝ} (hε : 0 < ε)
    (ν : ∀ i, ProbabilityMeasure (X i)) (φ : ∀ i, C(X i, ℝ))
    (i : Fin p) (y : Y) :
    ∫ x, gibbsDensity (c i) ε (φ i) (targetTransform c lam ε ν φ i) (x, y)
      ∂(ν i : Measure (X i)) =
      ∏ j, targetMarginalIntegral (c j) ε (ν j) (φ j) y ^ lam j := by
  have hrew :
      (fun x ↦ gibbsDensity (c i) ε (φ i) (targetTransform c lam ε ν φ i) (x, y)) =
        fun x ↦ Real.exp ((φ i x - c i (x, y)) / ε) *
          Real.exp (targetTransform c lam ε ν φ i y / ε) := by
    ext x
    simp only [gibbsDensity_apply]
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hrew, integral_mul_const, ← targetMarginalIntegral_def]
  have hpos : ∀ j, 0 < targetMarginalIntegral (c j) ε (ν j) (φ j) y := fun j ↦
    targetMarginalIntegral_pos (c j) ε (ν j) (φ j) y
  have hdiv : targetTransform c lam ε ν φ i y / ε =
      -Real.log (targetMarginalIntegral (c i) ε (ν i) (φ i) y) +
        ∑ j, lam j * Real.log (targetMarginalIntegral (c j) ε (ν j) (φ j) y) := by
    simp only [targetTransform_apply, reverseTransform_apply, targetMarginalIntegral_def]
    rw [sub_div, Finset.sum_div]
    have h1 : (-ε * Real.log (∫ x, Real.exp ((φ i x - c i (x, y)) / ε) ∂(ν i : Measure (X i)))) /
        ε = -Real.log (∫ x, Real.exp ((φ i x - c i (x, y)) / ε) ∂(ν i : Measure (X i))) := by
      field_simp [hε.ne']
    have h2 : ∀ j ∈ Finset.univ,
        (lam j * (-ε * Real.log (∫ x, Real.exp ((φ j x - c j (x, y)) / ε)
          ∂(ν j : Measure (X j))))) / ε =
        -(lam j * Real.log (∫ x, Real.exp ((φ j x - c j (x, y)) / ε)
          ∂(ν j : Measure (X j)))) := by
      intro j _
      field_simp [hε.ne']
    rw [h1, Finset.sum_congr rfl h2, Finset.sum_neg_distrib, sub_neg_eq_add]
  rw [hdiv, Real.exp_add, Real.exp_neg, Real.exp_log (hpos i), ← mul_assoc,
    mul_inv_cancel₀ (hpos i).ne', one_mul, Real.exp_sum]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [mul_comm, Real.exp_mul, Real.exp_log (hpos j)]

/-- **Theorem (`thm:primal-dual-relations`, `eq:barycenter-density`)**: the fixed-reference
entropy-regularized barycenter `ν_ε` equals `η.withDensity (∏ⱼ A*ⱼ(y)^{λⱼ})`. -/
theorem barycenter_eq_withDensity {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {c : ∀ i, C(X i × Y, ℝ)} {lam : Fin p → ℝ} {ε : ℝ}
    {ν : ∀ i, ProbabilityMeasure (X i)} {η : ProbabilityMeasure Y}
    {μStar : ProbabilityMeasure Y}
    {potStar : AdmissiblePotentials X Y lam}
    (hp : 2 ≤ p) (hε : 0 < ε) (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = 1)
    (hν_supp : ∀ i, isFullSupport (ν i)) (hη_supp : isFullSupport η)
    (hμ : IsBarycenter c lam ε ν η μStar)
    (hmax : IsContinuousDualMaximizer c lam ε ν η potStar) :
    (μStar : Measure Y) = (η : Measure Y).withDensity (fun y ↦
      ENNReal.ofReal (∏ j, targetMarginalIntegral (c j) ε (ν j) (potStar.phi j) y ^ lam j)) := by
  rw [isBarycenter_def] at hμ
  obtain ⟨γ, hγ_opt, hγ_coup⟩ := hμ
  obtain ⟨_, hψ⟩ := maximizer_transform_identities hε hlam_pos hlam_sum hν_supp hη_supp hmax
  let i₀ : Fin p := ⟨0, by omega⟩
  have hsnd : (γ i₀ : Measure (X i₀ × Y)).snd = (μStar : Measure Y) := (hγ_coup i₀).snd_eq
  rw [← hsnd, optimal_plan_eq_gibbsMeasure hε hlam_pos hlam_sum hν_supp hη_supp hγ_opt hmax i₀,
    gibbsMeasure_def, coe_refProd]
  let bDens : Y → ℝ := fun y ↦ ∏ j, targetMarginalIntegral (c j) ε (ν j) (potStar.phi j) y ^ lam j
  let f : X i₀ × Y → ℝ≥0∞ :=
    fun z ↦ ENNReal.ofReal (gibbsDensity (c i₀) ε (potStar.phi i₀) (potStar.psi i₀) z)
  have hf_meas : AEMeasurable f ((ν i₀ : Measure (X i₀)).prod (η : Measure Y)) :=
    (ENNReal.continuous_ofReal.comp
      (continuous_gibbsDensity (c i₀) ε (potStar.phi i₀) (potStar.psi i₀))).aemeasurable
  have hcol : ∀ y : Y,
      ∫⁻ x, ENNReal.ofReal (gibbsDensity (c i₀) ε (potStar.phi i₀) (potStar.psi i₀) (x, y))
        ∂(ν i₀ : Measure (X i₀)) = ENNReal.ofReal (bDens y) := by
    intro y
    have hslice_cont : Continuous fun x : X i₀ ↦
        gibbsDensity (c i₀) ε (potStar.phi i₀) (potStar.psi i₀) (x, y) :=
      (continuous_gibbsDensity (c i₀) ε (potStar.phi i₀) (potStar.psi i₀)).comp
        (continuous_id.prodMk (continuous_const : Continuous fun _ : X i₀ ↦ y))
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_compact (ν i₀) hslice_cont)
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
    congr 1
    rw [hψ i₀]
    exact gibbs_col_integral_eq_barycenterDensity' c lam hε ν potStar.phi i₀ y
  ext t ht
  rw [Measure.snd_apply ht, ← univ_prod, withDensity_apply _ (MeasurableSet.univ.prod ht),
    setLIntegral_prod_symm _ hf_meas.restrict]
  simp only [Measure.restrict_univ]
  rw [setLIntegral_congr_fun_ae ht (Filter.Eventually.of_forall fun y _ ↦ hcol y)]
  exact (withDensity_apply (fun y ↦ ENNReal.ofReal (bDens y)) ht).symm

/-- **Theorem (`thm:primal-dual-relations`, `eq:barycenter-density`)**: the Radon--Nikodym
derivative `dν_ε / dη` agrees `η`-almost everywhere with `∏ⱼ A*ⱼ(y)^{λⱼ}`. -/
theorem barycenter_rnDeriv_eq {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {c : ∀ i, C(X i × Y, ℝ)} {lam : Fin p → ℝ} {ε : ℝ}
    {ν : ∀ i, ProbabilityMeasure (X i)} {η : ProbabilityMeasure Y}
    {μStar : ProbabilityMeasure Y}
    {potStar : AdmissiblePotentials X Y lam}
    (hp : 2 ≤ p) (hε : 0 < ε) (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = 1)
    (hν_supp : ∀ i, isFullSupport (ν i)) (hη_supp : isFullSupport η)
    (hμ : IsBarycenter c lam ε ν η μStar)
    (hmax : IsContinuousDualMaximizer c lam ε ν η potStar) :
    (μStar : Measure Y).rnDeriv (η : Measure Y) =ᵐ[(η : Measure Y)] fun y ↦
      ENNReal.ofReal (∏ j, targetMarginalIntegral (c j) ε (ν j) (potStar.phi j) y ^ lam j) := by
  rw [barycenter_eq_withDensity hp hε hlam_pos hlam_sum hν_supp hη_supp hμ hmax]
  let f : Y → ℝ≥0∞ :=
    fun y ↦ ENNReal.ofReal (∏ j, targetMarginalIntegral (c j) ε (ν j) (potStar.phi j) y ^ lam j)
  have hf_meas : AEMeasurable f (η : Measure Y) :=
    (ENNReal.continuous_ofReal.comp
      (barycenter_density_continuous c lam hε.ne' ν potStar.phi)).aemeasurable
  have h1 := Measure.rnDeriv_withDensity_left_of_absolutelyContinuous
    (Measure.AbsolutelyContinuous.rfl (μ := (η : Measure Y))) hf_meas
  have h2 := Measure.rnDeriv_self (η : Measure Y)
  change ((η : Measure Y).withDensity f).rnDeriv (η : Measure Y) =ᵐ[(η : Measure Y)] f
  filter_upwards [h1, h2] with y hy1 hy2
  rw [hy1, hy2, mul_one]

/-- **Theorem (`thm:primal-dual-relations`)**: because the barycenter density `∏ⱼ A*ⱼ(y)^{λⱼ}` is
everywhere strictly positive, the barycenter `ν_ε` and the reference measure `η` are mutually
absolutely continuous (`ν_ε ≪ η` and `η ≪ ν_ε`). -/
theorem barycenter_equiv_eta {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {c : ∀ i, C(X i × Y, ℝ)} {lam : Fin p → ℝ} {ε : ℝ}
    {ν : ∀ i, ProbabilityMeasure (X i)} {η : ProbabilityMeasure Y}
    {μStar : ProbabilityMeasure Y}
    (hp : 2 ≤ p) (hε : 0 < ε) (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = 1)
    (hν_supp : ∀ i, isFullSupport (ν i)) (hη_supp : isFullSupport η)
    (hμ : IsBarycenter c lam ε ν η μStar) :
    (μStar : Measure Y) ≪ (η : Measure Y) ∧ (η : Measure Y) ≪ (μStar : Measure Y) := by
  obtain ⟨potStar, hmax⟩ := exists_continuous_dual_maximizer c lam hε ν η hlam_pos hlam_sum
  let bDens : Y → ℝ := fun y ↦ ∏ j, targetMarginalIntegral (c j) ε (ν j) (potStar.phi j) y ^ lam j
  have hμ_dens : (μStar : Measure Y) =
      (η : Measure Y).withDensity (fun y ↦ ENNReal.ofReal (bDens y)) :=
    barycenter_eq_withDensity hp hε hlam_pos hlam_sum hν_supp hη_supp hμ hmax
  have hb_cont : Continuous bDens := barycenter_density_continuous c lam hε.ne' ν potStar.phi
  have hb_pos : ∀ y, 0 < bDens y := barycenter_density_pos c lam ε ν potStar.phi
  have hη_dens : (η : Measure Y) =
      (μStar : Measure Y).withDensity (fun y ↦ ENNReal.ofReal (bDens y)⁻¹) := by
    rw [hμ_dens, ← withDensity_mul]
    · have hprod_one :
          (fun y ↦ ENNReal.ofReal (bDens y)) * (fun y ↦ ENNReal.ofReal (bDens y)⁻¹) = 1 := by
        ext y
        simp only [Pi.mul_apply, Pi.one_apply]
        rw [← ENNReal.ofReal_mul (hb_pos y).le, mul_inv_cancel₀ (hb_pos y).ne', ENNReal.ofReal_one]
      rw [hprod_one, withDensity_one]
    · exact (ENNReal.continuous_ofReal.comp hb_cont).measurable
    · exact (ENNReal.continuous_ofReal.comp (hb_cont.inv₀ fun y ↦ (hb_pos y).ne')).measurable
  exact ⟨hμ_dens ▸ withDensity_absolutelyContinuous _ _,
    hη_dens ▸ withDensity_absolutelyContinuous _ _⟩

end BarycenterDensity

section GaugeUniqueness

/-- **Corollary (`cor:gauge-uniqueness`, Uniqueness Modulo Gauge)**: any two continuous dual
maximizers `(φ, ψ)` and `(φ̃, ψ̃)` differ by an additive gauge shift `φ̃ᵢ = φᵢ - aᵢ`,
`ψ̃ᵢ = ψᵢ + aᵢ` with `∑ᵢ λᵢ aᵢ = 0`. -/
theorem continuous_dual_maximizer_unique_mod_gauge {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {c : ∀ i, C(X i × Y, ℝ)} {lam : Fin p → ℝ} {ε : ℝ}
    {ν : ∀ i, ProbabilityMeasure (X i)} {η : ProbabilityMeasure Y}
    {pot pot' : AdmissiblePotentials X Y lam}
    (hε : 0 < ε) (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = 1)
    (hν_supp : ∀ i, isFullSupport (ν i)) (hη_supp : isFullSupport η)
    (hmax : IsContinuousDualMaximizer c lam ε ν η pot)
    (hmax' : IsContinuousDualMaximizer c lam ε ν η pot') :
    ∃ a : Fin p → ℝ, ∑ i, lam i * a i = 0 ∧
      (∀ i, pot'.phi i = pot.phi i - ContinuousMap.const (X i) (a i)) ∧
      (∀ i, pot'.psi i = pot.psi i + ContinuousMap.const Y (a i)) := by
  obtain ⟨γStar, hγStar, _⟩ := existsUnique_optimalPlan c lam ε ν η hε hlam_pos
  have hrn1 :=
    optimal_plan_rnDeriv_eq_gibbsDensity hε hlam_pos hlam_sum hν_supp hη_supp hγStar hmax
  have hrn2 :=
    optimal_plan_rnDeriv_eq_gibbsDensity hε hlam_pos hlam_sum hν_supp hη_supp hγStar hmax'
  have hsum_zero : ∀ (i : Fin p) (z : X i × Y),
      (pot.phi i z.1 - pot'.phi i z.1) + (pot.psi i z.2 - pot'.psi i z.2) = 0 := by
    intro i
    let ξi : Measure (X i × Y) := (refProd (ν i) η : Measure (X i × Y))
    have hopen : ξi.IsOpenPosMeasure := isOpenPosMeasure_refProd (hν_supp i) hη_supp
    have hae : (fun z : X i × Y ↦
        (pot.phi i z.1 - pot'.phi i z.1) + (pot.psi i z.2 - pot'.psi i z.2)) =ᵐ[ξi]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [hrn1 i, hrn2 i] with z hz1 hz2
      have heq_ofReal : ENNReal.ofReal (gibbsDensity (c i) ε (pot.phi i) (pot.psi i) z) =
          ENNReal.ofReal (gibbsDensity (c i) ε (pot'.phi i) (pot'.psi i) z) := hz1.symm.trans hz2
      have hpos1 : 0 ≤ gibbsDensity (c i) ε (pot.phi i) (pot.psi i) z := by
        rw [gibbsDensity_apply]
        exact (Real.exp_pos _).le
      have hpos2 : 0 ≤ gibbsDensity (c i) ε (pot'.phi i) (pot'.psi i) z := by
        rw [gibbsDensity_apply]
        exact (Real.exp_pos _).le
      have heq_dens : gibbsDensity (c i) ε (pot.phi i) (pot.psi i) z =
          gibbsDensity (c i) ε (pot'.phi i) (pot'.psi i) z := by
        have htr := congrArg ENNReal.toReal heq_ofReal
        rwa [ENNReal.toReal_ofReal hpos1, ENNReal.toReal_ofReal hpos2] at htr
      simp only [gibbsDensity_apply] at heq_dens
      have hexp := congrArg Real.log heq_dens
      rw [Real.log_exp, Real.log_exp] at hexp
      have hmul := congrArg (fun t ↦ ε * t) hexp
      rw [mul_div_cancel₀ _ hε.ne', mul_div_cancel₀ _ hε.ne'] at hmul
      linarith
    have hcont : Continuous fun z : X i × Y ↦
        (pot.phi i z.1 - pot'.phi i z.1) + (pot.psi i z.2 - pot'.psi i z.2) :=
      (((pot.phi i).continuous.comp continuous_fst).sub
        ((pot'.phi i).continuous.comp continuous_fst)).add
        (((pot.psi i).continuous.comp continuous_snd).sub
          ((pot'.psi i).continuous.comp continuous_snd))
    exact congrFun (hcont.ae_eq_iff_eq (μ := ξi) continuous_const |>.mp hae)
  have hprob_η : IsProbabilityMeasure (η : Measure Y) := η.2
  have hY_ne : Nonempty Y :=
    (nonempty_of_measure_ne_zero (by simp : (η : Measure Y) univ ≠ 0)).to_type
  obtain ⟨y₀⟩ := hY_ne
  have hX_ne : ∀ i, Nonempty (X i) := fun i ↦ by
    have hprob_i : IsProbabilityMeasure (ν i : Measure (X i)) := (ν i).2
    exact (nonempty_of_measure_ne_zero (by simp : (ν i : Measure (X i)) univ ≠ 0)).to_type
  let x₀ : ∀ i, X i := fun i ↦ Classical.choice (hX_ne i)
  let a : Fin p → ℝ := fun i ↦ pot.phi i (x₀ i) - pot'.phi i (x₀ i)
  have hpsi_eq : ∀ i, pot'.psi i = pot.psi i + ContinuousMap.const Y (a i) := by
    intro i
    ext y
    have hxy := hsum_zero i (x₀ i, y)
    simp only [ContinuousMap.add_apply, ContinuousMap.const_apply, a]
    linarith
  have hphi_eq : ∀ i, pot'.phi i = pot.phi i - ContinuousMap.const (X i) (a i) := by
    intro i
    ext x
    have hxy := hsum_zero i (x, y₀)
    have hy0 := congrArg (fun f : C(Y, ℝ) ↦ f y₀) (hpsi_eq i)
    simp only [ContinuousMap.add_apply, ContinuousMap.const_apply] at hy0
    simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply]
    linarith
  have ha_sum : ∑ i, lam i * a i = 0 := by
    have h1 := pot'.sum_mul_psi y₀
    have h2 := pot.sum_mul_psi y₀
    have hrew : ∀ i ∈ Finset.univ, lam i * pot'.psi i y₀ = lam i * pot.psi i y₀ + lam i * a i := by
      intro i _
      have hy0 := congrArg (fun f : C(Y, ℝ) ↦ f y₀) (hpsi_eq i)
      simp only [ContinuousMap.add_apply, ContinuousMap.const_apply] at hy0
      rw [hy0]
      ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, h2, zero_add] at h1
    exact h1
  exact ⟨a, ha_sum, hphi_eq, hpsi_eq⟩

end GaugeUniqueness

section NonVacuity

private abbrev TwoPt : Type := ↥({(0 : ℝ), 1} : Set ℝ)

private def twoPtZero : TwoPt := ⟨0, mem_insert _ _⟩

private def twoPtOne : TwoPt := ⟨1, mem_insert_of_mem _ rfl⟩

private theorem twoPtZero_ne_twoPtOne : twoPtZero ≠ twoPtOne := by
  intro h
  have hv := congrArg Subtype.val h
  norm_num [twoPtZero, twoPtOne] at hv

private noncomputable def twoPtProbMeasure (q : ℝ≥0) (hq1 : q < 1) :
    ProbabilityMeasure TwoPt where
  val := q • Measure.dirac twoPtZero + (1 - q) • Measure.dirac twoPtOne
  property := by
    constructor
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply_of_mem (mem_univ _), ENNReal.smul_def, smul_eq_mul, mul_one,
      ← ENNReal.coe_add, add_tsub_cancel_of_le hq1.le, ENNReal.coe_one]

private theorem twoPtProbMeasure_isFullSupport (q : ℝ≥0) (hq0 : 0 < q) (hq1 : q < 1) :
    isFullSupport (twoPtProbMeasure q hq1) := by
  rw [isFullSupport_def, eq_univ_iff_forall]
  intro b
  rw [Measure.mem_support_iff_forall]
  intro U hU
  have hbU : b ∈ U := mem_of_mem_nhds hU
  have hdisj : b = twoPtZero ∨ b = twoPtOne := by
    rcases b.2 with h0 | h1
    · exact Or.inl (Subtype.ext h0)
    · exact Or.inr (Subtype.ext (mem_singleton_iff.mp h1))
  have hb_ne : (twoPtProbMeasure q hq1 : Measure TwoPt) {b} ≠ 0 := by
    rcases hdisj with rfl | rfl
    · simp only [twoPtProbMeasure, ProbabilityMeasure.coe_mk, FunLike.coe_add, FunLike.coe_smul,
        Pi.add_apply, Pi.smul_apply, Measure.dirac_apply' _ (MeasurableSet.singleton _),
        Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply, twoPtZero_ne_twoPtOne.symm,
        ↓reduceIte, ENNReal.smul_def, smul_eq_mul, mul_one, mul_zero, add_zero]
      exact_mod_cast hq0.ne'
    · simp only [twoPtProbMeasure, ProbabilityMeasure.coe_mk, FunLike.coe_add, FunLike.coe_smul,
        Pi.add_apply, Pi.smul_apply, Measure.dirac_apply' _ (MeasurableSet.singleton _),
        Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply, twoPtZero_ne_twoPtOne,
        ↓reduceIte, ENNReal.smul_def, smul_eq_mul, mul_zero, mul_one, zero_add]
      exact_mod_cast (tsub_pos_of_lt hq1).ne'
  exact pos_iff_ne_zero.mpr fun hU0 ↦ hb_ne (measure_mono_null (singleton_subset_iff.mpr hbU) hU0)

/-- Intended-domain non-vacuity check: exhibits a concrete non-degenerate 2-marginal model on
`TwoPt` (`({0, 1} : Set ℝ)`) with non-uniform full-support measures, non-constant continuous costs,
and positive weights summing to `1`, witnessing simultaneous satisfiability of all standing
hypotheses and primal--dual optimality theorems. -/
theorem exists_nontrivial_fixedRefBarycenter_model :
    ∃ (p : ℕ) (X : Fin p → Type) (Y : Type)
      (_ : ∀ i, MetricSpace (X i)) (_ : ∀ i, CompactSpace (X i))
      (_ : ∀ i, MeasurableSpace (X i)) (_ : ∀ i, BorelSpace (X i))
      (_ : MetricSpace Y) (_ : CompactSpace Y)
      (_ : MeasurableSpace Y) (_ : BorelSpace Y)
      (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) (ε : ℝ)
      (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y)
      (γStar : ∀ i, ProbabilityMeasure (X i × Y))
      (μStar : ProbabilityMeasure Y)
      (potStar : AdmissiblePotentials X Y lam),
      2 ≤ p ∧ 0 < ε ∧ (∀ i, 0 < lam i) ∧ ∑ i, lam i = 1 ∧
      (∀ i, isFullSupport (ν i)) ∧ isFullSupport η ∧
      (∃ y₁ y₂ : Y, y₁ ≠ y₂) ∧
      (∃ i, ∃ x₁ x₂, (ν i : Measure (X i)) {x₁} ≠ (ν i : Measure (X i)) {x₂}) ∧
      (∀ i, ∃ z₁ z₂, c i z₁ ≠ c i z₂) ∧
      IsOptimalPlan c lam ε ν η γStar ∧
      IsBarycenter c lam ε ν η μStar ∧
      IsContinuousDualMaximizer c lam ε ν η potStar := by
  have hcomp : CompactSpace TwoPt :=
    isCompact_iff_compactSpace.mp ((Set.finite_singleton (1 : ℝ)).insert 0).isCompact
  let c₀ : C(TwoPt × TwoPt, ℝ) :=
    ⟨fun z ↦ ((z.1 : ℝ) - (z.2 : ℝ)) ^ 2,
      ((continuous_subtype_val.comp continuous_fst).sub
        (continuous_subtype_val.comp continuous_snd)).pow 2⟩
  let c₁ : C(TwoPt × TwoPt, ℝ) :=
    ⟨fun z ↦ 2 * ((z.1 : ℝ) - (z.2 : ℝ)) ^ 2,
      continuous_const.mul
        (((continuous_subtype_val.comp continuous_fst).sub
          (continuous_subtype_val.comp continuous_snd)).pow 2)⟩
  let c : ∀ _ : Fin 2, C(TwoPt × TwoPt, ℝ) := ![c₀, c₁]
  let lam : Fin 2 → ℝ := ![1 / 3, 2 / 3]
  let ν₀ : ProbabilityMeasure TwoPt := twoPtProbMeasure (1 / 4) (by norm_num)
  let ν₁ : ProbabilityMeasure TwoPt := twoPtProbMeasure (3 / 5) (by norm_num)
  let ν : ∀ _ : Fin 2, ProbabilityMeasure TwoPt := ![ν₀, ν₁]
  let η : ProbabilityMeasure TwoPt := twoPtProbMeasure (1 / 2) (by norm_num)
  have hlam_pos : ∀ i : Fin 2, 0 < lam i := by
    intro i
    fin_cases i <;> simp [lam]
  have hlam_sum : ∑ i : Fin 2, lam i = 1 := by
    simp [Fin.sum_univ_two, lam]
    norm_num
  have hν_supp : ∀ i : Fin 2, isFullSupport (ν i) := by
    intro i
    fin_cases i
    · exact twoPtProbMeasure_isFullSupport (1 / 4) (by norm_num) (by norm_num)
    · exact twoPtProbMeasure_isFullSupport (3 / 5) (by norm_num) (by norm_num)
  have hη_supp : isFullSupport η :=
    twoPtProbMeasure_isFullSupport (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨γStar, hγStar, _⟩ :=
    existsUnique_optimalPlan (X := fun _ : Fin 2 ↦ TwoPt) (Y := TwoPt)
      c lam 1 ν η zero_lt_one hlam_pos
  obtain ⟨μStar, hμStar, _⟩ :=
    existsUnique_barycenter (X := fun _ : Fin 2 ↦ TwoPt) (Y := TwoPt)
      c lam 1 ν η le_rfl zero_lt_one hlam_pos
  obtain ⟨potStar, hpotStar⟩ :=
    exists_continuous_dual_maximizer (X := fun _ : Fin 2 ↦ TwoPt) (Y := TwoPt)
      c lam zero_lt_one ν η hlam_pos hlam_sum
  refine ⟨2, fun _ ↦ TwoPt, TwoPt, inferInstance, fun _ ↦ hcomp, inferInstance, inferInstance,
    inferInstance, hcomp, inferInstance, inferInstance,
    c, lam, 1, ν, η, γStar, μStar, potStar,
    le_rfl, zero_lt_one, hlam_pos, hlam_sum, hν_supp, hη_supp,
    ⟨twoPtZero, twoPtOne, twoPtZero_ne_twoPtOne⟩, ?_, ?_, hγStar, hμStar, hpotStar⟩
  · refine ⟨0, twoPtZero, twoPtOne, ?_⟩
    have h00 : (ν 0 : Measure TwoPt) {twoPtZero} = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
      simp [ν, ν₀, twoPtProbMeasure, ENNReal.smul_def, twoPtZero_ne_twoPtOne.symm]
    have h01 : (ν 0 : Measure TwoPt) {twoPtOne} = ((1 - 1 / 4 : ℝ≥0) : ℝ≥0∞) := by
      simp [ν, ν₀, twoPtProbMeasure, ENNReal.smul_def, twoPtZero_ne_twoPtOne]
    rw [h00, h01]
    intro h
    have h' := congrArg ENNReal.toReal h
    norm_num at h'
  · intro i
    fin_cases i
    · refine ⟨(twoPtZero, twoPtZero), (twoPtZero, twoPtOne), ?_⟩
      simp [c, c₀, twoPtZero, twoPtOne]
    · refine ⟨(twoPtZero, twoPtZero), (twoPtZero, twoPtOne), ?_⟩
      simp [c, c₁, twoPtZero, twoPtOne]

end NonVacuity

end Papers.arxiv_2609_20316
