module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noe Blassel, Louis Carillo, Shiva Darshan,
   Raphael Gastaldello, Alessandra Iacobucci, Elisa Marini, Regis Santet, Xiaocheng Shang,
   Gabriel Stoltz, Urbain Vaes, "Mathematical analysis and numerical methods for the computation
   of transport coefficients in molecular dynamics", arXiv:2605.10507v1,
   https://arxiv.org/abs/2605.10507v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10507.Systems
public import PaperLib.Probability.Diffusion.Generator
public import PaperLib.Probability.HypoellipticDiffusion.FokkerPlanckAdjoint
public import PaperLib.Probability.MarkovChain.DoeblinCLT
public import PaperLib.Probability.StochasticCalculus.MultiItoExpectation
public import PaperLib.Statistics.Semiparametric.TangentSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Analysis.Semigroups.GrowthBound
public import TauCeti.Analysis.Semigroups.Resolvent.Identity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Equilibrium Sampling, Generators, Discretizations, and Resolvent (§2.3)

This module formalizes §2.3 (`\label{sec:sampling_methods}`, lines 275–375) of `arXiv:2605.10507`
on canonical Boltzmann–Gibbs measures, finite-dimensional configuration and phase spaces,
`TauCeti.Semigroups` on $L^2_0(\pi)$, and Markov transition kernels:

1. **Langevin generators, weighted $L^2$ adjoints, and invariance (§2.3)**:
   `overdampedGenerator`, `posGibbsAdjoint`, `hamiltonianGenerator`, `ouMomentumGenerator`,
   `underdampedGenerator`, `phasePosGibbsAdjoint`, `phaseMomGibbsAdjoint`, and `momentumReversal`.
2. **Discretization schemes (§2.3)**:
   `overdampedEulerStep`, `overdampedEulerKernel`, `baoabB`, `baoabA`, `baoabO`, `baoabStep`, and
   `baoabKernel`, with Lebesgue shear preservation for `B`/`A` and canonical invariance of `O`.
3. **Centered $L^2_0(\pi)$, semigroup decay, and $\mathcal{L}_0^{-1}$ (§2.3)**:
   `MeasureTheory.zeroMeanL2` (reused from `PaperLib`), `centeringProj`, and Bochner-integral
   inverse `generatorInverse`.

## Source correspondence

* `noneq_review.tex` §2.3 (`\label{sec:sampling_methods}`, L275–375):
  overdamped and underdamped Langevin generators, BAOAB and Euler–Maruyama discretizations,
  $L^2_0(\pi)$ and $\mathcal{L}_0^{-1}$.
* Note on §2.3 (L316): `noneq_review.tex` writes `\calL_{\mathrm{OU}} = \frac{1}{\beta}\sum_{i=1}^d
  \partial_{p_i}^\star \partial_{p_i}` without the leading minus sign required by (L306) and
  (L318) `\partial_{p_i}^\star = -\partial_{p_i} + \beta (M^{-1}p)_i` (compare the overdamped
  formula at L346). `ouMomentumGenerator_eq_neg_weighted_adjoint` proves the corrected identity with
  `-\beta^{-1}`, and `ouMomentumGenerator_literal_eq_eight_counterexample` exhibits an explicit
  counterexample to the unsigned formula.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff NNReal ENNReal InnerProductSpace Topology BigOperators Matrix

namespace Papers.arxiv_2605_10507

/-! ### Section 1: Overdamped and Underdamped Langevin Generators and Invariance (§2.3) -/

section LangevinGenerators

private lemma volume_ne_zero_fin (d : ℕ) : (volume : Measure (Fin d → ℝ)) ≠ 0 := by
  intro h
  have h1 : (volume : Measure (Fin d → ℝ)) (Set.Icc (0 : Fin d → ℝ) 1) = 0 := by
    rw [h, FunLike.coe_zero, Pi.zero_apply]
  have hpos : 0 < (volume : Measure (Fin d → ℝ)) (Set.Icc (0 : Fin d → ℝ) 1) := by
    rw [Real.volume_Icc_pi]; simp [zero_lt_one]
  exact hpos.ne' h1

private lemma differentiable_coordPartial_of_contDiff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) : Differentiable ℝ (coordPartial i f) := by
  have hdf : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hdf2 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have hcp : coordPartial i f =
      fun q ↦ (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)) (fderiv ℝ f q) :=
    funext fun q ↦ by rw [coordPartial_apply, (hdf q).lineDeriv_eq_fderiv]; rfl
  rw [hcp]
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).differentiable.comp hdf2

private lemma integrable_withDensity_ofReal_iff {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {w : α → ℝ} (hwm : Measurable w) (hw_nn : ∀ x, 0 ≤ w x) (g : α → ℝ) :
    Integrable g (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) ↔
      Integrable (fun x ↦ g x * w x) μ := by
  have hfm : Measurable (fun x ↦ ENNReal.ofReal (w x)) := hwm.ennreal_ofReal
  have hlt : ∀ᵐ x ∂μ, ENNReal.ofReal (w x) < ⊤ := .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integrable_withDensity_iff hfm hlt]
  refine ⟨fun h ↦ h.congr (.of_forall fun x ↦ ?_), fun h ↦ h.congr (.of_forall fun x ↦ ?_)⟩ <;>
    simp [ENNReal.toReal_ofReal (hw_nn x), mul_comm]

private lemma integral_withDensity_ofReal_eq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {w : α → ℝ} (hwm : Measurable w) (hw_nn : ∀ x, 0 ≤ w x) (g : α → ℝ) :
    ∫ x, g x ∂(μ.withDensity fun x ↦ ENNReal.ofReal (w x)) = ∫ x, g x * w x ∂μ := by
  have hfm : Measurable (fun x ↦ ENNReal.ofReal (w x)) := hwm.ennreal_ofReal
  have hlt : ∀ᵐ x ∂μ, ENNReal.ofReal (w x) < ⊤ := .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hfm hlt]
  exact integral_congr_ae (.of_forall fun x ↦ by
    simp [ENNReal.toReal_ofReal (hw_nn x), smul_eq_mul, mul_comm])

private lemma coordPartial_canonicalPositionDensity {d : ℕ} (β : ℝ) {V : (Fin d → ℝ) → ℝ}
    (hV : Differentiable ℝ V) (i : Fin d) (q : Fin d → ℝ) :
    coordPartial i (canonicalPositionDensity β V) q =
      -β * coordPartial i V q * canonicalPositionDensity β V q := by
  have hV_upd : DifferentiableAt ℝ (fun t : ℝ ↦ V (Function.update q i t)) (q i) :=
    (hV _).comp (q i) (differentiable_update_coord q i (q i))
  have hexp_upd : HasDerivAt (fun t : ℝ ↦ Real.exp (-β * V (Function.update q i t)))
      (Real.exp (-β * V (Function.update q i (q i))) *
        (-β * deriv (fun t : ℝ ↦ V (Function.update q i t)) (q i))) (q i) :=
    (hV_upd.hasDerivAt.const_mul (-β)).exp
  rw [coordPartial_eq_deriv_update]
  change deriv (fun t : ℝ ↦ Real.exp (-β * V (Function.update q i t))) (q i) = _
  rw [hexp_upd.deriv, Function.update_eq_self, coordPartial_eq_deriv_update,
    canonicalPositionDensity_apply]; ring

private lemma integrable_canonicalPositionMeasure_iff {d : ℕ} (β : ℝ) {V : (Fin d → ℝ) → ℝ}
    (hVm : Measurable V) (hZ : 0 < positionPartitionFn β V volume) (g : (Fin d → ℝ) → ℝ) :
    Integrable g (canonicalPositionMeasure β V volume) ↔
      Integrable (fun q ↦ g q * ((positionPartitionFn β V volume)⁻¹ *
        canonicalPositionDensity β V q)) volume :=
  integrable_withDensity_ofReal_iff volume
    (measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_const.mul hVm)))
    (fun q ↦ mul_nonneg (inv_nonneg.mpr hZ.le) (canonicalPositionDensity_pos β V q).le) g

private lemma integral_canonicalPositionMeasure_eq {d : ℕ} (β : ℝ) {V : (Fin d → ℝ) → ℝ}
    (hVm : Measurable V) (hZ : 0 < positionPartitionFn β V volume) (g : (Fin d → ℝ) → ℝ) :
    ∫ q, g q ∂(canonicalPositionMeasure β V volume) =
      (positionPartitionFn β V volume)⁻¹ * ∫ q, g q * canonicalPositionDensity β V q := by
  have h1 := integral_withDensity_ofReal_eq (volume : Measure (Fin d → ℝ))
    (w := fun q ↦ (positionPartitionFn β V volume)⁻¹ * canonicalPositionDensity β V q)
    (measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_const.mul hVm)))
    (fun q ↦ mul_nonneg (inv_nonneg.mpr hZ.le) (canonicalPositionDensity_pos β V q).le) g
  change ∫ q, g q ∂(volume.withDensity fun q ↦ ENNReal.ofReal
      ((positionPartitionFn β V volume)⁻¹ * canonicalPositionDensity β V q)) = _
  rw [h1, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun q ↦ by ring)

/-- Formal $L^2(\nu)$-adjoint $\partial_{q_i}^\star \varphi = -\partial_{q_i}\varphi +
\beta (\partial_{q_i} V)\varphi$ on configuration space `Fin d → ℝ`. -/
noncomputable def posGibbsAdjoint {d : ℕ} (β : ℝ) (V : (Fin d → ℝ) → ℝ) (i : Fin d)
    (φ : (Fin d → ℝ) → ℝ) (q : Fin d → ℝ) : ℝ :=
  -coordPartial i φ q + β * coordPartial i V q * φ q

lemma posGibbsAdjoint_def {d : ℕ} (β : ℝ) (V : (Fin d → ℝ) → ℝ) (i : Fin d)
    (φ : (Fin d → ℝ) → ℝ) :
    posGibbsAdjoint β V i φ = fun q ↦ -coordPartial i φ q + β * coordPartial i V q * φ q := rfl

@[simp, grind =] lemma posGibbsAdjoint_apply {d : ℕ} (β : ℝ) (V : (Fin d → ℝ) → ℝ) (i : Fin d)
    (φ : (Fin d → ℝ) → ℝ) (q : Fin d → ℝ) :
    posGibbsAdjoint β V i φ q = -coordPartial i φ q + β * coordPartial i V q * φ q := rfl

/-- Infinitesimal generator $\mathcal{L}_0 \varphi = -\nabla V \cdot \nabla \varphi +
\beta^{-1} \Delta \varphi$ of the overdamped Langevin dynamics. -/
noncomputable def overdampedGenerator {d : ℕ} (β : ℝ) (V : (Fin d → ℝ) → ℝ)
    (φ : (Fin d → ℝ) → ℝ) (q : Fin d → ℝ) : ℝ :=
  -∑ i : Fin d, coordPartial i V q * coordPartial i φ q +
    β⁻¹ * ∑ i : Fin d, coordPartial i (coordPartial i φ) q

lemma overdampedGenerator_def {d : ℕ} (β : ℝ) (V : (Fin d → ℝ) → ℝ) (φ : (Fin d → ℝ) → ℝ) :
    overdampedGenerator β V φ = fun q ↦
      -∑ i : Fin d, coordPartial i V q * coordPartial i φ q +
        β⁻¹ * ∑ i : Fin d, coordPartial i (coordPartial i φ) q := rfl

@[simp, grind =] lemma overdampedGenerator_apply {d : ℕ} (β : ℝ) (V : (Fin d → ℝ) → ℝ)
    (φ : (Fin d → ℝ) → ℝ) (q : Fin d → ℝ) :
    overdampedGenerator β V φ q =
      -∑ i : Fin d, coordPartial i V q * coordPartial i φ q +
        β⁻¹ * ∑ i : Fin d, coordPartial i (coordPartial i φ) q := rfl

/-- Equivalence between `overdampedGenerator` and `ProbabilityTheory.multivariateDiffusionGenerator`
with drift $-\nabla V$ and isotropic covariance $2\beta^{-1} I_d$. -/
theorem overdampedGenerator_eq_multivariateDiffusionGenerator {d : ℕ} (β : ℝ)
    (V : (Fin d → ℝ) → ℝ) (φ : (Fin d → ℝ) → ℝ) (q : Fin d → ℝ) :
    overdampedGenerator β V φ q =
      multivariateDiffusionGenerator (fun y i ↦ -coordPartial i V y)
        (fun _ ↦ (2 * β⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ)) φ q := by
  rw [overdampedGenerator_apply, multivariateDiffusionGenerator_apply]
  have h1 : (∑ i : Fin d, -coordPartial i V q * coordPartial i φ q) =
      -∑ i : Fin d, coordPartial i V q * coordPartial i φ q := by
    simp [Finset.sum_neg_distrib]
  have h2 : (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
      ((2 * β⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ)) i j * coordPartial i (coordPartial j φ) q =
      β⁻¹ * ∑ i : Fin d, coordPartial i (coordPartial i φ) q := by
    have hdiag (i : Fin d) : ∑ j : Fin d,
        ((2 * β⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ)) i j * coordPartial i (coordPartial j φ) q =
        (2 * β⁻¹) * coordPartial i (coordPartial i φ) q := by
      simp [Matrix.smul_apply, Matrix.one_apply]
    simp_rw [hdiag, ← Finset.mul_sum]; ring
  rw [h1, h2]

/-- Weighted $L^2(\nu)$ factorization $\mathcal{L}_0 \varphi =
-\beta^{-1} \sum_{i=1}^d \partial_{q_i}^\star \partial_{q_i} \varphi$. -/
theorem overdampedGenerator_eq_weighted_adjoint {d : ℕ} {β : ℝ} (hβ : β ≠ 0)
    (V : (Fin d → ℝ) → ℝ) (φ : (Fin d → ℝ) → ℝ) (q : Fin d → ℝ) :
    overdampedGenerator β V φ q =
      -β⁻¹ * ∑ i : Fin d, posGibbsAdjoint β V i (coordPartial i φ) q := by
  rw [overdampedGenerator_apply]
  simp only [posGibbsAdjoint_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have hmul : ∑ i : Fin d, β * coordPartial i V q * coordPartial i φ q =
      β * ∑ i : Fin d, coordPartial i V q * coordPartial i φ q := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hmul]; field_simp; ring

/-- Integration by parts for `coordPartial i` against `posGibbsAdjoint β V i` on
`canonicalPositionMeasure β V volume`. -/
theorem integral_coordPartial_mul_canonicalPositionMeasure {d : ℕ} (β : ℝ) (i : Fin d)
    {V f g : (Fin d → ℝ) → ℝ} (hV : Differentiable ℝ V) (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g)
    (hZ_int : Integrable (canonicalPositionDensity β V) volume)
    (hfg : Integrable (fun q ↦ f q * g q) (canonicalPositionMeasure β V volume))
    (hdfg : Integrable (fun q ↦ coordPartial i f q * g q) (canonicalPositionMeasure β V volume))
    (hfdg : Integrable (fun q ↦ f q * posGibbsAdjoint β V i g q)
      (canonicalPositionMeasure β V volume)) :
    ∫ q, coordPartial i f q * g q ∂(canonicalPositionMeasure β V volume) =
      ∫ q, f q * posGibbsAdjoint β V i g q ∂(canonicalPositionMeasure β V volume) := by
  have hZpos : 0 < positionPartitionFn β V volume :=
    positionPartitionFn_pos β (volume_ne_zero_fin d) hZ_int
  have hVm : Measurable V := hV.continuous.measurable
  rw [integral_canonicalPositionMeasure_eq β hVm hZpos,
    integral_canonicalPositionMeasure_eq β hVm hZpos]
  congr 1
  let G : (Fin d → ℝ) → ℝ := fun q ↦ g q * canonicalPositionDensity β V q
  have hcd_diff : Differentiable ℝ (canonicalPositionDensity β V) := fun q ↦
    ((hV q).const_mul (-β)).exp
  have hG_diff : Differentiable ℝ G := hg.mul hcd_diff
  have hFG_vol : Integrable (fun q ↦ f q * G q) volume := by
    have h1 := ((integrable_canonicalPositionMeasure_iff β hVm hZpos _).mp hfg).const_mul
      (positionPartitionFn β V volume)
    refine h1.congr (.of_forall fun q ↦ ?_)
    dsimp only [G]; field_simp [hZpos.ne']
  have hdFG_vol : Integrable (fun q ↦ coordPartial i f q * G q) volume := by
    have h1 := ((integrable_canonicalPositionMeasure_iff β hVm hZpos _).mp hdfg).const_mul
      (positionPartitionFn β V volume)
    refine h1.congr (.of_forall fun q ↦ ?_)
    dsimp only [G]; field_simp [hZpos.ne']
  have hdG_eq (q : Fin d → ℝ) :
      coordPartial i G q = -posGibbsAdjoint β V i g q * canonicalPositionDensity β V q := by
    dsimp only [G]
    rw [coordPartial_mul i (hg q) (hcd_diff q), coordPartial_canonicalPositionDensity β hV i q,
      posGibbsAdjoint_apply]
    ring
  have hFdG_vol : Integrable (fun q ↦ f q * coordPartial i G q) volume := by
    have h1 := ((integrable_canonicalPositionMeasure_iff β hVm hZpos _).mp hfdg).const_mul
      (-positionPartitionFn β V volume)
    refine h1.congr (.of_forall fun q ↦ ?_)
    dsimp only; rw [hdG_eq q]; field_simp [hZpos.ne']
  have hibp := integral_coordPartial_mul_eq_neg i hf hG_diff hFG_vol hdFG_vol hFdG_vol
  have heq1 : (fun q ↦ coordPartial i f q * g q * canonicalPositionDensity β V q) =
      fun q ↦ coordPartial i f q * G q := funext fun q ↦ by dsimp only [G]; ring
  have heq2 : (fun q ↦ f q * posGibbsAdjoint β V i g q * canonicalPositionDensity β V q) =
      fun q ↦ -(f q * coordPartial i G q) := funext fun q ↦ by rw [hdG_eq q]; ring
  rw [heq1, heq2, integral_neg, hibp]

/-- Symmetric Dirichlet-form identity on $L^2(\nu)$:
$\int (\mathcal{L}_0 f) g\,\mathrm{d}\nu =
-\beta^{-1}\sum_{i=1}^d \int (\partial_i f)(\partial_i g)\,\mathrm{d}\nu$. -/
theorem integral_overdampedGenerator_mul_eq {d : ℕ} {β : ℝ} (hβ : β ≠ 0)
    {V f g : (Fin d → ℝ) → ℝ} (hV : Differentiable ℝ V) (hf : ContDiff ℝ 2 f)
    (hg : Differentiable ℝ g) (hZ_int : Integrable (canonicalPositionDensity β V) volume)
    (hdf_g : ∀ i : Fin d, Integrable (fun q ↦ coordPartial i f q * g q)
      (canonicalPositionMeasure β V volume))
    (hdf_dg : ∀ i : Fin d, Integrable (fun q ↦ coordPartial i f q * coordPartial i g q)
      (canonicalPositionMeasure β V volume))
    (hpos_int : ∀ i : Fin d, Integrable (fun q ↦ posGibbsAdjoint β V i (coordPartial i f) q * g q)
      (canonicalPositionMeasure β V volume)) :
    ∫ q, overdampedGenerator β V f q * g q ∂(canonicalPositionMeasure β V volume) =
      -β⁻¹ * ∑ i : Fin d,
        ∫ q, coordPartial i f q * coordPartial i g q ∂(canonicalPositionMeasure β V volume) := by
  have hprod_eq : (fun q ↦ overdampedGenerator β V f q * g q) =
      fun q ↦ ∑ i : Fin d, (-β⁻¹) * (posGibbsAdjoint β V i (coordPartial i f) q * g q) := by
    ext q
    rw [overdampedGenerator_eq_weighted_adjoint hβ, mul_assoc, Finset.sum_mul, Finset.mul_sum]
  rw [hprod_eq, integral_finsetSum Finset.univ fun i _ ↦ (hpos_int i).const_mul _]
  simp_rw [integral_const_mul, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hibp := integral_coordPartial_mul_canonicalPositionMeasure β i hV hg
    (differentiable_coordPartial_of_contDiff i hf) hZ_int
    ((hdf_g i).congr (.of_forall fun q ↦ mul_comm _ _))
    ((hdf_dg i).congr (.of_forall fun q ↦ mul_comm _ _))
    ((hpos_int i).congr (.of_forall fun q ↦ mul_comm _ _))
  rw [show (fun q ↦ posGibbsAdjoint β V i (coordPartial i f) q * g q) =
      fun q ↦ g q * posGibbsAdjoint β V i (coordPartial i f) q from
      funext fun q ↦ mul_comm _ _, ← hibp]
  exact integral_congr_ae (.of_forall fun q ↦ mul_comm _ _)

/-- Symmetry (self-adjointness) of `overdampedGenerator` on $L^2(\nu)$:
$\int (\mathcal{L}_0 f) g\,\mathrm{d}\nu = \int f (\mathcal{L}_0 g)\,\mathrm{d}\nu$. -/
theorem integral_overdampedGenerator_mul_symm {d : ℕ} {β : ℝ} (hβ : β ≠ 0)
    {V f g : (Fin d → ℝ) → ℝ} (hV : Differentiable ℝ V) (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (hZ_int : Integrable (canonicalPositionDensity β V) volume)
    (hdf_g : ∀ i : Fin d, Integrable (fun q ↦ coordPartial i f q * g q)
      (canonicalPositionMeasure β V volume))
    (hf_dg : ∀ i : Fin d, Integrable (fun q ↦ coordPartial i g q * f q)
      (canonicalPositionMeasure β V volume))
    (hdf_dg : ∀ i : Fin d, Integrable (fun q ↦ coordPartial i f q * coordPartial i g q)
      (canonicalPositionMeasure β V volume))
    (hpos_f : ∀ i : Fin d, Integrable (fun q ↦ posGibbsAdjoint β V i (coordPartial i f) q * g q)
      (canonicalPositionMeasure β V volume))
    (hpos_g : ∀ i : Fin d, Integrable (fun q ↦ posGibbsAdjoint β V i (coordPartial i g) q * f q)
      (canonicalPositionMeasure β V volume)) :
    ∫ q, overdampedGenerator β V f q * g q ∂(canonicalPositionMeasure β V volume) =
      ∫ q, f q * overdampedGenerator β V g q ∂(canonicalPositionMeasure β V volume) := by
  have h1 := integral_overdampedGenerator_mul_eq hβ hV hf (hg.differentiable (by norm_num))
    hZ_int hdf_g hdf_dg hpos_f
  have h2 := integral_overdampedGenerator_mul_eq hβ hV hg (hf.differentiable (by norm_num))
    hZ_int hf_dg (fun i ↦ (hdf_dg i).congr (.of_forall fun q ↦ mul_comm _ _)) hpos_g
  rw [h1, show (fun q ↦ f q * overdampedGenerator β V g q) =
      fun q ↦ overdampedGenerator β V g q * f q from funext fun q ↦ mul_comm _ _, h2]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (.of_forall fun q ↦ mul_comm _ _)

/-- Dissipativity of `overdampedGenerator` on $L^2(\nu)$ for $\beta > 0$:
$\int f (\mathcal{L}_0 f)\,\mathrm{d}\nu \le 0$. -/
theorem integral_overdampedGenerator_mul_self_nonpos {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {V f : (Fin d → ℝ) → ℝ} (hV : Differentiable ℝ V) (hf : ContDiff ℝ 2 f)
    (hZ_int : Integrable (canonicalPositionDensity β V) volume)
    (hdf_f : ∀ i : Fin d, Integrable (fun q ↦ coordPartial i f q * f q)
      (canonicalPositionMeasure β V volume))
    (hdf_df : ∀ i : Fin d, Integrable (fun q ↦ coordPartial i f q * coordPartial i f q)
      (canonicalPositionMeasure β V volume))
    (hpos_f : ∀ i : Fin d, Integrable (fun q ↦ posGibbsAdjoint β V i (coordPartial i f) q * f q)
      (canonicalPositionMeasure β V volume)) :
    ∫ q, f q * overdampedGenerator β V f q ∂(canonicalPositionMeasure β V volume) ≤ 0 := by
  rw [show (fun q ↦ f q * overdampedGenerator β V f q) =
      fun q ↦ overdampedGenerator β V f q * f q from funext fun q ↦ mul_comm _ _,
    integral_overdampedGenerator_mul_eq hβ.ne' hV hf (hf.differentiable (by norm_num))
      hZ_int hdf_f hdf_df hpos_f]
  refine mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_nonneg.mpr hβ.le)) ?_
  exact Finset.sum_nonneg fun i _ ↦ integral_nonneg fun q ↦ mul_self_nonneg _

/-- Invariance of `canonicalPositionMeasure β V volume` under `overdampedGenerator β V`:
$\int \mathcal{L}_0 \varphi\,\mathrm{d}\nu = 0$. -/
theorem integral_overdampedGenerator_eq_zero {d : ℕ} {β : ℝ} (hβ : β ≠ 0)
    {V φ : (Fin d → ℝ) → ℝ} (hV : Differentiable ℝ V) (hφ : ContDiff ℝ 2 φ)
    (hZ_int : Integrable (canonicalPositionDensity β V) volume)
    (hdφ : ∀ i : Fin d, Integrable (coordPartial i φ) (canonicalPositionMeasure β V volume))
    (hpos : ∀ i : Fin d, Integrable (posGibbsAdjoint β V i (coordPartial i φ))
      (canonicalPositionMeasure β V volume)) :
    ∫ q, overdampedGenerator β V φ q ∂(canonicalPositionMeasure β V volume) = 0 := by
  have h1 := integral_overdampedGenerator_mul_eq hβ hV hφ (differentiable_const (1 : ℝ)) hZ_int
    (fun i ↦ (hdφ i).congr (.of_forall fun q ↦ (mul_one _).symm))
    (fun i ↦ (integrable_zero (Fin d → ℝ) ℝ (canonicalPositionMeasure β V volume)).congr
      (.of_forall fun q ↦ by simp))
    (fun i ↦ (hpos i).congr (.of_forall fun q ↦ (mul_one _).symm))
  simpa only [mul_one, coordPartial_const, mul_zero, integral_zero, Finset.sum_const_zero] using h1

/-- Position coordinate partial derivative $\partial_{q_i}\varphi(q, p)$ on phase space. -/
noncomputable def phasePartialQ {d : ℕ} (i : Fin d)
    (φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ) (q p : Fin d → ℝ) : ℝ :=
  coordPartial i (fun q' ↦ φ (q', p)) q

@[simp, grind =] lemma phasePartialQ_apply {d : ℕ} (i : Fin d)
    (φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ) (q p : Fin d → ℝ) :
    phasePartialQ i φ q p = coordPartial i (fun q' ↦ φ (q', p)) q := rfl

/-- Momentum coordinate partial derivative $\partial_{p_i}\varphi(q, p)$ on phase space. -/
noncomputable def phasePartialP {d : ℕ} (i : Fin d)
    (φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ) (q p : Fin d → ℝ) : ℝ :=
  coordPartial i (fun p' ↦ φ (q, p')) p

@[simp, grind =] lemma phasePartialP_apply {d : ℕ} (i : Fin d)
    (φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ) (q p : Fin d → ℝ) :
    phasePartialP i φ q p = coordPartial i (fun p' ↦ φ (q, p')) p := rfl

/-- Hamiltonian Liouville generator
$\mathcal{L}_{\mathrm{ham}}\varphi(q, p) = p^\top M^{-1}\nabla_q\varphi -
\nabla V^\top \nabla_p\varphi$. -/
noncomputable def hamiltonianGenerator {d : ℕ} (m : Fin d → ℝ) (V : (Fin d → ℝ) → ℝ)
    (φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ) (x : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  ∑ i : Fin d, (x.2 i / m i) * phasePartialQ i φ x.1 x.2 -
    ∑ i : Fin d, coordPartial i V x.1 * phasePartialP i φ x.1 x.2

@[simp, grind =] lemma hamiltonianGenerator_apply {d : ℕ} (m : Fin d → ℝ) (V : (Fin d → ℝ) → ℝ)
    (φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ) (q p : Fin d → ℝ) :
    hamiltonianGenerator m V φ (q, p) =
      ∑ i : Fin d, (p i / m i) * phasePartialQ i φ q p -
        ∑ i : Fin d, coordPartial i V q * phasePartialP i φ q p := rfl

/-- Ornstein–Uhlenbeck momentum generator
$\mathcal{L}_{\mathrm{OU}}\varphi(q, p) = -p^\top M^{-1}\nabla_p\varphi +
\beta^{-1}\Delta_p\varphi$. -/
noncomputable def ouMomentumGenerator {d : ℕ} (β : ℝ) (m : Fin d → ℝ)
    (φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ) (x : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  -∑ i : Fin d, (x.2 i / m i) * phasePartialP i φ x.1 x.2 +
    β⁻¹ * ∑ i : Fin d, phasePartialP i (fun y ↦ phasePartialP i φ y.1 y.2) x.1 x.2

@[simp, grind =] lemma ouMomentumGenerator_apply {d : ℕ} (β : ℝ) (m : Fin d → ℝ)
    (φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ) (q p : Fin d → ℝ) :
    ouMomentumGenerator β m φ (q, p) =
      -∑ i : Fin d, (p i / m i) * phasePartialP i φ q p +
        β⁻¹ * ∑ i : Fin d, phasePartialP i (fun y ↦ phasePartialP i φ y.1 y.2) q p := rfl

/-- Underdamped Langevin infinitesimal generator $\mathcal{L}_0 = \mathcal{L}_{\mathrm{ham}} +
\gamma \mathcal{L}_{\mathrm{OU}}$. -/
noncomputable def underdampedGenerator {d : ℕ} (β γ : ℝ) (m : Fin d → ℝ)
    (V : (Fin d → ℝ) → ℝ) (φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ)
    (x : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  hamiltonianGenerator m V φ x + γ * ouMomentumGenerator β m φ x

@[simp, grind =] lemma underdampedGenerator_apply {d : ℕ} (β γ : ℝ) (m : Fin d → ℝ)
    (V : (Fin d → ℝ) → ℝ) (φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ) (q p : Fin d → ℝ) :
    underdampedGenerator β γ m V φ (q, p) =
      hamiltonianGenerator m V φ (q, p) + γ * ouMomentumGenerator β m φ (q, p) := rfl

/-- Formal $L^2(\mu)$-adjoint $\partial_{q_i}^\star \varphi = -\partial_{q_i}\varphi +
\beta (\partial_{q_i} V)\varphi$ on phase space. -/
noncomputable def phasePosGibbsAdjoint {d : ℕ} (β : ℝ) (V : (Fin d → ℝ) → ℝ) (i : Fin d)
    (φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ) (q p : Fin d → ℝ) : ℝ :=
  -phasePartialQ i φ q p + β * coordPartial i V q * φ (q, p)

@[simp, grind =] lemma phasePosGibbsAdjoint_apply {d : ℕ} (β : ℝ) (V : (Fin d → ℝ) → ℝ)
    (i : Fin d) (φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ) (q p : Fin d → ℝ) :
    phasePosGibbsAdjoint β V i φ q p = -phasePartialQ i φ q p + β * coordPartial i V q * φ (q, p) :=
  rfl

/-- Formal $L^2(\mu)$-adjoint $\partial_{p_i}^\star \varphi = -\partial_{p_i}\varphi +
\beta (M^{-1} p)_i \varphi$ on phase space. -/
noncomputable def phaseMomGibbsAdjoint {d : ℕ} (β : ℝ) (m : Fin d → ℝ) (i : Fin d)
    (φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ) (q p : Fin d → ℝ) : ℝ :=
  -phasePartialP i φ q p + β * (p i / m i) * φ (q, p)

@[simp, grind =] lemma phaseMomGibbsAdjoint_apply {d : ℕ} (β : ℝ) (m : Fin d → ℝ) (i : Fin d)
    (φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ) (q p : Fin d → ℝ) :
    phaseMomGibbsAdjoint β m i φ q p = -phasePartialP i φ q p + β * (p i / m i) * φ (q, p) := rfl

/-- Momentum reversal involution $(q, p) \mapsto (q, -p)$ on phase space. -/
def momentumReversal {d : ℕ} (x : (Fin d → ℝ) × (Fin d → ℝ)) : (Fin d → ℝ) × (Fin d → ℝ) :=
  (x.1, -x.2)

@[simp, grind =] lemma momentumReversal_apply {d : ℕ} (q p : Fin d → ℝ) :
    momentumReversal (q, p) = (q, -p) := rfl

private lemma phasePartialQ_eq_fderiv {d : ℕ} {φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ}
    (hφ : Differentiable ℝ φ) (i : Fin d) (q p : Fin d → ℝ) :
    phasePartialQ i φ q p = fderiv ℝ φ (q, p) (Pi.single i 1, 0) := by
  have hd : DifferentiableAt ℝ (fun q' : Fin d → ℝ ↦ φ (q', p)) q :=
    (hφ (q, p)).comp q ((differentiableAt_id).prodMk (differentiableAt_const p))
  have hc : HasFDerivAt (fun q' : Fin d → ℝ ↦ φ (q', p))
      ((fderiv ℝ φ (q, p)).comp ((ContinuousLinearMap.id ℝ (Fin d → ℝ)).prod 0)) q :=
    (hφ (q, p)).hasFDerivAt.comp q ((hasFDerivAt_id q).prodMk (hasFDerivAt_const p q))
  rw [phasePartialQ_apply, coordPartial_apply, hd.lineDeriv_eq_fderiv, hc.fderiv]
  rfl

private lemma phasePartialP_eq_fderiv {d : ℕ} {φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ}
    (hφ : Differentiable ℝ φ) (i : Fin d) (q p : Fin d → ℝ) :
    phasePartialP i φ q p = fderiv ℝ φ (q, p) (0, Pi.single i 1) := by
  have hd : DifferentiableAt ℝ (fun p' : Fin d → ℝ ↦ φ (q, p')) p :=
    (hφ (q, p)).comp p ((differentiableAt_const q).prodMk differentiableAt_id)
  have hc : HasFDerivAt (fun p' : Fin d → ℝ ↦ φ (q, p'))
      ((fderiv ℝ φ (q, p)).comp ((0 : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)).prod
        (ContinuousLinearMap.id ℝ (Fin d → ℝ)))) p :=
    (hφ (q, p)).hasFDerivAt.comp p ((hasFDerivAt_const q p).prodMk (hasFDerivAt_id p))
  rw [phasePartialP_apply, coordPartial_apply, hd.lineDeriv_eq_fderiv, hc.fderiv]
  rfl

private lemma phasePartialQ_phasePartialP_comm {d : ℕ} {φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (i : Fin d) (q p : Fin d → ℝ) :
    phasePartialP i (fun x ↦ phasePartialQ i φ x.1 x.2) q p =
      phasePartialQ i (fun x ↦ phasePartialP i φ x.1 x.2) q p := by
  have hdf : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have h2 : DifferentiableAt ℝ (fderiv ℝ φ) (q, p) :=
    (hφ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero (q, p)
  have hsym := ((hφ.contDiffAt : ContDiffAt ℝ 2 φ (q, p)).isSymmSndFDerivAt (by simp))
    (Pi.single i 1, 0) (0, Pi.single i 1)
  have hdQ : (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦ phasePartialQ i φ x.1 x.2) =
      fun x ↦ fderiv ℝ φ x (Pi.single i 1, 0) :=
    funext fun ⟨q', p'⟩ ↦ phasePartialQ_eq_fderiv hdf i q' p'
  have hdP : (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦ phasePartialP i φ x.1 x.2) =
      fun x ↦ fderiv ℝ φ x (0, Pi.single i 1) :=
    funext fun ⟨q', p'⟩ ↦ phasePartialP_eq_fderiv hdf i q' p'
  have hQ_diff : Differentiable ℝ (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦
      phasePartialQ i φ x.1 x.2) := by
    rw [hdQ]
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1, (0 : Fin d → ℝ))).differentiable.comp
      ((hφ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero)
  have hP_diff : Differentiable ℝ (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦
      phasePartialP i φ x.1 x.2) := by
    rw [hdP]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : Fin d → ℝ), Pi.single i 1)).differentiable.comp
      ((hφ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero)
  have hcl1 := ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1, (0 : Fin d → ℝ))).hasFDerivAt.comp
    (q, p) h2.hasFDerivAt).fderiv
  have hcl2 := ((ContinuousLinearMap.apply ℝ ℝ ((0 : Fin d → ℝ), Pi.single i 1)).hasFDerivAt.comp
    (q, p) h2.hasFDerivAt).fderiv
  rw [phasePartialP_eq_fderiv hQ_diff, phasePartialQ_eq_fderiv hP_diff, hdQ, hdP]
  change (fderiv ℝ (⇑((ContinuousLinearMap.apply ℝ ℝ) (Pi.single i 1, (0 : Fin d → ℝ))) ∘
      fderiv ℝ φ) (q, p)) (0, Pi.single i 1) =
    (fderiv ℝ (⇑((ContinuousLinearMap.apply ℝ ℝ) ((0 : Fin d → ℝ), Pi.single i 1)) ∘
      fderiv ℝ φ) (q, p)) (Pi.single i 1, 0)
  rw [hcl1, hcl2]
  exact hsym.symm

/-- Weighted $L^2(\mu)$ decomposition of the Hamiltonian generator on $C^2$ observables:
$\mathcal{L}_{\mathrm{ham}}\varphi = \beta^{-1} \sum_{i=1}^d
(\partial_{p_i}^\star \partial_{q_i} - \partial_{q_i}^\star \partial_{p_i})\varphi$. -/
theorem hamiltonianGenerator_eq_weighted_adjoint {d : ℕ} {β : ℝ} (hβ : β ≠ 0)
    (m : Fin d → ℝ) (V : (Fin d → ℝ) → ℝ) {φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (q p : Fin d → ℝ) :
    hamiltonianGenerator m V φ (q, p) =
      β⁻¹ * ∑ i : Fin d,
        (phaseMomGibbsAdjoint β m i (fun x ↦ phasePartialQ i φ x.1 x.2) q p -
          phasePosGibbsAdjoint β V i (fun x ↦ phasePartialP i φ x.1 x.2) q p) := by
  rw [hamiltonianGenerator_apply]
  have hterm (i : Fin d) :
      phaseMomGibbsAdjoint β m i (fun x ↦ phasePartialQ i φ x.1 x.2) q p -
          phasePosGibbsAdjoint β V i (fun x ↦ phasePartialP i φ x.1 x.2) q p =
        β * ((p i / m i) * phasePartialQ i φ q p - coordPartial i V q * phasePartialP i φ q p) := by
    rw [phaseMomGibbsAdjoint_apply, phasePosGibbsAdjoint_apply,
      phasePartialQ_phasePartialP_comm hφ i q p]
    ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
  field_simp

/-- Corrected weighted $L^2(\mu)$ factorization of $\mathcal{L}_{\mathrm{OU}}$:
$\mathcal{L}_{\mathrm{OU}}\varphi =
-\beta^{-1} \sum_{i=1}^d \partial_{p_i}^\star \partial_{p_i}\varphi$. -/
theorem ouMomentumGenerator_eq_neg_weighted_adjoint {d : ℕ} {β : ℝ} (hβ : β ≠ 0)
    (m : Fin d → ℝ) (φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ) (q p : Fin d → ℝ) :
    ouMomentumGenerator β m φ (q, p) =
      -β⁻¹ * ∑ i : Fin d, phaseMomGibbsAdjoint β m i (fun x ↦ phasePartialP i φ x.1 x.2) q p := by
  rw [ouMomentumGenerator_apply]
  simp only [phaseMomGibbsAdjoint_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have hmul : ∑ i : Fin d, β * (p i / m i) * phasePartialP i φ q p =
      β * ∑ i : Fin d, (p i / m i) * phasePartialP i φ q p := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hmul]; field_simp; ring

/-- Explicit counterexample showing that the unsigned formula
$\beta^{-1}\sum_{i=1}^d \partial_{p_i}^\star \partial_{p_i}\varphi$ equals $+p_0/m_0$ rather than
$\mathcal{L}_{\mathrm{OU}}\varphi = -p_0/m_0$ on $\varphi(q, p) = p_0$. -/
theorem ouMomentumGenerator_literal_eq_eight_counterexample :
    let φ : (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℝ := fun x ↦ x.2 0
    let m : Fin 1 → ℝ := fun _ ↦ 1
    let x : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (0, fun _ ↦ 1)
    ouMomentumGenerator (1 : ℝ) m φ x = -1 ∧
      (1 : ℝ)⁻¹ * ∑ i : Fin 1, phaseMomGibbsAdjoint 1 m i
        (fun y ↦ phasePartialP i φ y.1 y.2) x.1 x.2 = 1 := by
  dsimp only
  have hP1 : ∀ q' p' : Fin 1 → ℝ, phasePartialP (0 : Fin 1) (fun x ↦ x.2 0) q' p' = 1 :=
    fun q' p' ↦ by rw [phasePartialP_apply, coordPartial_eval]; simp
  have hPP0 : phasePartialP (0 : Fin 1)
      (fun y ↦ phasePartialP (0 : Fin 1) (fun x ↦ x.2 0) y.1 y.2) 0 (fun _ ↦ 1) = 0 := by
    rw [phasePartialP_apply, show (fun p' ↦ phasePartialP 0 (fun x ↦ x.2 0) 0 p') =
      fun _ ↦ (1 : ℝ) from funext fun p' ↦ hP1 0 p', coordPartial_const]
  refine ⟨?_, ?_⟩
  · rw [ouMomentumGenerator_apply]; simp
  · rw [Fin.sum_univ_one]; simp [phaseMomGibbsAdjoint_apply]

/-- Momentum-reversal conjugation identity $R \mathcal{L}_{\mathrm{ham}} (R \varphi) =
-\mathcal{L}_{\mathrm{ham}}\varphi$. -/
theorem hamiltonianGenerator_momentumReversal {d : ℕ} (m : Fin d → ℝ) (V : (Fin d → ℝ) → ℝ)
    (φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ) (q p : Fin d → ℝ) :
    hamiltonianGenerator m V (fun y ↦ φ (momentumReversal y)) (momentumReversal (q, p)) =
      -hamiltonianGenerator m V φ (q, p) := by
  rw [momentumReversal_apply, hamiltonianGenerator_apply, hamiltonianGenerator_apply]
  have hQ (i : Fin d) :
      phasePartialQ i (fun y ↦ φ (momentumReversal y)) q (-p) = phasePartialQ i φ q p := by
    simp only [phasePartialQ_apply, coordPartial_eq_deriv_update, momentumReversal_apply, neg_neg]
  have hP (i : Fin d) :
      phasePartialP i (fun y ↦ φ (momentumReversal y)) q (-p) = -phasePartialP i φ q p := by
    simp only [phasePartialP_apply, coordPartial_eq_deriv_update, momentumReversal_apply]
    have hfun : (fun t : ℝ ↦ φ (q, -(Function.update (-p) i t))) =
        fun t : ℝ ↦ φ (q, Function.update p i (-t)) := by
      ext t; congr 2; ext j; by_cases hj : j = i <;> simp [hj]
    rw [hfun]
    exact deriv_comp_neg (fun u ↦ φ (q, Function.update p i u)) ((-p) i) |>.trans (by simp)
  simp only [Pi.neg_apply, neg_div, hQ, hP, neg_mul, mul_neg, Finset.sum_neg_distrib]
  ring

/-- `canonicalPhaseMeasure β m V volume` is preserved by `momentumReversal`. -/
theorem measurePreserving_momentumReversal_canonicalPhaseMeasure {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {m : Fin d → ℝ} (hm : ∀ i, 0 < m i) {V : (Fin d → ℝ) → ℝ}
    (hZ_int : Integrable (canonicalPositionDensity β V) volume) :
    MeasurePreserving momentumReversal (canonicalPhaseMeasure β m V volume)
      (canonicalPhaseMeasure β m V volume) := by
  have hmeas : Measurable (momentumReversal (d := d)) := measurable_fst.prodMk measurable_snd.neg
  refine ⟨hmeas, ?_⟩
  have hneg_mom : (momentumGaussianMeasure β m).map Neg.neg = momentumGaussianMeasure β m := by
    let w : (Fin d → ℝ) → ℝ := fun p ↦
      (∏ i : Fin d, (Real.sqrt (2 * Real.pi * (m i / β)))⁻¹) * Real.exp (-β * kineticEnergy m p)
    have hwd : momentumGaussianMeasure β m = volume.withDensity fun p ↦ ENNReal.ofReal (w p) :=
      momentumGaussianMeasure_eq_withDensity hβ hm
    have hw_neg (p : Fin d → ℝ) : ENNReal.ofReal (w (-p)) = ENNReal.ofReal (w p) := by
      simp [w, kineticEnergy_apply]
    rw [hwd]
    ext s hs
    rw [Measure.map_apply measurable_neg hs, withDensity_apply _ (measurable_neg hs),
      withDensity_apply _ hs, ← lintegral_indicator (measurable_neg hs),
      ← lintegral_indicator hs]
    have hcomp : (fun p : Fin d → ℝ ↦
        Set.indicator (Neg.neg ⁻¹' s) (fun p ↦ ENNReal.ofReal (w p)) p) =
        fun p ↦ Set.indicator s (fun p ↦ ENNReal.ofReal (w p)) (-p) := by
      ext p; by_cases hp : -p ∈ s <;> simp [hp, hw_neg p]
    rw [hcomp, ← (Measure.measurePreserving_neg volume).lintegral_comp_emb
      (MeasurableEquiv.neg _).measurableEmbedding]
    exact lintegral_congr fun a ↦ by simp [neg_neg]
  rw [← prod_canonicalPosition_momentumGaussian_eq_canonicalPhase hβ hm
    (volume_ne_zero_fin d) hZ_int]
  have hmap_prod : ((canonicalPositionMeasure β V volume).prod (momentumGaussianMeasure β m)).map
      momentumReversal =
      ((canonicalPositionMeasure β V volume).map id).prod
        ((momentumGaussianMeasure β m).map Neg.neg) := by
    have : (momentumReversal : (Fin d → ℝ) × (Fin d → ℝ) → _) = Prod.map id Neg.neg := rfl
    rw [this, Measure.map_prod_map _ _ measurable_id measurable_neg]
  rw [hmap_prod, Measure.map_id, hneg_mom]

private lemma coordPartial_momentumGaussianDensity {d : ℕ} (β : ℝ) (m : Fin d → ℝ)
    (i : Fin d) (p : Fin d → ℝ) :
    coordPartial i (fun p' ↦ Real.exp (-β * kineticEnergy m p')) p =
      -(β * (p i / m i)) * Real.exp (-β * kineticEnergy m p) := by
  have hkin : HasDerivAt (fun t : ℝ ↦ kineticEnergy m (Function.update p i t))
      (p i / m i) (p i) := by
    have heq : (fun t : ℝ ↦ kineticEnergy m (Function.update p i t)) =
        fun t ↦ (1 / 2 : ℝ) * (t ^ 2 / m i) +
          (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase i, (p j) ^ 2 / m j := by
      ext t
      rw [kineticEnergy_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [Function.update_self]
      have hs : ∑ j ∈ Finset.univ.erase i, (Function.update p i t j) ^ 2 / m j =
          ∑ j ∈ Finset.univ.erase i, (p j) ^ 2 / m j :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hs]; ring
    rw [heq]
    have hd := (((hasDerivAt_pow 2 (p i)).div_const (m i)).const_mul (1 / 2 : ℝ)).add_const
      ((1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase i, (p j) ^ 2 / m j)
    exact hd.congr_deriv (by simp; ring)
  rw [coordPartial_eq_deriv_update]
  have hexp := (hkin.const_mul (-β)).exp
  rw [Function.update_eq_self] at hexp
  rw [hexp.deriv]; ring

private lemma integral_coordPartial_mul_momentumGaussianMeasure {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {m : Fin d → ℝ} (hm : ∀ i, 0 < m i) (i : Fin d) {f g : (Fin d → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hfg : Integrable (fun p ↦ f p * g p) (momentumGaussianMeasure β m))
    (hdfg : Integrable (fun p ↦ coordPartial i f p * g p) (momentumGaussianMeasure β m))
    (hfdg : Integrable (fun p ↦ f p * (-coordPartial i g p + β * (p i / m i) * g p))
      (momentumGaussianMeasure β m)) :
    ∫ p, coordPartial i f p * g p ∂(momentumGaussianMeasure β m) =
      ∫ p, f p * (-coordPartial i g p + β * (p i / m i) * g p) ∂(momentumGaussianMeasure β m) := by
  let Cmom : ℝ := ∏ j : Fin d, (Real.sqrt (2 * Real.pi * (m j / β)))⁻¹
  have hCmom_pos : 0 < Cmom := Finset.prod_pos fun j _ ↦
    inv_pos.mpr (Real.sqrt_pos.mpr (by have := hm j; positivity))
  let w : (Fin d → ℝ) → ℝ := fun p ↦ Cmom * Real.exp (-β * kineticEnergy m p)
  have hw_meas : Measurable w :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (contDiff_kineticEnergy m).continuous))).measurable
  have hw_nn : ∀ p, 0 ≤ w p := fun p ↦ mul_nonneg hCmom_pos.le (Real.exp_pos _).le
  have hwd : momentumGaussianMeasure β m = volume.withDensity fun p ↦ ENNReal.ofReal (w p) :=
    momentumGaussianMeasure_eq_withDensity hβ hm
  have hiff (h : (Fin d → ℝ) → ℝ) :
      Integrable h (momentumGaussianMeasure β m) ↔ Integrable (fun p ↦ h p * w p) volume := by
    rw [hwd]; exact integrable_withDensity_ofReal_iff volume hw_meas hw_nn h
  have hint (h : (Fin d → ℝ) → ℝ) :
      ∫ p, h p ∂(momentumGaussianMeasure β m) = ∫ p, h p * w p := by
    rw [hwd]; exact integral_withDensity_ofReal_eq volume hw_meas hw_nn h
  rw [hint, hint]
  let G : (Fin d → ℝ) → ℝ := fun p ↦ g p * w p
  have hw_diff : Differentiable ℝ w := fun p ↦
    ((contDiff_kineticEnergy m).differentiable (by simp) p |>.const_mul (-β)).exp.const_mul Cmom
  have hG_diff : Differentiable ℝ G := hg.mul hw_diff
  have hdG_eq (p : Fin d → ℝ) :
      coordPartial i G p = -(-coordPartial i g p + β * (p i / m i) * g p) * w p := by
    dsimp only [G, w]
    have hcp : coordPartial i (fun p' ↦ Cmom * Real.exp (-β * kineticEnergy m p')) p =
        Cmom * coordPartial i (fun p' ↦ Real.exp (-β * kineticEnergy m p')) p := by
      rw [coordPartial_eq_deriv_update, coordPartial_eq_deriv_update]
      exact deriv_const_mul_field Cmom
    rw [coordPartial_mul i (hg p) (hw_diff p), hcp, coordPartial_momentumGaussianDensity β m i p]
    ring
  have hibp := integral_coordPartial_mul_eq_neg i hf hG_diff
    ((hiff _).mp hfg |>.congr (.of_forall fun p ↦ by dsimp only [G]; ring))
    ((hiff _).mp hdfg |>.congr (.of_forall fun p ↦ by dsimp only [G]; ring))
    (((hiff _).mp hfdg).neg.congr (.of_forall fun p ↦ by
      simp only [Pi.neg_apply]; rw [hdG_eq p]; ring))
  have heq2 : (fun p ↦ f p * (-coordPartial i g p + β * (p i / m i) * g p) * w p) =
      fun p ↦ -(f p * coordPartial i G p) := funext fun p ↦ by rw [hdG_eq p]; ring
  rw [show (fun p ↦ coordPartial i f p * g p * w p) = fun p ↦ coordPartial i f p * G p from
      funext fun p ↦ by dsimp only [G]; ring,
    heq2, integral_neg, hibp]

/-- Integration by parts in `q` on `canonicalPhaseMeasure β m V volume`. -/
theorem integral_phasePartialQ_mul_canonicalPhaseMeasure {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {m : Fin d → ℝ} (hm : ∀ i, 0 < m i) {V : (Fin d → ℝ) → ℝ} (hV : Differentiable ℝ V)
    (hZ_int : Integrable (canonicalPositionDensity β V) volume)
    (i : Fin d) {f g : (Fin d → ℝ) × (Fin d → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hfg : Integrable (fun x ↦ f x * g x) (canonicalPhaseMeasure β m V volume))
    (hdfg : Integrable (fun x ↦ phasePartialQ i f x.1 x.2 * g x)
      (canonicalPhaseMeasure β m V volume))
    (hfdg : Integrable (fun x ↦ f x * phasePosGibbsAdjoint β V i g x.1 x.2)
      (canonicalPhaseMeasure β m V volume)) :
    ∫ x, phasePartialQ i f x.1 x.2 * g x ∂(canonicalPhaseMeasure β m V volume) =
      ∫ x, f x * phasePosGibbsAdjoint β V i g x.1 x.2 ∂(canonicalPhaseMeasure β m V volume) := by
  have : IsProbabilityMeasure (canonicalPositionMeasure β V volume) :=
    isProbabilityMeasure_canonicalPositionMeasure β (volume_ne_zero_fin d) hZ_int
  rw [← prod_canonicalPosition_momentumGaussian_eq_canonicalPhase hβ hm (volume_ne_zero_fin d)
    hZ_int] at hfg hdfg hfdg ⊢
  rw [integral_prod_symm _ hdfg, integral_prod_symm _ hfdg]
  refine integral_congr_ae ?_
  filter_upwards [hfg.prod_left_ae, hdfg.prod_left_ae, hfdg.prod_left_ae] with p h1 h2 h3
  exact integral_coordPartial_mul_canonicalPositionMeasure β i hV
    (hf.comp (differentiable_id.prodMk (differentiable_const p)))
    (hg.comp (differentiable_id.prodMk (differentiable_const p))) hZ_int h1 h2 h3

/-- Integration by parts in `p` on `canonicalPhaseMeasure β m V volume`. -/
theorem integral_phasePartialP_mul_canonicalPhaseMeasure {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {m : Fin d → ℝ} (hm : ∀ i, 0 < m i) {V : (Fin d → ℝ) → ℝ}
    (hZ_int : Integrable (canonicalPositionDensity β V) volume)
    (i : Fin d) {f g : (Fin d → ℝ) × (Fin d → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hfg : Integrable (fun x ↦ f x * g x) (canonicalPhaseMeasure β m V volume))
    (hdfg : Integrable (fun x ↦ phasePartialP i f x.1 x.2 * g x)
      (canonicalPhaseMeasure β m V volume))
    (hfdg : Integrable (fun x ↦ f x * phaseMomGibbsAdjoint β m i g x.1 x.2)
      (canonicalPhaseMeasure β m V volume)) :
    ∫ x, phasePartialP i f x.1 x.2 * g x ∂(canonicalPhaseMeasure β m V volume) =
      ∫ x, f x * phaseMomGibbsAdjoint β m i g x.1 x.2 ∂(canonicalPhaseMeasure β m V volume) := by
  have : IsProbabilityMeasure (canonicalPositionMeasure β V volume) :=
    isProbabilityMeasure_canonicalPositionMeasure β (volume_ne_zero_fin d) hZ_int
  rw [← prod_canonicalPosition_momentumGaussian_eq_canonicalPhase hβ hm (volume_ne_zero_fin d)
    hZ_int] at hfg hdfg hfdg ⊢
  rw [integral_prod _ hdfg, integral_prod _ hfdg]
  refine integral_congr_ae ?_
  filter_upwards [hfg.prod_right_ae, hdfg.prod_right_ae, hfdg.prod_right_ae] with q h1 h2 h3
  exact integral_coordPartial_mul_momentumGaussianMeasure hβ hm i
    (hf.comp ((differentiable_const q).prodMk differentiable_id))
    (hg.comp ((differentiable_const q).prodMk differentiable_id)) h1 h2 h3

/-- Antisymmetry of `hamiltonianGenerator m V` on $L^2(\mu)$:
$\int (\mathcal{L}_{\mathrm{ham}} f) g\,\mathrm{d}\mu =
-\int f (\mathcal{L}_{\mathrm{ham}} g)\,\mathrm{d}\mu$. -/
theorem integral_hamiltonianGenerator_mul_eq_neg {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {m : Fin d → ℝ} (hm : ∀ i, 0 < m i) {V : (Fin d → ℝ) → ℝ} (hV : Differentiable ℝ V)
    (hZ_int : Integrable (canonicalPositionDensity β V) volume)
    {f g : (Fin d → ℝ) × (Fin d → ℝ) → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (h_p_fg : ∀ i : Fin d, Integrable (fun x ↦ (x.2 i / m i) * (f x * g x))
      (canonicalPhaseMeasure β m V volume))
    (h_dV_fg : ∀ i : Fin d, Integrable (fun x ↦ coordPartial i V x.1 * (f x * g x))
      (canonicalPhaseMeasure β m V volume))
    (h_pdV_fg : ∀ i : Fin d, Integrable
      (fun x ↦ (x.2 i / m i) * coordPartial i V x.1 * (f x * g x))
      (canonicalPhaseMeasure β m V volume))
    (h_pQ_f : ∀ i : Fin d, Integrable (fun x ↦ (x.2 i / m i) * phasePartialQ i f x.1 x.2 * g x)
      (canonicalPhaseMeasure β m V volume))
    (h_pP_f : ∀ i : Fin d, Integrable (fun x ↦ coordPartial i V x.1 * phasePartialP i f x.1 x.2 *
      g x) (canonicalPhaseMeasure β m V volume))
    (h_pQ_g : ∀ i : Fin d, Integrable (fun x ↦ (x.2 i / m i) * f x * phasePartialQ i g x.1 x.2)
      (canonicalPhaseMeasure β m V volume))
    (h_pP_g : ∀ i : Fin d, Integrable (fun x ↦ coordPartial i V x.1 * f x *
      phasePartialP i g x.1 x.2) (canonicalPhaseMeasure β m V volume)) :
    ∫ x, hamiltonianGenerator m V f x * g x ∂(canonicalPhaseMeasure β m V volume) =
      -∫ x, f x * hamiltonianGenerator m V g x ∂(canonicalPhaseMeasure β m V volume) := by
  let μ := canonicalPhaseMeasure β m V volume
  let ν := canonicalPositionMeasure β V volume
  let γm := momentumGaussianMeasure β m
  have : IsProbabilityMeasure ν :=
    isProbabilityMeasure_canonicalPositionMeasure β (volume_ne_zero_fin d) hZ_int
  have hQ_ibp (i : Fin d) :
      ∫ x, (x.2 i / m i) * phasePartialQ i f x.1 x.2 * g x ∂μ =
        -∫ x, (x.2 i / m i) * f x * phasePartialQ i g x.1 x.2 ∂μ +
          β * ∫ x, (x.2 i / m i) * coordPartial i V x.1 * (f x * g x) ∂μ := by
    have h_l : (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦
        (x.2 i / m i) * phasePartialQ i f x.1 x.2 * g x) =
        fun x ↦ phasePartialQ i f x.1 x.2 * ((x.2 i / m i) * g x) := funext fun x ↦ by ring
    have hg_mul : Differentiable ℝ (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦ (x.2 i / m i) * g x) := by
      fun_prop
    have hpos_eq : (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦
        f x * phasePosGibbsAdjoint β V i (fun y ↦ (y.2 i / m i) * g y) x.1 x.2) =
        fun x ↦ -(x.2 i / m i) * f x * phasePartialQ i g x.1 x.2 +
          β * ((x.2 i / m i) * coordPartial i V x.1 * (f x * g x)) := by
      ext ⟨q, p⟩; dsimp only
      simp only [phasePosGibbsAdjoint_apply, phasePartialQ_apply, coordPartial_eq_deriv_update]
      rw [show (fun t : ℝ ↦ (Function.update q i t, p).2 i / m i * g (Function.update q i t, p)) =
          fun t ↦ (p i / m i) * g (Function.update q i t, p) from rfl,
        deriv_const_mul_field (p i / m i)]
      ring
    have hfg_int : Integrable (fun x ↦ f x * ((x.2 i / m i) * g x)) μ :=
      (h_p_fg i).congr (.of_forall fun x ↦ by ring)
    have h1_neg : Integrable (fun x ↦ -(x.2 i / m i) * f x * phasePartialQ i g x.1 x.2) μ :=
      (h_pQ_g i).neg.congr (.of_forall fun x ↦ by dsimp only [Pi.neg_apply]; ring)
    have h2_c : Integrable (fun x ↦ β * ((x.2 i / m i) * coordPartial i V x.1 * (f x * g x))) μ :=
      (h_pdV_fg i).const_mul β
    have hfdg_int : Integrable (fun x ↦
        f x * phasePosGibbsAdjoint β V i (fun y ↦ (y.2 i / m i) * g y) x.1 x.2) μ := by
      rw [hpos_eq]; exact h1_neg.add h2_c
    rw [h_l, integral_phasePartialQ_mul_canonicalPhaseMeasure hβ hm hV hZ_int i hf hg_mul
      hfg_int (h_l ▸ h_pQ_f i) hfdg_int, hpos_eq, integral_add h1_neg h2_c, integral_const_mul]
    congr 1
    rw [← integral_neg]
    exact integral_congr_ae (.of_forall fun x ↦ by ring)
  have hP_ibp (i : Fin d) :
      ∫ x, coordPartial i V x.1 * phasePartialP i f x.1 x.2 * g x ∂μ =
        -∫ x, coordPartial i V x.1 * f x * phasePartialP i g x.1 x.2 ∂μ +
          β * ∫ x, (x.2 i / m i) * coordPartial i V x.1 * (f x * g x) ∂μ := by
    have hμ_prod : μ = ν.prod γm :=
      (prod_canonicalPosition_momentumGaussian_eq_canonicalPhase hβ hm
        (volume_ne_zero_fin d) hZ_int).symm
    have h1 : Integrable (fun x ↦ coordPartial i V x.1 * phasePartialP i f x.1 x.2 * g x)
        (ν.prod γm) := hμ_prod ▸ h_pP_f i
    have h2 : Integrable (fun x ↦ -(coordPartial i V x.1 * f x * phasePartialP i g x.1 x.2) +
        β * ((x.2 i / m i) * coordPartial i V x.1 * (f x * g x))) (ν.prod γm) :=
      hμ_prod ▸ ((h_pP_g i).neg.add ((h_pdV_fg i).const_mul β))
    have h3 : Integrable (fun x ↦ coordPartial i V x.1 * (f x * g x)) (ν.prod γm) :=
      hμ_prod ▸ h_dV_fg i
    have h4 : Integrable (fun x ↦ coordPartial i V x.1 * f x * phasePartialP i g x.1 x.2)
        (ν.prod γm) := hμ_prod ▸ h_pP_g i
    have h5 : Integrable (fun x ↦ (x.2 i / m i) * coordPartial i V x.1 * (f x * g x))
        (ν.prod γm) := hμ_prod ▸ h_pdV_fg i
    have hpt : ∫ x, coordPartial i V x.1 * phasePartialP i f x.1 x.2 * g x ∂(ν.prod γm) =
        ∫ x, -(coordPartial i V x.1 * f x * phasePartialP i g x.1 x.2) +
          β * ((x.2 i / m i) * coordPartial i V x.1 * (f x * g x)) ∂(ν.prod γm) := by
      rw [integral_prod _ h1, integral_prod _ h2]
      refine integral_congr_ae ?_
      filter_upwards [h1.prod_right_ae, h3.prod_right_ae, h4.prod_right_ae, h5.prod_right_ae]
        with q hq1 hq3 hq4 hq5
      by_cases hc : coordPartial i V q = 0
      · simp [hc]
      · have h_fg_q : Integrable (fun p ↦ f (q, p) * g (q, p)) γm :=
          (hq3.const_mul (coordPartial i V q)⁻¹).congr (.of_forall fun p ↦ by
            dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul])
        have h_dfg_q : Integrable (fun p ↦ coordPartial i (fun p' ↦ f (q, p')) p * g (q, p)) γm :=
          (hq1.const_mul (coordPartial i V q)⁻¹).congr (.of_forall fun p ↦ by
            dsimp only; rw [← phasePartialP_apply, mul_comm (coordPartial i V q)⁻¹]; field_simp)
        have h_fdg_q : Integrable (fun p ↦ f (q, p) *
            (-coordPartial i (fun p' ↦ g (q, p')) p + β * (p i / m i) * g (q, p))) γm :=
          ((hq4.neg.add (hq5.const_mul β)).const_mul (coordPartial i V q)⁻¹).congr
            (.of_forall fun p ↦ by
              dsimp only [Pi.add_apply, Pi.neg_apply]
              rw [← phasePartialP_apply]; field_simp)
        have hibp := integral_coordPartial_mul_momentumGaussianMeasure hβ hm i
          (hf.comp ((differentiable_const q).prodMk differentiable_id))
          (hg.comp ((differentiable_const q).prodMk differentiable_id))
          h_fg_q h_dfg_q h_fdg_q
        have hLHS : (∫ p, coordPartial i V q * phasePartialP i f q p * g (q, p) ∂γm) =
            coordPartial i V q * ∫ p, coordPartial i (fun p' ↦ f (q, p')) p * g (q, p) ∂γm := by
          rw [← integral_const_mul]
          exact integral_congr_ae (.of_forall fun p ↦ by dsimp only [phasePartialP_apply]; ring)
        have hRHS : (∫ p, -(coordPartial i V q * f (q, p) * phasePartialP i g q p) +
            β * ((p i / m i) * coordPartial i V q * (f (q, p) * g (q, p))) ∂γm) =
            coordPartial i V q * ∫ p, f (q, p) *
              (-coordPartial i (fun p' ↦ g (q, p')) p + β * (p i / m i) * g (q, p)) ∂γm := by
          rw [← integral_const_mul]
          exact integral_congr_ae (.of_forall fun p ↦ by dsimp only [phasePartialP_apply]; ring)
        rw [hLHS, hRHS]
        exact congrArg (coordPartial i V q * ·) hibp
    rw [← hμ_prod] at hpt
    rw [hpt, integral_add
        (f := fun x ↦ -(coordPartial i V x.1 * f x * phasePartialP i g x.1 x.2))
        (g := fun x ↦ β * ((x.2 i / m i) * coordPartial i V x.1 * (f x * g x)))
        (h_pP_g i).neg ((h_pdV_fg i).const_mul β),
      integral_neg, integral_const_mul]
  have hLHS : (fun x ↦ hamiltonianGenerator m V f x * g x) =
      fun x ↦ (∑ i : Fin d, (x.2 i / m i) * phasePartialQ i f x.1 x.2 * g x) -
        ∑ i : Fin d, coordPartial i V x.1 * phasePartialP i f x.1 x.2 * g x := by
    ext ⟨q, p⟩; rw [hamiltonianGenerator_apply, sub_mul, Finset.sum_mul, Finset.sum_mul]
  have hRHS : (fun x ↦ f x * hamiltonianGenerator m V g x) =
      fun x ↦ (∑ i : Fin d, (x.2 i / m i) * f x * phasePartialQ i g x.1 x.2) -
        ∑ i : Fin d, coordPartial i V x.1 * f x * phasePartialP i g x.1 x.2 := by
    ext ⟨q, p⟩; rw [hamiltonianGenerator_apply, mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hLHS, hRHS,
    integral_sub (integrable_finsetSum Finset.univ fun i _ ↦ h_pQ_f i)
      (integrable_finsetSum Finset.univ fun i _ ↦ h_pP_f i),
    integral_sub (integrable_finsetSum Finset.univ fun i _ ↦ h_pQ_g i)
      (integrable_finsetSum Finset.univ fun i _ ↦ h_pP_g i),
    integral_finsetSum Finset.univ fun i _ ↦ h_pQ_f i,
    integral_finsetSum Finset.univ fun i _ ↦ h_pP_f i,
    integral_finsetSum Finset.univ fun i _ ↦ h_pQ_g i,
    integral_finsetSum Finset.univ fun i _ ↦ h_pP_g i]
  dsimp only [μ] at hQ_ibp hP_ibp
  simp_rw [hQ_ibp, hP_ibp, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

/-- Dirichlet-form identity for `ouMomentumGenerator` on $L^2(\mu)$:
$\int (\mathcal{L}_{\mathrm{OU}} f) g\,\mathrm{d}\mu =
-\beta^{-1}\sum_{i=1}^d \int (\partial_{p_i} f)(\partial_{p_i} g)\,\mathrm{d}\mu$. -/
theorem integral_ouMomentumGenerator_mul_eq {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {m : Fin d → ℝ} (hm : ∀ i, 0 < m i) {V : (Fin d → ℝ) → ℝ}
    (hZ_int : Integrable (canonicalPositionDensity β V) volume)
    {f g : (Fin d → ℝ) × (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hg : Differentiable ℝ g)
    (h_dP_f : ∀ i : Fin d, Integrable (fun x ↦ phasePartialP i f x.1 x.2 * g x)
      (canonicalPhaseMeasure β m V volume))
    (h_dP_dP : ∀ i : Fin d, Integrable
      (fun x ↦ phasePartialP i f x.1 x.2 * phasePartialP i g x.1 x.2)
      (canonicalPhaseMeasure β m V volume))
    (hmom_int : ∀ i : Fin d, Integrable
      (fun x ↦ phaseMomGibbsAdjoint β m i (fun y ↦ phasePartialP i f y.1 y.2) x.1 x.2 * g x)
      (canonicalPhaseMeasure β m V volume)) :
    ∫ x, ouMomentumGenerator β m f x * g x ∂(canonicalPhaseMeasure β m V volume) =
      -β⁻¹ * ∑ i : Fin d,
        ∫ x, phasePartialP i f x.1 x.2 * phasePartialP i g x.1 x.2
          ∂(canonicalPhaseMeasure β m V volume) := by
  have hP_diff (i : Fin d) : Differentiable ℝ (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦
      phasePartialP i f x.1 x.2) := by
    have hdf : Differentiable ℝ f := hf.differentiable (by norm_num)
    have hdf2 : Differentiable ℝ (fderiv ℝ f) :=
      (hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
    have hcp : (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦ phasePartialP i f x.1 x.2) =
        fun x ↦ (ContinuousLinearMap.apply ℝ ℝ ((0 : Fin d → ℝ), Pi.single i 1))
          (fderiv ℝ f x) :=
      funext fun ⟨q, p⟩ ↦ phasePartialP_eq_fderiv hdf i q p
    rw [hcp]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : Fin d → ℝ), Pi.single i 1)).differentiable.comp
      hdf2
  have hprod_eq : (fun x ↦ ouMomentumGenerator β m f x * g x) =
      fun x ↦ ∑ i : Fin d, (-β⁻¹) *
        (phaseMomGibbsAdjoint β m i (fun y ↦ phasePartialP i f y.1 y.2) x.1 x.2 * g x) := by
    ext ⟨q, p⟩; rw [ouMomentumGenerator_eq_neg_weighted_adjoint hβ.ne', mul_assoc, Finset.sum_mul,
      Finset.mul_sum]
  rw [hprod_eq, integral_finsetSum Finset.univ fun i _ ↦ (hmom_int i).const_mul _]
  simp_rw [integral_const_mul, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hibp := integral_phasePartialP_mul_canonicalPhaseMeasure hβ hm hZ_int i hg (hP_diff i)
    ((h_dP_f i).congr (.of_forall fun x ↦ mul_comm _ _))
    ((h_dP_dP i).congr (.of_forall fun x ↦ mul_comm _ _))
    ((hmom_int i).congr (.of_forall fun x ↦ mul_comm _ _))
  rw [show (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦
      phaseMomGibbsAdjoint β m i (fun y ↦ phasePartialP i f y.1 y.2) x.1 x.2 * g x) =
      fun x ↦ g x * phaseMomGibbsAdjoint β m i (fun y ↦ phasePartialP i f y.1 y.2) x.1 x.2 from
      funext fun x ↦ mul_comm _ _, ← hibp]
  exact integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)

/-- Invariance of `canonicalPhaseMeasure β m V volume` under `underdampedGenerator β γ m V`:
$\int \mathcal{L}_0 \varphi\,\mathrm{d}\mu = 0$. -/
theorem integral_underdampedGenerator_eq_zero {d : ℕ} {β : ℝ} (hβ : 0 < β) (γ : ℝ)
    {m : Fin d → ℝ} (hm : ∀ i, 0 < m i) {V : (Fin d → ℝ) → ℝ} (hV : Differentiable ℝ V)
    (hZ_int : Integrable (canonicalPositionDensity β V) volume)
    {φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (h_p_φ : ∀ i : Fin d, Integrable (fun x ↦ (x.2 i / m i) * φ x)
      (canonicalPhaseMeasure β m V volume))
    (h_dV_φ : ∀ i : Fin d, Integrable (fun x ↦ coordPartial i V x.1 * φ x)
      (canonicalPhaseMeasure β m V volume))
    (h_pdV_φ : ∀ i : Fin d, Integrable
      (fun x ↦ (x.2 i / m i) * coordPartial i V x.1 * φ x)
      (canonicalPhaseMeasure β m V volume))
    (h_pQ : ∀ i : Fin d, Integrable (fun x ↦ (x.2 i / m i) * phasePartialQ i φ x.1 x.2)
      (canonicalPhaseMeasure β m V volume))
    (h_pP : ∀ i : Fin d, Integrable (fun x ↦ coordPartial i V x.1 * phasePartialP i φ x.1 x.2)
      (canonicalPhaseMeasure β m V volume))
    (h_dP : ∀ i : Fin d, Integrable (fun x ↦ phasePartialP i φ x.1 x.2)
      (canonicalPhaseMeasure β m V volume))
    (h_mom : ∀ i : Fin d, Integrable
      (fun x ↦ phaseMomGibbsAdjoint β m i (fun y ↦ phasePartialP i φ y.1 y.2) x.1 x.2)
      (canonicalPhaseMeasure β m V volume)) :
    ∫ x, underdampedGenerator β γ m V φ x ∂(canonicalPhaseMeasure β m V volume) = 0 := by
  let μ := canonicalPhaseMeasure β m V volume
  have hham_int : Integrable (hamiltonianGenerator m V φ) μ :=
    (integrable_finsetSum Finset.univ fun i _ ↦ h_pQ i).sub
      (integrable_finsetSum Finset.univ fun i _ ↦ h_pP i)
  have hou_int : Integrable (ouMomentumGenerator β m φ) μ := by
    have heq : ouMomentumGenerator β m φ = fun x ↦ -β⁻¹ * ∑ i : Fin d,
        phaseMomGibbsAdjoint β m i (fun y ↦ phasePartialP i φ y.1 y.2) x.1 x.2 :=
      funext fun ⟨q, p⟩ ↦ ouMomentumGenerator_eq_neg_weighted_adjoint hβ.ne' m φ q p
    rw [heq]; exact (integrable_finsetSum Finset.univ fun i _ ↦ h_mom i).const_mul (-β⁻¹)
  have hham0 : ∫ x, hamiltonianGenerator m V φ x ∂μ = 0 := by
    have h1 := integral_hamiltonianGenerator_mul_eq_neg hβ hm hV hZ_int
      (hφ.differentiable (by norm_num)) (differentiable_const (1 : ℝ))
      (fun i ↦ (h_p_φ i).congr (.of_forall fun x ↦ by simp))
      (fun i ↦ (h_dV_φ i).congr (.of_forall fun x ↦ by simp))
      (fun i ↦ (h_pdV_φ i).congr (.of_forall fun x ↦ by simp))
      (fun i ↦ (h_pQ i).congr (.of_forall fun x ↦ by simp))
      (fun i ↦ (h_pP i).congr (.of_forall fun x ↦ by simp))
      (fun i ↦ (integrable_zero _ ℝ μ).congr (.of_forall fun x ↦ by simp))
      (fun i ↦ (integrable_zero _ ℝ μ).congr (.of_forall fun x ↦ by simp))
    have hconst0 : ∀ x : (Fin d → ℝ) × (Fin d → ℝ),
        hamiltonianGenerator m V (fun _ ↦ (1 : ℝ)) x = 0 := fun ⟨q, p⟩ ↦ by
      simp [hamiltonianGenerator_apply]
    simpa [hconst0] using h1
  have hou0 : ∫ x, ouMomentumGenerator β m φ x ∂μ = 0 := by
    have h1 := integral_ouMomentumGenerator_mul_eq hβ hm hZ_int hφ (differentiable_const (1 : ℝ))
      (fun i ↦ (h_dP i).congr (.of_forall fun x ↦ by simp))
      (fun i ↦ (integrable_zero _ ℝ μ).congr (.of_forall fun x ↦ by simp))
      (fun i ↦ (h_mom i).congr (.of_forall fun x ↦ by simp))
    change ∫ x, ouMomentumGenerator β m φ x * (1 : ℝ) ∂μ = _ at h1
    simpa only [mul_one, phasePartialP_apply, coordPartial_const, mul_zero, integral_zero,
      Finset.sum_const_zero] using h1
  change ∫ x, hamiltonianGenerator m V φ x + γ * ouMomentumGenerator β m φ x ∂μ = 0
  rw [integral_add hham_int (hou_int.const_mul γ), integral_const_mul, hham0, hou0, mul_zero,
    add_zero]

end LangevinGenerators

/-! ### Section 2: Numerical Discretizations — Euler–Maruyama and BAOAB (§2.3) -/

section Discretizations

/-- Overdamped Euler–Maruyama one-step update
$q^1 = q^0 - \Delta t\,\nabla V(q^0) + \sqrt{2\Delta t / \beta}\,G^1$. -/
noncomputable def overdampedEulerStep {d : ℕ} (dt β : ℝ) (V : (Fin d → ℝ) → ℝ)
    (g q : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ q i - dt * coordPartial i V q + Real.sqrt (2 * dt / β) * g i

@[simp, grind =] lemma overdampedEulerStep_apply {d : ℕ} (dt β : ℝ) (V : (Fin d → ℝ) → ℝ)
    (g q : Fin d → ℝ) (i : Fin d) :
    overdampedEulerStep dt β V g q i =
      q i - dt * coordPartial i V q + Real.sqrt (2 * dt / β) * g i := rfl

private lemma measurable_coordPartial_of_differentiable {d : ℕ} (i : Fin d)
    {V : (Fin d → ℝ) → ℝ} (hV : Differentiable ℝ V) : Measurable (coordPartial i V) := by
  have hcp : coordPartial i V =
      fun q ↦ (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)) (fderiv ℝ V q) :=
    funext fun q ↦ by rw [coordPartial_apply, (hV q).lineDeriv_eq_fderiv]; rfl
  rw [hcp]
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous.measurable.comp
    (measurable_fderiv ℝ V)

private lemma measurable_overdampedEulerStep_uncurry {d : ℕ} (dt β : ℝ) {V : (Fin d → ℝ) → ℝ}
    (hV : Differentiable ℝ V) :
    Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ overdampedEulerStep dt β V p.2 p.1) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have hq : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ p.1 i) :=
    (measurable_pi_apply i).comp (@measurable_fst (Fin d → ℝ) (Fin d → ℝ) _ _)
  have hg : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ p.2 i) :=
    (measurable_pi_apply i).comp (@measurable_snd (Fin d → ℝ) (Fin d → ℝ) _ _)
  have hdV : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ coordPartial i V p.1) :=
    (measurable_coordPartial_of_differentiable i hV).comp
      (@measurable_fst (Fin d → ℝ) (Fin d → ℝ) _ _)
  exact (hq.sub (measurable_const.mul hdV)).add (measurable_const.mul hg)

/-- Overdamped Euler–Maruyama Markov kernel pushing forward standard Gaussian noise
$\mathcal{N}(0, I_d)$ via `overdampedEulerStep`. -/
noncomputable def overdampedEulerKernel {d : ℕ} (dt β : ℝ) (V : (Fin d → ℝ) → ℝ)
    (hV : Differentiable ℝ V) : Kernel (Fin d → ℝ) (Fin d → ℝ) where
  toFun q := (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map
    (fun g ↦ overdampedEulerStep dt β V g q)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    let γ₀ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
    let F : (Fin d → ℝ) × (Fin d → ℝ) → Fin d → ℝ := fun p ↦ overdampedEulerStep dt β V p.2 p.1
    have hsm : Measurable F := measurable_overdampedEulerStep_uncurry dt β hV
    have hs_eq : (fun q ↦ (γ₀.map fun g ↦ overdampedEulerStep dt β V g q) s) =
        fun q ↦ γ₀ (Prod.mk q ⁻¹' (F ⁻¹' s)) := by
      ext q
      have hgm : Measurable (fun g : Fin d → ℝ ↦ overdampedEulerStep dt β V g q) :=
        hsm.comp (measurable_const.prodMk measurable_id)
      rw [Measure.map_apply hgm hs]; rfl
    rw [hs_eq]; exact measurable_measure_prodMk_left (hs.preimage hsm)

instance instIsMarkovKernelOverdampedEulerKernel {d : ℕ} (dt β : ℝ) {V : (Fin d → ℝ) → ℝ}
    (hV : Differentiable ℝ V) : IsMarkovKernel (overdampedEulerKernel dt β V hV) where
  isProbabilityMeasure q := by
    have hsm : Measurable (fun g : Fin d → ℝ ↦ overdampedEulerStep dt β V g q) :=
      (measurable_overdampedEulerStep_uncurry dt β hV).comp (measurable_const.prodMk measurable_id)
    exact ⟨by rw [overdampedEulerKernel, Kernel.coe_mk, Measure.map_apply hsm .univ,
      Set.preimage_univ, measure_univ]⟩

/-- BAOAB momentum half-kick `B`: $(q, p) \mapsto (q, p - \frac{\Delta t}{2} \nabla V(q))$. -/
noncomputable def baoabB {d : ℕ} (dt : ℝ) (V : (Fin d → ℝ) → ℝ)
    (x : (Fin d → ℝ) × (Fin d → ℝ)) : (Fin d → ℝ) × (Fin d → ℝ) :=
  (x.1, fun i ↦ x.2 i - (dt / 2) * coordPartial i V x.1)

@[simp, grind =] lemma baoabB_apply {d : ℕ} (dt : ℝ) (V : (Fin d → ℝ) → ℝ) (q p : Fin d → ℝ) :
    baoabB dt V (q, p) = (q, fun i ↦ p i - (dt / 2) * coordPartial i V q) := rfl

/-- BAOAB position half-drift `A`: $(q, p) \mapsto (q + \frac{\Delta t}{2} M^{-1} p, p)$. -/
noncomputable def baoabA {d : ℕ} (dt : ℝ) (m : Fin d → ℝ)
    (x : (Fin d → ℝ) × (Fin d → ℝ)) : (Fin d → ℝ) × (Fin d → ℝ) :=
  (fun i ↦ x.1 i + (dt / 2) * (x.2 i / m i), x.2)

@[simp, grind =] lemma baoabA_apply {d : ℕ} (dt : ℝ) (m : Fin d → ℝ) (q p : Fin d → ℝ) :
    baoabA dt m (q, p) = (fun i ↦ q i + (dt / 2) * (p i / m i), p) := rfl

/-- BAOAB Ornstein–Uhlenbeck momentum update `O`. -/
noncomputable def baoabO {d : ℕ} (dt β γ : ℝ) (m : Fin d → ℝ) (g : Fin d → ℝ)
    (x : (Fin d → ℝ) × (Fin d → ℝ)) : (Fin d → ℝ) × (Fin d → ℝ) :=
  (x.1, fun i ↦ Real.exp (-(γ / m i) * dt) * x.2 i +
    Real.sqrt ((1 - Real.exp (-2 * (γ / m i) * dt)) * m i / β) * g i)

@[simp, grind =] lemma baoabO_apply {d : ℕ} (dt β γ : ℝ) (m : Fin d → ℝ) (g q p : Fin d → ℝ) :
    baoabO dt β γ m g (q, p) =
      (q, fun i ↦ Real.exp (-(γ / m i) * dt) * p i +
        Real.sqrt ((1 - Real.exp (-2 * (γ / m i) * dt)) * m i / β) * g i) := rfl

/-- Complete BAOAB integrator step `(B ∘ A ∘ O ∘ A ∘ B)`. -/
noncomputable def baoabStep {d : ℕ} (dt β γ : ℝ) (m : Fin d → ℝ) (V : (Fin d → ℝ) → ℝ)
    (g : Fin d → ℝ) (x : (Fin d → ℝ) × (Fin d → ℝ)) : (Fin d → ℝ) × (Fin d → ℝ) :=
  baoabB dt V (baoabA dt m (baoabO dt β γ m g (baoabA dt m (baoabB dt V x))))

lemma baoabStep_def {d : ℕ} (dt β γ : ℝ) (m : Fin d → ℝ) (V : (Fin d → ℝ) → ℝ)
    (g : Fin d → ℝ) :
    baoabStep dt β γ m V g =
      fun x ↦ baoabB dt V (baoabA dt m (baoabO dt β γ m g (baoabA dt m (baoabB dt V x)))) := rfl

@[simp] lemma baoabO_zero_friction {d : ℕ} (dt β : ℝ) (m : Fin d → ℝ) (g : Fin d → ℝ) :
    baoabO dt β 0 m g = id := by
  ext ⟨q, p⟩ i <;> simp [baoabO_apply]

/-- At zero friction $\gamma = 0$, `baoabStep` reduces to velocity-Verlet
`baoabB ∘ baoabA ∘ baoabA ∘ baoabB`. -/
theorem baoabStep_zero_friction_eq_verlet {d : ℕ} (dt β : ℝ) (m : Fin d → ℝ)
    (V : (Fin d → ℝ) → ℝ) (g : Fin d → ℝ) (x : (Fin d → ℝ) × (Fin d → ℝ)) :
    baoabStep dt β 0 m V g x =
      baoabB dt V (baoabA dt m (baoabA dt m (baoabB dt V x))) := by
  simp [baoabStep_def]

private lemma measurable_baoabB {d : ℕ} (dt : ℝ) {V : (Fin d → ℝ) → ℝ} (hV : Differentiable ℝ V) :
    Measurable (baoabB dt V) :=
  measurable_fst.prodMk (measurable_pi_iff.mpr fun i ↦
    ((measurable_pi_apply i).comp measurable_snd).sub
      (measurable_const.mul ((measurable_coordPartial_of_differentiable i hV).comp measurable_fst)))

private lemma measurable_baoabA {d : ℕ} (dt : ℝ) (m : Fin d → ℝ) :
    Measurable (baoabA dt m) :=
  (measurable_pi_iff.mpr fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).add
      (measurable_const.mul (((measurable_pi_apply i).comp measurable_snd).div_const
        (m i)))).prodMk measurable_snd

/-- The momentum kick `baoabB dt V` preserves Lebesgue measure on phase space. -/
theorem measurePreserving_baoabB_volume {d : ℕ} (dt : ℝ) {V : (Fin d → ℝ) → ℝ}
    (hV : Differentiable ℝ V) :
    MeasurePreserving (baoabB dt V)
      (volume : Measure ((Fin d → ℝ) × (Fin d → ℝ)))
      (volume : Measure ((Fin d → ℝ) × (Fin d → ℝ))) := by
  classical
  have hmeas : Measurable (baoabB dt V) := measurable_baoabB dt hV
  refine ⟨hmeas, ?_⟩
  have hvol : (volume : Measure ((Fin d → ℝ) × (Fin d → ℝ))) =
      (volume : Measure (Fin d → ℝ)).prod volume := rfl
  rw [hvol]
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply hmeas (hs.prod ht), Measure.prod_apply (hmeas (hs.prod ht))]
  have hsec (q : Fin d → ℝ) :
      (volume : Measure (Fin d → ℝ)) (Prod.mk q ⁻¹' (baoabB dt V ⁻¹' (s ×ˢ t))) =
        if q ∈ s then volume t else 0 := by
    by_cases hqs : q ∈ s
    · rw [ite_eq_left hqs]
      have hpre : Prod.mk q ⁻¹' (baoabB dt V ⁻¹' (s ×ˢ t)) =
          (fun p : Fin d → ℝ ↦ p - fun i ↦ (dt / 2) * coordPartial i V q) ⁻¹' t := by
        ext p; simp [baoabB_apply, hqs]; rfl
      rw [hpre]
      exact (MeasureTheory.measurePreserving_sub_right (volume : Measure (Fin d → ℝ))
        (fun i ↦ (dt / 2) * coordPartial i V q)).measure_preimage ht.nullMeasurableSet
    · rw [ite_eq_right hqs]
      have hpre : Prod.mk q ⁻¹' (baoabB dt V ⁻¹' (s ×ˢ t)) = ∅ := by
        ext p; simp [baoabB_apply, hqs]
      rw [hpre, measure_empty]
  have hsec' : ∀ q : Fin d → ℝ,
      (volume : Measure (Fin d → ℝ)) (Prod.mk q ⁻¹' (baoabB dt V ⁻¹' (s ×ˢ t))) =
        s.indicator (fun _ ↦ (volume : Measure (Fin d → ℝ)) t) q := by
    intro q; rw [hsec q]; by_cases hqs : q ∈ s <;> simp [hqs]
  simp_rw [hsec']
  rw [lintegral_indicator hs, setLIntegral_const, mul_comm]

/-- The position drift `baoabA dt m` preserves Lebesgue measure on phase space. -/
theorem measurePreserving_baoabA_volume {d : ℕ} (dt : ℝ) (m : Fin d → ℝ) :
    MeasurePreserving (baoabA dt m)
      (volume : Measure ((Fin d → ℝ) × (Fin d → ℝ)))
      (volume : Measure ((Fin d → ℝ) × (Fin d → ℝ))) := by
  classical
  have hmeas : Measurable (baoabA dt m) := measurable_baoabA dt m
  refine ⟨hmeas, ?_⟩
  have hvol : (volume : Measure ((Fin d → ℝ) × (Fin d → ℝ))) =
      (volume : Measure (Fin d → ℝ)).prod volume := rfl
  rw [hvol]
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply hmeas (hs.prod ht), Measure.prod_apply_symm (hmeas (hs.prod ht))]
  have hsec (p : Fin d → ℝ) :
      (volume : Measure (Fin d → ℝ)) ((fun q ↦ (q, p)) ⁻¹' (baoabA dt m ⁻¹' (s ×ˢ t))) =
        if p ∈ t then volume s else 0 := by
    by_cases hpt : p ∈ t
    · rw [ite_eq_left hpt]
      have hpre : ((fun q ↦ (q, p)) ⁻¹' (baoabA dt m ⁻¹' (s ×ˢ t))) =
          (fun q : Fin d → ℝ ↦ q + fun i ↦ (dt / 2) * (p i / m i)) ⁻¹' s := by
        ext q; simp [baoabA_apply, hpt]; rfl
      rw [hpre]
      exact (MeasureTheory.measurePreserving_add_right (volume : Measure (Fin d → ℝ))
        (fun i ↦ (dt / 2) * (p i / m i))).measure_preimage hs.nullMeasurableSet
    · rw [ite_eq_right hpt]
      have hpre : ((fun q ↦ (q, p)) ⁻¹' (baoabA dt m ⁻¹' (s ×ˢ t))) = ∅ := by
        ext q; simp [baoabA_apply, hpt]
      rw [hpre, measure_empty]
  have hsec' : ∀ p : Fin d → ℝ,
      (volume : Measure (Fin d → ℝ)) ((fun q ↦ (q, p)) ⁻¹' (baoabA dt m ⁻¹' (s ×ˢ t))) =
        t.indicator (fun _ ↦ (volume : Measure (Fin d → ℝ)) s) p := fun p ↦ by
    rw [hsec p]; by_cases hpt : p ∈ t <;> simp [hpt]
  simp_rw [hsec']
  rw [lintegral_indicator ht, setLIntegral_const]

/-- Exact Gaussian invariance of `momentumGaussianMeasure β m` under the BAOAB `O`-step. -/
theorem map_baoabO_momentum_eq {d : ℕ} {dt β γ : ℝ} (hdt : 0 ≤ dt) (hβ : 0 < β) (hγ : 0 ≤ γ)
    {m : Fin d → ℝ} (hm : ∀ i, 0 < m i) (q : Fin d → ℝ) :
    ((momentumGaussianMeasure β m).prod (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)).map
        (fun pg : (Fin d → ℝ) × (Fin d → ℝ) ↦ (baoabO dt β γ m pg.2 (q, pg.1)).2) =
      momentumGaussianMeasure β m := by
  let μ₁ : Fin d → Measure ℝ := fun i ↦ gaussianReal 0 (Real.toNNReal (m i / β))
  let μ₂ : Fin d → Measure ℝ := fun _ ↦ gaussianReal 0 1
  have h_a_nonneg (i : Fin d) : 0 ≤ (1 - Real.exp (-2 * (γ / m i) * dt)) * m i / β := by
    have hle : Real.exp (-2 * (γ / m i) * dt) ≤ 1 := Real.exp_le_one_iff.mpr <| by
      have : 0 ≤ (γ / m i) * dt := mul_nonneg (div_nonneg hγ (hm i).le) hdt; linarith
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hle) (hm i).le) hβ.le
  let c : Fin d → ℝ := fun i ↦ Real.exp (-(γ / m i) * dt)
  let s : Fin d → ℝ := fun i ↦ Real.sqrt ((1 - Real.exp (-2 * (γ / m i) * dt)) * m i / β)
  let T : ((Fin d → ℝ) × (Fin d → ℝ)) → (Fin d → ℝ) := fun pg i ↦ c i * pg.1 i + s i * pg.2 i
  have hTm : Measurable T := measurable_pi_iff.mpr fun i ↦
    (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).add
      (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd))
  have hmp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d) μ₁ μ₂
  change ((Measure.pi μ₁).prod (Measure.pi μ₂)).map T = Measure.pi μ₁
  rw [← hmp.map_eq, Measure.map_map hTm
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin d)).measurable]
  let g_coord : Fin d → (ℝ × ℝ) → ℝ := fun i x ↦ c i * x.1 + s i * x.2
  have hcomp : (T ∘ ⇑(MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin d))) =
      fun (f : Fin d → ℝ × ℝ) (i : Fin d) ↦ g_coord i (f i) := rfl
  rw [hcomp, Measure.pi_map_pi (f := g_coord) fun i ↦
    ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)).aemeasurable]
  congr 1; funext i
  let μpair : Measure (ℝ × ℝ) := (μ₁ i).prod (μ₂ i)
  have hind : IndepFun (fun x : ℝ × ℝ ↦ c i * x.1) (fun x : ℝ × ℝ ↦ s i * x.2) μpair :=
    indepFun_prod (measurable_const_mul (c i)) (measurable_const_mul (s i))
  let v1 : ℝ≥0 := ⟨(c i) ^ 2 * (m i / β), mul_nonneg (sq_nonneg _) (div_pos (hm i) hβ).le⟩
  let v2 : ℝ≥0 := ⟨(s i) ^ 2, sq_nonneg (s i)⟩
  have hlaw1 : HasLaw (fun x : ℝ × ℝ ↦ c i * x.1) (gaussianReal 0 v1) μpair := by
    refine ⟨(measurable_const.mul measurable_fst).aemeasurable, ?_⟩
    have hmap1 : (fun x : ℝ × ℝ ↦ c i * x.1) = (fun r : ℝ ↦ c i * r) ∘ Prod.fst := rfl
    rw [hmap1, ← Measure.map_map (measurable_const_mul (c i)) measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul, gaussianReal_map_const_mul, mul_zero]
    congr 1; exact Subtype.ext (by simp [Real.coe_toNNReal _ (div_pos (hm i) hβ).le, v1])
  have hlaw2 : HasLaw (fun x : ℝ × ℝ ↦ s i * x.2) (gaussianReal 0 v2) μpair := by
    refine ⟨(measurable_const.mul measurable_snd).aemeasurable, ?_⟩
    have hmap2 : (fun x : ℝ × ℝ ↦ s i * x.2) = (fun r : ℝ ↦ s i * r) ∘ Prod.snd := rfl
    rw [hmap2, ← Measure.map_map (measurable_const_mul (s i)) measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul, gaussianReal_map_const_mul, mul_zero]
    congr 1; exact Subtype.ext (by simp [v2])
  have hadd := gaussianReal_add_gaussianReal_of_indepFun hind hlaw1 hlaw2
  rw [show (fun x : ℝ × ℝ ↦ c i * x.1) + (fun x : ℝ × ℝ ↦ s i * x.2) = g_coord i from rfl] at hadd
  change μpair.map (g_coord i) = μ₁ i
  rw [hadd]
  congr 1
  · ring
  · exact NNReal.eq <| by
      have hsq : c i ^ 2 = Real.exp (-2 * (γ / m i) * dt) := by
        dsimp only [c]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [NNReal.coe_add, Real.coe_toNNReal _ (div_pos (hm i) hβ).le]
      change (c i) ^ 2 * (m i / β) + (s i) ^ 2 = m i / β
      dsimp only [s]
      rw [Real.sq_sqrt (h_a_nonneg i), hsq]
      ring

/-- The BAOAB `O`-step preserves `canonicalPhaseMeasure β m V volume`. -/
theorem map_baoabO_canonicalPhaseMeasure_eq {d : ℕ} {dt β γ : ℝ} (hdt : 0 ≤ dt) (hβ : 0 < β)
    (hγ : 0 ≤ γ) {m : Fin d → ℝ} (hm : ∀ i, 0 < m i) {V : (Fin d → ℝ) → ℝ}
    (hZ_int : Integrable (canonicalPositionDensity β V) volume) :
    ((canonicalPhaseMeasure β m V volume).prod (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)).map
        (fun xg : ((Fin d → ℝ) × (Fin d → ℝ)) × (Fin d → ℝ) ↦ baoabO dt β γ m xg.2 xg.1) =
      canonicalPhaseMeasure β m V volume := by
  let ν := canonicalPositionMeasure β V volume
  let γm := momentumGaussianMeasure β m
  let γstd : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have : IsProbabilityMeasure ν :=
    isProbabilityMeasure_canonicalPositionMeasure β (volume_ne_zero_fin d) hZ_int
  rw [← prod_canonicalPosition_momentumGaussian_eq_canonicalPhase hβ hm (volume_ne_zero_fin d)
    hZ_int]
  let f_step : (Fin d → ℝ) × ((Fin d → ℝ) × (Fin d → ℝ)) → (Fin d → ℝ) × (Fin d → ℝ) :=
    fun qpg ↦ (qpg.1, (baoabO dt β γ m qpg.2.2 (qpg.1, qpg.2.1)).2)
  have hf_meas : Measurable f_step :=
    measurable_fst.prodMk (measurable_pi_iff.mpr fun i ↦
      (measurable_const.mul ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))).add
      (measurable_const.mul ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))))
  let e_assoc : ((Fin d → ℝ) × (Fin d → ℝ)) × (Fin d → ℝ) ≃ᵐ
      (Fin d → ℝ) × ((Fin d → ℝ) × (Fin d → ℝ)) := MeasurableEquiv.prodAssoc
  have hcomp : (fun xg : ((Fin d → ℝ) × (Fin d → ℝ)) × (Fin d → ℝ) ↦ baoabO dt β γ m xg.2 xg.1) =
      f_step ∘ ⇑e_assoc := by ext ⟨⟨q, p⟩, g⟩ <;> rfl
  rw [hcomp, ← Measure.map_map hf_meas e_assoc.measurable,
    (MeasureTheory.measurePreserving_prodAssoc ν γm γstd).map_eq]
  have hf_prod : f_step = Prod.map id (fun pg ↦ (baoabO dt β γ m pg.2 (0, pg.1)).2) := by
    ext ⟨q, ⟨p, g⟩⟩ i <;> simp [f_step, baoabO_apply]
  have hTm : Measurable (fun pg : (Fin d → ℝ) × (Fin d → ℝ) ↦
      (baoabO dt β γ m pg.2 (0, pg.1)).2) :=
    measurable_pi_iff.mpr fun i ↦
      (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).add
        (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd))
  rw [hf_prod, ← Measure.map_prod_map ν (γm.prod γstd) measurable_id hTm, Measure.map_id,
    map_baoabO_momentum_eq hdt hβ hγ hm 0]

/-- BAOAB Markov transition kernel pushing forward standard Gaussian noise
$\mathcal{N}(0, I_d)$ via `baoabStep`. -/
noncomputable def baoabKernel {d : ℕ} (dt β γ : ℝ) (m : Fin d → ℝ) {V : (Fin d → ℝ) → ℝ}
    (hV : Differentiable ℝ V) : Kernel ((Fin d → ℝ) × (Fin d → ℝ)) ((Fin d → ℝ) × (Fin d → ℝ)) where
  toFun x := (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map
    (fun g ↦ baoabStep dt β γ m V g x)
  measurable' := by
    let γ₀ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
    have hBm := measurable_baoabB dt hV; have hAm := measurable_baoabA dt m
    have hOm : Measurable (fun p : (Fin d → ℝ) × ((Fin d → ℝ) × (Fin d → ℝ)) ↦
        baoabO dt β γ m p.1 p.2) :=
      (measurable_fst.comp measurable_snd).prodMk (measurable_pi_iff.mpr fun i ↦
        (measurable_const.mul (((measurable_pi_apply i).comp measurable_snd).comp
          measurable_snd)).add
          (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)))
    let F : ((Fin d → ℝ) × (Fin d → ℝ)) × (Fin d → ℝ) → (Fin d → ℝ) × (Fin d → ℝ) :=
      fun p ↦ baoabStep dt β γ m V p.2 p.1
    have hsm : Measurable F := by
      change Measurable (fun p : ((Fin d → ℝ) × (Fin d → ℝ)) × (Fin d → ℝ) ↦
        baoabB dt V (baoabA dt m (baoabO dt β γ m p.2 (baoabA dt m (baoabB dt V p.1)))))
      exact hBm.comp (hAm.comp (hOm.comp
        (measurable_snd.prodMk (hAm.comp (hBm.comp measurable_fst)))))
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hs_eq : (fun x ↦ (γ₀.map fun g ↦ baoabStep dt β γ m V g x) s) =
        fun x ↦ γ₀ (Prod.mk x ⁻¹' (F ⁻¹' s)) := by
      ext x
      have hx : Measurable (fun g : Fin d → ℝ ↦ baoabStep dt β γ m V g x) :=
        hsm.comp (measurable_const.prodMk measurable_id)
      rw [Measure.map_apply hx hs]; rfl
    rw [hs_eq]; exact measurable_measure_prodMk_left (hs.preimage hsm)

instance instIsMarkovKernelBaoabKernel {d : ℕ} (dt β γ : ℝ) (m : Fin d → ℝ)
    {V : (Fin d → ℝ) → ℝ} (hV : Differentiable ℝ V) :
    IsMarkovKernel (baoabKernel dt β γ m hV) where
  isProbabilityMeasure x := by
    have hOm : Measurable (fun g : Fin d → ℝ ↦
        baoabO dt β γ m g (baoabA dt m (baoabB dt V x))) :=
      measurable_const.prodMk (measurable_pi_iff.mpr fun i ↦
        measurable_const.add (measurable_const.mul (measurable_pi_apply i)))
    have hsm : Measurable (fun g : Fin d → ℝ ↦ baoabStep dt β γ m V g x) :=
      (measurable_baoabB dt hV).comp ((measurable_baoabA dt m).comp hOm)
    exact ⟨by rw [baoabKernel, Kernel.coe_mk, Measure.map_apply hsm .univ,
      Set.preimage_univ, measure_univ]⟩

end Discretizations

/-! ### Section 3: Centered $L^2_0(\pi)$, Semigroup Decay, and $\mathcal{L}_0^{-1}$ (§2.3) -/

section SemigroupResolvent

/-- Pointwise centering projection $\Pi \varphi(x) = \varphi(x) - \int \varphi\,\mathrm{d}\pi$. -/
noncomputable def centeringProj {E : Type*} [MeasurableSpace E] (π : Measure E)
    (φ : E → ℝ) (x : E) : ℝ := φ x - ∫ y, φ y ∂π

@[simp, grind =] lemma centeringProj_apply {E : Type*} [MeasurableSpace E] (π : Measure E)
    (φ : E → ℝ) (x : E) : centeringProj π φ x = φ x - ∫ y, φ y ∂π := rfl

lemma integral_centeringProj_eq_zero {E : Type*} [MeasurableSpace E] (π : Measure E)
    [IsProbabilityMeasure π] {φ : E → ℝ} (hφ : Integrable φ π) :
    ∫ x, centeringProj π φ x ∂π = 0 := by
  simp_rw [centeringProj_apply]
  rw [integral_sub hφ (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]

/-- Growth-bound certificate `S.HasGrowthBound (-κ) (max C 1)` from exponential semigroup decay
$\|S(t)\| \le C e^{-\kappa t}$. -/
theorem hasGrowthBound_of_expDecay {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {C κ : ℝ}
    (hdecay : ∀ t ≥ 0, ‖S.realOperator t‖ ≤ C * Real.exp (-κ * t)) :
    S.HasGrowthBound (-κ) (max C 1) :=
  S.hasGrowthBound_of_bound (le_max_right C 1) fun t ht ↦
    (hdecay t ht).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.exp_pos _).le)

/-- Generator inverse $\mathcal{L}_0^{-1} = -\int_0^\infty e^{t \mathcal{L}_0}\,\mathrm{d}t$ on
$L^2_0(\pi)$ for an exponentially decaying $C_0$-semigroup. -/
noncomputable def generatorInverse {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {C κ : ℝ}
    (hκ : 0 < κ) (hb : S.HasGrowthBound (-κ) C) : X →L[ℝ] X := -(S.resolvent hb 0 (by linarith))

/-- Bochner-integral representation $\mathcal{L}_0^{-1} \varphi =
-\int_0^{+\infty} e^{t\mathcal{L}_0}\varphi\,\mathrm{d}t$. -/
theorem generatorInverse_apply_eq_neg_integral {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {C κ : ℝ}
    (hκ : 0 < κ) (hb : S.HasGrowthBound (-κ) C) (φ : X) :
    generatorInverse S hκ hb φ = -∫ t in Set.Ioi (0 : ℝ), S.realOperator t φ := by
  rw [generatorInverse, neg_apply, S.resolvent_apply]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp

/-- Operator norm bound $\|\mathcal{L}_0^{-1}\| \le C / \kappa$. -/
theorem generatorInverse_norm_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {C κ : ℝ}
    (hκ : 0 < κ) (hb : S.HasGrowthBound (-κ) C) : ‖generatorInverse S hκ hb‖ ≤ C / κ := by
  rw [generatorInverse, norm_neg]; simpa using S.resolvent_norm_le hb 0 (by linarith)

/-- Right-inverse Poisson equation: $\mathcal{L}_0 (\mathcal{L}_0^{-1} \varphi) = \varphi$. -/
theorem generator_generatorInverse_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {C κ : ℝ}
    (hκ : 0 < κ) (hb : S.HasGrowthBound (-κ) C) (φ : X) :
    S.generator ⟨generatorInverse S hκ hb φ, by
      rw [S.generator_domain]
      exact S.domain.neg_mem (S.resolvent_mem_domain hb 0 (by linarith) φ)⟩ = φ := by
  have hmem' : S.resolvent hb 0 (by linarith) φ ∈ S.generator.domain := by
    rw [S.generator_domain]; exact S.resolvent_mem_domain hb 0 (by linarith) φ
  have hright := S.resolventRightInv hb 0 (by linarith) φ
  simp only [zero_smul, zero_sub] at hright
  have hneg : S.generator ⟨-S.resolvent hb 0 (by linarith) φ, S.generator.domain.neg_mem hmem'⟩ =
      -S.generator ⟨S.resolvent hb 0 (by linarith) φ, hmem'⟩ :=
    S.generator.map_neg ⟨S.resolvent hb 0 (by linarith) φ, hmem'⟩
  simp only [generatorInverse, neg_apply, hneg]; exact hright

/-- Left-inverse Poisson identity: $\mathcal{L}_0^{-1} (\mathcal{L}_0 \Phi) = \Phi$ for every
$\Phi$ in the generator domain. -/
theorem generatorInverse_generator_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {C κ : ℝ}
    (hκ : 0 < κ) (hb : S.HasGrowthBound (-κ) C) (Φ : S.domain) :
    generatorInverse S hκ hb
      (S.generator ⟨Φ, by rw [S.generator_domain]; exact Φ.property⟩) = (Φ : X) := by
  have hleft := S.resolventLeftInv hb 0 (by linarith) Φ
  simp only [zero_smul, zero_sub, map_neg] at hleft; rw [generatorInverse, neg_apply, hleft]

end SemigroupResolvent
end Papers.arxiv_2605_10507
end
