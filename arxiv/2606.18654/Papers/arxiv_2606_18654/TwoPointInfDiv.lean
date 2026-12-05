module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximillian Newman, "Rigidity of infinite
   exchangeable sequences with Gaussian marginals", arXiv:2606.18654,
   https://arxiv.org/abs/2606.18654. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_18654/README.md.
-/

public import Papers.arxiv_2606_18654.Defs
public import Papers.arxiv_2606_18654.InfDivCumulant

import PaperLib.Probability.Moments.FourthMomentDeviation
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.Exchangeability.ConditionallyIID.Implications
import TauCeti.Probability.Exchangeability.ConditionallyIID.Unique

/-!
# Two-Point Gaussian Rigidity Under Infinite Divisibility

This module formalizes the two-point Gaussian rigidity theorem for infinite exchangeable real
sequences whose de Finetti directing measure is almost surely infinitely divisible from Maximillian
Newman, *Rigidity of infinite exchangeable sequences with Gaussian marginals* (`arXiv:2606.18654`),
proved under standard Lean axioms.

Combining conditional $L^4$ disintegration of $(X_0 - X_1)^4$ through the directing measure $\eta$
with fourth-cumulant non-negativity and Gaussian rigidity of infinitely divisible $L^4$ probability
laws forces the conditional fourth cumulant to vanish almost surely and the conditional variance to
concentrate at $1 - \rho$. Conditional characteristic-function factorization then identifies the
conditional mean as $\mathcal{N}(0, \rho)$ and recovers Aldous's Gaussian directing-measure
representation $\eta = \delta_M \ast \gamma_{1-\rho}$, establishing that $X$ is a Gaussian process.

## Main declarations

* `Papers.arxiv_2606_18654.condMean`,
  `Papers.arxiv_2606_18654.condMean_def`,
  `Papers.arxiv_2606_18654.condMean_apply`,
  `Papers.arxiv_2606_18654.condVar`,
  `Papers.arxiv_2606_18654.condVar_def`,
  `Papers.arxiv_2606_18654.condVar_apply`,
  `Papers.arxiv_2606_18654.condFourthCumulant`,
  `Papers.arxiv_2606_18654.condFourthCumulant_def`,
  `Papers.arxiv_2606_18654.condFourthCumulant_apply`: conditional mean $M$, conditional variance
  $V$, and conditional fourth cumulant $K$ of a directing measure
  $\eta : \Omega \to \mathrm{ProbabilityMeasure}\,\mathbb{R}$.
* `Papers.arxiv_2606_18654.measurable_probabilityMeasure_integral`,
  `Papers.arxiv_2606_18654.measurable_probabilityMeasure_variance`,
  `Papers.arxiv_2606_18654.measurable_probabilityMeasure_fourthCumulant`,
  `Papers.arxiv_2606_18654.measurable_condMean`,
  `Papers.arxiv_2606_18654.measurable_condVar`,
  `Papers.arxiv_2606_18654.measurable_condFourthCumulant`: Giry measurability on
  `ProbabilityMeasure ℝ` of Bochner moments, variance, and fourth cumulants, and measurability of
  `condMean`, `condVar`, and `condFourthCumulant`.
* `Papers.arxiv_2606_18654.integral_pow_four_coord_zero`,
  `Papers.arxiv_2606_18654.lintegral_pow_four_directing`,
  `Papers.arxiv_2606_18654.ae_memLp_four_directing`,
  `Papers.arxiv_2606_18654.integrable_integral_pow_four_directing`,
  `Papers.arxiv_2606_18654.integral_integral_pow_four_directing`,
  `Papers.arxiv_2606_18654.integrable_condMean`,
  `Papers.arxiv_2606_18654.integrable_condVar`,
  `Papers.arxiv_2606_18654.integrable_condVar_sq`,
  `Papers.arxiv_2606_18654.integrable_condFourthCumulant`,
  `Papers.arxiv_2606_18654.integral_sub_sq_eq_two_mul_integral_condVar`,
  `Papers.arxiv_2606_18654.integral_sub_pow_four_eq_condVar_sq_add_condFourthCumulant`: almost
  sure $L^4$ regularity of $\eta$ under a standard normal marginal, integrability of conditional
  moments and cumulants, and disintegration of $\mathbb{E}[(X_0 - X_1)^2]$ and
  $\mathbb{E}[(X_0 - X_1)^4]$.
* `Papers.arxiv_2606_18654.integral_condVar_eq_one_sub`,
  `Papers.arxiv_2606_18654.integral_condVar_sub_sq_eq_sub`,
  `Papers.arxiv_2606_18654.condFourthCumulant_ae_eq_zero_and_condVar_ae_eq`,
  `directing_ae_eq_gaussianReal_of_twoPoint_gaussian_of_infinitelyDivisible`,
  `Papers.arxiv_2606_18654.integral_exp_condMean_mul_I`,
  `Papers.arxiv_2606_18654.exists_gaussian_directing_of_twoPoint_gaussian_of_infinitelyDivisible`:
  almost sure vanishing of $K$, almost sure constancy $V = 1 - \rho$, Gaussian fiber identification
  $\eta = \delta_M \ast \gamma_{1-\rho}$, and Gaussian law $M \sim \mathcal{N}(0, \rho)$.
* `Papers.arxiv_2606_18654.isGaussianProcess_of_twoPoint_gaussian_of_infinitelyDivisible`,
  `Papers.arxiv_2606_18654.ae_isInfinitelyDivisible_directing_iff`,
  `isGaussianProcess_of_exchangeable_of_twoPoint_gaussian_of_infinitelyDivisible`,
  `Papers.arxiv_2606_18654.twoPointInfDiv_correlatedProcess_half`: two-point Gaussian rigidity
  under almost sure infinite divisibility in both explicit directing-measure and `Exchangeable`
  forms, plus intended-domain non-vacuity verification at $\rho = 1 / 2$.

## Source correspondence

* Section 1, Theorem 1.5 (, `main.tex`, lines 157–160):
  `exists_gaussian_directing_of_twoPoint_gaussian_of_infinitelyDivisible`,
  `isGaussianProcess_of_twoPoint_gaussian_of_infinitelyDivisible`,
  `ae_isInfinitelyDivisible_directing_iff`,
  `isGaussianProcess_of_exchangeable_of_twoPoint_gaussian_of_infinitelyDivisible`.
* Section 3, conditional moments, $L^4$ disintegration, and Equation
  `\eqref{E: 4th_moment}` (`main.tex`, lines 465–486):
  `condMean`, `condVar`, `condFourthCumulant`, `integral_pow_four_coord_zero`,
  `lintegral_pow_four_directing`, `ae_memLp_four_directing`,
  `integral_sub_sq_eq_two_mul_integral_condVar`,
  `integral_sub_pow_four_eq_condVar_sq_add_condFourthCumulant`.
* Section 3, variance–cumulant rigidity, Gaussian directing fibers, and
  characteristic-function identification of $M$ (`main.tex`, lines 487–505):
  `integral_condVar_eq_one_sub`, `integral_condVar_sub_sq_eq_sub`,
  `condFourthCumulant_ae_eq_zero_and_condVar_ae_eq`,
  `directing_ae_eq_gaussianReal_of_twoPoint_gaussian_of_infinitelyDivisible`,
  `integral_exp_condMean_mul_I`.

## Formalization Notes

None.
-/

public section

open Complex Filter Finset MeasureTheory ProbabilityTheory Set
open PaperLib.ProbabilityTheory TauCeti TauCeti.Probability
open scoped ComplexConjugate ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2606_18654

/-! ### 1. Conditional moments, Giry measurability, and $L^4$ disintegration -/

section ConditionalDisintegration

/-- Conditional mean $M(\omega) = \int_{\mathbb{R}} x\,d\eta_\omega(x)$ of a random probability
measure $\eta : \Omega \to \mathrm{ProbabilityMeasure}\,\mathbb{R}$. -/
noncomputable def condMean {Ω : Type*} (η : Ω → ProbabilityMeasure ℝ) (ω : Ω) : ℝ :=
  ∫ x, x ∂(η ω : Measure ℝ)

/-- Definitional unfolding of `condMean`. -/
theorem condMean_def {Ω : Type*} (η : Ω → ProbabilityMeasure ℝ) :
    condMean η = fun ω ↦ ∫ x, x ∂(η ω : Measure ℝ) := by
  rfl

@[simp, grind =]
theorem condMean_apply {Ω : Type*} (η : Ω → ProbabilityMeasure ℝ) (ω : Ω) :
    condMean η ω = ∫ x, x ∂(η ω : Measure ℝ) := by
  rfl

/-- Conditional variance $V(\omega) = \mathrm{Var}_{\eta_\omega}(\mathrm{id})$ of a random
probability measure $\eta : \Omega \to \mathrm{ProbabilityMeasure}\,\mathbb{R}$. -/
noncomputable def condVar {Ω : Type*} (η : Ω → ProbabilityMeasure ℝ) (ω : Ω) : ℝ :=
  Var[id; (η ω : Measure ℝ)]

/-- Definitional unfolding of `condVar`. -/
theorem condVar_def {Ω : Type*} (η : Ω → ProbabilityMeasure ℝ) :
    condVar η = fun ω ↦ Var[id; (η ω : Measure ℝ)] := by
  rfl

@[simp, grind =]
theorem condVar_apply {Ω : Type*} (η : Ω → ProbabilityMeasure ℝ) (ω : Ω) :
    condVar η ω = Var[id; (η ω : Measure ℝ)] := by
  rfl

/-- Conditional fourth cumulant $K(\omega) = \kappa_4(\eta_\omega)$ of a random probability
measure $\eta : \Omega \to \mathrm{ProbabilityMeasure}\,\mathbb{R}$. -/
noncomputable def condFourthCumulant {Ω : Type*} (η : Ω → ProbabilityMeasure ℝ) (ω : Ω) : ℝ :=
  fourthCumulant (η ω : Measure ℝ)

/-- Definitional unfolding of `condFourthCumulant`. -/
theorem condFourthCumulant_def {Ω : Type*} (η : Ω → ProbabilityMeasure ℝ) :
    condFourthCumulant η = fun ω ↦ fourthCumulant (η ω : Measure ℝ) := by
  rfl

@[simp, grind =]
theorem condFourthCumulant_apply {Ω : Type*} (η : Ω → ProbabilityMeasure ℝ) (ω : Ω) :
    condFourthCumulant η ω = fourthCumulant (η ω : Measure ℝ) := by
  rfl

/-- Bochner integration of any measurable real-valued observable $g : \alpha \to \mathbb{R}$ is a
measurable functional on `ProbabilityMeasure α`. -/
theorem measurable_probabilityMeasure_integral {α : Type*} [MeasurableSpace α]
    {g : α → ℝ} (hg : Measurable g) :
    Measurable fun p : ProbabilityMeasure α ↦ ∫ x, g x ∂(p : Measure α) := by
  let S : Set (ProbabilityMeasure α) := {p | ∫⁻ x, ‖g x‖ₑ ∂(p : Measure α) < ⊤}
  have hS : MeasurableSet S :=
    measurableSet_lt (measurable_probabilityMeasure_lintegral hg.eNorm) measurable_const
  let F : ProbabilityMeasure α → ℝ := fun p ↦
    (∫⁻ x, ENNReal.ofReal (g x) ∂(p : Measure α)).toReal -
      (∫⁻ x, ENNReal.ofReal (-g x) ∂(p : Measure α)).toReal
  have hF : Measurable F :=
    ((measurable_probabilityMeasure_lintegral hg.ennreal_ofReal).ennreal_toReal).sub
      ((measurable_probabilityMeasure_lintegral hg.neg.ennreal_ofReal).ennreal_toReal)
  have heq : (fun p : ProbabilityMeasure α ↦ ∫ x, g x ∂(p : Measure α)) = S.indicator F := by
    ext p
    by_cases hp : p ∈ S
    · rw [Set.indicator_of_mem hp]
      have hint : Integrable g (p : Measure α) := ⟨hg.aestronglyMeasurable, hp⟩
      exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint
    · rw [Set.indicator_of_notMem hp]
      have hnot : ¬ Integrable g (p : Measure α) := fun hi ↦ hp hi.hasFiniteIntegral
      exact integral_undef hnot
  rw [heq]
  exact hF.indicator hS

/-- Variance of the identity map is a measurable functional on `ProbabilityMeasure ℝ`. -/
theorem measurable_probabilityMeasure_variance :
    Measurable fun p : ProbabilityMeasure ℝ ↦ Var[id; (p : Measure ℝ)] := by
  let S₂ : Set (ProbabilityMeasure ℝ) :=
    {p | ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(p : Measure ℝ) < ⊤}
  have hS₂ : MeasurableSet S₂ :=
    measurableSet_lt
      (measurable_probabilityMeasure_lintegral ((measurable_id.pow_const 2).ennreal_ofReal))
      measurable_const
  let G : ProbabilityMeasure ℝ → ℝ :=
    fun p ↦ (∫ x, x ^ 2 ∂(p : Measure ℝ)) - (∫ x, x ∂(p : Measure ℝ)) ^ 2
  have hG : Measurable G :=
    (measurable_probabilityMeasure_integral (measurable_id.pow_const 2)).sub
      ((measurable_probabilityMeasure_integral measurable_id).pow_const 2)
  have hmem_iff : ∀ p : ProbabilityMeasure ℝ, p ∈ S₂ ↔ MemLp id 2 (p : Measure ℝ) := by
    intro p
    rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
    refine ⟨fun hp ↦ ⟨by fun_prop, ?_⟩, fun hi ↦ ?_⟩
    · rw [HasFiniteIntegral]
      refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hp
      simp only [id_eq, Real.eNorm_of_nonneg (sq_nonneg x)]
      exact le_rfl
    · refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hi.hasFiniteIntegral
      simp only [id_eq, Real.eNorm_of_nonneg (sq_nonneg x)]
      exact le_rfl
  have heq : (fun p : ProbabilityMeasure ℝ ↦ Var[id; (p : Measure ℝ)]) = S₂.indicator G := by
    ext p
    by_cases hp : p ∈ S₂
    · rw [Set.indicator_of_mem hp]
      have hlp : MemLp id 2 (p : Measure ℝ) := (hmem_iff p).mp hp
      simpa [G] using variance_eq_sub hlp
    · rw [Set.indicator_of_notMem hp]
      have hnlp : ¬ MemLp id 2 (p : Measure ℝ) := fun hlp ↦ hp ((hmem_iff p).mpr hlp)
      exact variance_of_not_memLp aestronglyMeasurable_id hnlp
  rw [heq]
  exact hG.indicator hS₂

private theorem measurable_probabilityMeasure_centralMoment_four :
    Measurable fun p : ProbabilityMeasure ℝ ↦ centralMoment id 4 (p : Measure ℝ) := by
  let S₄ : Set (ProbabilityMeasure ℝ) :=
    {p | ∫⁻ x, ENNReal.ofReal (x ^ 4) ∂(p : Measure ℝ) < ⊤}
  have hS₄ : MeasurableSet S₄ :=
    measurableSet_lt
      (measurable_probabilityMeasure_lintegral ((measurable_id.pow_const 4).ennreal_ofReal))
      measurable_const
  let m₁ : ProbabilityMeasure ℝ → ℝ := fun p ↦ ∫ x, x ∂(p : Measure ℝ)
  let m₂ : ProbabilityMeasure ℝ → ℝ := fun p ↦ ∫ x, x ^ 2 ∂(p : Measure ℝ)
  let m₃ : ProbabilityMeasure ℝ → ℝ := fun p ↦ ∫ x, x ^ 3 ∂(p : Measure ℝ)
  let m₄ : ProbabilityMeasure ℝ → ℝ := fun p ↦ ∫ x, x ^ 4 ∂(p : Measure ℝ)
  have hm₁ : Measurable m₁ := measurable_probabilityMeasure_integral measurable_id
  have hm₂ : Measurable m₂ := measurable_probabilityMeasure_integral (measurable_id.pow_const 2)
  have hm₃ : Measurable m₃ := measurable_probabilityMeasure_integral (measurable_id.pow_const 3)
  have hm₄ : Measurable m₄ := measurable_probabilityMeasure_integral (measurable_id.pow_const 4)
  let H : ProbabilityMeasure ℝ → ℝ :=
    fun p ↦ m₄ p - 4 * m₁ p * m₃ p + 6 * m₁ p ^ 2 * m₂ p - 3 * m₁ p ^ 4
  have hH : Measurable H := by
    have h1 : Measurable fun p ↦ m₄ p - 4 * m₁ p * m₃ p :=
      hm₄.sub ((measurable_const.mul hm₁).mul hm₃)
    have h2 : Measurable fun p ↦ 6 * m₁ p ^ 2 * m₂ p :=
      (measurable_const.mul (hm₁.pow_const 2)).mul hm₂
    exact (h1.add h2).sub (measurable_const.mul (hm₁.pow_const 4))
  have hmem_iff : ∀ p : ProbabilityMeasure ℝ, p ∈ S₄ ↔ MemLp id 4 (p : Measure ℝ) := by
    intro p
    rw [memLp_id_four_iff_integrable_pow_four]
    refine ⟨fun hp ↦ ⟨by fun_prop, ?_⟩, fun hi ↦ ?_⟩
    · rw [HasFiniteIntegral]
      refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hp
      rw [Real.eNorm_of_nonneg (by positivity)]
    · refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hi.hasFiniteIntegral
      rw [← Real.eNorm_of_nonneg (by positivity)]
  have heq :
      (fun p : ProbabilityMeasure ℝ ↦ centralMoment id 4 (p : Measure ℝ)) = S₄.indicator H := by
    ext p
    let μ : Measure ℝ := (p : Measure ℝ)
    let c : ℝ := ∫ x, x ∂μ
    have hc4_def : centralMoment id 4 μ = ∫ x, (x - c) ^ 4 ∂μ := rfl
    by_cases hp : p ∈ S₄
    · rw [Set.indicator_of_mem hp]
      have hlp : MemLp id 4 μ := (hmem_iff p).mp hp
      have h1 : Integrable (fun x : ℝ ↦ x) μ := integrable_of_memLp_four hlp
      have h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ := integrable_sq_of_memLp_four hlp
      have h3 : Integrable (fun x : ℝ ↦ x ^ 3) μ := integrable_pow_three_of_memLp_four hlp
      have h4 : Integrable (fun x : ℝ ↦ x ^ 4) μ := integrable_pow_four_of_memLp_four hlp
      have hpt : (fun x : ℝ ↦ (x - c) ^ 4) =
          fun x ↦ (x ^ 4 - 4 * c * x ^ 3) + (6 * c ^ 2 * x ^ 2 - 4 * c ^ 3 * x + c ^ 4) := by
        ext x
        ring
      have hintL : Integrable (fun x : ℝ ↦ x ^ 4 - 4 * c * x ^ 3) μ :=
        h4.sub (h3.const_mul _)
      have hintM : Integrable (fun x : ℝ ↦ 6 * c ^ 2 * x ^ 2 - 4 * c ^ 3 * x) μ :=
        (h2.const_mul _).sub (h1.const_mul _)
      have hintR : Integrable (fun x : ℝ ↦ 6 * c ^ 2 * x ^ 2 - 4 * c ^ 3 * x + c ^ 4) μ :=
        hintM.add (integrable_const _)
      change centralMoment id 4 μ = H p
      rw [hc4_def, hpt, integral_add hintL hintR, integral_sub h4 (h3.const_mul _),
        integral_add hintM (integrable_const _), integral_sub (h2.const_mul _) (h1.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const,
        probReal_univ, one_smul]
      change (∫ x, x ^ 4 ∂μ) - 4 * c * (∫ x, x ^ 3 ∂μ) +
        (6 * c ^ 2 * (∫ x, x ^ 2 ∂μ) - 4 * c ^ 3 * c + c ^ 4) = H p
      dsimp [H, m₁, m₂, m₃, m₄, μ, c]
      ring
    · rw [Set.indicator_of_notMem hp]
      have hnlp : ¬ MemLp id 4 μ := fun hlp ↦ hp ((hmem_iff p).mpr hlp)
      have hnot_int : ¬ Integrable (fun x : ℝ ↦ (x - c) ^ 4) μ := by
        intro hint
        have hmap_int : Integrable (fun y : ℝ ↦ y ^ 4) (μ.map (· - c)) :=
          (integrable_map_measure (by fun_prop) (by fun_prop)).mpr hint
        have hmap_lp : MemLp id 4 (μ.map (· - c)) :=
          (memLp_id_four_iff_integrable_pow_four _).mpr hmap_int
        have hsub_lp : MemLp (fun x : ℝ ↦ x - c) 4 μ :=
          (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).mp hmap_lp
        have hid_eq : (id : ℝ → ℝ) = fun x ↦ (x - c) + c := by
          ext x
          simp
        apply hnlp
        rw [hid_eq]
        exact hsub_lp.add (memLp_const c)
      change centralMoment id 4 μ = 0
      rw [hc4_def, integral_undef hnot_int]
  rw [heq]
  exact hH.indicator hS₄

/-- The fourth cumulant $\kappa_4$ is a measurable functional on `ProbabilityMeasure ℝ`. -/
theorem measurable_probabilityMeasure_fourthCumulant :
    Measurable fun p : ProbabilityMeasure ℝ ↦ fourthCumulant (p : Measure ℝ) := by
  have heq : (fun p : ProbabilityMeasure ℝ ↦ fourthCumulant (p : Measure ℝ)) =
      fun p : ProbabilityMeasure ℝ ↦
        centralMoment id 4 (p : Measure ℝ) - 3 * Var[id; (p : Measure ℝ)] ^ 2 := by
    ext p
    exact fourthCumulant_def (p : Measure ℝ)
  rw [heq]
  exact measurable_probabilityMeasure_centralMoment_four.sub
    (measurable_const.mul (measurable_probabilityMeasure_variance.pow_const 2))

/-- Whenever a random probability measure
$\eta : \Omega \to \mathrm{ProbabilityMeasure}\,\mathbb{R}$ is measurable, its conditional mean
`condMean η` is measurable. -/
theorem measurable_condMean {Ω : Type*} [MeasurableSpace Ω]
    {η : Ω → ProbabilityMeasure ℝ} (hη : Measurable η) :
    Measurable (condMean η) :=
  (measurable_probabilityMeasure_integral measurable_id).comp hη

/-- Whenever a random probability measure
$\eta : \Omega \to \mathrm{ProbabilityMeasure}\,\mathbb{R}$ is measurable, its conditional variance
`condVar η` is measurable. -/
theorem measurable_condVar {Ω : Type*} [MeasurableSpace Ω]
    {η : Ω → ProbabilityMeasure ℝ} (hη : Measurable η) :
    Measurable (condVar η) :=
  measurable_probabilityMeasure_variance.comp hη

/-- Whenever a random probability measure
$\eta : \Omega \to \mathrm{ProbabilityMeasure}\,\mathbb{R}$ is measurable, its conditional fourth
cumulant `condFourthCumulant η` is measurable. -/
theorem measurable_condFourthCumulant {Ω : Type*} [MeasurableSpace Ω]
    {η : Ω → ProbabilityMeasure ℝ} (hη : Measurable η) :
    Measurable (condFourthCumulant η) :=
  measurable_probabilityMeasure_fourthCumulant.comp hη

private theorem integral_sq_gaussianReal_zero (v : ℝ≥0) :
    ∫ x, x ^ 2 ∂gaussianReal 0 v = (v : ℝ) := by
  have hm : (gaussianReal 0 v)[id] = 0 := integral_id_gaussianReal
  have hvar : Var[id; gaussianReal 0 v] = ∫ x, x ^ 2 ∂gaussianReal 0 v := by
    simpa using variance_of_integral_eq_zero aemeasurable_id hm
  rw [← hvar, variance_id_gaussianReal]

private theorem integral_pow_four_gaussianReal_zero (v : ℝ≥0) :
    ∫ x, x ^ 4 ∂gaussianReal 0 v = 3 * (v : ℝ) ^ 2 := by
  have hm : ∫ x, x ∂gaussianReal 0 v = 0 := integral_id_gaussianReal
  have hk4 := fourthCumulant_of_integral_eq_zero hm
  rw [fourthCumulant_gaussianReal, integral_sq_gaussianReal_zero] at hk4
  linarith

/-- Any random variable with standard normal law `gaussianReal 0 1` has fourth moment equal to
$3$. -/
theorem integral_pow_four_coord_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} (hY : HasLaw Y (gaussianReal 0 1) P) :
    ∫ ω, Y ω ^ 4 ∂P = 3 := by
  have hcomp := hY.integral_comp (f := fun x : ℝ ↦ x ^ 4) (by fun_prop)
  simpa [Function.comp_def, integral_pow_four_gaussianReal_zero] using hcomp

/-- Under `ConditionallyIIDWith P X η` and `HasLaw (X 0) (gaussianReal 0 1) P`, the iterated lower
Lebesgue fourth moment of $\eta$ equals $3$. -/
theorem lintegral_pow_four_directing {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {η : Ω → ProbabilityMeasure ℝ}
    (hη : ConditionallyIIDWith P X η) (hX0 : HasLaw (X 0) (gaussianReal 0 1) P) :
    ∫⁻ ω, (∫⁻ x, ENNReal.ofReal (x ^ 4) ∂(η ω : Measure ℝ)) ∂P = ENNReal.ofReal 3 := by
  have := hX0.isProbabilityMeasure
  rw [← conditionallyIIDWith_lintegral_single hη 0
    (f := fun x : ℝ ↦ ENNReal.ofReal (x ^ 4)) ((measurable_id.pow_const 4).ennreal_ofReal)]
  have hX0_lp : MemLp (X 0) 4 P := hX0.memLp (memLp_id_gaussianReal 4)
  have hX0_int : Integrable (fun ω ↦ X 0 ω ^ 4) P := integrable_pow_four_of_memLp_four hX0_lp
  rw [← ofReal_integral_eq_lintegral_ofReal hX0_int (ae_of_all _ fun ω ↦ by positivity),
    integral_pow_four_coord_zero hX0]

/-- Under `ConditionallyIIDWith P X η` and `HasLaw (X 0) (gaussianReal 0 1) P`, the directing
measure $\eta_\omega$ almost surely has finite fourth moment (`MemLp id 4 (η ω : Measure ℝ)`). -/
theorem ae_memLp_four_directing {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {η : Ω → ProbabilityMeasure ℝ}
    (hη : ConditionallyIIDWith P X η) (hX0 : HasLaw (X 0) (gaussianReal 0 1) P) :
    ∀ᵐ ω ∂P, MemLp id 4 (η ω : Measure ℝ) := by
  let F : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ x, ENNReal.ofReal (x ^ 4) ∂(η ω : Measure ℝ)
  have hF_meas : Measurable F :=
    (measurable_probabilityMeasure_lintegral
      ((measurable_id.pow_const 4).ennreal_ofReal)).comp hη.measurable_directing
  have hF_ne_top : (∫⁻ ω, F ω ∂P) ≠ ⊤ := by
    rw [lintegral_pow_four_directing hη hX0]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top hF_meas hF_ne_top] with ω hω
  rw [memLp_id_four_iff_integrable_pow_four]
  refine ⟨by fun_prop, ?_⟩
  rw [HasFiniteIntegral]
  refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hω
  rw [Real.eNorm_of_nonneg (by positivity)]

/-- Under `ConditionallyIIDWith P X η` and `HasLaw (X 0) (gaussianReal 0 1) P`, the conditional raw
fourth moment $\omega \mapsto \int x^4\,d\eta_\omega(x)$ is $P$-integrable. -/
theorem integrable_integral_pow_four_directing {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {η : Ω → ProbabilityMeasure ℝ}
    (hη : ConditionallyIIDWith P X η) (hX0 : HasLaw (X 0) (gaussianReal 0 1) P) :
    Integrable (fun ω ↦ ∫ x, x ^ 4 ∂(η ω : Measure ℝ)) P := by
  let F : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ x, ENNReal.ofReal (x ^ 4) ∂(η ω : Measure ℝ)
  have hF_meas : Measurable F :=
    (measurable_probabilityMeasure_lintegral
      ((measurable_id.pow_const 4).ennreal_ofReal)).comp hη.measurable_directing
  have hF_ne_top : (∫⁻ ω, F ω ∂P) ≠ ⊤ := by
    rw [lintegral_pow_four_directing hη hX0]
    exact ENNReal.ofReal_ne_top
  have heq : (fun ω ↦ ∫ x, x ^ 4 ∂(η ω : Measure ℝ)) = fun ω ↦ (F ω).toReal := by
    ext ω
    exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ by positivity) (by fun_prop)
  rw [heq]
  exact integrable_toReal_of_lintegral_ne_top hF_meas.aemeasurable hF_ne_top

/-- Under `ConditionallyIIDWith P X η` and `HasLaw (X 0) (gaussianReal 0 1) P`, the expectation of
the conditional fourth moment $\int x^4\,d\eta_\omega(x)$ equals $3$. -/
theorem integral_integral_pow_four_directing {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {η : Ω → ProbabilityMeasure ℝ}
    (hη : ConditionallyIIDWith P X η) (hX0 : HasLaw (X 0) (gaussianReal 0 1) P) :
    ∫ ω, (∫ x, x ^ 4 ∂(η ω : Measure ℝ)) ∂P = 3 := by
  let F : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ x, ENNReal.ofReal (x ^ 4) ∂(η ω : Measure ℝ)
  have hF_meas : Measurable F :=
    (measurable_probabilityMeasure_lintegral
      ((measurable_id.pow_const 4).ennreal_ofReal)).comp hη.measurable_directing
  have hF_eq : ∫⁻ ω, F ω ∂P = ENNReal.ofReal 3 := lintegral_pow_four_directing hη hX0
  have hF_ae : ∀ᵐ ω ∂P, F ω < ⊤ := ae_lt_top hF_meas (by rw [hF_eq]; exact ENNReal.ofReal_ne_top)
  have heq : (fun ω ↦ ∫ x, x ^ 4 ∂(η ω : Measure ℝ)) = fun ω ↦ (F ω).toReal := by
    ext ω
    exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ by positivity) (by fun_prop)
  rw [heq, integral_toReal hF_meas.aemeasurable hF_ae, hF_eq, ENNReal.toReal_ofReal (by norm_num)]

private theorem moments_le_integral_pow_four_of_memLp_four {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : MemLp id 4 μ) :
    (∫ x, x ∂μ) ^ 4 ≤ ∫ x, x ^ 4 ∂μ ∧
      Var[id; μ] ^ 2 ≤ ∫ x, x ^ 4 ∂μ ∧
      |fourthCumulant μ| ≤ 16 * ∫ x, x ^ 4 ∂μ := by
  set m : ℝ := ∫ x, x ∂μ
  have hlp2 : MemLp id 2 μ := hμ.mono_exponent (by norm_num)
  have hvar_nn : 0 ≤ Var[id; μ] := variance_nonneg id μ
  have hvar_sub : Var[id; μ] = (∫ x, x ^ 2 ∂μ) - m ^ 2 := by
    simpa [m] using variance_eq_sub hlp2
  have hm2_le : m ^ 2 ≤ ∫ x, x ^ 2 ∂μ := by linarith [hvar_nn, hvar_sub]
  have hvar_le : Var[id; μ] ≤ ∫ x, x ^ 2 ∂μ := by
    have hm2_nn : 0 ≤ m ^ 2 := sq_nonneg m
    linarith [hvar_sub]
  have hsq_le : (∫ x, x ^ 2 ∂μ) ^ 2 ≤ ∫ x, x ^ 4 ∂μ := sq_integral_sq_le_integral_pow_four hμ
  have hm4_le : m ^ 4 ≤ ∫ x, x ^ 4 ∂μ := by
    nlinarith [sq_nonneg m, hm2_le, hsq_le]
  have hvar2_le : Var[id; μ] ^ 2 ≤ ∫ x, x ^ 4 ∂μ := by
    nlinarith [hvar_nn, hvar_le, hsq_le]
  have h4_int : Integrable (fun x : ℝ ↦ x ^ 4) μ := integrable_pow_four_of_memLp_four hμ
  have hcm_int : Integrable (fun x : ℝ ↦ (x - m) ^ 4) μ :=
    integrable_pow_four_of_memLp_four (hμ.sub (memLp_const m))
  have hc4_def : centralMoment id 4 μ = ∫ x, (x - m) ^ 4 ∂μ := rfl
  have hc4_nn : 0 ≤ centralMoment id 4 μ := by
    rw [hc4_def]
    exact integral_nonneg fun x ↦ by positivity
  have hc4_le : centralMoment id 4 μ ≤ 16 * ∫ x, x ^ 4 ∂μ := by
    have hpt : ∀ x : ℝ, (x - m) ^ 4 ≤ 8 * x ^ 4 + 8 * m ^ 4 := by
      intro x
      have h1 : (x - m) ^ 2 ≤ 2 * (x ^ 2 + m ^ 2) := by nlinarith [sq_nonneg (x + m)]
      have h2 : (x - m) ^ 4 ≤ 4 * (x ^ 2 + m ^ 2) ^ 2 := by
        have hnn : 0 ≤ (x - m) ^ 2 := sq_nonneg (x - m)
        nlinarith [mul_self_le_mul_self hnn h1]
      have h3 : (x ^ 2 + m ^ 2) ^ 2 ≤ 2 * (x ^ 4 + m ^ 4) := by
        nlinarith [sq_nonneg (x ^ 2 - m ^ 2)]
      linarith
    have hdom : Integrable (fun x : ℝ ↦ 8 * x ^ 4 + 8 * m ^ 4) μ :=
      (h4_int.const_mul 8).add (integrable_const _)
    have hint_le : ∫ x, (x - m) ^ 4 ∂μ ≤ ∫ x, (8 * x ^ 4 + 8 * m ^ 4) ∂μ :=
      integral_mono hcm_int hdom hpt
    rw [integral_add (h4_int.const_mul 8) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul] at hint_le
    rw [hc4_def]
    linarith
  have hk4_abs : |fourthCumulant μ| ≤ 16 * ∫ x, x ^ 4 ∂μ := by
    rw [fourthCumulant_def, abs_le]
    have hv2_nn : 0 ≤ Var[id; μ] ^ 2 := sq_nonneg _
    have hm4_nn : 0 ≤ ∫ x, x ^ 4 ∂μ := integral_nonneg fun x ↦ by positivity
    constructor <;> linarith
  exact ⟨hm4_le, hvar2_le, hk4_abs⟩

/-- Under `ConditionallyIIDWith P X η` and `HasLaw (X 0) (gaussianReal 0 1) P`, the conditional mean
`condMean η` is $P$-integrable. -/
theorem integrable_condMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {η : Ω → ProbabilityMeasure ℝ}
    (hη : ConditionallyIIDWith P X η) (hX0 : HasLaw (X 0) (gaussianReal 0 1) P) :
    Integrable (condMean η) P := by
  have := hX0.isProbabilityMeasure
  have hdom : Integrable (fun ω ↦ 1 + ∫ x, x ^ 4 ∂(η ω : Measure ℝ)) P :=
    (integrable_const 1).add (integrable_integral_pow_four_directing hη hX0)
  refine hdom.mono' (measurable_condMean hη.measurable_directing).aestronglyMeasurable ?_
  filter_upwards [ae_memLp_four_directing hη hX0] with ω hω
  have hm4 := (moments_le_integral_pow_four_of_memLp_four hω).1
  rw [Real.norm_eq_abs, condMean_apply]
  set m : ℝ := ∫ x, x ∂(η ω : Measure ℝ)
  have h_abs : |m| ≤ 1 + m ^ 4 := by
    by_cases h1 : |m| ≤ 1
    · have hnn : 0 ≤ m ^ 4 := by positivity
      linarith
    · push Not at h1
      have hsq : |m| ^ 2 = m ^ 2 := sq_abs m
      have hp2 : |m| ≤ |m| ^ 2 := by nlinarith
      have hp4 : |m| ^ 2 ≤ m ^ 4 := by
        have h4 : m ^ 4 = (|m| ^ 2) ^ 2 := by rw [hsq]; ring
        rw [h4]
        nlinarith
      linarith
  linarith

/-- Under `ConditionallyIIDWith P X η` and `HasLaw (X 0) (gaussianReal 0 1) P`, the conditional
variance `condVar η` is $P$-integrable. -/
theorem integrable_condVar {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {η : Ω → ProbabilityMeasure ℝ}
    (hη : ConditionallyIIDWith P X η) (hX0 : HasLaw (X 0) (gaussianReal 0 1) P) :
    Integrable (condVar η) P := by
  have := hX0.isProbabilityMeasure
  have hdom : Integrable (fun ω ↦ 1 + ∫ x, x ^ 4 ∂(η ω : Measure ℝ)) P :=
    (integrable_const 1).add (integrable_integral_pow_four_directing hη hX0)
  refine hdom.mono' (measurable_condVar hη.measurable_directing).aestronglyMeasurable ?_
  filter_upwards [ae_memLp_four_directing hη hX0] with ω hω
  have hv2 : (condVar η ω) ^ 2 ≤ ∫ x, x ^ 4 ∂(η ω : Measure ℝ) :=
    (moments_le_integral_pow_four_of_memLp_four hω).2.1
  have hv_nn : 0 ≤ condVar η ω := variance_nonneg _ _
  rw [Real.norm_eq_abs, abs_of_nonneg hv_nn]
  have hle : condVar η ω ≤ 1 + (condVar η ω) ^ 2 := by
    nlinarith [sq_nonneg (condVar η ω - 1)]
  linarith

/-- Under `ConditionallyIIDWith P X η` and `HasLaw (X 0) (gaussianReal 0 1) P`, the squared
conditional variance $\omega \mapsto (\mathrm{condVar}\,\eta\,\omega)^2$ is $P$-integrable. -/
theorem integrable_condVar_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {η : Ω → ProbabilityMeasure ℝ}
    (hη : ConditionallyIIDWith P X η) (hX0 : HasLaw (X 0) (gaussianReal 0 1) P) :
    Integrable (fun ω ↦ (condVar η ω) ^ 2) P := by
  refine (integrable_integral_pow_four_directing hη hX0).mono'
    ((measurable_condVar hη.measurable_directing).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_memLp_four_directing hη hX0] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact (moments_le_integral_pow_four_of_memLp_four hω).2.1

/-- Under `ConditionallyIIDWith P X η` and `HasLaw (X 0) (gaussianReal 0 1) P`, the conditional
fourth cumulant `condFourthCumulant η` is $P$-integrable. -/
theorem integrable_condFourthCumulant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {η : Ω → ProbabilityMeasure ℝ}
    (hη : ConditionallyIIDWith P X η) (hX0 : HasLaw (X 0) (gaussianReal 0 1) P) :
    Integrable (condFourthCumulant η) P := by
  refine ((integrable_integral_pow_four_directing hη hX0).const_mul 16).mono'
    (measurable_condFourthCumulant hη.measurable_directing).aestronglyMeasurable ?_
  filter_upwards [ae_memLp_four_directing hη hX0] with ω hω
  rw [Real.norm_eq_abs, condFourthCumulant_apply]
  exact (moments_le_integral_pow_four_of_memLp_four hω).2.2

private theorem conditionallyIIDWith_lintegral_pair
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    {η : Ω → ProbabilityMeasure ℝ} (hη : ConditionallyIIDWith P X η)
    {h : ℝ × ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ ω, h (X 0 ω, X 1 ω) ∂P =
      ∫⁻ ω, (∫⁻ p : ℝ × ℝ, h p ∂((η ω : Measure ℝ).prod (η ω : Measure ℝ))) ∂P := by
  have hmixed := mixedIIDWith_of_conditionallyIIDWith hη
  let k : Fin 2 → ℕ := ![0, 1]
  have hk : Function.Injective k := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [k]
  let Φ : Ω → Fin 2 → ℝ := fun ω j ↦ X (k j) ω
  have hΦ : AEMeasurable Φ P := AEMeasurable.of_eval fun j ↦ hη.aemeasurable (k j)
  let κ : Ω → Measure (Fin 2 → ℝ) :=
    fun ω ↦ (ProbabilityMeasure.pi fun _ : Fin 2 ↦ η ω).toMeasure
  have hκ : Measurable κ :=
    TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_const_toMeasure η
      hη.measurable_directing
  have hdis : P.map Φ = P.bind κ := by
    simpa [blockLaw_def, Φ, κ] using hmixed.blockLaw_eq_mixture k hk
  let H : (Fin 2 → ℝ) → ℝ≥0∞ := fun z ↦ h (MeasurableEquiv.finTwoArrow z)
  have hH : Measurable H := hh.comp MeasurableEquiv.finTwoArrow.measurable
  have hlin : ∫⁻ z, H z ∂(P.map Φ) = ∫⁻ z, H z ∂(P.bind κ) := by rw [hdis]
  rw [lintegral_map' hH.aemeasurable hΦ, Measure.lintegral_bind hκ.aemeasurable hH.aemeasurable]
    at hlin
  have hLHS : (fun ω ↦ H (Φ ω)) = fun ω ↦ h (X 0 ω, X 1 ω) := by
    ext ω
    rfl
  rw [hLHS] at hlin
  refine hlin.trans (lintegral_congr fun ω ↦ ?_)
  dsimp [κ, H]
  exact (measurePreserving_finTwoArrow (η ω : Measure ℝ)).lintegral_comp_emb
    MeasurableEquiv.finTwoArrow.measurableEmbedding h

/-- Under `ConditionallyIIDWith P X η` and `HasLaw (X 0) (gaussianReal 0 1) P`, the second moment of
the pairwise difference $X_0 - X_1$ disintegrates as $2\,\mathbb{E}[\mathrm{condVar}\,\eta]$. -/
theorem integral_sub_sq_eq_two_mul_integral_condVar
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    {η : Ω → ProbabilityMeasure ℝ}
    (hη : ConditionallyIIDWith P X η) (hX0 : HasLaw (X 0) (gaussianReal 0 1) P) :
    ∫ ω, (X 0 ω - X 1 ω) ^ 2 ∂P = 2 * ∫ ω, condVar η ω ∂P := by
  have := hX0.isProbabilityMeasure
  have hsub_meas : AEStronglyMeasurable (fun ω ↦ (X 0 ω - X 1 ω) ^ 2) P :=
    (((hη.aemeasurable 0).sub (hη.aemeasurable 1)).pow_const 2).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ sq_nonneg _) hsub_meas]
  have hpair := conditionallyIIDWith_lintegral_pair hη
    (h := fun p : ℝ × ℝ ↦ ENNReal.ofReal ((p.1 - p.2) ^ 2))
    (((measurable_fst.sub measurable_snd).pow_const 2).ennreal_ofReal)
  rw [hpair]
  have hae : (fun ω ↦ ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((p.1 - p.2) ^ 2)
        ∂((η ω : Measure ℝ).prod (η ω : Measure ℝ))) =ᵐ[P]
      fun ω ↦ ENNReal.ofReal (2 * condVar η ω) := by
    filter_upwards [ae_memLp_four_directing hη hX0] with ω hω
    have hlp2 : MemLp id 2 (η ω : Measure ℝ) := hω.mono_exponent (by norm_num)
    have hint : Integrable (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2)
        ((η ω : Measure ℝ).prod (η ω : Measure ℝ)) :=
      ((hlp2.comp_fst _).sub (hlp2.comp_snd _)).integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun p ↦ sq_nonneg _),
      integral_prod_sub_sq_eq hlp2, condVar_apply]
  rw [lintegral_congr_ae hae]
  have h2V_int : Integrable (fun ω ↦ 2 * condVar η ω) P := (integrable_condVar hη hX0).const_mul 2
  have h2V_nn : ∀ ω, 0 ≤ 2 * condVar η ω := fun ω ↦ mul_nonneg zero_le_two (variance_nonneg _ _)
  rw [← ofReal_integral_eq_lintegral_ofReal h2V_int (ae_of_all _ h2V_nn),
    ENNReal.toReal_ofReal (integral_nonneg h2V_nn), integral_const_mul]

/-- **Fourth-moment disintegration of pairwise differences**: under `ConditionallyIIDWith P X η` and
`HasLaw (X 0) (gaussianReal 0 1) P`,
$\mathbb{E}[(X_0 - X_1)^4] = 12\,\mathbb{E}[(\mathrm{condVar}\,\eta)^2]
+ 2\,\mathbb{E}[\mathrm{condFourthCumulant}\,\eta]$. -/
theorem integral_sub_pow_four_eq_condVar_sq_add_condFourthCumulant
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    {η : Ω → ProbabilityMeasure ℝ}
    (hη : ConditionallyIIDWith P X η) (hX0 : HasLaw (X 0) (gaussianReal 0 1) P) :
    ∫ ω, (X 0 ω - X 1 ω) ^ 4 ∂P =
      12 * (∫ ω, (condVar η ω) ^ 2 ∂P) + 2 * (∫ ω, condFourthCumulant η ω ∂P) := by
  have := hX0.isProbabilityMeasure
  have hsub_meas : AEStronglyMeasurable (fun ω ↦ (X 0 ω - X 1 ω) ^ 4) P :=
    (((hη.aemeasurable 0).sub (hη.aemeasurable 1)).pow_const 4).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ by positivity) hsub_meas]
  have hpair := conditionallyIIDWith_lintegral_pair hη
    (h := fun p : ℝ × ℝ ↦ ENNReal.ofReal ((p.1 - p.2) ^ 4))
    (((measurable_fst.sub measurable_snd).pow_const 4).ennreal_ofReal)
  rw [hpair]
  let rhs : Ω → ℝ := fun ω ↦ 12 * (condVar η ω) ^ 2 + 2 * condFourthCumulant η ω
  have hrhs_nn : 0 ≤ᵐ[P] rhs := by
    filter_upwards [ae_memLp_four_directing hη hX0] with ω hω
    change 0 ≤ 12 * (condVar η ω) ^ 2 + 2 * condFourthCumulant η ω
    rw [condVar_apply, condFourthCumulant_apply, ← integral_prod_sub_pow_four_eq hω]
    exact integral_nonneg fun p ↦ by positivity
  have hae : (fun ω ↦ ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((p.1 - p.2) ^ 4)
        ∂((η ω : Measure ℝ).prod (η ω : Measure ℝ))) =ᵐ[P]
      fun ω ↦ ENNReal.ofReal (rhs ω) := by
    filter_upwards [ae_memLp_four_directing hη hX0] with ω hω
    have hint : Integrable (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 4)
        ((η ω : Measure ℝ).prod (η ω : Measure ℝ)) :=
      integrable_pow_four_of_memLp_four ((hω.comp_fst _).sub (hω.comp_snd _))
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun p ↦ by positivity),
      integral_prod_sub_pow_four_eq hω]
    rfl
  rw [lintegral_congr_ae hae]
  have hV2_int := (integrable_condVar_sq hη hX0).const_mul 12
  have hK_int := (integrable_condFourthCumulant hη hX0).const_mul 2
  have hrhs_int : Integrable rhs P := hV2_int.add hK_int
  rw [← ofReal_integral_eq_lintegral_ofReal hrhs_int hrhs_nn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hrhs_nn)]
  dsimp [rhs]
  rw [integral_add hV2_int hK_int, integral_const_mul, integral_const_mul]

end ConditionalDisintegration

/-! ### 2. Variance and fourth-cumulant rigidity under infinite divisibility -/

section VarianceCumulantRigidity

/-- Under `ConditionallyIIDWith P X η` and `HasEquicorrGaussianLaw (fun i : Fin 2 ↦ X i) ρ P`, the
expected conditional variance equals $1 - \rho$. -/
theorem integral_condVar_eq_one_sub
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    {η : Ω → ProbabilityMeasure ℝ} {ρ : ℝ}
    (hη : ConditionallyIIDWith P X η)
    (h2 : HasEquicorrGaussianLaw (fun i : Fin 2 ↦ X i) ρ P) :
    ∫ ω, condVar η ω ∂P = 1 - ρ := by
  have hρ1 : ρ ≤ 1 := h2.le_one_of_two_le (by decide)
  have hsub := h2.hasLaw_sub (i := 0) (j := 1) (by decide)
  have hsub_sq : ∫ ω, (X 0 ω - X 1 ω) ^ 2 ∂P = 2 * (1 - ρ) := by
    have hcomp : ∫ ω, (X 0 ω - X 1 ω) ^ 2 ∂P =
        ∫ x, x ^ 2 ∂gaussianReal 0 (2 * (1 - ρ)).toNNReal := by
      simpa only [Function.comp_def, Fin.val_zero, Fin.val_one] using
        hsub.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
    rw [hcomp, integral_sq_gaussianReal_zero, Real.coe_toNNReal _ (by linarith)]
  have hdis := integral_sub_sq_eq_two_mul_integral_condVar hη (h2.hasLaw_coord 0)
  linarith

/-- Variance-fluctuation identity for `condVar η`: under `ConditionallyIIDWith P X η` and
`HasEquicorrGaussianLaw (fun i : Fin 2 ↦ X i) ρ P`,
$\mathbb{E}[(\mathrm{condVar}\,\eta - (1 - \rho))^2] = \mathbb{E}[(\mathrm{condVar}\,\eta)^2]
- (1 - \rho)^2$. -/
theorem integral_condVar_sub_sq_eq_sub
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    {η : Ω → ProbabilityMeasure ℝ} {ρ : ℝ}
    (hη : ConditionallyIIDWith P X η)
    (h2 : HasEquicorrGaussianLaw (fun i : Fin 2 ↦ X i) ρ P) :
    ∫ ω, (condVar η ω - (1 - ρ)) ^ 2 ∂P = (∫ ω, (condVar η ω) ^ 2 ∂P) - (1 - ρ) ^ 2 := by
  have := h2.isProbabilityMeasure
  have hX0 := h2.hasLaw_coord 0
  have hV_int : Integrable (condVar η) P := integrable_condVar hη hX0
  have hV2_int : Integrable (fun ω ↦ (condVar η ω) ^ 2) P := integrable_condVar_sq hη hX0
  have h12 : Integrable (fun ω ↦ (condVar η ω) ^ 2 - 2 * (1 - ρ) * condVar η ω) P :=
    hV2_int.sub (hV_int.const_mul _)
  have hpt : (fun ω ↦ (condVar η ω - (1 - ρ)) ^ 2) =
      fun ω ↦ ((condVar η ω) ^ 2 - 2 * (1 - ρ) * condVar η ω) + (1 - ρ) ^ 2 := by
    ext ω
    ring
  rw [hpt, integral_add h12 (integrable_const _), integral_sub hV2_int (hV_int.const_mul _),
    integral_const_mul, integral_const, probReal_univ, one_smul, integral_condVar_eq_one_sub hη h2]
  ring

/-- **Conditional variance and fourth-cumulant rigidity**: if $X$ is conditionally independent and
identically distributed given an almost surely infinitely divisible directing measure $\eta$ and
$(X_0, X_1)$ is a centered bivariate Gaussian vector with covariance `equicorrMatrix 2 ρ`, then
almost surely $\kappa_4(\eta) = 0$ and $\mathrm{Var}_\eta(\mathrm{id}) = 1 - \rho$. -/
theorem condFourthCumulant_ae_eq_zero_and_condVar_ae_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    {η : Ω → ProbabilityMeasure ℝ} {ρ : ℝ}
    (hη : ConditionallyIIDWith P X η)
    (hid : ∀ᵐ ω ∂P, IsInfinitelyDivisible (η ω : Measure ℝ))
    (h2 : HasEquicorrGaussianLaw (fun i : Fin 2 ↦ X i) ρ P) :
    (condFourthCumulant η =ᵐ[P] 0) ∧ (condVar η =ᵐ[P] fun _ ↦ 1 - ρ) := by
  have := h2.isProbabilityMeasure
  have hρ1 : ρ ≤ 1 := h2.le_one_of_two_le (by decide)
  have hX0 := h2.hasLaw_coord 0
  have hL4 : ∀ᵐ ω ∂P, MemLp id 4 (η ω : Measure ℝ) := ae_memLp_four_directing hη hX0
  have hsub := h2.hasLaw_sub (i := 0) (j := 1) (by decide)
  have hsub_four : ∫ ω, (X 0 ω - X 1 ω) ^ 4 ∂P = 12 * (1 - ρ) ^ 2 := by
    have hcomp : ∫ ω, (X 0 ω - X 1 ω) ^ 4 ∂P =
        ∫ x, x ^ 4 ∂gaussianReal 0 (2 * (1 - ρ)).toNNReal := by
      simpa only [Function.comp_def, Fin.val_zero, Fin.val_one] using
        hsub.integral_comp (f := fun x : ℝ ↦ x ^ 4) (by fun_prop)
    rw [hcomp, integral_pow_four_gaussianReal_zero, Real.coe_toNNReal _ (by linarith)]
    ring
  have hdis4 := integral_sub_pow_four_eq_condVar_sq_add_condFourthCumulant hη hX0
  have hdev := integral_condVar_sub_sq_eq_sub hη h2
  have hsum_zero :
      12 * (∫ ω, (condVar η ω - (1 - ρ)) ^ 2 ∂P) + 2 * (∫ ω, condFourthCumulant η ω ∂P) = 0 := by
    linarith
  have hK_nn : 0 ≤ᵐ[P] condFourthCumulant η := by
    filter_upwards [hid, hL4] with ω hω_id hω_4
    exact fourthCumulant_nonneg_of_isInfinitelyDivisible hω_id hω_4
  have hdev_nn : 0 ≤ ∫ ω, (condVar η ω - (1 - ρ)) ^ 2 ∂P :=
    integral_nonneg fun ω ↦ sq_nonneg _
  have hK_int_nn : 0 ≤ ∫ ω, condFourthCumulant η ω ∂P := integral_nonneg_of_ae hK_nn
  have hK_int_zero : ∫ ω, condFourthCumulant η ω ∂P = 0 := by linarith
  have hdev_int_zero : ∫ ω, (condVar η ω - (1 - ρ)) ^ 2 ∂P = 0 := by linarith
  have hK_int : Integrable (condFourthCumulant η) P := integrable_condFourthCumulant hη hX0
  have hdev_int : Integrable (fun ω ↦ (condVar η ω - (1 - ρ)) ^ 2) P := by
    have hV_int := integrable_condVar hη hX0
    have hV2_int := integrable_condVar_sq hη hX0
    have hpt : (fun ω ↦ (condVar η ω - (1 - ρ)) ^ 2) =
        fun ω ↦ ((condVar η ω) ^ 2 - 2 * (1 - ρ) * condVar η ω) + (1 - ρ) ^ 2 := by
      ext ω
      ring
    rw [hpt]
    exact (hV2_int.sub (hV_int.const_mul _)).add (integrable_const _)
  have hK_ae : condFourthCumulant η =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hK_nn hK_int).mp hK_int_zero
  have hdev_ae : (fun ω ↦ (condVar η ω - (1 - ρ)) ^ 2) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg _) hdev_int).mp hdev_int_zero
  refine ⟨hK_ae, ?_⟩
  filter_upwards [hdev_ae] with ω hω
  change (condVar η ω - (1 - ρ)) ^ 2 = 0 at hω
  linarith [sq_eq_zero_iff.mp hω]

/-- Under `ConditionallyIIDWith P X η`, almost sure infinite divisibility of $\eta$, and
`HasEquicorrGaussianLaw (fun i : Fin 2 ↦ X i) ρ P`, the directing measure $\eta_\omega$ almost
surely equals `gaussianReal (condMean η ω) (1 - ρ).toNNReal`. -/
theorem directing_ae_eq_gaussianReal_of_twoPoint_gaussian_of_infinitelyDivisible
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    {η : Ω → ProbabilityMeasure ℝ} {ρ : ℝ}
    (hη : ConditionallyIIDWith P X η)
    (hid : ∀ᵐ ω ∂P, IsInfinitelyDivisible (η ω : Measure ℝ))
    (h2 : HasEquicorrGaussianLaw (fun i : Fin 2 ↦ X i) ρ P) :
    ∀ᵐ ω ∂P, (η ω : Measure ℝ) = gaussianReal (condMean η ω) (1 - ρ).toNNReal := by
  have hL4 : ∀ᵐ ω ∂P, MemLp id 4 (η ω : Measure ℝ) := ae_memLp_four_directing hη (h2.hasLaw_coord 0)
  obtain ⟨hK_ae, hV_ae⟩ := condFourthCumulant_ae_eq_zero_and_condVar_ae_eq hη hid h2
  filter_upwards [hid, hL4, hK_ae, hV_ae] with ω hω_id hω_4 hω_K hω_V
  have hk4 : fourthCumulant (η ω : Measure ℝ) = 0 := hω_K
  have hgauss := eq_gaussianReal_of_fourthCumulant_eq_zero hω_id hω_4 hk4
  have hv : Var[id; (η ω : Measure ℝ)] = 1 - ρ := hω_V
  rw [hgauss, ← condMean_apply, hv]

/-- Characteristic function of `condMean η`: under `ConditionallyIIDWith P X η`, almost sure
infinite divisibility of $\eta$, and `HasEquicorrGaussianLaw (fun i : Fin 2 ↦ X i) ρ P`,
$\mathbb{E}[\exp(i t M)] = \exp(-\rho t^2 / 2)$ for all $t \in \mathbb{R}$. -/
theorem integral_exp_condMean_mul_I
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    {η : Ω → ProbabilityMeasure ℝ} {ρ : ℝ}
    (hη : ConditionallyIIDWith P X η)
    (hid : ∀ᵐ ω ∂P, IsInfinitelyDivisible (η ω : Measure ℝ))
    (h2 : HasEquicorrGaussianLaw (fun i : Fin 2 ↦ X i) ρ P) (t : ℝ) :
    ∫ ω, Complex.exp ((t * condMean η ω : ℝ) * Complex.I) ∂P =
      Complex.exp ((-(ρ * t ^ 2 / 2) : ℝ) : ℂ) := by
  have := h2.isProbabilityMeasure
  have hρ1 : ρ ≤ 1 := h2.le_one_of_two_le (by decide)
  have h1ρ_nn : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1
  have hinj1 : Function.Injective (fun _ : Fin 1 ↦ 0) := fun a b _ ↦ Subsingleton.elim a b
  have hcs := conditionallyIIDWith_charFun_sum hη hinj1 (fun _ : Fin 1 ↦ t)
  simp only [Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Finset.prod_singleton] at hcs
  have hX0 := h2.hasLaw_coord 0
  have hLHS : ∫ ω, Complex.exp ((t * X 0 ω : ℝ) * Complex.I) ∂P =
      Complex.exp ((-(t ^ 2 / 2) : ℝ) : ℂ) := by
    have hmap : ∫ ω, Complex.exp ((t * X 0 ω : ℝ) * Complex.I) ∂P =
        charFun (gaussianReal 0 1) t := by
      rw [← hX0.map_eq, charFun_apply_real, integral_map hX0.aemeasurable (by fun_prop)]
      simp [Complex.ofReal_mul]
    rw [hmap, charFun_gaussianReal]
    congr 1
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one,
      one_mul, zero_sub]
    push_cast
    ring
  have hdir := directing_ae_eq_gaussianReal_of_twoPoint_gaussian_of_infinitelyDivisible hη hid h2
  let c : ℂ := Complex.exp ((-((1 - ρ) * t ^ 2 / 2) : ℝ) : ℂ)
  let cinv : ℂ := Complex.exp ((((1 - ρ) * t ^ 2 / 2) : ℝ) : ℂ)
  have hae_char : (fun ω ↦ charFun (η ω : Measure ℝ) t) =ᵐ[P]
      fun ω ↦ Complex.exp ((t * condMean η ω : ℝ) * Complex.I) * c := by
    filter_upwards [hdir] with ω hω
    rw [hω, charFun_gaussianReal, Real.coe_toNNReal _ h1ρ_nn]
    dsimp [c]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hLHS, integral_congr_ae hae_char, integral_mul_const] at hcs
  calc
    ∫ ω, Complex.exp ((t * condMean η ω : ℝ) * Complex.I) ∂P
        = (∫ ω, Complex.exp ((t * condMean η ω : ℝ) * Complex.I) ∂P) * (c * cinv) := by
          have hmul1 : c * cinv = 1 := by
            dsimp [c, cinv]
            rw [← Complex.exp_add]
            simp
          rw [hmul1, mul_one]
    _ = ((∫ ω, Complex.exp ((t * condMean η ω : ℝ) * Complex.I) ∂P) * c) * cinv :=
          (mul_assoc _ _ _).symm
    _ = Complex.exp ((-(t ^ 2 / 2) : ℝ) : ℂ) * cinv := by rw [← hcs]
    _ = Complex.exp ((-(ρ * t ^ 2 / 2) : ℝ) : ℂ) := by
          dsimp [cinv]
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring

end VarianceCumulantRigidity

/-! ### 3. Gaussian directing representation and main two-point rigidity theorems -/

section MainTheorem

/-- **Gaussian directing-measure decomposition under infinite divisibility**: if $X$ is
conditionally independent and identically distributed given an almost surely infinitely divisible
directing measure $\eta$, and $(X_0, X_1)$ is a centered bivariate Gaussian vector with covariance
`equicorrMatrix 2 ρ`, then `condMean η` has centered Gaussian law `gaussianReal 0 ρ.toNNReal` and
almost surely $\eta_\omega = \delta_{\mathrm{condMean}\,\eta\,\omega} \ast \gamma_{1-\rho}$. -/
theorem exists_gaussian_directing_of_twoPoint_gaussian_of_infinitelyDivisible
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    {η : Ω → ProbabilityMeasure ℝ} {ρ : ℝ}
    (hη : ConditionallyIIDWith P X η)
    (hid : ∀ᵐ ω ∂P, IsInfinitelyDivisible (η ω : Measure ℝ))
    (h2 : HasEquicorrGaussianLaw (fun i : Fin 2 ↦ X i) ρ P) :
    HasLaw (condMean η) (gaussianReal 0 ρ.toNNReal) P ∧
      ∀ᵐ ω ∂P,
        (η ω : Measure ℝ) = Measure.dirac (condMean η ω) ∗ gaussianReal 0 (1 - ρ).toNNReal := by
  have := h2.isProbabilityMeasure
  have hρ : ρ ∈ Set.Icc (0 : ℝ) 1 :=
    mem_Icc_of_exchangeable_of_hasEquicorrGaussianLaw hη.aemeasurable hη.exchangeable h2 (by decide)
  have hM_meas : Measurable (condMean η) := measurable_condMean hη.measurable_directing
  have hM_law : HasLaw (condMean η) (gaussianReal 0 ρ.toNNReal) P := by
    refine ⟨hM_meas.aemeasurable, Measure.ext_of_charFun <| funext fun t ↦ ?_⟩
    rw [charFun_apply_real, integral_map hM_meas.aemeasurable (by fun_prop)]
    have hexp :
        (fun ω ↦ Complex.exp ((t : ℂ) * (condMean η ω : ℂ) * Complex.I)) =
          fun ω ↦ Complex.exp ((t * condMean η ω : ℝ) * Complex.I) := by
      ext ω
      push_cast
      rfl
    rw [hexp, integral_exp_condMean_mul_I hη hid h2 t, charFun_gaussianReal,
      Real.coe_toNNReal _ hρ.1]
    congr 1
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
    push_cast
    ring
  have hdir := directing_ae_eq_gaussianReal_of_twoPoint_gaussian_of_infinitelyDivisible hη hid h2
  refine ⟨hM_law, ?_⟩
  filter_upwards [hdir] with ω hω
  rw [hω, dirac_conv_gaussianReal_zero]

/-- **Two-point Gaussian rigidity under almost sure infinite divisibility**: if $X$ is
conditionally independent and identically distributed given an almost surely infinitely divisible
directing measure $\eta$, and $(X_0, X_1)$ is a centered bivariate Gaussian vector with covariance
`equicorrMatrix 2 ρ`, then $X$ is a Gaussian process. -/
theorem isGaussianProcess_of_twoPoint_gaussian_of_infinitelyDivisible
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    {η : Ω → ProbabilityMeasure ℝ} {ρ : ℝ}
    (hη : ConditionallyIIDWith P X η)
    (hid : ∀ᵐ ω ∂P, IsInfinitelyDivisible (η ω : Measure ℝ))
    (h2 : HasEquicorrGaussianLaw (fun i : Fin 2 ↦ X i) ρ P) :
    IsGaussianProcess X P := by
  obtain ⟨hM, hrepr⟩ :=
    exists_gaussian_directing_of_twoPoint_gaussian_of_infinitelyDivisible hη hid h2
  exact isGaussianProcess_of_directing_eq_gaussianReal hη hM hrepr

/-- On a finite measure space, almost sure infinite divisibility of the de Finetti directing measure
of an exchangeable real sequence is independent of the choice of directing representative: one
directing measure is almost surely infinitely divisible if and only if every directing measure is
almost surely infinitely divisible. -/
theorem ae_isInfinitelyDivisible_directing_iff
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ i, AEMeasurable (X i) P) (hX_exch : Exchangeable P X) :
    (∃ η : Ω → ProbabilityMeasure ℝ,
      ConditionallyIIDWith P X η ∧ ∀ᵐ ω ∂P, IsInfinitelyDivisible (η ω : Measure ℝ)) ↔
      ∀ η : Ω → ProbabilityMeasure ℝ,
        ConditionallyIIDWith P X η → ∀ᵐ ω ∂P, IsInfinitelyDivisible (η ω : Measure ℝ) := by
  constructor
  · rintro ⟨η₀, hη₀, hid₀⟩ η hη
    have hae : η₀ =ᵐ[P] η := conditionallyIID_ae_unique hη₀ hη
    filter_upwards [hid₀, hae] with ω hω_id hω_eq
    rwa [← hω_eq]
  · intro hall
    obtain ⟨η, hη⟩ := (deFinetti hX_meas hX_exch).exists_directing
    exact ⟨η, hη, hall η hη⟩

/-- `Exchangeable` formulation of two-point Gaussian rigidity under almost sure infinite
divisibility: if $X$ is an infinite exchangeable real sequence whose de Finetti directing measure is
almost surely infinitely divisible and $(X_0, X_1)$ is a centered bivariate Gaussian vector with
covariance `equicorrMatrix 2 ρ`, then $X$ is a Gaussian process. -/
theorem isGaussianProcess_of_exchangeable_of_twoPoint_gaussian_of_infinitelyDivisible
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ} {ρ : ℝ}
    (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_exch : Exchangeable P X)
    (hid : ∀ η : Ω → ProbabilityMeasure ℝ,
      ConditionallyIIDWith P X η → ∀ᵐ ω ∂P, IsInfinitelyDivisible (η ω : Measure ℝ))
    (h2 : HasEquicorrGaussianLaw (fun i : Fin 2 ↦ X i) ρ P) :
    IsGaussianProcess X P := by
  have := h2.isProbabilityMeasure
  obtain ⟨η, hη⟩ := (deFinetti hX_meas hX_exch).exists_directing
  exact isGaussianProcess_of_twoPoint_gaussian_of_infinitelyDivisible hη (hid η hη) h2

/-- Intended-domain non-vacuity verification for
`isGaussianProcess_of_twoPoint_gaussian_of_infinitelyDivisible` and
`isGaussianProcess_of_exchangeable_of_twoPoint_gaussian_of_infinitelyDivisible` on the canonical
non-degenerate correlated sequence `correlatedProcess` at correlation $\rho = 1 / 2$. -/
theorem twoPointInfDiv_correlatedProcess_half :
    HasLaw (condMean (correlatedDirecting (1 / 2)))
        (gaussianReal 0 (1 / 2 : ℝ).toNNReal) (correlatedMeasure (1 / 2)) ∧
      IsGaussianProcess correlatedProcess (correlatedMeasure (1 / 2)) ∧
      cov[correlatedProcess 0, correlatedProcess 1; correlatedMeasure (1 / 2)] = 1 / 2 := by
  have h12 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hη := conditionallyIIDWith_correlatedProcess (1 / 2)
  have hid : ∀ᵐ ω ∂correlatedMeasure (1 / 2),
      IsInfinitelyDivisible (correlatedDirecting (1 / 2) ω : Measure ℝ) :=
    ae_of_all _ (isInfinitelyDivisible_correlatedDirecting (1 / 2))
  have h2 := hasEquicorrGaussianLaw_correlatedProcess h12 2
  have hdecomp :=
    exists_gaussian_directing_of_twoPoint_gaussian_of_infinitelyDivisible hη hid h2
  have hid_all : ∀ η : CorrelatedSample → ProbabilityMeasure ℝ,
      ConditionallyIIDWith (correlatedMeasure (1 / 2)) correlatedProcess η →
        ∀ᵐ ω ∂correlatedMeasure (1 / 2), IsInfinitelyDivisible (η ω : Measure ℝ) :=
    (ae_isInfinitelyDivisible_directing_iff hη.aemeasurable
      (exchangeable_correlatedProcess (1 / 2))).mp ⟨correlatedDirecting (1 / 2), hη, hid⟩
  have hGP := isGaussianProcess_of_exchangeable_of_twoPoint_gaussian_of_infinitelyDivisible
    hη.aemeasurable (exchangeable_correlatedProcess (1 / 2)) hid_all h2
  exact ⟨hdecomp.1, hGP, correlatedProcess_nondegenerate_half.1⟩

end MainTheorem

end Papers.arxiv_2606_18654
