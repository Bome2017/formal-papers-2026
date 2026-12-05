module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asger Waagepetersen, Asbjørn Risom, Niels
   Richard Hansen, Anton Rask Lundborg, "Outcome-adapted Automatic Debiased Machine Learning",
   arXiv:2607.03351 (v1), https://arxiv.org/abs/2607.03351v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03351.Basic
public import Papers.arxiv_2607_03351.CovariateRep
public import Papers.arxiv_2607_03351.UniformNotations
public import Papers.arxiv_2607_03351.UniformWLLN
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Independence.CondExp

/-!
# Sample-Split Outcome-Adapted AutoDML Setup, Assumptions 1–2, and Lemma 2

Formalizes Algorithm 1, Assumptions 1 and 2, the independence
conditional-expectation and product-disintegration bridges, and Lemma 2
of *Outcome-adapted Automatic Debiased Machine Learning* (`arXiv:2607.03351v1`), using only
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_03351.oaPsiHat`, `Papers.arxiv_2607_03351.oaVHat`: sample-split
  outcome-adapted AutoDML point and variance estimators (Algorithm 1).
- `Papers.arxiv_2607_03351.IsUniformMeanSqCont`: uniform mean-square continuity over $\mathcal{P}$
  (Assumption 1).
- `Papers.arxiv_2607_03351.AssumpAsymptotics`: sample-split data-generating model, regularity
  bounds, $D_1$-measurability, and nuisance convergence rates (Assumption 2).
- `Papers.arxiv_2607_03351.lemma_asymp_alt`: Lemma 2.

## Source correspondence

- `\label{alg:oa-autodml}`: `oaPsiHat`, `oaVHat`, `oaPsiHat_sub_eq_avg`, `oaVHat_eq_sum_sq_sub`.
- `\label{assump-mean-square continuity}`: `IsUniformMeanSqCont`, `IsUniformMeanSqCont.rep_bound`.
- `\label{assump-asymptotics}`: `AssumpAsymptotics`, `rGammaSqCondExp`, `rAlphaSqCondExp`.
- `\label{lemma-asymp_alt}`: `lemma_asymp_alt_moment`, `lemma_asymp_alt_rPhi_sq`,
  `lemma_asymp_alt_rPhi_mean`, `lemma_asymp_alt_var_lb`, `lemma_asymp_alt`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped MeasureTheory ProbabilityTheory ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2607_03351

/-! ### 1. Algorithm 1: Sample-Split Outcome-Adapted AutoDML Estimator -/

section AlgorithmOne

variable {𝒳 𝒵 ι : Type*}

/-- Sample-split outcome-adapted AutoDML point estimator $\hat{\psi}$ on evaluation fold
`I₂`. -/
@[expose] def oaPsiHat (MhHat : (𝒵 → ℝ) → (𝒵 → ℝ)) (I₂ : Finset ι) (hHat : 𝒳 → 𝒵)
    (gammaHat alphaHat : 𝒵 → ℝ) (sample : ι → 𝒳 × ℝ) : ℝ :=
  (I₂.card : ℝ)⁻¹ * ∑ i ∈ I₂,
    (MhHat gammaHat (hHat (sample i).1) +
      alphaHat (hHat (sample i).1) * ((sample i).2 - gammaHat (hHat (sample i).1)))

theorem oaPsiHat_def (MhHat : (𝒵 → ℝ) → (𝒵 → ℝ)) (I₂ : Finset ι) (hHat : 𝒳 → 𝒵)
    (gammaHat alphaHat : 𝒵 → ℝ) (sample : ι → 𝒳 × ℝ) :
    oaPsiHat MhHat I₂ hHat gammaHat alphaHat sample =
      (I₂.card : ℝ)⁻¹ * ∑ i ∈ I₂,
        (MhHat gammaHat (hHat (sample i).1) +
          alphaHat (hHat (sample i).1) * ((sample i).2 - gammaHat (hHat (sample i).1))) := by rfl

/-- Sample-split outcome-adapted AutoDML variance estimator $\hat{V}$ on evaluation fold `I₂`. -/
@[expose] def oaVHat (MhHat : (𝒵 → ℝ) → (𝒵 → ℝ)) (I₂ : Finset ι) (hHat : 𝒳 → 𝒵)
    (gammaHat alphaHat : 𝒵 → ℝ) (sample : ι → 𝒳 × ℝ) : ℝ :=
  let psiHat := oaPsiHat MhHat I₂ hHat gammaHat alphaHat sample
  (I₂.card : ℝ)⁻¹ * ∑ i ∈ I₂,
    (estimatingFn MhHat gammaHat alphaHat psiHat (hHat (sample i).1, (sample i).2)) ^ 2

theorem oaVHat_def (MhHat : (𝒵 → ℝ) → (𝒵 → ℝ)) (I₂ : Finset ι) (hHat : 𝒳 → 𝒵)
    (gammaHat alphaHat : 𝒵 → ℝ) (sample : ι → 𝒳 × ℝ) :
    oaVHat MhHat I₂ hHat gammaHat alphaHat sample =
      (I₂.card : ℝ)⁻¹ * ∑ i ∈ I₂,
        (estimatingFn MhHat gammaHat alphaHat
          (oaPsiHat MhHat I₂ hHat gammaHat alphaHat sample)
          (hHat (sample i).1, (sample i).2)) ^ 2 := by rfl

theorem oaVHat_nonneg (MhHat : (𝒵 → ℝ) → (𝒵 → ℝ)) (I₂ : Finset ι) (hHat : 𝒳 → 𝒵)
    (gammaHat alphaHat : 𝒵 → ℝ) (sample : ι → 𝒳 × ℝ) :
    0 ≤ oaVHat MhHat I₂ hHat gammaHat alphaHat sample :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Centering identity on a nonempty evaluation fold `I₂`. -/
theorem oaPsiHat_sub_eq_avg (MhHat : (𝒵 → ℝ) → (𝒵 → ℝ)) {I₂ : Finset ι}
    (hI₂ : I₂.Nonempty) (hHat : 𝒳 → 𝒵) (gammaHat alphaHat : 𝒵 → ℝ)
    (sample : ι → 𝒳 × ℝ) (ψ₀ : ℝ) :
    oaPsiHat MhHat I₂ hHat gammaHat alphaHat sample - ψ₀ =
      (I₂.card : ℝ)⁻¹ * ∑ i ∈ I₂,
        estimatingFn MhHat gammaHat alphaHat ψ₀ (hHat (sample i).1, (sample i).2) := by
  have hcard : (I₂.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hI₂.card_ne_zero
  simp only [oaPsiHat_def, estimatingFn_apply, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, mul_sub]
  linarith [inv_mul_cancel_left₀ hcard ψ₀]

/-- Variance decomposition identity on a nonempty evaluation fold `I₂`. -/
theorem oaVHat_eq_sum_sq_sub (MhHat : (𝒵 → ℝ) → (𝒵 → ℝ)) {I₂ : Finset ι}
    (hI₂ : I₂.Nonempty) (hHat : 𝒳 → 𝒵) (gammaHat alphaHat : 𝒵 → ℝ)
    (sample : ι → 𝒳 × ℝ) (γ₀ α₀ : 𝒵 → ℝ) (ψ₀ : ℝ) :
    let φ₀ : ι → ℝ := fun i ↦
      estimatingFn MhHat γ₀ α₀ ψ₀ (hHat (sample i).1, (sample i).2)
    let rφ : ι → ℝ := fun i ↦
      estimatingFn MhHat gammaHat alphaHat ψ₀ (hHat (sample i).1, (sample i).2) - φ₀ i
    let d := oaPsiHat MhHat I₂ hHat gammaHat alphaHat sample - ψ₀
    oaVHat MhHat I₂ hHat gammaHat alphaHat sample =
      ((I₂.card : ℝ)⁻¹ * ∑ i ∈ I₂, φ₀ i ^ 2) + ((I₂.card : ℝ)⁻¹ * ∑ i ∈ I₂, rφ i ^ 2) +
        2 * ((I₂.card : ℝ)⁻¹ * ∑ i ∈ I₂, rφ i * φ₀ i) - d ^ 2 := by
  intro φ₀ rφ d
  have hcard : (I₂.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hI₂.card_ne_zero
  have hd_eq : (I₂.card : ℝ)⁻¹ * ∑ i ∈ I₂, (φ₀ i + rφ i) = d := by
    have hsum : ∀ i ∈ I₂, φ₀ i + rφ i =
        estimatingFn MhHat gammaHat alphaHat ψ₀ (hHat (sample i).1, (sample i).2) :=
      fun i _ ↦ by simp only [rφ]; ring
    rw [Finset.sum_congr rfl hsum]
    exact (oaPsiHat_sub_eq_avg MhHat hI₂ hHat gammaHat alphaHat sample ψ₀).symm
  have h_term : ∀ i ∈ I₂,
      (estimatingFn MhHat gammaHat alphaHat
        (oaPsiHat MhHat I₂ hHat gammaHat alphaHat sample)
        (hHat (sample i).1, (sample i).2)) ^ 2 =
      ((φ₀ i ^ 2 + rφ i ^ 2 + 2 * (rφ i * φ₀ i)) - 2 * d * (φ₀ i + rφ i)) + d ^ 2 := by
    intro i _
    have hlin : estimatingFn MhHat gammaHat alphaHat
        (oaPsiHat MhHat I₂ hHat gammaHat alphaHat sample)
        (hHat (sample i).1, (sample i).2) = (φ₀ i + rφ i) - d := by
      simp only [estimatingFn_apply, φ₀, rφ, d]; ring
    rw [hlin]; ring
  have hsum_mid : ∑ i ∈ I₂, ((φ₀ i ^ 2 + rφ i ^ 2 + 2 * (rφ i * φ₀ i)) -
      2 * d * (φ₀ i + rφ i) + d ^ 2) =
      ∑ i ∈ I₂, φ₀ i ^ 2 + ∑ i ∈ I₂, rφ i ^ 2 + 2 * ∑ i ∈ I₂, rφ i * φ₀ i -
        2 * d * ∑ i ∈ I₂, (φ₀ i + rφ i) + (I₂.card : ℝ) * d ^ 2 := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
  rw [oaVHat_def, Finset.sum_congr rfl h_term, hsum_mid]
  have hd_sum : (I₂.card : ℝ)⁻¹ * (2 * d * ∑ i ∈ I₂, (φ₀ i + rφ i)) = 2 * d ^ 2 := by
    calc (I₂.card : ℝ)⁻¹ * (2 * d * ∑ i ∈ I₂, (φ₀ i + rφ i))
        = 2 * d * ((I₂.card : ℝ)⁻¹ * ∑ i ∈ I₂, (φ₀ i + rφ i)) := by ring
      _ = 2 * d * d := by rw [hd_eq]
      _ = 2 * d ^ 2 := by ring
  simp only [mul_add, mul_sub]
  rw [hd_sum, inv_mul_cancel_left₀ hcard]; ring

end AlgorithmOne

/-! ### 2. Assumption 1: Uniform Mean-Square Continuity -/

section UniformMeanSquareContinuity

variable {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]

/-- Uniform mean-square continuity of `M` across `calP`. -/
def IsUniformMeanSqCont (calP : Set (Measure (𝒳 × ℝ))) (M : (𝒳 → ℝ) → (𝒳 → ℝ)) : Prop :=
  ∃ κ > (0 : ℝ), ∀ P ∈ calP, ∀ ν : 𝒳 → ℝ, Measurable ν → MemLp ν 2 (marginalX P) →
    MemLp (M ν) 2 (marginalX P) ∧
      ∫ x, (M ν x) ^ 2 ∂(marginalX P) ≤ κ * ∫ x, (ν x) ^ 2 ∂(marginalX P)

theorem isUniformMeanSqCont_def (calP : Set (Measure (𝒳 × ℝ))) (M : (𝒳 → ℝ) → (𝒳 → ℝ)) :
    IsUniformMeanSqCont calP M ↔
      ∃ κ > (0 : ℝ), ∀ P ∈ calP, ∀ ν : 𝒳 → ℝ, Measurable ν → MemLp ν 2 (marginalX P) →
        MemLp (M ν) 2 (marginalX P) ∧
          ∫ x, (M ν x) ^ 2 ∂(marginalX P) ≤ κ * ∫ x, (ν x) ^ 2 ∂(marginalX P) := Iff.rfl

/-- Pushforward uniform mean-square continuity along a permissible representation `(h, Mh)`. -/
theorem IsUniformMeanSqCont.rep_bound {calP : Set (Measure (𝒳 × ℝ))}
    {M : (𝒳 → ℝ) → (𝒳 → ℝ)} (hM : IsUniformMeanSqCont calP M) :
    ∃ κ > (0 : ℝ), ∀ P ∈ calP, ∀ {h : 𝒳 → 𝒵} {Mh : (𝒵 → ℝ) → (𝒵 → ℝ)},
      IsPermissibleRep M h Mh → ∀ η : 𝒵 → ℝ, Measurable η →
      MemLp η 2 (marginalX (pushMeasure h P)) →
      MemLp (Mh η) 2 (marginalX (pushMeasure h P)) ∧
        ∫ p : 𝒳 × ℝ, (Mh η (h p.1)) ^ 2 ∂P ≤ κ * ∫ p : 𝒳 × ℝ, (η (h p.1)) ^ 2 ∂P := by
  obtain ⟨κ, hκ0, hκ⟩ := hM
  refine ⟨κ, hκ0, fun P hP h Mh hrep η hηm hη ↦ ?_⟩
  have hh := hrep.measurable_h
  obtain ⟨_, hM_le⟩ := hκ P hP (η ∘ h) (hηm.comp hh)
    ((memLp_marginalX_pushMeasure_iff hh hηm.aestronglyMeasurable).mp hη)
  have hcomp : Mh η ∘ h = M (η ∘ h) := funext fun x ↦ hrep.comp_apply hηm x
  have hMm : Measurable (M (η ∘ h)) := hcomp ▸ (hrep.measurable_map hηm).comp hh
  refine ⟨(memLp_marginalX_pushMeasure_iff hh
    (hrep.measurable_map hηm).aestronglyMeasurable).mpr (by rwa [hcomp]), ?_⟩
  have heq : (fun p : 𝒳 × ℝ ↦ (Mh η (h p.1)) ^ 2) = fun p ↦ (M (η ∘ h) p.1) ^ 2 :=
    funext fun p ↦ by rw [hrep.comp_apply hηm p.1]
  have hLHS : ∫ p : 𝒳 × ℝ, (Mh η (h p.1)) ^ 2 ∂P = ∫ x, (M (η ∘ h) x) ^ 2 ∂(marginalX P) := by
    rw [heq, marginalX_def]
    exact (integral_map measurable_fst.aemeasurable
      (hMm.pow_const 2).aestronglyMeasurable).symm
  have hRHS : ∫ p : 𝒳 × ℝ, (η (h p.1)) ^ 2 ∂P = ∫ x, ((η ∘ h) x) ^ 2 ∂(marginalX P) := by
    rw [marginalX_def]
    exact (integral_map measurable_fst.aemeasurable
      ((hηm.comp hh).pow_const 2).aestronglyMeasurable).symm
  rw [hLHS, hRHS]; exact hM_le

end UniformMeanSquareContinuity

/-! ### 3. Conditional Expectation Quantities, Bridges, and Assumption 2 -/

section ConditionalQuantities

variable {𝒳 𝒵 H Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]

/-- Conditional target functional $\psi_{\hat{h}}(P)$ given `D₁`. -/
def condRepFunctional (rep : H → 𝒳 → 𝒵) (repOp : H → (𝒵 → ℝ) → (𝒵 → ℝ))
    (hHat : Ω → H) (P : Measure (𝒳 × ℝ)) (ω : Ω) : ℝ := by
  classical
  exact if _ : IsFiniteMeasure P then repFunctional (repOp (hHat ω)) (rep (hHat ω)) P else 0

@[simp]
theorem condRepFunctional_apply (rep : H → 𝒳 → 𝒵) (repOp : H → (𝒵 → ℝ) → (𝒵 → ℝ))
    (hHat : Ω → H) (P : Measure (𝒳 × ℝ)) [hfin : IsFiniteMeasure P] (ω : Ω) :
    condRepFunctional rep repOp hHat P ω = repFunctional (repOp (hHat ω)) (rep (hHat ω)) P := by
  simp [condRepFunctional, hfin]

/-- Conditional asymptotic variance $V_{\hat{h},P}$ given `D₁`. -/
def condAsymptoticVarRep (calP : Set (Measure (𝒳 × ℝ))) (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [IsAutoDMLOperator calP M] (rep : H → 𝒳 → 𝒵) (repOp : H → (𝒵 → ℝ) → (𝒵 → ℝ))
    (hHat : Ω → H) (P : Measure (𝒳 × ℝ)) (ω : Ω) : ℝ := by
  classical
  exact if hP : P ∈ calP then
    if hprob : IsProbabilityMeasure P then
      asymptoticVarRep M (repOp (hHat ω)) (rep (hHat ω)) hP hprob
    else 0
  else 0

@[simp]
theorem condAsymptoticVarRep_of_mem (calP : Set (Measure (𝒳 × ℝ))) (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [IsAutoDMLOperator calP M] (rep : H → 𝒳 → 𝒵) (repOp : H → (𝒵 → ℝ) → (𝒵 → ℝ))
    (hHat : Ω → H) {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP) (hprob : IsProbabilityMeasure P)
    (ω : Ω) : condAsymptoticVarRep calP M rep repOp hHat P ω =
      asymptoticVarRep M (repOp (hHat ω)) (rep (hHat ω)) hP hprob := by
  simp [condAsymptoticVarRep, hP, hprob]

/-- Conditional $L^2$ error of the outcome regression estimator given `D₁`. -/
def rGammaSqCondExp (rep : H → 𝒳 → 𝒵) (hHat : Ω → H) (gammaHat : Ω → 𝒵 → ℝ)
    (P : Measure (𝒳 × ℝ)) (ω : Ω) : ℝ := by
  classical
  exact if _ : IsFiniteMeasure P then
    ∫ p : 𝒳 × ℝ,
      (gammaHat ω (rep (hHat ω) p.1) - gammaRep P (rep (hHat ω)) (rep (hHat ω) p.1)) ^ 2 ∂P
  else 0

@[simp]
theorem rGammaSqCondExp_of_isFinite (rep : H → 𝒳 → 𝒵) (hHat : Ω → H)
    (gammaHat : Ω → 𝒵 → ℝ) (P : Measure (𝒳 × ℝ)) [hfin : IsFiniteMeasure P] (ω : Ω) :
    rGammaSqCondExp rep hHat gammaHat P ω =
      ∫ p : 𝒳 × ℝ,
        (gammaHat ω (rep (hHat ω) p.1) - gammaRep P (rep (hHat ω)) (rep (hHat ω) p.1)) ^ 2 ∂P := by
  simp [rGammaSqCondExp, hfin]

theorem rGammaSqCondExp_nonneg (rep : H → 𝒳 → 𝒵) (hHat : Ω → H) (gammaHat : Ω → 𝒵 → ℝ)
    (P : Measure (𝒳 × ℝ)) (ω : Ω) : 0 ≤ rGammaSqCondExp rep hHat gammaHat P ω := by
  by_cases hfin : IsFiniteMeasure P
  · simp only [rGammaSqCondExp_of_isFinite]; exact integral_nonneg fun _ ↦ sq_nonneg _
  · simp [rGammaSqCondExp, hfin]

/-- Conditional $L^2$ error of the Riesz representer estimator given `D₁`. -/
def rAlphaSqCondExp (calP : Set (Measure (𝒳 × ℝ))) (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [IsAutoDMLOperator calP M] (rep : H → 𝒳 → 𝒵) (hHat : Ω → H)
    (alphaHat : Ω → 𝒵 → ℝ) (P : Measure (𝒳 × ℝ)) (ω : Ω) : ℝ := by
  classical
  exact if hP : P ∈ calP then
    if hprob : IsProbabilityMeasure P then
      ∫ p : 𝒳 × ℝ,
        (alphaHat ω (rep (hHat ω) p.1) -
          alphaRep M hP hprob (rep (hHat ω)) (rep (hHat ω) p.1)) ^ 2 ∂P
    else 0
  else 0

@[simp]
theorem rAlphaSqCondExp_of_mem (calP : Set (Measure (𝒳 × ℝ))) (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [IsAutoDMLOperator calP M] (rep : H → 𝒳 → 𝒵) (hHat : Ω → H) (alphaHat : Ω → 𝒵 → ℝ)
    {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP) (hprob : IsProbabilityMeasure P) (ω : Ω) :
    rAlphaSqCondExp calP M rep hHat alphaHat P ω =
      ∫ p : 𝒳 × ℝ,
        (alphaHat ω (rep (hHat ω) p.1) -
          alphaRep M hP hprob (rep (hHat ω)) (rep (hHat ω) p.1)) ^ 2 ∂P := by
  simp [rAlphaSqCondExp, hP, hprob]

theorem rAlphaSqCondExp_nonneg (calP : Set (Measure (𝒳 × ℝ))) (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [IsAutoDMLOperator calP M] (rep : H → 𝒳 → 𝒵) (hHat : Ω → H) (alphaHat : Ω → 𝒵 → ℝ)
    (P : Measure (𝒳 × ℝ)) (ω : Ω) : 0 ≤ rAlphaSqCondExp calP M rep hHat alphaHat P ω := by
  by_cases hP : P ∈ calP
  · by_cases hprob : IsProbabilityMeasure P
    · simp only [rAlphaSqCondExp_of_mem calP M rep hHat alphaHat hP hprob]
      exact integral_nonneg fun _ ↦ sq_nonneg _
    · simp [rAlphaSqCondExp, hP, hprob]
  · simp [rAlphaSqCondExp, hP]

/-- Estimating-function residual $r_\varphi(\hat{Z}, Y)$ from Appendix A.3. -/
def rPhi (calP : Set (Measure (𝒳 × ℝ))) (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [IsAutoDMLOperator calP M] (rep : H → 𝒳 → 𝒵) (repOp : H → (𝒵 → ℝ) → (𝒵 → ℝ))
    (hHat : Ω → H) (gammaHat alphaHat : Ω → 𝒵 → ℝ) (P : Measure (𝒳 × ℝ))
    (ω : Ω) (p : 𝒳 × ℝ) : ℝ := by
  classical
  exact if hP : P ∈ calP then
    if hprob : IsProbabilityMeasure P then
      let h := rep (hHat ω); let Mh := repOp (hHat ω); let ψ := repFunctional Mh h P
      estimatingFn Mh (gammaHat ω) (alphaHat ω) ψ (h p.1, p.2) -
        estimatingFn Mh (gammaRep P h) (alphaRep M hP hprob h) ψ (h p.1, p.2)
    else 0
  else 0

@[simp]
theorem rPhi_of_mem (calP : Set (Measure (𝒳 × ℝ))) (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [IsAutoDMLOperator calP M] (rep : H → 𝒳 → 𝒵) (repOp : H → (𝒵 → ℝ) → (𝒵 → ℝ))
    (hHat : Ω → H) (gammaHat alphaHat : Ω → 𝒵 → ℝ) {P : Measure (𝒳 × ℝ)}
    (hP : P ∈ calP) (hprob : IsProbabilityMeasure P) (ω : Ω) (p : 𝒳 × ℝ) :
    rPhi calP M rep repOp hHat gammaHat alphaHat P ω p =
      estimatingFn (repOp (hHat ω)) (gammaHat ω) (alphaHat ω)
          (repFunctional (repOp (hHat ω)) (rep (hHat ω)) P) (rep (hHat ω) p.1, p.2) -
        estimatingFn (repOp (hHat ω)) (gammaRep P (rep (hHat ω)))
          (alphaRep M hP hprob (rep (hHat ω)))
          (repFunctional (repOp (hHat ω)) (rep (hHat ω)) P) (rep (hHat ω) p.1, p.2) := by
  simp [rPhi, hP, hprob]

/-- Algebraic expansion of `rPhi` (`\eqref{eq:r_phi}`). -/
theorem rPhi_eq_sub (calP : Set (Measure (𝒳 × ℝ))) (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [IsAutoDMLOperator calP M] (rep : H → 𝒳 → 𝒵) (repOp : H → (𝒵 → ℝ) → (𝒵 → ℝ))
    (hHat : Ω → H) (gammaHat alphaHat : Ω → 𝒵 → ℝ) {P : Measure (𝒳 × ℝ)}
    (hP : P ∈ calP) (hprob : IsProbabilityMeasure P) (ω : Ω) (p : 𝒳 × ℝ) :
    rPhi calP M rep repOp hHat gammaHat alphaHat P ω p =
      (repOp (hHat ω) (gammaHat ω) (rep (hHat ω) p.1) -
        repOp (hHat ω) (gammaRep P (rep (hHat ω))) (rep (hHat ω) p.1)) -
        alphaHat ω (rep (hHat ω) p.1) *
          (gammaHat ω (rep (hHat ω) p.1) - gammaRep P (rep (hHat ω)) (rep (hHat ω) p.1)) +
        (alphaHat ω (rep (hHat ω) p.1) -
          alphaRep M hP hprob (rep (hHat ω)) (rep (hHat ω) p.1)) *
          (p.2 - gammaRep P (rep (hHat ω)) (rep (hHat ω) p.1)) := by
  rw [rPhi_of_mem calP M rep repOp hHat gammaHat alphaHat hP hprob]
  simp only [estimatingFn_apply]; ring

/-- Conditional expectation $\mathbb{E}_P[r_\varphi(\hat{Z}, Y) \mid D_1]$. -/
def rPhiCondExp (calP : Set (Measure (𝒳 × ℝ))) (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [IsAutoDMLOperator calP M] (rep : H → 𝒳 → 𝒵) (repOp : H → (𝒵 → ℝ) → (𝒵 → ℝ))
    (hHat : Ω → H) (gammaHat alphaHat : Ω → 𝒵 → ℝ) (P : Measure (𝒳 × ℝ)) (ω : Ω) : ℝ :=
  ∫ p : 𝒳 × ℝ, rPhi calP M rep repOp hHat gammaHat alphaHat P ω p ∂P

theorem rPhiCondExp_def (calP : Set (Measure (𝒳 × ℝ))) (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [IsAutoDMLOperator calP M] (rep : H → 𝒳 → 𝒵) (repOp : H → (𝒵 → ℝ) → (𝒵 → ℝ))
    (hHat : Ω → H) (gammaHat alphaHat : Ω → 𝒵 → ℝ) (P : Measure (𝒳 × ℝ)) (ω : Ω) :
    rPhiCondExp calP M rep repOp hHat gammaHat alphaHat P ω =
      ∫ p : 𝒳 × ℝ, rPhi calP M rep repOp hHat gammaHat alphaHat P ω p ∂P := by rfl

/-- Conditional second moment $\mathbb{E}_P[r_\varphi(\hat{Z}, Y)^2 \mid D_1]$. -/
def rPhiSqCondExp (calP : Set (Measure (𝒳 × ℝ))) (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [IsAutoDMLOperator calP M] (rep : H → 𝒳 → 𝒵) (repOp : H → (𝒵 → ℝ) → (𝒵 → ℝ))
    (hHat : Ω → H) (gammaHat alphaHat : Ω → 𝒵 → ℝ) (P : Measure (𝒳 × ℝ)) (ω : Ω) : ℝ :=
  ∫ p : 𝒳 × ℝ, (rPhi calP M rep repOp hHat gammaHat alphaHat P ω p) ^ 2 ∂P

theorem rPhiSqCondExp_def (calP : Set (Measure (𝒳 × ℝ))) (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [IsAutoDMLOperator calP M] (rep : H → 𝒳 → 𝒵) (repOp : H → (𝒵 → ℝ) → (𝒵 → ℝ))
    (hHat : Ω → H) (gammaHat alphaHat : Ω → 𝒵 → ℝ) (P : Measure (𝒳 × ℝ)) (ω : Ω) :
    rPhiSqCondExp calP M rep repOp hHat gammaHat alphaHat P ω =
      ∫ p : 𝒳 × ℝ, (rPhi calP M rep repOp hHat gammaHat alphaHat P ω p) ^ 2 ∂P := by rfl

theorem rPhiSqCondExp_nonneg (calP : Set (Measure (𝒳 × ℝ))) (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [IsAutoDMLOperator calP M] (rep : H → 𝒳 → 𝒵) (repOp : H → (𝒵 → ℝ) → (𝒵 → ℝ))
    (hHat : Ω → H) (gammaHat alphaHat : Ω → 𝒵 → ℝ) (P : Measure (𝒳 × ℝ)) (ω : Ω) :
    0 ≤ rPhiSqCondExp calP M rep repOp hHat gammaHat alphaHat P ω :=
  integral_nonneg fun _ ↦ sq_nonneg _

end ConditionalQuantities

section IndependenceCondExpBridge

/-- Joint measurability on `Ω × 𝒳` of `q ↦ F (hHat q.1) q.2` for countable `H` with
measurable singletons and `𝒜₁`-measurable `hHat`. -/
theorem measurable_uncurry_comp_of_countable {Ω 𝒳 H 𝒵' : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace H] [Countable H] [MeasurableSingletonClass H] [MeasurableSpace 𝒵']
    {𝒜₁ : MeasurableSpace Ω} {hHat : Ω → H} (hh : @Measurable Ω H 𝒜₁ inferInstance hHat)
    {F : H → 𝒳 → 𝒵'} (hF : ∀ h : H, Measurable (F h)) :
    @Measurable (Ω × 𝒳) 𝒵' (𝒜₁.prod inferInstance) inferInstance
      (fun q ↦ F (hHat q.1) q.2) := by
  intro s hs
  have hpre : (fun q : Ω × 𝒳 ↦ F (hHat q.1) q.2) ⁻¹' s =
      ⋃ h : H, (hHat ⁻¹' {h}) ×ˢ (F h ⁻¹' s) := by ext ⟨ω, x⟩; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun h ↦ (hh (measurableSet_singleton h)).prod (hF h hs)

private lemma measurable_prod_mk {α β γ : Type*} (mα : MeasurableSpace α)
    (mβ : MeasurableSpace β) (mγ : MeasurableSpace γ) {f : α → β} {g : α → γ}
    (hf : @Measurable α β mα mβ f) (hg : @Measurable α γ mα mγ g) :
    @Measurable α (β × γ) mα (mβ.prod mγ) (fun a ↦ (f a, g a)) :=
  @Measurable.prodMk α mα β γ mβ mγ f g hf hg

private lemma measurable_integral_prod_right {α β : Type*} (mα : MeasurableSpace α)
    [MeasurableSpace β] {ν : Measure β} [SFinite ν] {f : α × β → ℝ}
    (hf : @Measurable (α × β) ℝ (mα.prod inferInstance) inferInstance f) :
    @Measurable α ℝ mα inferInstance (fun a ↦ ∫ b, f (a, b) ∂ν) :=
  (@StronglyMeasurable.integral_prod_right' α β ℝ mα inferInstance ν _ _ _ f
    hf.stronglyMeasurable).measurable

private lemma map_id_prod_eq_of_indep {Ω β : Type*} {𝒜₁ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] (hm : 𝒜₁ ≤ mΩ) [mβ : MeasurableSpace β] {μ : Measure Ω}
    [IsFiniteMeasure μ] {ν : Measure β} {Y : Ω → β} (hY : Measurable Y)
    (hlaw : μ.map Y = ν) (hind : Indep (mβ.comap Y) 𝒜₁ μ) :
    @Measure.map Ω (Ω × β) mΩ (𝒜₁.prod mβ) (fun ω ↦ (ω, Y ω)) μ =
      @Measure.prod Ω β 𝒜₁ mβ (@Measure.map Ω Ω mΩ 𝒜₁ id μ) ν := by
  have hmr := TauCeti.Probability.map_restrict_prodMk_eq_prod_of_indep (m := 𝒜₁) (mΩ := mΩ)
    (mα := 𝒜₁) (mβ := mβ) hm (@measurable_id Ω 𝒜₁) hY hind MeasurableSet.univ
  rwa [Measure.restrict_univ, hlaw] at hmr

variable {𝒳 Ω : Type*} [MeasurableSpace 𝒳] {𝒜₁ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]

/-- Conditional expectation bridge via `TauCeti.Probability`: for `𝒜₁ ≤ mΩ` and `XY` with
law `P` independent of `𝒜₁`, `μ[fun ω ↦ f ω (XY ω) | 𝒜₁] =ᵐ[μ] fun ω ↦ ∫ p, f ω p ∂P`. -/
theorem condExp_eval_ae_eq_integral_of_indep (hm : 𝒜₁ ≤ mΩ)
    {μ : Measure Ω} [IsFiniteMeasure μ] {P : Measure (𝒳 × ℝ)} {XY : Ω → 𝒳 × ℝ}
    (hXY : Measurable XY) (hlaw : HasLaw XY P μ)
    (hind : Indep ((inferInstance : MeasurableSpace (𝒳 × ℝ)).comap XY) 𝒜₁ μ)
    {f : Ω → 𝒳 × ℝ → ℝ}
    (hf : @Measurable (Ω × (𝒳 × ℝ)) ℝ (𝒜₁.prod inferInstance) inferInstance
      (Function.uncurry f))
    (hint : Integrable (fun ω ↦ f ω (XY ω)) μ) :
    μ[fun ω ↦ f ω (XY ω) | 𝒜₁] =ᵐ[μ] fun ω ↦ ∫ p : 𝒳 × ℝ, f ω p ∂P := by
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (m := 𝒜₁) (mΩ := mΩ) (mα := 𝒜₁) (mβ := inferInstance)
    hm (@measurable_id Ω 𝒜₁) hXY hind hf.stronglyMeasurable hint
  rwa [hlaw.map_eq] at hce

/-- Truncation by an `𝒜₁`-measurable event `E` on which `‖f ω‖_{L²(P)}² ≤ R` produces an
`L²(μ)` random variable without requiring global `L²(μ)` integrability over `𝒜₁`. -/
theorem memLp_ind_mul_of_indep (hm : 𝒜₁ ≤ mΩ) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure (𝒳 × ℝ)} {XY : Ω → 𝒳 × ℝ} (hXY : Measurable XY) (hlaw : HasLaw XY P μ)
    (hind : Indep ((inferInstance : MeasurableSpace (𝒳 × ℝ)).comap XY) 𝒜₁ μ)
    {E : Set Ω} (hE : MeasurableSet[𝒜₁] E) {f : Ω → 𝒳 × ℝ → ℝ}
    (hf : @Measurable (Ω × (𝒳 × ℝ)) ℝ (𝒜₁.prod inferInstance) inferInstance
      (Function.uncurry f))
    {R : ℝ} (_hR : 0 ≤ R)
    (hL2 : ∀ ω ∈ E, MemLp (f ω) 2 P ∧ ∫ p : 𝒳 × ℝ, (f ω p) ^ 2 ∂P ≤ R) :
    MemLp (fun ω ↦ E.indicator 1 ω * f ω (XY ω)) 2 μ := by
  have hprob_P : IsProbabilityMeasure P := by rw [← hlaw.map_eq]; infer_instance
  let μ₁ : @Measure Ω 𝒜₁ := @Measure.map Ω Ω mΩ 𝒜₁ id μ
  have hprob_μ₁ : @IsProbabilityMeasure Ω 𝒜₁ μ₁ :=
    @IsProbabilityMeasure.mk Ω 𝒜₁ μ₁ (by
      rw [@Measure.map_apply Ω Ω mΩ 𝒜₁ μ id (measurable_id.mono hm le_rfl) Set.univ
        (@MeasurableSet.univ Ω 𝒜₁)]
      simp)
  have hprod_eq := map_id_prod_eq_of_indep hm hXY hlaw.map_eq hind
  let g : Ω × (𝒳 × ℝ) → ℝ := fun q ↦ E.indicator (1 : Ω → ℝ) q.1 * f q.1 q.2
  have hg_meas : @Measurable (Ω × (𝒳 × ℝ)) ℝ (𝒜₁.prod inferInstance) inferInstance g :=
    ((measurable_const.indicator hE).comp measurable_fst).mul hf
  have hcomp_meas : Measurable (fun ω ↦ E.indicator (1 : Ω → ℝ) ω * f ω (XY ω)) :=
    (hg_meas.mono (MeasurableSpace.prod_mono hm le_rfl) le_rfl).comp (measurable_id.prodMk hXY)
  refine (memLp_two_iff_integrable_sq hcomp_meas.aestronglyMeasurable).mpr
    ⟨(hcomp_meas.pow_const 2).aestronglyMeasurable, ?_⟩
  change ∫⁻ ω, ‖(E.indicator (1 : Ω → ℝ) ω * f ω (XY ω)) ^ 2‖ₑ ∂μ < ⊤
  have h_enorm : (fun ω ↦ ‖(E.indicator (1 : Ω → ℝ) ω * f ω (XY ω)) ^ 2‖ₑ) =
      fun ω ↦ ENNReal.ofReal ((g (ω, XY ω)) ^ 2) := by
    ext ω; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
  have hpair_m := measurable_prod_mk mΩ 𝒜₁ inferInstance (measurable_id.mono hm le_rfl) hXY
  have hmap_lin : ∫⁻ ω, ENNReal.ofReal ((g (ω, XY ω)) ^ 2) ∂μ =
      ∫⁻ q : Ω × (𝒳 × ℝ), ENNReal.ofReal ((g q) ^ 2) ∂(@Measure.prod Ω (𝒳 × ℝ) 𝒜₁ _ μ₁ P) := by
    rw [← hprod_eq]
    exact (@lintegral_map Ω (Ω × (𝒳 × ℝ)) mΩ (𝒜₁.prod inferInstance) μ
      (fun q ↦ ENNReal.ofReal ((g q) ^ 2)) (fun ω ↦ (ω, XY ω))
      (ENNReal.continuous_ofReal.measurable.comp (hg_meas.pow_const 2)) hpair_m).symm
  rw [h_enorm, hmap_lin, @lintegral_prod Ω (𝒳 × ℝ) 𝒜₁ _ μ₁ P inferInstance
    (fun q ↦ ENNReal.ofReal ((g q) ^ 2))
    (ENNReal.continuous_ofReal.measurable.comp (hg_meas.pow_const 2)).aemeasurable]
  have h_inner : ∀ ω : Ω, ∫⁻ p : 𝒳 × ℝ, ENNReal.ofReal ((g (ω, p)) ^ 2) ∂P ≤ ENNReal.ofReal R := by
    intro ω; by_cases hω : ω ∈ E
    · have h1 : (fun p : 𝒳 × ℝ ↦ ENNReal.ofReal ((g (ω, p)) ^ 2)) =
          fun p ↦ ENNReal.ofReal ((f ω p) ^ 2) := by ext p; simp [g, hω]
      rw [h1, ← ofReal_integral_eq_lintegral_ofReal (hL2 ω hω).1.integrable_sq
        (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hL2 ω hω).2
    · have h0 : ∀ p : 𝒳 × ℝ, ENNReal.ofReal ((g (ω, p)) ^ 2) = 0 := fun p ↦ by simp [g, hω]
      simp_rw [h0, lintegral_zero]; exact zero_le
  have hle : ∫⁻ ω : Ω, (∫⁻ p : 𝒳 × ℝ, ENNReal.ofReal ((g (ω, p)) ^ 2) ∂P) ∂μ₁ ≤
      ENNReal.ofReal R :=
    (@lintegral_mono Ω 𝒜₁ μ₁ _ _ h_inner).trans_eq <| by
      rw [@lintegral_const Ω 𝒜₁ μ₁]; simp [hprob_μ₁.measure_univ]
  exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top

/-- Conditional first and second moment bridges for truncated `E.indicator 1 * f`. -/
theorem condExp_ind_mul_ae_eq_integral_of_indep (hm : 𝒜₁ ≤ mΩ) {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P : Measure (𝒳 × ℝ)} {XY : Ω → 𝒳 × ℝ}
    (hXY : Measurable XY) (hlaw : HasLaw XY P μ)
    (hind : Indep ((inferInstance : MeasurableSpace (𝒳 × ℝ)).comap XY) 𝒜₁ μ)
    {E : Set Ω} (hE : MeasurableSet[𝒜₁] E) {f : Ω → 𝒳 × ℝ → ℝ}
    (hf : @Measurable (Ω × (𝒳 × ℝ)) ℝ (𝒜₁.prod inferInstance) inferInstance
      (Function.uncurry f))
    {R : ℝ} (hR : 0 ≤ R)
    (hL2 : ∀ ω ∈ E, MemLp (f ω) 2 P ∧ ∫ p : 𝒳 × ℝ, (f ω p) ^ 2 ∂P ≤ R) :
    μ[fun ω ↦ E.indicator 1 ω * f ω (XY ω) | 𝒜₁] =ᵐ[μ]
      (fun ω ↦ E.indicator 1 ω * ∫ p : 𝒳 × ℝ, f ω p ∂P) ∧
    μ[fun ω ↦ (E.indicator 1 ω * f ω (XY ω)) ^ 2 | 𝒜₁] =ᵐ[μ]
      fun ω ↦ E.indicator 1 ω * ∫ p : 𝒳 × ℝ, (f ω p) ^ 2 ∂P := by
  have hmem := memLp_ind_mul_of_indep hm hXY hlaw hind hE hf hR hL2
  let g₁ : Ω → 𝒳 × ℝ → ℝ := fun ω p ↦ E.indicator (1 : Ω → ℝ) ω * f ω p
  have hg₁ : @Measurable (Ω × (𝒳 × ℝ)) ℝ (𝒜₁.prod inferInstance) inferInstance
      (Function.uncurry g₁) := ((measurable_const.indicator hE).comp measurable_fst).mul hf
  let g₂ : Ω → 𝒳 × ℝ → ℝ := fun ω p ↦ (E.indicator (1 : Ω → ℝ) ω * f ω p) ^ 2
  have hg₂ : @Measurable (Ω × (𝒳 × ℝ)) ℝ (𝒜₁.prod inferInstance) inferInstance
      (Function.uncurry g₂) := hg₁.pow_const 2
  refine ⟨?_, ?_⟩
  · exact (condExp_eval_ae_eq_integral_of_indep hm hXY hlaw hind hg₁
      (hmem.integrable one_le_two)).trans (Eventually.of_forall fun ω ↦ integral_const_mul _ _)
  · refine (condExp_eval_ae_eq_integral_of_indep hm hXY hlaw hind hg₂
      hmem.integrable_sq).trans (Eventually.of_forall fun ω ↦ ?_)
    have hsq : ∀ p : 𝒳 × ℝ, g₂ ω p = E.indicator (1 : Ω → ℝ) ω * (f ω p) ^ 2 := fun p ↦ by
      dsimp [g₂]; by_cases hω : ω ∈ E <;> simp [hω]
    simp_rw [hsq, integral_const_mul]

/-- Combining independence of `𝒜₁` from `(X_i)_{i ∈ I₂}` and mutual independence of
`(X_i)_{i ∈ I₂}` yields `Indep (𝒜₁ ⊔ σ(X_i)) σ(X_j)` for distinct `i, j ∈ I₂`. -/
theorem indep_sup_data_of_indep_split (hm : 𝒜₁ ≤ mΩ) {μ : Measure Ω}
    {ι : Type*} {I₂ : Finset ι} {X : ι → Ω → 𝒳 × ℝ} (hX : ∀ i ∈ I₂, Measurable (X i))
    (hiIndep : iIndepFun (I₂.restrict X) μ)
    (hsplit : Indep 𝒜₁ (MeasurableSpace.pi.comap (fun ω (i : I₂) ↦ X i.1 ω)) μ)
    {i j : I₂} (hij : i ≠ j) :
    Indep (𝒜₁ ⊔ (inferInstance : MeasurableSpace (𝒳 × ℝ)).comap (X i.1))
      ((inferInstance : MeasurableSpace (𝒳 × ℝ)).comap (X j.1)) μ := by
  classical
  let mOpt : Option I₂ → MeasurableSpace Ω := fun k ↦ match k with
    | none => 𝒜₁
    | some l => (inferInstance : MeasurableSpace (𝒳 × ℝ)).comap (X l.1)
  have hmOpt_le : ∀ k, mOpt k ≤ mΩ := fun k ↦ match k with
    | none => hm
    | some k => (hX k.1 k.2).comap_le
  have hiIndep_opt : iIndep mOpt μ := by
    rw [iIndep_iff]
    intro s f hf
    by_cases hnone : none ∈ s
    · let s' := s.erase none
      let t : Finset I₂ := s'.preimage Option.some (Option.some_injective _).injOn
      have hs'_eq : s' = t.image Option.some := by
        ext k; cases k with | none => simp [s'] | some k => simp [t, s']
      have hs_eq : s = insert none s' := (Finset.insert_erase hnone).symm
      have hbi : (⋂ k ∈ s, f k) = f none ∩ ⋂ k ∈ t, f (some k) := by
        rw [hs_eq, hs'_eq]; ext ω
        simp only [Set.mem_iInter, Set.mem_inter_iff, Finset.mem_insert, Finset.mem_image]
        exact ⟨fun h ↦ ⟨h none (Or.inl rfl), fun k hk ↦ h (some k) (Or.inr ⟨k, hk, rfl⟩)⟩,
          fun ⟨h0, ht⟩ k hk ↦ by
            rcases hk with rfl | ⟨l, hl, rfl⟩
            · exact h0
            · exact ht l hl⟩
      have h_pi_le : ∀ k : I₂, (inferInstance : MeasurableSpace (𝒳 × ℝ)).comap (X k.1) ≤
          MeasurableSpace.pi.comap (fun ω (l : I₂) ↦ X l.1 ω) := fun k ↦ by
        rw [show X k.1 = (fun v : I₂ → 𝒳 × ℝ ↦ v k) ∘ (fun ω (l : I₂) ↦ X l.1 ω) from rfl,
          ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (measurable_pi_apply k).comap_le
      have hmeas_t : MeasurableSet[MeasurableSpace.pi.comap (fun ω (l : I₂) ↦ X l.1 ω)]
          (⋂ k ∈ t, f (some k)) :=
        MeasurableSet.biInter t.countable_toSet fun k hk ↦
          h_pi_le k _ (hf (some k) (hs_eq ▸ Finset.mem_insert_of_mem
            (hs'_eq ▸ Finset.mem_image_of_mem _ hk)))
      have hinter_t := hiIndep.iIndep.meas_biInter fun k hk ↦
        hf (some k) (hs_eq ▸ Finset.mem_insert_of_mem (hs'_eq ▸ Finset.mem_image_of_mem _ hk))
      have hsplit_eq :=
        (Indep.indepSet_of_measurableSet hsplit (hf none hnone) hmeas_t).measure_inter_eq_mul
      rw [hbi, hsplit_eq, hinter_t, hs_eq,
        Finset.prod_insert (Finset.notMem_erase none s)]
      change μ (f none) * ∏ k ∈ t, μ (f (some k)) = μ (f none) * ∏ x ∈ s', μ (f x)
      rw [hs'_eq, Finset.prod_image (fun a _ b _ hab ↦ Option.some_injective _ hab)]
    · let t : Finset I₂ := s.preimage Option.some (Option.some_injective _).injOn
      have hs_eq : s = t.image Option.some := by
        ext k; cases k with | none => simp [hnone] | some k => simp [t]
      have hbi : (⋂ k ∈ s, f k) = ⋂ k ∈ t, f (some k) := by
        rw [hs_eq]; ext ω
        simp only [Set.mem_iInter, Finset.mem_image]
        exact ⟨fun h k hk ↦ h (some k) ⟨k, hk, rfl⟩,
          fun h k ⟨l, hl, hlk⟩ ↦ hlk ▸ h l hl⟩
      rw [hbi, hiIndep.iIndep.meas_biInter fun k hk ↦
        hf (some k) (hs_eq ▸ Finset.mem_image_of_mem _ hk)]
      conv_rhs => rw [hs_eq, Finset.prod_image (fun a _ b _ hab ↦ Option.some_injective _ hab)]
  have hdisj : Disjoint ({none, some i} : Set (Option I₂)) {some j} := by
    rw [Set.disjoint_singleton_right, Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h)
    · cases h
    · exact hij (Option.some.inj h).symm
  have hind_pair := indep_iSup_of_disjoint hmOpt_le hiIndep_opt hdisj
  have hl : (⨆ k ∈ ({none, some i} : Set (Option I₂)), mOpt k) =
      𝒜₁ ⊔ (inferInstance : MeasurableSpace (𝒳 × ℝ)).comap (X i.1) := by
    refine le_antisymm ?_ ?_
    · exact iSup₂_le fun k hk ↦ by
        rcases hk with rfl | rfl
        · exact le_sup_left
        · exact le_sup_right
    · exact sup_le (le_iSup₂ (f := fun k _ ↦ mOpt k) none (by simp))
        (le_iSup₂ (f := fun k _ ↦ mOpt k) (some i) (by simp))
  have hr : (⨆ k ∈ ({some j} : Set (Option I₂)), mOpt k) =
      (inferInstance : MeasurableSpace (𝒳 × ℝ)).comap (X j.1) := by
    refine le_antisymm ?_ ?_
    · exact iSup₂_le fun k hk ↦ by rcases hk with rfl; exact le_rfl
    · exact le_iSup₂ (f := fun k _ ↦ mOpt k) (some j) (by simp)
  rwa [hl, hr] at hind_pair

/-- Disintegration bound for `E ⊆ Ω × (I₂ → 𝒳 × ℝ)` under independence of `𝒜₁` and `X_I₂`. -/
theorem abs_measureReal_sub_le_of_indep_pi (hm : 𝒜₁ ≤ mΩ) {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    {ι : Type*} {I₂ : Finset ι} {X : ι → Ω → 𝒳 × ℝ} (hX : ∀ i ∈ I₂, Measurable (X i))
    (hlaw : ∀ i ∈ I₂, HasLaw (X i) P μ) (hiIndep : iIndepFun (I₂.restrict X) μ)
    (hsplit : Indep 𝒜₁ (MeasurableSpace.pi.comap (fun ω (i : I₂) ↦ X i.1 ω)) μ)
    {E : Set (Ω × (I₂ → 𝒳 × ℝ))}
    (hE : @MeasurableSet (Ω × (I₂ → 𝒳 × ℝ)) (𝒜₁.prod inferInstance) E) {c ε : ℝ}
    (hslice : ∀ ω : Ω,
      |(Measure.pi (fun _ : I₂ ↦ P)).real {x | (ω, x) ∈ E} - c| ≤ ε) :
    |μ.real {ω | (ω, fun i : I₂ ↦ X i.1 ω) ∈ E} - c| ≤ ε := by
  let Xpi : Ω → (I₂ → 𝒳 × ℝ) := fun ω i ↦ X i.1 ω
  have hXpi_m : Measurable Xpi := Measurable.of_eval fun i : I₂ ↦ hX i.1 i.2
  let ν : Measure (I₂ → 𝒳 × ℝ) := Measure.pi (fun _ : I₂ ↦ P)
  have hlaw_pi : μ.map Xpi = ν := by
    have hmap := hiIndep.map_fun_eq_pi_map (fun i : I₂ ↦ (hX i.1 i.2).aemeasurable)
    have hpi : (fun i : I₂ ↦ μ.map (X i.1)) = fun _ : I₂ ↦ P :=
      funext fun i : I₂ ↦ (hlaw i.1 i.2).map_eq
    simpa only [Xpi, ν, hpi] using hmap
  let μ₁ : @Measure Ω 𝒜₁ := @Measure.map Ω Ω mΩ 𝒜₁ id μ
  have hprob_μ₁ : @IsProbabilityMeasure Ω 𝒜₁ μ₁ :=
    @IsProbabilityMeasure.mk Ω 𝒜₁ μ₁ (by
      rw [@Measure.map_apply Ω Ω mΩ 𝒜₁ μ id (measurable_id.mono hm le_rfl) Set.univ
        (@MeasurableSet.univ Ω 𝒜₁)]
      simp)
  have hprod_eq := map_id_prod_eq_of_indep hm hXpi_m hlaw_pi hsplit.symm
  let pair : Ω → Ω × (I₂ → 𝒳 × ℝ) := fun ω ↦ (ω, Xpi ω)
  have hpair_m : @Measurable Ω (Ω × (I₂ → 𝒳 × ℝ)) mΩ (𝒜₁.prod inferInstance) pair :=
    measurable_prod_mk mΩ 𝒜₁ inferInstance (measurable_id.mono hm le_rfl) hXpi_m
  have hmeas_eq : μ {ω | (ω, Xpi ω) ∈ E} =
      (@Measure.prod Ω (I₂ → 𝒳 × ℝ) 𝒜₁ inferInstance μ₁ ν) E := by
    change μ (pair ⁻¹' E) = _
    rw [← @Measure.map_apply Ω (Ω × (I₂ → 𝒳 × ℝ)) mΩ (𝒜₁.prod inferInstance) μ pair hpair_m E hE,
      hprod_eq]
  have hprod_ap : (@Measure.prod Ω (I₂ → 𝒳 × ℝ) 𝒜₁ inferInstance μ₁ ν) E =
      ∫⁻ ω, ν (Prod.mk ω ⁻¹' E) ∂μ₁ :=
    @Measure.prod_apply Ω (I₂ → 𝒳 × ℝ) 𝒜₁ inferInstance μ₁ ν _ E hE
  have h_up : μ {ω | (ω, Xpi ω) ∈ E} ≤ ENNReal.ofReal (c + ε) := by
    rw [hmeas_eq, hprod_ap]
    calc ∫⁻ ω, ν (Prod.mk ω ⁻¹' E) ∂μ₁
        ≤ ∫⁻ _, ENNReal.ofReal (c + ε) ∂μ₁ := @lintegral_mono Ω 𝒜₁ μ₁ _ _ fun ω ↦ by
          rw [← ENNReal.ofReal_toReal (measure_ne_top ν _)]
          exact ENNReal.ofReal_le_ofReal (by
            have h := (abs_sub_le_iff.mp (hslice ω)).1
            change ν.real (Prod.mk ω ⁻¹' E) - c ≤ ε at h
            rw [measureReal_def] at h; linarith)
      _ = ENNReal.ofReal (c + ε) := by
          rw [@lintegral_const Ω 𝒜₁ μ₁]; simp [hprob_μ₁.measure_univ]
  have h_lo : ENNReal.ofReal (c - ε) ≤ μ {ω | (ω, Xpi ω) ∈ E} := by
    rw [hmeas_eq, hprod_ap]
    calc ENNReal.ofReal (c - ε)
        = ∫⁻ _, ENNReal.ofReal (c - ε) ∂μ₁ := by
            rw [@lintegral_const Ω 𝒜₁ μ₁]; simp [hprob_μ₁.measure_univ]
      _ ≤ ∫⁻ ω, ν (Prod.mk ω ⁻¹' E) ∂μ₁ := @lintegral_mono Ω 𝒜₁ μ₁ _ _ fun ω ↦
            (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top ν _)).mpr (by
              have h := (abs_sub_le_iff.mp (hslice ω)).2
              change c - ν.real (Prod.mk ω ⁻¹' E) ≤ ε at h
              rw [measureReal_def] at h; linarith)
  have hne : Nonempty Ω := by
    by_contra hne
    have hem : (Set.univ : Set Ω) = ∅ := Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hne)
    have h0 : μ₁ Set.univ = 0 := by rw [hem, measure_empty]
    have h1 : μ₁ Set.univ = 1 := hprob_μ₁.measure_univ
    exact one_ne_zero (h1.symm.trans h0)
  have hnn : 0 ≤ c + ε := by
    let ω₀ : Ω := Classical.arbitrary Ω
    linarith [measureReal_nonneg (μ := ν) (s := {x | (ω₀, x) ∈ E}),
      (abs_sub_le_iff.mp (hslice ω₀)).1]
  have hreal_up : μ.real {ω | (ω, Xpi ω) ∈ E} ≤ c + ε :=
    (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne h_up).trans_eq (ENNReal.toReal_ofReal hnn)
  have hreal_lo : c - ε ≤ μ.real {ω | (ω, Xpi ω) ∈ E} :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mp h_lo
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end IndependenceCondExpBridge

section AssumptionTwo

variable {𝒳 𝒵 H : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]

/-- Uniform moment, variance, and boundedness regularity bounds for Assumption 2 (i). -/
def AssumpRegBounds (calP : Set (Measure (𝒳 × ℝ))) (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [IsAutoDMLOperator calP M] (calH : Set H) (rep : H → 𝒳 → 𝒵)
    (repOp : H → (𝒵 → ℝ) → (𝒵 → ℝ)) (Ω : ℕ → Type*) (hHat : (n : ℕ) → Ω n → H)
    (alphaHat : (n : ℕ) → Ω n → 𝒵 → ℝ) (C δ c : ℝ) : Prop :=
  0 < C ∧ 0 < δ ∧ 0 < c ∧
    (∀ P ∈ calP, Integrable (fun p : 𝒳 × ℝ ↦ |p.2| ^ (2 + δ)) P ∧
      ∫ p : 𝒳 × ℝ, |p.2| ^ (2 + δ) ∂P ≤ C) ∧
    (∀ P (hP : P ∈ calP) (hprob : IsProbabilityMeasure P), ∀ h ∈ calH,
      c ≤ asymptoticVarRep M (repOp h) (rep h) hP hprob ∧
      (∀ᵐ p ∂P, |alphaRep M hP hprob (rep h) (rep h p.1)| ≤ C) ∧
      (∀ᵐ p ∂P, Var[Prod.snd; P |
        ‹MeasurableSpace 𝒵›.comap (fun q : 𝒳 × ℝ ↦ rep h q.1)] p ≤ C) ∧
      Integrable (fun p : 𝒳 × ℝ ↦
        |repOp h (gammaRep P (rep h)) (rep h p.1) -
          repFunctional (repOp h) (rep h) P| ^ (2 + δ)) P ∧
      ∫ p : 𝒳 × ℝ,
        |repOp h (gammaRep P (rep h)) (rep h p.1) -
          repFunctional (repOp h) (rep h) P| ^ (2 + δ) ∂P ≤ C) ∧
    (∀ n, ∀ P ∈ calP, ∀ ω, ∀ᵐ p ∂P, |alphaHat n ω (rep (hHat n ω) p.1)| ≤ C)

/-- Equivalence lemma for `AssumpRegBounds`. -/
theorem assumpRegBounds_iff (calP : Set (Measure (𝒳 × ℝ))) (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [IsAutoDMLOperator calP M] (calH : Set H) (rep : H → 𝒳 → 𝒵)
    (repOp : H → (𝒵 → ℝ) → (𝒵 → ℝ)) (Ω : ℕ → Type*) (hHat : (n : ℕ) → Ω n → H)
    (alphaHat : (n : ℕ) → Ω n → 𝒵 → ℝ) (C δ c : ℝ) :
    AssumpRegBounds calP M calH rep repOp Ω hHat alphaHat C δ c ↔
      0 < C ∧ 0 < δ ∧ 0 < c ∧
        (∀ P ∈ calP, Integrable (fun p : 𝒳 × ℝ ↦ |p.2| ^ (2 + δ)) P ∧
          ∫ p : 𝒳 × ℝ, |p.2| ^ (2 + δ) ∂P ≤ C) ∧
        (∀ P (hP : P ∈ calP) (hprob : IsProbabilityMeasure P), ∀ h ∈ calH,
          c ≤ asymptoticVarRep M (repOp h) (rep h) hP hprob ∧
          (∀ᵐ p ∂P, |alphaRep M hP hprob (rep h) (rep h p.1)| ≤ C) ∧
          (∀ᵐ p ∂P, Var[Prod.snd; P |
            ‹MeasurableSpace 𝒵›.comap (fun q : 𝒳 × ℝ ↦ rep h q.1)] p ≤ C) ∧
          Integrable (fun p : 𝒳 × ℝ ↦
            |repOp h (gammaRep P (rep h)) (rep h p.1) -
              repFunctional (repOp h) (rep h) P| ^ (2 + δ)) P ∧
          ∫ p : 𝒳 × ℝ,
            |repOp h (gammaRep P (rep h)) (rep h p.1) -
              repFunctional (repOp h) (rep h) P| ^ (2 + δ) ∂P ≤ C) ∧
        (∀ n, ∀ P ∈ calP, ∀ ω, ∀ᵐ p ∂P, |alphaHat n ω (rep (hHat n ω) p.1)| ≤ C) := Iff.rfl

/-- Sample-split asymptotic assumptions together with the
fixed-proportion sample split from Algorithm 1. -/
structure AssumpAsymptotics (calP : Set (Measure (𝒳 × ℝ))) (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [IsAutoDMLOperator calP M] (calH : Set H) (rep : H → 𝒳 → 𝒵)
    (repOp : H → (𝒵 → ℝ) → (𝒵 → ℝ)) (Ω : ℕ → Type*)
    (𝒜₁ : (n : ℕ) → MeasurableSpace (Ω n)) [mΩ : ∀ n, MeasurableSpace (Ω n)]
    (Pbg : (n : ℕ) → Measure (𝒳 × ℝ) → Measure (Ω n)) (κ : ℕ → Type*)
    (I₁ I₂ : (n : ℕ) → Finset (κ n)) (data : (n : ℕ) → κ n → Ω n → 𝒳 × ℝ)
    (hHat : (n : ℕ) → Ω n → H) (gammaHat alphaHat : (n : ℕ) → Ω n → 𝒵 → ℝ) : Prop where
  model_mem : calP ⊆ l2OutcomeModel 𝒳
  permissible_rep : ∀ h ∈ calH, IsPermissibleRep M (rep h) (repOp h)
  isProb_bg : ∀ n, ∀ P ∈ calP, IsProbabilityMeasure (Pbg n P)
  disjoint_split : ∀ n, Disjoint (I₁ n) (I₂ n)
  I₂_tendsto : Tendsto (fun n ↦ (I₂ n).card) atTop atTop
  I₂_le : ∀ᶠ (n : ℕ) in atTop, ((I₂ n).card : ℝ) ≤ (n : ℝ)
  I₂_prop : ∃ ρ > (0 : ℝ), ∀ᶠ (n : ℕ) in atTop, ρ * (n : ℝ) ≤ ((I₂ n).card : ℝ)
  sub_sigma : ∀ n, 𝒜₁ n ≤ mΩ n
  measurable_data : ∀ n, ∀ i ∈ I₂ n, Measurable (data n i)
  hasLaw_data : ∀ n, ∀ P ∈ calP, ∀ i ∈ I₂ n, HasLaw (data n i) P (Pbg n P)
  iIndep_data : ∀ n, ∀ P ∈ calP, iIndepFun ((I₂ n).restrict (data n)) (Pbg n P)
  indep_split : ∀ n, ∀ P ∈ calP,
    Indep (𝒜₁ n) (MeasurableSpace.pi.comap (fun ω (i : I₂ n) ↦ data n i.1 ω)) (Pbg n P)
  hHat_mem : ∀ n ω, hHat n ω ∈ calH
  measurable_rep_hHat : ∀ n,
    @Measurable (Ω n × 𝒳) 𝒵 ((𝒜₁ n).prod inferInstance) inferInstance
      (fun q ↦ rep (hHat n q.1) q.2)
  measurable_gammaHat : ∀ n,
    @Measurable (Ω n × 𝒵) ℝ ((𝒜₁ n).prod inferInstance) inferInstance
      (fun q ↦ gammaHat n q.1 q.2)
  measurable_alphaHat : ∀ n,
    @Measurable (Ω n × 𝒵) ℝ ((𝒜₁ n).prod inferInstance) inferInstance
      (fun q ↦ alphaHat n q.1 q.2)
  measurable_repOp_gammaHat : ∀ n,
    @Measurable (Ω n × 𝒵) ℝ ((𝒜₁ n).prod inferInstance) inferInstance
      (fun q ↦ repOp (hHat n q.1) (gammaHat n q.1) q.2)
  measurable_gammaRep_hHat : ∀ n, ∀ P ∈ calP, ∀ [IsProbabilityMeasure P],
    @Measurable (Ω n × 𝒵) ℝ ((𝒜₁ n).prod inferInstance) inferInstance
      (fun q ↦ gammaRep P (rep (hHat n q.1)) q.2)
  measurable_alphaRep_hHat : ∀ n, ∀ P (hP : P ∈ calP) (hprob : IsProbabilityMeasure P),
    @Measurable (Ω n × 𝒵) ℝ ((𝒜₁ n).prod inferInstance) inferInstance
      (fun q ↦ alphaRep M hP hprob (rep (hHat n q.1)) q.2)
  measurable_repOp_gammaRep_hHat : ∀ n, ∀ P ∈ calP, ∀ [IsProbabilityMeasure P],
    @Measurable (Ω n × 𝒵) ℝ ((𝒜₁ n).prod inferInstance) inferInstance
      (fun q ↦ repOp (hHat n q.1) (gammaRep P (rep (hHat n q.1))) q.2)
  memLp_gammaHat : ∀ n ω, ∀ P ∈ calP,
    MemLp (gammaHat n ω) 2 (marginalX (pushMeasure (rep (hHat n ω)) P))
  exists_reg_bounds : ∃ C δ c : ℝ,
    AssumpRegBounds calP M calH rep repOp Ω hHat alphaHat C δ c
  rGamma_sq_oP :
    TendstoInProbUnifOn calP Pbg (fun n P ω ↦ rGammaSqCondExp rep (hHat n) (gammaHat n) P ω)
      (fun _ ↦ 1)
  rAlpha_sq_oP :
    TendstoInProbUnifOn calP Pbg (fun n P ω ↦ rAlphaSqCondExp calP M rep (hHat n) (alphaHat n) P ω)
      (fun _ ↦ 1)
  prod_rate_oP :
    TendstoInProbUnifOn calP Pbg
      (fun n P ω ↦ √(n : ℝ) * √(rAlphaSqCondExp calP M rep (hHat n) (alphaHat n) P ω) *
        √(rGammaSqCondExp rep (hHat n) (gammaHat n) P ω)) (fun _ ↦ 1)

section AssumpMeasurability

variable {calP : Set (Measure (𝒳 × ℝ))} {M : (𝒳 → ℝ) → (𝒳 → ℝ)} {hM : IsAutoDMLOperator calP M}
  {calH : Set H} {rep : H → 𝒳 → 𝒵} {repOp : H → (𝒵 → ℝ) → (𝒵 → ℝ)} {Ω : ℕ → Type*}
  {𝒜₁ : (n : ℕ) → MeasurableSpace (Ω n)} [mΩ : ∀ n, MeasurableSpace (Ω n)]
  {Pbg : (n : ℕ) → Measure (𝒳 × ℝ) → Measure (Ω n)} {κ' : ℕ → Type*}
  {I₁ I₂ : (n : ℕ) → Finset (κ' n)} {data : (n : ℕ) → κ' n → Ω n → 𝒳 × ℝ}
  {hHat : (n : ℕ) → Ω n → H} {gammaHat alphaHat : (n : ℕ) → Ω n → 𝒵 → ℝ}
  (hA : @AssumpAsymptotics 𝒳 𝒵 H _ _ calP M hM calH rep repOp Ω 𝒜₁ mΩ Pbg κ' I₁ I₂ data hHat
    gammaHat alphaHat)

include hA in
theorem AssumpAsymptotics.measurable_gammaHat_eval (n : ℕ) (ω : Ω n) :
    Measurable (gammaHat n ω) :=
  (hA.measurable_gammaHat n).comp (@measurable_prodMk_left (Ω n) 𝒵 (𝒜₁ n) inferInstance ω)

include hA in
theorem AssumpAsymptotics.measurable_alphaHat_eval (n : ℕ) (ω : Ω n) :
    Measurable (alphaHat n ω) :=
  (hA.measurable_alphaHat n).comp (@measurable_prodMk_left (Ω n) 𝒵 (𝒜₁ n) inferInstance ω)

include hA in
theorem AssumpAsymptotics.measurable_rep_hHat_eval (n : ℕ) (ω : Ω n) :
    Measurable (rep (hHat n ω)) :=
  (hA.measurable_rep_hHat n).comp (@measurable_prodMk_left (Ω n) 𝒳 (𝒜₁ n) inferInstance ω)

include hA in
private lemma measurable_prodMk_rep (n : ℕ) :
    @Measurable (Ω n × (𝒳 × ℝ)) (Ω n × 𝒵) ((𝒜₁ n).prod inferInstance) ((𝒜₁ n).prod inferInstance)
      (fun q ↦ (q.1, rep (hHat n q.1) q.2.1)) :=
  have hz := (hA.measurable_rep_hHat n).comp <|
    measurable_prod_mk ((𝒜₁ n).prod inferInstance) (𝒜₁ n) inferInstance
      measurable_fst (measurable_fst.comp measurable_snd)
  measurable_prod_mk ((𝒜₁ n).prod inferInstance) (𝒜₁ n) inferInstance measurable_fst hz

include hA in
theorem AssumpAsymptotics.measurable_condRepFunctional (n : ℕ) {P : Measure (𝒳 × ℝ)}
    (hP : P ∈ calP) :
    @Measurable (Ω n) ℝ (𝒜₁ n) inferInstance (condRepFunctional rep repOp (hHat n) P) := by
  have hprob : IsProbabilityMeasure P := (hA.model_mem hP).1
  have hm2 := (hA.measurable_repOp_gammaRep_hHat n P hP).comp (measurable_prodMk_rep hA n)
  have heq : condRepFunctional rep repOp (hHat n) P =
      fun ω ↦ ∫ p : 𝒳 × ℝ, repOp (hHat n ω) (gammaRep P (rep (hHat n ω)))
        (rep (hHat n ω) p.1) ∂P := by
    ext ω
    rw [condRepFunctional_apply, repFunctional_def, autoDMLFunctional_def, ← gammaRep_def,
      integral_pushMeasure_fst (hA.measurable_rep_hHat_eval n ω)
        ((hA.permissible_rep _ (hA.hHat_mem n ω)).measurable_map (measurable_gammaRep P _))]
  rw [heq]
  exact measurable_integral_prod_right (𝒜₁ n) hm2

include hA in
theorem AssumpAsymptotics.measurable_rPhi_prod (n : ℕ) {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP) :
    @Measurable (Ω n × (𝒳 × ℝ)) ℝ ((𝒜₁ n).prod inferInstance) inferInstance
      (fun q ↦ @rPhi 𝒳 𝒵 H (Ω n) _ _ calP M hM rep repOp (hHat n) (gammaHat n) (alphaHat n)
        P q.1 q.2) := by
  have : IsAutoDMLOperator calP M := hM
  have hprob : IsProbabilityMeasure P := (hA.model_mem hP).1
  have hpr := measurable_prodMk_rep hA n
  have hm1 := (hA.measurable_repOp_gammaHat n).comp hpr
  have hm2 := (hA.measurable_repOp_gammaRep_hHat n P hP).comp hpr
  have hg1 := (hA.measurable_gammaHat n).comp hpr
  have hg2 := (hA.measurable_gammaRep_hHat n P hP).comp hpr
  have ha1 := (hA.measurable_alphaHat n).comp hpr
  have ha2 := (hA.measurable_alphaRep_hHat n P hP hprob).comp hpr
  have hy : @Measurable (Ω n × (𝒳 × ℝ)) ℝ ((𝒜₁ n).prod inferInstance) inferInstance
      (fun q ↦ q.2.2) := measurable_snd.comp measurable_snd
  have heq : (fun q : Ω n × (𝒳 × ℝ) ↦
      rPhi calP M rep repOp (hHat n) (gammaHat n) (alphaHat n) P q.1 q.2) =
      fun q ↦ (repOp (hHat n q.1) (gammaHat n q.1) (rep (hHat n q.1) q.2.1) -
        repOp (hHat n q.1) (gammaRep P (rep (hHat n q.1))) (rep (hHat n q.1) q.2.1)) -
        alphaHat n q.1 (rep (hHat n q.1) q.2.1) *
          (gammaHat n q.1 (rep (hHat n q.1) q.2.1) -
            gammaRep P (rep (hHat n q.1)) (rep (hHat n q.1) q.2.1)) +
        (alphaHat n q.1 (rep (hHat n q.1) q.2.1) -
          alphaRep M hP hprob (rep (hHat n q.1)) (rep (hHat n q.1) q.2.1)) *
          (q.2.2 - gammaRep P (rep (hHat n q.1)) (rep (hHat n q.1) q.2.1)) := by
    ext ⟨ω, p⟩
    exact rPhi_eq_sub calP M rep repOp (hHat n) (gammaHat n) (alphaHat n) hP hprob ω p
  rw [heq]
  exact ((hm1.sub hm2).sub (ha1.mul (hg1.sub hg2))).add ((ha1.sub ha2).mul (hy.sub hg2))

include hA in
theorem AssumpAsymptotics.measurable_rPhiSqCondExp (n : ℕ) {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP) :
    @Measurable (Ω n) ℝ (𝒜₁ n) inferInstance
      (@rPhiSqCondExp 𝒳 𝒵 H (Ω n) _ _ calP M hM rep repOp (hHat n) (gammaHat n) (alphaHat n)
        P) := by
  have : IsAutoDMLOperator calP M := hM
  have hprob : IsProbabilityMeasure P := (hA.model_mem hP).1
  exact measurable_integral_prod_right (𝒜₁ n) ((hA.measurable_rPhi_prod n hP).pow_const 2)

include hA in
theorem AssumpAsymptotics.measurable_rPhiCondExp (n : ℕ) {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP) :
    @Measurable (Ω n) ℝ (𝒜₁ n) inferInstance
      (@rPhiCondExp 𝒳 𝒵 H (Ω n) _ _ calP M hM rep repOp (hHat n) (gammaHat n) (alphaHat n) P) := by
  have : IsAutoDMLOperator calP M := hM
  have hprob : IsProbabilityMeasure P := (hA.model_mem hP).1
  exact measurable_integral_prod_right (𝒜₁ n) (hA.measurable_rPhi_prod n hP)

include hA in
theorem AssumpAsymptotics.indep_data_eval (n : ℕ) {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP)
    {i : κ' n} (hi : i ∈ I₂ n) :
    Indep ((inferInstance : MeasurableSpace (𝒳 × ℝ)).comap (data n i)) (𝒜₁ n) (Pbg n P) := by
  have h_le : (inferInstance : MeasurableSpace (𝒳 × ℝ)).comap (data n i) ≤
      MeasurableSpace.pi.comap (fun ω (j : I₂ n) ↦ data n j.1 ω) := by
    rw [show data n i = (fun v : I₂ n → 𝒳 × ℝ ↦ v ⟨i, hi⟩) ∘
        (fun ω (j : I₂ n) ↦ data n j.1 ω) from rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply (⟨i, hi⟩ : I₂ n)).comap_le
  exact (indep_of_indep_of_le_right (hA.indep_split n P hP) h_le).symm

include hA in
/-- Conditional expectation bridge on `AssumpAsymptotics` for any `(𝒜₁ n) × ℬ(𝒳 × ℝ)`-measurable
function `f`. -/
theorem AssumpAsymptotics.condExp_eval_ae_eq_integral (n : ℕ) {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP)
    {i : κ' n} (hi : i ∈ I₂ n) {f : Ω n → 𝒳 × ℝ → ℝ}
    (hf : @Measurable (Ω n × (𝒳 × ℝ)) ℝ ((𝒜₁ n).prod inferInstance) inferInstance
      (Function.uncurry f))
    (hint : Integrable (fun ω ↦ f ω (data n i ω)) (Pbg n P)) :
    (Pbg n P)[fun ω ↦ f ω (data n i ω) | 𝒜₁ n] =ᵐ[Pbg n P]
      fun ω ↦ ∫ p : 𝒳 × ℝ, f ω p ∂P := by
  have hprob_bg : IsProbabilityMeasure (Pbg n P) := hA.isProb_bg n P hP
  exact condExp_eval_ae_eq_integral_of_indep (hA.sub_sigma n) (hA.measurable_data n i hi)
    (hA.hasLaw_data n P hP i hi) (hA.indep_data_eval n hP hi) hf hint

include hA in
/-- Equivalence of `rGammaSqCondExp` with `(Pbg n P)[· | 𝒜₁ n]`. -/
theorem AssumpAsymptotics.rGammaSqCondExp_ae_eq_condExp (n : ℕ) {P : Measure (𝒳 × ℝ)}
    (hP : P ∈ calP) [IsProbabilityMeasure P] {i : κ' n} (hi : i ∈ I₂ n)
    (hint : Integrable (fun ω ↦ (gammaHat n ω (rep (hHat n ω) (data n i ω).1) -
      gammaRep P (rep (hHat n ω)) (rep (hHat n ω) (data n i ω).1)) ^ 2) (Pbg n P)) :
    (Pbg n P)[fun ω ↦ (gammaHat n ω (rep (hHat n ω) (data n i ω).1) -
      gammaRep P (rep (hHat n ω)) (rep (hHat n ω) (data n i ω).1)) ^ 2 | 𝒜₁ n] =ᵐ[Pbg n P]
      rGammaSqCondExp rep (hHat n) (gammaHat n) P := by
  have hpr := measurable_prodMk_rep hA n
  let f : Ω n → 𝒳 × ℝ → ℝ := fun ω p ↦
    (gammaHat n ω (rep (hHat n ω) p.1) - gammaRep P (rep (hHat n ω)) (rep (hHat n ω) p.1)) ^ 2
  have hf : @Measurable (Ω n × (𝒳 × ℝ)) ℝ ((𝒜₁ n).prod inferInstance) inferInstance
      (Function.uncurry f) :=
    (((hA.measurable_gammaHat n).comp hpr).sub
      ((hA.measurable_gammaRep_hHat n P hP).comp hpr)).pow_const 2
  exact (hA.condExp_eval_ae_eq_integral n hP hi hf hint).trans <|
    Eventually.of_forall fun ω ↦ by simp [f, rGammaSqCondExp_of_isFinite]

include hA in
/-- Equivalence of `rAlphaSqCondExp` with `(Pbg n P)[· | 𝒜₁ n]`. -/
theorem AssumpAsymptotics.rAlphaSqCondExp_ae_eq_condExp (n : ℕ) {P : Measure (𝒳 × ℝ)}
    (hP : P ∈ calP) {i : κ' n} (hi : i ∈ I₂ n)
    (hint : Integrable (fun ω ↦ (alphaHat n ω (rep (hHat n ω) (data n i ω).1) -
      @alphaRep 𝒳 𝒵 _ _ calP M hM P hP (hA.model_mem hP).1 (rep (hHat n ω))
        (rep (hHat n ω) (data n i ω).1)) ^ 2) (Pbg n P)) :
    (Pbg n P)[fun ω ↦ (alphaHat n ω (rep (hHat n ω) (data n i ω).1) -
      @alphaRep 𝒳 𝒵 _ _ calP M hM P hP (hA.model_mem hP).1 (rep (hHat n ω))
        (rep (hHat n ω) (data n i ω).1)) ^ 2 | 𝒜₁ n] =ᵐ[Pbg n P]
      @rAlphaSqCondExp 𝒳 𝒵 H (Ω n) _ _ calP M hM rep (hHat n) (alphaHat n) P := by
  have : IsAutoDMLOperator calP M := hM
  have hprob : IsProbabilityMeasure P := (hA.model_mem hP).1
  have hpr := measurable_prodMk_rep hA n
  let f : Ω n → 𝒳 × ℝ → ℝ := fun ω p ↦
    (alphaHat n ω (rep (hHat n ω) p.1) -
      alphaRep M hP hprob (rep (hHat n ω)) (rep (hHat n ω) p.1)) ^ 2
  have hf : @Measurable (Ω n × (𝒳 × ℝ)) ℝ ((𝒜₁ n).prod inferInstance) inferInstance
      (Function.uncurry f) :=
    (((hA.measurable_alphaHat n).comp hpr).sub
      ((hA.measurable_alphaRep_hHat n P hP hprob).comp hpr)).pow_const 2
  exact (hA.condExp_eval_ae_eq_integral n hP hi hf hint).trans <|
    Eventually.of_forall fun ω ↦ by simp [f, rAlphaSqCondExp_of_mem calP M rep _ _ hP hprob]

include hA in
/-- Equivalence of `rPhiCondExp` with `(Pbg n P)[rPhi ... | 𝒜₁ n]`. -/
theorem AssumpAsymptotics.rPhiCondExp_ae_eq_condExp (n : ℕ) {P : Measure (𝒳 × ℝ)}
    (hP : P ∈ calP) {i : κ' n} (hi : i ∈ I₂ n)
    (hint : Integrable (fun ω ↦
      @rPhi 𝒳 𝒵 H (Ω n) _ _ calP M hM rep repOp (hHat n) (gammaHat n) (alphaHat n) P ω
        (data n i ω)) (Pbg n P)) :
    (Pbg n P)[fun ω ↦
      @rPhi 𝒳 𝒵 H (Ω n) _ _ calP M hM rep repOp (hHat n) (gammaHat n) (alphaHat n) P ω
        (data n i ω) | 𝒜₁ n]
      =ᵐ[Pbg n P]
      @rPhiCondExp 𝒳 𝒵 H (Ω n) _ _ calP M hM rep repOp (hHat n) (gammaHat n) (alphaHat n) P := by
  have : IsAutoDMLOperator calP M := hM
  exact (hA.condExp_eval_ae_eq_integral n hP hi
    (f := rPhi calP M rep repOp (hHat n) (gammaHat n) (alphaHat n) P)
    (hA.measurable_rPhi_prod n hP) hint).trans
    (Eventually.of_forall fun ω ↦ (rPhiCondExp_def _ _ _ _ _ _ _ _ ω).symm)

include hA in
/-- Equivalence of `rPhiSqCondExp` with `(Pbg n P)[rPhi ... ^ 2 | 𝒜₁ n]`. -/
theorem AssumpAsymptotics.rPhiSqCondExp_ae_eq_condExp (n : ℕ) {P : Measure (𝒳 × ℝ)}
    (hP : P ∈ calP) {i : κ' n} (hi : i ∈ I₂ n)
    (hint : Integrable (fun ω ↦
      @rPhi 𝒳 𝒵 H (Ω n) _ _ calP M hM rep repOp (hHat n) (gammaHat n) (alphaHat n) P ω
        (data n i ω) ^ 2) (Pbg n P)) :
    (Pbg n P)[fun ω ↦
      @rPhi 𝒳 𝒵 H (Ω n) _ _ calP M hM rep repOp (hHat n) (gammaHat n) (alphaHat n) P ω
        (data n i ω) ^ 2 | 𝒜₁ n]
      =ᵐ[Pbg n P]
      @rPhiSqCondExp 𝒳 𝒵 H (Ω n) _ _ calP M hM rep repOp (hHat n) (gammaHat n) (alphaHat n)
        P := by
  have : IsAutoDMLOperator calP M := hM
  exact (hA.condExp_eval_ae_eq_integral n hP hi
    (f := fun ω p ↦ rPhi calP M rep repOp (hHat n) (gammaHat n) (alphaHat n) P ω p ^ 2)
    ((hA.measurable_rPhi_prod n hP).pow_const 2) hint).trans
    (Eventually.of_forall fun ω ↦ (rPhiSqCondExp_def _ _ _ _ _ _ _ _ ω).symm)

end AssumpMeasurability

end AssumptionTwo

/-! ### 4. Lemma 2 -/

section LemmaTwo

variable {𝒳 𝒵 H : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
  {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ)) [IsAutoDMLOperator calP M]
  {calH : Set H} {rep : H → 𝒳 → 𝒵} {repOp : H → (𝒵 → ℝ) → (𝒵 → ℝ)} {Ω : ℕ → Type*}
  {𝒜₁ : (n : ℕ) → MeasurableSpace (Ω n)} [mΩ : ∀ n, MeasurableSpace (Ω n)]
  {Pbg : (n : ℕ) → Measure (𝒳 × ℝ) → Measure (Ω n)} {κ' : ℕ → Type*}
  {I₁ I₂ : (n : ℕ) → Finset (κ' n)} {data : (n : ℕ) → κ' n → Ω n → 𝒳 × ℝ}
  {hHat : (n : ℕ) → Ω n → H} {gammaHat alphaHat : (n : ℕ) → Ω n → 𝒵 → ℝ}

private lemma abs_add_rpow_le {r : ℝ} (hr : 1 ≤ r) (x y : ℝ) :
    |x + y| ^ r ≤ (2 : ℝ) ^ (r - 1) * (|x| ^ r + |y| ^ r) :=
  (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le x y) (by linarith)).trans <|
    by exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow (Real.nnabs x) (Real.nnabs y) hr

private lemma integrable_rpow_of_le {P : Measure (𝒳 × ℝ)} {r B : ℝ} (hr : 0 ≤ r)
    {f g : 𝒳 × ℝ → ℝ} (hf : Measurable f) (hg : Integrable g P) (hfg : ∀ᵐ p ∂P, |f p| ^ r ≤ g p)
    (hg_le : ∫ p, g p ∂P ≤ B) :
    Integrable (fun p ↦ |f p| ^ r) P ∧ ∫ p, |f p| ^ r ∂P ≤ B := by
  have hint : Integrable (fun p ↦ |f p| ^ r) P :=
    hg.mono' ((continuous_abs.rpow_const fun _ ↦ Or.inr hr).measurable.comp hf).aestronglyMeasurable
      (hfg.mono fun p hp ↦ by rwa [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)])
  exact ⟨hint, (integral_mono_ae hint hg hfg).trans hg_le⟩

private lemma memLp_two_bdd_mul {α : Type*} [MeasurableSpace α] {P : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 P) (hg : Measurable g) {C : ℝ} (hbd : ∀ᵐ p ∂P, |g p| ≤ C) :
    MemLp (fun p ↦ g p * f p) 2 P := by
  refine (memLp_two_iff_integrable_sq
    (hg.aestronglyMeasurable.mul hf.aestronglyMeasurable)).mpr ?_
  have h1 := hf.integrable_sq.bdd_mul (hg.pow_const 2).aestronglyMeasurable
    (hbd.mono fun p hp ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hp 2)
  exact h1.congr (Eventually.of_forall fun p ↦ by simp [mul_pow])

/-- **Lemma 2, part 1** (`\label{lemma-asymp_alt}`, `\eqref{first claim_alt}`):
uniform $(2+\delta)$ moment bound over $P \in \mathcal{P}$ and $h \in \mathcal{H}$. -/
theorem lemma_asymp_alt_moment
    (hA : AssumpAsymptotics calP M calH rep repOp Ω 𝒜₁ Pbg κ' I₁ I₂ data hHat gammaHat alphaHat)
    {C δ c : ℝ} (hreg : AssumpRegBounds calP M calH rep repOp Ω hHat alphaHat C δ c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ P (hP : P ∈ calP) (hprob : IsProbabilityMeasure P), ∀ h ∈ calH,
      Integrable (fun p : 𝒳 × ℝ ↦ |estimatingFn (repOp h) (gammaRep P (rep h))
        (alphaRep M hP hprob (rep h)) (repFunctional (repOp h) (rep h) P)
        (rep h p.1, p.2)| ^ (2 + δ)) P ∧
      ∫ p : 𝒳 × ℝ, |estimatingFn (repOp h) (gammaRep P (rep h))
        (alphaRep M hP hprob (rep h)) (repFunctional (repOp h) (rep h) P)
        (rep h p.1, p.2)| ^ (2 + δ) ∂P ≤ B := by
  rcases hreg with ⟨hC, hδ, _, hY_mom, hH_bounds, _⟩
  let r : ℝ := 2 + δ
  have hr : 1 ≤ r := by linarith
  refine ⟨(2 : ℝ) ^ (1 + δ) * (C + C ^ r * ((2 : ℝ) ^ r * C)), by positivity,
    fun P hP hprob h hh_mem ↦ ?_⟩
  have hY2 : MemLp Prod.snd 2 P := (hA.model_mem hP).2
  have hrep := hA.permissible_rep h hh_mem
  have hh := hrep.measurable_h
  have hfst : Measurable (Prod.fst : 𝒳 × ℝ → 𝒳) := measurable_fst
  obtain ⟨_, hα_bd, _, hMγ_int, hMγ_le⟩ := hH_bounds P hP hprob h hh_mem
  obtain ⟨hY_int, hY_le⟩ := hY_mom P hP
  let Z := rep h; let Mh := repOp h
  have hγ_meas : Measurable (fun p : 𝒳 × ℝ ↦ gammaRep P Z (Z p.1)) :=
    (measurable_gammaRep P Z).comp (hh.comp hfst)
  have hmZ : ‹MeasurableSpace 𝒵›.comap (fun q : 𝒳 × ℝ ↦ Z q.1) ≤ Prod.instMeasurableSpace :=
    (hh.comp hfst).comap_le
  have hjensen := Integrable.norm_condExp_rpow_le
    (m := ‹MeasurableSpace 𝒵›.comap (fun q : 𝒳 × ℝ ↦ Z q.1)) (f := Prod.snd) (p := r) hr
    (show Integrable (fun p : 𝒳 × ℝ ↦ ‖p.2‖ ^ r) P by
      dsimp only [r]; simpa only [Real.norm_eq_abs] using hY_int)
  have hγ_ae := condExp_snd_ae_eq_gammaRep hh (hY2.integrable one_le_two)
  have hγ_le_cond : (fun p : 𝒳 × ℝ ↦ |gammaRep P Z (Z p.1)| ^ r) ≤ᵐ[P]
      P[fun p : 𝒳 × ℝ ↦ |p.2| ^ r | ‹MeasurableSpace 𝒵›.comap (fun q : 𝒳 × ℝ ↦ Z q.1)] := by
    filter_upwards [hγ_ae, hjensen] with p hp hj
    dsimp only [Z]; rw [Real.norm_eq_abs, hp] at hj; exact hj
  obtain ⟨hγ_rpow_int, hγ_rpow_le⟩ := integrable_rpow_of_le (r := r) (by linarith) hγ_meas
    integrable_condExp hγ_le_cond ((integral_condExp hmZ).le.trans hY_le)
  let res : 𝒳 × ℝ → ℝ := fun p ↦ p.2 - gammaRep P Z (Z p.1)
  have hres_meas : Measurable res := measurable_snd.sub hγ_meas
  have hres_le_sum : ∀ᵐ p ∂P, |res p| ^ r ≤
      (2 : ℝ) ^ (r - 1) * (|p.2| ^ r + |gammaRep P Z (Z p.1)| ^ r) :=
    Eventually.of_forall fun p ↦ by
      simpa only [res, sub_eq_add_neg, abs_neg] using
        abs_add_rpow_le hr p.2 (-gammaRep P Z (Z p.1))
  have hsum_int := (hY_int.add hγ_rpow_int).const_mul ((2 : ℝ) ^ (r - 1))
  have hsum_le : ∫ p : 𝒳 × ℝ, (2 : ℝ) ^ (r - 1) * (|p.2| ^ r + |gammaRep P Z (Z p.1)| ^ r) ∂P ≤
      (2 : ℝ) ^ r * C := by
    rw [integral_const_mul, integral_add hY_int hγ_rpow_int]
    calc (2 : ℝ) ^ (r - 1) * (∫ p : 𝒳 × ℝ, |p.2| ^ r ∂P +
          ∫ p : 𝒳 × ℝ, |gammaRep P Z (Z p.1)| ^ r ∂P)
        ≤ (2 : ℝ) ^ (r - 1) * (C + C) := by gcongr
      _ = (2 : ℝ) ^ r * C := by
          rw [show (C + C : ℝ) = 2 * C by ring, ← mul_assoc, ← Real.rpow_add_one two_ne_zero]
          ring_nf
  obtain ⟨hres_int, hres_le⟩ := integrable_rpow_of_le (r := r) (by linarith) hres_meas hsum_int
    hres_le_sum hsum_le
  let αres : 𝒳 × ℝ → ℝ := fun p ↦ alphaRep M hP hprob Z (Z p.1) * res p
  have hα_meas : Measurable (fun p : 𝒳 × ℝ ↦ alphaRep M hP hprob Z (Z p.1)) :=
    (measurable_alphaRep M hP hprob Z).comp (hh.comp hfst)
  obtain ⟨hαres_int, hαres_le⟩ := integrable_rpow_of_le (r := r) (B := C ^ r * (2 ^ r * C))
    (by linarith) (hα_meas.mul hres_meas) (hres_int.const_mul (C ^ r)) (by
      filter_upwards [hα_bd] with p hp
      dsimp only [Pi.mul_apply]; rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) hp (by linarith))
        (Real.rpow_nonneg (abs_nonneg _) _))
    (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hres_le (by positivity))
  have hαres_int' : Integrable (fun p : 𝒳 × ℝ ↦ |αres p| ^ r) P := hαres_int
  let A : 𝒳 × ℝ → ℝ := fun p ↦ Mh (gammaRep P Z) (Z p.1) - repFunctional Mh Z P
  have hA_meas : Measurable A :=
    ((hrep.measurable_map (measurable_gammaRep P Z)).comp (hh.comp hfst)).sub measurable_const
  have hφ_eq : ∀ p : 𝒳 × ℝ, estimatingFn (repOp h) (gammaRep P (rep h))
      (alphaRep M hP hprob (rep h)) (repFunctional (repOp h) (rep h) P) (rep h p.1, p.2) =
      A p + αres p := fun p ↦ by
    simp only [estimatingFn_apply, A, αres, res, Z, Mh]; ring
  simp_rw [hφ_eq]
  refine integrable_rpow_of_le (r := r) (by linarith) (hA_meas.add (hα_meas.mul hres_meas))
    ((hMγ_int.add hαres_int').const_mul ((2 : ℝ) ^ (r - 1)))
    (Eventually.of_forall fun p ↦ abs_add_rpow_le hr (A p) (αres p)) ?_
  rw [integral_const_mul]
  dsimp only [Pi.add_apply]
  rw [integral_add hMγ_int hαres_int', show r - 1 = 1 + δ by dsimp [r]; ring]
  exact mul_le_mul_of_nonneg_left (add_le_add hMγ_le hαres_le) (by positivity)

private lemma three_add_sq_le (x y z : ℝ) :
    (x - y + z) ^ 2 ≤ 3 * x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 := by
  nlinarith [sq_nonneg (x + y), sq_nonneg (x - z), sq_nonneg (y + z)]

private lemma rPhi_components
    (hA : AssumpAsymptotics calP M calH rep repOp Ω 𝒜₁ Pbg κ' I₁ I₂ data hHat gammaHat alphaHat)
    {C δ c : ℝ} (hreg : AssumpRegBounds calP M calH rep repOp Ω hHat alphaHat C δ c)
    (n : ℕ) {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP) (hprob : IsProbabilityMeasure P) (ω : Ω n) :
    let h := rep (hHat n ω); let Mh := repOp (hHat n ω)
    let η := gammaHat n ω - gammaRep P h
    let ηP : 𝒳 × ℝ → ℝ := fun p ↦ gammaHat n ω (h p.1) - gammaRep P h (h p.1)
    let rα : 𝒳 × ℝ → ℝ := fun p ↦ alphaHat n ω (h p.1) - alphaRep M hP hprob h (h p.1)
    let res : 𝒳 × ℝ → ℝ := fun p ↦ p.2 - gammaRep P h (h p.1)
    MemLp η 2 (marginalX (pushMeasure h P)) ∧ MemLp ηP 2 P ∧
    MemLp (fun p : 𝒳 × ℝ ↦ alphaHat n ω (h p.1)) 2 P ∧
    MemLp (fun p : 𝒳 × ℝ ↦ alphaRep M hP hprob h (h p.1)) 2 P ∧
    MemLp rα 2 P ∧ MemLp res 2 P ∧
    ((fun p : 𝒳 × ℝ ↦ Mh (gammaHat n ω) (h p.1) - Mh (gammaRep P h) (h p.1)) =ᵐ[P]
      fun p ↦ Mh η (h p.1)) ∧
    ∫ p : 𝒳 × ℝ, rα p * res p ∂P = 0 := by
  have hY2 : MemLp Prod.snd 2 P := (hA.model_mem hP).2
  rcases hreg with ⟨_, _, _, _, _, hαHat_bd⟩
  let h := rep (hHat n ω); let Mh := repOp (hHat n ω)
  have hrep := hA.permissible_rep (hHat n ω) (hA.hHat_mem n ω)
  have hh := hrep.measurable_h
  have hfst : Measurable (Prod.fst : 𝒳 × ℝ → 𝒳) := measurable_fst
  have hγHat_m := hA.measurable_gammaHat_eval n ω
  have hαHat_m := hA.measurable_alphaHat_eval n ω
  have hγHat_lp := hA.memLp_gammaHat n ω P hP
  have hγP_lp := memLp_gammaRep hh hY2
  let η : 𝒵 → ℝ := gammaHat n ω - gammaRep P h
  have hη_m : Measurable η := hγHat_m.sub (measurable_gammaRep P h)
  have hη_lp : MemLp η 2 (marginalX (pushMeasure h P)) := hγHat_lp.sub hγP_lp
  have : IsAutoDMLOperator (pushModel h calP) Mh := prop_rep_functional_operator M Mh h hrep
  have hPZ : pushMeasure h P ∈ pushModel h calP := pushMeasure_mem_pushModel hP
  have hmZ_eq : marginalX (pushMeasure h P) = P.map (fun p : 𝒳 × ℝ ↦ h p.1) := by
    rw [marginalX_pushMeasure hh P, marginalX_def, Measure.map_map hh hfst]; rfl
  have hη_P : MemLp (fun p : 𝒳 × ℝ ↦ gammaHat n ω (h p.1) - gammaRep P h (h p.1)) 2 P :=
    (memLp_map_measure_iff hη_m.aestronglyMeasurable
      (hh.comp hfst).aemeasurable).mp (hmZ_eq ▸ hη_lp)
  have hγP_P : MemLp (fun p : 𝒳 × ℝ ↦ gammaRep P h (h p.1)) 2 P :=
    (memLp_map_measure_iff (measurable_gammaRep P h).aestronglyMeasurable
      (hh.comp hfst).aemeasurable).mp (hmZ_eq ▸ hγP_lp)
  have hαP_P : MemLp (fun p : 𝒳 × ℝ ↦ alphaRep M hP hprob h (h p.1)) 2 P :=
    (memLp_map_measure_iff (measurable_alphaRep M hP hprob h).aestronglyMeasurable
      (hh.comp hfst).aemeasurable).mp (hmZ_eq ▸ memLp_alphaRep M hP hprob h hh)
  have hαHat_P : MemLp (fun p : 𝒳 × ℝ ↦ alphaHat n ω (h p.1)) 2 P :=
    memLp_of_bounded ((hαHat_bd n P hP ω).mono fun _ hp ↦ abs_le.mp hp)
      (hαHat_m.comp (hh.comp hfst)).aestronglyMeasurable 2
  let rα : 𝒳 × ℝ → ℝ := fun p ↦ alphaHat n ω (h p.1) - alphaRep M hP hprob h (h p.1)
  let res : 𝒳 × ℝ → ℝ := fun p ↦ p.2 - gammaRep P h (h p.1)
  have hrα_lp : MemLp rα 2 P := hαHat_P.sub hαP_P
  have hres_lp : MemLp res 2 P := hY2.sub hγP_P
  have hlin_ae : Mh η =ᵐ[marginalX (pushMeasure h P)] Mh (gammaHat n ω) - Mh (gammaRep P h) := by
    have h1 := (inferInstance : IsAutoDMLOperator (pushModel h calP) Mh).linear_ae hPZ
      hγHat_m hγHat_lp (measurable_gammaRep P h) hγP_lp 1 (-1)
    rw [show (1 : ℝ) • gammaHat n ω + (-1 : ℝ) • gammaRep P h = η from
      funext fun z ↦ by simp [η, sub_eq_add_neg]] at h1
    filter_upwards [h1] with z hz
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, neg_mul, Pi.sub_apply] at hz ⊢
    linarith
  have hT1_ae := ae_of_ae_map (hh.comp hfst).aemeasurable (hmZ_eq ▸ hlin_ae)
  let mZ : MeasurableSpace (𝒳 × ℝ) := ‹MeasurableSpace 𝒵›.comap (fun q : 𝒳 × ℝ ↦ h q.1)
  have hT3_zero : ∫ p : 𝒳 × ℝ, rα p * res p ∂P = 0 := by
    have hae : (fun p : 𝒳 × ℝ ↦ rα p * res p) =ᵐ[P] fun p ↦ rα p * (p.2 - P[Prod.snd | mZ] p) :=
      (condExp_snd_ae_eq_gammaRep hh (hY2.integrable one_le_two)).mono fun p hp ↦ by
        dsimp only [res]; rw [hp]
    rw [integral_congr_ae hae]
    exact integral_mul_sub_condExp_eq_zero ((hh.comp hfst).comap_le) hY2 hrα_lp
      ((hαHat_m.sub (measurable_alphaRep M hP hprob h)).stronglyMeasurable.comp_measurable
        (comap_measurable _)).aestronglyMeasurable
  exact ⟨hη_lp, hη_P, hαHat_P, hαP_P, hrα_lp, hres_lp,
    hT1_ae.mono fun p hp ↦ by dsimp only [Pi.sub_apply] at hp; exact hp.symm, hT3_zero⟩

/-- Pointwise `L²(P)` membership and quadratic error bound for `rPhi` given `D₁`. -/
theorem memLp_rPhi_and_sq_le
    (hA : AssumpAsymptotics calP M calH rep repOp Ω 𝒜₁ Pbg κ' I₁ I₂ data hHat gammaHat alphaHat)
    {κ_msq C δ c : ℝ}
    (hκ : ∀ P ∈ calP, ∀ {h : 𝒳 → 𝒵} {Mh : (𝒵 → ℝ) → (𝒵 → ℝ)},
      IsPermissibleRep M h Mh → ∀ η : 𝒵 → ℝ, Measurable η →
      MemLp η 2 (marginalX (pushMeasure h P)) →
      MemLp (Mh η) 2 (marginalX (pushMeasure h P)) ∧
        ∫ p : 𝒳 × ℝ, (Mh η (h p.1)) ^ 2 ∂P ≤ κ_msq * ∫ p : 𝒳 × ℝ, (η (h p.1)) ^ 2 ∂P)
    (hreg : AssumpRegBounds calP M calH rep repOp Ω hHat alphaHat C δ c)
    (n : ℕ) {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP) (ω : Ω n) :
    MemLp (rPhi calP M rep repOp (hHat n) (gammaHat n) (alphaHat n) P ω) 2 P ∧
      rPhiSqCondExp calP M rep repOp (hHat n) (gammaHat n) (alphaHat n) P ω ≤
        3 * (κ_msq + C ^ 2) * rGammaSqCondExp rep (hHat n) (gammaHat n) P ω +
          3 * C * rAlphaSqCondExp calP M rep (hHat n) (alphaHat n) P ω := by
  have hprob : IsProbabilityMeasure P := (hA.model_mem hP).1
  have hY2 : MemLp Prod.snd 2 P := (hA.model_mem hP).2
  obtain ⟨_, _, _, _, hH_bounds, hαHat_bd⟩ := id hreg
  obtain ⟨hη_lp, hη_P, _, _, hrα_lp, hres_lp, hT1_ae, _⟩ :=
    rPhi_components M hA hreg n hP hprob ω
  let h := rep (hHat n ω); let Mh := repOp (hHat n ω)
  have hh_mem := hA.hHat_mem n ω
  have hrep := hA.permissible_rep (hHat n ω) hh_mem
  have hh := hrep.measurable_h
  have hfst : Measurable (Prod.fst : 𝒳 × ℝ → 𝒳) := measurable_fst
  have hη_m : Measurable (gammaHat n ω - gammaRep P h) :=
    (hA.measurable_gammaHat_eval n ω).sub (measurable_gammaRep P h)
  obtain ⟨hMhη_lp, hMhη_le⟩ := hκ P hP hrep _ hη_m hη_lp
  have hmZ_eq : marginalX (pushMeasure h P) = P.map (fun p : 𝒳 × ℝ ↦ h p.1) := by
    rw [marginalX_pushMeasure hh P, marginalX_def, Measure.map_map hh hfst]; rfl
  let T₁ : 𝒳 × ℝ → ℝ := fun p ↦ Mh (gammaHat n ω) (h p.1) - Mh (gammaRep P h) (h p.1)
  let T₂ : 𝒳 × ℝ → ℝ := fun p ↦ alphaHat n ω (h p.1) * (gammaHat n ω (h p.1) - gammaRep P h (h p.1))
  let rα : 𝒳 × ℝ → ℝ := fun p ↦ alphaHat n ω (h p.1) - alphaRep M hP hprob h (h p.1)
  let res : 𝒳 × ℝ → ℝ := fun p ↦ p.2 - gammaRep P h (h p.1)
  let T₃ : 𝒳 × ℝ → ℝ := fun p ↦ rα p * res p
  have hT1_lp : MemLp T₁ 2 P :=
    ((memLp_map_measure_iff (hrep.measurable_map hη_m).aestronglyMeasurable
      (hh.comp hfst).aemeasurable).mp (hmZ_eq ▸ hMhη_lp)).ae_eq hT1_ae.symm
  have hT1_sq : ∫ p : 𝒳 × ℝ, T₁ p ^ 2 ∂P ≤
      κ_msq * rGammaSqCondExp rep (hHat n) (gammaHat n) P ω := by
    have hae_sq : (fun p : 𝒳 × ℝ ↦ T₁ p ^ 2) =ᵐ[P]
        fun p ↦ Mh (gammaHat n ω - gammaRep P h) (h p.1) ^ 2 :=
      hT1_ae.mono fun p hp ↦ congrArg (· ^ 2) hp
    rw [integral_congr_ae hae_sq, rGammaSqCondExp_of_isFinite]
    simpa only [Pi.sub_apply] using hMhη_le
  have hαHat_C := hαHat_bd n P hP ω
  have hT2_lp : MemLp T₂ 2 P :=
    memLp_two_bdd_mul hη_P ((hA.measurable_alphaHat_eval n ω).comp (hh.comp hfst)) hαHat_C
  have hT2_sq : ∫ p : 𝒳 × ℝ, T₂ p ^ 2 ∂P ≤
      C ^ 2 * rGammaSqCondExp rep (hHat n) (gammaHat n) P ω := by
    calc ∫ p : 𝒳 × ℝ, T₂ p ^ 2 ∂P
        ≤ ∫ p : 𝒳 × ℝ, C ^ 2 * (gammaHat n ω (h p.1) - gammaRep P h (h p.1)) ^ 2 ∂P :=
          integral_mono_ae hT2_lp.integrable_sq (hη_P.integrable_sq.const_mul _) <|
            hαHat_C.mono fun p hp ↦ by
              dsimp only [T₂]; rw [mul_pow, ← sq_abs (alphaHat n ω (h p.1))]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hp 2) (sq_nonneg _)
      _ = C ^ 2 * rGammaSqCondExp rep (hHat n) (gammaHat n) P ω := by
          rw [integral_const_mul, rGammaSqCondExp_of_isFinite]
  obtain ⟨_, hαP_bd, hvar_bd, _, _⟩ := hH_bounds P hP hprob (hHat n ω) hh_mem
  have hrα_m : Measurable rα :=
    ((hA.measurable_alphaHat_eval n ω).sub (measurable_alphaRep M hP hprob h)).comp (hh.comp hfst)
  have hT3_lp : MemLp T₃ 2 P := memLp_two_bdd_mul hres_lp hrα_m (C := 2 * C)
    (by filter_upwards [hαHat_C, hαP_bd] with p h1 h2
        exact (abs_sub _ _).trans (by linarith))
  let mZ : MeasurableSpace (𝒳 × ℝ) := ‹MeasurableSpace 𝒵›.comap (fun q : 𝒳 × ℝ ↦ h q.1)
  have hmZ : mZ ≤ Prod.instMeasurableSpace := (hh.comp hfst).comap_le
  have hvar_eq : Var[Prod.snd; P | mZ] =ᵐ[P] P[fun p : 𝒳 × ℝ ↦ res p ^ 2 | mZ] := by
    rw [condVar]; refine condExp_congr_ae ?_
    filter_upwards [condExp_snd_ae_eq_gammaRep hh (hY2.integrable one_le_two)] with p hp
    simp only [Pi.pow_apply, Pi.sub_apply, res] at hp ⊢; rw [hp]
  have hT3_sq : ∫ p : 𝒳 × ℝ, T₃ p ^ 2 ∂P ≤
      C * rAlphaSqCondExp calP M rep (hHat n) (alphaHat n) P ω := by
    have hrα_sm : StronglyMeasurable[mZ] (fun p : 𝒳 × ℝ ↦ rα p ^ 2) :=
      (((hA.measurable_alphaHat_eval n ω).sub
        (measurable_alphaRep M hP hprob h)).pow_const 2).stronglyMeasurable.comp_measurable
        (comap_measurable _)
    have hsq_rew : (fun p : 𝒳 × ℝ ↦ T₃ p ^ 2) = (fun p ↦ rα p ^ 2) * (fun p ↦ res p ^ 2) :=
      funext fun p ↦ by dsimp [T₃]; ring
    have hprod_int : Integrable ((fun p : 𝒳 × ℝ ↦ rα p ^ 2) * (fun p ↦ res p ^ 2)) P :=
      hsq_rew ▸ hT3_lp.integrable_sq
    have hpull := condExp_mul_of_stronglyMeasurable_left hrα_sm hprod_int hres_lp.integrable_sq
    calc ∫ p : 𝒳 × ℝ, T₃ p ^ 2 ∂P
        = ∫ p : 𝒳 × ℝ, P[(fun q ↦ rα q ^ 2) * (fun q ↦ res q ^ 2) | mZ] p ∂P := by
          rw [hsq_rew, ← integral_condExp hmZ]
      _ = ∫ p : 𝒳 × ℝ, rα p ^ 2 * P[fun q ↦ res q ^ 2 | mZ] p ∂P := integral_congr_ae hpull
      _ ≤ ∫ p : 𝒳 × ℝ, rα p ^ 2 * C ∂P :=
          integral_mono_ae (integrable_condExp.congr hpull) (hrα_lp.integrable_sq.mul_const C) <|
            by filter_upwards [hvar_eq, hvar_bd] with p hve hvb
               exact mul_le_mul_of_nonneg_left (hve ▸ hvb) (sq_nonneg _)
      _ = C * rAlphaSqCondExp calP M rep (hHat n) (alphaHat n) P ω := by
          rw [integral_mul_const, mul_comm,
            rAlphaSqCondExp_of_mem calP M rep (hHat n) (alphaHat n) hP hprob]
  have hrPhi_eq : rPhi calP M rep repOp (hHat n) (gammaHat n) (alphaHat n) P ω =
      fun p ↦ T₁ p - T₂ p + T₃ p :=
    funext fun p ↦ rPhi_eq_sub calP M rep repOp (hHat n) (gammaHat n) (alphaHat n) hP hprob ω p
  refine ⟨hrPhi_eq ▸ (hT1_lp.sub hT2_lp).add hT3_lp, ?_⟩
  rw [rPhiSqCondExp_def, hrPhi_eq]
  have hi1 := hT1_lp.integrable_sq.const_mul 3
  have hi2 := hT2_lp.integrable_sq.const_mul 3
  have hi3 := hT3_lp.integrable_sq.const_mul 3
  have hadd1 := integral_add hi1 hi2
  have hadd2 := integral_add (hi1.add hi2) hi3
  dsimp only [Pi.add_apply] at hadd1 hadd2
  calc ∫ p : 𝒳 × ℝ, (T₁ p - T₂ p + T₃ p) ^ 2 ∂P
      ≤ ∫ p : 𝒳 × ℝ, ((3 * T₁ p ^ 2 + 3 * T₂ p ^ 2) + 3 * T₃ p ^ 2) ∂P :=
        integral_mono ((hT1_lp.sub hT2_lp).add hT3_lp).integrable_sq ((hi1.add hi2).add hi3)
          fun p ↦ three_add_sq_le (T₁ p) (T₂ p) (T₃ p)
    _ = 3 * ∫ p : 𝒳 × ℝ, T₁ p ^ 2 ∂P + 3 * ∫ p : 𝒳 × ℝ, T₂ p ^ 2 ∂P +
          3 * ∫ p : 𝒳 × ℝ, T₃ p ^ 2 ∂P := by
        rw [hadd2, hadd1, integral_const_mul, integral_const_mul, integral_const_mul]
    _ ≤ 3 * (κ_msq + C ^ 2) * rGammaSqCondExp rep (hHat n) (gammaHat n) P ω +
          3 * C * rAlphaSqCondExp calP M rep (hHat n) (alphaHat n) P ω := by
        nlinarith [hT1_sq, hT2_sq, hT3_sq]

/-- **Lemma 2, part 2** (`\label{lemma-asymp_alt}`, `\eqref{second claim_alt}`):
$\mathbb{E}_P[r_\varphi(\hat{Z}, Y)^2 \mid D_1] = o_{\mathcal{P}}(1)$. -/
theorem lemma_asymp_alt_rPhi_sq (hM_unif : IsUniformMeanSqCont calP M)
    (hA : AssumpAsymptotics calP M calH rep repOp Ω 𝒜₁ Pbg κ' I₁ I₂ data hHat gammaHat alphaHat) :
    TendstoInProbUnifOn calP Pbg
      (fun n P ω ↦ rPhiSqCondExp calP M rep repOp (hHat n) (gammaHat n) (alphaHat n) P ω)
      (fun _ ↦ 1) := by
  obtain ⟨κ_msq, _, hκ⟩ := hM_unif.rep_bound (𝒵 := 𝒵)
  obtain ⟨C, δ, c, hreg⟩ := hA.exists_reg_bounds
  have h_comb := (hA.rGamma_sq_oP.const_mul hA.isProb_bg (3 * (κ_msq + C ^ 2))).add hA.isProb_bg
    (hA.rAlpha_sq_oP.const_mul hA.isProb_bg (3 * C))
  refine h_comb.mono hA.isProb_bg one_pos fun n P hP ω ↦ ?_
  have hTγ_nn := rGammaSqCondExp_nonneg rep (hHat n) (gammaHat n) P ω
  have hTα_nn := rAlphaSqCondExp_nonneg calP M rep (hHat n) (alphaHat n) P ω
  have hle := (memLp_rPhi_and_sq_le M hA hκ hreg n hP ω).2
  have hC := hreg.1
  rw [abs_of_nonneg (rPhiSqCondExp_nonneg _ _ _ _ _ _ _ _ _), one_mul,
    abs_of_nonneg (by positivity)]
  exact hle

/-- **Lemma 2, part 3** (`\label{lemma-asymp_alt}`, `\eqref{third claim_alt}`):
$n^{1/2} \mathbb{E}_P[r_\varphi(\hat{Z}, Y) \mid D_1] = o_{\mathcal{P}}(1)$. -/
theorem lemma_asymp_alt_rPhi_mean (hM_unif : IsUniformMeanSqCont calP M)
    (hA : AssumpAsymptotics calP M calH rep repOp Ω 𝒜₁ Pbg κ' I₁ I₂ data hHat gammaHat alphaHat) :
    TendstoInProbUnifOn calP Pbg
      (fun n P ω ↦ √(n : ℝ) * rPhiCondExp calP M rep repOp (hHat n) (gammaHat n) (alphaHat n) P ω)
      (fun _ ↦ 1) := by
  obtain ⟨κ_msq, _, hκ⟩ := hM_unif.rep_bound (𝒵 := 𝒵)
  obtain ⟨C, δ, c, hreg⟩ := hA.exists_reg_bounds
  refine hA.prod_rate_oP.mono hA.isProb_bg one_pos fun n P hP ω ↦ ?_
  have hprob : IsProbabilityMeasure P := (hA.model_mem hP).1
  obtain ⟨hη_lp, hη_P, hαHat_P, hαP_P, hrα_lp, hres_lp, hT1_ae, hT3_zero⟩ :=
    rPhi_components M hA hreg n hP hprob ω
  let h := rep (hHat n ω); let Mh := repOp (hHat n ω)
  have hrep := hA.permissible_rep (hHat n ω) (hA.hHat_mem n ω)
  have hh := hrep.measurable_h
  have hfst : Measurable (Prod.fst : 𝒳 × ℝ → 𝒳) := measurable_fst
  have hη_m : Measurable (gammaHat n ω - gammaRep P h) :=
    (hA.measurable_gammaHat_eval n ω).sub (measurable_gammaRep P h)
  obtain ⟨hMhη_lp, _⟩ := hκ P hP hrep _ hη_m hη_lp
  have hmZ_eq : marginalX (pushMeasure h P) = P.map (fun p : 𝒳 × ℝ ↦ h p.1) := by
    rw [marginalX_pushMeasure hh P, marginalX_def, Measure.map_map hh hfst]; rfl
  have hT1_lp : MemLp (fun p : 𝒳 × ℝ ↦
      Mh (gammaHat n ω) (h p.1) - Mh (gammaRep P h) (h p.1)) 2 P :=
    ((memLp_map_measure_iff (hrep.measurable_map hη_m).aestronglyMeasurable
      (hh.comp hfst).aemeasurable).mp (hmZ_eq ▸ hMhη_lp)).ae_eq hT1_ae.symm
  have hT1_int : Integrable (fun p : 𝒳 × ℝ ↦
      Mh (gammaHat n ω) (h p.1) - Mh (gammaRep P h) (h p.1)) P := hT1_lp.integrable one_le_two
  have hT1_eq : ∫ p : 𝒳 × ℝ, (Mh (gammaHat n ω) (h p.1) - Mh (gammaRep P h) (h p.1)) ∂P =
      ∫ p : 𝒳 × ℝ, alphaRep M hP hprob h (h p.1) *
        (gammaHat n ω (h p.1) - gammaRep P h (h p.1)) ∂P := by
    rw [integral_congr_ae hT1_ae, ← integral_pushMeasure_fst hh (hrep.measurable_map hη_m) (P := P),
      alphaRep_riesz_identity M Mh h hrep hP hprob hη_m hη_lp]
    dsimp only [Pi.sub_apply]
    exact integral_pushMeasure_fst hh (f := fun z ↦ alphaRep M hP hprob h z *
      (gammaHat n ω z - gammaRep P h z)) ((measurable_alphaRep M hP hprob h).mul hη_m) (P := P)
  have hT2_int := hαHat_P.integrable_mul hη_P
  have hT3_int := hrα_lp.integrable_mul hres_lp
  have hrPhi_int_eq : rPhiCondExp calP M rep repOp (hHat n) (gammaHat n) (alphaHat n) P ω =
      -∫ p : 𝒳 × ℝ, (alphaHat n ω (h p.1) - alphaRep M hP hprob h (h p.1)) *
        (gammaHat n ω (h p.1) - gammaRep P h (h p.1)) ∂P := by
    let F₁ : 𝒳 × ℝ → ℝ := fun p ↦ Mh (gammaHat n ω) (h p.1) - Mh (gammaRep P h) (h p.1)
    let F₂ : 𝒳 × ℝ → ℝ := fun p ↦ alphaHat n ω (h p.1) *
      (gammaHat n ω (h p.1) - gammaRep P h (h p.1))
    let F₃ : 𝒳 × ℝ → ℝ := fun p ↦ (alphaHat n ω (h p.1) - alphaRep M hP hprob h (h p.1)) *
      (p.2 - gammaRep P h (h p.1))
    have hpt : rPhi calP M rep repOp (hHat n) (gammaHat n) (alphaHat n) P ω =
        fun p ↦ (F₁ - F₂) p + F₃ p :=
      funext fun p ↦ rPhi_eq_sub calP M rep repOp (hHat n) (gammaHat n) (alphaHat n) hP hprob ω p
    have hsub_int := integral_sub (f := F₁) (g := F₂) hT1_int hT2_int
    have hsub_int2 := integral_sub (hαP_P.integrable_mul hη_P) hT2_int
    have hF₁₂ : Integrable (F₁ - F₂) P := hT1_int.sub hT2_int
    have hF₃ : Integrable F₃ P := hT3_int
    rw [rPhiCondExp_def, hpt]
    dsimp only
    rw [integral_add hF₁₂ hF₃, hT3_zero, add_zero]
    dsimp only [Pi.sub_apply]
    rw [hsub_int]
    dsimp only [F₁, F₂, Pi.mul_apply] at hsub_int2 ⊢
    rw [hT1_eq, ← hsub_int2]
    have hneg : (fun p : 𝒳 × ℝ ↦ alphaRep M hP hprob h (h p.1) *
          (gammaHat n ω (h p.1) - gammaRep P h (h p.1)) -
        alphaHat n ω (h p.1) * (gammaHat n ω (h p.1) - gammaRep P h (h p.1))) =
        fun p ↦ -((alphaHat n ω (h p.1) - alphaRep M hP hprob h (h p.1)) *
          (gammaHat n ω (h p.1) - gammaRep P h (h p.1))) := funext fun p ↦ by ring
    rw [hneg, integral_neg]
  let rαFun : 𝒳 × ℝ → ℝ := fun p ↦ alphaHat n ω (h p.1) - alphaRep M hP hprob h (h p.1)
  let ηFun : 𝒳 × ℝ → ℝ := fun p ↦ gammaHat n ω (h p.1) - gammaRep P h (h p.1)
  let u := hrα_lp.toLp rαFun
  let v := hη_P.toLp ηFun
  have hin : ⟪u, v⟫_ℝ = ∫ p : 𝒳 × ℝ, rαFun p * ηFun p ∂P := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hrα_lp.coeFn_toLp, hη_P.coeFn_toLp] with p hp1 hp2
    change ⟪(u : 𝒳 × ℝ → ℝ) p, (v : 𝒳 × ℝ → ℝ) p⟫_ℝ = _
    rw [hp1, hp2, RCLike.inner_apply, conj_trivial, mul_comm]
  have hu_norm : ‖u‖ = √(rAlphaSqCondExp calP M rep (hHat n) (alphaHat n) P ω) := by
    have hsq : ‖u‖ ^ 2 = rAlphaSqCondExp calP M rep (hHat n) (alphaHat n) P ω := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def,
        rAlphaSqCondExp_of_mem calP M rep (hHat n) (alphaHat n) hP hprob]
      refine integral_congr_ae (hrα_lp.coeFn_toLp.mono fun p hp ↦ ?_)
      change ⟪(u : 𝒳 × ℝ → ℝ) p, (u : 𝒳 × ℝ → ℝ) p⟫_ℝ = _
      rw [hp, RCLike.inner_apply, conj_trivial]; dsimp only [rαFun]; rw [sq]
    rw [← hsq, Real.sqrt_sq (norm_nonneg u)]
  have hv_norm : ‖v‖ = √(rGammaSqCondExp rep (hHat n) (gammaHat n) P ω) := by
    have hsq : ‖v‖ ^ 2 = rGammaSqCondExp rep (hHat n) (gammaHat n) P ω := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, rGammaSqCondExp_of_isFinite]
      refine integral_congr_ae (hη_P.coeFn_toLp.mono fun p hp ↦ ?_)
      change ⟪(v : 𝒳 × ℝ → ℝ) p, (v : 𝒳 × ℝ → ℝ) p⟫_ℝ = _
      rw [hp, RCLike.inner_apply, conj_trivial]; dsimp only [ηFun]; rw [sq]
    rw [← hsq, Real.sqrt_sq (norm_nonneg v)]
  have hcs : |∫ p : 𝒳 × ℝ, rαFun p * ηFun p ∂P| ≤
      √(rAlphaSqCondExp calP M rep (hHat n) (alphaHat n) P ω) *
        √(rGammaSqCondExp rep (hHat n) (gammaHat n) P ω) := by
    rw [← hin, ← hu_norm, ← hv_norm]; exact abs_real_inner_le_norm u v
  have hprod_nn : 0 ≤ √(n : ℝ) * √(rAlphaSqCondExp calP M rep (hHat n) (alphaHat n) P ω) *
      √(rGammaSqCondExp rep (hHat n) (gammaHat n) P ω) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  rw [one_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), hrPhi_int_eq, abs_neg,
    abs_of_nonneg hprod_nn]
  nlinarith [mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg (n : ℝ))]

/-- **Lemma 2, part 4** (`\label{lemma-asymp_alt}`, `\eqref{fourth claim_alt}`):
uniform conditional variance lower bound $V_{\hat{h},P} \ge c > 0$. -/
theorem lemma_asymp_alt_var_lb
    (hA : AssumpAsymptotics calP M calH rep repOp Ω 𝒜₁ Pbg κ' I₁ I₂ data hHat gammaHat alphaHat) :
    ∃ c > (0 : ℝ), ∀ n, ∀ P ∈ calP, ∀ ω : Ω n,
      c ≤ condAsymptoticVarRep calP M rep repOp (hHat n) P ω := by
  obtain ⟨_, _, c, _, _, hc, _, hH_bounds, _⟩ := hA.exists_reg_bounds
  refine ⟨c, hc, fun n P hP ω ↦ ?_⟩
  have hprob : IsProbabilityMeasure P := (hA.model_mem hP).1
  rw [condAsymptoticVarRep_of_mem calP M rep repOp (hHat n) hP hprob]
  exact (hH_bounds P hP hprob (hHat n ω) (hA.hHat_mem n ω)).1

/-- **Lemma 2**: combined four-part statement for sampling-error
asymptotics under Assumptions 1 and 2. -/
theorem lemma_asymp_alt (hM_unif : IsUniformMeanSqCont calP M)
    (hA : AssumpAsymptotics calP M calH rep repOp Ω 𝒜₁ Pbg κ' I₁ I₂ data hHat gammaHat alphaHat) :
    (∃ δ B : ℝ, 0 < δ ∧ 0 ≤ B ∧ ∀ P (hP : P ∈ calP) (hprob : IsProbabilityMeasure P),
      ∀ h ∈ calH,
        Integrable (fun p : 𝒳 × ℝ ↦ |estimatingFn (repOp h) (gammaRep P (rep h))
          (alphaRep M hP hprob (rep h)) (repFunctional (repOp h) (rep h) P)
          (rep h p.1, p.2)| ^ (2 + δ)) P ∧
        ∫ p : 𝒳 × ℝ, |estimatingFn (repOp h) (gammaRep P (rep h))
          (alphaRep M hP hprob (rep h)) (repFunctional (repOp h) (rep h) P)
          (rep h p.1, p.2)| ^ (2 + δ) ∂P ≤ B) ∧
    TendstoInProbUnifOn calP Pbg
      (fun n P ω ↦ rPhiSqCondExp calP M rep repOp (hHat n) (gammaHat n) (alphaHat n) P ω)
      (fun _ ↦ 1) ∧
    TendstoInProbUnifOn calP Pbg
      (fun n P ω ↦ √(n : ℝ) * rPhiCondExp calP M rep repOp (hHat n) (gammaHat n) (alphaHat n) P ω)
      (fun _ ↦ 1) ∧
    (∃ c > (0 : ℝ), ∀ n, ∀ P ∈ calP, ∀ ω : Ω n,
      c ≤ condAsymptoticVarRep calP M rep repOp (hHat n) P ω) := by
  obtain ⟨C, δ, c, hreg⟩ := hA.exists_reg_bounds
  obtain ⟨B, hB0, hB⟩ := lemma_asymp_alt_moment M hA hreg
  exact ⟨⟨δ, B, hreg.2.1, hB0, hB⟩, lemma_asymp_alt_rPhi_sq M hM_unif hA,
    lemma_asymp_alt_rPhi_mean M hM_unif hA, lemma_asymp_alt_var_lb M hA⟩

end LemmaTwo

end Papers.arxiv_2607_03351
