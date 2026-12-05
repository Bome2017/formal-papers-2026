module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Whitmeyer, "What to Expect When
   You're Expecting", arXiv:2606.30400 (2026-06-29), https://arxiv.org/abs/2606.30400.
   Original paper copyright (c) 2026 Mark Whitmeyer, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.Probability.IdentDistrib
public import TauCeti.Probability.Distributions.Stable.Basic

/-!
# Stable Realization of Signed Measures with Matched Marginals

This module formalizes Section 1.3 of Mark Whitmeyer,
*What to Expect When You're Expecting* (`arXiv:2606.30400`,
`expecting.tex`, lines 306–365).

Given a finitely supported finite signed measure `Λ` on the zero-sum hyperplane
`H = {a : Fin n → ℝ | ∑ i, a i = 0}` whose `k`-dimensional linear projections have vanishing
absolute-value integrals and linear logarithmic integrals `t ↦ ∑ i : T, t i * ℓ i` with
`∑ i, ℓ i ≠ 0`, we construct two probability spaces and measurable random vectors `X₁`, `X₂`
whose `k`-dimensional marginals are identically distributed, while their coordinate sums are
deterministic unequal constants.

## Main declarations

* `Papers.arxiv_2606_30400.stablePhi` — the skewed `1`-stable characteristic exponent
  `u ↦ |u| + i * (2 / π) * u * log |u|`.
* `Papers.arxiv_2606_30400.skewOneStableLaw` — the `1`-dimensional totally skewed
  `1`-stable probability law via `TauCeti.Probability.stableMeasure`.
* `Papers.arxiv_2606_30400.stableProductMeasure` and
  `Papers.arxiv_2606_30400.stableVectorRV` — explicit finite-product realization of the
  multivariate `1`-stable law `μ_{Γ, γ}` for finitely supported `Γ`.
* `Papers.arxiv_2606_30400.stableVectorMeasure` — canonical multivariate `1`-stable
  probability measure `μ_{Γ, γ}` on `Fin n → ℝ`, with uniqueness via `Measure.ext_of_charFun`
  on `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2606_30400.signedIntegral` and
  `Papers.arxiv_2606_30400.signedIntegral_eq_sum` — signed integration via the Jordan
  decomposition and its finite-sum formula for finitely supported signed measures.
* `Papers.arxiv_2606_30400.exists_stableRealization_ne_sum` — realization of `Λ` as
  a pair of `1`-stable laws with matching `k`-marginals and distinct deterministic coordinate sums.
* `Papers.arxiv_2606_30400.exists_stableRealization_ne_sum_three_one_witness` —
  concrete non-vacuity witness for `n = 3`, `k = 1` via a 6-point zero-sum signed measure.

## Source correspondence

* Section 1.3 (`\label{prop:stable}`, `expecting.tex`, lines 306–365).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2606_30400

/-! ### Shape-1 skewed characteristic exponent -/

/-- The characteristic exponent `Φ(u) = |u| + i * (2 / π) * u * log |u|` for a totally skewed
`1`-stable law, with the convention `0 * log |0| = 0`. -/
def stablePhi (u : ℝ) : ℂ :=
  (|u| : ℝ) + Complex.I * (((2 / Real.pi) * u * Real.log |u| : ℝ) : ℂ)

/-- Definitional expansion of `stablePhi`. -/
theorem stablePhi_def (u : ℝ) :
    stablePhi u = |u| + Complex.I * ((2 / Real.pi) * u * Real.log |u|) := by
  simp [stablePhi]

@[simp, grind =]
theorem stablePhi_zero : stablePhi 0 = 0 := by
  simp [stablePhi]

@[simp, grind =]
theorem stablePhi_re (u : ℝ) : (stablePhi u).re = |u| := by
  simp [stablePhi]

@[simp, grind =]
theorem stablePhi_im (u : ℝ) : (stablePhi u).im = (2 / Real.pi) * u * Real.log |u| := by
  simp [stablePhi]

/-- Reflection of the argument conjugates `stablePhi`. -/
theorem stablePhi_neg (u : ℝ) : stablePhi (-u) = starRingEnd ℂ (stablePhi u) := by
  apply Complex.ext <;> simp

/-- `stablePhi` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_stablePhi : Continuous stablePhi := by
  have hlog : Continuous (fun u : ℝ ↦ u * Real.log |u|) := by
    simpa only [Real.log_abs] using Real.continuous_mul_log
  rw [show stablePhi = fun u : ℝ ↦
      ((|u| : ℝ) : ℂ) + Complex.I * (((2 / Real.pi) * (u * Real.log |u|) : ℝ) : ℂ) from
    funext fun u ↦ by simp [stablePhi, mul_assoc]]
  exact (Complex.continuous_ofReal.comp continuous_abs).add
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul hlog)))

/-! ### Bridge to `TauCeti.Probability.stableMeasure` -/

/-- The `1`-dimensional totally skewed `1`-stable law with scale `s` and `S₁`-location `0`,
realized in Nolan's `S₀` parameterization via `TauCeti.Probability.stableMeasure`. -/
def skewOneStableLaw (s : ℝ≥0) : Measure ℝ :=
  TauCeti.Probability.stableMeasure 1 1 s (2 / Real.pi * (s : ℝ) * Real.log (s : ℝ))

/-- Definitional expansion of `skewOneStableLaw`. -/
theorem skewOneStableLaw_def (s : ℝ≥0) :
    skewOneStableLaw s =
      TauCeti.Probability.stableMeasure 1 1 s (2 / Real.pi * (s : ℝ) * Real.log (s : ℝ)) := by
  rfl

/-- `skewOneStableLaw s` is a probability measure for every nonnegative scale `s`. -/
theorem isProbabilityMeasure_skewOneStableLaw (s : ℝ≥0) :
    IsProbabilityMeasure (skewOneStableLaw s) :=
  TauCeti.Probability.isProbabilityMeasure_stableMeasure ⟨one_pos, one_le_two⟩ (by norm_num) _ _

/-- Typeclass instance registering `skewOneStableLaw s` as a probability measure. -/
instance instIsProbabilityMeasureSkewOneStableLaw (s : ℝ≥0) :
    IsProbabilityMeasure (skewOneStableLaw s) :=
  isProbabilityMeasure_skewOneStableLaw s

@[simp, grind =]
theorem skewOneStableLaw_zero : skewOneStableLaw 0 = Measure.dirac 0 := by
  rw [skewOneStableLaw_def]
  simp

/-- The characteristic function of `skewOneStableLaw s` is `exp (-s * stablePhi u)`. -/
theorem charFun_skewOneStableLaw (s : ℝ≥0) (u : ℝ) :
    charFun (skewOneStableLaw s) u = Complex.exp (-(s : ℂ) * stablePhi u) := by
  have hα : (1 : ℝ) ∈ Set.Ioc 0 2 := ⟨one_pos, one_le_two⟩
  have hβ : |(1 : ℝ)| ≤ 1 := by norm_num
  rw [skewOneStableLaw_def, TauCeti.Probability.charFun_stableMeasure hα hβ,
    TauCeti.Probability.stableCharacteristicExponent_add_location_eq_s1_one]
  have hs1 : TauCeti.Probability.stableS1Location 1 1 s
      (2 / Real.pi * (s : ℝ) * Real.log (s : ℝ)) = 0 := by
    rw [TauCeti.Probability.stableS1Location_one]
    ring
  rw [hs1, zero_mul, zero_sub]
  congr 1
  apply Complex.ext
  · simp [abs_mul, NNReal.abs_eq]
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, Complex.I_re,
      mul_one, zero_mul, add_zero, Complex.neg_im, Complex.neg_re, Complex.ofReal_re,
      mul_zero, neg_zero, stablePhi_im]
    ring

/-- At zero scale, the characteristic function of `skewOneStableLaw 0` is identically `1`. -/
theorem charFun_skewOneStableLaw_zero (u : ℝ) :
    charFun (skewOneStableLaw 0) u = 1 := by
  rw [charFun_skewOneStableLaw]
  simp

/-! ### Euclidean characteristic function bridge and finite-support integration -/

private lemma measurable_cexp_sum_mul {ι : Type*} [Fintype ι] (t : ι → ℝ) :
    Measurable (fun x : ι → ℝ ↦ Complex.exp ((∑ i, t i * x i : ℝ) * Complex.I)) :=
  Complex.continuous_exp.measurable.comp
    ((Complex.continuous_ofReal.measurable.comp
      (Finset.measurable_sum _ fun i _ ↦
        measurable_const.mul (measurable_pi_apply i))).mul measurable_const)

private lemma charFun_map_toLp_apply {ι : Type*} [Fintype ι] (μ : Measure (ι → ℝ))
    (t : EuclideanSpace ℝ ι) :
    charFun (μ.map (WithLp.toLp 2)) t =
      ∫ x, Complex.exp ((∑ i, t i * x i : ℝ) * Complex.I) ∂μ := by
  rw [charFun_apply, integral_map (WithLp.measurable_toLp 2 (ι → ℝ)).aemeasurable]
  · refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    congr 2
  · exact ((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_inner.comp
        (continuous_id.prodMk continuous_const))).mul continuous_const)).measurable
      ).aestronglyMeasurable

private theorem measure_ext_of_integral_cexp_sum_mul {ι : Type*} [Fintype ι]
    {μ ν : Measure (ι → ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ t : ι → ℝ,
      ∫ x, Complex.exp ((∑ i, t i * x i : ℝ) * Complex.I) ∂μ =
        ∫ x, Complex.exp ((∑ i, t i * x i : ℝ) * Complex.I) ∂ν) :
    μ = ν := by
  refine (MeasurableEquiv.toLp 2 (ι → ℝ)).map_measurableEquiv_injective ?_
  rw [MeasurableEquiv.coe_toLp]
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_map_toLp_apply, charFun_map_toLp_apply]
  exact h t.ofLp

private lemma integrable_of_finset_compl_eq_zero {α E : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E]
    {μ : Measure α} [IsFiniteMeasure μ] {S : Finset α} (hS : μ (S : Set α)ᶜ = 0)
    (f : α → E) : Integrable f μ := by
  have hrestrict : μ.restrict (S : Set α) = μ :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hS)
  simpa only [IntegrableOn, hrestrict] using (IntegrableOn.finset (μ := μ) (s := S) (f := f))

private lemma integral_eq_sum_of_finset_compl_eq_zero {α E : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure α} [IsFiniteMeasure μ] {S : Finset α} (hS : μ (S : Set α)ᶜ = 0)
    (f : α → E) : ∫ a, f a ∂μ = ∑ a ∈ S, μ.real {a} • f a := by
  rw [integral_eq_setIntegral (ae_iff.2 hS) f, setIntegral_finset S IntegrableOn.finset]

/-! ### Multivariate `1`-stable probability law `μ_{Γ, γ}` -/

/-- Product probability measure on `S → ℝ` whose coordinate at `a : S` has law
`skewOneStableLaw (Real.toNNReal (Γ.real {a.1}))`. -/
def stableProductMeasure {n : ℕ} (S : Finset (Fin n → ℝ)) (Γ : Measure (Fin n → ℝ)) :
    Measure (S → ℝ) :=
  Measure.pi fun a : S ↦ skewOneStableLaw (Real.toNNReal (Γ.real {a.1}))

/-- Definitional expansion of `stableProductMeasure`. -/
theorem stableProductMeasure_def {n : ℕ} (S : Finset (Fin n → ℝ)) (Γ : Measure (Fin n → ℝ)) :
    stableProductMeasure S Γ =
      Measure.pi fun a : S ↦ skewOneStableLaw (Real.toNNReal (Γ.real {a.1})) := by
  rfl

/-- `stableProductMeasure S Γ` is a probability measure on `S → ℝ`. -/
theorem isProbabilityMeasure_stableProductMeasure {n : ℕ} (S : Finset (Fin n → ℝ))
    (Γ : Measure (Fin n → ℝ)) : IsProbabilityMeasure (stableProductMeasure S Γ) := by
  rw [stableProductMeasure_def]
  exact Measure.pi.instIsProbabilityMeasure _

/-- Typeclass instance registering `stableProductMeasure S Γ` as a probability measure. -/
instance instIsProbabilityMeasureStableProductMeasure {n : ℕ} (S : Finset (Fin n → ℝ))
    (Γ : Measure (Fin n → ℝ)) : IsProbabilityMeasure (stableProductMeasure S Γ) :=
  isProbabilityMeasure_stableProductMeasure S Γ

/-- Random vector `γ + ∑ a : S, (ω a) • a.1` realizing the multivariate `1`-stable law `μ_{Γ, γ}`
from independent coordinate variables `ω : S → ℝ`. -/
def stableVectorRV {n : ℕ} (S : Finset (Fin n → ℝ)) (γ : Fin n → ℝ) (ω : S → ℝ) :
    Fin n → ℝ :=
  γ + ∑ a : S, (ω a) • a.1

/-- Definitional expansion of `stableVectorRV`. -/
theorem stableVectorRV_def {n : ℕ} (S : Finset (Fin n → ℝ)) (γ : Fin n → ℝ) (ω : S → ℝ) :
    stableVectorRV S γ ω = γ + ∑ a : S, (ω a) • a.1 := by
  rfl

@[simp, grind =]
theorem stableVectorRV_apply {n : ℕ} (S : Finset (Fin n → ℝ)) (γ : Fin n → ℝ) (ω : S → ℝ)
    (i : Fin n) :
    stableVectorRV S γ ω i = γ i + ∑ a : S, ω a * a.1 i := by
  simp [stableVectorRV]

/-- `stableVectorRV S γ` is measurable as a finite affine combination of coordinate projections. -/
@[fun_prop]
theorem measurable_stableVectorRV {n : ℕ} (S : Finset (Fin n → ℝ)) (γ : Fin n → ℝ) :
    Measurable (stableVectorRV S γ) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  simp_rw [stableVectorRV_apply]
  refine measurable_const.add (Finset.measurable_sum _ fun a _ ↦ ?_)
  exact (measurable_pi_apply a).mul measurable_const

/-- If every vector in `S` has zero coordinate sum, then `stableVectorRV S γ` has constant
coordinate sum `∑ i, γ i` everywhere. -/
theorem sum_stableVectorRV_of_mem_hyperplane {n : ℕ} {S : Finset (Fin n → ℝ)}
    (hS : ∀ a ∈ S, ∑ i, a i = 0) (γ : Fin n → ℝ) (ω : S → ℝ) :
    ∑ i, stableVectorRV S γ ω i = ∑ i, γ i := by
  simp_rw [stableVectorRV_apply, Finset.sum_add_distrib]
  have hzero : ∑ i : Fin n, ∑ a : S, ω a * a.1 i = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [← Finset.mul_sum, hS a.1 a.2, mul_zero]
  rw [hzero, add_zero]

/-- Characteristic function of the pushforward of `stableProductMeasure S Γ` under
`stableVectorRV S γ`. -/
theorem integral_cexp_map_stableVectorRV {n : ℕ} (S : Finset (Fin n → ℝ))
    (Γ : Measure (Fin n → ℝ)) [IsFiniteMeasure Γ] (hS : Γ (S : Set _)ᶜ = 0)
    (γ t : Fin n → ℝ) :
    ∫ x, Complex.exp ((∑ i, t i * x i : ℝ) * Complex.I)
        ∂((stableProductMeasure S Γ).map (stableVectorRV S γ)) =
      Complex.exp (Complex.I * (∑ i, γ i * t i : ℝ) -
        ∫ a, stablePhi (∑ i, t i * a i) ∂Γ) := by
  rw [integral_map (measurable_stableVectorRV S γ).aemeasurable
    (measurable_cexp_sum_mul t).aestronglyMeasurable]
  have hexp : ∀ ω : S → ℝ,
      Complex.exp ((∑ i, t i * stableVectorRV S γ ω i : ℝ) * Complex.I) =
        Complex.exp ((∑ i, γ i * t i : ℝ) * Complex.I) *
          ∏ a : S, Complex.exp (((∑ i, t i * a.1 i) * ω a : ℝ) * Complex.I) := by
    intro ω
    have hdot : ∑ i, t i * stableVectorRV S γ ω i =
        (∑ i, γ i * t i) + ∑ a : S, (∑ i, t i * a.1 i) * ω a := by
      simp_rw [stableVectorRV_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hdot, Complex.ofReal_add, add_mul, Complex.exp_add, ← Complex.exp_sum]
    congr 2
    simp only [Complex.ofReal_sum, Finset.sum_mul]
  simp_rw [hexp, integral_const_mul, stableProductMeasure_def]
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun a : S ↦ fun u : ℝ ↦ Complex.exp (((∑ i, t i * a.1 i) * u : ℝ) * Complex.I))]
  have hfactor : ∀ a : S,
      (∫ u, Complex.exp (((∑ i, t i * a.1 i) * u : ℝ) * Complex.I)
        ∂skewOneStableLaw (Real.toNNReal (Γ.real {a.1}))) =
        Complex.exp (-(Γ.real {a.1} : ℂ) * stablePhi (∑ i, t i * a.1 i)) := by
    intro a
    simp_rw [Complex.ofReal_mul]
    rw [← charFun_apply_real, charFun_skewOneStableLaw,
      Real.coe_toNNReal _ measureReal_nonneg]
  simp_rw [hfactor, ← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  have hint : ∫ a, stablePhi (∑ i, t i * a i) ∂Γ =
      ∑ a : S, (Γ.real {a.1} : ℂ) * stablePhi (∑ i, t i * a.1 i) := by
    rw [integral_eq_sum_of_finset_compl_eq_zero hS]
    rw [← Finset.sum_coe_sort S (fun a ↦ Γ.real {a} • stablePhi (∑ i, t i * a i))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Complex.real_smul]
  rw [hint]
  simp_rw [neg_mul]
  rw [Finset.sum_neg_distrib, mul_comm Complex.I]
  ring

/-- The pushforward of `stableProductMeasure S Γ` under `stableVectorRV S γ` does not depend on
the choice of finite supporting set `S`. -/
theorem map_stableVectorRV_eq_of_finset {n : ℕ} {S₁ S₂ : Finset (Fin n → ℝ)}
    (Γ : Measure (Fin n → ℝ)) [IsFiniteMeasure Γ]
    (hS₁ : Γ (S₁ : Set _)ᶜ = 0) (hS₂ : Γ (S₂ : Set _)ᶜ = 0) (γ : Fin n → ℝ) :
    (stableProductMeasure S₁ Γ).map (stableVectorRV S₁ γ) =
      (stableProductMeasure S₂ Γ).map (stableVectorRV S₂ γ) := by
  refine measure_ext_of_integral_cexp_sum_mul fun t ↦ ?_
  rw [integral_cexp_map_stableVectorRV S₁ Γ hS₁ γ t,
    integral_cexp_map_stableVectorRV S₂ Γ hS₂ γ t]

/-- The canonical multivariate `1`-stable probability law `μ_{Γ, γ}` on `Fin n → ℝ` for a
finitely supported finite measure `Γ` and location vector `γ`. Returns `0` if `Γ` is not a
finitely supported finite measure. -/
def stableVectorMeasure {n : ℕ} (Γ : Measure (Fin n → ℝ)) (γ : Fin n → ℝ) :
    Measure (Fin n → ℝ) :=
  @dite (Measure (Fin n → ℝ))
    (IsFiniteMeasure Γ ∧ ∃ S : Finset (Fin n → ℝ), Γ (S : Set _)ᶜ = 0)
    (Classical.propDecidable _)
    (fun h ↦ (stableProductMeasure h.2.choose Γ).map (stableVectorRV h.2.choose γ))
    (fun _ ↦ 0)

/-- Definitional expansion of `stableVectorMeasure`. -/
theorem stableVectorMeasure_def {n : ℕ} (Γ : Measure (Fin n → ℝ)) (γ : Fin n → ℝ) :
    stableVectorMeasure Γ γ =
      @dite (Measure (Fin n → ℝ))
        (IsFiniteMeasure Γ ∧ ∃ S : Finset (Fin n → ℝ), Γ (S : Set _)ᶜ = 0)
        (Classical.propDecidable _)
        (fun h ↦ (stableProductMeasure h.2.choose Γ).map (stableVectorRV h.2.choose γ))
        (fun _ ↦ 0) := by
  rfl

/-- Outside the finitely supported finite-measure domain, `stableVectorMeasure` is zero. -/
theorem stableVectorMeasure_of_not_valid {n : ℕ} {Γ : Measure (Fin n → ℝ)}
    (h : ¬(IsFiniteMeasure Γ ∧ ∃ S : Finset (Fin n → ℝ), Γ (S : Set _)ᶜ = 0))
    (γ : Fin n → ℝ) :
    stableVectorMeasure Γ γ = 0 := by
  rw [stableVectorMeasure_def]
  exact dite_eq_right h

/-- On any finite supporting set `S`, `stableVectorMeasure Γ γ` equals the pushforward of
`stableProductMeasure S Γ` under `stableVectorRV S γ`. -/
theorem stableVectorMeasure_eq_map {n : ℕ} (S : Finset (Fin n → ℝ)) (Γ : Measure (Fin n → ℝ))
    [hfin : IsFiniteMeasure Γ] (hS : Γ (S : Set _)ᶜ = 0) (γ : Fin n → ℝ) :
    stableVectorMeasure Γ γ = (stableProductMeasure S Γ).map (stableVectorRV S γ) := by
  have h : IsFiniteMeasure Γ ∧ ∃ S' : Finset (Fin n → ℝ), Γ (S' : Set _)ᶜ = 0 := ⟨hfin, ⟨S, hS⟩⟩
  rw [stableVectorMeasure_def, dite_eq_left h]
  exact map_stableVectorRV_eq_of_finset Γ h.2.choose_spec hS γ

/-- `stableVectorRV S γ` has law `stableVectorMeasure Γ γ` under `stableProductMeasure S Γ`. -/
theorem hasLaw_stableVectorRV {n : ℕ} (S : Finset (Fin n → ℝ)) (Γ : Measure (Fin n → ℝ))
    [IsFiniteMeasure Γ] (hS : Γ (S : Set _)ᶜ = 0) (γ : Fin n → ℝ) :
    HasLaw (stableVectorRV S γ) (stableVectorMeasure Γ γ) (stableProductMeasure S Γ) where
  aemeasurable := (measurable_stableVectorRV S γ).aemeasurable
  map_eq := (stableVectorMeasure_eq_map S Γ hS γ).symm

/-- `stableVectorMeasure Γ γ` is a probability measure whenever `Γ` is a finitely supported
finite measure. -/
theorem isProbabilityMeasure_stableVectorMeasure {n : ℕ} (Γ : Measure (Fin n → ℝ))
    [IsFiniteMeasure Γ] (hΓ : ∃ S : Finset (Fin n → ℝ), Γ (S : Set _)ᶜ = 0) (γ : Fin n → ℝ) :
    IsProbabilityMeasure (stableVectorMeasure Γ γ) := by
  obtain ⟨S, hS⟩ := hΓ
  rw [stableVectorMeasure_eq_map S Γ hS γ]
  infer_instance

/-- Characteristic function of `stableVectorMeasure Γ γ` evaluated at `t : Fin n → ℝ`. -/
theorem integral_cexp_stableVectorMeasure {n : ℕ} (Γ : Measure (Fin n → ℝ))
    [IsFiniteMeasure Γ] (hΓ : ∃ S : Finset (Fin n → ℝ), Γ (S : Set _)ᶜ = 0)
    (γ t : Fin n → ℝ) :
    ∫ x, Complex.exp ((∑ i, t i * x i : ℝ) * Complex.I) ∂(stableVectorMeasure Γ γ) =
      Complex.exp (Complex.I * (∑ i, γ i * t i : ℝ) -
        ∫ a, stablePhi (∑ i, t i * a i) ∂Γ) := by
  obtain ⟨S, hS⟩ := hΓ
  rw [stableVectorMeasure_eq_map S Γ hS γ]
  exact integral_cexp_map_stableVectorRV S Γ hS γ t

/-- Characteristic function of `stableVectorMeasure Γ γ` transported to `EuclideanSpace ℝ (Fin n)`.
-/
theorem charFun_map_toLp_stableVectorMeasure {n : ℕ} (Γ : Measure (Fin n → ℝ))
    [IsFiniteMeasure Γ] (hΓ : ∃ S : Finset (Fin n → ℝ), Γ (S : Set _)ᶜ = 0)
    (γ : Fin n → ℝ) (t : EuclideanSpace ℝ (Fin n)) :
    charFun ((stableVectorMeasure Γ γ).map (WithLp.toLp 2)) t =
      Complex.exp (Complex.I * (∑ i, γ i * t i : ℝ) -
        ∫ a, stablePhi (∑ i, t i * a i) ∂Γ) := by
  rw [charFun_map_toLp_apply]
  exact integral_cexp_stableVectorMeasure Γ hΓ γ t.ofLp

/-- Extensionality of `stableVectorMeasure` via `Measure.ext_of_charFun` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem stableVectorMeasure_eq_of_charFun {n : ℕ} {Γ₁ Γ₂ : Measure (Fin n → ℝ)}
    [IsFiniteMeasure Γ₁] [IsFiniteMeasure Γ₂]
    (hΓ₁ : ∃ S : Finset (Fin n → ℝ), Γ₁ (S : Set _)ᶜ = 0)
    (hΓ₂ : ∃ S : Finset (Fin n → ℝ), Γ₂ (S : Set _)ᶜ = 0)
    {γ₁ γ₂ : Fin n → ℝ}
    (h : charFun ((stableVectorMeasure Γ₁ γ₁).map (WithLp.toLp 2)) =
      charFun ((stableVectorMeasure Γ₂ γ₂).map (WithLp.toLp 2))) :
    stableVectorMeasure Γ₁ γ₁ = stableVectorMeasure Γ₂ γ₂ := by
  have hP₁ : IsProbabilityMeasure (stableVectorMeasure Γ₁ γ₁) :=
    isProbabilityMeasure_stableVectorMeasure Γ₁ hΓ₁ γ₁
  have hP₂ : IsProbabilityMeasure (stableVectorMeasure Γ₂ γ₂) :=
    isProbabilityMeasure_stableVectorMeasure Γ₂ hΓ₂ γ₂
  refine (MeasurableEquiv.toLp 2 (Fin n → ℝ)).map_measurableEquiv_injective ?_
  rw [MeasurableEquiv.coe_toLp]
  exact Measure.ext_of_charFun h

/-! ### Finitely supported `SignedMeasure` integration -/

/-- Signed integral of `f` against a signed measure `Λ`, defined via the Jordan decomposition
as `∫ a, f a ∂Λ⁺ - ∫ a, f a ∂Λ⁻`. -/
def signedIntegral {α : Type*} [MeasurableSpace α] (Λ : SignedMeasure α) (f : α → ℝ) : ℝ :=
  (∫ a, f a ∂Λ.toJordanDecomposition.posPart) - (∫ a, f a ∂Λ.toJordanDecomposition.negPart)

/-- Definitional expansion of `signedIntegral`. -/
theorem signedIntegral_def {α : Type*} [MeasurableSpace α] (Λ : SignedMeasure α) (f : α → ℝ) :
    signedIntegral Λ f =
      (∫ a, f a ∂Λ.toJordanDecomposition.posPart) -
        (∫ a, f a ∂Λ.toJordanDecomposition.negPart) := by
  rfl

/-- If `Λ.totalVariation sᶜ = 0`, then `Λ.toJordanDecomposition.posPart sᶜ = 0`. -/
theorem posPart_compl_eq_zero_of_totalVariation_compl_eq_zero {α : Type*} [MeasurableSpace α]
    {Λ : SignedMeasure α} {s : Set α} (hs : Λ.totalVariation sᶜ = 0) :
    Λ.toJordanDecomposition.posPart sᶜ = 0 :=
  ((Λ.totalVariation_absolutelyContinuous_iff Λ.totalVariation).mp
    Measure.AbsolutelyContinuous.rfl).1 hs

/-- If `Λ.totalVariation sᶜ = 0`, then `Λ.toJordanDecomposition.negPart sᶜ = 0`. -/
theorem negPart_compl_eq_zero_of_totalVariation_compl_eq_zero {α : Type*} [MeasurableSpace α]
    {Λ : SignedMeasure α} {s : Set α} (hs : Λ.totalVariation sᶜ = 0) :
    Λ.toJordanDecomposition.negPart sᶜ = 0 :=
  ((Λ.totalVariation_absolutelyContinuous_iff Λ.totalVariation).mp
    Measure.AbsolutelyContinuous.rfl).2 hs

@[simp, grind =]
theorem signedIntegral_zero {α : Type*} [MeasurableSpace α] (f : α → ℝ) :
    signedIntegral (0 : SignedMeasure α) f = 0 := by
  simp [signedIntegral, SignedMeasure.toJordanDecomposition_zero]

/-- Negating the signed measure negates `signedIntegral`. -/
theorem signedIntegral_neg {α : Type*} [MeasurableSpace α] (Λ : SignedMeasure α) (f : α → ℝ) :
    signedIntegral (-Λ) f = -signedIntegral Λ f := by
  simp [signedIntegral, SignedMeasure.toJordanDecomposition_neg]

/-- Jordan-split finite-sum formula for `signedIntegral` against a finitely supported signed
measure. -/
theorem signedIntegral_eq_sum_jordan {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (Λ : SignedMeasure α) (f : α → ℝ) {S : Finset α}
    (hS : Λ.totalVariation (S : Set α)ᶜ = 0) :
    signedIntegral Λ f =
      (∑ a ∈ S, Λ.toJordanDecomposition.posPart.real {a} * f a) -
        (∑ a ∈ S, Λ.toJordanDecomposition.negPart.real {a} * f a) := by
  rw [signedIntegral_def,
    integral_eq_sum_of_finset_compl_eq_zero
      (posPart_compl_eq_zero_of_totalVariation_compl_eq_zero hS) f,
    integral_eq_sum_of_finset_compl_eq_zero
      (negPart_compl_eq_zero_of_totalVariation_compl_eq_zero hS) f]
  simp only [smul_eq_mul]

/-- Finite-sum formula for `signedIntegral` against a finitely supported signed measure. -/
theorem signedIntegral_eq_sum {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (Λ : SignedMeasure α) (f : α → ℝ) {S : Finset α}
    (hS : Λ.totalVariation (S : Set α)ᶜ = 0) :
    signedIntegral Λ f = ∑ a ∈ S, Λ {a} * f a := by
  rw [signedIntegral_eq_sum_jordan Λ f hS, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [SignedMeasure.apply_eq_posPart_real_sub_negPart_real Λ (measurableSet_singleton a), sub_mul]

/-- Additivity of `signedIntegral` for finitely supported signed measures. -/
theorem signedIntegral_add_fun {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (Λ : SignedMeasure α) {S : Finset α} (hS : Λ.totalVariation (S : Set α)ᶜ = 0)
    (f g : α → ℝ) :
    signedIntegral Λ (fun a ↦ f a + g a) = signedIntegral Λ f + signedIntegral Λ g := by
  rw [signedIntegral_eq_sum Λ _ hS, signedIntegral_eq_sum Λ f hS, signedIntegral_eq_sum Λ g hS,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ mul_add _ _ _

/-- Scalar homogeneity of `signedIntegral` for finitely supported signed measures. -/
theorem signedIntegral_const_mul {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (Λ : SignedMeasure α) {S : Finset α} (hS : Λ.totalVariation (S : Set α)ᶜ = 0)
    (c : ℝ) (f : α → ℝ) :
    signedIntegral Λ (fun a ↦ c * f a) = c * signedIntegral Λ f := by
  rw [signedIntegral_eq_sum Λ _ hS, signedIntegral_eq_sum Λ f hS, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ by ring

/-! ### Proposition 1 (`prop:stable`): Stable realization with matched marginals -/

private lemma sum_restrict_eq_sum_ext {n : ℕ} (T : Finset (Fin n)) (t : T → ℝ) (x : Fin n → ℝ) :
    ∑ i : T, t i * x i.1 =
      ∑ j : Fin n, (if hj : j ∈ T then t ⟨j, hj⟩ else 0) * x j := by
  classical
  let tExt : Fin n → ℝ := fun j ↦ if hj : j ∈ T then t ⟨j, hj⟩ else 0
  have hsub : ∑ j : Fin n, tExt j * x j = ∑ j ∈ T, tExt j * x j := by
    refine (Finset.sum_subset (Finset.subset_univ T) fun j _ hj ↦ ?_).symm
    simp [tExt, hj]
  rw [hsub, ← Finset.sum_coe_sort T (fun j ↦ tExt j * x j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [tExt, i.2]

private lemma signed_stablePhi_integral_diff {n : ℕ} (Λ : SignedMeasure (Fin n → ℝ))
    {S : Finset (Fin n → ℝ)} (hS : Λ.totalVariation (S : Set _)ᶜ = 0)
    (T : Finset (Fin n)) (t : T → ℝ) (ℓ : Fin n → ℝ)
    (habs : signedIntegral Λ (fun a ↦ |∑ i : T, t i * a i|) = 0)
    (hlog : signedIntegral Λ (fun a ↦ (∑ i : T, t i * a i) * Real.log |∑ i : T, t i * a i|) =
      ∑ i : T, t i * ℓ i) :
    (∫ a, stablePhi (∑ i : T, t i * a i) ∂Λ.toJordanDecomposition.posPart) -
      (∫ a, stablePhi (∑ i : T, t i * a i) ∂Λ.toJordanDecomposition.negPart) =
      Complex.I * (((2 / Real.pi) * ∑ i : T, t i * ℓ i : ℝ) : ℂ) := by
  have hS₁ : Λ.toJordanDecomposition.posPart (S : Set _)ᶜ = 0 :=
    posPart_compl_eq_zero_of_totalVariation_compl_eq_zero hS
  have hS₂ : Λ.toJordanDecomposition.negPart (S : Set _)ᶜ = 0 :=
    negPart_compl_eq_zero_of_totalVariation_compl_eq_zero hS
  let f : (Fin n → ℝ) → ℂ := fun a ↦ stablePhi (∑ i : T, t i * a i)
  have hf₁ : Integrable f Λ.toJordanDecomposition.posPart :=
    integrable_of_finset_compl_eq_zero hS₁ f
  have hf₂ : Integrable f Λ.toJordanDecomposition.negPart :=
    integrable_of_finset_compl_eq_zero hS₂ f
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_zero]
    rw [← RCLike.re_to_complex, ← RCLike.re_to_complex, ← integral_re hf₁, ← integral_re hf₂]
    simpa only [RCLike.re_to_complex, f, stablePhi_re, ← signedIntegral_def] using habs
  · simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, one_mul, zero_mul, zero_add]
    rw [← RCLike.im_to_complex, ← RCLike.im_to_complex, ← integral_im hf₁, ← integral_im hf₂]
    simp only [RCLike.im_to_complex, f, stablePhi_im, mul_assoc]
    rw [integral_const_mul, integral_const_mul, ← mul_sub]
    rw [← signedIntegral_def, hlog]

/-- **Stable realization of a signed measure on the zero-sum hyperplane.**
For any dimensions `n k : ℕ`, given a finitely supported finite signed measure `Λ` supported on
`{a : Fin n → ℝ | ∑ i, a i = 0}` whose `k`-dimensional linear projections have vanishing
absolute-value integrals and linear logarithmic integrals `t ↦ ∑ i : T, t i * ℓ i` with
`∑ i, ℓ i ≠ 0`, there exist two probability spaces and measurable random vectors `X₁`, `X₂` with
identical `k`-dimensional marginals and distinct deterministic coordinate sums. -/
theorem exists_stableRealization_ne_sum {n k : ℕ}
    (Λ : SignedMeasure (Fin n → ℝ))
    (hΛ_supp : ∃ S : Finset (Fin n → ℝ),
      (∀ a ∈ S, ∑ i, a i = 0) ∧ Λ.totalVariation (S : Set (Fin n → ℝ))ᶜ = 0)
    (ℓ : Fin n → ℝ)
    (hΛ_abs : ∀ T : Finset (Fin n), T.card = k → ∀ t : T → ℝ,
      signedIntegral Λ (fun a ↦ |∑ i : T, t i * a i|) = 0)
    (hΛ_log : ∀ T : Finset (Fin n), T.card = k → ∀ t : T → ℝ,
      signedIntegral Λ (fun a ↦ (∑ i : T, t i * a i) * Real.log |∑ i : T, t i * a i|) =
        ∑ i : T, t i * ℓ i)
    (hℓ : ∑ i, ℓ i ≠ 0) :
    ∃ (Ω₁ Ω₂ : Type) (_ : MeasurableSpace Ω₁) (_ : MeasurableSpace Ω₂)
      (P₁ : Measure Ω₁) (P₂ : Measure Ω₂)
      (_ : IsProbabilityMeasure P₁) (_ : IsProbabilityMeasure P₂)
      (X₁ : Ω₁ → Fin n → ℝ) (X₂ : Ω₂ → Fin n → ℝ),
      Measurable X₁ ∧ Measurable X₂ ∧
      (∀ T : Finset (Fin n), T.card = k →
        IdentDistrib (fun ω (i : T) ↦ X₁ ω i) (fun ω (i : T) ↦ X₂ ω i) P₁ P₂) ∧
      ∃ c₁ c₂ : ℝ, c₁ ≠ c₂ ∧ (∀ ω, ∑ i, X₁ ω i = c₁) ∧ (∀ ω, ∑ i, X₂ ω i = c₂) := by
  obtain ⟨S, hSH, hS⟩ := hΛ_supp
  let Γ₁ := Λ.toJordanDecomposition.posPart
  let Γ₂ := Λ.toJordanDecomposition.negPart
  have hS₁ : Γ₁ (S : Set (Fin n → ℝ))ᶜ = 0 :=
    posPart_compl_eq_zero_of_totalVariation_compl_eq_zero hS
  have hS₂ : Γ₂ (S : Set (Fin n → ℝ))ᶜ = 0 :=
    negPart_compl_eq_zero_of_totalVariation_compl_eq_zero hS
  let γ₁ : Fin n → ℝ := fun i ↦ (2 / Real.pi) * ℓ i
  let γ₂ : Fin n → ℝ := 0
  let P₁ : Measure (S → ℝ) := stableProductMeasure S Γ₁
  let P₂ : Measure (S → ℝ) := stableProductMeasure S Γ₂
  let X₁ : (S → ℝ) → Fin n → ℝ := stableVectorRV S γ₁
  let X₂ : (S → ℝ) → Fin n → ℝ := stableVectorRV S γ₂
  refine ⟨S → ℝ, S → ℝ, inferInstance, inferInstance, P₁, P₂, inferInstance, inferInstance,
    X₁, X₂, measurable_stableVectorRV S γ₁, measurable_stableVectorRV S γ₂, ?_, ?_⟩
  · intro T hT
    let Y₁ : (S → ℝ) → (T → ℝ) := fun ω i ↦ X₁ ω i.1
    let Y₂ : (S → ℝ) → (T → ℝ) := fun ω i ↦ X₂ ω i.1
    have hY₁ : Measurable Y₁ :=
      measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.1).comp (measurable_stableVectorRV S γ₁)
    have hY₂ : Measurable Y₂ :=
      measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.1).comp (measurable_stableVectorRV S γ₂)
    refine ⟨hY₁.aemeasurable, hY₂.aemeasurable, ?_⟩
    refine measure_ext_of_integral_cexp_sum_mul fun t ↦ ?_
    classical
    let tExt : Fin n → ℝ := fun j ↦ if hj : j ∈ T then t ⟨j, hj⟩ else 0
    have hchar_eval : ∀ (Γ : Measure (Fin n → ℝ)) [IsFiniteMeasure Γ]
        (hΓS : Γ (S : Set _)ᶜ = 0) (γ : Fin n → ℝ),
        ∫ y, Complex.exp ((∑ i : T, t i * y i : ℝ) * Complex.I)
            ∂((stableProductMeasure S Γ).map (fun ω (i : T) ↦ stableVectorRV S γ ω i.1)) =
          Complex.exp (Complex.I * (∑ i : T, t i * γ i.1 : ℝ) -
            ∫ a, stablePhi (∑ i : T, t i * a i.1) ∂Γ) := by
      intro Γ _ hΓS γ
      have hY : Measurable (fun ω (i : T) ↦ stableVectorRV S γ ω i.1) :=
        measurable_pi_iff.mpr fun i ↦
          (measurable_pi_apply i.1).comp (measurable_stableVectorRV S γ)
      rw [integral_map hY.aemeasurable (measurable_cexp_sum_mul t).aestronglyMeasurable]
      have hrew : (fun ω : S → ℝ ↦
          Complex.exp ((∑ i : T, t i * stableVectorRV S γ ω i.1 : ℝ) * Complex.I)) =
          fun ω : S → ℝ ↦
            Complex.exp ((∑ j : Fin n, tExt j * stableVectorRV S γ ω j : ℝ) * Complex.I) := by
        funext ω
        congr 2
        exact congrArg Complex.ofReal (sum_restrict_eq_sum_ext T t (stableVectorRV S γ ω))
      rw [hrew, ← integral_map (measurable_stableVectorRV S γ).aemeasurable
        (measurable_cexp_sum_mul tExt).aestronglyMeasurable]
      rw [integral_cexp_map_stableVectorRV S Γ hΓS γ tExt]
      congr 2
      · congr 1
        have hγ : ∑ j : Fin n, γ j * tExt j = ∑ i : T, t i * γ i.1 := by
          calc
            ∑ j : Fin n, γ j * tExt j = ∑ j : Fin n, tExt j * γ j := by
              refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
            _ = ∑ i : T, t i * γ i.1 := (sum_restrict_eq_sum_ext T t γ).symm
        rw [hγ]
      · refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
        dsimp only
        rw [sum_restrict_eq_sum_ext T t a]
    rw [hchar_eval Γ₁ hS₁ γ₁, hchar_eval Γ₂ hS₂ γ₂]
    congr 1
    have hdiff := signed_stablePhi_integral_diff Λ hS T t ℓ (hΛ_abs T hT t) (hΛ_log T hT t)
    have hγ₁ : ∑ i : T, t i * γ₁ i.1 = (2 / Real.pi) * ∑ i : T, t i * ℓ i.1 := by
      simp only [γ₁, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hγ₂ : ∑ i : T, t i * γ₂ i.1 = 0 := by simp [γ₂]
    rw [hγ₁, hγ₂, Complex.ofReal_zero, mul_zero, zero_sub]
    linear_combination -hdiff
  · refine ⟨∑ i, γ₁ i, ∑ i, γ₂ i, ?_,
      sum_stableVectorRV_of_mem_hyperplane hSH γ₁,
      sum_stableVectorRV_of_mem_hyperplane hSH γ₂⟩
    have hc1 : ∑ i, γ₁ i = (2 / Real.pi) * ∑ i, ℓ i := by
      simp only [γ₁, ← Finset.mul_sum]
    have hc2 : ∑ i, γ₂ i = 0 := by simp [γ₂]
    rw [hc1, hc2]
    exact mul_ne_zero (div_ne_zero two_ne_zero Real.pi_ne_zero) hℓ

/-- Integral corollary of `exists_stableRealization_ne_sum` for all `n k : ℕ`: the resulting
coordinate sums are integrable with unequal expectations. -/
theorem exists_stableRealization_integral_sum_ne {n k : ℕ}
    (Λ : SignedMeasure (Fin n → ℝ))
    (hΛ_supp : ∃ S : Finset (Fin n → ℝ),
      (∀ a ∈ S, ∑ i, a i = 0) ∧ Λ.totalVariation (S : Set (Fin n → ℝ))ᶜ = 0)
    (ℓ : Fin n → ℝ)
    (hΛ_abs : ∀ T : Finset (Fin n), T.card = k → ∀ t : T → ℝ,
      signedIntegral Λ (fun a ↦ |∑ i : T, t i * a i|) = 0)
    (hΛ_log : ∀ T : Finset (Fin n), T.card = k → ∀ t : T → ℝ,
      signedIntegral Λ (fun a ↦ (∑ i : T, t i * a i) * Real.log |∑ i : T, t i * a i|) =
        ∑ i : T, t i * ℓ i)
    (hℓ : ∑ i, ℓ i ≠ 0) :
    ∃ (Ω₁ Ω₂ : Type) (_ : MeasurableSpace Ω₁) (_ : MeasurableSpace Ω₂)
      (P₁ : Measure Ω₁) (P₂ : Measure Ω₂)
      (_ : IsProbabilityMeasure P₁) (_ : IsProbabilityMeasure P₂)
      (X₁ : Ω₁ → Fin n → ℝ) (X₂ : Ω₂ → Fin n → ℝ),
      Measurable X₁ ∧ Measurable X₂ ∧
      (∀ T : Finset (Fin n), T.card = k →
        IdentDistrib (fun ω (i : T) ↦ X₁ ω i) (fun ω (i : T) ↦ X₂ ω i) P₁ P₂) ∧
      Integrable (fun ω ↦ ∑ i, X₁ ω i) P₁ ∧ Integrable (fun ω ↦ ∑ i, X₂ ω i) P₂ ∧
      (∫ ω, ∑ i, X₁ ω i ∂P₁) ≠ ∫ ω, ∑ i, X₂ ω i ∂P₂ := by
  obtain ⟨Ω₁, Ω₂, m₁, m₂, P₁, P₂, hP₁, hP₂, X₁, X₂, hX₁, hX₂, hident, c₁, c₂, hne, hs₁, hs₂⟩ :=
    exists_stableRealization_ne_sum Λ hΛ_supp ℓ hΛ_abs hΛ_log hℓ
  refine ⟨Ω₁, Ω₂, m₁, m₂, P₁, P₂, hP₁, hP₂, X₁, X₂, hX₁, hX₂, hident, ?_, ?_, ?_⟩
  · simp only [hs₁]
    exact integrable_const c₁
  · simp only [hs₂]
    exact integrable_const c₂
  · simpa only [hs₁, hs₂, integral_const, probReal_univ, one_smul] using hne

/-! ### Concrete non-vacuity witness (`n = 3`, `k = 1`) -/

private lemma sum_singleton_subtype_eq {n : ℕ} (i : Fin n) (g : ({i} : Finset (Fin n)) → ℝ) :
    ∑ j : ({i} : Finset (Fin n)), g j = g ⟨i, Finset.mem_singleton_self i⟩ :=
  Finset.sum_eq_single ⟨i, Finset.mem_singleton_self i⟩
    (fun j _ hj ↦ False.elim (hj (Subtype.ext (Finset.mem_singleton.mp j.2))))
    (fun h ↦ False.elim (h (Finset.mem_univ _)))

/-- Non-vacuity check: for `n = 3` and `k = 1`, the 6-point signed measure
`(δ_{(2,-1,-1)} + δ_{(-1,2,-1)} + δ_{(-1,-1,2)}) - (δ_{(-2,1,1)} + δ_{(1,-2,1)} + δ_{(1,1,-2)})`
satisfies every hypothesis of `exists_stableRealization_ne_sum`. -/
theorem exists_stableRealization_ne_sum_three_one_witness :
    ∃ (Λ : SignedMeasure (Fin 3 → ℝ)) (ℓ : Fin 3 → ℝ),
      (∃ S : Finset (Fin 3 → ℝ),
        (∀ a ∈ S, ∑ i, a i = 0) ∧ Λ.totalVariation (S : Set (Fin 3 → ℝ))ᶜ = 0) ∧
      (∀ T : Finset (Fin 3), T.card = 1 → ∀ t : T → ℝ,
        signedIntegral Λ (fun a ↦ |∑ i : T, t i * a i|) = 0) ∧
      (∀ T : Finset (Fin 3), T.card = 1 → ∀ t : T → ℝ,
        signedIntegral Λ (fun a ↦ (∑ i : T, t i * a i) * Real.log |∑ i : T, t i * a i|) =
          ∑ i : T, t i * ℓ i) ∧
      ∑ i, ℓ i ≠ 0 := by
  let a₁ : Fin 3 → ℝ := ![2, -1, -1]
  let a₂ : Fin 3 → ℝ := ![-1, 2, -1]
  let a₃ : Fin 3 → ℝ := ![-1, -1, 2]
  let b₁ : Fin 3 → ℝ := ![-2, 1, 1]
  let b₂ : Fin 3 → ℝ := ![1, -2, 1]
  let b₃ : Fin 3 → ℝ := ![1, 1, -2]
  let μPos : Measure (Fin 3 → ℝ) := Measure.dirac a₁ + Measure.dirac a₂ + Measure.dirac a₃
  let μNeg : Measure (Fin 3 → ℝ) := Measure.dirac b₁ + Measure.dirac b₂ + Measure.dirac b₃
  have ha₁_ne_b : ∀ x ∈ ({b₁, b₂, b₃} : Set (Fin 3 → ℝ)), a₁ ≠ x := by
    intro x hx h
    rcases hx with rfl | rfl | rfl <;>
      have h0 := congrFun h 0 <;> norm_num [a₁, b₁, b₂, b₃] at h0
  have ha₂_ne_b : ∀ x ∈ ({b₁, b₂, b₃} : Set (Fin 3 → ℝ)), a₂ ≠ x := by
    intro x hx h
    rcases hx with rfl | rfl | rfl <;>
      have h1 := congrFun h 1 <;> norm_num [a₂, b₁, b₂, b₃] at h1
  have ha₃_ne_b : ∀ x ∈ ({b₁, b₂, b₃} : Set (Fin 3 → ℝ)), a₃ ≠ x := by
    intro x hx h
    rcases hx with rfl | rfl | rfl <;>
      have h2 := congrFun h 2 <;> norm_num [a₃, b₁, b₂, b₃] at h2
  let posSet : Set (Fin 3 → ℝ) := {a₁, a₂, a₃}
  have hpos_meas : MeasurableSet posSet := Set.Finite.measurableSet (by simp [posSet])
  have hms : μPos ⟂ₘ μNeg := by
    refine ⟨posSetᶜ, hpos_meas.compl, ?_, ?_⟩
    · simp [μPos, posSet]
    · rw [compl_compl]
      simp only [μNeg, add_apply, Measure.dirac_apply]
      have hb₁ : b₁ ∉ posSet := by
        rintro (h | h | h)
        · exact ha₁_ne_b b₁ (by simp) h.symm
        · exact ha₂_ne_b b₁ (by simp) h.symm
        · exact ha₃_ne_b b₁ (by simp) h.symm
      have hb₂ : b₂ ∉ posSet := by
        rintro (h | h | h)
        · exact ha₁_ne_b b₂ (by simp) h.symm
        · exact ha₂_ne_b b₂ (by simp) h.symm
        · exact ha₃_ne_b b₂ (by simp) h.symm
      have hb₃ : b₃ ∉ posSet := by
        rintro (h | h | h)
        · exact ha₁_ne_b b₃ (by simp) h.symm
        · exact ha₂_ne_b b₃ (by simp) h.symm
        · exact ha₃_ne_b b₃ (by simp) h.symm
      simp [hb₁, hb₂, hb₃]
  let j : JordanDecomposition (Fin 3 → ℝ) :=
    { posPart := μPos
      negPart := μNeg
      posPart_finite := inferInstance
      negPart_finite := inferInstance
      mutuallySingular := hms }
  let Λ : SignedMeasure (Fin 3 → ℝ) := j.toSignedMeasure
  have hj : Λ.toJordanDecomposition = j :=
    JordanDecomposition.toJordanDecomposition_toSignedMeasure j
  have hval : ∀ f : (Fin 3 → ℝ) → ℝ,
      signedIntegral Λ f = f a₁ + f a₂ + f a₃ - (f b₁ + f b₂ + f b₃) := by
    intro f
    have hint_dirac : ∀ x : Fin 3 → ℝ, Integrable f (Measure.dirac x) :=
      fun x ↦ integrable_dirac (by simp)
    rw [signedIntegral_def, hj]
    simp only [j, μPos, μNeg]
    rw [integral_add_measure ((hint_dirac a₁).add_measure (hint_dirac a₂)) (hint_dirac a₃),
      integral_add_measure (hint_dirac a₁) (hint_dirac a₂),
      integral_add_measure ((hint_dirac b₁).add_measure (hint_dirac b₂)) (hint_dirac b₃),
      integral_add_measure (hint_dirac b₁) (hint_dirac b₂)]
    simp only [integral_dirac]
  let ℓ : Fin 3 → ℝ := fun _ ↦ 4 * Real.log 2
  refine ⟨Λ, ℓ, ?_, ?_, ?_, ?_⟩
  · let S : Finset (Fin 3 → ℝ) := {a₁, a₂, a₃, b₁, b₂, b₃}
    refine ⟨S, ?_, ?_⟩
    · intro x hx
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [Fin.sum_univ_three, a₁, a₂, a₃, b₁, b₂, b₃] <;> norm_num
    · have htv : Λ.totalVariation ≪ μPos + μNeg := by
        rw [Λ.totalVariation_absolutelyContinuous_iff, hj]
        exact ⟨Measure.le_add_right le_rfl |>.absolutelyContinuous,
          Measure.le_add_left le_rfl |>.absolutelyContinuous⟩
      refine htv ?_
      have hdirac_null : ∀ x ∈ S, Measure.dirac x (S : Set (Fin 3 → ℝ))ᶜ = 0 := by
        intro x hx
        rw [Measure.dirac_apply' _ (Finset.measurableSet S).compl, Set.indicator_of_notMem]
        simpa using hx
      rw [add_apply, add_eq_zero]
      refine ⟨?_, ?_⟩
      · simp only [μPos, add_apply,
          hdirac_null a₁ (by simp [S]), hdirac_null a₂ (by simp [S]),
          hdirac_null a₃ (by simp [S]), add_zero]
      · simp only [μNeg, add_apply,
          hdirac_null b₁ (by simp [S]), hdirac_null b₂ (by simp [S]),
          hdirac_null b₃ (by simp [S]), add_zero]
  · intro T hT t
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hT
    let u : ℝ := t ⟨i, Finset.mem_singleton_self i⟩
    have hsum : ∀ a : Fin 3 → ℝ, (∑ j : ({i} : Finset (Fin 3)), t j * a j) = u * a i :=
      fun a ↦ sum_singleton_subtype_eq i (fun j ↦ t j * a j.1)
    rw [hval]
    simp_rw [hsum]
    have habs_id : |u * 2| + |u * (-1)| + |u * (-1)| -
        (|u * (-2)| + |u * 1| + |u * 1|) = 0 := by
      have h2u : |u * 2| = |u| * 2 := by rw [abs_mul]; norm_num
      have hn2u : |u * (-2)| = |u| * 2 := by rw [abs_mul]; norm_num
      have hn1u : |u * (-1)| = |u| := by rw [abs_mul]; norm_num
      have h1u : |u * 1| = |u| := by rw [abs_mul]; norm_num
      rw [h2u, hn2u, hn1u, h1u]
      ring
    fin_cases i <;> (dsimp [a₁, a₂, a₃, b₁, b₂, b₃]; linarith [habs_id])
  · intro T hT t
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hT
    let u : ℝ := t ⟨i, Finset.mem_singleton_self i⟩
    have hsum : ∀ a : Fin 3 → ℝ, (∑ j : ({i} : Finset (Fin 3)), t j * a j) = u * a i :=
      fun a ↦ sum_singleton_subtype_eq i (fun j ↦ t j * a j.1)
    have hrhs : (∑ j : ({i} : Finset (Fin 3)), t j * ℓ j) = u * (4 * Real.log 2) :=
      sum_singleton_subtype_eq i (fun j ↦ t j * ℓ j.1)
    rw [hval, hrhs]
    simp_rw [hsum]
    have hid : (u * 2) * Real.log |u * 2| + (u * (-1)) * Real.log |u * (-1)| +
        (u * (-1)) * Real.log |u * (-1)| -
        ((u * (-2)) * Real.log |u * (-2)| + (u * 1) * Real.log |u * 1| +
          (u * 1) * Real.log |u * 1|) = u * (4 * Real.log 2) := by
      by_cases hu : u = 0
      · simp [hu]
      · have h2u : |u * 2| = |u| * 2 := by rw [abs_mul]; norm_num
        have hn2u : |u * (-2)| = |u| * 2 := by rw [abs_mul]; norm_num
        have hn1u : |u * (-1)| = |u| := by rw [abs_mul]; norm_num
        have h1u : |u * 1| = |u| := by rw [abs_mul]; norm_num
        rw [h2u, hn2u, hn1u, h1u, Real.log_mul (abs_ne_zero.mpr hu) (by norm_num)]
        ring
    fin_cases i <;> (dsimp [a₁, a₂, a₃, b₁, b₂, b₃]; linarith [hid])
  · simp only [ℓ, Fin.sum_univ_three]
    exact ne_of_gt (by positivity)

end Papers.arxiv_2606_30400
