module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Battey, Nancy Reid, "Induced
   replication and the assessment of models", arXiv:2603.27718 (v3),
   https://arxiv.org/abs/2603.27718. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Inhomogeneous Poisson Process Conditional Sufficiency Examples

This module formalizes the semiparametric inhomogeneous Poisson process non-matched examples,
truncated-exponential event-time densities, Laplace transforms, and time-rescaling formulas from
H. S. Battey and N. Reid, *Induced replication and the assessment of models* (`arXiv:2603.27718v3`),
under standard Lean axioms. The ordered-sample pushforward and conditional sum laws live in
`Papers.«arxiv-2603.27718».PoissonOrderedSamples`.

## Main declarations

* `Papers.«arxiv-2603.27718».expTrendIntensity`, `integral_expTrendIntensity`,
  `poissonJointLikelihood_eq`, `poissonConditionalOrderedPDF_eq`: exponential-trend Poisson
  intensity and nuisance elimination of `γ_i` by conditioning on event counts `M_i = m_i`.
* `Papers.«arxiv-2603.27718».truncExpPDFReal`, `truncExpMeasure`,
  `isProbabilityMeasure_truncExpMeasure`, `tendsto_truncExpKernel_zero`,
  `prod_ordered_truncExpPDFReal_eq`, `tendsto_prod_ordered_truncExpPDFReal_zero`,
  `laplace_truncExpPDFReal`: truncated-exponential density, probability measure, `β → 0` uniform
  limit, ordered product density, and Laplace transform.
* `Papers.«arxiv-2603.27718».quadTrendIntensity`, `powerLawIntensity`, `poissonCondLogLik`,
  `expTrend_invCumIntensity_right`, `powerLaw_invCumIntensity_right`,
  `log_prod_poissonConditionalOrderedPDF_eq`: quadratic and power-law sufficiency factorizations,
  inverse cumulative intensities, and conditional log-likelihood across `n` individuals.

## Source correspondence

* `inducedRepl20261115.tex` Example 2.3 (`examplePoisson`, `eqJointLik`, `eqConditionalPDF`,
  `eqIndivContributins`), lines 216–251.
* `inducedRepl20261115.tex` Section 8 (`secNumericalMain`), lines 720–727.
* `inducedRepl20261115.tex` Appendix A (`secLaplace`), lines 913–950.
-/

public section

namespace Papers.arxiv_2603_27718

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### Semiparametric Poisson process (`secPoisson`, `secSimPoisson`, `secLaplace`) -/

/-- Exponential-trend intensity `exp (γ + β t)` for baseline `γ` and ageing rate `β`. -/
noncomputable def expTrendIntensity (γ β t : ℝ) : ℝ := Real.exp (γ + β * t)
theorem expTrendIntensity_def (γ β : ℝ) :
    expTrendIntensity γ β = fun t ↦ Real.exp (γ + β * t) := by rfl
@[simp] theorem expTrendIntensity_apply (γ β t : ℝ) :
    expTrendIntensity γ β t = Real.exp (γ + β * t) := by rfl

/-- Exact integrated exponential-trend intensity over `[0, t₀]` for `β ≠ 0`. -/
theorem integral_expTrendIntensity (γ : ℝ) {β : ℝ} (hβ : β ≠ 0) (t₀ : ℝ) :
    ∫ u in (0 : ℝ)..t₀, expTrendIntensity γ β u = Real.exp γ * (Real.exp (β * t₀) - 1) / β := by
  rw [expTrendIntensity_def]
  have hd : ∀ u ∈ uIcc (0 : ℝ) t₀,
      HasDerivAt (fun x ↦ Real.exp (γ + β * x) / β) (Real.exp (γ + β * u)) u := fun u _ ↦ by
    simpa [mul_div_cancel_right₀ _ hβ] using
      (((hasDerivAt_id u).const_mul β |>.const_add γ).exp).div_const β
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Continuous.continuousOn (by fun_prop)).intervalIntegrable),
    mul_zero, add_zero, Real.exp_add]; ring

/-- Integrated exponential-trend intensity at `β = 0`. -/
theorem integral_expTrendIntensity_zero (γ t₀ : ℝ) :
    ∫ u in (0 : ℝ)..t₀, expTrendIntensity γ 0 u = Real.exp γ * t₀ := by simp [mul_comm]

private lemma tendsto_exp_mul_sub_one_div (t₀ : ℝ) :
    Tendsto (fun β : ℝ ↦ (Real.exp (β * t₀) - 1) / β) (nhdsWithin 0 {0}ᶜ) (nhds t₀) := by
  have hd : HasDerivAt (fun β : ℝ ↦ Real.exp (β * t₀)) t₀ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const t₀).exp
  exact (hasDerivAt_iff_tendsto_slope_zero.mp hd).congr fun β ↦ by simp [div_eq_inv_mul]

/-- Continuous limit of the integrated exponential-trend intensity as `β → 0`. -/
theorem tendsto_integral_expTrendIntensity (γ t₀ : ℝ) :
    Tendsto (fun β ↦ ∫ u in (0 : ℝ)..t₀, expTrendIntensity γ β u)
      (nhdsWithin 0 {0}ᶜ) (nhds (Real.exp γ * t₀)) := by
  refine ((tendsto_exp_mul_sub_one_div t₀).const_mul (Real.exp γ)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β hβ
  rw [← mul_div_assoc, ← integral_expTrendIntensity γ hβ t₀]

private lemma exp_mul_sub_one_div_pos {t₀ β : ℝ} (ht₀ : 0 < t₀) (hβ : β ≠ 0) :
    0 < (Real.exp (β * t₀) - 1) / β := by
  rcases lt_or_gt_of_ne hβ with hlt | hgt
  · exact div_pos_of_neg_of_neg
      (sub_neg.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hlt ht₀))) hlt
  · exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hgt ht₀))) hgt

/-- Strict positivity of the integrated exponential-trend intensity for `0 < t₀` and `β ≠ 0`. -/
theorem expTrendIntegrated_pos (γ : ℝ) {t₀ β : ℝ} (ht₀ : 0 < t₀) (hβ : β ≠ 0) :
    0 < ∫ u in (0 : ℝ)..t₀, expTrendIntensity γ β u ∧
      0 < Real.exp γ * (Real.exp (β * t₀) - 1) / β := by
  have hp : 0 < Real.exp γ * (Real.exp (β * t₀) - 1) / β := by
    rw [mul_div_assoc]; exact mul_pos (Real.exp_pos γ) (exp_mul_sub_one_div_pos ht₀ hβ)
  exact ⟨(integral_expTrendIntensity γ hβ t₀).symm ▸ hp, hp⟩

/-- Joint likelihood contribution under exponential-trend intensity, factoring through
`(m_i, ∑ j, t j)`. -/
theorem poissonJointLikelihood_eq {m_i : ℕ} (γ : ℝ) {β : ℝ} (hβ : β ≠ 0) (t₀ : ℝ)
    (t : Fin m_i → ℝ) :
    (∏ j, expTrendIntensity γ β (t j)) * Real.exp (-∫ u in (0 : ℝ)..t₀, expTrendIntensity γ β u) =
      Real.exp ((m_i : ℝ) * γ + β * (∑ j, t j) - Real.exp γ * (Real.exp (β * t₀) - 1) / β) := by
  rw [integral_expTrendIntensity γ hβ t₀]; simp only [expTrendIntensity_apply]
  rw [← Real.exp_sum, ← Real.exp_add]; congr 1
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum]; ring

/-- Conditional ordered event-time density given `M_i = m_i`, eliminating `γ`. -/
theorem poissonConditionalOrderedPDF_eq {m_i : ℕ} (γ : ℝ) {t₀ β : ℝ} (ht₀ : 0 < t₀) (hβ : β ≠ 0)
    (t : Fin m_i → ℝ) :
    let Λ : ℝ≥0 :=
      ⟨Real.exp γ * (Real.exp (β * t₀) - 1) / β, (expTrendIntegrated_pos γ ht₀ hβ).2.le⟩
    ((∏ j, expTrendIntensity γ β (t j)) *
        Real.exp (-∫ u in (0 : ℝ)..t₀, expTrendIntensity γ β u)) /
        ((poissonMeasure Λ) {m_i}).toReal =
      (m_i.factorial : ℝ) * β ^ m_i * Real.exp (β * ∑ j, t j) /
        (Real.exp (β * t₀) - 1) ^ m_i := by
  intro Λ
  have hpmf : ((poissonMeasure Λ) {m_i}).toReal =
      Real.exp (-(Λ : ℝ)) * (Λ : ℝ) ^ m_i / (m_i.factorial : ℝ) := by
    rw [← Measure.real_def, poissonMeasure_real_singleton]
  have hexp_ne : Real.exp (β * t₀) - 1 ≠ 0 := fun h0 ↦ by
    have := exp_mul_sub_one_div_pos ht₀ hβ; simp [h0] at this
  have hfac_ne : (m_i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m_i)
  rw [poissonJointLikelihood_eq γ hβ t₀ t, hpmf]
  change Real.exp ((m_i : ℝ) * γ + β * ∑ j, t j - (Λ : ℝ)) /
    (Real.exp (-(Λ : ℝ)) * (Real.exp γ * (Real.exp (β * t₀) - 1) / β) ^ m_i /
      (m_i.factorial : ℝ)) = _
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, div_pow, mul_pow, ← Real.exp_nat_mul]
  have h1 : Real.exp (-(Λ : ℝ)) ≠ 0 := Real.exp_ne_zero _
  have h2 : Real.exp ((m_i : ℝ) * γ) ≠ 0 := Real.exp_ne_zero _
  field_simp

/-- Truncated-exponential probability density `β exp (β t) / (exp (β t₀) - 1)` on `[0, t₀]`. -/
noncomputable def truncExpPDFReal (t₀ β t : ℝ) : ℝ :=
  if t ∈ Icc 0 t₀ then β * Real.exp (β * t) / (Real.exp (β * t₀) - 1) else 0
theorem truncExpPDFReal_def (t₀ β : ℝ) : truncExpPDFReal t₀ β = fun t ↦
    if t ∈ Icc 0 t₀ then β * Real.exp (β * t) / (Real.exp (β * t₀) - 1) else 0 := by rfl
@[simp] theorem truncExpPDFReal_apply (t₀ β t : ℝ) : truncExpPDFReal t₀ β t =
    if t ∈ Icc 0 t₀ then β * Real.exp (β * t) / (Real.exp (β * t₀) - 1) else 0 := by rfl

/-- Probability measure on `ℝ` with Lebesgue density `truncExpPDFReal t₀ β`. -/
noncomputable def truncExpMeasure (t₀ β : ℝ) : Measure ℝ :=
  volume.withDensity (fun t ↦ ENNReal.ofReal (truncExpPDFReal t₀ β t))
theorem truncExpMeasure_def (t₀ β : ℝ) : truncExpMeasure t₀ β =
    volume.withDensity (fun t ↦ ENNReal.ofReal (truncExpPDFReal t₀ β t)) := by rfl

/-- Strict positivity of `truncExpPDFReal t₀ β` on `[0, t₀]` and its kernel on `ℝ`. -/
theorem truncExpKernel_pos {t₀ β : ℝ} (ht₀ : 0 < t₀) (hβ : β ≠ 0) (t : ℝ) :
    (t ∈ Icc 0 t₀ → 0 < truncExpPDFReal t₀ β t) ∧
      0 < β * Real.exp (β * t) / (Real.exp (β * t₀) - 1) := by
  have hratio : 0 < β / (Real.exp (β * t₀) - 1) := by
    simpa [inv_div] using inv_pos.mpr (exp_mul_sub_one_div_pos ht₀ hβ)
  have hk : 0 < β * Real.exp (β * t) / (Real.exp (β * t₀) - 1) := by
    rw [mul_comm, mul_div_assoc]; exact mul_pos (Real.exp_pos _) hratio
  exact ⟨fun ht ↦ by simp [ht, hk], hk⟩

/-- Nonnegativity of `truncExpPDFReal t₀ β` for `0 < t₀` and `β ≠ 0`. -/
theorem truncExpPDFReal_nonneg {t₀ β : ℝ} (ht₀ : 0 < t₀) (hβ : β ≠ 0) (t : ℝ) :
    0 ≤ truncExpPDFReal t₀ β t := by
  rw [truncExpPDFReal_apply]; split_ifs; exacts [(truncExpKernel_pos ht₀ hβ t).2.le, le_refl 0]

/-- Measurability of `truncExpPDFReal t₀ β`. -/
theorem measurable_truncExpPDFReal (t₀ β : ℝ) : Measurable (truncExpPDFReal t₀ β) := by
  rw [truncExpPDFReal_def]; exact Measurable.ite measurableSet_Icc (by fun_prop) measurable_const

/-- The truncated-exponential density integrates to `1` over `ℝ`. -/
theorem integral_truncExpPDFReal {t₀ β : ℝ} (ht₀ : 0 < t₀) (hβ : β ≠ 0) :
    ∫ t, truncExpPDFReal t₀ β t = 1 := by
  have hind : truncExpPDFReal t₀ β =
      (Icc 0 t₀).indicator (fun t ↦ (β / (Real.exp (β * t₀) - 1)) * expTrendIntensity 0 β t) := by
    ext t; simp only [truncExpPDFReal_apply, indicator_apply, expTrendIntensity_apply, zero_add]
    split_ifs <;> ring
  rw [hind, integral_indicator measurableSet_Icc, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le ht₀.le, intervalIntegral.integral_const_mul,
    integral_expTrendIntensity 0 hβ t₀, Real.exp_zero, one_mul]
  have hexp_ne : Real.exp (β * t₀) - 1 ≠ 0 := fun h0 ↦ by
    have := exp_mul_sub_one_div_pos ht₀ hβ; simp [h0] at this
  field_simp

/-- `truncExpMeasure t₀ β` is a probability measure for `0 < t₀` and `β ≠ 0`. -/
theorem isProbabilityMeasure_truncExpMeasure {t₀ β : ℝ} (ht₀ : 0 < t₀) (hβ : β ≠ 0) :
    IsProbabilityMeasure (truncExpMeasure t₀ β) := by
  rw [isProbabilityMeasure_iff, truncExpMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  have hg : IntegrableOn (fun t : ℝ ↦ β * Real.exp (β * t) / (Real.exp (β * t₀) - 1))
      (Icc 0 t₀) volume := Continuous.continuousOn (by fun_prop) |>.integrableOn_Icc
  have hint : Integrable (truncExpPDFReal t₀ β) volume := by
    refine Integrable.mono' (hg.integrable_indicator measurableSet_Icc)
      (measurable_truncExpPDFReal t₀ β).aestronglyMeasurable ?_
    filter_upwards with t; rw [Real.norm_of_nonneg (truncExpPDFReal_nonneg ht₀ hβ t)]
    simp only [truncExpPDFReal_apply, indicator_apply]; split_ifs <;> exact le_refl _
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall (truncExpPDFReal_nonneg ht₀ hβ)),
    integral_truncExpPDFReal ht₀ hβ, ENNReal.ofReal_one]

/-- As `β → 0`, `truncExpPDFReal t₀ β` on `[0, t₀]` converges to the uniform density `t₀⁻¹`. -/
theorem tendsto_truncExpKernel_zero {t₀ : ℝ} (ht₀ : 0 < t₀) (t : ℝ) :
    (t ∈ Icc 0 t₀ → Tendsto (fun β ↦ truncExpPDFReal t₀ β t) (nhdsWithin 0 {0}ᶜ) (nhds t₀⁻¹)) ∧
      Tendsto (fun β ↦ β * Real.exp (β * t) / (Real.exp (β * t₀) - 1))
        (nhdsWithin 0 {0}ᶜ) (nhds t₀⁻¹) := by
  have hcont : Continuous (fun β : ℝ ↦ Real.exp (β * t)) := by fun_prop
  have hexp : Tendsto (fun β : ℝ ↦ Real.exp (β * t)) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hmul := hexp.mul ((tendsto_exp_mul_sub_one_div t₀).inv₀ ht₀.ne')
  rw [one_mul] at hmul
  have hk : Tendsto (fun β ↦ β * Real.exp (β * t) / (Real.exp (β * t₀) - 1))
      (nhdsWithin 0 {0}ᶜ) (nhds t₀⁻¹) := hmul.congr fun β ↦ by rw [inv_div]; ring
  exact ⟨fun ht ↦ hk.congr fun β ↦ by simp [ht], hk⟩

/-- Product density of `m_i` ordered observations from `truncExpPDFReal t₀ β` on `[0, t₀]`. -/
theorem prod_ordered_truncExpPDFReal_eq {m_i : ℕ} {t₀ β : ℝ} (ht₀ : 0 < t₀) (hβ : β ≠ 0)
    {t : Fin m_i → ℝ} (ht : ∀ j, t j ∈ Icc 0 t₀) :
    (m_i.factorial : ℝ) * (∏ j, truncExpPDFReal t₀ β (t j)) =
      (m_i.factorial : ℝ) * β ^ m_i * Real.exp (β * ∑ j, t j) /
        (Real.exp (β * t₀) - 1) ^ m_i := by
  have hexp_ne : Real.exp (β * t₀) - 1 ≠ 0 := fun h0 ↦ by
    have := exp_mul_sub_one_div_pos ht₀ hβ; simp [h0] at this
  have hp : ∏ j, truncExpPDFReal t₀ β (t j) =
      ∏ j, (β * Real.exp (β * t j) / (Real.exp (β * t₀) - 1)) :=
    Finset.prod_congr rfl fun j _ ↦ by simp [ht j]
  rw [hp, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, ← Finset.mul_sum]
  field_simp [hexp_ne]

/-- As `β → 0`, the ordered product density of `m_i` draws from `truncExpPDFReal t₀ β` on
`[0, t₀]` converges to `m_i! / t₀ ^ m_i`. -/
theorem tendsto_prod_ordered_truncExpPDFReal_zero {m_i : ℕ} {t₀ : ℝ} (ht₀ : 0 < t₀)
    {t : Fin m_i → ℝ} (ht : ∀ j, t j ∈ Icc 0 t₀) :
    Tendsto (fun β ↦ (m_i.factorial : ℝ) * (∏ j, truncExpPDFReal t₀ β (t j)))
      (nhdsWithin 0 {0}ᶜ) (nhds ((m_i.factorial : ℝ) / t₀ ^ m_i)) := by
  have hprod : Tendsto (fun β ↦ ∏ j : Fin m_i, truncExpPDFReal t₀ β (t j))
      (nhdsWithin 0 {0}ᶜ) (nhds (∏ _j : Fin m_i, t₀⁻¹)) :=
    tendsto_finsetProd Finset.univ fun j _ ↦ (tendsto_truncExpKernel_zero ht₀ (t j)).1 (ht j)
  simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow, div_eq_mul_inv] using
    hprod.const_mul (m_i.factorial : ℝ)

/-- Laplace transform of `truncExpPDFReal t₀ β` at `z ≠ β` for `0 < t₀` and `β ≠ 0`. -/
theorem laplace_truncExpPDFReal {t₀ β z : ℝ} (ht₀ : 0 < t₀) (hβ : β ≠ 0) (hz : z ≠ β) :
    ∫ t in Icc 0 t₀, Real.exp (-z * t) * truncExpPDFReal t₀ β t =
      β * (Real.exp ((β - z) * t₀) - 1) / ((Real.exp (β * t₀) - 1) * (β - z)) := by
  have hbz : β - z ≠ 0 := sub_ne_zero.mpr hz.symm
  have hexp_ne : Real.exp (β * t₀) - 1 ≠ 0 := fun h0 ↦ by
    have := exp_mul_sub_one_div_pos ht₀ hβ; simp [h0] at this
  have hcongr : EqOn (fun t ↦ Real.exp (-z * t) * truncExpPDFReal t₀ β t)
      (fun t ↦ (β / (Real.exp (β * t₀) - 1)) * expTrendIntensity 0 (β - z) t) (Icc 0 t₀) := by
    intro t ht
    simp only [truncExpPDFReal_apply, ht, ↓reduceIte, expTrendIntensity_apply, zero_add]
    have hexp : Real.exp (-z * t) * Real.exp (β * t) = Real.exp ((β - z) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← hexp]; ring
  rw [setIntegral_congr_fun measurableSet_Icc hcongr, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le ht₀.le, intervalIntegral.integral_const_mul,
    integral_expTrendIntensity 0 hbz t₀, Real.exp_zero, one_mul]
  field_simp [hexp_ne, hbz]

/-- Quadratic-trend Poisson intensity `exp (γ + β₁ t + β₂ t ^ 2)`. -/
noncomputable def quadTrendIntensity (γ β₁ β₂ t : ℝ) : ℝ := Real.exp (γ + β₁ * t + β₂ * t ^ 2)
theorem quadTrendIntensity_def (γ β₁ β₂ : ℝ) :
    quadTrendIntensity γ β₁ β₂ = fun t ↦ Real.exp (γ + β₁ * t + β₂ * t ^ 2) := by rfl
@[simp] theorem quadTrendIntensity_apply (γ β₁ β₂ t : ℝ) :
    quadTrendIntensity γ β₁ β₂ t = Real.exp (γ + β₁ * t + β₂ * t ^ 2) := by rfl

/-- Joint likelihood factorization under quadratic-trend intensity in `(m_i, ∑ t_j, ∑ t_j²)`. -/
theorem quadTrendJointLikelihood_eq {m_i : ℕ} (γ β₁ β₂ t₀ : ℝ) (t : Fin m_i → ℝ) :
    (∏ j, quadTrendIntensity γ β₁ β₂ (t j)) *
        Real.exp (-∫ u in (0 : ℝ)..t₀, quadTrendIntensity γ β₁ β₂ u) =
      Real.exp ((m_i : ℝ) * γ + β₁ * (∑ j, t j) + β₂ * (∑ j, (t j) ^ 2) -
        Real.exp γ * ∫ u in (0 : ℝ)..t₀, Real.exp (β₁ * u + β₂ * u ^ 2)) := by
  have hfn : quadTrendIntensity γ β₁ β₂ =
      fun u ↦ Real.exp γ * Real.exp (β₁ * u + β₂ * u ^ 2) := by
    ext u; rw [quadTrendIntensity_apply, ← Real.exp_add, add_assoc]
  rw [hfn, intervalIntegral.integral_const_mul]
  simp_rw [← Real.exp_add, ← add_assoc, ← Real.exp_sum, ← Real.exp_add]; congr 1
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]; ring

/-- Power-law Poisson intensity `exp γ * t ^ β`. -/
noncomputable def powerLawIntensity (γ β t : ℝ) : ℝ := Real.exp γ * t ^ β
theorem powerLawIntensity_def (γ β : ℝ) :
    powerLawIntensity γ β = fun t ↦ Real.exp γ * t ^ β := by rfl
@[simp] theorem powerLawIntensity_apply (γ β t : ℝ) :
    powerLawIntensity γ β t = Real.exp γ * t ^ β := by rfl

/-- Exact integrated power-law intensity over `[0, t₀]` for `-1 < ρ` and `0 ≤ t₀`. -/
theorem integral_powerLawIntensity (γ : ℝ) {ρ t₀ : ℝ} (hρ : -1 < ρ) (ht₀ : 0 ≤ t₀) :
    ∫ u in (0 : ℝ)..t₀, powerLawIntensity γ ρ u = Real.exp γ * t₀ ^ (ρ + 1) / (ρ + 1) := by
  rcases eq_or_lt_of_le ht₀ with rfl | _
  · have hρ1 : ρ + 1 ≠ 0 := by linarith
    simp [Real.zero_rpow hρ1]
  · rw [powerLawIntensity_def, intervalIntegral.integral_const_mul, integral_rpow (Or.inl hρ),
      Real.zero_rpow (by linarith), sub_zero, mul_div_assoc]

/-- Joint likelihood factorization under power-law intensity in `(m_i, ∑ log t_j)`. -/
theorem powerLawJointLikelihood_eq {m_i : ℕ} (γ : ℝ) {β t₀ : ℝ} (hβ : -1 < β) (ht₀ : 0 < t₀)
    {t : Fin m_i → ℝ} (ht : ∀ j, 0 < t j) :
    (∏ j, powerLawIntensity γ β (t j)) * Real.exp (-∫ u in (0 : ℝ)..t₀, powerLawIntensity γ β u) =
      Real.exp ((m_i : ℝ) * γ + β * (∑ j, Real.log (t j)) -
        Real.exp γ * t₀ ^ (β + 1) / (β + 1)) := by
  rw [integral_powerLawIntensity γ hβ ht₀.le]
  have hp : ∏ j, powerLawIntensity γ β (t j) = ∏ j, Real.exp (γ + β * Real.log (t j)) :=
    Finset.prod_congr rfl fun j _ ↦ by
      rw [powerLawIntensity_apply, Real.exp_add, Real.rpow_def_of_pos (ht j),
        mul_comm (Real.log _)]
  rw [hp, ← Real.exp_sum, ← Real.exp_add]; congr 1
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum]; ring

/-- Right-inverse identity for the exponential-trend inverse cumulative intensity. -/
theorem expTrend_invCumIntensity_right (γ : ℝ) {β v : ℝ} (hβ : β ≠ 0)
    (hv : 0 < 1 + (β / Real.exp γ) * v) :
    ∫ u in (0 : ℝ)..(Real.log (1 + (β / Real.exp γ) * v) / β), expTrendIntensity γ β u = v := by
  rw [integral_expTrendIntensity γ hβ, mul_div_cancel₀ _ hβ, Real.exp_log hv]
  have hexp : Real.exp γ ≠ 0 := Real.exp_ne_zero γ
  field_simp; ring

/-- Left-inverse identity for the exponential-trend inverse cumulative intensity. -/
theorem expTrend_invCumIntensity_left (γ : ℝ) {β : ℝ} (hβ : β ≠ 0) (t : ℝ) :
    Real.log (1 + (β / Real.exp γ) * ∫ u in (0 : ℝ)..t, expTrendIntensity γ β u) / β = t := by
  rw [integral_expTrendIntensity γ hβ t]
  have hexp : Real.exp γ ≠ 0 := Real.exp_ne_zero γ
  have harg : 1 + (β / Real.exp γ) * (Real.exp γ * (Real.exp (β * t) - 1) / β) =
      Real.exp (β * t) := by field_simp; ring
  rw [harg, Real.log_exp, mul_div_cancel_left₀ t hβ]

/-- Continuous `β → 0` limit `exp (-γ) * v` of the inverse cumulative intensity. -/
theorem tendsto_expTrend_invCumIntensity_zero (γ v : ℝ) :
    Tendsto (fun β ↦ Real.log (1 + (β / Real.exp γ) * v) / β)
      (nhdsWithin 0 {0}ᶜ) (nhds (Real.exp (-γ) * v)) := by
  have h1 : HasDerivAt (fun β : ℝ ↦ 1 + (β / Real.exp γ) * v) ((1 / Real.exp γ) * v) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).div_const (Real.exp γ)).mul_const v).const_add 1
  have hd : HasDerivAt (fun β : ℝ ↦ Real.log (1 + (β / Real.exp γ) * v))
      (Real.exp (-γ) * v) 0 := by
    convert h1.log (by simp) using 1; rw [Real.exp_neg, one_div]; ring
  exact (hasDerivAt_iff_tendsto_slope_zero.mp hd).congr fun β ↦ by simp [div_eq_inv_mul]

/-- Right-inverse identity for the power-law inverse cumulative intensity (`-1 < ρ`, `0 ≤ v`). -/
theorem powerLaw_invCumIntensity_right (γ : ℝ) {ρ v : ℝ} (hρ : -1 < ρ) (hv : 0 ≤ v) :
    ∫ u in (0 : ℝ)..(((ρ + 1) * v / Real.exp γ) ^ (1 / (ρ + 1))),
      powerLawIntensity γ ρ u = v := by
  have hρ1 : 0 < ρ + 1 := by linarith
  have hbase : 0 ≤ (ρ + 1) * v / Real.exp γ :=
    div_nonneg (mul_nonneg hρ1.le hv) (Real.exp_pos γ).le
  rw [integral_powerLawIntensity γ hρ (Real.rpow_nonneg hbase _), ← Real.rpow_mul hbase,
    one_div_mul_cancel hρ1.ne', Real.rpow_one]
  have hexp : Real.exp γ ≠ 0 := Real.exp_ne_zero γ
  field_simp

/-- Left-inverse identity for the power-law inverse cumulative intensity on `[0, ∞)`. -/
theorem powerLaw_invCumIntensity_left (γ : ℝ) {ρ t : ℝ} (hρ : -1 < ρ) (ht : 0 ≤ t) :
    ((ρ + 1) * (∫ u in (0 : ℝ)..t, powerLawIntensity γ ρ u) / Real.exp γ) ^
      (1 / (ρ + 1)) = t := by
  have hρ1 : 0 < ρ + 1 := by linarith
  have hexp : Real.exp γ ≠ 0 := Real.exp_ne_zero γ
  rw [integral_powerLawIntensity γ hρ ht]
  have harg : (ρ + 1) * (Real.exp γ * t ^ (ρ + 1) / (ρ + 1)) / Real.exp γ = t ^ (ρ + 1) := by
    field_simp
  rw [harg, ← Real.rpow_mul ht, mul_one_div_cancel hρ1.ne', Real.rpow_one]

/-- Conditional log-likelihood across `n` individuals for inference on `β`. -/
noncomputable def poissonCondLogLik {n : ℕ} (t₀ : ℝ) (m : Fin n → ℕ)
    (t : ∀ i, Fin (m i) → ℝ) (β : ℝ) : ℝ :=
  ∑ i, (m i : ℝ) * Real.log (β / (Real.exp (β * t₀) - 1)) + β * ∑ i, ∑ j, t i j
theorem poissonCondLogLik_def {n : ℕ} (t₀ : ℝ) (m : Fin n → ℕ) (t : ∀ i, Fin (m i) → ℝ) :
    poissonCondLogLik t₀ m t = fun β ↦
      ∑ i, (m i : ℝ) * Real.log (β / (Real.exp (β * t₀) - 1)) + β * ∑ i, ∑ j, t i j := by rfl
@[simp] theorem poissonCondLogLik_apply {n : ℕ} (t₀ : ℝ) (m : Fin n → ℕ)
    (t : ∀ i, Fin (m i) → ℝ) (β : ℝ) : poissonCondLogLik t₀ m t β =
      ∑ i, (m i : ℝ) * Real.log (β / (Real.exp (β * t₀) - 1)) + β * ∑ i, ∑ j, t i j := by rfl

/-- Log of the product of conditional ordered event-time densities across `n` individuals. -/
theorem log_prod_poissonConditionalOrderedPDF_eq {n : ℕ} {t₀ β : ℝ} (ht₀ : 0 < t₀) (hβ : β ≠ 0)
    (m : Fin n → ℕ) (t : ∀ i, Fin (m i) → ℝ) :
    Real.log (∏ i, ((m i).factorial : ℝ) * β ^ m i * Real.exp (β * ∑ j, t i j) /
        (Real.exp (β * t₀) - 1) ^ m i) =
      (∑ i, Real.log ((m i).factorial : ℝ)) + poissonCondLogLik t₀ m t β := by
  have hr : 0 < β / (Real.exp (β * t₀) - 1) := by
    simpa [inv_div] using inv_pos.mpr (exp_mul_sub_one_div_pos ht₀ hβ)
  have hteq : ∀ i, ((m i).factorial : ℝ) * β ^ m i * Real.exp (β * ∑ j, t i j) /
      (Real.exp (β * t₀) - 1) ^ m i =
      ((m i).factorial : ℝ) * (β / (Real.exp (β * t₀) - 1)) ^ m i * Real.exp (β * ∑ j, t i j) :=
    fun i ↦ by rw [div_pow]; ring
  have htne : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      ((m i).factorial : ℝ) * β ^ m i * Real.exp (β * ∑ j, t i j) /
        (Real.exp (β * t₀) - 1) ^ m i ≠ 0 := fun i _ ↦ by
    rw [hteq i]; exact mul_ne_zero
      (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) (pow_pos hr _).ne')
      (Real.exp_ne_zero _)
  rw [Real.log_prod htne]
  have hlog : ∀ i, Real.log (((m i).factorial : ℝ) * β ^ m i * Real.exp (β * ∑ j, t i j) /
        (Real.exp (β * t₀) - 1) ^ m i) = Real.log ((m i).factorial : ℝ) +
        ((m i : ℝ) * Real.log (β / (Real.exp (β * t₀) - 1)) + β * ∑ j, t i j) := fun i ↦ by
    have hf : ((m i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hteq i, Real.log_mul (mul_ne_zero hf (pow_pos hr _).ne') (Real.exp_ne_zero _),
      Real.log_mul hf (pow_pos hr _).ne', Real.log_pow, Real.log_exp, add_assoc]
  simp_rw [hlog, Finset.sum_add_distrib, poissonCondLogLik_apply, Finset.mul_sum]

end Papers.arxiv_2603_27718
