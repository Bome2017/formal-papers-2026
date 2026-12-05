module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Srijan Chattopadhyay, Sifan Liu, and Snigdha Panigrahi, "On the optimality of antithetic
randomization for cross-validation", arXiv:2608.08089 (2026-08-08),
https://arxiv.org/abs/2608.08089. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.Theta
public import Papers.arxiv_2608_08089.Defs
public import Papers.arxiv_2608_08089.HardThresholdRidge

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2608_08089.AsymptoticTools
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Bounded Reducible Variance with Control Variates

This module establishes the unbiasedness, irreducible-variance (`S-VAR`) preservation, and
small-`α` reducible-variance asymptotics of the control-variate-adjusted cross-validation estimator
`adjustedCvEstimator` for piecewise-smooth estimators under exchangeable normal randomization,
together with its specialization to the hard-thresholded ridge regression estimator
`adjustedHardThresholdEstimator`. Verified under standard Lean axioms.

## Main declarations

- **Conditional mean, expectation, and `S-VAR` invariance**: `integrable_cvControlVariate`,
  `condExp_adjustedCvEstimator_ae_eq`, `integral_adjustedCvEstimator_eq`,
  `svar_adjustedCvEstimator_eq`, `exists_memLp_two_cvEstimator_and_adjustedCvEstimator`.
- **Small-`α` reducible-variance asymptotics**:
  `reducibleVariance_adjustedCvEstimator_isBigO_one_of_rho_eq`,
  `reducibleVariance_adjustedCvEstimator_isTheta_inv_of_rho_gt`,
  `reducibleVariance_adjustedCvEstimator_isBigO_one_iff_rho_eq`.
- **Hard-thresholded ridge specialization and witnesses**:
  `reducibleVariance_adjustedHardThresholdEstimator_isTheta_inv_of_rho_gt`,
  `reducibleVariance_adjustedHardThresholdEstimator_isBigO_one_iff_rho_eq`,
  `reducibleVariance_adjustedCvEstimator_witness_isBigO_one`,
  `reducibleVariance_adjustedHardThresholdEstimator_witness_isBigO_one`.

## Source correspondence

- `main.tex` (`arXiv:2608.08089`), Section 5.2 (lines 570–601)
  and Appendix A (, lines 1655–1896):
  - Conditional mean, bias, and `S-VAR` preservation (lines 570–572):
    `condExp_adjustedCvEstimator_ae_eq`, `integral_adjustedCvEstimator_eq`,
    `svar_adjustedCvEstimator_eq`;
  - Theorem 5.2 (, lines 573–579 & 1655–1896):
    `reducibleVariance_adjustedCvEstimator_isBigO_one_of_rho_eq`,
    `reducibleVariance_adjustedCvEstimator_isTheta_inv_of_rho_gt`,
    `reducibleVariance_adjustedCvEstimator_isBigO_one_iff_rho_eq`;
  - Hard-thresholded ridge example (lines 584–601 & Appendix B):
    `reducibleVariance_adjustedHardThresholdEstimator_isBigO_one_iff_rho_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Asymptotics
open scoped MeasureTheory ProbabilityTheory ENNReal NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2608_08089

/-! ### 1. Conditional Mean, Expectation, and `S-VAR` Invariance -/

section Invariance

private lemma memLp_indicator_omega {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} {Y ωk : Ω → EuclideanSpace ℝ (Fin n)} {p : ℝ≥0∞}
    (hY : Measurable Y) (hωk : MemLp ωk p P) {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : Measurable h) (α : ℝ) :
    MemLp (fun x ↦ if 0 < h (Y x + √α • ωk x) then ωk x else 0) p P := by
  have hscore : AEMeasurable (fun x ↦ h (Y x + √α • ωk x)) P :=
    hh.comp_aemeasurable
      (hY.aemeasurable.add (hωk.aestronglyMeasurable.aemeasurable.const_smul (√α)))
  let g' : Ω → ℝ := hscore.mk (fun x ↦ h (Y x + √α • ωk x))
  let s' : Set Ω := {x | 0 < g' x}
  have hs' : MeasurableSet s' := measurableSet_lt measurable_const hscore.measurable_mk
  have hae : (fun x ↦ if 0 < h (Y x + √α • ωk x) then ωk x else 0) =ᵐ[P] s'.indicator ωk := by
    filter_upwards [hscore.ae_eq_mk] with x hx
    by_cases hpos : 0 < g' x
    · have hpos' : 0 < h (Y x + √α • ωk x) := by rwa [hx]
      simp [s', hpos, hpos']
    · have hpos' : ¬ 0 < h (Y x + √α • ωk x) := by rwa [hx]
      simp [s', hpos, hpos']
  have haesm : AEStronglyMeasurable
      (fun x ↦ if 0 < h (Y x + √α • ωk x) then ωk x else 0) P :=
    (hωk.aestronglyMeasurable.indicator hs').congr hae.symm
  refine hωk.mono haesm (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hpos : 0 < h (Y x + √α • ωk x) <;> simp [hpos]

/-- Integrability of the scalar control variate `cvControlVariate` when each randomization fold
`ω k` and jump amplitude `a l ∘ Y` belong to `L²(P)`. -/
theorem integrable_cvControlVariate {Ω : Type*} [MeasurableSpace Ω] {n K m : ℕ}
    {P : Measure Ω} {Y : Ω → EuclideanSpace ℝ (Fin n)}
    {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)}
    {a : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hY : Measurable Y) (hω : ∀ k : Fin K, MemLp (ω k) 2 P)
    (ha_lp : ∀ l : Fin m, MemLp (fun x ↦ a l (Y x)) 2 P)
    (hh : ∀ l : Fin m, Measurable (h l)) (α : ℝ) :
    Integrable (cvControlVariate P Y ω a h α) P := by
  rw [cvControlVariate_def]
  refine (integrable_finsetSum Finset.univ fun k _ ↦
    integrable_finsetSum Finset.univ fun l _ ↦ ?_).const_mul _
  have hf_lp : MemLp (fun x ↦ if 0 < h l (Y x + √α • ω k x) then ω k x else 0) 2 P :=
    memLp_indicator_omega hY (hω k) (hh l) α
  have hr_lp : MemLp (cvControlVariateTerm P Y (ω k) (h l) α) 2 P :=
    (hf_lp.condExp one_le_two).sub hf_lp
  have haesm : AEStronglyMeasurable
      (fun x ↦ ⟪a l (Y x), cvControlVariateTerm P Y (ω k) (h l) α x⟫_ℝ) P :=
    (ha_lp l).aestronglyMeasurable.inner hr_lp.aestronglyMeasurable
  have hnorm_prod : Integrable
      (fun x ↦ ‖a l (Y x)‖ * ‖cvControlVariateTerm P Y (ω k) (h l) α x‖) P :=
    (ha_lp l).norm.integrable_mul hr_lp.norm
  refine hnorm_prod.mono' haesm (Filter.Eventually.of_forall fun x ↦ ?_)
  simpa only [Real.norm_eq_abs] using
    abs_real_inner_le_norm (a l (Y x)) (cvControlVariateTerm P Y (ω k) (h l) α x)

/-- Adding `cvControlVariate` leaves the conditional expectation given `Y` unchanged `P`-almost
everywhere. -/
theorem condExp_adjustedCvEstimator_ae_eq {Ω : Type*} [MeasurableSpace Ω] {n K m : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → EuclideanSpace ℝ (Fin n)}
    {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)}
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {a : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {α : ℝ}
    (hY : Measurable Y) (hω : ∀ k : Fin K, MemLp (ω k) 2 P)
    (ha_meas : ∀ l : Fin m, Measurable (a l))
    (ha_lp : ∀ l : Fin m, MemLp (fun x ↦ a l (Y x)) 2 P)
    (hh : ∀ l : Fin m, Measurable (h l))
    (hcv : Integrable (cvEstimator Y ω (piecewiseSmoothEstimator f₀ a h) α) P) :
    P[adjustedCvEstimator P Y ω f₀ a h α | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
      P[cvEstimator Y ω (piecewiseSmoothEstimator f₀ a h) α |
        MeasurableSpace.comap Y inferInstance] := by
  have hV_int : Integrable (cvControlVariate P Y ω a h α) P :=
    integrable_cvControlVariate hY hω ha_lp hh α
  have hce0 : P[cvControlVariate P Y ω a h α | MeasurableSpace.comap Y inferInstance] =ᵐ[P] 0 :=
    condExp_cvControlVariate_ae_eq_zero hY hω ha_meas ha_lp hh α
  have hadj : adjustedCvEstimator P Y ω f₀ a h α =
      cvEstimator Y ω (piecewiseSmoothEstimator f₀ a h) α + cvControlVariate P Y ω a h α := rfl
  rw [hadj]
  filter_upwards [condExp_add hcv hV_int (MeasurableSpace.comap Y inferInstance), hce0] with
    x hadd hzero
  simp only [Pi.add_apply, Pi.zero_apply] at hadd hzero
  rw [hadd, hzero, add_zero]

/-- Adding `cvControlVariate` preserves the unconditional expectation (and therefore the bias) of
the cross-validation estimator. -/
theorem integral_adjustedCvEstimator_eq {Ω : Type*} [MeasurableSpace Ω] {n K m : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → EuclideanSpace ℝ (Fin n)}
    {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)}
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {a : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {α : ℝ}
    (hY : Measurable Y) (hω : ∀ k : Fin K, MemLp (ω k) 2 P)
    (ha_meas : ∀ l : Fin m, Measurable (a l))
    (ha_lp : ∀ l : Fin m, MemLp (fun x ↦ a l (Y x)) 2 P)
    (hh : ∀ l : Fin m, Measurable (h l))
    (hcv : Integrable (cvEstimator Y ω (piecewiseSmoothEstimator f₀ a h) α) P) :
    ∫ x, adjustedCvEstimator P Y ω f₀ a h α x ∂P =
      ∫ x, cvEstimator Y ω (piecewiseSmoothEstimator f₀ a h) α x ∂P := by
  have hV_int : Integrable (cvControlVariate P Y ω a h α) P :=
    integrable_cvControlVariate hY hω ha_lp hh α
  have hce0 : P[cvControlVariate P Y ω a h α | MeasurableSpace.comap Y inferInstance] =ᵐ[P] 0 :=
    condExp_cvControlVariate_ae_eq_zero hY hω ha_meas ha_lp hh α
  have hV_zero : ∫ x, cvControlVariate P Y ω a h α x ∂P = 0 := by
    rw [← integral_condExp hY.comap_le, integral_congr_ae hce0]
    simp
  rw [adjustedCvEstimator_def, integral_add hcv hV_int, hV_zero, add_zero]

/-- Adding `cvControlVariate` preserves the irreducible variance
`Var[P[· | MeasurableSpace.comap Y inferInstance]; P]` (`S-VAR`). -/
theorem svar_adjustedCvEstimator_eq {Ω : Type*} [MeasurableSpace Ω] {n K m : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → EuclideanSpace ℝ (Fin n)}
    {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)}
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {a : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {α : ℝ}
    (hY : Measurable Y) (hω : ∀ k : Fin K, MemLp (ω k) 2 P)
    (ha_meas : ∀ l : Fin m, Measurable (a l))
    (ha_lp : ∀ l : Fin m, MemLp (fun x ↦ a l (Y x)) 2 P)
    (hh : ∀ l : Fin m, Measurable (h l))
    (hcv : MemLp (cvEstimator Y ω (piecewiseSmoothEstimator f₀ a h) α) 2 P) :
    Var[P[adjustedCvEstimator P Y ω f₀ a h α | MeasurableSpace.comap Y inferInstance]; P] =
      Var[P[cvEstimator Y ω (piecewiseSmoothEstimator f₀ a h) α |
        MeasurableSpace.comap Y inferInstance]; P] :=
  variance_congr (condExp_adjustedCvEstimator_ae_eq hY hω ha_meas ha_lp hh
    (hcv.integrable one_le_two))

end Invariance

/-! ### 2. Decomposition and Uniform Regular-Term Bound -/

section Decomposition

private abbrev cvMeasurablePart {Ω : Type*} [MeasurableSpace Ω] {n K m : ℕ}
    (P : Measure Ω) (Y : Ω → EuclideanSpace ℝ (Fin n))
    (ω : Fin K → Ω → EuclideanSpace ℝ (Fin n))
    (a : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ) : Ω → ℝ :=
  fun x ↦ (2 / ((K : ℝ) * √α)) * ∑ k : Fin K, ∑ l : Fin m,
    ⟪a l (Y x),
      P[fun z ↦ if 0 < h l (Y z + √α • ω k z) then ω k z else 0 |
        MeasurableSpace.comap Y inferInstance] x⟫_ℝ

private abbrev cvRegularPart {Ω : Type*} {n K m : ℕ}
    (Y : Ω → EuclideanSpace ℝ (Fin n))
    (ω : Fin K → Ω → EuclideanSpace ℝ (Fin n))
    (f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Df₀ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Da : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ) : Ω → ℝ :=
  let g := piecewiseSmoothEstimator f₀ a h
  fun x ↦
    ((K : ℝ))⁻¹ * ∑ k : Fin K, ‖Y x - g (Y x + √α • ω k x)‖ ^ 2 +
    (2 / (K : ℝ)) * ∑ k : Fin K,
      (∫ t in (0 : ℝ)..1,
        (ω k x).ofLp ⬝ᵥ Df₀ (Y x + t • (√α • ω k x)) *ᵥ (ω k x).ofLp) +
    (2 / (K : ℝ)) * ∑ k : Fin K, ∑ l : Fin m,
      (if 0 < h l (Y x + √α • ω k x) then (1 : ℝ) else 0) *
        ∫ t in (0 : ℝ)..1,
          (ω k x).ofLp ⬝ᵥ Da l (Y x + t • (√α • ω k x)) *ᵥ (ω k x).ofLp

private abbrev cvSingularPart {Ω : Type*} {n K : ℕ}
    (Y : Ω → EuclideanSpace ℝ (Fin n))
    (ω : Fin K → Ω → EuclideanSpace ℝ (Fin n))
    (f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α : ℝ) : Ω → ℝ :=
  fun x ↦ (2 / √α) * ⟪omegaBar ω x, f₀ (Y x) - Y x⟫_ℝ

private lemma adjustedCvEstimator_ae_eq_decomposition
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n K m : ℕ}
    {μ : EuclideanSpace ℝ (Fin n)} {σ ρ α : ℝ}
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)}
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Df₀ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Da : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hRand : IsExchangeableNormalRandomization P Y ω σ ρ)
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hc : IsPiecewiseSmoothComponents μ σ f₀ Df₀ a Da h)
    (hα : 0 < α) :
    adjustedCvEstimator P Y ω f₀ a h α =ᵐ[P]
      cvMeasurablePart P Y ω a h α +
        (cvRegularPart Y ω f₀ Df₀ a Da h α + cvSingularPart Y ω f₀ α) := by
  have hr : 0 < √α := Real.sqrt_pos.mpr hα
  have hsqrt_ne : √α ≠ 0 := hr.ne'
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hRand.k_pos.ne'
  have hae_f₀ : ∀ᵐ x ∂P, ∀ k : Fin K,
      ⟪ω k x, f₀ (Y x + √α • ω k x) - f₀ (Y x)⟫_ℝ =
        √α * ∫ t in (0 : ℝ)..1,
          (ω k x).ofLp ⬝ᵥ Df₀ (Y x + t • (√α • ω k x)) *ᵥ (ω k x).ofLp := by
    rw [ae_all_iff]
    intro k
    exact weakDiff_inner_gaussian_shift_ae_eq hRand.sigma_pos hr hc.f₀_weakDiff hY
      (hRand.marginal_gaussian k) (hRand.indep_fold k).symm
  have hae_a : ∀ᵐ x ∂P, ∀ k : Fin K, ∀ l : Fin m,
      ⟪ω k x, a l (Y x + √α • ω k x) - a l (Y x)⟫_ℝ =
        √α * ∫ t in (0 : ℝ)..1,
          (ω k x).ofLp ⬝ᵥ Da l (Y x + t • (√α • ω k x)) *ᵥ (ω k x).ofLp := by
    rw [ae_all_iff]
    intro k
    rw [ae_all_iff]
    intro l
    exact weakDiff_inner_gaussian_shift_ae_eq hRand.sigma_pos hr (hc.a_weakDiff l) hY
      (hRand.marginal_gaussian k) (hRand.indep_fold k).symm
  filter_upwards [hae_f₀, hae_a] with x hxf₀ hxa
  let g := piecewiseSmoothEstimator f₀ a h
  let N (k : Fin K) : ℝ := ‖Y x - g (Y x + √α • ω k x)‖ ^ 2
  let I₀ (k : Fin K) : ℝ :=
    ∫ t in (0 : ℝ)..1, (ω k x).ofLp ⬝ᵥ Df₀ (Y x + t • (√α • ω k x)) *ᵥ (ω k x).ofLp
  let B (k : Fin K) : ℝ := ⟪ω k x, f₀ (Y x) - Y x⟫_ℝ
  let CE (k : Fin K) (l : Fin m) : ℝ :=
    ⟪a l (Y x), P[fun z ↦ if 0 < h l (Y z + √α • ω k z) then ω k z else 0 |
      MeasurableSpace.comap Y inferInstance] x⟫_ℝ
  let J₁ (k : Fin K) (l : Fin m) : ℝ :=
    if 0 < h l (Y x + √α • ω k x) then ⟪ω k x, a l (Y x + √α • ω k x)⟫_ℝ else 0
  let J₀ (k : Fin K) (l : Fin m) : ℝ :=
    if 0 < h l (Y x + √α • ω k x) then ⟪ω k x, a l (Y x)⟫_ℝ else 0
  let Iₐ (k : Fin K) (l : Fin m) : ℝ :=
    (if 0 < h l (Y x + √α • ω k x) then (1 : ℝ) else 0) *
      ∫ t in (0 : ℝ)..1, (ω k x).ofLp ⬝ᵥ Da l (Y x + t • (√α • ω k x)) *ᵥ (ω k x).ofLp
  have hbar_inner :
      (2 / √α) * ⟪omegaBar ω x, f₀ (Y x) - Y x⟫_ℝ =
        (2 / ((K : ℝ) * √α)) * ∑ k : Fin K, B k := by
    dsimp only [B]
    rw [omegaBar_apply, real_inner_smul_left, sum_inner]
    field_simp [hK_ne, hsqrt_ne]
  have hsplit_k (k : Fin K) :
      ⟪ω k x, g (Y x + √α • ω k x) - Y x⟫_ℝ =
        √α * I₀ k + B k + ∑ l : Fin m, J₁ k l := by
    have hsub : g (Y x + √α • ω k x) - Y x =
        (f₀ (Y x + √α • ω k x) - f₀ (Y x)) + (f₀ (Y x) - Y x) +
          ∑ l : Fin m, if 0 < h l (Y x + √α • ω k x)
            then a l (Y x + √α • ω k x) else 0 := by
      dsimp only [g]
      rw [piecewiseSmoothEstimator_apply]
      abel
    rw [hsub, inner_add_right, inner_add_right, hxf₀ k, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only [J₁]
    split_ifs <;> simp
  have hcv_k (k : Fin K) (l : Fin m) :
      ⟪a l (Y x), cvControlVariateTerm P Y (ω k) (h l) α x⟫_ℝ = CE k l - J₀ k l := by
    rw [cvControlVariateTerm_apply, inner_sub_right]
    congr 1
    dsimp only [J₀]
    split_ifs
    · exact real_inner_comm (ω k x) (a l (Y x))
    · simp
  have hjump_k (k : Fin K) (l : Fin m) : J₁ k l - J₀ k l = √α * Iₐ k l := by
    dsimp only [J₁, J₀, Iₐ]
    split_ifs with hpos
    · rw [← inner_sub_right, hxa k l]
      ring
    · simp
  have hSJ : ∑ k : Fin K, ∑ l : Fin m, J₁ k l =
      (∑ k : Fin K, ∑ l : Fin m, J₀ k l) + √α * ∑ k : Fin K, ∑ l : Fin m, Iₐ k l := by
    have hsub : (∑ k : Fin K, ∑ l : Fin m, J₁ k l) - ∑ k : Fin K, ∑ l : Fin m, J₀ k l =
        √α * ∑ k : Fin K, ∑ l : Fin m, Iₐ k l := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ hjump_k k l
    linarith
  have hterm1 :
      ∑ k : Fin K, (N k + (2 / √α) * ⟪ω k x, g (Y x + √α • ω k x) - Y x⟫_ℝ) =
        (∑ k : Fin K, N k) +
          (2 / √α) * ((√α * ∑ k : Fin K, I₀ k) + (∑ k : Fin K, B k) +
            ∑ k : Fin K, ∑ l : Fin m, J₁ k l) := by
    simp_rw [hsplit_k]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  have hterm2 :
      ∑ k : Fin K, ∑ l : Fin m, ⟪a l (Y x), cvControlVariateTerm P Y (ω k) (h l) α x⟫_ℝ =
        (∑ k : Fin K, ∑ l : Fin m, CE k l) - ∑ k : Fin K, ∑ l : Fin m, J₀ k l := by
    simp_rw [hcv_k, Finset.sum_sub_distrib]
  simp only [adjustedCvEstimator_apply, cvEstimator_eq hα, cvControlVariate_apply, Pi.add_apply]
  change ((K : ℝ))⁻¹ * ∑ k : Fin K, (N k + (2 / √α) * ⟪ω k x, g (Y x + √α • ω k x) - Y x⟫_ℝ) +
      (2 / ((K : ℝ) * √α)) * ∑ k : Fin K, ∑ l : Fin m,
        ⟪a l (Y x), cvControlVariateTerm P Y (ω k) (h l) α x⟫_ℝ =
    (2 / ((K : ℝ) * √α)) * (∑ k : Fin K, ∑ l : Fin m, CE k l) +
      ((((K : ℝ))⁻¹ * (∑ k : Fin K, N k) + (2 / (K : ℝ)) * (∑ k : Fin K, I₀ k) +
          (2 / (K : ℝ)) * ∑ k : Fin K, ∑ l : Fin m, Iₐ k l) +
        (2 / √α) * ⟪omegaBar ω x, f₀ (Y x) - Y x⟫_ℝ)
  rw [hterm1, hterm2, hSJ, hbar_inner]
  field_simp [hK_ne, hsqrt_ne]
  ring

private lemma stronglyMeasurable_cvMeasurablePart
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n K m : ℕ}
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)}
    {a : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_meas : ∀ l : Fin m, Measurable (a l)) (α : ℝ) :
    StronglyMeasurable[MeasurableSpace.comap Y inferInstance]
      (cvMeasurablePart P Y ω a h α) := by
  have hterm (k : Fin K) (l : Fin m) :
      StronglyMeasurable[MeasurableSpace.comap Y inferInstance]
        (fun x ↦ ⟪a l (Y x),
          P[fun z ↦ if 0 < h l (Y z + √α • ω k z) then ω k z else 0 |
            MeasurableSpace.comap Y inferInstance] x⟫_ℝ) := by
    have ha_sm : StronglyMeasurable[MeasurableSpace.comap Y inferInstance]
        (fun x ↦ a l (Y x)) :=
      ((ha_meas l).comp (comap_measurable Y)).stronglyMeasurable
    have hce_sm : StronglyMeasurable[MeasurableSpace.comap Y inferInstance]
        (P[fun z ↦ if 0 < h l (Y z + √α • ω k z) then ω k z else 0 |
          MeasurableSpace.comap Y inferInstance]) :=
      stronglyMeasurable_condExp
    exact ha_sm.inner hce_sm
  have hinner (k : Fin K) :
      StronglyMeasurable[MeasurableSpace.comap Y inferInstance]
        (fun x ↦ ∑ l : Fin m, ⟪a l (Y x),
          P[fun z ↦ if 0 < h l (Y z + √α • ω k z) then ω k z else 0 |
            MeasurableSpace.comap Y inferInstance] x⟫_ℝ) := by
    have hrew :
        (fun x ↦ ∑ l : Fin m, ⟪a l (Y x),
          P[fun z ↦ if 0 < h l (Y z + √α • ω k z) then ω k z else 0 |
            MeasurableSpace.comap Y inferInstance] x⟫_ℝ) =
        ∑ l : Fin m, fun x ↦ ⟪a l (Y x),
          P[fun z ↦ if 0 < h l (Y z + √α • ω k z) then ω k z else 0 |
            MeasurableSpace.comap Y inferInstance] x⟫_ℝ := by
      ext x; simp
    rw [hrew]
    exact Finset.stronglyMeasurable_sum Finset.univ fun l _ ↦ hterm k l
  have houter :
      StronglyMeasurable[MeasurableSpace.comap Y inferInstance]
        (fun x ↦ ∑ k : Fin K, ∑ l : Fin m, ⟪a l (Y x),
          P[fun z ↦ if 0 < h l (Y z + √α • ω k z) then ω k z else 0 |
            MeasurableSpace.comap Y inferInstance] x⟫_ℝ) := by
    have hrew :
        (fun x ↦ ∑ k : Fin K, ∑ l : Fin m, ⟪a l (Y x),
          P[fun z ↦ if 0 < h l (Y z + √α • ω k z) then ω k z else 0 |
            MeasurableSpace.comap Y inferInstance] x⟫_ℝ) =
        ∑ k : Fin K, fun x ↦ ∑ l : Fin m, ⟪a l (Y x),
          P[fun z ↦ if 0 < h l (Y z + √α • ω k z) then ω k z else 0 |
            MeasurableSpace.comap Y inferInstance] x⟫_ℝ := by
      ext x; simp
    rw [hrew]
    exact Finset.stronglyMeasurable_sum Finset.univ fun k _ ↦ hinner k
  exact houter.const_mul (2 / ((K : ℝ) * √α))

private lemma memLp_two_inner_of_memLp_four
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {U V : Ω → EuclideanSpace ℝ (Fin n)}
    (hU : MemLp U 4 P) (hV : MemLp V 4 P) :
    MemLp (fun x ↦ ⟪U x, V x⟫_ℝ) 2 P := by
  have haesm : AEStronglyMeasurable (fun x ↦ ⟪U x, V x⟫_ℝ) P :=
    hU.aestronglyMeasurable.inner hV.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq haesm]
  have hU2 : MemLp (fun x ↦ ‖U x‖ ^ 2) 2 P := by
    have hm : AEStronglyMeasurable (fun x ↦ ‖U x‖ ^ 2) P := hU.aestronglyMeasurable.norm.pow 2
    rw [memLp_two_iff_integrable_sq hm]
    refine (hU.integrable_norm_pow (by norm_num)).congr ?_
    exact Filter.Eventually.of_forall fun x ↦ by dsimp only; ring
  have hV2 : MemLp (fun x ↦ ‖V x‖ ^ 2) 2 P := by
    have hm : AEStronglyMeasurable (fun x ↦ ‖V x‖ ^ 2) P := hV.aestronglyMeasurable.norm.pow 2
    rw [memLp_two_iff_integrable_sq hm]
    refine (hV.integrable_norm_pow (by norm_num)).congr ?_
    exact Filter.Eventually.of_forall fun x ↦ by dsimp only; ring
  have hprod : Integrable (fun x ↦ ‖U x‖ ^ 2 * ‖V x‖ ^ 2) P := hU2.integrable_mul hV2
  refine hprod.mono' (haesm.pow 2) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hcs := abs_real_inner_le_norm (U x) (V x)
  have hsq : |⟪U x, V x⟫_ℝ| ^ 2 ≤ (‖U x‖ * ‖V x‖) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hcs 2
  simpa [sq_abs, mul_pow] using hsq

private lemma memLp_two_cvMeasurablePart
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n K m : ℕ}
    {μ : EuclideanSpace ℝ (Fin n)} {σ ρ : ℝ}
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)}
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Df₀ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Da : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hRand : IsExchangeableNormalRandomization P Y ω σ ρ)
    (hY_meas : Measurable Y)
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hc : IsPiecewiseSmoothComponents μ σ f₀ Df₀ a Da h) (α : ℝ) :
    MemLp (cvMeasurablePart P Y ω a h α) 2 P := by
  have hP : IsProbabilityMeasure P := hRand.isProbabilityMeasure
  have h14 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  have hterm (k : Fin K) (l : Fin m) :
      MemLp (fun x ↦ ⟪a l (Y x),
        P[fun z ↦ if 0 < h l (Y z + √α • ω k z) then ω k z else 0 |
          MeasurableSpace.comap Y inferInstance] x⟫_ℝ) 2 P := by
    have ha4 : MemLp (fun x ↦ a l (Y x)) 4 P :=
      (hc.a_weakDiff l).memLp_four_comp hRand.sigma_pos hY
    have hω4 : MemLp (ω k) 4 P :=
      (hRand.marginal_gaussian k).memLp_comp (IsGaussian.memLp_id _ 4 (by simp))
    have hf4 : MemLp (fun z ↦ if 0 < h l (Y z + √α • ω k z) then ω k z else 0) 4 P :=
      memLp_indicator_omega hY_meas hω4 (hc.h_measurable l) α
    exact memLp_two_inner_of_memLp_four ha4
      (hf4.condExp (m := MeasurableSpace.comap Y inferInstance) h14)
  have hinner (k : Fin K) :
      MemLp (fun x ↦ ∑ l : Fin m, ⟪a l (Y x),
        P[fun z ↦ if 0 < h l (Y z + √α • ω k z) then ω k z else 0 |
          MeasurableSpace.comap Y inferInstance] x⟫_ℝ) 2 P :=
    memLp_finsetSum Finset.univ fun l _ ↦ hterm k l
  have houter :
      MemLp (fun x ↦ ∑ k : Fin K, ∑ l : Fin m, ⟪a l (Y x),
        P[fun z ↦ if 0 < h l (Y z + √α • ω k z) then ω k z else 0 |
          MeasurableSpace.comap Y inferInstance] x⟫_ℝ) 2 P :=
    memLp_finsetSum Finset.univ fun k _ ↦ hinner k
  exact houter.const_mul (2 / ((K : ℝ) * √α))

private lemma memLp_two_cvControlVariate
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n K m : ℕ}
    {μ : EuclideanSpace ℝ (Fin n)} {σ ρ : ℝ}
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)}
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Df₀ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Da : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hRand : IsExchangeableNormalRandomization P Y ω σ ρ)
    (hY_meas : Measurable Y)
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hc : IsPiecewiseSmoothComponents μ σ f₀ Df₀ a Da h) (α : ℝ) :
    MemLp (cvControlVariate P Y ω a h α) 2 P := by
  have hP : IsProbabilityMeasure P := hRand.isProbabilityMeasure
  have h14 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  have hterm (k : Fin K) (l : Fin m) :
      MemLp (fun x ↦ ⟪a l (Y x), cvControlVariateTerm P Y (ω k) (h l) α x⟫_ℝ) 2 P := by
    have ha4 : MemLp (fun x ↦ a l (Y x)) 4 P :=
      (hc.a_weakDiff l).memLp_four_comp hRand.sigma_pos hY
    have hω4 : MemLp (ω k) 4 P :=
      (hRand.marginal_gaussian k).memLp_comp (IsGaussian.memLp_id _ 4 (by simp))
    have hf4 : MemLp (fun z ↦ if 0 < h l (Y z + √α • ω k z) then ω k z else 0) 4 P :=
      memLp_indicator_omega hY_meas hω4 (hc.h_measurable l) α
    have hr4 : MemLp (cvControlVariateTerm P Y (ω k) (h l) α) 4 P :=
      (hf4.condExp (m := MeasurableSpace.comap Y inferInstance) h14).sub hf4
    exact memLp_two_inner_of_memLp_four ha4 hr4
  have hinner (k : Fin K) :
      MemLp (fun x ↦ ∑ l : Fin m,
        ⟪a l (Y x), cvControlVariateTerm P Y (ω k) (h l) α x⟫_ℝ) 2 P :=
    memLp_finsetSum Finset.univ fun l _ ↦ hterm k l
  have houter :
      MemLp (fun x ↦ ∑ k : Fin K, ∑ l : Fin m,
        ⟪a l (Y x), cvControlVariateTerm P Y (ω k) (h l) α x⟫_ℝ) 2 P :=
    memLp_finsetSum Finset.univ fun k _ ↦ hinner k
  rw [cvControlVariate_def]
  exact houter.const_mul (2 / ((K : ℝ) * √α))

section RegularBoundHelpers

open scoped Matrix.Norms.Frobenius

private lemma memLp_two_finsetSum_sq_le
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} {B : ι → ℝ}
    (hf : ∀ i ∈ s, MemLp (f i) 2 P)
    (hB : ∀ i ∈ s, ∫ x, (f i x) ^ 2 ∂P ≤ B i) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 P ∧
      ∫ x, (∑ i ∈ s, f i x) ^ 2 ∂P ≤ (s.card : ℝ) * ∑ i ∈ s, B i := by
  have hsum_lp : MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 P := memLp_finsetSum s hf
  refine ⟨hsum_lp, ?_⟩
  have hpt (x : Ω) : (∑ i ∈ s, f i x) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i x) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) (fun i ↦ f i x)
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using hcs
  have hrhs_int : Integrable (fun x ↦ (s.card : ℝ) * ∑ i ∈ s, (f i x) ^ 2) P :=
    (integrable_finsetSum s fun i hi ↦ (hf i hi).integrable_sq).const_mul _
  calc ∫ x, (∑ i ∈ s, f i x) ^ 2 ∂P
      ≤ ∫ x, (s.card : ℝ) * ∑ i ∈ s, (f i x) ^ 2 ∂P :=
        integral_mono hsum_lp.integrable_sq hrhs_int hpt
    _ = (s.card : ℝ) * ∑ i ∈ s, ∫ x, (f i x) ^ 2 ∂P := by
        rw [integral_const_mul, integral_finsetSum s fun i hi ↦ (hf i hi).integrable_sq]
    _ ≤ (s.card : ℝ) * ∑ i ∈ s, B i :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ hB i hi) (Nat.cast_nonneg _)

private lemma memLp_two_weighted_quadForm_shift_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {μ : EuclideanSpace ℝ (Fin n)} {σ α₀ : ℝ} (hσ : 0 < σ) (hα₀ : 0 < α₀)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hfD : IsWeaklyDiffWithMoments μ σ f D)
    (hD_lp : MemLp D 2 (multivariateGaussian μ (((1 + α₀) * σ ^ 2) • 1)))
    {Y W : Ω → EuclideanSpace ℝ (Fin n)}
    (hY_meas : Measurable Y)
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hW : HasLaw W (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hYW : IndepFun Y W P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {α : ℝ}, 0 < α → α ≤ α₀ / 2 →
      ∀ {w : Ω → ℝ}, AEStronglyMeasurable w P → (∀ x, |w x| ≤ 1) →
        MemLp (fun x ↦ w x * ∫ t in (0 : ℝ)..1,
          (W x).ofLp ⬝ᵥ D (Y x + t • (√α • W x)) *ᵥ (W x).ofLp) 2 P ∧
        ∫ x, (w x * ∫ t in (0 : ℝ)..1,
          (W x).ofLp ⬝ᵥ D (Y x + t • (√α • W x)) *ᵥ (W x).ofLp) ^ 2 ∂P ≤ C := by
  have hP : IsProbabilityMeasure P := hY.isProbabilityMeasure
  obtain ⟨K_D, hK_D, hshift⟩ :=
    uniform_gaussian_shift_bound_matrix (ι₁ := Fin n) (ι₂ := Fin n)
      hσ hα₀ (m := 4) (by norm_num) hY hW hYW
  let γη := multivariateGaussian μ (((1 + α₀) * σ ^ 2) • 1)
  let I_D : ℝ := ∫ u, ‖D u‖ ^ (2 : ℝ) ∂γη
  have hI_D : 0 ≤ I_D := integral_nonneg fun u ↦ Real.rpow_nonneg (norm_nonneg _) 2
  have hD_lp' : MemLp D (ENNReal.ofReal 2) γη := by simpa using hD_lp
  refine ⟨K_D * I_D, mul_nonneg hK_D hI_D, fun {α} hα hα_le {w} hw_meas hw_le ↦ ?_⟩
  let W' : Ω → EuclideanSpace ℝ (Fin n) := hW.aemeasurable.mk W
  have hW'_meas : Measurable W' := hW.aemeasurable.measurable_mk
  have hW'_ae : W =ᵐ[P] W' := hW.aemeasurable.ae_eq_mk
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  have hμ₀_prob : IsProbabilityMeasure μ₀ := ⟨by simp [μ₀]⟩
  let φ : Ω → ℝ → ℝ := fun x t ↦
    (W x).ofLp ⬝ᵥ D (Y x + t • (√α • W x)) *ᵥ (W x).ofLp
  let φ' : Ω → ℝ → ℝ := fun x t ↦
    (W' x).ofLp ⬝ᵥ D (Y x + t • (√α • W' x)) *ᵥ (W' x).ofLp
  have hφ'_meas : Measurable (Function.uncurry φ') := by
    have harg : Measurable (fun p : Ω × ℝ ↦ Y p.1 + p.2 • (√α • W' p.1)) :=
      (hY_meas.comp measurable_fst).add
        (measurable_snd.smul ((hW'_meas.comp measurable_fst).const_smul (√α)))
    have hWi (i : Fin n) : Measurable (fun p : Ω × ℝ ↦ W' p.1 i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp (hW'_meas.comp measurable_fst)
    have hDij (i j : Fin n) : Measurable (fun p : Ω × ℝ ↦ D (Y p.1 + p.2 • (√α • W' p.1)) i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (hfD.measurable_deriv.comp harg))
    have hexp : Function.uncurry φ' =
        fun p : Ω × ℝ ↦ ∑ i : Fin n, W' p.1 i *
          ∑ j : Fin n, D (Y p.1 + p.2 • (√α • W' p.1)) i j * W' p.1 j := by
      ext ⟨x, t⟩
      simp [φ', dotProduct, Matrix.mulVec]
    rw [hexp]
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      (hWi i).mul (Finset.measurable_sum Finset.univ fun j _ ↦ (hDij i j).mul (hWi j))
  have hint_φ'_meas : StronglyMeasurable (fun x ↦ ∫ t in (0 : ℝ)..1, φ' x t) := by
    have heq : (fun x ↦ ∫ t in (0 : ℝ)..1, φ' x t) = fun x ↦ ∫ t, φ' x t ∂μ₀ := by
      ext x
      exact intervalIntegral.integral_of_le zero_le_one
    rw [heq]
    exact hφ'_meas.stronglyMeasurable.integral_prod_right'
  let J : Ω → ℝ := fun x ↦ w x * ∫ t in (0 : ℝ)..1, φ x t
  have hJ_meas : AEStronglyMeasurable J P := by
    refine hw_meas.mul (hint_φ'_meas.aestronglyMeasurable.congr ?_)
    filter_upwards [hW'_ae.symm] with x hx
    simp only [φ, φ', hx]
  let G' : Ω × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (‖W' p.1‖ ^ (4 : ℝ) * ‖D (Y p.1 + (p.2 * √α) • W' p.1)‖ ^ (2 : ℝ))
  have hG'_meas : Measurable G' := by
    have harg : Measurable (fun p : Ω × ℝ ↦ Y p.1 + (p.2 * √α) • W' p.1) :=
      (hY_meas.comp measurable_fst).add
        ((measurable_snd.mul_const (√α)).smul (hW'_meas.comp measurable_fst))
    have hnormD : Measurable (fun p : Ω × ℝ ↦ ‖D (Y p.1 + (p.2 * √α) • W' p.1)‖ ^ (2 : ℝ)) := by
      have heq : (fun p : Ω × ℝ ↦ ‖D (Y p.1 + (p.2 * √α) • W' p.1)‖ ^ (2 : ℝ)) =
          fun p ↦ frobeniusSq (D (Y p.1 + (p.2 * √α) • W' p.1)) := by
        ext p
        rw [Real.rpow_two, frobeniusSq_eq_norm_sq]
      rw [heq]
      exact Finset.measurable_sum Finset.univ fun i _ ↦
        Finset.measurable_sum Finset.univ fun j _ ↦
          ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
            (hfD.measurable_deriv.comp harg))).pow_const 2
    exact (((hW'_meas.comp measurable_fst).norm.pow_const (4 : ℝ)).mul hnormD).ennreal_ofReal
  have hr_pos : 0 < √α := Real.sqrt_pos.mpr hα
  have hpt_ae : ∀ᵐ x ∂P,
      ENNReal.ofReal (J x ^ 2) ≤ ∫⁻ t, G' (x, t) ∂μ₀ := by
    filter_upwards [hW'_ae,
      intervalIntegrable_quadForm_of_weakDiff hσ hr_pos hfD hY hW hYW,
      intervalIntegrable_frobeniusSq_of_weakDiff hσ hr_pos hfD hY hW hYW] with
      x hxW hquad hfrob
    have hdom_t (t : ℝ) :
        φ x t ^ 2 ≤ frobeniusSq (D (Y x + t • (√α • W x))) * ‖W x‖ ^ 4 := by
      have habs := abs_dotProduct_mulVec_le (D (Y x + t • (√α • W x))) (W x) (W x)
      have hsq : |φ x t| ^ 2 ≤
          (√(frobeniusSq (D (Y x + t • (√α • W x)))) * ‖W x‖ * ‖W x‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs] at hsq
      refine hsq.trans_eq ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt (frobeniusSq_nonneg _)]
      ring
    have hint_φ : Integrable (φ x) μ₀ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hquad
    have hint_dom : Integrable
        (fun t ↦ frobeniusSq (D (Y x + t • (√α • W x))) * ‖W x‖ ^ 4) μ₀ :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hfrob).mul_const _
    have hint_φ2 : Integrable (fun t ↦ φ x t ^ 2) μ₀ :=
      hint_dom.mono' (hint_φ.aestronglyMeasurable.pow 2)
        (Filter.Eventually.of_forall fun t ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact hdom_t t)
    have hφ_lp2 : MemLp (φ x) 2 μ₀ :=
      (memLp_two_iff_integrable_sq hint_φ.aestronglyMeasurable).2 hint_φ2
    have hjensen : (∫ t in (0 : ℝ)..1, φ x t) ^ 2 ≤
        ∫ t, frobeniusSq (D (Y x + t • (√α • W x))) * ‖W x‖ ^ 4 ∂μ₀ := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hφ_lp2 (memLp_const 1)
      simp only [mul_one, one_pow, integral_const, probReal_univ, one_smul] at hcs
      exact hcs.trans (integral_mono hint_φ2 hint_dom hdom_t)
    have hJ_le : J x ^ 2 ≤ ∫ t, frobeniusSq (D (Y x + t • (√α • W x))) * ‖W x‖ ^ 4 ∂μ₀ := by
      have hw2 : w x ^ 2 ≤ 1 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hw_le x) 2
        simpa [sq_abs] using h
      calc J x ^ 2 = w x ^ 2 * (∫ t in (0 : ℝ)..1, φ x t) ^ 2 := mul_pow _ _ 2
        _ ≤ 1 * (∫ t in (0 : ℝ)..1, φ x t) ^ 2 :=
          mul_le_mul_of_nonneg_right hw2 (sq_nonneg _)
        _ ≤ ∫ t, frobeniusSq (D (Y x + t • (√α • W x))) * ‖W x‖ ^ 4 ∂μ₀ := by
          rw [one_mul]; exact hjensen
    calc ENNReal.ofReal (J x ^ 2)
        ≤ ENNReal.ofReal (∫ t, frobeniusSq (D (Y x + t • (√α • W x))) * ‖W x‖ ^ 4 ∂μ₀) :=
          ENNReal.ofReal_le_ofReal hJ_le
      _ = ∫⁻ t, ENNReal.ofReal
            (frobeniusSq (D (Y x + t • (√α • W x))) * ‖W x‖ ^ 4) ∂μ₀ :=
          ofReal_integral_eq_lintegral_ofReal hint_dom
            (Filter.Eventually.of_forall fun t ↦
              mul_nonneg (frobeniusSq_nonneg _) (pow_nonneg (norm_nonneg _) 4))
      _ = ∫⁻ t, G' (x, t) ∂μ₀ := by
          refine lintegral_congr fun t ↦ ?_
          dsimp only [G']
          rw [← hxW, Real.rpow_ofNat, Real.rpow_two, ← frobeniusSq_eq_norm_sq, smul_smul,
            mul_comm]
  have htonelli : ∫⁻ x, ENNReal.ofReal (J x ^ 2) ∂P ≤ ENNReal.ofReal (K_D * I_D) := by
    calc ∫⁻ x, ENNReal.ofReal (J x ^ 2) ∂P
        ≤ ∫⁻ x, (∫⁻ t, G' (x, t) ∂μ₀) ∂P := lintegral_mono_ae hpt_ae
      _ = ∫⁻ t, (∫⁻ x, G' (x, t) ∂P) ∂μ₀ := lintegral_lintegral_swap hG'_meas.aemeasurable
      _ ≤ ∫⁻ _t, ENNReal.ofReal (K_D * I_D) ∂μ₀ := by
          refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
          have hs0 : 0 ≤ t * √α := mul_nonneg ht.1.le hr_pos.le
          have hs_le : t * √α ≤ √(α₀ / 2) := by
            calc t * √α ≤ 1 * √α := mul_le_mul_of_nonneg_right ht.2 hr_pos.le
              _ = √α := one_mul _
              _ ≤ √(α₀ / 2) := Real.sqrt_le_sqrt hα_le
          obtain ⟨hint_s, hle_s⟩ := hshift (p := 2) one_le_two hD_lp' hs0 hs_le
          have hcongr : (fun x ↦ G' (x, t)) =ᵐ[P]
              fun x ↦ ENNReal.ofReal
                (‖W x‖ ^ (4 : ℝ) * ‖D (Y x + (t * √α) • W x)‖ ^ (2 : ℝ)) := by
            filter_upwards [hW'_ae] with x hxW
            dsimp only [G']
            rw [hxW]
          rw [lintegral_congr_ae hcongr,
            ← ofReal_integral_eq_lintegral_ofReal hint_s
              (Filter.Eventually.of_forall fun x ↦
                mul_nonneg (Real.rpow_nonneg (norm_nonneg _) 4)
                  (Real.rpow_nonneg (norm_nonneg _) 2))]
          exact ENNReal.ofReal_le_ofReal hle_s
      _ = ENNReal.ofReal (K_D * I_D) := by
          rw [lintegral_const, measure_univ, mul_one]
  have hJ2_int : Integrable (fun x ↦ J x ^ 2) P := by
    refine ⟨hJ_meas.pow 2, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun x ↦ ‖J x ^ 2‖ₑ) = fun x ↦ ENNReal.ofReal (J x ^ 2) := by
      ext x
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    rw [heq]
    exact lt_of_le_of_lt htonelli ENNReal.ofReal_lt_top
  have hJ_lp : MemLp J 2 P := (memLp_two_iff_integrable_sq hJ_meas).2 hJ2_int
  refine ⟨hJ_lp, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK_D hI_D),
    ofReal_integral_eq_lintegral_ofReal hJ2_int (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
  exact htonelli

end RegularBoundHelpers

private lemma memLp_two_three_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f₁ f₂ f₃ : Ω → ℝ} {B₁ B₂ B₃ : ℝ}
    (hf₁ : MemLp f₁ 2 P) (hf₂ : MemLp f₂ 2 P) (hf₃ : MemLp f₃ 2 P)
    (hB₁ : ∫ x, f₁ x ^ 2 ∂P ≤ B₁) (hB₂ : ∫ x, f₂ x ^ 2 ∂P ≤ B₂)
    (hB₃ : ∫ x, f₃ x ^ 2 ∂P ≤ B₃) :
    MemLp (fun x ↦ f₁ x + f₂ x + f₃ x) 2 P ∧
      ∫ x, (f₁ x + f₂ x + f₃ x) ^ 2 ∂P ≤ 4 * B₁ + 4 * B₂ + 2 * B₃ := by
  have h12 : MemLp (fun x ↦ f₁ x + f₂ x) 2 P :=
    (hf₁.add hf₂).ae_eq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have h123 : MemLp (fun x ↦ f₁ x + f₂ x + f₃ x) 2 P :=
    (h12.add hf₃).ae_eq (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine ⟨h123, ?_⟩
  have hs1 : Integrable (fun x ↦ 4 * f₁ x ^ 2) P := hf₁.integrable_sq.const_mul 4
  have hs2 : Integrable (fun x ↦ 4 * f₂ x ^ 2) P := hf₂.integrable_sq.const_mul 4
  have hs3 : Integrable (fun x ↦ 2 * f₃ x ^ 2) P := hf₃.integrable_sq.const_mul 2
  have hs12 : Integrable (fun x ↦ 4 * f₁ x ^ 2 + 4 * f₂ x ^ 2) P := hs1.add hs2
  have hpt (x : Ω) :
      (f₁ x + f₂ x + f₃ x) ^ 2 ≤ 4 * f₁ x ^ 2 + 4 * f₂ x ^ 2 + 2 * f₃ x ^ 2 := by
    nlinarith [sq_nonneg ((f₁ x + f₂ x) - f₃ x), sq_nonneg (f₁ x - f₂ x)]
  calc ∫ x, (f₁ x + f₂ x + f₃ x) ^ 2 ∂P
      ≤ ∫ x, (4 * f₁ x ^ 2 + 4 * f₂ x ^ 2 + 2 * f₃ x ^ 2) ∂P :=
        integral_mono h123.integrable_sq (hs12.add hs3) hpt
    _ = 4 * (∫ x, f₁ x ^ 2 ∂P) + 4 * (∫ x, f₂ x ^ 2 ∂P) + 2 * (∫ x, f₃ x ^ 2 ∂P) := by
        rw [integral_add (f := fun x ↦ 4 * f₁ x ^ 2 + 4 * f₂ x ^ 2)
            (g := fun x ↦ 2 * f₃ x ^ 2) hs12 hs3,
          integral_add (f := fun x ↦ 4 * f₁ x ^ 2) (g := fun x ↦ 4 * f₂ x ^ 2) hs1 hs2,
          integral_const_mul, integral_const_mul, integral_const_mul]
    _ ≤ 4 * B₁ + 4 * B₂ + 2 * B₃ := by linarith

private lemma exists_uniform_memLp_two_cvRegularPart
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n K m : ℕ}
    {μ : EuclideanSpace ℝ (Fin n)} {σ ρ : ℝ}
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)}
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Df₀ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Da : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hRand : IsExchangeableNormalRandomization P Y ω σ ρ)
    (hY_meas : Measurable Y)
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hc : IsPiecewiseSmoothComponents μ σ f₀ Df₀ a Da h) :
    ∃ α₁ : ℝ, 0 < α₁ ∧ ∃ C_R : ℝ, 0 ≤ C_R ∧
      ∀ α ∈ Set.Ioc 0 α₁,
        MemLp (cvRegularPart Y ω f₀ Df₀ a Da h α) 2 P ∧
        ∫ x, (cvRegularPart Y ω f₀ Df₀ a Da h α x) ^ 2 ∂P ≤ C_R := by
  open scoped Matrix.Norms.Frobenius in
  have hP : IsProbabilityMeasure P := hRand.isProbabilityMeasure
  obtain ⟨α₀, hα₀, hf4, hDf2, ha⟩ :=
    exists_common_alpha0_memLp_of_isPiecewiseSmoothComponents hRand.sigma_pos hc
  let g := piecewiseSmoothEstimator f₀ a h
  have hY4 : MemLp Y 4 P := hY.memLp_comp (IsGaussian.memLp_id _ 4 (by simp))
  let M_Y : ℝ := ∫ x, ‖Y x‖ ^ 4 ∂P
  have hMY_nn : 0 ≤ M_Y := integral_nonneg fun x ↦ pow_nonneg (norm_nonneg _) 4
  choose Cg hCg_nn hCg using fun k : Fin K ↦
    memLp_four_piecewiseSmoothEstimator_shift_of_alpha0 hRand.sigma_pos hα₀ hc hf4
      (fun l ↦ (ha l).1) hY (hRand.marginal_gaussian k) (hRand.indep_fold k).symm
  choose Cf hCf_nn hCf using fun k : Fin K ↦
    memLp_two_weighted_quadForm_shift_bound hRand.sigma_pos hα₀ hc.f₀_weakDiff hDf2 hY_meas hY
      (hRand.marginal_gaussian k) (hRand.indep_fold k).symm
  choose Ca hCa_nn hCa using fun (k : Fin K) (l : Fin m) ↦
    memLp_two_weighted_quadForm_shift_bound hRand.sigma_pos hα₀ (hc.a_weakDiff l) (ha l).2
      hY_meas hY (hRand.marginal_gaussian k) (hRand.indep_fold k).symm
  let B_A : ℝ := (((K : ℝ))⁻¹) ^ 2 * ((K : ℝ) * ∑ k : Fin K, (8 * M_Y + 8 * Cg k))
  let B_0 : ℝ := (2 / (K : ℝ)) ^ 2 * ((K : ℝ) * ∑ k : Fin K, Cf k)
  let B_1 : ℝ := (2 / (K : ℝ)) ^ 2 *
    ((K : ℝ) * ∑ k : Fin K, (m : ℝ) * ∑ l : Fin m, Ca k l)
  let C_R : ℝ := 4 * B_A + 4 * B_0 + 2 * B_1
  have hBA_nn : 0 ≤ B_A :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun k _ ↦ by linarith [hCg_nn k]))
  have hB0_nn : 0 ≤ B_0 :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun k _ ↦ hCf_nn k))
  have hB1_nn : 0 ≤ B_1 :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (Finset.sum_nonneg fun l _ ↦ hCa_nn k l)))
  refine ⟨α₀ / 2, half_pos hα₀, C_R, by linarith, fun α hα ↦ ?_⟩
  have hα_pos : 0 < α := hα.1
  have hα_le : α ≤ α₀ / 2 := hα.2
  have hr0 : 0 ≤ √α := Real.sqrt_nonneg α
  have hr_le : √α ≤ √(α₀ / 2) := Real.sqrt_le_sqrt hα_le
  -- Term 1: `A_α`
  have hZ_k (k : Fin K) :
      MemLp (fun x ↦ ‖Y x - g (Y x + √α • ω k x)‖ ^ 2) 2 P ∧
        ∫ x, (‖Y x - g (Y x + √α • ω k x)‖ ^ 2) ^ 2 ∂P ≤ 8 * M_Y + 8 * Cg k := by
    obtain ⟨hg_lp, hg_le⟩ := hCg k hr0 hr_le
    have hdiff4 : MemLp (fun x ↦ Y x - g (Y x + √α • ω k x)) 4 P := hY4.sub hg_lp
    have haesm : AEStronglyMeasurable (fun x ↦ ‖Y x - g (Y x + √α • ω k x)‖ ^ 2) P :=
      hdiff4.aestronglyMeasurable.norm.pow 2
    have hpt (x : Ω) :
        (‖Y x - g (Y x + √α • ω k x)‖ ^ 2) ^ 2 ≤
          8 * ‖Y x‖ ^ 4 + 8 * ‖g (Y x + √α • ω k x)‖ ^ 4 := by
      let u := ‖Y x‖
      let v := ‖g (Y x + √α • ω k x)‖
      have htri : ‖Y x - g (Y x + √α • ω k x)‖ ≤ u + v := norm_sub_le _ _
      have hpow4 : ‖Y x - g (Y x + √α • ω k x)‖ ^ 4 ≤ (u + v) ^ 4 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 4
      have huv4 : (u + v) ^ 4 ≤ 8 * u ^ 4 + 8 * v ^ 4 := by
        nlinarith [sq_nonneg (u ^ 2 - v ^ 2), sq_nonneg (u - v), sq_nonneg u, sq_nonneg v]
      calc (‖Y x - g (Y x + √α • ω k x)‖ ^ 2) ^ 2
          = ‖Y x - g (Y x + √α • ω k x)‖ ^ 4 := by ring
        _ ≤ (u + v) ^ 4 := hpow4
        _ ≤ 8 * u ^ 4 + 8 * v ^ 4 := huv4
    have hdom_int :
        Integrable (fun x ↦ 8 * ‖Y x‖ ^ 4 + 8 * ‖g (Y x + √α • ω k x)‖ ^ 4) P :=
      ((hY4.integrable_norm_pow (by norm_num)).const_mul 8).add
        ((hg_lp.integrable_norm_pow (by norm_num)).const_mul 8)
    have hsq_int : Integrable (fun x ↦ (‖Y x - g (Y x + √α • ω k x)‖ ^ 2) ^ 2) P :=
      (hdiff4.integrable_norm_pow (by norm_num)).congr
        (Filter.Eventually.of_forall fun x ↦ by dsimp only; ring)
    refine ⟨(memLp_two_iff_integrable_sq haesm).2 hsq_int, ?_⟩
    calc ∫ x, (‖Y x - g (Y x + √α • ω k x)‖ ^ 2) ^ 2 ∂P
        ≤ ∫ x, (8 * ‖Y x‖ ^ 4 + 8 * ‖g (Y x + √α • ω k x)‖ ^ 4) ∂P :=
          integral_mono hsq_int hdom_int hpt
      _ = 8 * M_Y + 8 * ∫ x, ‖g (Y x + √α • ω k x)‖ ^ 4 ∂P := by
          rw [integral_add (f := fun x ↦ 8 * ‖Y x‖ ^ 4)
              (g := fun x ↦ 8 * ‖g (Y x + √α • ω k x)‖ ^ 4)
              ((hY4.integrable_norm_pow (by norm_num)).const_mul 8)
              ((hg_lp.integrable_norm_pow (by norm_num)).const_mul 8),
            integral_const_mul, integral_const_mul]
      _ ≤ 8 * M_Y + 8 * Cg k := by linarith
  obtain ⟨hsumA_lp, hsumA_le⟩ :=
    memLp_two_finsetSum_sq_le Finset.univ (fun k _ ↦ (hZ_k k).1) (fun k _ ↦ (hZ_k k).2)
  simp only [Finset.card_univ, Fintype.card_fin] at hsumA_le
  let A_α : Ω → ℝ := fun x ↦ ((K : ℝ))⁻¹ * ∑ k : Fin K, ‖Y x - g (Y x + √α • ω k x)‖ ^ 2
  have hA_lp : MemLp A_α 2 P := hsumA_lp.const_mul _
  have hA_le : ∫ x, A_α x ^ 2 ∂P ≤ B_A := by
    have hrew : (fun x ↦ A_α x ^ 2) =
        fun x ↦ (((K : ℝ))⁻¹) ^ 2 * (∑ k : Fin K, ‖Y x - g (Y x + √α • ω k x)‖ ^ 2) ^ 2 := by
      ext x; dsimp only [A_α]; ring
    rw [hrew, integral_const_mul]
    exact mul_le_mul_of_nonneg_left hsumA_le (sq_nonneg _)
  -- Term 2: `Q0_α`
  have hQ0_k (k : Fin K) :
      MemLp (fun x ↦ ∫ t in (0 : ℝ)..1,
          (ω k x).ofLp ⬝ᵥ Df₀ (Y x + t • (√α • ω k x)) *ᵥ (ω k x).ofLp) 2 P ∧
        ∫ x, (∫ t in (0 : ℝ)..1,
          (ω k x).ofLp ⬝ᵥ Df₀ (Y x + t • (√α • ω k x)) *ᵥ (ω k x).ofLp) ^ 2 ∂P ≤ Cf k := by
    simpa only [one_mul] using
      hCf k hα_pos hα_le (w := fun _ ↦ 1) aestronglyMeasurable_const (fun _ ↦ by norm_num)
  obtain ⟨hsum0_lp, hsum0_le⟩ :=
    memLp_two_finsetSum_sq_le Finset.univ (fun k _ ↦ (hQ0_k k).1) (fun k _ ↦ (hQ0_k k).2)
  simp only [Finset.card_univ, Fintype.card_fin] at hsum0_le
  let Q0_α : Ω → ℝ := fun x ↦ (2 / (K : ℝ)) * ∑ k : Fin K,
    ∫ t in (0 : ℝ)..1, (ω k x).ofLp ⬝ᵥ Df₀ (Y x + t • (√α • ω k x)) *ᵥ (ω k x).ofLp
  have hQ0_lp : MemLp Q0_α 2 P := hsum0_lp.const_mul _
  have hQ0_le : ∫ x, Q0_α x ^ 2 ∂P ≤ B_0 := by
    have hrew : (fun x ↦ Q0_α x ^ 2) =
        fun x ↦ (2 / (K : ℝ)) ^ 2 * (∑ k : Fin K,
          ∫ t in (0 : ℝ)..1,
            (ω k x).ofLp ⬝ᵥ Df₀ (Y x + t • (√α • ω k x)) *ᵥ (ω k x).ofLp) ^ 2 := by
      ext x; dsimp only [Q0_α]; ring
    rw [hrew, integral_const_mul]
    exact mul_le_mul_of_nonneg_left hsum0_le (sq_nonneg _)
  -- Term 3: `Q1_α`
  have hw_kl_meas (k : Fin K) (l : Fin m) :
      AEStronglyMeasurable
        (fun x ↦ if 0 < h l (Y x + √α • ω k x) then (1 : ℝ) else 0) P := by
    let ωk' := (hRand.marginal_gaussian k).aemeasurable.mk (ω k)
    have hm : Measurable (fun x ↦ if 0 < h l (Y x + √α • ωk' x) then (1 : ℝ) else 0) :=
      Measurable.ite
        (measurableSet_lt measurable_const
          ((hc.h_measurable l).comp (hY_meas.add
            ((hRand.marginal_gaussian k).aemeasurable.measurable_mk.const_smul (√α)))))
        measurable_const measurable_const
    refine hm.aestronglyMeasurable.congr ?_
    filter_upwards [(hRand.marginal_gaussian k).aemeasurable.ae_eq_mk] with x hx
    simp only [ωk', hx]
  have hw_kl_le (k : Fin K) (l : Fin m) (x : Ω) :
      |if 0 < h l (Y x + √α • ω k x) then (1 : ℝ) else 0| ≤ 1 := by
    split_ifs <;> norm_num
  have hQ1_kl (k : Fin K) (l : Fin m) :=
    hCa k l hα_pos hα_le (hw_kl_meas k l) (hw_kl_le k l)
  have hQ1_k (k : Fin K) :
      MemLp (fun x ↦ ∑ l : Fin m,
          (if 0 < h l (Y x + √α • ω k x) then (1 : ℝ) else 0) *
            ∫ t in (0 : ℝ)..1,
              (ω k x).ofLp ⬝ᵥ Da l (Y x + t • (√α • ω k x)) *ᵥ (ω k x).ofLp) 2 P ∧
        ∫ x, (∑ l : Fin m,
          (if 0 < h l (Y x + √α • ω k x) then (1 : ℝ) else 0) *
            ∫ t in (0 : ℝ)..1,
              (ω k x).ofLp ⬝ᵥ Da l (Y x + t • (√α • ω k x)) *ᵥ (ω k x).ofLp) ^ 2 ∂P ≤
          (m : ℝ) * ∑ l : Fin m, Ca k l := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      memLp_two_finsetSum_sq_le Finset.univ (fun l _ ↦ (hQ1_kl k l).1) (fun l _ ↦ (hQ1_kl k l).2)
  obtain ⟨hsum1_lp, hsum1_le⟩ :=
    memLp_two_finsetSum_sq_le Finset.univ (fun k _ ↦ (hQ1_k k).1) (fun k _ ↦ (hQ1_k k).2)
  simp only [Finset.card_univ, Fintype.card_fin] at hsum1_le
  let Q1_α : Ω → ℝ := fun x ↦ (2 / (K : ℝ)) * ∑ k : Fin K, ∑ l : Fin m,
    (if 0 < h l (Y x + √α • ω k x) then (1 : ℝ) else 0) *
      ∫ t in (0 : ℝ)..1, (ω k x).ofLp ⬝ᵥ Da l (Y x + t • (√α • ω k x)) *ᵥ (ω k x).ofLp
  have hQ1_lp : MemLp Q1_α 2 P := hsum1_lp.const_mul _
  have hQ1_le : ∫ x, Q1_α x ^ 2 ∂P ≤ B_1 := by
    have hrew : (fun x ↦ Q1_α x ^ 2) =
        fun x ↦ (2 / (K : ℝ)) ^ 2 * (∑ k : Fin K, ∑ l : Fin m,
          (if 0 < h l (Y x + √α • ω k x) then (1 : ℝ) else 0) *
            ∫ t in (0 : ℝ)..1,
              (ω k x).ofLp ⬝ᵥ Da l (Y x + t • (√α • ω k x)) *ᵥ (ω k x).ofLp) ^ 2 := by
      ext x; dsimp only [Q1_α]; ring
    rw [hrew, integral_const_mul]
    exact mul_le_mul_of_nonneg_left hsum1_le (sq_nonneg _)
  change MemLp (fun x ↦ A_α x + Q0_α x + Q1_α x) 2 P ∧
    ∫ x, (A_α x + Q0_α x + Q1_α x) ^ 2 ∂P ≤ 4 * B_A + 4 * B_0 + 2 * B_1
  exact memLp_two_three_sum hA_lp hQ0_lp hQ1_lp hA_le hQ0_le hQ1_le

private lemma memLp_two_f0_sub_id_comp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {μ : EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 < σ)
    {Y : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Df₀ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hf₀ : IsWeaklyDiffWithMoments μ σ f₀ Df₀) :
    MemLp ((fun y ↦ f₀ y - y) ∘ Y) 2 P := by
  have hf₀Y : MemLp (f₀ ∘ Y) 2 P := hf₀.memLp_two_comp hσ hY
  have hY2 : MemLp Y 2 P := hY.hasGaussianLaw.memLp_two
  exact (hf₀Y.sub hY2).ae_eq (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma memLp_two_cvSingularPart
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n K : ℕ}
    {μ : EuclideanSpace ℝ (Fin n)} {σ ρ : ℝ}
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)}
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Df₀ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hRand : IsExchangeableNormalRandomization P Y ω σ ρ)
    (hY_meas : Measurable Y)
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hf₀ : IsWeaklyDiffWithMoments μ σ f₀ Df₀) (α : ℝ) :
    MemLp (cvSingularPart Y ω f₀ α) 2 P := by
  have hF_meas : Measurable (fun y ↦ f₀ y - y) := hf₀.measurable_val.sub measurable_id
  have hFY_lp : MemLp ((fun y ↦ f₀ y - y) ∘ Y) 2 P :=
    memLp_two_f0_sub_id_comp hRand.sigma_pos hY hf₀
  exact (memLp_inner_omegaBar (α := α) hRand hY_meas hF_meas hFY_lp).ae_eq
    (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Under `IsExchangeableNormalRandomization` and `IsPiecewiseSmoothComponents`, there exists
`α₁ > 0` such that both `cvEstimator` and `adjustedCvEstimator` belong to `L²(P)` for every
`α ∈ Set.Ioc 0 α₁` (ensuring `svar_adjustedCvEstimator_eq` and `mse_eq_bias_sq_add_svar_add_rvar`
apply without vacuity). -/
theorem exists_memLp_two_cvEstimator_and_adjustedCvEstimator
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n K m : ℕ}
    {μ : EuclideanSpace ℝ (Fin n)} {σ ρ : ℝ}
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)}
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Df₀ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Da : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hRand : IsExchangeableNormalRandomization P Y ω σ ρ)
    (hY_meas : Measurable Y)
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hc : IsPiecewiseSmoothComponents μ σ f₀ Df₀ a Da h) :
    ∃ α₁ : ℝ, 0 < α₁ ∧ ∀ α ∈ Set.Ioc 0 α₁,
      MemLp (cvEstimator Y ω (piecewiseSmoothEstimator f₀ a h) α) 2 P ∧
      MemLp (adjustedCvEstimator P Y ω f₀ a h α) 2 P := by
  have hP : IsProbabilityMeasure P := hRand.isProbabilityMeasure
  obtain ⟨α₁, hα₁, _, _, hR⟩ := exists_uniform_memLp_two_cvRegularPart hRand hY_meas hY hc
  refine ⟨α₁, hα₁, fun α hα ↦ ?_⟩
  have hD_lp : MemLp (cvMeasurablePart P Y ω a h α) 2 P :=
    memLp_two_cvMeasurablePart hRand hY_meas hY hc α
  have hR_lp : MemLp (cvRegularPart Y ω f₀ Df₀ a Da h α) 2 P := (hR α hα).1
  have hT_lp : MemLp (cvSingularPart Y ω f₀ α) 2 P :=
    memLp_two_cvSingularPart hRand hY_meas hY hc.f₀_weakDiff α
  have hadj_lp : MemLp (adjustedCvEstimator P Y ω f₀ a h α) 2 P :=
    (hD_lp.add (hR_lp.add hT_lp)).ae_eq
      (adjustedCvEstimator_ae_eq_decomposition hRand hY hc hα.1).symm
  have hV_lp : MemLp (cvControlVariate P Y ω a h α) 2 P :=
    memLp_two_cvControlVariate hRand hY_meas hY hc α
  have hcv_eq : cvEstimator Y ω (piecewiseSmoothEstimator f₀ a h) α =
      adjustedCvEstimator P Y ω f₀ a h α - cvControlVariate P Y ω a h α := by
    ext x
    simp [adjustedCvEstimator_apply]
  rw [hcv_eq]
  exact ⟨hadj_lp.sub hV_lp, hadj_lp⟩

private lemma integral_condVarGiven_adjustedCvEstimator_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n K m : ℕ}
    {μ : EuclideanSpace ℝ (Fin n)} {σ ρ α : ℝ}
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)}
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Df₀ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Da : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hRand : IsExchangeableNormalRandomization P Y ω σ ρ)
    (hY_meas : Measurable Y)
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hc : IsPiecewiseSmoothComponents μ σ f₀ Df₀ a Da h)
    (hα : 0 < α)
    (hR_lp : MemLp (cvRegularPart Y ω f₀ Df₀ a Da h α) 2 P) :
    ∫ x, Var[adjustedCvEstimator P Y ω f₀ a h α; P |
        MeasurableSpace.comap Y inferInstance] x ∂P =
      ∫ x, Var[cvRegularPart Y ω f₀ Df₀ a Da h α + cvSingularPart Y ω f₀ α; P |
        MeasurableSpace.comap Y inferInstance] x ∂P := by
  have hP : IsProbabilityMeasure P := hRand.isProbabilityMeasure
  have hD_sm : StronglyMeasurable[MeasurableSpace.comap Y inferInstance]
      (cvMeasurablePart P Y ω a h α) :=
    stronglyMeasurable_cvMeasurablePart (fun l ↦ (hc.a_weakDiff l).measurable_val) α
  have hD_int : Integrable (cvMeasurablePart P Y ω a h α) P :=
    (memLp_two_cvMeasurablePart hRand hY_meas hY hc α).integrable one_le_two
  have hT_lp : MemLp (cvSingularPart Y ω f₀ α) 2 P :=
    memLp_two_cvSingularPart hRand hY_meas hY hc.f₀_weakDiff α
  have hRT_int : Integrable (cvRegularPart Y ω f₀ Df₀ a Da h α + cvSingularPart Y ω f₀ α) P :=
    (hR_lp.add hT_lp).integrable one_le_two
  have hae := adjustedCvEstimator_ae_eq_decomposition hRand hY hc hα
  have hcongr :
      Var[adjustedCvEstimator P Y ω f₀ a h α; P |
          MeasurableSpace.comap Y inferInstance] =ᵐ[P]
        Var[cvMeasurablePart P Y ω a h α +
            (cvRegularPart Y ω f₀ Df₀ a Da h α + cvSingularPart Y ω f₀ α); P |
          MeasurableSpace.comap Y inferInstance] := by
    rw [← condCov_self (MeasurableSpace.comap Y inferInstance) _ P,
      ← condCov_self (MeasurableSpace.comap Y inferInstance) _ P]
    exact condCov_congr_ae (m := MeasurableSpace.comap Y inferInstance) hae hae
  exact integral_congr_ae
    (hcongr.trans (condVarGiven_add_stronglyMeasurable_left hY_meas hD_sm hD_int hRT_int))

end Decomposition

/-! ### 3. Reducible-Variance Asymptotics of `adjustedCvEstimator` -/

section Asymptotics

/-- At the antithetic equicorrelation endpoint `ρ = -1 / (K - 1)`, the reducible variance of
`adjustedCvEstimator` is `O(1)` as `α → 0⁺` without any nondegeneracy assumption on `f₀`. -/
theorem reducibleVariance_adjustedCvEstimator_isBigO_one_of_rho_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n K m : ℕ}
    {μ : EuclideanSpace ℝ (Fin n)} {σ ρ : ℝ}
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)}
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Df₀ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Da : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hRand : IsExchangeableNormalRandomization P Y ω σ ρ)
    (hY_meas : Measurable Y)
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hc : IsPiecewiseSmoothComponents μ σ f₀ Df₀ a Da h)
    (hρ : ρ = -(1 / ((K : ℝ) - 1))) :
    (fun α : ℝ ↦ ∫ x,
        Var[adjustedCvEstimator P Y ω f₀ a h α;
          P | MeasurableSpace.comap Y inferInstance] x ∂P)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hP : IsProbabilityMeasure P := hRand.isProbabilityMeasure
  obtain ⟨α₁, hα₁, C_R, _hCR_nn, hR⟩ :=
    exists_uniform_memLp_two_cvRegularPart hRand hY_meas hY hc
  have hsum0 : ∀ᵐ x ∂P, ∑ k : Fin K, ω k x = 0 := sum_omega_ae_eq_zero_of_rho_eq hRand hρ
  refine IsBigO.of_bound C_R ?_
  filter_upwards [Ioc_mem_nhdsGT hα₁] with α hα
  obtain ⟨hR_lp, hR_sq⟩ := hR α hα
  have hT0 : cvSingularPart Y ω f₀ α =ᵐ[P] 0 := by
    filter_upwards [hsum0] with x hx
    simp [cvSingularPart, omegaBar_apply, hx]
  have hRT : cvRegularPart Y ω f₀ Df₀ a Da h α + cvSingularPart Y ω f₀ α =ᵐ[P]
      cvRegularPart Y ω f₀ Df₀ a Da h α := by
    filter_upwards [hT0] with x hx
    simp only [Pi.add_apply, Pi.zero_apply] at hx ⊢
    rw [hx, add_zero]
  have hvar_eq :
      ∫ x, Var[adjustedCvEstimator P Y ω f₀ a h α;
          P | MeasurableSpace.comap Y inferInstance] x ∂P =
        ∫ x, Var[cvRegularPart Y ω f₀ Df₀ a Da h α;
          P | MeasurableSpace.comap Y inferInstance] x ∂P := by
    rw [integral_condVarGiven_adjustedCvEstimator_eq hRand hY_meas hY hc hα.1 hR_lp]
    refine integral_congr_ae ?_
    rw [← condCov_self (MeasurableSpace.comap Y inferInstance) _ P,
      ← condCov_self (MeasurableSpace.comap Y inferInstance) _ P]
    exact condCov_congr_ae (m := MeasurableSpace.comap Y inferInstance) hRT hRT
  have hnn :
      0 ≤ ∫ x, Var[adjustedCvEstimator P Y ω f₀ a h α;
          P | MeasurableSpace.comap Y inferInstance] x ∂P :=
    integral_nonneg_of_ae (condVar_nonneg (MeasurableSpace.comap Y inferInstance) _ P)
  rw [Real.norm_of_nonneg hnn, norm_one, mul_one, hvar_eq]
  exact (integral_condVarGiven_le_integral_sq hY_meas hR_lp).trans hR_sq

/-- For any non-antithetic equicorrelation `ρ > -1 / (K - 1)` and nondegenerate smooth baseline
`0 < ∫ x, ‖f₀ (Y x) - Y x‖ ^ 2 ∂P`, the reducible variance of `adjustedCvEstimator` has exact
order `Θ(1 / α)` as `α → 0⁺`. -/
theorem reducibleVariance_adjustedCvEstimator_isTheta_inv_of_rho_gt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n K m : ℕ}
    {μ : EuclideanSpace ℝ (Fin n)} {σ ρ : ℝ}
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)}
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Df₀ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Da : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hRand : IsExchangeableNormalRandomization P Y ω σ ρ)
    (hY_meas : Measurable Y)
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hc : IsPiecewiseSmoothComponents μ σ f₀ Df₀ a Da h)
    (hρ : -(1 / ((K : ℝ) - 1)) < ρ)
    (h_nondegen : 0 < ∫ x, ‖f₀ (Y x) - Y x‖ ^ 2 ∂P) :
    (fun α : ℝ ↦ ∫ x,
        Var[adjustedCvEstimator P Y ω f₀ a h α;
          P | MeasurableSpace.comap Y inferInstance] x ∂P)
      =Θ[nhdsWithin 0 (Set.Ioi 0)] (fun α : ℝ ↦ 1 / α) := by
  have hP : IsProbabilityMeasure P := hRand.isProbabilityMeasure
  obtain ⟨α₁, hα₁, C_R, hCR_nn, hR⟩ :=
    exists_uniform_memLp_two_cvRegularPart hRand hY_meas hY hc
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ f₀ y - y
  have hF_meas : Measurable F := hc.f₀_weakDiff.measurable_val.sub measurable_id
  have hFY_lp : MemLp (F ∘ Y) 2 P :=
    memLp_two_f0_sub_id_comp hRand.sigma_pos hY hc.f₀_weakDiff
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr hRand.k_pos
  have hK1_pos : 0 < (K : ℝ) - 1 := hRand.k_sub_one_pos
  have hfac_pos : 0 < 1 + ((K : ℝ) - 1) * ρ := by
    have hmul : ((K : ℝ) - 1) * (-(1 / ((K : ℝ) - 1))) < ((K : ℝ) - 1) * ρ :=
      mul_lt_mul_of_pos_left hρ hK1_pos
    have hneg1 : ((K : ℝ) - 1) * (-(1 / ((K : ℝ) - 1))) = -1 := by
      field_simp [hK1_pos.ne']
    linarith
  let c_ρ : ℝ :=
    (4 * σ ^ 2 / (K : ℝ)) * (1 + ((K : ℝ) - 1) * ρ) * ∫ x, ‖f₀ (Y x) - Y x‖ ^ 2 ∂P
  have hc_pos : 0 < c_ρ :=
    mul_pos (mul_pos (div_pos (mul_pos (by norm_num) (sq_pos_of_pos hRand.sigma_pos)) hK_pos)
      hfac_pos) h_nondegen
  have hT_var {α : ℝ} (hα : 0 < α) :
      ∫ x, Var[cvSingularPart Y ω f₀ α; P | MeasurableSpace.comap Y inferInstance] x ∂P =
        c_ρ / α := by
    have hvar := integral_condVarGiven_inner_omegaBar hRand hY_meas hF_meas hFY_lp hα
    change ∫ x, Var[cvSingularPart Y ω f₀ α; P | MeasurableSpace.comap Y inferInstance] x ∂P =
      (4 * σ ^ 2 / (α * (K : ℝ))) * (1 + ((K : ℝ) - 1) * ρ) *
        ∫ x, ‖f₀ (Y x) - Y x‖ ^ 2 ∂P at hvar
    rw [hvar]
    dsimp only [c_ρ]
    field_simp [hα.ne', hK_pos.ne']
  constructor
  · -- Upper bound `=O(1 / α)`
    refine IsBigO.of_bound (2 * C_R + 2 * c_ρ) ?_
    filter_upwards [Ioc_mem_nhdsGT (lt_min hα₁ zero_lt_one)] with α hα
    have hα_pos : 0 < α := hα.1
    have hα_le1 : α ≤ α₁ := hα.2.trans (min_le_left _ _)
    have hα_le_one : α ≤ 1 := hα.2.trans (min_le_right _ _)
    obtain ⟨hR_lp, hR_sq⟩ := hR α ⟨hα_pos, hα_le1⟩
    have hT_lp : MemLp (cvSingularPart Y ω f₀ α) 2 P :=
      memLp_two_cvSingularPart hRand hY_meas hY hc.f₀_weakDiff α
    have hnn :
        0 ≤ ∫ x, Var[adjustedCvEstimator P Y ω f₀ a h α;
            P | MeasurableSpace.comap Y inferInstance] x ∂P :=
      integral_nonneg_of_ae (condVar_nonneg (MeasurableSpace.comap Y inferInstance) _ P)
    have hinv_ge_one : 1 ≤ 1 / α := one_le_one_div hα_pos hα_le_one
    have hVR_le :
        ∫ x, Var[cvRegularPart Y ω f₀ Df₀ a Da h α;
            P | MeasurableSpace.comap Y inferInstance] x ∂P ≤ C_R :=
      (integral_condVarGiven_le_integral_sq hY_meas hR_lp).trans hR_sq
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / α),
      integral_condVarGiven_adjustedCvEstimator_eq hRand hY_meas hY hc hα_pos hR_lp]
    calc ∫ x, Var[cvRegularPart Y ω f₀ Df₀ a Da h α + cvSingularPart Y ω f₀ α;
            P | MeasurableSpace.comap Y inferInstance] x ∂P
        ≤ 2 * ∫ x, Var[cvRegularPart Y ω f₀ Df₀ a Da h α;
              P | MeasurableSpace.comap Y inferInstance] x ∂P +
            2 * ∫ x, Var[cvSingularPart Y ω f₀ α;
              P | MeasurableSpace.comap Y inferInstance] x ∂P :=
          integral_condVarGiven_add_le Y hR_lp hT_lp
      _ ≤ 2 * C_R + 2 * (c_ρ / α) := by rw [hT_var hα_pos]; linarith
      _ ≤ 2 * C_R * (1 / α) + 2 * c_ρ * (1 / α) := by
          have h1 : 2 * C_R ≤ 2 * C_R * (1 / α) :=
            le_mul_of_one_le_right (by positivity) hinv_ge_one
          have h2 : 2 * (c_ρ / α) = 2 * c_ρ * (1 / α) := by ring
          linarith
      _ = (2 * C_R + 2 * c_ρ) * (1 / α) := by ring
  · -- Lower bound `1 / α =O(...)`
    let α₂ : ℝ := min α₁ (c_ρ / (16 * (C_R + 1)))
    have hα₂_pos : 0 < α₂ := lt_min hα₁ (by positivity)
    refine IsBigO.of_bound (2 / c_ρ) ?_
    filter_upwards [Ioc_mem_nhdsGT hα₂_pos] with α hα
    have hα_pos : 0 < α := hα.1
    have hα_le1 : α ≤ α₁ := hα.2.trans (min_le_left _ _)
    have hα_le2 : α ≤ c_ρ / (16 * (C_R + 1)) := hα.2.trans (min_le_right _ _)
    obtain ⟨hR_lp, hR_sq⟩ := hR α ⟨hα_pos, hα_le1⟩
    have hT_lp : MemLp (cvSingularPart Y ω f₀ α) 2 P :=
      memLp_two_cvSingularPart hRand hY_meas hY hc.f₀_weakDiff α
    have hVR_le :
        ∫ x, Var[cvRegularPart Y ω f₀ Df₀ a Da h α;
            P | MeasurableSpace.comap Y inferInstance] x ∂P ≤ C_R :=
      (integral_condVarGiven_le_integral_sq hY_meas hR_lp).trans hR_sq
    have hcross_le :
        2 * √((∫ x, Var[cvRegularPart Y ω f₀ Df₀ a Da h α;
              P | MeasurableSpace.comap Y inferInstance] x ∂P) *
            (∫ x, Var[cvSingularPart Y ω f₀ α;
              P | MeasurableSpace.comap Y inferInstance] x ∂P)) ≤
          c_ρ / (2 * α) := by
      rw [hT_var hα_pos]
      have hprod_le :
          (∫ x, Var[cvRegularPart Y ω f₀ Df₀ a Da h α;
              P | MeasurableSpace.comap Y inferInstance] x ∂P) * (c_ρ / α) ≤
            C_R * (c_ρ / α) :=
        mul_le_mul_of_nonneg_right hVR_le (by positivity)
      have h16 : 16 * C_R * α ≤ c_ρ := by
        have hstep : α * (16 * (C_R + 1)) ≤ c_ρ := (le_div_iff₀ (by positivity)).mp hα_le2
        nlinarith
      have hsq_le : 4 * (C_R * (c_ρ / α)) ≤ (c_ρ / (2 * α)) ^ 2 := by
        have hrew1 : 4 * (C_R * (c_ρ / α)) = (16 * C_R * α * c_ρ) / (4 * α ^ 2) := by
          field_simp [hα_pos.ne']
          ring
        have hrew2 : (c_ρ / (2 * α)) ^ 2 = (c_ρ * c_ρ) / (4 * α ^ 2) := by ring
        rw [hrew1, hrew2]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h16 hc_pos.le)
          (by positivity)
      calc 2 * √((∫ x, Var[cvRegularPart Y ω f₀ Df₀ a Da h α;
                P | MeasurableSpace.comap Y inferInstance] x ∂P) * (c_ρ / α))
          ≤ 2 * √(C_R * (c_ρ / α)) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod_le) zero_le_two
        _ ≤ c_ρ / (2 * α) := by
            refine le_of_sq_le_sq ?_ (by positivity)
            rw [mul_pow, Real.sq_sqrt (by positivity)]
            norm_num at hsq_le ⊢
            exact hsq_le
    have hlow :
        c_ρ / (2 * α) ≤
          ∫ x, Var[adjustedCvEstimator P Y ω f₀ a h α;
              P | MeasurableSpace.comap Y inferInstance] x ∂P := by
      rw [integral_condVarGiven_adjustedCvEstimator_eq hRand hY_meas hY hc hα_pos hR_lp]
      have hrev := le_integral_condVarGiven_add hY_meas hR_lp hT_lp
      rw [hT_var hα_pos] at hrev hcross_le
      have hhalf : c_ρ / α - c_ρ / (2 * α) = c_ρ / (2 * α) := by
        field_simp [hα_pos.ne']
        ring
      linarith
    have hnn :
        0 ≤ ∫ x, Var[adjustedCvEstimator P Y ω f₀ a h α;
            P | MeasurableSpace.comap Y inferInstance] x ∂P :=
      (by positivity : 0 ≤ c_ρ / (2 * α)).trans hlow
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ 1 / α), Real.norm_of_nonneg hnn]
    calc 1 / α = (2 / c_ρ) * (c_ρ / (2 * α)) := by field_simp [hc_pos.ne', hα_pos.ne']
      _ ≤ (2 / c_ρ) * ∫ x, Var[adjustedCvEstimator P Y ω f₀ a h α;
            P | MeasurableSpace.comap Y inferInstance] x ∂P :=
          mul_le_mul_of_nonneg_left hlow (by positivity)

private lemma not_inv_isBigO_one_nhdsGT :
    ¬ ((fun α : ℝ ↦ 1 / α) =O[nhdsWithin 0 (Set.Ioi 0)] (fun _ : ℝ ↦ (1 : ℝ))) := by
  intro hO
  rw [isBigO_iff] at hO
  obtain ⟨c, hc⟩ := hO
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hc
  obtain ⟨δ, hδ_pos, hδ⟩ := hc
  let M : ℝ := max c 1
  have hM_pos : 0 < M + 1 := by positivity
  let α : ℝ := min (δ / 2) (1 / (M + 1))
  have hα_pos : 0 < α := lt_min (half_pos hδ_pos) (by positivity)
  have hα_lt_δ : α < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hmem : α ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi 0 := by
    refine ⟨?_, hα_pos⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hα_pos]
    exact hα_lt_δ
  have hbound : ‖1 / α‖ ≤ c * ‖(1 : ℝ)‖ := hδ hmem
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ 1 / α), norm_one, mul_one] at hbound
  have hle_M : 1 / α ≤ M := hbound.trans (le_max_left c 1)
  have hge_M1 : M + 1 ≤ 1 / α := by
    have hα_le : α ≤ 1 / (M + 1) := min_le_right _ _
    exact (le_div_iff₀ hα_pos).mpr ((le_div_iff₀' hM_pos).mp hα_le)
  linarith

/-- Necessary and sufficient characterization of bounded reducible variance for the
control-variate-adjusted estimator `adjustedCvEstimator`: when `0 < 𝔼[‖f₀(Y) - Y‖²]`, the
reducible variance is `O(1)` as `α → 0⁺` if and only if `ρ = -1 / (K - 1)`. -/
theorem reducibleVariance_adjustedCvEstimator_isBigO_one_iff_rho_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n K m : ℕ}
    {μ : EuclideanSpace ℝ (Fin n)} {σ ρ : ℝ}
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)}
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Df₀ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Da : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hRand : IsExchangeableNormalRandomization P Y ω σ ρ)
    (hY_meas : Measurable Y)
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hc : IsPiecewiseSmoothComponents μ σ f₀ Df₀ a Da h)
    (h_nondegen : 0 < ∫ x, ‖f₀ (Y x) - Y x‖ ^ 2 ∂P) :
    ((fun α : ℝ ↦ ∫ x,
        Var[adjustedCvEstimator P Y ω f₀ a h α;
          P | MeasurableSpace.comap Y inferInstance] x ∂P)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun _ : ℝ ↦ (1 : ℝ))) ↔
      ρ = -(1 / ((K : ℝ) - 1)) := by
  refine ⟨fun hO ↦ ?_,
    reducibleVariance_adjustedCvEstimator_isBigO_one_of_rho_eq hRand hY_meas hY hc⟩
  by_contra hne
  have hgt : -(1 / ((K : ℝ) - 1)) < ρ := lt_of_le_of_ne hRand.rho_mem.1 (Ne.symm hne)
  have hTheta :=
    reducibleVariance_adjustedCvEstimator_isTheta_inv_of_rho_gt hRand hY_meas hY hc hgt h_nondegen
  exact not_inv_isBigO_one_nhdsGT (hTheta.2.trans hO)

end Asymptotics

/-! ### 4. Hard-Thresholded Ridge Specialization and Concrete Witnesses -/

section HardThresholdSpecialization

private lemma integral_norm_zero_sub_sq_pos
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {μ : EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    {Y : Ω → EuclideanSpace ℝ (Fin n)}
    (hn : 0 < n) (hσ : 0 < σ)
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P) :
    0 < ∫ x, ‖(0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (Y x) - Y x‖ ^ 2 ∂P := by
  have hS : (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have hrew :
      (fun x ↦ ‖(0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (Y x) - Y x‖ ^ 2) =
        fun x ↦ ‖Y x - 0‖ ^ 2 := by
    ext x
    simp
  have hmap : ∫ x, ‖Y x - 0‖ ^ 2 ∂P =
      ∫ y, ‖y - 0‖ ^ 2 ∂(multivariateGaussian μ (σ ^ 2 • 1)) :=
    hY.integral_comp (f := fun y ↦ ‖y - 0‖ ^ 2) (by fun_prop)
  rw [hrew, hmap]
  have hm_lp : MemLp id 2 (multivariateGaussian μ (σ ^ 2 • 1)) := IsGaussian.memLp_two_id
  rw [TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix _ hm_lp 0,
    integral_id_multivariateGaussian, sub_zero,
    TauCeti.Probability.covMatrix_multivariateGaussian μ hS]
  have htr : Matrix.trace (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) = (n : ℝ) * σ ^ 2 := by
    simp [Matrix.trace, Matrix.diag_apply]
  rw [htr]
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  exact add_pos_of_nonneg_of_pos (sq_nonneg ‖μ‖) (mul_pos hn_pos (sq_pos_of_pos hσ))

private lemma eventuallyEq_reducibleVariance_adjustedHardThreshold
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n p K : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) {τ : Fin p → ℝ}
    (hτ : ∀ j : Fin p, 0 ≤ τ j)
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)}
    {σ ρ : ℝ}
    (hRand : IsExchangeableNormalRandomization P Y ω σ ρ)
    (hY_meas : Measurable Y) :
    (fun α : ℝ ↦ ∫ x,
        Var[adjustedHardThresholdEstimator X lam τ Y ω σ α;
          P | MeasurableSpace.comap Y inferInstance] x ∂P) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun α : ℝ ↦ ∫ x,
        Var[adjustedCvEstimator P Y ω 0 (hardThresholdRidgeAmp X lam)
            (hardThresholdRidgeThresh X lam τ) α;
          P | MeasurableSpace.comap Y inferInstance] x ∂P := by
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  have hae := adjustedHardThresholdEstimator_ae_eq_adjustedCvEstimator X lam hτ Y ω hα
    hRand.sigma_pos hY_meas hRand.marginal_gaussian hRand.indep_fold
  refine integral_congr_ae ?_
  rw [← condCov_self (MeasurableSpace.comap Y inferInstance) _ P,
    ← condCov_self (MeasurableSpace.comap Y inferInstance) _ P]
  exact condCov_congr_ae (m := MeasurableSpace.comap Y inferInstance) hae hae

/-- For any non-antithetic equicorrelation `ρ > -1 / (K - 1)` in positive sample dimension
`0 < n`, the reducible variance of `adjustedHardThresholdEstimator` has exact order `Θ(1 / α)` as
`α → 0⁺`. -/
theorem reducibleVariance_adjustedHardThresholdEstimator_isTheta_inv_of_rho_gt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n p K : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) {τ : Fin p → ℝ}
    (hτ : ∀ j : Fin p, 0 ≤ τ j) (hn : 0 < n)
    {μ : EuclideanSpace ℝ (Fin n)} {σ ρ : ℝ}
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)}
    (hRand : IsExchangeableNormalRandomization P Y ω σ ρ)
    (hY_meas : Measurable Y)
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hρ : -(1 / ((K : ℝ) - 1)) < ρ) :
    (fun α : ℝ ↦ ∫ x,
        Var[adjustedHardThresholdEstimator X lam τ Y ω σ α;
          P | MeasurableSpace.comap Y inferInstance] x ∂P)
      =Θ[nhdsWithin 0 (Set.Ioi 0)] (fun α : ℝ ↦ 1 / α) := by
  have hc := (isPiecewiseSmooth_hardThresholdRidge X lam τ μ hRand.sigma_pos).components
  have hnondegen := integral_norm_zero_sub_sq_pos hn hRand.sigma_pos hY
  have hTheta := reducibleVariance_adjustedCvEstimator_isTheta_inv_of_rho_gt
    hRand hY_meas hY hc hρ hnondegen
  have heq := eventuallyEq_reducibleVariance_adjustedHardThreshold X lam hτ hRand hY_meas
  exact ⟨(isBigO_congr heq EventuallyEq.rfl).mpr hTheta.1,
    (isBigO_congr EventuallyEq.rfl heq).mpr hTheta.2⟩

/-- Exact characterization of bounded reducible variance for the control-variate-adjusted
hard-thresholded ridge estimator `adjustedHardThresholdEstimator` in positive dimension `0 < n`:
its reducible variance is `O(1)` as `α → 0⁺` if and only if `ρ = -1 / (K - 1)`. -/
theorem reducibleVariance_adjustedHardThresholdEstimator_isBigO_one_iff_rho_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n p K : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) {τ : Fin p → ℝ}
    (hτ : ∀ j : Fin p, 0 ≤ τ j) (hn : 0 < n)
    {μ : EuclideanSpace ℝ (Fin n)} {σ ρ : ℝ}
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)}
    (hRand : IsExchangeableNormalRandomization P Y ω σ ρ)
    (hY_meas : Measurable Y)
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P) :
    ((fun α : ℝ ↦ ∫ x,
        Var[adjustedHardThresholdEstimator X lam τ Y ω σ α;
          P | MeasurableSpace.comap Y inferInstance] x ∂P)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun _ : ℝ ↦ (1 : ℝ))) ↔
      ρ = -(1 / ((K : ℝ) - 1)) := by
  have hc := (isPiecewiseSmooth_hardThresholdRidge X lam τ μ hRand.sigma_pos).components
  have hnondegen := integral_norm_zero_sub_sq_pos hn hRand.sigma_pos hY
  rw [isBigO_congr (eventuallyEq_reducibleVariance_adjustedHardThreshold X lam hτ hRand hY_meas)
    EventuallyEq.rfl]
  exact reducibleVariance_adjustedCvEstimator_isBigO_one_iff_rho_eq
    hRand hY_meas hY hc hnondegen

/-- Concrete non-vacuous witness (`n = 2`, `K = 2`, `σ = 1`, `ρ = -1`) demonstrating bounded
reducible variance for `adjustedCvEstimator` on `witnessEstimator`. -/
theorem reducibleVariance_adjustedCvEstimator_witness_isBigO_one :
    (fun α : ℝ ↦ ∫ p,
        Var[adjustedCvEstimator witnessMeasure witnessY witnessOmega witnessEstimator
            (Fin.elim0 : Fin 0 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
            (Fin.elim0 : Fin 0 → EuclideanSpace ℝ (Fin 2) → ℝ) α;
          witnessMeasure | MeasurableSpace.comap witnessY inferInstance] p ∂witnessMeasure)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hY_law : HasLaw witnessY
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) ((1 : ℝ) ^ 2 • 1)) witnessMeasure := by
    rw [one_pow, one_smul]
    exact (measurePreserving_fst :
      MeasurePreserving witnessY witnessMeasure (multivariateGaussian 0 1)).hasLaw
  have hc : IsPiecewiseSmoothComponents (0 : EuclideanSpace ℝ (Fin 2)) 1
      witnessEstimator (fun _ ↦ 1)
      (Fin.elim0 : Fin 0 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (Fin.elim0 : Fin 0 → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (Fin.elim0 : Fin 0 → EuclideanSpace ℝ (Fin 2) → ℝ) :=
    { f₀_weakDiff := isWeaklyDiffWithMoments_witness
      a_weakDiff := fun l ↦ l.elim0
      h_measurable := fun l ↦ l.elim0 }
  exact (reducibleVariance_adjustedCvEstimator_isBigO_one_iff_rho_eq
    isExchangeableNormalRandomization_witness measurable_fst hY_law hc witness_nondegen).mpr
    (by norm_num)

/-- Concrete non-vacuous witness (`n = 2`, `p = 2`, `K = 2`, `X = 1`, `lam = 1`, `τ = 1`,
`σ = 1`, `ρ = -1`) demonstrating bounded reducible variance for
`adjustedHardThresholdEstimator`. -/
theorem reducibleVariance_adjustedHardThresholdEstimator_witness_isBigO_one :
    (fun α : ℝ ↦ ∫ p,
        Var[adjustedHardThresholdEstimator (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (fun _ ↦ 1)
            witnessY witnessOmega 1 α;
          witnessMeasure | MeasurableSpace.comap witnessY inferInstance] p ∂witnessMeasure)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hY_law : HasLaw witnessY
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) ((1 : ℝ) ^ 2 • 1)) witnessMeasure := by
    rw [one_pow, one_smul]
    exact (measurePreserving_fst :
      MeasurePreserving witnessY witnessMeasure (multivariateGaussian 0 1)).hasLaw
  exact (reducibleVariance_adjustedHardThresholdEstimator_isBigO_one_iff_rho_eq
    (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (fun _ ↦ zero_le_one) (by norm_num)
    isExchangeableNormalRandomization_witness measurable_fst hY_law).mpr (by norm_num)

end HardThresholdSpecialization

end Papers.arxiv_2608_08089
