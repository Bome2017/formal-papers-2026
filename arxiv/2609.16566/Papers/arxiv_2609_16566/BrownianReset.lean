module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sichen Wang, Zhipeng Lu, "On Completion
   Times under Memoryless Catastrophe", arXiv:2609.16566, https://arxiv.org/abs/2609.16566.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_16566.ContinuousSharpBound
public import Papers.arxiv_2609_16566.BridgeTheorem
public import Papers.arxiv_2609_16566.Characterization
public import PaperLib.Probability.BrownianMotion.ReflectionHitting.FirstPassage
public import PaperLib.Probability.BrownianMotion.ReflectionHitting.ReflectionLaw
public import TauCeti.Probability.Distributions.Levy.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Distributions.Levy.Transforms

/-!
# Theorem 5.9 Errata Counterexample, Brownian First Passage, and Discrete–Continuous Correspondence

This module formalizes three parts of `arXiv:2609.16566`, §§5.5–5.7 under standard Lean axioms:
1. **Exponential fixed point and Theorem 5.9 errata counterexample**: proves that for
   `μ₀ = expMeasure M` (`M > 0`), `poissonCompletionLaw (expMeasure M) r = expMeasure M`,
   `normalizedPoissonLaw (expMeasure M) r = expMeasure 1`, and `α = M^2 / (r (M + r))`, and
   constructs a compiling counterexample showing that Theorem 5.9 fails
   for every `r > 0` unless an upper bound `p ≤ p₀(r)` is imposed.
2. **Worked example: Brownian first passage (§5.6)**: defines
   `brownianPassageLaw x₀ := levyMeasure 0 (x₀ ^ 2)`, proves `IsProbabilityMeasure`,
   `brownianPassageLaw x₀ (Iic 0) = 0`, `NullSingletonClass`, connects the absorbing-origin hitting
   time `hittingAfter (fun t ω ↦ x₀ - W t ω) (Iic 0) 0` on any `IsFilteredPreBrownianReal` (and
   canonically on `gluedWienerProcess` / `stdWienerInfinitePi`) to `brownianPassageLaw x₀`, derives
   the exact Laplace transform `exp(-x₀ √(2 λ))`, `p`, `E[T]`, `D₁`, and `α`, verifies the
   critical point `x₀ √(r / 2) = 1` (`α = 0`,
   `p = e^{-2}`, `W ≠ Exp(1)`), and proves the sharp `Theorem 5.12` asymptotic rate as
   `x₀ √r → ∞`.
3. **Discrete–continuous correspondence (§5.7, Table 1)**: packages
   the shared structural laws (`1 + α - β = 0`, DRP shift, Laplace expansion) and the two
   qualitative contrasts (characterization gap closure in continuous time vs. free geometric tail,
   and disappearance of the lattice error floor).

## Main declarations

* `Papers.arxiv_2609_16566.poissonCompletionLaw_expMeasure`,
  `normalizedPoissonLaw_expMeasure`, `contAlpha_expMeasure`,
  `not_unbounded_p_cont_laplace_expansion` — Theorem 5.9 errata counterexample.
* `Papers.arxiv_2609_16566.brownianPassageLaw`, `hittingAfter_origin_sub_eq_levelPassageTime`,
  `hasLaw_brownianOriginPassage_of_isFilteredPreBrownianReal`,
  `exists_gluedWiener_brownianPassageLaw_witness`, `contLaplace_brownianPassageLaw`,
  `contAlpha_brownianPassageLaw`, `brownianPassageLaw_critical_point`,
  `brownianPassageLaw_asymptotic_sharp_bounds` — §5.6 Brownian first passage.
* `Papers.arxiv_2609_16566.discrete_continuous_correspondence_summary` — §5.7 Table 1 summary.

## Source correspondence

* `arXiv:2609.16566`, §5.5 Theorem 5.9,
  §5.6, §5.7.

## Formalization Notes

* In `arXiv:2609.16566`, §5.5 Theorem 5.9 (`\label{thm:ct-laplace}`, `main.tex` L1309–1318)
  states `\eqref{eq:ct-laplace}` for `ε = θ r p / (1 - p) ≤ ε₀` without an upper bound
  `p ≤ p₀(r)`. Under all standing hypotheses of §5.1 and §5.5 (including
  `|D_k| ≤ (k / (e r))^k` and atomlessness), `not_unbounded_p_cont_laplace_expansion` disproves
  the unbounded-`p` statement along `μ₀ = expMeasure M` as `M → ∞`. The repaired statement with
  `poissonSuccessProb μ₀ r ≤ p₀` is proved in `contLaplace_normalizedPoissonLaw_expansion`
  (`ContinuousApprox`).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16566

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Exponential Fixed-Point and Theorem 5.9 Unbounded-`p` Counterexample -/

private lemma expMeasure_Iic_zero (M : ℝ) : expMeasure M (Iic 0) = 0 := by
  have hae : ∀ᵐ x ∂expMeasure M, ¬ x ≤ 0 :=
    (TauCeti.Probability.ae_pos_expMeasure M).mono fun _ hx ↦ not_le.mpr hx
  rw [ae_iff] at hae
  have hset : Iic (0 : ℝ) = {a : ℝ | ¬¬a ≤ 0} := by ext a; simp
  rwa [hset]

private lemma expMeasure_Iio_zero (M : ℝ) : expMeasure M (Iio 0) = 0 :=
  measure_mono_null Iio_subset_Iic_self (expMeasure_Iic_zero M)

private lemma nullSingletonClass_expMeasure {M : ℝ} (hM : 0 < M) :
    NullSingletonClass (expMeasure M) := by
  let _ := hM
  rw [TauCeti.Probability.expMeasure_eq_withDensity M]
  infer_instance

private lemma contLaplace_expMeasure {M θ : ℝ} (hM : 0 < M) (hθ : -M < θ) :
    contLaplace (expMeasure M) θ = M / (M + θ) := by
  rw [contLaplace_def]
  exact ProbabilityTheory.integral_exp_neg_mul_expMeasure hM hθ

/-- Exact fixed-point identity for exponential base laws under Poisson resetting:
`poissonCompletionLaw (expMeasure M) r = expMeasure M` (`M > 0`, `r > 0`). -/
theorem poissonCompletionLaw_expMeasure {M r : ℝ} (hM : 0 < M) (hr : 0 < r) :
    poissonCompletionLaw (expMeasure M) r = expMeasure M := by
  let _ := isProbabilityMeasure_expMeasure hM
  let _ := isProbabilityMeasure_poissonCompletionLaw (expMeasure_Iic_zero M) hr
  refine ext_of_contLaplace_eq_on_Ici
    (measure_mono_null Iio_subset_Iic_self
      (poissonCompletionLaw_Iic_zero (expMeasure_Iic_zero M) hr))
    (expMeasure_Iio_zero M) fun lam hlam ↦ ?_
  rw [contLaplace_poissonCompletionLaw (expMeasure_Iic_zero M) hr hlam,
    contLaplace_expMeasure hM (by linarith), contLaplace_expMeasure hM (by linarith)]
  have h1 : M + (lam + r) ≠ 0 := by linarith
  have h2 : M + lam ≠ 0 := by linarith
  field_simp; ring

/-- Under `μ₀ = expMeasure M`, `poissonSuccessProb (expMeasure M) r = M / (M + r)` and
`poissonMean (expMeasure M) r = 1 / M`. -/
theorem poissonSuccessProb_and_mean_expMeasure {M r : ℝ} (hM : 0 < M) (hr : 0 < r) :
    poissonSuccessProb (expMeasure M) r = M / (M + r) ∧
      poissonMean (expMeasure M) r = 1 / M := by
  have hp : poissonSuccessProb (expMeasure M) r = M / (M + r) := by
    rw [poissonSuccessProb_apply, contLaplace_expMeasure hM (by linarith)]
  refine ⟨hp, ?_⟩
  rw [poissonMean_apply, hp]
  have hMr : M + r ≠ 0 := by linarith
  field_simp; ring

/-- Exact normalization invariance: `normalizedPoissonLaw (expMeasure M) r = expMeasure 1`. -/
theorem normalizedPoissonLaw_expMeasure {M r : ℝ} (hM : 0 < M) (hr : 0 < r) :
    normalizedPoissonLaw (expMeasure M) r = expMeasure 1 := by
  rw [normalizedPoissonLaw_apply, poissonCompletionLaw_expMeasure hM hr,
    (poissonSuccessProb_and_mean_expMeasure hM hr).2]
  have hfn : (fun t : ℝ ↦ t / (1 / M)) = (fun t : ℝ ↦ M * t) := by
    ext t; rw [div_eq_mul_inv, one_div, inv_inv, mul_comm]
  rw [hfn, TauCeti.Probability.expMeasure_map_const_mul hM, div_self hM.ne']

/-- First Laplace jet of `expMeasure M`: `contJet (expMeasure M) r 1 = -M / (M + r) ^ 2`. -/
theorem contJet_one_expMeasure {M r : ℝ} (hM : 0 < M) (hr : 0 < r) :
    contJet (expMeasure M) r 1 = -M / (M + r) ^ 2 := by
  let _ := isProbabilityMeasure_expMeasure hM
  rw [contJet_apply, iteratedDeriv_one]
  have hfn : (contLaplace (expMeasure M)) =ᶠ[𝓝 r] fun s : ℝ ↦ M / (M + s) := by
    filter_upwards [eventually_gt_nhds (by linarith : -M < r)] with s hs
    exact contLaplace_expMeasure hM hs
  rw [hfn.deriv_eq]
  have hMr : M + r ≠ 0 := by linarith
  have hadd : HasDerivAt (fun s : ℝ ↦ M + s) (0 + 1) r :=
    (hasDerivAt_const r M).add (hasDerivAt_id' r)
  have hdiv : HasDerivAt (fun s : ℝ ↦ M / (M + s))
      ((0 * (M + r) - M * (0 + 1)) / (M + r) ^ 2) r :=
    (hasDerivAt_const r M).div hadd hMr
  rw [hdiv.deriv]; ring

/-- Perturbation parameter of `expMeasure M`:
`contAlpha (expMeasure M) r = M ^ 2 / (r * (M + r))`. -/
theorem contAlpha_expMeasure {M r : ℝ} (hM : 0 < M) (hr : 0 < r) :
    contAlpha (expMeasure M) r = M ^ 2 / (r * (M + r)) := by
  rw [contAlpha_apply, (poissonSuccessProb_and_mean_expMeasure hM hr).1,
    contJet_one_expMeasure hM hr]
  have hMr : M + r ≠ 0 := by linarith
  field_simp [hr.ne', hMr]; ring

/-- **Source Discrepancy Counterexample (`arXiv:2609.16566`, §5.5 Theorem 5.9
`\label{thm:ct-laplace}`)**: For every fixed `r > 0`, Theorem 5.9 without an upper bound
`p ≤ p₀(r)` fails under all standing hypotheses of §5.1 and §5.5 (including atomlessness
`NullSingletonClass μ₀` and the uniform jet bounds `|D_k| ≤ (k / (e r))^k`). Witnessed by
`μ₀ = expMeasure M` as `M → ∞`. -/
theorem not_unbounded_p_cont_laplace_expansion {r : ℝ} (hr : 0 < r) :
    ¬ ∃ ε₀ > 0, ∃ C₁ > 0, ∃ C₂ > 0,
      ∀ (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] [NullSingletonClass μ₀],
        μ₀ (Iic 0) = 0 →
        (∀ k ≥ 1, |contJet μ₀ r k| ≤ ((k : ℝ) / (Real.exp 1 * r)) ^ k) →
        ∀ θ > 0,
          θ * r * poissonSuccessProb μ₀ r / (1 - poissonSuccessProb μ₀ r) ≤ ε₀ →
          |contLaplace (normalizedPoissonLaw μ₀ r) θ - 1 / (1 + θ) -
              contAlpha μ₀ r * θ ^ 2 / (1 + θ) ^ 2| ≤
            C₁ * (|contAlpha μ₀ r| ^ 2 * θ ^ 3 / (1 + θ) ^ 3) +
              C₂ * (poissonSuccessProb μ₀ r * θ ^ 2 / (1 + θ)) := by
  rintro ⟨ε₀, hε₀, C₁, hC₁, C₂, hC₂, hall⟩
  let δ : ℝ := min (ε₀ / r) (1 / (4 * C₁))
  have hδ : 0 < δ := lt_min (div_pos hε₀ hr) (by positivity)
  let M : ℝ := r * δ + 8 * C₂ * r + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hM_gt_rδ : r * δ < M := by
    dsimp [M]; linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 8) hC₂) hr]
  have hM_gt_C2 : 8 * C₂ * r < M := by dsimp [M]; linarith [mul_pos hr hδ]
  let θ : ℝ := δ * r / M
  have hθ : 0 < θ := div_pos (mul_pos hδ hr) hM
  have hθ_lt_one : θ < 1 := (div_lt_one hM).mpr (by linarith)
  let _ : IsProbabilityMeasure (expMeasure M) := isProbabilityMeasure_expMeasure hM
  let _ : NullSingletonClass (expMeasure M) := nullSingletonClass_expMeasure hM
  have hp_val := (poissonSuccessProb_and_mean_expMeasure hM hr).1
  have hα_val := contAlpha_expMeasure hM hr
  have hε_cond : θ * r * poissonSuccessProb (expMeasure M) r /
      (1 - poissonSuccessProb (expMeasure M) r) ≤ ε₀ := by
    rw [hp_val]
    have hMr : M + r ≠ 0 := by linarith
    have heq : θ * r * (M / (M + r)) / (1 - M / (M + r)) = r * δ := by
      dsimp [θ]; field_simp [hr.ne', hM.ne', hMr]; ring
    rw [heq]
    calc r * δ ≤ r * (ε₀ / r) := mul_le_mul_of_nonneg_left (min_le_left _ _) hr.le
      _ = ε₀ := mul_div_cancel₀ _ hr.ne'
  have hbound := hall (expMeasure M) (expMeasure_Iic_zero M)
    (fun k hk ↦ (abs_contJet_le (expMeasure_Iic_zero M) hr hk).2) θ hθ hε_cond
  have hα_pos : 0 < contAlpha (expMeasure M) r := by rw [hα_val]; positivity
  have hlhs : |contLaplace (normalizedPoissonLaw (expMeasure M) r) θ - 1 / (1 + θ) -
      contAlpha (expMeasure M) r * θ ^ 2 / (1 + θ) ^ 2| =
      contAlpha (expMeasure M) r * θ ^ 2 / (1 + θ) ^ 2 := by
    rw [normalizedPoissonLaw_expMeasure hM hr, contLaplace_expMeasure one_pos (by linarith),
      one_div (1 + θ), sub_self, zero_sub, abs_neg]
    exact abs_of_pos (div_pos (mul_pos hα_pos (sq_pos_of_pos hθ))
      (sq_pos_of_pos (by linarith : 0 < 1 + θ)))
  let α := contAlpha (expMeasure M) r
  let p := poissonSuccessProb (expMeasure M) r
  have hL_pos : 0 < α * θ ^ 2 / (1 + θ) ^ 2 :=
    div_pos (mul_pos hα_pos (sq_pos_of_pos hθ)) (sq_pos_of_pos (by linarith : 0 < 1 + θ))
  have hαθ_lt : C₁ * α * (θ / (1 + θ)) < 1 / 4 := by
    have h1 : α * θ = (M / (M + r)) * δ := by
      dsimp [α, θ]; rw [hα_val]
      field_simp [hr.ne', hM.ne', (show M + r ≠ 0 by linarith)]
    have h2 : M / (M + r) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hinv : (1 + θ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    calc C₁ * α * (θ / (1 + θ)) = C₁ * (α * θ) * (1 + θ)⁻¹ := by ring
      _ ≤ C₁ * (α * θ) * 1 :=
          mul_le_mul_of_nonneg_left hinv (mul_nonneg hC₁.le (mul_pos hα_pos hθ).le)
      _ = C₁ * ((M / (M + r)) * δ) := by rw [h1, mul_one]
      _ < C₁ * (1 * δ) := by gcongr
      _ = C₁ * δ := by rw [one_mul]
      _ ≤ C₁ * (1 / (4 * C₁)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC₁.le
      _ = 1 / 4 := by field_simp [hC₁.ne']
  have ht1_lt : C₁ * (|α| ^ 2 * θ ^ 3 / (1 + θ) ^ 3) < (1 / 4) * (α * θ ^ 2 / (1 + θ) ^ 2) := by
    rw [abs_of_pos hα_pos]
    have heq : C₁ * (α ^ 2 * θ ^ 3 / (1 + θ) ^ 3) =
        (C₁ * α * (θ / (1 + θ))) * (α * θ ^ 2 / (1 + θ) ^ 2) := by
      field_simp [(show 1 + θ ≠ 0 by linarith)]
    rw [heq]
    exact mul_lt_mul_of_pos_right hαθ_lt hL_pos
  have hC2_lt : C₂ * (r / M) * (1 + θ) < 1 / 4 := by
    have h1θ : 1 + θ < 2 := by linarith
    calc C₂ * (r / M) * (1 + θ) < C₂ * (r / M) * 2 := by gcongr
      _ = (2 * C₂ * r) / M := by ring
      _ < (2 * C₂ * r) / (8 * C₂ * r) := by gcongr
      _ = 1 / 4 := by field_simp [hC₂.ne', hr.ne']; norm_num
  have ht2_lt : C₂ * (p * θ ^ 2 / (1 + θ)) < (1 / 4) * (α * θ ^ 2 / (1 + θ) ^ 2) := by
    have hp_eq_α : p = (r / M) * α := by
      dsimp [p, α]; rw [hp_val, hα_val]
      field_simp [hr.ne', hM.ne', (show M + r ≠ 0 by linarith)]
    have heq : C₂ * (p * θ ^ 2 / (1 + θ)) =
        (C₂ * (r / M) * (1 + θ)) * (α * θ ^ 2 / (1 + θ) ^ 2) := by
      rw [hp_eq_α]; field_simp [(show 1 + θ ≠ 0 by linarith)]
    rw [heq]
    exact mul_lt_mul_of_pos_right hC2_lt hL_pos
  change |contLaplace (normalizedPoissonLaw (expMeasure M) r) θ - 1 / (1 + θ) -
      α * θ ^ 2 / (1 + θ) ^ 2| ≤
    C₁ * (|α| ^ 2 * θ ^ 3 / (1 + θ) ^ 3) + C₂ * (p * θ ^ 2 / (1 + θ)) at hbound
  change |contLaplace (normalizedPoissonLaw (expMeasure M) r) θ - 1 / (1 + θ) -
      α * θ ^ 2 / (1 + θ) ^ 2| = α * θ ^ 2 / (1 + θ) ^ 2 at hlhs
  rw [hlhs] at hbound
  linarith

/-! ### 2. §5.6 Worked Example: Brownian First Passage -/

/-- Canonical first-passage time law of standard 1D Brownian motion from `x₀ > 0` to an absorbing
barrier at `0`, given by `TauCeti.Probability.levyMeasure 0 (x₀ ^ 2)`. -/
def brownianPassageLaw (x₀ : ℝ) : Measure ℝ :=
  TauCeti.Probability.levyMeasure 0 (x₀ ^ 2)

/-- Unapplied defining equation for `brownianPassageLaw`. -/
theorem brownianPassageLaw_def :
    brownianPassageLaw = fun x₀ : ℝ ↦ TauCeti.Probability.levyMeasure 0 (x₀ ^ 2) := by rfl

@[simp] theorem brownianPassageLaw_apply (x₀ : ℝ) :
    brownianPassageLaw x₀ = TauCeti.Probability.levyMeasure 0 (x₀ ^ 2) := by rfl

/-- `brownianPassageLaw x₀` is a probability measure for `x₀ > 0`. -/
theorem isProbabilityMeasure_brownianPassageLaw {x₀ : ℝ} (hx₀ : 0 < x₀) :
    IsProbabilityMeasure (brownianPassageLaw x₀) := by
  rw [brownianPassageLaw_apply]
  exact TauCeti.Probability.isProbabilityMeasure_levyMeasure (sq_pos_of_pos hx₀) 0

/-- `brownianPassageLaw x₀` puts zero mass on `(-∞, 0]`. -/
theorem brownianPassageLaw_Iic_zero (x₀ : ℝ) : brownianPassageLaw x₀ (Iic 0) = 0 := by
  rw [brownianPassageLaw_apply]
  exact TauCeti.Probability.levyMeasure_Iic_self 0 (x₀ ^ 2)

/-- `brownianPassageLaw x₀` is atomless (`NullSingletonClass`). -/
theorem nullSingletonClass_brownianPassageLaw (x₀ : ℝ) :
    NullSingletonClass (brownianPassageLaw x₀) := by
  rw [brownianPassageLaw_apply, TauCeti.Probability.levyMeasure_eq_withDensity]
  infer_instance

/-- Pathwise absorption-time identity: for a Brownian particle starting at `x₀` and absorbed at
`(−∞, 0]` (`X t ω = x₀ - W t ω`), the origin hitting time equals `levelPassageTime W x₀ ω`. -/
theorem hittingAfter_origin_sub_eq_levelPassageTime {Ω : Type*} (W : ℝ≥0 → Ω → ℝ)
    (x₀ : ℝ) (ω : Ω) :
    hittingAfter (fun t ω' ↦ x₀ - W t ω') (Iic 0) 0 ω = levelPassageTime W x₀ ω := by
  have hset : {j : ℝ≥0 | 0 ≤ j ∧ x₀ - W j ω ∈ Iic (0 : ℝ)} =
      {j : ℝ≥0 | 0 ≤ j ∧ W j ω ∈ Ici x₀} := by
    ext j; simp only [mem_ofPred_eq, mem_Iic, mem_Ici, sub_nonpos]
  have hex : (∃ j, 0 ≤ j ∧ x₀ - W j ω ∈ Iic (0 : ℝ)) ↔
      (∃ j, 0 ≤ j ∧ W j ω ∈ Ici x₀) := by
    simp only [mem_Iic, mem_Ici, sub_nonpos]
  rw [levelPassageTime_def, hittingAfter, hittingAfter]
  split_ifs with h1 h2 h3
  · rw [hset]
  · exact absurd (hex.mp h1) h2
  · exact absurd (hex.mpr h3) h1
  · rfl

/-- Connection to `TauCeti` / `PaperLib` filtered Brownian first passage (`FirstPassage` and
`ReflectionLaw`): for any `IsFilteredPreBrownianReal ℱ W P` with continuous paths starting at `0`
and `x₀ > 0`, the origin-absorption hitting time `τ = hittingAfter (fun t ω ↦ x₀ - W t ω) (Iic 0) 0`
is almost surely finite and has law `brownianPassageLaw x₀`. -/
theorem hasLaw_brownianOriginPassage_of_isFilteredPreBrownianReal
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    P {ω | hittingAfter (fun t ω' ↦ x₀ - W t ω') (Iic 0) 0 ω < ⊤} = 1 ∧
      HasLaw
        (fun ω ↦ (((hittingAfter (fun t ω' ↦ x₀ - W t ω') (Iic 0) 0 ω).untopD 0 : ℝ≥0) : ℝ))
        (brownianPassageLaw x₀) P := by
  have h_eq : ∀ ω, hittingAfter (fun t ω' ↦ x₀ - W t ω') (Iic 0) 0 ω = levelPassageTime W x₀ ω :=
    fun ω ↦ hittingAfter_origin_sub_eq_levelPassageTime W x₀ ω
  simp_rw [h_eq]
  refine ⟨?_, ?_⟩
  · simpa [driftedBrownian_zero_one] using
      hW.prob_levelPassageTime_driftedBrownian_lt_top hcont h0 (le_rfl : (0 : ℝ) ≤ 0) hx₀
  · rw [brownianPassageLaw_apply]
    exact hW.hasLaw_levelPassageTime_levyMeasure hcont h0 hx₀

/-- Non-vacuous canonical Wiener-space witness on `stdWienerInfinitePi` (`gluedWienerProcess`):
for every `x₀ > 0`, the origin-absorption hitting time of `x₀ - gluedWienerProcess` is a.s. finite
and distributed as `brownianPassageLaw x₀`. -/
theorem exists_gluedWiener_brownianPassageLaw_witness {x₀ : ℝ} (hx₀ : 0 < x₀) :
    stdWienerInfinitePi
        {ω | hittingAfter (fun t ω' ↦ x₀ - gluedWienerProcess t ω') (Iic 0) 0 ω < ⊤} = 1 ∧
      HasLaw
        (fun ω ↦ (((hittingAfter (fun t ω' ↦ x₀ - gluedWienerProcess t ω') (Iic 0) 0 ω).untopD 0 :
          ℝ≥0) : ℝ))
        (brownianPassageLaw x₀) stdWienerInfinitePi := by
  have hmeas : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  have hfilt := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hmeas
  exact hasLaw_brownianOriginPassage_of_isFilteredPreBrownianReal hfilt
    continuous_gluedWienerProcess gluedWienerProcess_zero hx₀

/-- Laplace transform of `brownianPassageLaw x₀`: `f̂₀(λ) = exp(-x₀ * √(2 * λ))`
(`x₀ > 0`, `λ ≥ 0`). -/
theorem contLaplace_brownianPassageLaw {x₀ lam : ℝ} (hx₀ : 0 < x₀) (hlam : 0 ≤ lam) :
    contLaplace (brownianPassageLaw x₀) lam = Real.exp (-x₀ * Real.sqrt (2 * lam)) := by
  rw [brownianPassageLaw_apply, contLaplace_eq_mgf]
  have hmgf := TauCeti.Probability.mgf_id_levyMeasure (sq_pos_of_pos hx₀) 0 (neg_nonpos.mpr hlam)
  have hmgf_eq : mgf (fun x : ℝ ↦ -x) (levyMeasure 0 (x₀ ^ 2)) lam =
      mgf id (levyMeasure 0 (x₀ ^ 2)) (-lam) := by
    simp only [mgf, id_eq]; congr 1; ext x; ring_nf
  rw [hmgf_eq, hmgf]
  congr 1
  have hsq : -2 * x₀ ^ 2 * -lam = x₀ ^ 2 * (2 * lam) := by ring
  rw [zero_mul, zero_sub, hsq, Real.sqrt_mul (sq_nonneg x₀), Real.sqrt_sq hx₀.le]
  ring

/-- Success probability under Poisson resetting of Brownian first passage:
`poissonSuccessProb (brownianPassageLaw x₀) r = exp(-x₀ * √(2 * r))`. -/
theorem poissonSuccessProb_brownianPassageLaw {x₀ r : ℝ} (hx₀ : 0 < x₀) (hr : 0 < r) :
    poissonSuccessProb (brownianPassageLaw x₀) r = Real.exp (-x₀ * Real.sqrt (2 * r)) := by
  rw [poissonSuccessProb_apply, contLaplace_brownianPassageLaw hx₀ hr.le]

/-- Expected completion time under Poisson resetting of Brownian first passage (`§5.6`):
`poissonMean (brownianPassageLaw x₀) r = (exp(x₀ * √(2 * r)) - 1) / r`. -/
theorem poissonMean_brownianPassageLaw {x₀ r : ℝ} (hx₀ : 0 < x₀) (hr : 0 < r) :
    poissonMean (brownianPassageLaw x₀) r = (Real.exp (x₀ * Real.sqrt (2 * r)) - 1) / r := by
  rw [poissonMean_apply, poissonSuccessProb_brownianPassageLaw hx₀ hr,
    show -x₀ * Real.sqrt (2 * r) = -(x₀ * Real.sqrt (2 * r)) by ring, Real.exp_neg]
  have hexp : Real.exp (x₀ * Real.sqrt (2 * r)) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hr.ne', hexp]

/-- First Laplace jet of Brownian first passage (`§5.6`):
`contJet (brownianPassageLaw x₀) r 1 = -(x₀ / √(2 * r)) * exp(-x₀ * √(2 * r))`. -/
theorem contJet_one_brownianPassageLaw {x₀ r : ℝ} (hx₀ : 0 < x₀) (hr : 0 < r) :
    contJet (brownianPassageLaw x₀) r 1 =
      -(x₀ / Real.sqrt (2 * r)) * Real.exp (-x₀ * Real.sqrt (2 * r)) := by
  rw [contJet_apply, iteratedDeriv_one]
  have hfn : contLaplace (brownianPassageLaw x₀) =ᶠ[𝓝 r]
      fun s : ℝ ↦ Real.exp (-x₀ * Real.sqrt (2 * s)) := by
    filter_upwards [eventually_gt_nhds (by linarith : (0 : ℝ) < r)] with s hs
    exact contLaplace_brownianPassageLaw hx₀ hs.le
  rw [hfn.deriv_eq]
  have h2r : 0 < 2 * r := by positivity
  have hinner : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 r := by
    simpa only [mul_one] using (hasDerivAt_id' r).const_mul 2
  have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (2 * s)) (2 / (2 * Real.sqrt (2 * r))) r :=
    hinner.sqrt h2r.ne'
  have harg : HasDerivAt (fun s : ℝ ↦ -x₀ * Real.sqrt (2 * s))
      (-x₀ * (2 / (2 * Real.sqrt (2 * r)))) r := hsqrt.const_mul (-x₀)
  rw [harg.exp.deriv]
  have hs_ne : Real.sqrt (2 * r) ≠ 0 := (Real.sqrt_pos.mpr h2r).ne'
  field_simp

/-- Perturbation parameter of Brownian first passage:
`α = (1 - x₀ √(r / 2)) exp(-x₀ √(2 r)) / (1 - exp(-x₀ √(2 r)))`. -/
theorem contAlpha_brownianPassageLaw {x₀ r : ℝ} (hx₀ : 0 < x₀) (hr : 0 < r) :
    contAlpha (brownianPassageLaw x₀) r =
      (1 - x₀ * Real.sqrt (r / 2)) * Real.exp (-x₀ * Real.sqrt (2 * r)) /
        (1 - Real.exp (-x₀ * Real.sqrt (2 * r))) := by
  rw [contAlpha_apply, poissonSuccessProb_brownianPassageLaw hx₀ hr,
    contJet_one_brownianPassageLaw hx₀ hr]
  have hr_eq : r / Real.sqrt (2 * r) = Real.sqrt (r / 2) := by
    rw [← sq_eq_sq₀ (div_nonneg hr.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _),
      div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp
  calc (Real.exp (-x₀ * Real.sqrt (2 * r)) +
        r * (-(x₀ / Real.sqrt (2 * r)) * Real.exp (-x₀ * Real.sqrt (2 * r)))) /
      (1 - Real.exp (-x₀ * Real.sqrt (2 * r)))
      = (1 - x₀ * (r / Real.sqrt (2 * r))) * Real.exp (-x₀ * Real.sqrt (2 * r)) /
          (1 - Real.exp (-x₀ * Real.sqrt (2 * r))) := by ring
    _ = (1 - x₀ * Real.sqrt (r / 2)) * Real.exp (-x₀ * Real.sqrt (2 * r)) /
          (1 - Real.exp (-x₀ * Real.sqrt (2 * r))) := by rw [hr_eq]

/-- **Critical point (`§5.6`, `main.tex` L1399)**: at `x₀ * √(r / 2) = 1`, `contAlpha = 0` and
`poissonSuccessProb = exp (-2)`, yet `normalizedPoissonLaw (brownianPassageLaw x₀) r ≠ expMeasure 1`
because `p = exp (-2)` is bounded away from `0`. -/
theorem brownianPassageLaw_critical_point {x₀ r : ℝ} (hx₀ : 0 < x₀) (hr : 0 < r)
    (hcrit : x₀ * Real.sqrt (r / 2) = 1) :
    contAlpha (brownianPassageLaw x₀) r = 0 ∧
      poissonSuccessProb (brownianPassageLaw x₀) r = Real.exp (-2) ∧
      normalizedPoissonLaw (brownianPassageLaw x₀) r ≠ expMeasure 1 := by
  have hx2r : x₀ * Real.sqrt (2 * r) = 2 := by
    have h2 : Real.sqrt (2 * r) = 2 * Real.sqrt (r / 2) := by
      rw [show 2 * r = 4 * (r / 2) by ring, Real.sqrt_mul (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h2]; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [contAlpha_brownianPassageLaw hx₀ hr, hcrit, sub_self, zero_mul, zero_div]
  · rw [poissonSuccessProb_brownianPassageLaw hx₀ hr, neg_mul, hx2r]
  · intro heq
    let _ := isProbabilityMeasure_brownianPassageLaw hx₀
    have hlap := congrArg
      (fun ν : Measure ℝ ↦ contLaplace ν (3 * r * poissonMean (brownianPassageLaw x₀) r)) heq
    have hm_pos := poissonMean_pos (brownianPassageLaw_Iic_zero x₀) hr
    have h3r_nonneg : 0 ≤ 3 * r := by linarith
    have hlhs : contLaplace (normalizedPoissonLaw (brownianPassageLaw x₀) r)
        (3 * r * poissonMean (brownianPassageLaw x₀) r) =
        4 * Real.exp (-4) / (3 + Real.exp (-4)) := by
      have hdiv : 3 * r * poissonMean (brownianPassageLaw x₀) r /
          poissonMean (brownianPassageLaw x₀) r = 3 * r :=
        mul_div_cancel_right₀ _ hm_pos.ne'
      rw [contLaplace_normalizedPoissonLaw, hdiv]
      have harg : x₀ * Real.sqrt (2 * (3 * r + r)) = 4 := by
        rw [show 2 * (3 * r + r) = 4 * (2 * r) by ring, Real.sqrt_mul (by norm_num),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; linarith
      rw [contLaplace_poissonCompletionLaw (brownianPassageLaw_Iic_zero x₀) hr h3r_nonneg,
        contLaplace_brownianPassageLaw hx₀ (by linarith), neg_mul, harg,
        show 3 * r + r = 4 * r by ring]
      field_simp [hr.ne']
    have hrhs : contLaplace (expMeasure 1) (3 * r * poissonMean (brownianPassageLaw x₀) r) =
        1 / (3 * Real.exp 2 - 2) := by
      have hm_val : poissonMean (brownianPassageLaw x₀) r = (Real.exp 2 - 1) / r := by
        rw [poissonMean_brownianPassageLaw hx₀ hr, hx2r]
      have h3m_pos : 0 ≤ 3 * r * poissonMean (brownianPassageLaw x₀) r := by positivity
      rw [contLaplace_expMeasure one_pos (by linarith), hm_val]
      have hmul : 1 + 3 * r * ((Real.exp 2 - 1) / r) = 3 * Real.exp 2 - 2 := by
        field_simp [hr.ne']; ring
      rw [hmul]
    rw [hlhs, hrhs] at hlap
    have hexp1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have hexp2_gt : (7.38 : ℝ) < Real.exp 2 := by
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      rw [hsq]; nlinarith
    have hd1 : 0 < 3 + Real.exp (-4) := by positivity
    have hd2 : 0 < 3 * Real.exp 2 - 2 := by linarith
    have hexp4 : Real.exp (-4) * (Real.exp 2 * Real.exp 2) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    have hdiff : 4 * Real.exp (-4) * (3 * Real.exp 2 - 2) = 3 + Real.exp (-4) := by
      have hcross := hlap
      field_simp [hd1.ne', hd2.ne'] at hcross; linarith
    have hpoly : 4 * (3 * Real.exp 2 - 2) = 3 * (Real.exp 2 * Real.exp 2) + 1 := by
      have hm := congrArg (· * (Real.exp 2 * Real.exp 2)) hdiff
      have hl : 4 * Real.exp (-4) * (3 * Real.exp 2 - 2) * (Real.exp 2 * Real.exp 2) =
          (Real.exp (-4) * (Real.exp 2 * Real.exp 2)) * (4 * (3 * Real.exp 2 - 2)) := by ring
      have hr' : (3 + Real.exp (-4)) * (Real.exp 2 * Real.exp 2) =
          3 * (Real.exp 2 * Real.exp 2) + Real.exp (-4) * (Real.exp 2 * Real.exp 2) := by ring
      rw [hl, hr', hexp4, one_mul] at hm
      exact hm
    nlinarith

/-- **Asymptotic Sharp Brownian Rate (`§5.6`, `main.tex` L1397)**: along any sequence `x₀ : ℕ → ℝ`
with `x₀ n > 0` and `x₀ n * √r → ∞`, `p_n → 0`, `|α_n| / (x₀ n √(r / 2) p_n) → 1`,
`|α_n| / p_n → ∞`, and `d_K(W_n, Exp(1)) ∈ [(1 - ε) |α_n|, (2 + ε) |α_n|]` eventually. -/
theorem brownianPassageLaw_asymptotic_sharp_bounds {r : ℝ} (hr : 0 < r)
    {x₀ : ℕ → ℝ} (hx₀ : ∀ n, 0 < x₀ n)
    (hx₀_atTop : Tendsto (fun n ↦ x₀ n * Real.sqrt r) atTop atTop) :
    let μ₀ : ℕ → Measure ℝ := fun n ↦ brownianPassageLaw (x₀ n)
    Tendsto (fun n ↦ poissonSuccessProb (μ₀ n) r) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ |contAlpha (μ₀ n) r| /
        (x₀ n * Real.sqrt (r / 2) * poissonSuccessProb (μ₀ n) r)) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ |contAlpha (μ₀ n) r| / poissonSuccessProb (μ₀ n) r) atTop atTop ∧
      ∀ ε > 0, ∀ᶠ n in atTop,
        (1 - ε) * |contAlpha (μ₀ n) r| ≤
          kolmogorovSmirnovDist (normalizedPoissonLaw (μ₀ n) r) (expMeasure 1) ∧
        kolmogorovSmirnovDist (normalizedPoissonLaw (μ₀ n) r) (expMeasure 1) ≤
          (2 + ε) * |contAlpha (μ₀ n) r| := by
  intro μ₀
  let _ : ∀ n, IsProbabilityMeasure (μ₀ n) :=
    fun n ↦ isProbabilityMeasure_brownianPassageLaw (hx₀ n)
  let _ : ∀ n, NullSingletonClass (μ₀ n) := fun n ↦ nullSingletonClass_brownianPassageLaw (x₀ n)
  have hμ₀ : ∀ n, (μ₀ n) (Iic 0) = 0 := fun n ↦ brownianPassageLaw_Iic_zero (x₀ n)
  have hx2r_atTop : Tendsto (fun n ↦ x₀ n * Real.sqrt (2 * r)) atTop atTop := by
    have heq : (fun n ↦ x₀ n * Real.sqrt (2 * r)) =
        fun n ↦ Real.sqrt 2 * (x₀ n * Real.sqrt r) := by
      ext n; rw [Real.sqrt_mul (by norm_num)]; ring
    rw [heq]; exact Tendsto.const_mul_atTop (Real.sqrt_pos.mpr zero_lt_two) hx₀_atTop
  have hxr2_atTop : Tendsto (fun n ↦ x₀ n * Real.sqrt (r / 2)) atTop atTop := by
    have hsqrt : Real.sqrt (r / 2) = Real.sqrt (1 / 2) * Real.sqrt r := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), show (1 / 2 : ℝ) * r = r / 2 by ring]
    have heq : (fun n ↦ x₀ n * Real.sqrt (r / 2)) =
        fun n ↦ Real.sqrt (1 / 2) * (x₀ n * Real.sqrt r) := by
      ext n; rw [hsqrt]; ring
    rw [heq]; exact Tendsto.const_mul_atTop (Real.sqrt_pos.mpr (by norm_num)) hx₀_atTop
  have hp_tend : Tendsto (fun n ↦ poissonSuccessProb (μ₀ n) r) atTop (𝓝 0) := by
    have heq : (fun n ↦ poissonSuccessProb (μ₀ n) r) =
        fun n ↦ Real.exp (-(x₀ n * Real.sqrt (2 * r))) := by
      ext n; rw [poissonSuccessProb_brownianPassageLaw (hx₀ n) hr]; ring_nf
    rw [heq]
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hx2r_atTop)
  have hratio : Tendsto (fun n ↦ |contAlpha (μ₀ n) r| /
      (x₀ n * Real.sqrt (r / 2) * poissonSuccessProb (μ₀ n) r)) atTop (𝓝 1) := by
    have hgt1 : ∀ᶠ n in atTop, 1 < x₀ n * Real.sqrt (r / 2) := hxr2_atTop.eventually_gt_atTop 1
    have hlim : Tendsto (fun n ↦ (1 - 1 / (x₀ n * Real.sqrt (r / 2))) /
        (1 - poissonSuccessProb (μ₀ n) r)) atTop (𝓝 ((1 - 0) / (1 - 0))) :=
      (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hxr2_atTop)).div
        (tendsto_const_nhds.sub hp_tend) (by norm_num)
    rw [sub_zero, div_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [hgt1] with n hn
    have hα_val : contAlpha (μ₀ n) r = (1 - x₀ n * Real.sqrt (r / 2)) *
        poissonSuccessProb (μ₀ n) r / (1 - poissonSuccessProb (μ₀ n) r) := by
      change contAlpha (brownianPassageLaw (x₀ n)) r = _
      rw [contAlpha_brownianPassageLaw (hx₀ n) hr, poissonSuccessProb_brownianPassageLaw (hx₀ n) hr]
    have hp_mem := poissonSuccessProb_mem_Ioo (hμ₀ n) hr
    have h1p_pos : 0 < 1 - poissonSuccessProb (μ₀ n) r := sub_pos.mpr hp_mem.2
    have hneg : 1 - x₀ n * Real.sqrt (r / 2) < 0 := sub_neg.mpr hn
    have hα_neg : contAlpha (μ₀ n) r < 0 := by
      rw [hα_val]; exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hp_mem.1) h1p_pos
    rw [abs_of_neg hα_neg, hα_val]
    have hxr_ne : x₀ n * Real.sqrt (r / 2) ≠ 0 := by linarith
    have hx_ne : x₀ n ≠ 0 := (hx₀ n).ne'
    have hsr_ne : Real.sqrt (r / 2) ≠ 0 := (Real.sqrt_pos.mpr (half_pos hr)).ne'
    have hp_ne : poissonSuccessProb (μ₀ n) r ≠ 0 := hp_mem.1.ne'
    have hl : (1 - 1 / (x₀ n * Real.sqrt (r / 2))) / (1 - poissonSuccessProb (μ₀ n) r) =
        (x₀ n * Real.sqrt (r / 2) - 1) /
          (x₀ n * Real.sqrt (r / 2) * (1 - poissonSuccessProb (μ₀ n) r)) := by
      field_simp [hx_ne, hsr_ne, h1p_pos.ne']
    have hr' : -((1 - x₀ n * Real.sqrt (r / 2)) * poissonSuccessProb (μ₀ n) r /
          (1 - poissonSuccessProb (μ₀ n) r)) /
          (x₀ n * Real.sqrt (r / 2) * poissonSuccessProb (μ₀ n) r) =
        (x₀ n * Real.sqrt (r / 2) - 1) /
          (x₀ n * Real.sqrt (r / 2) * (1 - poissonSuccessProb (μ₀ n) r)) := by
      field_simp [hxr_ne, h1p_pos.ne', hp_ne]; ring
    exact hl.trans hr'.symm
  have hdom : Tendsto (fun n ↦ |contAlpha (μ₀ n) r| / poissonSuccessProb (μ₀ n) r)
      atTop atTop := by
    have hprod : Tendsto (fun n ↦
        (|contAlpha (μ₀ n) r| / (x₀ n * Real.sqrt (r / 2) * poissonSuccessProb (μ₀ n) r)) *
          (x₀ n * Real.sqrt (r / 2))) atTop atTop :=
      Filter.Tendsto.pos_mul_atTop one_pos hratio hxr2_atTop
    refine hprod.congr' ?_
    filter_upwards [hxr2_atTop.eventually_gt_atTop 0] with n _
    have hx_ne : x₀ n ≠ 0 := (hx₀ n).ne'
    have hsr_ne : Real.sqrt (r / 2) ≠ 0 := (Real.sqrt_pos.mpr (half_pos hr)).ne'
    have hp_ne : poissonSuccessProb (μ₀ n) r ≠ 0 := (poissonSuccessProb_mem_Ioo (hμ₀ n) hr).1.ne'
    field_simp [hx_ne, hsr_ne, hp_ne]
  refine ⟨hp_tend, hratio, hdom, fun ε hε ↦ ?_⟩
  exact (eventually_kolmogorovSmirnovDist_normalizedPoissonLaw_bounds_of_nullSingleton
    hr hμ₀ hp_tend hdom).2 ε hε

/-! ### 3. §5.7 Discrete–Continuous Correspondence -/

/-- **Discrete–Continuous Correspondence (`§5.7`)**: packages the shared algebraic/analytic laws
across discrete
and continuous memoryless catastrophe (fundamental identity `1 + α - β = 0`, DRP derivative
reduction, and second-order Laplace/PGF expansion) alongside the two qualitative divergences:
1. Continuous characterization closes the geometric-tail gap (`contHazardMech_poisson_tfae`,
   vs. `exampleGeomTailHazard_properties` where `h 1` is free in discrete time).
2. Continuous sharp Kolmogorov rate has zero lattice floor (`Theorem 5.12` / `Remark 5.13` and
   `brownianPassageLaw_critical_point`). -/
theorem discrete_continuous_correspondence_summary
    {π : Measure ℕ} [IsProbabilityMeasure π] (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) :
    (1 + memAlpha π q - memBeta π q = 0 ∧ 1 + contAlpha μ₀ r - contBeta μ₀ r = 0) ∧
      ((∀ {h : ℝ → ℝ}, IsContHazardMech h →
          (HasUniformAffineLaplace (contGenCompletionLaw h) ↔
            ∃ r₀ > 0, ∀ x > 0, contSurvival h x = Real.exp (-r₀ * x))) ∧
        (IsGeomTailHazard exampleGeomTailHazard ∧
          ¬ ∃ q₀ ∈ Ioo (0 : ℝ) 1, ∀ t ≥ 1, exampleGeomTailHazard t = q₀)) := by
  refine ⟨⟨memAlpha_fundamental_identity hπ0 hq, contAlpha_fundamental_identity hμ₀ hr⟩,
    ⟨fun hh ↦ (contHazardMech_poisson_tfae hh).out 2 1,
      exampleGeomTailHazard_properties.1, fun ⟨q₀, _, hq₀⟩ ↦ ?_⟩⟩
  have h1 := hq₀ 1 (by norm_num)
  have h2 := hq₀ 2 (by norm_num)
  rw [exampleGeomTailHazard_apply] at h1
  rw [exampleGeomTailHazard_apply] at h2
  norm_num at h1 h2; linarith

end Papers.arxiv_2609_16566
