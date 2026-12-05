module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam Anh Le, "When can a posterior
   predictive check identify the learning rate? Exact degeneracy in Gaussian models and
   implications for Generalised Bayesian Inerence", arXiv:2606.07169 (v1),
   https://arxiv.org/abs/2606.07169v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_07169.Asymptotics
public import Papers.arxiv_2606_07169.Diagnostic
public import Papers.arxiv_2606_07169.PriorSensitivity
public import Mathlib.Probability.ProductMeasure

import TauCeti.Probability.Independence.InfinitePi

/-!
# Concrete Non-Degenerate Intended-Domain Witness (`n = 8, d = 2`)

Joint consistency and non-vacuity checks across all main theorems of
`Papers.arxiv_2606_07169` on a concrete non-orthogonal rank-2 regression model with `n = 8`
observations and `d = 2` predictors, together with concrete product-Gaussian and infinite-product
i.i.d. data-generating probability spaces.

## Main declarations

- **Concrete regression instance (`n = 8, d = 2`)**:
  `Papers.arxiv_2606_07169.exampleDesign`, `Papers.arxiv_2606_07169.exampleResponse`,
  `Papers.arxiv_2606_07169.exampleXNew`, `Papers.arxiv_2606_07169.exampleBetaZero`,
  `Papers.arxiv_2606_07169.exampleGrid`,
  `Papers.arxiv_2606_07169.injective_exampleDesign_mulVec`,
  `Papers.arxiv_2606_07169.gramMatrix_exampleDesign_offDiag`,
  `Papers.arxiv_2606_07169.pos_rss_exampleDesign`,
  `Papers.arxiv_2606_07169.exampleDesign_transpose_mulVec_ne_zero`,
  `Papers.arxiv_2606_07169.effectiveGrid_exampleGrid_nonempty`.
- **Joint main-theorem instantiations**:
  `Papers.arxiv_2606_07169.example_known_variance_invariance`,
  `Papers.arxiv_2606_07169.example_unknown_variance_and_plugin`,
  `Papers.arxiv_2606_07169.example_prior_sensitivity_strictMono`,
  `Papers.arxiv_2606_07169.example_calibration_and_convex_order`,
  `Papers.arxiv_2606_07169.example_asymptotic_two_sided_iid`.

## Source correspondence

Intended-domain witness verifying joint hypothesis satisfiability across Sections 2--6 of
`main.tex` (`arXiv:2606.07169v1`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_07169

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped NNReal RealInnerProductSpace Matrix Topology

/-! ### Concrete `n = 8, d = 2` Regression Instance -/

section ConcreteRegression

/-- Concrete non-orthogonal rank-2 design matrix of shape `8 × 2`, with intercept column `1`
and cyclic covariate `(0, 1, 2, 3, 0, 1, 2, 3)`. -/
def exampleDesign : Matrix (Fin 8) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if j = 0 then 1 else ((i.1 % 4 : ℕ) : ℝ)

/-- Unfolding equation for `exampleDesign`. -/
lemma exampleDesign_def :
    exampleDesign = Matrix.of fun (i : Fin 8) (j : Fin 2) ↦
      if j = 0 then (1 : ℝ) else ((i.1 % 4 : ℕ) : ℝ) := rfl

/-- Concrete response vector not lying in the column space of `exampleDesign`. -/
def exampleResponse : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 fun i : Fin 8 ↦ if i.1 < 4 then (1 : ℝ) else (i.1 : ℝ)

/-- Unfolding equation for `exampleResponse`. -/
lemma exampleResponse_def :
    exampleResponse =
      WithLp.toLp 2 fun i : Fin 8 ↦ if i.1 < 4 then (1 : ℝ) else (i.1 : ℝ) := rfl

/-- Concrete non-zero covariate point `xNew = (1, 2)`. -/
def exampleXNew : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun j : Fin 2 ↦ if j = 0 then (1 : ℝ) else (2 : ℝ)

/-- Concrete parameter vector `β₀ = (1, -1)`. -/
def exampleBetaZero : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun j : Fin 2 ↦ if j = 0 then (1 : ℝ) else (-1 : ℝ)

/-- Concrete finite learning-rate grid `{1 / 4, 3 / 4, 1, 2}` straddling the propriety edge
`(d + 2) / n = 1 / 2`. -/
def exampleGrid : Finset ℝ :=
  {1 / 4, 3 / 4, 1, 2}

/-- Full column rank of `exampleDesign`. -/
theorem injective_exampleDesign_mulVec : Function.Injective exampleDesign.mulVec := by
  intro u v huv
  have h0 := congrFun huv 0
  have h1 := congrFun huv 1
  simp only [exampleDesign_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply]
    at h0 h1
  norm_num at h0 h1
  have hu1 : u 1 = v 1 := by linarith
  ext j
  fin_cases j
  · exact h0
  · exact hu1

/-- Non-orthogonality check: the `(0, 1)` entry of `gramMatrix exampleDesign` equals `12 ≠ 0`. -/
theorem gramMatrix_exampleDesign_offDiag :
    gramMatrix exampleDesign 0 1 = 12 := by
  rw [gramMatrix_apply, exampleDesign_def]
  simp only [Matrix.of_apply, Fin.sum_univ_eight]
  norm_num

/-- Strict positivity of `rss exampleDesign exampleResponse`. -/
theorem pos_rss_exampleDesign : 0 < rss exampleDesign exampleResponse := by
  refine lt_of_le_of_ne (rss_nonneg exampleDesign exampleResponse) ?_
  intro hzero
  have hrss : ‖exampleResponse -
      exampleDesign.toEuclideanLin (olsBetaHat exampleDesign exampleResponse)‖ ^ 2 = 0 := by
    rw [← rss_eq_norm_sq_sub_olsBetaHat, hzero.symm]
  have hsub : exampleResponse -
      exampleDesign.toEuclideanLin (olsBetaHat exampleDesign exampleResponse) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hrss)
  have heq : exampleResponse =
      exampleDesign.toEuclideanLin (olsBetaHat exampleDesign exampleResponse) :=
    sub_eq_zero.mp hsub
  have hc0 := congrArg (fun z : EuclideanSpace ℝ (Fin 8) ↦ z 0) heq
  have hc4 := congrArg (fun z : EuclideanSpace ℝ (Fin 8) ↦ z 4) heq
  simp only [exampleResponse_def, exampleDesign_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, WithLp.ofLp_toLp] at hc0 hc4
  norm_num at hc0 hc4
  linarith

/-- Non-vanishing of `Xᵀ *ᵥ y`: coordinate `0` equals `∑ i, y_i ≥ 8 > 0`. -/
theorem exampleDesign_transpose_mulVec_ne_zero :
    exampleDesignᵀ *ᵥ exampleResponse.ofLp ≠ 0 := by
  intro hzero
  have h0 := congrFun hzero 0
  simp only [exampleDesign_def, exampleResponse_def, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Matrix.of_apply, Pi.zero_apply, Fin.sum_univ_eight] at h0
  norm_num at h0

/-- Every grid point in `exampleGrid` is strictly positive. -/
theorem exampleGrid_pos : ∀ η ∈ exampleGrid, 0 < η := by
  intro η hη
  simp only [exampleGrid, Finset.mem_insert, Finset.mem_singleton] at hη
  rcases hη with rfl | rfl | rfl | rfl <;> norm_num

/-- `3 / 4` belongs to `effectiveGrid 8 2 exampleGrid` while `1 / 4` is filtered out. -/
theorem mem_effectiveGrid_exampleGrid :
    (3 / 4 : ℝ) ∈ effectiveGrid 8 2 exampleGrid ∧
      (1 : ℝ) ∈ effectiveGrid 8 2 exampleGrid ∧
      (1 / 4 : ℝ) ∉ effectiveGrid 8 2 exampleGrid := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_effectiveGrid]
    exact ⟨by simp [exampleGrid], by norm_num⟩
  · rw [mem_effectiveGrid]
    exact ⟨by simp [exampleGrid], by norm_num⟩
  · rw [mem_effectiveGrid]
    intro ⟨_, h⟩
    norm_num at h

/-- Nonemptiness of `effectiveGrid 8 2 exampleGrid`. -/
theorem effectiveGrid_exampleGrid_nonempty : (effectiveGrid 8 2 exampleGrid).Nonempty :=
  ⟨3 / 4, mem_effectiveGrid_exampleGrid.1⟩

end ConcreteRegression

/-! ### Joint Satisfiability across Known-Variance, Unknown-Variance, and Ridge Theorems -/

section JointFiniteSampleWitnesses

/-- Joint non-vacuity check for Theorem 1 (`KnownVariance`): `ppcPValueKnown` is constant across
`3 / 4` and `1` and invariant under scale-location transform `(y, σ₀) ↦ (2 • y + X β₀, 2 σ₀)`. -/
theorem example_known_variance_invariance :
    ppcPValueKnown 1 (3 / 4) exampleDesign exampleResponse =
      ppcPValueKnown 1 1 exampleDesign exampleResponse ∧
    ppcPValueKnown (|2| * 1) (3 / 4) exampleDesign
        ((2 : ℝ) • exampleResponse + exampleDesign.toEuclideanLin exampleBetaZero) =
      ppcPValueKnown 1 (3 / 4) exampleDesign exampleResponse :=
  ⟨ppcPValueKnown_const_in_eta one_pos (by norm_num) one_pos injective_exampleDesign_mulVec _,
   ppcPValueKnown_scale_location_invariant one_pos two_ne_zero (by norm_num)
     injective_exampleDesign_mulVec exampleResponse exampleBetaZero⟩

/-- Joint non-vacuity check for Theorem 2, Corollary 2, and Remark 1 (`UnknownVariance`):
the posterior mean PPC $p$-value, the effective-grid selector, the mode plug-in, and the median
plug-in all satisfy the standing hypotheses simultaneously on `(8, 2, exampleDesign,
exampleResponse)`. -/
theorem example_unknown_variance_and_plugin :
    ppcPValueUnknown (3 / 4) exampleDesign exampleResponse = ppcPValueUnknownExact 8 2 (3 / 4) ∧
    ppcSelector (effectiveGrid 8 2 exampleGrid)
        (fun η ↦ ppcPValueUnknown η exampleDesign exampleResponse) (1 / 10) =
      ppcSelector (effectiveGrid 8 2 exampleGrid) (ppcPValueUnknownExact 8 2) (1 / 10) ∧
    ppcPValueUnknownPlugin (3 / 4) exampleDesign exampleResponse
        ((3 / 4) / ((3 / 4) * (8 : ℝ) - 2 + 2)) =
      ((chiSquaredMeasure 8).prod (chiSquaredMeasure ((3 / 4) * (8 : ℝ) - 2))).real
        {p | ((3 / 4) * (8 : ℝ) - 2 + 2) / (3 / 4) <
          p.1 + (8 : ℝ) * Real.log (((3 / 4) * (8 : ℝ) - 2 + 2) / p.2)} := by
  have hX := injective_exampleDesign_mulVec
  have hrss := pos_rss_exampleDesign
  have hnd0 : (2 : ℝ) < (3 / 4) * (8 : ℝ) := by norm_num
  have hnd2 : (2 : ℝ) + 2 < (3 / 4) * (8 : ℝ) := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · exact ppcPValueUnknown_eq_exact hX (by norm_num) hnd2 hrss
  · exact ppcSelector_effectiveGrid_unknown exampleGrid (1 / 10) hX hrss
  · exact ppcPValueUnknownPlugin_mode_eq hX (by norm_num) hnd0 hrss

/-- Joint non-vacuity check for Section 4 (`PriorSensitivity`): strict monotonicity in `η` and
uniform convergence as `τ → ∞` on `[1 / 4, ∞)`. -/
theorem example_prior_sensitivity_strictMono :
    ppcPValueRidge 1 1 (3 / 4) exampleDesign exampleResponse <
      ppcPValueRidge 1 1 1 exampleDesign exampleResponse ∧
    ∀ ε > 0, ∃ τ₀ > 0, ∀ τ ≥ τ₀, ∀ η ≥ (1 / 4 : ℝ),
      |ppcPValueRidge 1 τ η exampleDesign exampleResponse -
        (1 - cdf (chiSquaredMeasure 8) (rss exampleDesign exampleResponse / 1 ^ 2))| < ε :=
  ⟨ppcPValueRidge_strictMono (by norm_num) one_pos one_pos (by norm_num) (by norm_num)
      exampleDesign exampleResponse exampleDesign_transpose_mulVec_ne_zero,
   tendsto_ppcPValueRidge_uniform_on_Ici (by norm_num) injective_exampleDesign_mulVec one_pos
      (by norm_num) exampleResponse⟩

end JointFiniteSampleWitnesses

/-! ### Concrete Probability Spaces for Calibration, Convex Order, and Asymptotics -/

section ConcreteProbabilitySpaces

/-- Concrete product probability measure on `EuclideanSpace ℝ (Fin 8) × ℝ` realizing independent
`U ~ N(0, I_8)` and `Unew ~ N(0, 1)`. -/
def exampleGaussianMeasure : Measure (EuclideanSpace ℝ (Fin 8) × ℝ) :=
  (stdGaussian (EuclideanSpace ℝ (Fin 8))).prod (gaussianReal 0 1)

private lemma isProbabilityMeasure_exampleGaussianMeasure :
    IsProbabilityMeasure exampleGaussianMeasure := by
  rw [exampleGaussianMeasure]
  infer_instance

private lemma hasLaw_exampleGaussian_fst :
    HasLaw (Prod.fst : EuclideanSpace ℝ (Fin 8) × ℝ → EuclideanSpace ℝ (Fin 8))
      (stdGaussian (EuclideanSpace ℝ (Fin 8))) exampleGaussianMeasure := by
  refine ⟨measurable_fst.aemeasurable, ?_⟩
  rw [exampleGaussianMeasure, Measure.map_fst_prod, measure_univ, one_smul]

private lemma hasLaw_exampleGaussian_snd :
    HasLaw (Prod.snd : EuclideanSpace ℝ (Fin 8) × ℝ → ℝ)
      (gaussianReal 0 1) exampleGaussianMeasure := by
  refine ⟨measurable_snd.aemeasurable, ?_⟩
  rw [exampleGaussianMeasure, Measure.map_snd_prod, measure_univ, one_smul]

private lemma indepFun_exampleGaussian_fst_snd :
    IndepFun (Prod.fst : EuclideanSpace ℝ (Fin 8) × ℝ → EuclideanSpace ℝ (Fin 8))
      Prod.snd exampleGaussianMeasure := by
  let _ := isProbabilityMeasure_exampleGaussianMeasure
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable,
    hasLaw_exampleGaussian_fst.map_eq, hasLaw_exampleGaussian_snd.map_eq]
  change exampleGaussianMeasure.map id = exampleGaussianMeasure
  exact Measure.map_id

/-- Joint non-vacuity check for Sections 5--6 (`Calibration` & `Diagnostic`): simultaneous exact
predictive calibration at `η = 1`, strict width inflation and strict over-coverage at `η = 3 / 4`,
pre-screening diagnostic bounds, Dirac sampling law, and minimal `ConvexOrder` extremality. -/
theorem example_calibration_and_convex_order :
    let Y : EuclideanSpace ℝ (Fin 8) × ℝ → EuclideanSpace ℝ (Fin 8) :=
      fun ω ↦ exampleDesign.toEuclideanLin exampleBetaZero + ω.1
    let Ynew : EuclideanSpace ℝ (Fin 8) × ℝ → ℝ :=
      fun ω ↦ ⟪exampleXNew, exampleBetaZero⟫ + ω.2
    (predictiveLawUnknown (3 / 4) exampleDesign exampleResponse exampleXNew).real
        {z | |z - ⟪exampleXNew, olsBetaHat exampleDesign exampleResponse⟫| ≤
          predictiveHalfWidth 8 2 (3 / 4) (1 / 10) exampleDesign exampleResponse exampleXNew} =
      1 - 1 / 10 ∧
    1 < widthRatio 8 2 (3 / 4) (1 / 10) exampleDesign exampleXNew ∧
    exampleGaussianMeasure.real
        {ω | |Ynew ω - ⟪exampleXNew, olsBetaHat exampleDesign (Y ω)⟫| ≤
          predictiveHalfWidth 8 2 1 (1 / 10) exampleDesign (Y ω) exampleXNew} =
      1 - 1 / 10 ∧
    1 - 1 / 10 < exampleGaussianMeasure.real
        {ω | |Ynew ω - ⟪exampleXNew, olsBetaHat exampleDesign (Y ω)⟫| ≤
          predictiveHalfWidth 8 2 (3 / 4) (1 / 10) exampleDesign (Y ω) exampleXNew} ∧
    0 ≤ pUnknownRange 8 2 exampleGrid effectiveGrid_exampleGrid_nonempty ∧
    ConvexOrder
        (exampleGaussianMeasure.map fun ω ↦ ppcPValueUnknown (3 / 4) exampleDesign (Y ω))
        (gaussianReal (ppcPValueUnknownExact 8 2 (3 / 4)) 1) := by
  let _ := isProbabilityMeasure_exampleGaussianMeasure
  have hX := injective_exampleDesign_mulVec
  have hrss := pos_rss_exampleDesign
  have hα : (1 / 10 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hnd : (2 : ℝ) < (3 / 4) * (8 : ℝ) := by norm_num
  have hnd2 : (2 : ℝ) + 2 < (3 / 4) * (8 : ℝ) := by norm_num
  have hdn : (2 : ℕ) < 8 := by norm_num
  let m : ℝ := ppcPValueUnknownExact 8 2 (3 / 4)
  have hμ : HasFiniteFirstMoment (gaussianReal m 1) :=
    hasFiniteFirstMoment_iff.mpr ⟨inferInstance, (memLp_id_gaussianReal 1).integrable le_rfl⟩
  have hmean : ∫ x, x ∂(gaussianReal m 1) = m := integral_id_gaussianReal
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact predictiveLawUnknown_coverage hX (by norm_num) hnd hrss hα
  · exact one_lt_widthRatio exampleXNew hnd (by norm_num) hdn hX hα
  · simpa only [one_smul, one_mul] using
      predictiveCoverage_one_gaussianDGP hX hdn one_pos hα exampleBetaZero exampleXNew
        hasLaw_exampleGaussian_fst hasLaw_exampleGaussian_snd indepFun_exampleGaussian_fst_snd
  · simpa only [one_smul, one_mul] using
      predictiveCoverage_gt_of_lt_one_gaussianDGP hX hdn hnd (by norm_num) one_pos hα
        exampleBetaZero exampleXNew hasLaw_exampleGaussian_fst hasLaw_exampleGaussian_snd
        indepFun_exampleGaussian_fst_snd
  · exact pUnknownRange_nonneg 8 2 exampleGrid effectiveGrid_exampleGrid_nonempty
  · have hae : ∀ᵐ ω ∂exampleGaussianMeasure,
        0 < rss exampleDesign (exampleDesign.toEuclideanLin exampleBetaZero + (1 : ℝ) • ω.1) :=
      ae_pos_rss_gaussianDGP hX hdn one_pos exampleBetaZero hasLaw_exampleGaussian_fst
    simpa only [one_smul] using
      convexOrder_dirac_ppcPValueUnknown hae hX (by norm_num) hnd2 hμ hmean

/-- Sequence of rank-2 design matrices `exampleDesignSeq n` of size `n × 2` with full column rank
for every `n ≥ 2`. -/
def exampleDesignSeq (n : ℕ) : Matrix (Fin n) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if j = 0 then 1 else if i.1 = 1 then 1 else 0

/-- Eventual full column rank (`n ≥ 2`) of `exampleDesignSeq n`. -/
theorem eventually_injective_exampleDesignSeq :
    ∀ᶠ n : ℕ in atTop, Function.Injective (exampleDesignSeq n).mulVec := by
  filter_upwards [eventually_ge_atTop 2] with n hn u v huv
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h0 := congrFun huv i0
  have h1 := congrFun huv i1
  simp only [exampleDesignSeq, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    i0, i1] at h0 h1
  norm_num at h0 h1
  have hu1 : u 1 = v 1 := by linarith
  ext j
  fin_cases j
  · exact h0
  · exact hu1

/-- Concrete infinite-product probability measure on `ℕ → ℝ` realizing i.i.d. centered Gaussian
errors with variance `(v : ℝ)`. -/
def exampleIIDMeasure (v : NNReal) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 v)

private lemma isProbabilityMeasure_exampleIIDMeasure (v : NNReal) :
    IsProbabilityMeasure (exampleIIDMeasure v) := by
  rw [exampleIIDMeasure]
  infer_instance

/-- Joint non-vacuity check for Corollary 1 (`Asymptotics`): concrete i.i.d. error sequence
achieving both over-dispersed (`v = 2`, `r = 2 > 1`) total rejection and under-dispersed
(`v = 1 / 2`, `r = 1 / 2 < 1`) grid-floor collapse. -/
theorem example_asymptotic_two_sided_iid :
    let β₀ : (n : ℕ) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ exampleBetaZero
    let Y : (n : ℕ) → (ℕ → ℝ) → EuclideanSpace ℝ (Fin n) :=
      fun n ω ↦ (exampleDesignSeq n).toEuclideanLin (β₀ n) + WithLp.toLp 2 fun i : Fin n ↦ ω i.1
    Tendsto (fun n ↦ (exampleIIDMeasure 2).real
        {ω | ppcSelector exampleGrid
          (ppcPValueKnown 1 · (exampleDesignSeq n) (Y n ω)) (1 / 10) = ⊤})
      atTop (𝓝 1) ∧
    Tendsto (fun n ↦ (exampleIIDMeasure (1 / 2)).real
        {ω | ppcSelector exampleGrid
          (ppcPValueKnown 1 · (exampleDesignSeq n) (Y n ω)) (1 / 10) =
            ↑(exampleGrid.min' ⟨1 / 4, by simp [exampleGrid]⟩)})
      atTop (𝓝 1) := by
  have hα : (1 / 10 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hne : exampleGrid.Nonempty := ⟨1 / 4, by simp [exampleGrid]⟩
  have hiid (v : NNReal) :
      Pairwise (fun i j ↦ IndepFun (fun ω : ℕ → ℝ ↦ ω i) (fun ω ↦ ω j) (exampleIIDMeasure v)) ∧
      (∀ i : ℕ, IdentDistrib (fun ω : ℕ → ℝ ↦ ω i) (fun ω ↦ ω 0)
        (exampleIIDMeasure v) (exampleIIDMeasure v)) ∧
      MemLp (fun ω : ℕ → ℝ ↦ ω 0) 2 (exampleIIDMeasure v) ∧
      (∫ ω : ℕ → ℝ, ω 0 ∂(exampleIIDMeasure v) = 0) ∧
      variance (fun ω : ℕ → ℝ ↦ ω 0) (exampleIIDMeasure v) = (v : ℝ) := by
    let _ := isProbabilityMeasure_exampleIIDMeasure v
    have hpi : iIndepFun (fun i (ω : ℕ → ℝ) ↦ ω i) (exampleIIDMeasure v) :=
      iIndepFun_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 v)
    have hmap : ∀ i : ℕ, (exampleIIDMeasure v).map (fun ω ↦ ω i) = gaussianReal 0 v := fun i ↦ by
      rw [exampleIIDMeasure, Measure.infinitePi_map_eval]
    have hlaw : HasLaw (fun ω : ℕ → ℝ ↦ ω 0) (gaussianReal 0 v) (exampleIIDMeasure v) :=
      ⟨(measurable_pi_apply 0).aemeasurable, hmap 0⟩
    refine ⟨fun i j hij ↦ hpi.indepFun hij, fun i ↦ ?_, ?_, ?_, ?_⟩
    · exact ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable,
        by rw [hmap i, hmap 0]⟩
    · exact hlaw.memLp (memLp_id_gaussianReal 2)
    · rw [hlaw.integral_eq, integral_id_gaussianReal]
    · rw [hlaw.variance_eq, variance_id_gaussianReal]
  obtain ⟨hInd₂, hId₂, hLp₂, hMean₂, hVar₂⟩ := hiid 2
  obtain ⟨hInd₁, hId₁, hLp₁, hMean₁, hVar₁⟩ := hiid (1 / 2)
  let _ := isProbabilityMeasure_exampleIIDMeasure 2
  let _ := isProbabilityMeasure_exampleIIDMeasure (1 / 2)
  refine ⟨?_, ?_⟩
  · exact tendsto_probReal_ppcSelector_eq_top_of_pairwise_iid hInd₂ hId₂ hLp₂ hMean₂ one_pos
      (by norm_num : (1 : ℝ) < 2) (by norm_num [hVar₂]) eventually_injective_exampleDesignSeq
      (fun _ ↦ exampleBetaZero) (fun _ _ ↦ rfl) exampleGrid_pos hα
  · exact tendsto_probReal_ppcSelector_eq_min'_of_pairwise_iid hInd₁ hId₁ hLp₁ hMean₁ one_pos
      (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num [hVar₁]) eventually_injective_exampleDesignSeq
      (fun _ ↦ exampleBetaZero) (fun _ _ ↦ rfl) hne exampleGrid_pos hα

end ConcreteProbabilitySpaces

end Papers.arxiv_2606_07169

end
