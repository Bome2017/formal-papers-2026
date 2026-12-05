module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianan Yang, Yiran Wang, Shuai Li, Fujun
   Cao, Xuefei Yan, Junmin Liu, "From Simple to Complex: Curriculum-Guided Physics-Informed
   Neural Networks via Gaussian Mixture Models", arXiv:2605.19263 (v1),
   https://arxiv.org/abs/2605.19263. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.PseudoDimRademacher
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2605_19263.Defs

import PaperLib.Probability.EmpiricalProcess.RidgeRademacher.Basic

/-!
# CGMPINN Generalization Bounds, Bias Decomposition, and Pseudo-Dimension Estimates

Formalization of the frozen-weight generalization bounds, unweighted risk bias decomposition,
pseudo-dimension specialization, and terminal bias witness for CGMPINN under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_19263.squaredResidualClass_hasCountablePointwiseDense`,
  `Papers.arxiv_2605_19263.populationRademacherComplexity_weightedSquaredResidualClass_le`:
  pointwise separability and weighted Rademacher contraction for squared PDE residuals.
- `Papers.arxiv_2605_19263.weighted_generalization_bound`:
  Theorem A.18 (`thm:weighted_generalization`, `eq:app_weighted_generalization`), uniform
  high-probability PAC Rademacher bound for the frozen weighted PDE risk.
- `Papers.arxiv_2605_19263.abs_populationUnweightedRisk_sub_weighted_le`,
  `Papers.arxiv_2605_19263.integral_abs_sub_one_eq_eLpNorm`,
  `Papers.arxiv_2605_19263.unweighted_generalization_bound`:
  Corollary A.19 (`cor:unweighted_generalization`, `eq:app_bias_bound`,
  `eq:app_unweighted_generalization`), $L^1(\rho)$ weighting-bias bound and unweighted risk
  generalization inequality.
- `Papers.arxiv_2605_19263.main_generalization_bounds`:
  Theorem 2.5 (`thm:main_generalization`, `eq:main_weighted_generalization`,
  `eq:main_unweighted_generalization`) on `spaceTimeDomain Ω T` and `EuclideanSpace ℝ (Fin p)`.
- `Papers.arxiv_2605_19263.pdim_generalization_bound_nine`,
  `Papers.arxiv_2605_19263.pdim_generalization_bound`,
  `Papers.arxiv_2605_19263.pdim_generalization_bound_zero`:
  Corollary A.20 (`cor:pdim_bound`, `eq:app_pdim_bound`) for finite pseudo-dimension ($d_F \ge 1$
  with explicit constant $C_{\mathrm{R}} = 9$ and degenerate subsingleton case $d_F = 0$).
- `Papers.arxiv_2605_19263.exists_nonzero_terminal_bias`,
  `Papers.arxiv_2605_19263.exists_cgmpinn_generalization_witness`:
  Remark A.22 (`rem:bias_term`) nonvanishing terminal bias at $\tau = 1$ and joint
  intended-domain non-vacuity witness on `spaceTimeDomain`.

## Source correspondence

Formalizes Section 2.6 (`thm:main_generalization`) and Appendix A.3 (`app:generalization`:
`thm:weighted_generalization`, `cor:unweighted_generalization`, `cor:pdim_bound`, `rem:bias_term`)
of `main.tex` (`arXiv:2605.19263v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2605_19263

/-! ### 1. Pointwise Separability and Weighted Rademacher Contraction -/

section ContractionHelpers

private lemma squaredResidualClass_measurable {α Θ : Type*} [MeasurableSpace α]
    {rPDE : α → Θ → ℝ} {S : Set Θ} (hmeas_r : ∀ θ ∈ S, Measurable fun z ↦ rPDE z θ) :
    ∀ f ∈ squaredResidualClass rPDE S, Measurable f := by
  rintro _ ⟨θ, hθ, rfl⟩
  exact (hmeas_r θ hθ).pow_const 2

private lemma squaredResidualClass_mem_Icc {α Θ : Type*} {rPDE : α → Θ → ℝ} {S : Set Θ} {M : ℝ}
    (hr_bdd : IsBoundedResidualClass rPDE S M) :
    ∀ f ∈ squaredResidualClass rPDE S, ∀ z : α, f z ∈ Icc 0 (M ^ 2) := by
  rintro _ ⟨θ, hθ, rfl⟩ z
  exact hr_bdd.sq_mem_Icc hθ z

private lemma squaredResidualClass_abs_le {α Θ : Type*} {rPDE : α → Θ → ℝ} {S : Set Θ} {M : ℝ}
    (hr_bdd : IsBoundedResidualClass rPDE S M) :
    ∀ f ∈ squaredResidualClass rPDE S, ∀ z : α, |f z| ≤ M ^ 2 := fun f hf z ↦ by
  have hz := squaredResidualClass_mem_Icc hr_bdd f hf z
  exact (abs_of_nonneg hz.1).trans_le hz.2

private lemma weightedSquaredResidualClass_measurable {α Θ : Type*} [MeasurableSpace α]
    {w : α → ℝ} {rPDE : α → Θ → ℝ} {S : Set Θ}
    (hmeas_r : ∀ θ ∈ S, Measurable fun z ↦ rPDE z θ) (hw_meas : Measurable w) :
    ∀ g ∈ weightedSquaredResidualClass w rPDE S, Measurable g := by
  intro g hg
  obtain ⟨θ, hθ, rfl⟩ := mem_weightedSquaredResidualClass_iff.mp hg
  exact hw_meas.mul ((hmeas_r θ hθ).pow_const 2)

private lemma weightedSquaredResidualClass_mem_Icc {α Θ : Type*} {w : α → ℝ} {W : ℝ}
    {rPDE : α → Θ → ℝ} {S : Set Θ} {M : ℝ}
    (hr_bdd : IsBoundedResidualClass rPDE S M) (hw_bdd : IsBoundedWeightFunction w W) :
    ∀ g ∈ weightedSquaredResidualClass w rPDE S, ∀ z : α, 0 ≤ g z ∧ g z ≤ M ^ 2 * W := by
  intro g hg z
  obtain ⟨θ, hθ, rfl⟩ := mem_weightedSquaredResidualClass_iff.mp hg
  have hr := hr_bdd.sq_mem_Icc hθ z
  have hw := (isBoundedWeightFunction_iff.mp hw_bdd).2 z
  refine ⟨mul_nonneg hw.1 hr.1, ?_⟩
  calc w z * rPDE z θ ^ 2 ≤ W * M ^ 2 :=
      mul_le_mul hw.2 hr.2 hr.1 (by linarith [(isBoundedWeightFunction_iff.mp hw_bdd).1])
    _ = M ^ 2 * W := mul_comm _ _

/-- Pointwise continuity in `θ` over a first- and second-countable parameter space implies
`HasCountablePointwiseDense` for `squaredResidualClass rPDE S`. -/
theorem squaredResidualClass_hasCountablePointwiseDense {α Θ : Type*} [TopologicalSpace Θ]
    [FirstCountableTopology Θ] [SecondCountableTopology Θ] (rPDE : α → Θ → ℝ) (S : Set Θ)
    (hcont : ∀ z, Continuous fun θ ↦ rPDE z θ) :
    HasCountablePointwiseDense (squaredResidualClass rPDE S) := by
  rw [squaredResidualClass_def]
  exact hasCountablePointwiseDense_image_of_continuous S (fun θ z ↦ rPDE z θ ^ 2) fun z ↦
    (hcont z).pow 2

/-- Weighted Rademacher contraction for `weightedSquaredResidualClass`. -/
theorem populationRademacherComplexity_weightedSquaredResidualClass_le {α Θ : Type*}
    [MeasurableSpace α] (ρ : Measure α) [IsProbabilityMeasure ρ] (NΩ : ℕ)
    {rPDE : α → Θ → ℝ} {S : Set Θ} {M : ℝ} (hr_bdd : IsBoundedResidualClass rPDE S M)
    {w : α → ℝ} {W : ℝ} (hw_bdd : IsBoundedWeightFunction w W)
    (hsep : HasCountablePointwiseDense (squaredResidualClass rPDE S))
    (hmeas_r : ∀ θ ∈ S, Measurable fun z ↦ rPDE z θ) (hw_meas : Measurable w) :
    populationRademacherComplexity (Fin NΩ) ρ (weightedSquaredResidualClass w rPDE S) ≤
      W * populationRademacherComplexity (Fin NΩ) ρ (squaredResidualClass rPDE S) := by
  rw [weightedSquaredResidualClass_def]
  have hW0 : 0 ≤ W := by linarith [(isBoundedWeightFunction_iff.mp hw_bdd).1]
  have hw_abs : ∀ z, |w z| ≤ W := fun z ↦ by
    have hz := (isBoundedWeightFunction_iff.mp hw_bdd).2 z
    exact (abs_of_nonneg hz.1).trans_le hz.2
  exact PaperLib.ProbabilityTheory.populationRademacherComplexity_mul_le ρ (Fin NΩ)
    (Ω := Set.univ) (Filter.Eventually.of_forall fun _ ↦ mem_univ _) hsep
    (squaredResidualClass_measurable hmeas_r)
    (fun f hf z _ ↦ squaredResidualClass_abs_le hr_bdd f hf z)
    hw_meas hW0 fun z _ ↦ hw_abs z

end ContractionHelpers

/-! ### 2. Frozen-Weight Generalization Bound -/

section WeightedGeneralization

/-- Uniform high-probability PAC Rademacher bound for the frozen weighted PDE risk: with
probability at least `1 - δ` over `NΩ` i.i.d. draws from `ρ`, every `θ ∈ S` satisfies the
weighted generalization bound with complexity `2 * W * ℜ(ℱ)`. -/
theorem weighted_generalization_bound {α Θ : Type*} [MeasurableSpace α] (ρ : Measure α)
    [IsProbabilityMeasure ρ] {NΩ : ℕ} (hNΩ : 0 < NΩ) {rPDE : α → Θ → ℝ} {S : Set Θ} {M : ℝ}
    (hr_bdd : IsBoundedResidualClass rPDE S M) {w : α → ℝ} {W : ℝ}
    (hw_bdd : IsBoundedWeightFunction w W)
    (hsep : HasCountablePointwiseDense (squaredResidualClass rPDE S))
    (hmeas_r : ∀ θ ∈ S, Measurable fun z ↦ rPDE z θ) (hw_meas : Measurable w)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin NΩ ↦ ρ).real
      {z : Fin NΩ → α | ∀ θ ∈ S,
        populationWeightedRisk ρ w rPDE θ ≤
          weightedEmpiricalLoss (fun i ↦ w (z i)) (fun i ↦ rPDE (z i) θ) +
            2 * W * populationRademacherComplexity (Fin NΩ) ρ (squaredResidualClass rPDE S) +
            3 * (M ^ 2) * W * √(Real.log (2 / δ) / (2 * (NΩ : ℝ)))} := by
  have : Nonempty (Fin NΩ) := Fin.pos_iff_nonempty.mp hNΩ
  let wℱ : Set (α → ℝ) := weightedSquaredResidualClass w rPDE S
  have hsep_w : HasCountablePointwiseDense wℱ := by
    dsimp [wℱ]; rw [weightedSquaredResidualClass_def]; exact hsep.mul_left w
  have hmeas_w : ∀ g ∈ wℱ, Measurable g := weightedSquaredResidualClass_measurable hmeas_r hw_meas
  have hbdd_w : ∀ g ∈ wℱ, ∀ a : α, 0 ≤ g a ∧ g a ≤ M ^ 2 * W :=
    weightedSquaredResidualClass_mem_Icc hr_bdd hw_bdd
  have hB : 0 ≤ M ^ 2 * W :=
    mul_nonneg (sq_nonneg M) (by linarith [(isBoundedWeightFunction_iff.mp hw_bdd).1])
  have hpac := measureReal_empiricalSupExcess_neg_le_three_mul_rad_add_ge ρ hNΩ hsep_w hmeas_w
    hB hbdd_w hδ hδ1
  have hcontr := populationRademacherComplexity_weightedSquaredResidualClass_le ρ NΩ hr_bdd hw_bdd
    hsep hmeas_r hw_meas
  have hint_neg : ∀ f ∈ (-·) '' wℱ, Integrable f ρ := by
    rintro _ ⟨g, hg, rfl⟩
    refine Integrable.of_bound (hmeas_w g hg).neg.aestronglyMeasurable (M ^ 2 * W)
      (ae_of_all ρ fun a ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, Pi.neg_apply, abs_neg, abs_of_nonneg (hbdd_w g hg a).1]
    exact (hbdd_w g hg a).2
  have hosc_neg : ∀ f ∈ (-·) '' wℱ, ∀ a b : α, |f a - f b| ≤ M ^ 2 * W := by
    rintro _ ⟨g, hg, rfl⟩ a b
    change |-g a - -g b| ≤ M ^ 2 * W
    rw [neg_sub_neg]
    exact abs_le.mpr ⟨by linarith [(hbdd_w g hg b).1, (hbdd_w g hg a).2],
      by linarith [(hbdd_w g hg b).2, (hbdd_w g hg a).1]⟩
  refine hpac.trans (measureReal_mono fun z hz θ hθ ↦ ?_)
  have hz' : empiricalSupExcess ρ ((-·) '' wℱ) z ≤
      2 * populationRademacherComplexity (Fin NΩ) ρ wℱ +
        3 * (M ^ 2 * W) * √(Real.log (2 / δ) / (2 * (NΩ : ℝ))) := by
    simpa only [Set.mem_ofPred_eq] using hz
  let g : α → ℝ := fun a ↦ w a * rPDE a θ ^ 2
  have hg_mem : g ∈ wℱ := mem_weightedSquaredResidualClass_iff.mpr ⟨θ, hθ, rfl⟩
  have hle_sup := le_empiricalSupExcess (bddAbove_empiricalSupExcess_of_osc ρ hint_neg hosc_neg z)
    (mem_image_of_mem (-·) hg_mem)
  have hlhs_eq : empiricalExpectation z (-g) - ∫ a, (-g) a ∂ρ =
      populationWeightedRisk ρ w rPDE θ -
        weightedEmpiricalLoss (fun i ↦ w (z i)) (fun i ↦ rPDE (z i) θ) := by
    rw [show (-g : α → ℝ) = fun a ↦ -g a from rfl, empiricalExpectation_neg, integral_neg,
      ← populationWeightedRisk_def,
      weightedEmpiricalLoss_eq_empiricalExpectation z w (fun a ↦ rPDE a θ)]
    dsimp [g]; ring
  have hrad_mul : 2 * populationRademacherComplexity (Fin NΩ) ρ wℱ ≤
      2 * W * populationRademacherComplexity (Fin NΩ) ρ (squaredResidualClass rPDE S) := by
    calc 2 * populationRademacherComplexity (Fin NΩ) ρ wℱ
        ≤ 2 * (W * populationRademacherComplexity (Fin NΩ) ρ (squaredResidualClass rPDE S)) :=
            mul_le_mul_of_nonneg_left hcontr zero_le_two
      _ = 2 * W * populationRademacherComplexity (Fin NΩ) ρ (squaredResidualClass rPDE S) := by ring
  linarith [hlhs_eq ▸ hle_sup]

end WeightedGeneralization

/-! ### 3. Bias Decomposition and Unweighted Risk Generalization -/

section UnweightedGeneralization

/-- Weighting bias bound: the difference between unweighted and weighted population PDE risks is
controlled by `M ^ 2 * ∫ z, |w z - 1| ∂ρ`. -/
theorem abs_populationUnweightedRisk_sub_weighted_le {α Θ : Type*} [MeasurableSpace α]
    (ρ : Measure α) [IsFiniteMeasure ρ] {rPDE : α → Θ → ℝ} {S : Set Θ} {M : ℝ}
    (hr_bdd : IsBoundedResidualClass rPDE S M) {w : α → ℝ} {W : ℝ}
    (hw_bdd : IsBoundedWeightFunction w W) (hmeas_r : ∀ θ ∈ S, Measurable fun z ↦ rPDE z θ)
    (hw_meas : Measurable w) {θ : Θ} (hθ : θ ∈ S) :
    |populationUnweightedRisk ρ rPDE θ - populationWeightedRisk ρ w rPDE θ| ≤
      (M ^ 2) * ∫ z, |w z - 1| ∂ρ := by
  have hW0 : 0 ≤ W := by linarith [(isBoundedWeightFunction_iff.mp hw_bdd).1]
  have hint_unw : Integrable (fun z ↦ rPDE z θ ^ 2) ρ := by
    refine Integrable.of_bound ((hmeas_r θ hθ).pow_const 2).aestronglyMeasurable (M ^ 2)
      (ae_of_all ρ fun z ↦ ?_)
    have hz := hr_bdd.sq_mem_Icc hθ z
    rw [Real.norm_eq_abs, abs_of_nonneg hz.1]
    exact hz.2
  have hint_w : Integrable (fun z ↦ w z * rPDE z θ ^ 2) ρ := by
    refine Integrable.of_bound (hw_meas.mul ((hmeas_r θ hθ).pow_const 2)).aestronglyMeasurable
      (W * M ^ 2) (ae_of_all ρ fun z ↦ ?_)
    have hr := hr_bdd.sq_mem_Icc hθ z
    have hw := (isBoundedWeightFunction_iff.mp hw_bdd).2 z
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw.1 hr.1)]
    exact mul_le_mul hw.2 hr.2 hr.1 hW0
  have hint_abs_w : Integrable (fun z ↦ |w z - 1|) ρ := by
    refine Integrable.of_bound
      (continuous_abs.measurable.comp (hw_meas.sub measurable_const)).aestronglyMeasurable W
      (ae_of_all ρ fun z ↦ ?_)
    have hw := (isBoundedWeightFunction_iff.mp hw_bdd).2 z
    rw [Real.norm_eq_abs, abs_abs]
    exact abs_le.mpr
      ⟨by linarith [(isBoundedWeightFunction_iff.mp hw_bdd).1, hw.1], by linarith [hw.2]⟩
  have hint_prod_abs : Integrable (fun z ↦ |(1 - w z) * rPDE z θ ^ 2|) ρ := by
    refine Integrable.of_bound
      (continuous_abs.measurable.comp
        ((measurable_const.sub hw_meas).mul ((hmeas_r θ hθ).pow_const 2))).aestronglyMeasurable
      (W * M ^ 2) (ae_of_all ρ fun z ↦ ?_)
    have hr := hr_bdd.sq_mem_Icc hθ z
    have hw := (isBoundedWeightFunction_iff.mp hw_bdd).2 z
    have h1w : |1 - w z| ≤ W := abs_le.mpr
      ⟨by linarith [hw.2], by linarith [(isBoundedWeightFunction_iff.mp hw_bdd).1, hw.1]⟩
    rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg hr.1]
    exact mul_le_mul h1w hr.2 hr.1 hW0
  rw [populationUnweightedRisk_def, populationWeightedRisk_def, ← integral_sub hint_unw hint_w]
  have heq : (fun z ↦ rPDE z θ ^ 2 - w z * rPDE z θ ^ 2) = fun z ↦ (1 - w z) * rPDE z θ ^ 2 := by
    ext z; ring
  rw [heq]
  have hnorm := norm_integral_le_integral_norm (μ := ρ) (fun z ↦ (1 - w z) * rPDE z θ ^ 2)
  have hmono : ∫ z, |(1 - w z) * rPDE z θ ^ 2| ∂ρ ≤ ∫ z, (M ^ 2) * |w z - 1| ∂ρ := by
    refine integral_mono hint_prod_abs (hint_abs_w.const_mul (M ^ 2)) ?_
    intro z; dsimp only; rw [abs_mul, abs_sub_comm 1 (w z), mul_comm]
    have hr_sq : |rPDE z θ ^ 2| ≤ M ^ 2 := by
      rw [abs_of_nonneg (sq_nonneg (rPDE z θ))]; exact (hr_bdd.sq_mem_Icc hθ z).2
    exact mul_le_mul_of_nonneg_right hr_sq (abs_nonneg _)
  calc |∫ z, (1 - w z) * rPDE z θ ^ 2 ∂ρ|
      ≤ ∫ z, |(1 - w z) * rPDE z θ ^ 2| ∂ρ := by simpa only [Real.norm_eq_abs] using hnorm
    _ ≤ ∫ z, (M ^ 2) * |w z - 1| ∂ρ := hmono
    _ = (M ^ 2) * ∫ z, |w z - 1| ∂ρ := integral_const_mul _ _

/-- Equivalence between the integral bias `∫ z, |w z - 1| ∂ρ` and the canonical $L^1(\rho)$
seminorm `(eLpNorm (fun z ↦ w z - 1) 1 ρ).toReal`. -/
theorem integral_abs_sub_one_eq_eLpNorm {α : Type*} [MeasurableSpace α] (ρ : Measure α)
    {w : α → ℝ} (hw_meas : Measurable w) :
    ∫ z, |w z - 1| ∂ρ = (eLpNorm (fun z ↦ w z - 1) 1 ρ).toReal := by
  have hmeas : AEStronglyMeasurable (fun z ↦ w z - 1) ρ :=
    (hw_meas.sub measurable_const).aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm hmeas,
    integral_eq_lintegral_of_nonneg_ae (f := fun z ↦ |w z - 1|)
      (ae_of_all ρ fun _ ↦ abs_nonneg _)
      (continuous_abs.measurable.comp (hw_meas.sub measurable_const)).aestronglyMeasurable]
  congr 2
  ext z
  exact (Real.eNorm_eq_ofReal_abs _).symm

/-- Frozen-rule generalization bound for the unweighted population PDE risk: with probability at
least `1 - δ`, the unweighted population PDE risk is uniformly bounded by the weighted empirical
loss plus complexity, concentration, and $L^1(\rho)$ bias terms. -/
theorem unweighted_generalization_bound {α Θ : Type*} [MeasurableSpace α] (ρ : Measure α)
    [IsProbabilityMeasure ρ] {NΩ : ℕ} (hNΩ : 0 < NΩ) {rPDE : α → Θ → ℝ} {S : Set Θ} {M : ℝ}
    (hr_bdd : IsBoundedResidualClass rPDE S M) {w : α → ℝ} {W : ℝ}
    (hw_bdd : IsBoundedWeightFunction w W)
    (hsep : HasCountablePointwiseDense (squaredResidualClass rPDE S))
    (hmeas_r : ∀ θ ∈ S, Measurable fun z ↦ rPDE z θ) (hw_meas : Measurable w)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin NΩ ↦ ρ).real
      {z : Fin NΩ → α | ∀ θ ∈ S,
        populationUnweightedRisk ρ rPDE θ ≤
          weightedEmpiricalLoss (fun i ↦ w (z i)) (fun i ↦ rPDE (z i) θ) +
            2 * W * populationRademacherComplexity (Fin NΩ) ρ (squaredResidualClass rPDE S) +
            3 * (M ^ 2) * W * √(Real.log (2 / δ) / (2 * (NΩ : ℝ))) +
            (M ^ 2) * ∫ a, |w a - 1| ∂ρ} := by
  refine (weighted_generalization_bound ρ hNΩ hr_bdd hw_bdd hsep hmeas_r hw_meas hδ hδ1).trans
    (measureReal_mono fun z hz θ hθ ↦ ?_)
  have hwt := hz θ hθ
  have hbias := (abs_sub_le_iff.mp
    (abs_populationUnweightedRisk_sub_weighted_le ρ hr_bdd hw_bdd hmeas_r hw_meas hθ)).1
  linarith

end UnweightedGeneralization

/-! ### 4. Main Space-Time Generalization Theorem -/

section MainGeneralization

/-- Joint weighted and unweighted space-time generalization bounds: on `spaceTimeDomain Ω T` and
parameter space `EuclideanSpace ℝ (Fin p)`, when `θ ↦ rPDE z θ` is continuous at every `z`, both
bounds hold simultaneously for all `θ ∈ S` on the same `1 - δ` event. -/
theorem main_generalization_bounds {d p NΩ : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    [MeasurableSpace (spaceTimeDomain Ω T)] (ρ : Measure (spaceTimeDomain Ω T))
    [IsProbabilityMeasure ρ] (hNΩ : 0 < NΩ)
    {rPDE : spaceTimeDomain Ω T → EuclideanSpace ℝ (Fin p) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin p))} {M : ℝ} (hr_bdd : IsBoundedResidualClass rPDE S M)
    {w : spaceTimeDomain Ω T → ℝ} {W : ℝ} (hw_bdd : IsBoundedWeightFunction w W)
    (hcont_r : ∀ z : spaceTimeDomain Ω T, Continuous fun θ ↦ rPDE z θ)
    (hmeas_r : ∀ θ ∈ S, Measurable fun z ↦ rPDE z θ) (hw_meas : Measurable w)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin NΩ ↦ ρ).real
      {z : Fin NΩ → spaceTimeDomain Ω T | ∀ θ ∈ S,
        populationWeightedRisk ρ w rPDE θ ≤
          weightedEmpiricalLoss (fun i ↦ w (z i)) (fun i ↦ rPDE (z i) θ) +
            2 * W * populationRademacherComplexity (Fin NΩ) ρ (squaredResidualClass rPDE S) +
            3 * (M ^ 2) * W * √(Real.log (2 / δ) / (2 * (NΩ : ℝ))) ∧
        populationUnweightedRisk ρ rPDE θ ≤
          weightedEmpiricalLoss (fun i ↦ w (z i)) (fun i ↦ rPDE (z i) θ) +
            2 * W * populationRademacherComplexity (Fin NΩ) ρ (squaredResidualClass rPDE S) +
            3 * (M ^ 2) * W * √(Real.log (2 / δ) / (2 * (NΩ : ℝ))) +
            (M ^ 2) * ∫ a, |w a - 1| ∂ρ} := by
  have hsep : HasCountablePointwiseDense (squaredResidualClass rPDE S) :=
    squaredResidualClass_hasCountablePointwiseDense rPDE S hcont_r
  refine (weighted_generalization_bound ρ hNΩ hr_bdd hw_bdd hsep hmeas_r hw_meas hδ hδ1).trans
    (measureReal_mono fun z hz θ hθ ↦ ?_)
  have hwt := hz θ hθ
  have hbias := (abs_sub_le_iff.mp
    (abs_populationUnweightedRisk_sub_weighted_le ρ hr_bdd hw_bdd hmeas_r hw_meas hθ)).1
  exact ⟨hwt, by linarith⟩

end MainGeneralization

/-! ### 5. Pseudo-Dimension Specialization -/

section PseudoDimGeneralization

/-- Pseudo-dimension generalization bound with explicit constant `C_R = 9`: for `1 ≤ dF ≤ NΩ`
and `HasPseudoDimLe (squaredResidualClass rPDE S) dF`, the unweighted population risk is bounded
using `9 * M ^ 2 * W * √((dF * log (e * NΩ / dF) + log (1 / δ)) / NΩ)` plus the `L¹(ρ)` bias
term. -/
theorem pdim_generalization_bound_nine {α Θ : Type*} [MeasurableSpace α] (ρ : Measure α)
    [IsProbabilityMeasure ρ] {NΩ dF : ℕ} {rPDE : α → Θ → ℝ} {S : Set Θ} {M : ℝ}
    (hr_bdd : IsBoundedResidualClass rPDE S M) {w : α → ℝ} {W : ℝ}
    (hw_bdd : IsBoundedWeightFunction w W)
    (hsep : HasCountablePointwiseDense (squaredResidualClass rPDE S))
    (hmeas_r : ∀ θ ∈ S, Measurable fun z ↦ rPDE z θ) (hw_meas : Measurable w)
    (hpdim : HasPseudoDimLe (squaredResidualClass rPDE S) dF) (hd : 1 ≤ dF) (hdn : dF ≤ NΩ)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin NΩ ↦ ρ).real
      {z : Fin NΩ → α | ∀ θ ∈ S,
        populationUnweightedRisk ρ rPDE θ ≤
          weightedEmpiricalLoss (fun i ↦ w (z i)) (fun i ↦ rPDE (z i) θ) +
            9 * (M ^ 2) * W *
              √(((dF : ℝ) * Real.log (Real.exp 1 * (NΩ : ℝ) / (dF : ℝ)) +
                Real.log (1 / δ)) / (NΩ : ℝ)) +
            (M ^ 2) * ∫ a, |w a - 1| ∂ρ} := by
  have hNΩ : 0 < NΩ := lt_of_lt_of_le Nat.zero_lt_one (hd.trans hdn)
  have hNΩ_pos : (0 : ℝ) < NΩ := Nat.cast_pos.mpr hNΩ
  have hd_pos : (0 : ℝ) < dF := Nat.cast_pos.mpr hd
  have hd_ge1 : (1 : ℝ) ≤ dF := by exact_mod_cast hd
  have hW0 : 0 ≤ W := by linarith [(isBoundedWeightFunction_iff.mp hw_bdd).1]
  have hrad_le := hpdim.populationRademacherComplexity_le_log_div ρ hsep
    (squaredResidualClass_measurable hmeas_r) hd hdn (sq_nonneg M)
    (squaredResidualClass_abs_le hr_bdd)
  have hq_ge1 : 1 ≤ (NΩ : ℝ) / (dF : ℝ) := (one_le_div hd_pos).mpr (by exact_mod_cast hdn)
  have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 * (NΩ : ℝ) / (dF : ℝ)) := by
    have hexp_le : Real.exp 1 ≤ Real.exp 1 * (NΩ : ℝ) / (dF : ℝ) := by
      rw [mul_div_assoc]
      exact le_mul_of_one_le_right (Real.exp_pos 1).le hq_ge1
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp_le
  have hdlog_ge1 : 1 ≤ (dF : ℝ) * Real.log (Real.exp 1 * (NΩ : ℝ) / (dF : ℝ)) :=
    one_le_mul_of_one_le_of_one_le hd_ge1 hlog_ge1
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have h2_le_exp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    simpa [Real.log_exp] using Real.log_le_log zero_lt_two h2_le_exp
  have hlogδ_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1)
  have hlog_2δ : Real.log (2 / δ) = Real.log 2 + Real.log (1 / δ) := by
    rw [div_eq_mul_one_div, Real.log_mul two_ne_zero (one_div_pos.mpr hδ).ne']
  have hrad1 : √((dF : ℝ) * Real.log (Real.exp 1 * (NΩ : ℝ) / (dF : ℝ)) / (NΩ : ℝ)) ≤
      √(((dF : ℝ) * Real.log (Real.exp 1 * (NΩ : ℝ) / (dF : ℝ)) +
        Real.log (1 / δ)) / (NΩ : ℝ)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hNΩ_pos.le)
  have hrad2 : √(Real.log (2 / δ) / (2 * (NΩ : ℝ))) ≤
      √(((dF : ℝ) * Real.log (Real.exp 1 * (NΩ : ℝ) / (dF : ℝ)) +
        Real.log (1 / δ)) / (NΩ : ℝ)) := by
    refine Real.sqrt_le_sqrt ?_
    have hnum_le : Real.log (2 / δ) ≤
        (dF : ℝ) * Real.log (Real.exp 1 * (NΩ : ℝ) / (dF : ℝ)) + Real.log (1 / δ) := by
      linarith [hlog_2δ, hlog2_le1, hdlog_ge1]
    have hnum_nn : 0 ≤ Real.log (2 / δ) := by
      linarith [Real.log_nonneg one_le_two, hlog_2δ, hlogδ_nn]
    calc Real.log (2 / δ) / (2 * (NΩ : ℝ))
        ≤ Real.log (2 / δ) / (NΩ : ℝ) :=
          div_le_div_of_nonneg_left hnum_nn hNΩ_pos (by linarith)
      _ ≤ ((dF : ℝ) * Real.log (Real.exp 1 * (NΩ : ℝ) / (dF : ℝ)) +
            Real.log (1 / δ)) / (NΩ : ℝ) :=
          div_le_div_of_nonneg_right hnum_le hNΩ_pos.le
  refine (unweighted_generalization_bound ρ hNΩ hr_bdd hw_bdd hsep hmeas_r hw_meas hδ hδ1).trans
    (measureReal_mono fun z hz θ hθ ↦ ?_)
  have hbase := hz θ hθ
  have hterm1 : 2 * W * populationRademacherComplexity (Fin NΩ) ρ (squaredResidualClass rPDE S) ≤
      6 * (M ^ 2) * W *
        √(((dF : ℝ) * Real.log (Real.exp 1 * (NΩ : ℝ) / (dF : ℝ)) +
          Real.log (1 / δ)) / (NΩ : ℝ)) := by
    calc 2 * W * populationRademacherComplexity (Fin NΩ) ρ (squaredResidualClass rPDE S)
        ≤ 2 * W * (3 * (M ^ 2) *
            √((dF : ℝ) * Real.log (Real.exp 1 * (NΩ : ℝ) / (dF : ℝ)) / (NΩ : ℝ))) :=
          mul_le_mul_of_nonneg_left hrad_le (by linarith)
      _ = 6 * (M ^ 2) * W *
            √((dF : ℝ) * Real.log (Real.exp 1 * (NΩ : ℝ) / (dF : ℝ)) / (NΩ : ℝ)) := by ring
      _ ≤ 6 * (M ^ 2) * W *
            √(((dF : ℝ) * Real.log (Real.exp 1 * (NΩ : ℝ) / (dF : ℝ)) +
              Real.log (1 / δ)) / (NΩ : ℝ)) :=
          mul_le_mul_of_nonneg_left hrad1 (by positivity)
  have hterm2 : 3 * (M ^ 2) * W * √(Real.log (2 / δ) / (2 * (NΩ : ℝ))) ≤
      3 * (M ^ 2) * W *
        √(((dF : ℝ) * Real.log (Real.exp 1 * (NΩ : ℝ) / (dF : ℝ)) +
          Real.log (1 / δ)) / (NΩ : ℝ)) :=
    mul_le_mul_of_nonneg_left hrad2 (by positivity)
  linarith

/-- Existence of a universal constant `C_R > 0` yielding the pseudo-dimension generalization bound
for all bounded classes with `1 ≤ dF ≤ NΩ`. -/
theorem pdim_generalization_bound.{u, v} :
    ∃ C_R : ℝ, 0 < C_R ∧
      ∀ {α : Type u} {Θ : Type v} [MeasurableSpace α] (ρ : Measure α) [IsProbabilityMeasure ρ]
        {NΩ dF : ℕ} {rPDE : α → Θ → ℝ} {S : Set Θ} {M : ℝ},
        IsBoundedResidualClass rPDE S M →
        ∀ {w : α → ℝ} {W : ℝ}, IsBoundedWeightFunction w W →
        HasCountablePointwiseDense (squaredResidualClass rPDE S) →
        (∀ θ ∈ S, Measurable fun z ↦ rPDE z θ) →
        Measurable w →
        HasPseudoDimLe (squaredResidualClass rPDE S) dF →
        1 ≤ dF → dF ≤ NΩ →
        ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
        1 - δ ≤ (Measure.pi fun _ : Fin NΩ ↦ ρ).real
          {z : Fin NΩ → α | ∀ θ ∈ S,
            populationUnweightedRisk ρ rPDE θ ≤
              weightedEmpiricalLoss (fun i ↦ w (z i)) (fun i ↦ rPDE (z i) θ) +
                C_R * (M ^ 2) * W *
                  √(((dF : ℝ) * Real.log (Real.exp 1 * (NΩ : ℝ) / (dF : ℝ)) +
                    Real.log (1 / δ)) / (NΩ : ℝ)) +
                (M ^ 2) * ∫ a, |w a - 1| ∂ρ} := by
  refine ⟨9, by norm_num, ?_⟩
  intro α Θ _ ρ _ NΩ dF rPDE S M hr_bdd w W hw_bdd hsep hmeas_r hw_meas hpdim hd hdn δ hδ hδ1
  exact pdim_generalization_bound_nine ρ hr_bdd hw_bdd hsep hmeas_r hw_meas hpdim hd hdn hδ hδ1

/-- Degenerate `dF = 0` subsingleton case of the pseudo-dimension generalization bound: the
Rademacher complexity term vanishes identically by
`HasPseudoDimLe.populationRademacherComplexity_of_zero`. -/
theorem pdim_generalization_bound_zero {α Θ : Type*} [MeasurableSpace α] (ρ : Measure α)
    [IsProbabilityMeasure ρ] {NΩ : ℕ} (hNΩ : 0 < NΩ) {rPDE : α → Θ → ℝ} {S : Set Θ} {M : ℝ}
    (hr_bdd : IsBoundedResidualClass rPDE S M) {w : α → ℝ} {W : ℝ}
    (hw_bdd : IsBoundedWeightFunction w W)
    (hsep : HasCountablePointwiseDense (squaredResidualClass rPDE S))
    (hmeas_r : ∀ θ ∈ S, Measurable fun z ↦ rPDE z θ) (hw_meas : Measurable w)
    (hpdim : HasPseudoDimLe (squaredResidualClass rPDE S) 0)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin NΩ ↦ ρ).real
      {z : Fin NΩ → α | ∀ θ ∈ S,
        populationUnweightedRisk ρ rPDE θ ≤
          weightedEmpiricalLoss (fun i ↦ w (z i)) (fun i ↦ rPDE (z i) θ) +
            3 * (M ^ 2) * W * √(Real.log (2 / δ) / (2 * (NΩ : ℝ))) +
            (M ^ 2) * ∫ a, |w a - 1| ∂ρ} := by
  have hrad0 := hpdim.populationRademacherComplexity_of_zero ρ (Fin NΩ)
  simpa [hrad0] using
    unweighted_generalization_bound ρ hNΩ hr_bdd hw_bdd hsep hmeas_r hw_meas hδ hδ1

end PseudoDimGeneralization

/-! ### 6. Terminal Bias Witness and Joint Non-Vacuity Witness -/

section Witnesses

/-- Even at curriculum saturation `τ = 1`, the CGMPINN sample weights remain
difficulty-dependent and do not reduce to uniform weights `1`, producing a strictly positive `L¹`
weighting-bias term on a genuine `K = 2, NΩ = 2` GMM configuration satisfying
`IsBoundedGMMVariances`. -/
theorem exists_nonzero_terminal_bias :
    ∃ (mix : StdSimplex ℝ≥0 (Fin 2)) (μ : Fin 2 → ℝ) (var : Fin 2 → ℝ≥0),
      IsBoundedGMMVariances 1 1 var ∧
        let w := cgmSampleWeights mix μ var (![(0 : ℝ), 2]) 1 1 1
        w 0 ≠ 1 ∧ 0 < (1 / 2 : ℝ) * |w 0 - 1| + (1 / 2 : ℝ) * |w 1 - 1| := by
  let mix : StdSimplex ℝ≥0 (Fin 2) :=
    { weights := Finsupp.equivFunOnFinite.symm fun _ ↦ (1 / 2 : ℝ≥0)
      nonneg := fun _ ↦ bot_le
      total := by rw [Finsupp.sum_fintype _ _ (by simp)]; simp }
  let μ : Fin 2 → ℝ := ![0, 2]
  let var : Fin 2 → ℝ≥0 := ![1, 1]
  let r : Fin 2 → ℝ := ![0, 2]
  have hvar : IsBoundedGMMVariances 1 1 var :=
    ⟨zero_lt_one, le_rfl, fun m ↦ by fin_cases m <;> simp [var]⟩
  refine ⟨mix, μ, var, hvar, ?_⟩
  let γ := gmmResponsibility mix μ var r
  let d := componentDifficulty γ r 1
  let dTilde := normalizedDifficulty d 1
  let wComp : Fin 2 → ℝ := fun m ↦
    combinedComponentWeight (clComponentWeight 1 1 (dTilde m))
      (effectivePrecision (precisionFactor var 1 m) 1)
  let wRaw := rawSampleWeight γ wComp
  let w := normalizedSampleWeight wRaw 1
  have hmix : ∀ m : Fin 2, (mix.weights m : ℝ) = 1 / 2 := fun m ↦ by simp [mix]
  have hvar_val : ∀ m : Fin 2, var m = 1 := fun m ↦ by fin_cases m <;> rfl
  have hg_diag : gaussianPDFReal 0 1 0 = gaussianPDFReal 2 1 2 := by simp [gaussianPDFReal_def]
  have hg_off : gaussianPDFReal 0 1 2 = gaussianPDFReal 2 1 0 := by
    simp only [gaussianPDFReal_def]; congr 2; norm_num
  have hg_lt : gaussianPDFReal 2 1 0 < gaussianPDFReal 0 1 0 := by
    simp only [gaussianPDFReal_def]
    refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
    rw [Real.exp_lt_exp]; norm_num
  have hden0 : 0 < TauCeti.Probability.gaussianMixturePDFReal mix μ var (r 0) :=
    gmmDensity_pos mix μ hvar.ne_zero (r 0)
  have hden_eq : TauCeti.Probability.gaussianMixturePDFReal mix μ var (r 0) =
      TauCeti.Probability.gaussianMixturePDFReal mix μ var (r 1) := by
    rw [TauCeti.Probability.gaussianMixturePDFReal_def,
      TauCeti.Probability.gaussianMixturePDFReal_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [hmix, μ, var, r, hvar_val 0, hvar_val 1, Matrix.cons_val_zero,
      Matrix.cons_val_one, hg_diag, hg_off]
    ring
  have hγ_diag : γ 0 0 = γ 1 1 := by
    dsimp [γ]; rw [gmmResponsibility_def, gmmResponsibility_def, hden_eq]
    simp only [hmix, μ, var, r, hvar_val 0, hvar_val 1, Matrix.cons_val_zero,
      Matrix.cons_val_one, hg_diag]
  have hγ_off : γ 0 1 = γ 1 0 := by
    dsimp [γ]; rw [gmmResponsibility_def, gmmResponsibility_def, hden_eq]
    simp only [hmix, μ, var, r, hvar_val 0, hvar_val 1, Matrix.cons_val_zero,
      Matrix.cons_val_one, hg_off]
  have hγ_lt : γ 1 0 < γ 0 0 := by
    dsimp [γ]; rw [gmmResponsibility_def, gmmResponsibility_def, hden_eq]
    simp only [hmix, μ, var, r, hvar_val 0, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine div_lt_div_of_pos_right ?_ (hden_eq ▸ hden0)
    exact mul_lt_mul_of_pos_left (hg_off.symm ▸ hg_lt) (by norm_num)
  have hγ_pos : ∀ i m, 0 < γ i m := fun i m ↦ by
    dsimp [γ]; rw [gmmResponsibility_def]
    exact div_pos (mul_pos (by rw [hmix m]; norm_num)
      (gaussianPDFReal_pos _ _ _ (hvar.ne_zero m))) (gmmDensity_pos mix μ hvar.ne_zero (r i))
  have hd_lt : d 0 < d 1 := by
    dsimp [d]
    rw [componentDifficulty_def, componentDifficulty_def, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two]
    have hsum_eq : γ 0 0 + γ 1 0 + 1 = γ 0 1 + γ 1 1 + 1 := by linarith [hγ_diag, hγ_off]
    have hden_d : 0 < γ 0 1 + γ 1 1 + 1 := by linarith [hγ_pos 0 1, hγ_pos 1 1]
    rw [← hsum_eq]
    refine div_lt_div_of_pos_right ?_ (hsum_eq ▸ hden_d)
    simp only [r, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith [hγ_diag, hγ_lt]
  have hdMin : Finset.univ.inf' Finset.univ_nonempty d = d 0 :=
    le_antisymm (Finset.inf'_le d (Finset.mem_univ 0))
      ((Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun m _ ↦ by
        fin_cases m <;> [exact le_rfl; exact hd_lt.le])
  have hdMax : Finset.univ.sup' Finset.univ_nonempty d = d 1 :=
    le_antisymm ((Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun m _ ↦ by
        fin_cases m <;> [exact hd_lt.le; exact le_rfl])
      (Finset.le_sup' d (Finset.mem_univ 1))
  have hdTilde_lt : dTilde 0 < dTilde 1 := by
    dsimp [dTilde]
    rw [normalizedDifficulty_def, normalizedDifficulty_def, hdMin, hdMax, sub_self, zero_div]
    exact div_pos (sub_pos.mpr hd_lt) (by linarith [hd_lt])
  have hwComp_lt : wComp 0 < wComp 1 := by
    dsimp only [wComp]; rw [combinedComponentWeight_def, combinedComponentWeight_def,
      clComponentWeight_def, clComponentWeight_def, effectivePrecision_def, effectivePrecision_def,
      hardWeight_def, hardWeight_def]
    norm_num; exact hdTilde_lt
  have hwComp_pos : ∀ m, 0 < wComp m := fun m ↦ by
    dsimp only [wComp]; rw [combinedComponentWeight_def, clComponentWeight_def,
      effectivePrecision_def, hardWeight_def]
    norm_num; exact Real.exp_pos _
  have hwRaw_lt : wRaw 0 < wRaw 1 := by
    have hdiff : wRaw 1 - wRaw 0 = (γ 0 0 - γ 0 1) * (wComp 1 - wComp 0) := by
      dsimp [wRaw]; rw [rawSampleWeight_def, rawSampleWeight_def, Fin.sum_univ_two,
        Fin.sum_univ_two, hγ_diag, hγ_off]; ring
    linarith [mul_pos (sub_pos.mpr (hγ_off ▸ hγ_lt)) (sub_pos.mpr hwComp_lt)]
  have hwRaw_pos : ∀ i, 0 < wRaw i := fun i ↦ by
    dsimp [wRaw]; rw [rawSampleWeight_def, Fin.sum_univ_two]
    exact add_pos (mul_pos (hγ_pos i 0) (hwComp_pos 0)) (mul_pos (hγ_pos i 1) (hwComp_pos 1))
  have hden_w : 0 < wRaw 0 + wRaw 1 + 1 := by linarith [hwRaw_pos 0, hwRaw_pos 1]
  have hw_lt : w 0 < w 1 := by
    dsimp [w]; rw [normalizedSampleWeight_def, normalizedSampleWeight_def, Fin.sum_univ_two]
    exact div_lt_div_of_pos_right (by norm_num; linarith) hden_w
  have hw_sum_lt : w 0 + w 1 < 2 := by
    dsimp [w]
    rw [normalizedSampleWeight_def, normalizedSampleWeight_def, Fin.sum_univ_two, ← add_div,
      div_lt_iff₀ hden_w]
    norm_num; linarith [hwRaw_pos 0, hwRaw_pos 1]
  have hw0_lt_one : w 0 < 1 := by linarith
  change w 0 ≠ 1 ∧ 0 < (1 / 2 : ℝ) * |w 0 - 1| + (1 / 2 : ℝ) * |w 1 - 1|
  refine ⟨hw0_lt_one.ne, ?_⟩
  have h1 : 0 < |w 0 - 1| := abs_pos.mpr (sub_ne_zero.mpr hw0_lt_one.ne)
  linarith [abs_nonneg (w 1 - 1)]

/-- **Joint intended-domain non-vacuity witness**: on `spaceTimeDomain Ω 1` with `Ω = [0, 1]`,
`S = Metric.closedBall 0 1`, `rPDE z θ = θ 0 * ((z.1.1 0 + 1) / 2)`, non-uniform weight `w`, and
two-point probability measure `ρ`, all hypotheses of `main_generalization_bounds` and
`pdim_generalization_bound_nine` hold jointly, with `0 < populationRademacherComplexity`,
`0 < ∫ a, |w a - 1| ∂ρ`, and exact pseudo-dimension `1`. -/
theorem exists_cgmpinn_generalization_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Icc (0 : ℝ) 1}
    let S : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let rPDE : spaceTimeDomain Ω 1 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun z θ ↦ θ 0 * ((z.1.1 0 + 1) / 2)
    let w : spaceTimeDomain Ω 1 → ℝ := fun z ↦ if z.1.1 0 ≤ 1 / 2 then 1 / 2 else 3 / 2
    ∃ (ρ : Measure (spaceTimeDomain Ω 1)),
      IsProbabilityMeasure ρ ∧ IsBoundedResidualClass rPDE S 1 ∧ IsBoundedWeightFunction w 2 ∧
        (∀ z, Continuous fun θ ↦ rPDE z θ) ∧ (∀ θ ∈ S, Measurable fun z ↦ rPDE z θ) ∧
        Measurable w ∧ HasCountablePointwiseDense (squaredResidualClass rPDE S) ∧
        HasPseudoDimLe (squaredResidualClass rPDE S) 1 ∧
        ¬ HasPseudoDimLe (squaredResidualClass rPDE S) 0 ∧
        0 < populationRademacherComplexity (Fin 2) ρ (squaredResidualClass rPDE S) ∧
        0 < ∫ a, |w a - 1| ∂ρ ∧
        1 - (1 / 2 : ℝ) ≤ (Measure.pi fun _ : Fin 2 ↦ ρ).real
          {z : Fin 2 → spaceTimeDomain Ω 1 | ∀ θ ∈ S,
            populationWeightedRisk ρ w rPDE θ ≤
              weightedEmpiricalLoss (fun i ↦ w (z i)) (fun i ↦ rPDE (z i) θ) +
                2 * 2 * populationRademacherComplexity (Fin 2) ρ (squaredResidualClass rPDE S) +
                3 * (1 ^ 2) * 2 * √(Real.log (2 / (1 / 2 : ℝ)) / (2 * (2 : ℝ))) ∧
            populationUnweightedRisk ρ rPDE θ ≤
              weightedEmpiricalLoss (fun i ↦ w (z i)) (fun i ↦ rPDE (z i) θ) +
                2 * 2 * populationRademacherComplexity (Fin 2) ρ (squaredResidualClass rPDE S) +
                3 * (1 ^ 2) * 2 * √(Real.log (2 / (1 / 2 : ℝ)) / (2 * (2 : ℝ))) +
                (1 ^ 2) * ∫ a, |w a - 1| ∂ρ} ∧
        1 - (1 / 2 : ℝ) ≤ (Measure.pi fun _ : Fin 2 ↦ ρ).real
          {z : Fin 2 → spaceTimeDomain Ω 1 | ∀ θ ∈ S,
            populationUnweightedRisk ρ rPDE θ ≤
              weightedEmpiricalLoss (fun i ↦ w (z i)) (fun i ↦ rPDE (z i) θ) +
                9 * (1 ^ 2) * 2 *
                  √(((1 : ℝ) * Real.log (Real.exp 1 * (2 : ℝ) / (1 : ℝ)) +
                    Real.log (1 / (1 / 2 : ℝ))) / (2 : ℝ)) +
                (1 ^ 2) * ∫ a, |w a - 1| ∂ρ} := by
  dsimp only
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Icc (0 : ℝ) 1}
  let S : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let rPDE : spaceTimeDomain Ω 1 → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun z θ ↦ θ 0 * ((z.1.1 0 + 1) / 2)
  let w : spaceTimeDomain Ω 1 → ℝ := fun z ↦ if z.1.1 0 ≤ 1 / 2 then 1 / 2 else 3 / 2
  let x₀ : EuclideanSpace ℝ (Fin 1) := 0
  let x₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let z₀ : spaceTimeDomain Ω 1 := ⟨(x₀, 0), ⟨by simp [Ω, x₀], ⟨le_rfl, zero_le_one⟩⟩⟩
  let z₁ : spaceTimeDomain Ω 1 := ⟨(x₁, 1), ⟨by simp [Ω, x₁], ⟨zero_le_one, le_rfl⟩⟩⟩
  let ρ : Measure (spaceTimeDomain Ω 1) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac z₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac z₁
  have hρ_prob : IsProbabilityMeasure ρ := ⟨by
    simp only [ρ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, measure_univ, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two⟩
  have hr_bdd : IsBoundedResidualClass rPDE S 1 := by
    rw [isBoundedResidualClass_iff]
    refine ⟨zero_lt_one, fun θ hθ z ↦ ?_⟩
    have hθ0 : |θ 0| ≤ 1 := (Real.norm_eq_abs _).symm.trans_le ((PiLp.norm_apply_le θ 0).trans
      (by simpa [S, Metric.mem_closedBall, dist_zero_right] using hθ))
    have hz_mem : z.1.1 0 ∈ Icc (0 : ℝ) 1 := z.2.1
    have hcz : |(z.1.1 0 + 1) / 2| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hz_mem.1], by linarith [hz_mem.2]⟩
    dsimp [rPDE]; rw [abs_mul]
    exact (mul_le_mul hθ0 hcz (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hw_bdd : IsBoundedWeightFunction w 2 :=
    isBoundedWeightFunction_iff.mpr ⟨by norm_num, fun z ↦ by dsimp [w]; split_ifs <;> norm_num⟩
  have hcont_r : ∀ z : spaceTimeDomain Ω 1, Continuous fun θ ↦ rPDE z θ := fun z ↦
    (PiLp.continuous_apply 2 _ (0 : Fin 1)).mul continuous_const
  have hcoord_cont : Continuous fun z : spaceTimeDomain Ω 1 ↦ z.1.1 0 :=
    ((PiLp.continuous_apply 2 _ (0 : Fin 1)).comp continuous_fst).comp continuous_subtype_val
  have hmeas_r : ∀ θ ∈ S, Measurable fun z ↦ rPDE z θ := fun θ _ ↦
    measurable_const.mul ((hcoord_cont.measurable.add_const 1).div_const 2)
  have hw_meas : Measurable w :=
    Measurable.ite (hcoord_cont.measurable measurableSet_Iic) measurable_const measurable_const
  have hsep : HasCountablePointwiseDense (squaredResidualClass rPDE S) :=
    squaredResidualClass_hasCountablePointwiseDense rPDE S hcont_r
  have hpdim1 : HasPseudoDimLe (squaredResidualClass rPDE S) 1 := by
    rw [hasPseudoDimLe_iff]; intro x y hshat
    obtain ⟨_, ⟨θ₂, _, rfl⟩, h2⟩ := hshat (fun i ↦ decide (i = 0))
    obtain ⟨_, ⟨θ₃, _, rfl⟩, h3⟩ := hshat (fun i ↦ decide (i = 1))
    have hg0 : 0 < (((x 0).1.1 0 + 1) / 2) ^ 2 := sq_pos_of_pos (by linarith [(x 0).2.1.1])
    have hg1 : 0 < (((x 1).1.1 0 + 1) / 2) ^ 2 := sq_pos_of_pos (by linarith [(x 1).2.1.1])
    have h20 : y 0 < (θ₂ 0 * (((x 0).1.1 0 + 1) / 2)) ^ 2 := (h2 0).mpr rfl
    have h21 : ¬ y 1 < (θ₂ 0 * (((x 1).1.1 0 + 1) / 2)) ^ 2 := by simpa using (h2 1).not
    have h30 : ¬ y 0 < (θ₃ 0 * (((x 0).1.1 0 + 1) / 2)) ^ 2 := by simpa using (h3 0).not
    have h31 : y 1 < (θ₃ 0 * (((x 1).1.1 0 + 1) / 2)) ^ 2 := (h3 1).mpr rfl
    have hlt0 : θ₃ 0 ^ 2 * (((x 0).1.1 0 + 1) / 2) ^ 2 <
        θ₂ 0 ^ 2 * (((x 0).1.1 0 + 1) / 2) ^ 2 := by
      simpa [mul_pow] using lt_of_le_of_lt (not_lt.mp h30) h20
    have hlt1 : θ₂ 0 ^ 2 * (((x 1).1.1 0 + 1) / 2) ^ 2 <
        θ₃ 0 ^ 2 * (((x 1).1.1 0 + 1) / 2) ^ 2 := by
      simpa [mul_pow] using lt_of_le_of_lt (not_lt.mp h21) h31
    linarith [lt_of_mul_lt_mul_right hlt0 hg0.le, lt_of_mul_lt_mul_right hlt1 hg1.le]
  have hx1_mem : x₁ ∈ S := by
    simp only [S, Metric.mem_closedBall, dist_zero_right, x₁, PiLp.norm_single]; norm_num
  have hnot_pdim0 : ¬ HasPseudoDimLe (squaredResidualClass rPDE S) 0 := fun h0 ↦ by
    have hf0 : (fun z : spaceTimeDomain Ω 1 ↦ rPDE z 0 ^ 2) ∈ squaredResidualClass rPDE S :=
      mem_squaredResidualClass_iff.mpr ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩
    have hf1 : (fun z : spaceTimeDomain Ω 1 ↦ rPDE z x₁ ^ 2) ∈ squaredResidualClass rPDE S :=
      mem_squaredResidualClass_iff.mpr ⟨x₁, hx1_mem, rfl⟩
    have heq := congrFun (h0.subsingleton_of_zero hf0 hf1) z₀
    simp only [rPDE, z₀, x₀, x₁] at heq; norm_num at heq
  have hrad_pos : 0 < populationRademacherComplexity (Fin 2) ρ (squaredResidualClass rPDE S) := by
    let ℱ := squaredResidualClass rPDE S
    obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
    have hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ (1 : ℝ) := fun f hf a ↦ by
      simpa using squaredResidualClass_abs_le hr_bdd f hf a
    have hint_rad : Integrable (empiricalRademacherComplexity ℱ)
        (Measure.pi fun _ : Fin 2 ↦ ρ) :=
      (integrable_empiricalRademacherComplexity_of_bdd (κ := Fin 2) ρ hcnt
        (fun f hf ↦ squaredResidualClass_measurable hmeas_r f (hsub hf)) zero_le_one
        (fun f hf ↦ hbdd f (hsub hf))).congr
        (ae_of_all _ fun x ↦
          (empiricalRademacherComplexity_eq_of_pointwiseDense hsub hbdd hlim x).symm)
    have h4 : (Finset.univ : Finset (Fin 2 → ℤˣ)).card = 4 := by decide
    have hcard4 : ∀ (inst : Fintype (Fin 2 → ℤˣ)), (@Finset.univ (Fin 2 → ℤˣ) inst).card = 4 :=
      fun inst ↦ by rw [Subsingleton.elim inst Pi.instFintype]; exact h4
    have hpt_ge : ∀ x : Fin 2 → spaceTimeDomain Ω 1,
        (1 / 16 : ℝ) ≤ empiricalRademacherComplexity ℱ x := fun x ↦ by
      rw [empiricalRademacherComplexity_def]
      have hf0 : (fun _ : spaceTimeDomain Ω 1 ↦ (0 : ℝ)) ∈ ℱ :=
        mem_squaredResidualClass_iff.mpr
          ⟨0, Metric.mem_closedBall_self zero_le_one, by ext z; simp [rPDE]⟩
      have hf1 : (fun z : spaceTimeDomain Ω 1 ↦ rPDE z x₁ ^ 2) ∈ ℱ :=
        mem_squaredResidualClass_iff.mpr ⟨x₁, hx1_mem, rfl⟩
      have hbd_ε : ∀ ε : Fin 2 → ℤˣ, BddAbove ((fun f ↦ ((Fintype.card (Fin 2) : ℕ) : ℝ)⁻¹ *
          ∑ i : Fin 2, ((ε i : ℤ) : ℝ) * f (x i)) '' ℱ) := fun ε ↦ ⟨1, by
        rintro _ ⟨f, hf, rfl⟩; dsimp only; rw [Fin.sum_univ_two, Fintype.card_fin]
        have h0 := abs_le.mp (hbdd f hf (x 0)); have h1 := abs_le.mp (hbdd f hf (x 1))
        rcases Int.units_eq_one_or (ε 0) with ha | ha <;>
          rcases Int.units_eq_one_or (ε 1) with hb | hb <;> simp [ha, hb] <;> norm_num <;> linarith⟩
      have hterm_nn : ∀ ε : Fin 2 → ℤˣ, 0 ≤ sSup ((fun f ↦ ((Fintype.card (Fin 2) : ℕ) : ℝ)⁻¹ *
          ∑ i : Fin 2, ((ε i : ℤ) : ℝ) * f (x i)) '' ℱ) := fun ε ↦ by
        simpa using le_csSup (hbd_ε ε) (mem_image_of_mem _ hf0)
      have hterm_one : (1 / 4 : ℝ) ≤ sSup ((fun f ↦ ((Fintype.card (Fin 2) : ℕ) : ℝ)⁻¹ *
          ∑ i : Fin 2, (((1 : Fin 2 → ℤˣ) i : ℤ) : ℝ) * f (x i)) '' ℱ) := by
        refine le_trans ?_ (le_csSup (hbd_ε 1) (mem_image_of_mem _ hf1))
        have hval : ∀ z : spaceTimeDomain Ω 1, (1 / 4 : ℝ) ≤ rPDE z x₁ ^ 2 := fun z ↦ by
          dsimp [rPDE]; simp only [x₁, PiLp.single_apply, Fin.isValue, ↓reduceIte, one_mul]
          have : (1 / 2 : ℝ) ≤ (z.1.1 0 + 1) / 2 := by linarith [z.2.1.1]
          nlinarith
        rw [Fin.sum_univ_two]
        simp only [Fintype.card_fin, Nat.cast_ofNat, Pi.one_apply, Units.val_one, Int.cast_one,
          one_mul]
        linarith [hval (x 0), hval (x 1)]
      rw [Finset.expect_eq_sum_div_card, hcard4, Nat.cast_ofNat]
      refine le_trans (by norm_num : (1 / 16 : ℝ) ≤ (1 / 4 : ℝ) / 4) ?_
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      refine hterm_one.trans (Finset.single_le_sum (fun ε _ ↦ hterm_nn ε)
        (@Finset.mem_univ _ (@Pi.instFintype _ _ (Classical.decEq _) _ _) 1))
    rw [populationRademacherComplexity_def]
    have hconst := integral_mono (integrable_const (1 / 16 : ℝ)) hint_rad hpt_ge
    rw [integral_const, probReal_univ, one_smul] at hconst
    linarith
  have hbias_pos : 0 < ∫ a, |w a - 1| ∂ρ := by
    have hmeas_abs : Measurable fun a ↦ |w a - 1| :=
      continuous_abs.measurable.comp (hw_meas.sub measurable_const)
    have hint0 : Integrable (fun a ↦ |w a - 1|) ((1 / 2 : ℝ≥0∞) • Measure.dirac z₀) :=
      (integrable_dirac' hmeas_abs.stronglyMeasurable (by simp)).smul_measure (by simp)
    have hint1 : Integrable (fun a ↦ |w a - 1|) ((1 / 2 : ℝ≥0∞) • Measure.dirac z₁) :=
      (integrable_dirac' hmeas_abs.stronglyMeasurable (by simp)).smul_measure (by simp)
    have hint_eq : ∫ a, |w a - 1| ∂ρ =
        (1 / 2 : ℝ) * |w z₀ - 1| + (1 / 2 : ℝ) * |w z₁ - 1| := by
      dsimp [ρ]
      rw [integral_add_measure hint0 hint1, integral_smul_measure, integral_smul_measure,
        integral_dirac' _ _ hmeas_abs.stronglyMeasurable,
        integral_dirac' _ _ hmeas_abs.stronglyMeasurable]
      simp
    have hwz0 : w z₀ = 1 / 2 := by simp [w, z₀, x₀]
    have hwz1 : w z₁ = 3 / 2 := by simp [w, z₁, x₁]; norm_num
    rw [hint_eq, hwz0, hwz1]
    norm_num
  have hmain := main_generalization_bounds ρ (by decide : 0 < 2) hr_bdd hw_bdd hcont_r hmeas_r
    hw_meas (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hpdim_bd := pdim_generalization_bound_nine ρ hr_bdd hw_bdd hsep hmeas_r hw_meas hpdim1
    le_rfl (by decide : 1 ≤ 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  refine ⟨ρ, hρ_prob, hr_bdd, hw_bdd, hcont_r, hmeas_r, hw_meas, hsep, hpdim1, hnot_pdim0,
    hrad_pos, hbias_pos, ?_, ?_⟩
  · simpa only [S, rPDE, w, Ω, Nat.cast_ofNat] using hmain
  · simpa only [S, rPDE, w, Ω, Nat.cast_one, Nat.cast_ofNat] using hpdim_bd

end Witnesses

end Papers.arxiv_2605_19263
