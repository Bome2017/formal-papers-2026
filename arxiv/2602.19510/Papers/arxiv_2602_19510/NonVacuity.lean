module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rudrajit Das, Neel Patel, Meisam
   Razaviyayn, Vahab Mirrokni, "Less is More: Convergence Benefits of Fewer Data Weight Updates
   over Longer Horizon", arXiv:2602.19510 (v1), https://arxiv.org/abs/2602.19510. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19510.Defs
public import Papers.arxiv_2602_19510.QuadraticExample
public import Papers.arxiv_2602_19510.DeterministicConvergence
public import Papers.arxiv_2602_19510.StochasticOracles
public import Papers.arxiv_2602_19510.StochasticConvergence
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.InfinitePi

import PaperLib.Optimization.FirstOrder.Smoothness
import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Joint Intended-Domain Non-Vacuity Witnesses

This module constructs non-degenerate two-dimensional Euclidean witnesses
(`EuclideanSpace ℝ (Fin 2)` with distinct domain optima `D = 1`, non-constant quadratic validation
loss `L_V = 1`, inexact isotropic Hessian approximator `δ = 1`, nonzero initial offset `θ₀ = e₁`,
and Rademacher stochastic gradient noise `σ = 1`) and verifies joint satisfiability of all
hypotheses of the main deterministic, stochastic, and motivating quadratic theorems of
`arXiv:2602.19510v1`.

## Main declarations

* `Papers.arxiv_2602_19510.witnessDomainLoss`, `witnessValLoss`, `witnessHApprox`,
  `witnessOracleMeasure`, `witnessGradEst`, `witnessValGradEst`, `witnessInfMeasure`,
  `witnessRoundSample` — two-dimensional intended-domain bilevel instance and i.i.d. stochastic
  round oracle.
* `Papers.arxiv_2602_19510.nonvacuity_deterministic_main` — joint instantiation of
  `thm_main_convergence`, `thm2_detailed_convergence`, and `rmk_det_horizon_scaling`.
* `Papers.arxiv_2602_19510.nonvacuity_stochastic_main` — joint instantiation of
  `thm_stoc_main`, `thm_stochastic_detailed`, and `rmk_stoc_horizon_scaling`.
* `Papers.arxiv_2602_19510.nonvacuity_quadratic_example` — joint instantiation of
  `quad_greedy_failure_and_horizon_recovery`.

## Source correspondence

* Section 5 & Appendix A: `nonvacuity_quadratic_example`.
* Section 5.2 & Appendix C:
  `nonvacuity_deterministic_main`.
* Section 5.3 & Appendix D: `nonvacuity_stochastic_main`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_19510

open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Gradient BigOperators InnerProductSpace ENNReal NNReal

private lemma witness_hasGradientAt_half_norm_sq_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c θ : E) :
    HasGradientAt (fun y : E ↦ ‖y - c‖ ^ 2 / 2) (θ - c) θ := by
  have hg := (hasGradientAt_iff_hasFDerivAt.mp
    (TauCeti.hasGradientAt_norm_sq_sub c θ)).const_mul (1 / 2 : ℝ)
  have hfn : (fun y : E ↦ (1 / 2 : ℝ) * ‖y - c‖ ^ 2) = fun y ↦ ‖y - c‖ ^ 2 / 2 := by
    ext y; ring
  have hderiv : (1 / 2 : ℝ) • (toDual ℝ E) ((2 : ℝ) • (θ - c)) = toDual ℝ E (θ - c) := by
    rw [← map_smul, smul_smul]; norm_num
  rw [hfn, hderiv] at hg
  exact hasGradientAt_iff_hasFDerivAt.mpr hg

private lemma witness_gradient_half_norm_sq_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c θ : E) :
    ∇ (fun y : E ↦ ‖y - c‖ ^ 2 / 2) θ = θ - c :=
  (witness_hasGradientAt_half_norm_sq_sub c θ).gradient

private lemma witness_hasLipschitzGrad_half_norm_sq_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c : E) :
    TauCeti.HasLipschitzGrad 1 (fun y : E ↦ ‖y - c‖ ^ 2 / 2)
      (∇ (fun y : E ↦ ‖y - c‖ ^ 2 / 2)) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hg := witness_hasGradientAt_half_norm_sq_sub c x
    rw [hasGradientAt_iff_hasFDerivAt, show toDual ℝ E (x - c) = innerSL ℝ (x - c) by ext; rfl]
      at hg
    rwa [witness_gradient_half_norm_sq_sub]
  · simp [witness_gradient_half_norm_sq_sub]

private lemma witness_strongConvexOn_half_norm_sq_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : E) :
    StrongConvexOn univ 1 (fun y : E ↦ ‖y - c‖ ^ 2 / 2) := by
  have hbase := TauCeti.strongConvexOn_half_mul_norm_sq (E := E) 1
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h2 := hbase.2 (mem_univ (x - c)) (mem_univ (y - c)) ha hb hab
  have hlin : a • x + b • y - c = a • (x - c) + b • (y - c) := by
    have hsm : (1 : ℝ) • c = a • c + b • c := by rw [← add_smul, hab]
    rw [one_smul] at hsm
    conv_lhs => rw [hsm]
    simp only [smul_sub]
    abel
  have hdiff : (x - c) - (y - c) = x - y := by abel
  rw [← hlin, hdiff] at h2
  dsimp only at h2
  simp only [smul_eq_mul] at h2 ⊢
  linarith

private lemma witness_contDiff_half_norm_sq_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : E) :
    ContDiff ℝ 2 (fun y : E ↦ ‖y - c‖ ^ 2 / 2) := by
  have heq : (fun y : E ↦ ‖y - c‖ ^ 2 / 2) = fun y ↦ ⟪y - c, y - c⟫_ℝ / 2 := by
    ext y; rw [real_inner_self_eq_norm_sq]
  rw [heq]
  exact ((contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)).div_const 2

private lemma norm_single_zero_fin2 :
    ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp

/-- Non-degenerate 2D two-domain quadratic training losses
$\ell_0(\theta) = \|\theta\|^2 / 2$ and $\ell_1(\theta) = \|\theta - e_0\|^2 / 2$
on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def witnessDomainLoss (j : Fin 2) (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖θ - if j = 0 then (0 : EuclideanSpace ℝ (Fin 2)) else EuclideanSpace.single 0 1‖ ^ 2 / 2

lemma witnessDomainLoss_def (j : Fin 2) (θ : EuclideanSpace ℝ (Fin 2)) :
    witnessDomainLoss j θ =
      ‖θ - if j = 0 then (0 : EuclideanSpace ℝ (Fin 2))
        else EuclideanSpace.single 0 1‖ ^ 2 / 2 := by
  rfl

/-- Non-constant 2D quadratic validation loss $\mathcal{L}_{\mathrm{V}}(\theta) = \|\theta\|^2 / 2$
on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def witnessValLoss (θ : EuclideanSpace ℝ (Fin 2)) : ℝ := ‖θ‖ ^ 2 / 2

lemma witnessValLoss_def (θ : EuclideanSpace ℝ (Fin 2)) :
    witnessValLoss θ = ‖θ‖ ^ 2 / 2 := by rfl

/-- Inexact isotropic Hessian approximator $\mathcal{H}(w) = 2 I$ on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def witnessHApprox :
    (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  isotropicHessianApprox (fun _ ↦ 2)

/-- Symmetric Rademacher-Bernoulli probability measure on `Bool` with noise magnitude `σ = 1`. -/
noncomputable def witnessOracleMeasure : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

private instance : IsProbabilityMeasure witnessOracleMeasure := by
  dsimp [witnessOracleMeasure]; infer_instance

/-- Unbiased stochastic gradient oracle for `witnessDomainLoss j` with exact noise norm `1`. -/
noncomputable def witnessGradEst (j : Fin 2) (θ : EuclideanSpace ℝ (Fin 2)) (b : Bool) :
    EuclideanSpace ℝ (Fin 2) :=
  ∇ (witnessDomainLoss j) θ +
    if b then EuclideanSpace.single 0 1 else -EuclideanSpace.single 0 1

/-- Unbiased stochastic gradient oracle for `witnessValLoss` with exact noise norm `1`. -/
noncomputable def witnessValGradEst (θ : EuclideanSpace ℝ (Fin 2)) (b : Bool) :
    EuclideanSpace ℝ (Fin 2) :=
  ∇ witnessValLoss θ + if b then EuclideanSpace.single 0 1 else -EuclideanSpace.single 0 1

/-- Canonical infinite-product probability measure of i.i.d. infinite inner tapes
`(ℕ → Bool) × Bool` over `witnessOracleMeasure`. -/
noncomputable def witnessInfMeasure : Measure (ℕ → (ℕ → Bool) × Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦
    (Measure.infinitePi (fun _ : ℕ ↦ witnessOracleMeasure)).prod witnessOracleMeasure)

private instance : IsProbabilityMeasure witnessInfMeasure := by
  dsimp [witnessInfMeasure]; infer_instance

/-- Prefix-truncated round sample extracted from the infinite tape `witnessInfMeasure`. -/
def witnessRoundSample (T k : ℕ) (ω : ℕ → (ℕ → Bool) × Bool) : (Fin T → Bool) × Bool :=
  (fun i : Fin T ↦ (ω k).1 i.val, (ω k).2)

private lemma witness_hasDomainCurvature : HasDomainCurvature 1 1 witnessDomainLoss := by
  rw [hasDomainCurvature_iff]
  refine ⟨zero_lt_one, zero_lt_one, fun j ↦ ?_⟩
  exact ⟨witness_contDiff_half_norm_sq_sub _, witness_strongConvexOn_half_norm_sq_sub _,
    witness_hasLipschitzGrad_half_norm_sq_sub _⟩

private lemma witness_hasValLossSmoothness : HasValLossSmoothness 1 witnessValLoss := by
  rw [hasValLossSmoothness_iff]
  have hfn : witnessValLoss = fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - 0‖ ^ 2 / 2 := by
    ext y; simp [witnessValLoss_def]
  rw [hfn]
  exact ⟨zero_le_one, (witness_contDiff_half_norm_sq_sub 0).of_le (by norm_num),
    witness_hasLipschitzGrad_half_norm_sq_sub 0⟩

private lemma witness_thetaStar {w : Fin 2 → ℝ} (hw : w ∈ simplexSet 2) :
    thetaStar witnessDomainLoss w = (1 - w 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  obtain ⟨_, hsum⟩ := mem_simplexSet_iff.mp hw
  have hsum' : w 0 + w 1 = 1 := by simpa [Fin.sum_univ_two] using hsum
  have hw1 : w 1 = 1 - w 0 := by linarith
  have hdl0 : witnessDomainLoss 0 = fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - 0‖ ^ 2 / 2 := by
    ext y; simp [witnessDomainLoss_def]
  have hdl1 : witnessDomainLoss 1 =
      fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - EuclideanSpace.single 0 1‖ ^ 2 / 2 := by
    ext y; simp [witnessDomainLoss_def]
  have hgrad : ∀ θ : EuclideanSpace ℝ (Fin 2),
      ∇ (trainLoss witnessDomainLoss w) θ =
        θ - (1 - w 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := fun θ ↦ by
    rw [gradient_trainLoss witness_hasDomainCurvature w θ, Fin.sum_univ_two, hdl0, hdl1,
      witness_gradient_half_norm_sq_sub, witness_gradient_half_norm_sq_sub, sub_zero, hw1, smul_sub]
    have hsm : w 0 • θ + (1 - w 0) • θ = θ := by rw [← add_smul]; ring_nf; rw [one_smul]
    conv_rhs => rw [← hsm]
    abel
  exact (thetaStar_eq_iff_gradient_eq_zero witness_hasDomainCurvature hw _).mpr
    (by rw [hgrad, sub_self])

private lemma witness_domainOpt (j : Fin 2) :
    domainOpt witnessDomainLoss j =
      if j = 0 then (0 : EuclideanSpace ℝ (Fin 2)) else EuclideanSpace.single 0 1 := by
  refine domainOpt_eq_of_isMinOn_of_unique (isMinOn_univ_iff.mpr fun θ ↦ ?_) fun θ' hmin ↦ ?_
  · simp only [witnessDomainLoss_def, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div]
    positivity
  · have hle := isMinOn_iff.mp hmin
      (if j = 0 then (0 : EuclideanSpace ℝ (Fin 2)) else EuclideanSpace.single 0 1) (mem_univ _)
    simp only [witnessDomainLoss_def, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div] at hle
    have hsq :
        ‖θ' - if j = 0 then (0 : EuclideanSpace ℝ (Fin 2)) else EuclideanSpace.single 0 1‖ ^ 2 =
          0 :=
      le_antisymm (by linarith) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

private lemma witness_domainOpt_dist :
    ∀ i j : Fin 2, ‖domainOpt witnessDomainLoss i - domainOpt witnessDomainLoss j‖ ≤ 1 := by
  intro i j
  rw [witness_domainOpt i, witness_domainOpt j]
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · simp only [hi, hj, ↓reduceIte, sub_self, norm_zero, zero_le_one]
  · simp only [hi, hj, ↓reduceIte, zero_sub, norm_neg, norm_single_zero_fin2, le_refl]
  · simp only [hi, hj, ↓reduceIte, sub_zero, norm_single_zero_fin2, le_refl]
  · simp only [hi, hj, ↓reduceIte, sub_self, norm_zero, zero_le_one]

private lemma witness_isHessianApproximator :
    IsHessianApproximator witnessDomainLoss 2 2 1 witnessHApprox := by
  have h1 := isHessianApproximator_isotropicHessianApprox witness_hasDomainCurvature
    (by norm_num : (0 : ℝ) < 2)
  simpa [witnessHApprox, show max |(2 : ℝ) - 1| |1 - 2| = 1 by norm_num] using h1

private lemma witness_convexOn_outerObj :
    ConvexOn ℝ (simplexSet 2) (outerObj witnessDomainLoss witnessValLoss) := by
  have hout : ∀ w ∈ simplexSet 2,
      outerObj witnessDomainLoss witnessValLoss w = (1 - w 0) ^ 2 / 2 := fun w hw ↦ by
    rw [outerObj_apply, witness_thetaStar hw, witnessValLoss_def, norm_smul, norm_single_zero_fin2,
      mul_one, Real.norm_eq_abs, sq_abs]
  refine ⟨convex_simplexSet 2, fun w hw w' hw' a b ha hb hab ↦ ?_⟩
  have hwm : a • w + b • w' ∈ simplexSet 2 := (convex_simplexSet 2) hw hw' ha hb hab
  rw [hout _ hwm, hout w hw, hout w' hw']
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hl : 1 - (a * w 0 + b * w' 0) = a * (1 - w 0) + b * (1 - w' 0) := by nlinarith
  rw [hl]
  nlinarith [sq_nonneg (w 0 - w' 0), mul_nonneg ha hb]

private lemma witness_grad_bounds {R : ℝ} (hR : 0 ≤ R) :
    (∀ j : Fin 2, HasGradNormBoundOn (trajectoryTube witnessDomainLoss R) (R + 2)
      (witnessDomainLoss j)) ∧
      HasGradNormBoundOn (trajectoryTube witnessDomainLoss R) (R + 1) witnessValLoss := by
  have htube : ∀ θ ∈ trajectoryTube witnessDomainLoss R, ‖θ‖ ≤ R + 1 := fun θ hθ ↦ by
    obtain ⟨w, hw, hle⟩ := mem_trajectoryTube_iff.mp hθ
    rw [witness_thetaStar hw] at hle
    obtain ⟨hw_nn, hw_sum⟩ := mem_simplexSet_iff.mp hw
    have hw0 : 0 ≤ w 0 := hw_nn 0
    have hw1 : 0 ≤ w 1 := hw_nn 1
    have hsum : w 0 + w 1 = 1 := by simpa [Fin.sum_univ_two] using hw_sum
    have hstar : ‖(1 - w 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ ≤ 1 := by
      rw [norm_smul, norm_single_zero_fin2, mul_one, Real.norm_of_nonneg (by linarith)]
      linarith
    linarith [norm_sub_norm_le θ ((1 - w 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))]
  refine ⟨fun j ↦ hasGradNormBoundOn_iff.mpr ⟨by linarith, fun θ hθ ↦ ?_⟩,
    hasGradNormBoundOn_iff.mpr ⟨by linarith, fun θ hθ ↦ ?_⟩⟩
  · have hfn : witnessDomainLoss j = fun y : EuclideanSpace ℝ (Fin 2) ↦
        ‖y - if j = 0 then (0 : EuclideanSpace ℝ (Fin 2)) else EuclideanSpace.single 0 1‖ ^ 2 / 2 :=
      rfl
    rw [hfn, witness_gradient_half_norm_sq_sub]
    have h1 := htube θ hθ
    split_ifs
    · rw [sub_zero]; linarith
    · exact (norm_sub_le θ _).trans (by rw [norm_single_zero_fin2]; linarith)
  · have hfn : witnessValLoss = fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - 0‖ ^ 2 / 2 := by
      ext y; simp [witnessValLoss_def]
    rw [hfn, witness_gradient_half_norm_sq_sub, sub_zero]
    exact htube θ hθ

private lemma witness_oracle_props :
    (∀ j, IsUnbiasedBoundedVarOracle witnessOracleMeasure 1 (witnessDomainLoss j)
        (witnessGradEst j)) ∧
      (∀ j, HasAlmostSureNoiseBound witnessOracleMeasure 1 (witnessDomainLoss j)
        (witnessGradEst j)) ∧
      IsUnbiasedBoundedVarOracle witnessOracleMeasure 1 witnessValLoss witnessValGradEst := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hmeas_b : Measurable (fun b : Bool ↦ if b then e0 else -e0) := measurable_of_finite _
  have hint_b : Integrable (fun b : Bool ↦ if b then e0 else -e0) witnessOracleMeasure :=
    Integrable.of_finite
  have hmean_b : ∫ b : Bool, (if b then e0 else -e0) ∂witnessOracleMeasure = 0 := by
    dsimp only [witnessOracleMeasure]
    rw [ProbabilityTheory.integral_bernoulliMeasure]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [smul_neg, ← sub_eq_add_neg, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, sub_self]
  have hvar_b : ∀ b : Bool, ‖if b then e0 else -e0‖ = 1 := fun b ↦ by
    cases b
    · simp only [Bool.false_eq_true, ite_false, norm_neg, e0, norm_single_zero_fin2]
    · simp only [ite_true, e0, norm_single_zero_fin2]
  have hdom : ∀ j, IsUnbiasedBoundedVarOracle witnessOracleMeasure 1 (witnessDomainLoss j)
      (witnessGradEst j) := fun j ↦ by
    rw [isUnbiasedBoundedVarOracle_def]
    have hgrad_m : Measurable (∇ (witnessDomainLoss j)) := by
      have heq : ∇ (witnessDomainLoss j) = fun θ ↦
          θ - if j = 0 then (0 : EuclideanSpace ℝ (Fin 2)) else e0 :=
        funext fun θ ↦ witness_gradient_half_norm_sq_sub _ θ
      rw [heq]; exact measurable_id.sub measurable_const
    refine ⟨zero_le_one, ((hgrad_m.comp measurable_fst).add
        (hmeas_b.comp measurable_snd)).stronglyMeasurable,
      fun _ ↦ Integrable.of_finite, fun θ ↦ ?_, fun _ ↦ Integrable.of_finite, fun θ ↦ ?_⟩
    · rw [show (fun b : Bool ↦ witnessGradEst j θ b) =
          fun b ↦ ∇ (witnessDomainLoss j) θ + (if b then e0 else -e0) from rfl,
        integral_add (integrable_const _) hint_b, integral_const, probReal_univ, one_smul,
        hmean_b, add_zero]
    · have h1 : (fun b : Bool ↦ ‖witnessGradEst j θ b - ∇ (witnessDomainLoss j) θ‖ ^ 2) =
          fun _ ↦ (1 : ℝ) := funext fun b ↦ by
        simp only [witnessGradEst, add_sub_cancel_left]
        rw [show (if b then EuclideanSpace.single (0 : Fin 2) (1 : ℝ) else
            -EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = if b then e0 else -e0 from rfl,
          hvar_b b, one_pow]
      rw [h1, integral_const, probReal_univ, smul_eq_mul, one_mul, one_pow]
  have has_noise : ∀ j, HasAlmostSureNoiseBound witnessOracleMeasure 1 (witnessDomainLoss j)
      (witnessGradEst j) := fun j ↦
    hasAlmostSureNoiseBound_iff.mpr ⟨zero_le_one, fun θ ↦ Eventually.of_forall fun b ↦ by
      simp only [witnessGradEst, add_sub_cancel_left]
      exact (hvar_b b).le⟩
  have hval :
      IsUnbiasedBoundedVarOracle witnessOracleMeasure 1 witnessValLoss witnessValGradEst := by
    rw [isUnbiasedBoundedVarOracle_def]
    have hgrad_m : Measurable (∇ witnessValLoss) := by
      have heq : ∇ witnessValLoss = id := funext fun θ ↦ by
        have hfn : witnessValLoss = fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - 0‖ ^ 2 / 2 := by
          ext y; simp [witnessValLoss_def]
        rw [hfn, witness_gradient_half_norm_sq_sub, sub_zero]; rfl
      rw [heq]; exact measurable_id
    refine ⟨zero_le_one, ((hgrad_m.comp measurable_fst).add
        (hmeas_b.comp measurable_snd)).stronglyMeasurable,
      fun _ ↦ Integrable.of_finite, fun θ ↦ ?_, fun _ ↦ Integrable.of_finite, fun θ ↦ ?_⟩
    · rw [show (fun b : Bool ↦ witnessValGradEst θ b) =
          fun b ↦ ∇ witnessValLoss θ + (if b then e0 else -e0) from rfl,
        integral_add (integrable_const _) hint_b, integral_const, probReal_univ, one_smul,
        hmean_b, add_zero]
    · have h1 : (fun b : Bool ↦ ‖witnessValGradEst θ b - ∇ witnessValLoss θ‖ ^ 2) =
          fun _ ↦ (1 : ℝ) := funext fun b ↦ by
        simp only [witnessValGradEst, add_sub_cancel_left]
        rw [show (if b then EuclideanSpace.single (0 : Fin 2) (1 : ℝ) else
            -EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = if b then e0 else -e0 from rfl,
          hvar_b b, one_pow]
      rw [h1, integral_const, probReal_univ, smul_eq_mul, one_mul, one_pow]
  exact ⟨hdom, has_noise, hval⟩

private lemma witness_isIIDRoundSeq (T : ℕ) :
    IsIIDRoundSeq witnessOracleMeasure T witnessInfMeasure (witnessRoundSample T) := by
  let projInner : (ℕ → Bool) → Fin T → Bool := fun f i ↦ f i.val
  have hmeas_inner : Measurable projInner :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
  have hmp_inner : MeasurePreserving projInner (Measure.infinitePi (fun _ ↦ witnessOracleMeasure))
      (Measure.pi fun _ : Fin T ↦ witnessOracleMeasure) := by
    refine ⟨hmeas_inner, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
    rw [Measure.map_apply hmeas_inner (MeasurableSet.univ_pi hs)]
    let t : ℕ → Set Bool := fun n ↦ if hn : n < T then s ⟨n, hn⟩ else Set.univ
    have hpre : projInner ⁻¹' (Set.univ.pi s) = (Finset.range T : Set ℕ).pi t := by
      ext f
      simp only [Set.mem_preimage, Set.mem_pi]
      refine ⟨fun h n hn ↦ ?_, fun h i _ ↦ ?_⟩
      · have hn' : n < T := Finset.mem_range.mp (Finset.mem_coe.mp hn)
        simp only [t, hn', ↓reduceDIte]
        exact h ⟨n, hn'⟩ trivial
      · have h1 := h i.val (Finset.mem_coe.mpr (Finset.mem_range.mpr i.isLt))
        simp only [t, i.isLt, ↓reduceDIte] at h1
        exact h1
    have hm_t : ∀ n ∈ Finset.range T, MeasurableSet (t n) := fun n hn ↦ by
      simp only [t, Finset.mem_range.mp hn, ↓reduceDIte]
      exact hs ⟨n, Finset.mem_range.mp hn⟩
    rw [hpre, Measure.infinitePi_pi _ hm_t]
    have hfin : (∏ i : Fin T, witnessOracleMeasure (s i)) =
        ∏ i : Fin T, witnessOracleMeasure (t i.val) :=
      Finset.prod_congr rfl fun i _ ↦ by simp [t, i.isLt]
    rw [hfin, Fin.prod_univ_eq_prod_range (fun n ↦ witnessOracleMeasure (t n)) T]
  let projRound : (ℕ → Bool) × Bool → (Fin T → Bool) × Bool := Prod.map projInner id
  have hmp_round : MeasurePreserving projRound
      ((Measure.infinitePi (fun _ : ℕ ↦ witnessOracleMeasure)).prod witnessOracleMeasure)
      (roundMeasure witnessOracleMeasure T) := by
    rw [roundMeasure_def]
    exact hmp_inner.prod (MeasurePreserving.id witnessOracleMeasure)
  rw [isIIDRoundSeq_iff]
  refine ⟨ProbabilityTheory.iIndepFun_infinitePi (X := fun _ ↦ projRound)
      (fun _ ↦ hmp_round.measurable),
    fun k ↦ hmp_round.measurable.comp (measurable_pi_apply k), fun k ↦ ?_⟩
  rw [show witnessRoundSample T k = projRound ∘ (fun ω : ℕ → (ℕ → Bool) × Bool ↦ ω k) from rfl,
    ← Measure.map_map hmp_round.measurable (measurable_pi_apply k)]
  dsimp only [witnessInfMeasure]
  rw [Measure.infinitePi_map_eval _ k, hmp_round.map_eq]

/-- Joint intended-domain non-vacuity check for the deterministic convergence guarantees
(`thm_main_convergence`, `thm2_detailed_convergence`, `rmk_det_horizon_scaling`) on the
2-dimensional Euclidean problem (`D = 1`, `δ = 1`, `L_V = 1`, `θ₀ = e₁`). -/
theorem nonvacuity_deterministic_main :
    outerOptVal witnessDomainLoss witnessValLoss = 0 ∧
      0 < detRadius witnessDomainLoss 1 1 1 (EuclideanSpace.single 1 1) ∧
      (∃ c₁ ≥ 0, ∃ c₂ ≥ 0, ∃ c₃ ≥ 0, ∃ c₄ ≥ 0,
        ∃ α > 0,
          outerObj witnessDomainLoss witnessValLoss
              (ergodicWeights (alg2Weights witnessHApprox witnessDomainLoss witnessValLoss
                (1 / 5) α 10 (EuclideanSpace.single 1 1) (uniformWeights 2)) 1) -
            outerOptVal witnessDomainLoss witnessValLoss ≤
              c₁ * Real.sqrt 10 / Real.sqrt 10 +
                (1 - (1 / 5 : ℝ) * 1 / 2) ^ (10 - 1) * (c₂ * (1 / 5) * 10 + c₃) + c₄ * 1) ∧
      ((fun N : ℕ ↦ detBudgetError 2 N (Nat.ceil (2 * Real.log N / ((1 / 5 : ℝ) * 1)))
          (detRadius witnessDomainLoss 1 1 1 (EuclideanSpace.single 1 1) + 2)
          (detRadius witnessDomainLoss 1 1 1 (EuclideanSpace.single 1 1) + 1)
          1 1 1 2 (1 / 5) (detRadius witnessDomainLoss 1 1 1 (EuclideanSpace.single 1 1)))
        =O[atTop] (fun N : ℕ ↦ Real.sqrt (Real.log N) / Real.sqrt N)) := by
  let θ₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hR0 : 0 ≤ detRadius witnessDomainLoss 1 1 1 θ₀ := by
    rw [detRadius_def]
    exact mul_nonneg zero_le_two ((norm_nonneg _).trans (le_max_left _ _))
  have hR_pos : 0 < detRadius witnessDomainLoss 1 1 1 θ₀ := by
    rw [detRadius_def]
    exact mul_pos zero_lt_two (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
  obtain ⟨hG, hGV⟩ := witness_grad_bounds hR0
  obtain ⟨c₁, hc₁, c₂, hc₂, c₃, hc₃, c₄, hc₄, hmain⟩ :=
    thm_main_convergence (θ₀ := θ₀) two_pos witness_hasDomainCurvature
      witness_hasValLossSmoothness witness_isHessianApproximator witness_convexOn_outerObj
      zero_le_one witness_domainOpt_dist hG hGV
  obtain ⟨α, hα, hinst⟩ := hmain 1 10 10 one_pos (one_mul 10)
  have hη_lt : (1 / 5 : ℝ) < min (1 / (2 : ℝ)) (1 / 1 ^ 2) := by norm_num
  have hT_ceil : Nat.ceil (Real.log 4 / ((1 / 5 : ℝ) * 1)) ≤ 10 := by
    refine Nat.ceil_le.mpr ?_
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
    rw [show Real.log 4 / ((1 / 5 : ℝ) * 1) = 10 * Real.log 2 by rw [hlog4]; ring]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hopt0 : outerOptVal witnessDomainLoss witnessValLoss = 0 := by
    rw [outerOptVal_def]
    have hp1 : pairWeight 1 ∈ simplexSet 2 := pairWeight_mem_simplexSet_iff.mpr (by norm_num)
    have h0 : (0 : ℝ) ∈ outerObj witnessDomainLoss witnessValLoss '' simplexSet 2 := by
      refine ⟨pairWeight 1, hp1, ?_⟩
      rw [outerObj_apply, witness_thetaStar hp1]
      simp [witnessValLoss_def]
    have hnn : ∀ y ∈ outerObj witnessDomainLoss witnessValLoss '' simplexSet 2, 0 ≤ y := by
      rintro y ⟨w, hw, rfl⟩
      rw [outerObj_apply, witnessValLoss_def]
      positivity
    exact le_antisymm (csInf_le ⟨0, hnn⟩ h0) (le_csInf ⟨0, h0⟩ hnn)
  have hrmk := rmk_det_horizon_scaling (m := 2)
    (G := detRadius witnessDomainLoss 1 1 1 θ₀ + 2)
    (G_V := detRadius witnessDomainLoss 1 1 1 θ₀ + 1)
    (μ_hat := 2) (L := 1) (L_V := 1) (μ := 1)
    (η := 1 / 5) (R := detRadius witnessDomainLoss 1 1 1 θ₀)
    le_rfl (by linarith) (by linarith) zero_lt_two zero_le_one zero_le_one hR0
    (by norm_num) zero_lt_one (by norm_num)
  refine ⟨hopt0, hR_pos,
    ⟨c₁, hc₁, c₂, hc₂, c₃, hc₃, c₄, hc₄, α, hα, hinst (1 / 5) (by norm_num) hη_lt hT_ceil⟩,
    hrmk.2.2.1.1⟩

/-- Joint intended-domain non-vacuity check for the stochastic convergence guarantees
(`thm_stoc_main`, `thm_stochastic_detailed`, `rmk_stoc_horizon_scaling`) on the 2-dimensional
Euclidean problem with `D = 1`, `δ = 1`, `L_V = 1`, `σ = 1`, and an i.i.d. round product law
`witnessInfMeasure`. -/
theorem nonvacuity_stochastic_main :
    0 < stocTubeRadius witnessDomainLoss 1 1 1 1 (EuclideanSpace.single 1 1) ∧
      (∃ T₀ : ℕ, 2 ≤ T₀ ∧ ∃ c₁ ≥ 0, ∃ c₂ ≥ 0, ∃ c₃ ≥ 0, ∃ α > 0, ∃ η > 0,
        Integrable (fun ω ↦ outerObj witnessDomainLoss witnessValLoss (ergodicWeights
          (fun k ↦ alg3Weights witnessHApprox witnessGradEst witnessValGradEst η α T₀
            (EuclideanSpace.single 1 1) (uniformWeights 2) (witnessRoundSample T₀) k ω) 1))
          witnessInfMeasure ∧
        ∫ ω, outerObj witnessDomainLoss witnessValLoss (ergodicWeights
            (fun k ↦ alg3Weights witnessHApprox witnessGradEst witnessValGradEst η α T₀
              (EuclideanSpace.single 1 1) (uniformWeights 2) (witnessRoundSample T₀) k ω) 1)
            ∂witnessInfMeasure - outerOptVal witnessDomainLoss witnessValLoss ≤
          c₁ * Real.sqrt T₀ / Real.sqrt T₀ +
            c₂ * Real.sqrt (Real.log T₀) / Real.sqrt T₀ + c₃ * 1) ∧
      (∃ T₀ : ℕ, 2 ≤ T₀ ∧
        let G := stocTubeRadius witnessDomainLoss 1 1 1 1 (EuclideanSpace.single 1 1) + 2
        let G_V := stocTubeRadius witnessDomainLoss 1 1 1 1 (EuclideanSpace.single 1 1) + 1
        let G_til := Real.sqrt (G ^ 2 + 1 ^ 2)
        let G_til_V := Real.sqrt (G_V ^ 2 + 1 ^ 2)
        let α := (2 : ℝ) * Real.sqrt (Real.log (2 : ℕ)) / (Real.sqrt (1 : ℕ) * G_til * G_til_V)
        let η := 4 * Real.log T₀ / (1 * (T₀ : ℝ))
        Integrable (fun ω ↦ outerObj witnessDomainLoss witnessValLoss (ergodicWeights
          (fun k ↦ alg3Weights witnessHApprox witnessGradEst witnessValGradEst η α T₀
            (EuclideanSpace.single 1 1) (uniformWeights 2) (witnessRoundSample T₀) k ω) 1))
          witnessInfMeasure ∧
        ∫ ω, outerObj witnessDomainLoss witnessValLoss (ergodicWeights
            (fun k ↦ alg3Weights witnessHApprox witnessGradEst witnessValGradEst η α T₀
              (EuclideanSpace.single 1 1) (uniformWeights 2) (witnessRoundSample T₀) k ω) 1)
            ∂witnessInfMeasure - outerOptVal witnessDomainLoss witnessValLoss ≤
          stocBudgetError 2 T₀ T₀ G G_V 1 1 1 2 1 + 2 * 1 * G_V * G / min (1 ^ 2) (2 ^ 2)) ∧
      ((fun N : ℕ ↦ stocBudgetError 2 N (stocOptHorizon N)
          (stocTubeRadius witnessDomainLoss 1 1 1 1 (EuclideanSpace.single 1 1) + 2)
          (stocTubeRadius witnessDomainLoss 1 1 1 1 (EuclideanSpace.single 1 1) + 1)
          1 1 1 2 1) =Θ[atTop]
        (fun N : ℕ ↦ Real.log N ^ (1 / 4 : ℝ) / (N : ℝ) ^ (1 / 4 : ℝ))) := by
  let θ₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hR0 : 0 ≤ stocTubeRadius witnessDomainLoss 1 1 1 1 θ₀ := by
    rw [stocTubeRadius_def]
    exact mul_nonneg (by norm_num) ((norm_nonneg _).trans (le_max_left _ _))
  have hR_pos : 0 < stocTubeRadius witnessDomainLoss 1 1 1 1 θ₀ := by
    rw [stocTubeRadius_def]
    exact mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
  obtain ⟨hG, hGV⟩ := witness_grad_bounds hR0
  obtain ⟨horacle, has_noise, hval_oracle⟩ := witness_oracle_props
  have hH_meas : StronglyMeasurable
      (fun p : simplexSet 2 × EuclideanSpace ℝ (Fin 2) ↦ witnessHApprox p.1.1 p.2) :=
    stronglyMeasurable_isotropicHessianApprox measurable_const
  obtain ⟨T₀, hT₀, c₁, hc₁, c₂, hc₂, c₃, hc₃, hmain⟩ :=
    thm_stoc_main (P := witnessInfMeasure) (θ₀ := θ₀) two_pos witness_hasDomainCurvature
      witness_hasValLossSmoothness witness_isHessianApproximator hH_meas horacle has_noise
      hval_oracle witness_convexOn_outerObj zero_le_one witness_domainOpt_dist hG hGV
  obtain ⟨α, hα, η, hη, hint1, hbd1⟩ :=
    hmain 1 T₀ T₀ (witnessRoundSample T₀) one_pos (one_mul T₀) le_rfl
      (witness_isIIDRoundSeq T₀)
  obtain ⟨T₁, hT₁, hdet_stoc, _⟩ :=
    thm_stochastic_detailed (P := witnessInfMeasure) (θ₀ := θ₀) two_pos witness_hasDomainCurvature
      witness_hasValLossSmoothness witness_isHessianApproximator hH_meas horacle has_noise
      hval_oracle witness_convexOn_outerObj zero_le_one witness_domainOpt_dist zero_lt_one hG hGV
  obtain ⟨hint2, hbd2⟩ :=
    hdet_stoc 1 T₁ T₁ (witnessRoundSample T₁) one_pos (one_mul T₁) le_rfl
      (witness_isIIDRoundSeq T₁)
  have hrmk := rmk_stoc_horizon_scaling (m := 2)
    (G := stocTubeRadius witnessDomainLoss 1 1 1 1 θ₀ + 2)
    (G_V := stocTubeRadius witnessDomainLoss 1 1 1 1 θ₀ + 1)
    (L := 1) (L_V := 1) (μ := 1) (μ_hat := 2) (σ := 1)
    le_rfl (by linarith) (by linarith) zero_lt_one zero_lt_two zero_lt_one zero_le_one zero_lt_one
  exact ⟨hR_pos,
    ⟨T₀, hT₀, c₁, hc₁, c₂, hc₂, c₃, hc₃, α, hα, η, hη, hint1, hbd1⟩,
    ⟨T₁, hT₁, hint2, hbd2⟩,
    hrmk.2.2.2.2.1⟩

/-- Joint intended-domain non-vacuity check for the Section 5 / Appendix A motivating quadratic
theorem `quad_greedy_failure_and_horizon_recovery`. -/
theorem nonvacuity_quadratic_example :
    pairWeight 1 ∈ simplexSet 2 ∧
      outerOptVal quadDomainLoss quadValLoss = 0 ∧
      (∀ α > 0, Tendsto (fun R : ℝ ↦
        alg1Weights quadDomainLoss quadValLoss (1 / 2) α 1 (ofScalar (-R))
          (pairWeight (1 / 2)) 1 0) atTop (nhds 0)) ∧
      ((fun R : ℝ ↦ (quadHorizonT (1 / 2) 1 R : ℝ)) =Θ[atTop] Real.log) ∧
      (∀ ε > 0, ∃ α > 0, ∀ K : ℕ, 1 ≤ K → ∀ᶠ R : ℝ in atTop,
        1 - ε ≤ alg1Weights quadDomainLoss quadValLoss (1 / 2) α (quadHorizonT (1 / 2) 1 R)
          (ofScalar (-R)) (pairWeight (1 / 2)) K 0) := by
  obtain ⟨_, h2, h3, h4⟩ :=
    quad_greedy_failure_and_horizon_recovery (N := 1) (η := 1 / 2) (c := 1)
      one_pos (by norm_num) (by norm_num) zero_lt_one
  exact ⟨pairWeight_mem_simplexSet_iff.mpr (by norm_num), outerOptVal_quad, h2, h3, h4⟩

end Papers.arxiv_2602_19510
