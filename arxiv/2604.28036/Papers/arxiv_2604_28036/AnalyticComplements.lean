module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Dymetman, "Exponential families from a
   single KL identity", arXiv:2604.28036 (v1), https://arxiv.org/abs/2604.28036v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Papers.arxiv_2604_28036.Identity

/-!
# Analytic Complements: Differentiability of $A$, Bregman Divergence, and Moment Surjectivity

This module formalizes Section 4 of Marc Dymetman's paper:
differentiation under the integral sign for $Z_\lambda$ and $A(\lambda)$ on $\mathrm{int}(\Lambda)$,
Bregman divergence and three-point identities for exponential families, surjectivity of the moment
map onto $\mathrm{int}(\mathrm{conv}(\phi(Y)))$, and a concrete non-degenerate witness.

## Main declarations

- `Papers.arxiv_2604_28036.hasFDerivAt_partitionFn`,
  `Papers.arxiv_2604_28036.hasGradientAt_partitionFn`: derivative and gradient of $Z_\lambda$
  on $\mathrm{int}(\Lambda)$ via dominated convergence.
- `Papers.arxiv_2604_28036.hasGradientAt_logPartitionFn`,
  `Papers.arxiv_2604_28036.differentiableAt_logPartitionFn`,
  `Papers.arxiv_2604_28036.gradient_logPartitionFn_eq`: differentiability of $A(\lambda)$ on
  $\mathrm{int}(\Lambda)$ with $\nabla A(\lambda) = \mu_\lambda$.
- `Papers.arxiv_2604_28036.toReal_klDiv_expFamilyMeasure_eq_bregmanDiv`,
  `Papers.arxiv_2604_28036.bregmanDiv_three_point_identity`: within-family KL divergence as
  $B_A(\lambda_2, \lambda_1)$ and the three-point Bregman property.
- `Papers.arxiv_2604_28036.naturalParamSpace_eq_univ_of_bddRange`,
  `Papers.arxiv_2604_28036.naturalParamSpace_toMeasure_eq_univ_of_bddRange`: full domain
  $\Lambda = \mathbb{R}^d$ when $\phi$ has bounded range.
- `Papers.arxiv_2604_28036.surjective_expFamilyMoment_of_mem_interior_convexHull`,
  `Papers.arxiv_2604_28036.surjective_discreteMomentVec_of_mem_interior_convexHull`,
  `Papers.arxiv_2604_28036.exists_moment_matching_param_of_finite`,
  `Papers.arxiv_2604_28036.exists_iProjection_and_reverseIProjection_of_mem_interior_convexHull`:
  surjectivity onto $\mathrm{int}(\mathrm{conv}(\phi(Y)))$ via Carathéodory's theorem and
  coercivity, giving unconditional I-projection and reverse I-projection existence.
- `Papers.arxiv_2604_28036.strictConvexOn_logPartitionFn_of_injOn`,
  `Papers.arxiv_2604_28036.witnessBasePMF`, `Papers.arxiv_2604_28036.witnessStat`,
  `Papers.arxiv_2604_28036.witnessTargetMoment`,
  `Papers.arxiv_2604_28036.witness_strictConvexOn_logPartitionFn`: strict convexity under
  injective parametrization and a concrete 3-outcome, 2-dimensional witness.

## Source correspondence

- `exponential_families_identity.tex` (`arXiv:2604.28036v1`):
  - Section 3: `strictConvexOn_logPartitionFn_of_injOn`.
  - Subsection 4.1: `hasFDerivAt_partitionFn`,
    `hasGradientAt_partitionFn`, `hasGradientAt_logPartitionFn`, `differentiableAt_logPartitionFn`,
    `gradient_logPartitionFn_eq`.
  - Subsection 4.2:
    `toReal_klDiv_expFamilyMeasure_eq_bregmanDiv`, `bregmanDiv_three_point_identity`.
  - Subsection 4.3:
    `naturalParamSpace_eq_univ_of_bddRange`, `naturalParamSpace_toMeasure_eq_univ_of_bddRange`,
    `surjective_expFamilyMoment_of_mem_interior_convexHull`,
    `surjective_discreteMomentVec_of_mem_interior_convexHull`,
    `exists_moment_matching_param_of_finite`,
    `exists_iProjection_and_reverseIProjection_of_mem_interior_convexHull`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2604_28036

section GradientOfLogPartition

variable {Y : Type*} [MeasurableSpace Y] {d : ℕ}
variable {a : Measure Y} {φ : Y → EuclideanSpace ℝ (Fin d)}

private lemma norm_euclideanSpace_le_sum_abs (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ≤ ∑ j : Fin d, |v j| := by
  have hv : v = ∑ j : Fin d, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  calc ‖v‖ = ‖∑ j : Fin d, v j • EuclideanSpace.single j (1 : ℝ)‖ := by rw [← hv]
    _ ≤ ∑ j : Fin d, ‖v j • EuclideanSpace.single j (1 : ℝ)‖ := norm_sum_le _ _
    _ = ∑ j : Fin d, |v j| := Finset.sum_congr rfl fun j _ ↦ by simp [norm_smul, Real.norm_eq_abs]

private noncomputable def hypercubeCorner (lam : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (s : Fin d → Bool) : EuclideanSpace ℝ (Fin d) :=
  lam + ∑ j : Fin d, (if s j then 2 * r else -(2 * r)) • EuclideanSpace.single j (1 : ℝ)

private lemma dist_hypercubeCorner_le (lam : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (s : Fin d → Bool) : dist (hypercubeCorner lam r s) lam ≤ (d : ℝ) * (2 * r) := by
  rw [dist_eq_norm, hypercubeCorner, add_sub_cancel_left]
  calc ‖∑ j : Fin d, (if s j then 2 * r else -(2 * r)) • EuclideanSpace.single j (1 : ℝ)‖
      ≤ ∑ j : Fin d, ‖(if s j then 2 * r else -(2 * r)) • EuclideanSpace.single j (1 : ℝ)‖ :=
        norm_sum_le _ _
    _ = ∑ _j : Fin d, 2 * r := Finset.sum_congr rfl fun j _ ↦ by
        simp only [norm_smul, Real.norm_eq_abs, PiLp.norm_single, abs_one, mul_one]
        split_ifs <;> simp [abs_of_pos hr]
    _ = (d : ℝ) * (2 * r) := by simp

private lemma norm_mul_exp_le_sum_hypercubeCorners (lam lam' : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 < r) (hball : lam' ∈ Metric.ball lam r) (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ * Real.exp (inner ℝ lam' v) ≤
      r⁻¹ * ∑ s : Fin d → Bool, Real.exp (inner ℝ (hypercubeCorner lam r s) v) := by
  have hnorm_v : r * ‖v‖ ≤ ∑ j : Fin d, r * |v j| := by
    rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (norm_euclideanSpace_le_sum_abs v) hr.le
  have hdiff : inner ℝ (lam' - lam) v ≤ ∑ j : Fin d, r * |v j| := by
    have hdist : ‖lam' - lam‖ ≤ r := by rw [Metric.mem_ball, dist_eq_norm] at hball; exact hball.le
    exact (real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right hdist (norm_nonneg v)).trans hnorm_v)
  have hlin : r * ‖v‖ ≤ Real.exp (∑ j : Fin d, r * |v j|) :=
    (le_trans (by linarith) (Real.add_one_le_exp (r * ‖v‖))).trans (Real.exp_le_exp.mpr hnorm_v)
  let s₀ : Fin d → Bool := fun j ↦ decide (0 ≤ v j)
  have hcorner_inner : inner ℝ (hypercubeCorner lam r s₀) v =
      inner ℝ lam v + ∑ j : Fin d, 2 * r * |v j| := by
    rw [hypercubeCorner, inner_add_left, sum_inner]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real, EuclideanSpace.inner_single_left]
    by_cases hvj : 0 ≤ v j
    · simp [s₀, hvj, abs_of_nonneg hvj]
    · have hvj' : v j < 0 := not_le.mp hvj; simp [s₀, not_le.mpr hvj', abs_of_neg hvj']
  have hexp_le_sum : Real.exp (inner ℝ (hypercubeCorner lam r s₀) v) ≤
      ∑ s : Fin d → Bool, Real.exp (inner ℝ (hypercubeCorner lam r s) v) :=
    Finset.single_le_sum
      (f := fun s : Fin d → Bool ↦ Real.exp (inner ℝ (hypercubeCorner lam r s) v))
      (fun _ _ ↦ Real.exp_nonneg _) (Finset.mem_univ s₀)
  have hprod : (r * ‖v‖) * Real.exp (inner ℝ lam' v) ≤
      Real.exp (inner ℝ (hypercubeCorner lam r s₀) v) := by
    have hsplit : inner ℝ lam' v = inner ℝ lam v + inner ℝ (lam' - lam) v := by
      rw [← inner_add_left, add_sub_cancel]
    calc (r * ‖v‖) * Real.exp (inner ℝ lam' v)
        ≤ Real.exp (∑ j : Fin d, r * |v j|) *
            Real.exp (inner ℝ lam v + ∑ j : Fin d, r * |v j|) := by
          refine mul_le_mul hlin ?_ (Real.exp_nonneg _) (Real.exp_nonneg _)
          rw [hsplit]; exact Real.exp_le_exp.mpr (add_le_add_right hdiff _)
      _ = Real.exp (inner ℝ lam v + ∑ j : Fin d, 2 * r * |v j|) := by
          rw [← Real.exp_add]; congr 1
          have h2 : ∑ j : Fin d, 2 * r * |v j| =
              (∑ j : Fin d, r * |v j|) + ∑ j : Fin d, r * |v j| := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          linarith
      _ = Real.exp (inner ℝ (hypercubeCorner lam r s₀) v) := by rw [← hcorner_inner]
  calc ‖v‖ * Real.exp (inner ℝ lam' v)
      = r⁻¹ * ((r * ‖v‖) * Real.exp (inner ℝ lam' v)) := by
        rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
    _ ≤ r⁻¹ * ∑ s : Fin d → Bool, Real.exp (inner ℝ (hypercubeCorner lam r s) v) :=
        mul_le_mul_of_nonneg_left (hprod.trans hexp_le_sum) (inv_nonneg.mpr hr.le)

/-- Differentiating the partition function $Z_\lambda = \int e^{\langle \lambda, \phi(y) \rangle}
\, da(y)$ under the integral sign on $\mathrm{int}(\Lambda)$: for every
$\lambda \in \mathrm{interior}(\Lambda)$, the Fréchet derivative of $Z$ at $\lambda$ is the dual
functional of $\int e^{\langle \lambda, \phi(y) \rangle} \phi(y)\, da(y)$. -/
theorem hasFDerivAt_partitionFn {lam : EuclideanSpace ℝ (Fin d)}
    (hlam : lam ∈ interior (naturalParamSpace a φ)) :
    HasFDerivAt (partitionFn a φ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (∫ y, Real.exp (inner ℝ lam (φ y)) • φ y ∂a)) lam := by
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hlam)
  let r : ℝ := δ / (3 * ((d : ℝ) + 1))
  have hr_pos : 0 < r := by positivity
  have hr_lt_δ : r < δ := div_lt_self hδ_pos (by linarith [Nat.cast_nonneg (α := ℝ) d])
  have hcorner_mem : ∀ s : Fin d → Bool, hypercubeCorner lam r s ∈ naturalParamSpace a φ := fun s ↦
    hδ_sub (Metric.mem_ball.mpr ((dist_hypercubeCorner_le lam hr_pos s).trans_lt (by
      calc (d : ℝ) * (2 * (δ / (3 * ((d : ℝ) + 1))))
          = δ * (2 * (d : ℝ) / (3 * ((d : ℝ) + 1))) := by ring
        _ < δ * 1 := mul_lt_mul_of_pos_left
            ((div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) d])) hδ_pos
        _ = δ := mul_one δ)))
  let F : EuclideanSpace ℝ (Fin d) → Y → ℝ := fun lam' y ↦ Real.exp (inner ℝ lam' (φ y))
  let F' : EuclideanSpace ℝ (Fin d) → Y → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun lam' y ↦ Real.exp (inner ℝ lam' (φ y)) • innerSL ℝ (φ y)
  let bound : Y → ℝ :=
    fun y ↦ r⁻¹ * ∑ s : Fin d → Bool, Real.exp (inner ℝ (hypercubeCorner lam r s) (φ y))
  have hF_meas : ∀ᶠ lam' in 𝓝 lam, AEStronglyMeasurable (F lam') a :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds lam hr_pos) fun lam' hlam' ↦
      (mem_naturalParamSpace_iff.mp
        (hδ_sub (Metric.ball_subset_ball hr_lt_δ.le hlam'))).aestronglyMeasurable
  have hint_exp_phi : Integrable (fun y ↦ Real.exp (inner ℝ lam (φ y)) • φ y) a := by
    have h := integrable_expFamilyMeasure_of_mem_interior hlam
    rwa [expFamilyMeasure_def,
      integrable_tilted_iff (mem_naturalParamSpace_iff.mp (interior_subset hlam))] at h
  have hF'_eq : F' lam = fun y ↦ innerSL ℝ (Real.exp (inner ℝ lam (φ y)) • φ y) := by
    ext y v; simp [F']
  have hF'_meas : AEStronglyMeasurable (F' lam) a := by
    rw [hF'_eq]
    exact (innerSL ℝ).continuous.comp_aestronglyMeasurable hint_exp_phi.aestronglyMeasurable
  have h_bound : ∀ᵐ y ∂a, ∀ lam' ∈ Metric.ball lam r, ‖F' lam' y‖ ≤ bound y := by
    refine ae_of_all _ fun y lam' hlam' ↦ ?_
    have hop : ‖F' lam' y‖ ≤ ‖φ y‖ * Real.exp (inner ℝ lam' (φ y)) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
        rw [innerSL_apply_apply]; exact norm_inner_le_norm (φ y) v
    exact hop.trans (norm_mul_exp_le_sum_hypercubeCorners lam lam' hr_pos hlam' (φ y))
  have bound_integrable : Integrable bound a := by
    refine Integrable.const_mul ?_ r⁻¹
    have hsum : ∀ t : Finset (Fin d → Bool),
        Integrable (fun y ↦ ∑ s ∈ t, Real.exp (inner ℝ (hypercubeCorner lam r s) (φ y))) a := by
      intro t; induction t using Finset.induction_on with
      | empty => simp
      | @insert s t hs ih =>
        simp only [Finset.sum_insert hs]
        exact (mem_naturalParamSpace_iff.mp (hcorner_mem s)).add ih
    exact hsum Finset.univ
  have h_diff : ∀ᵐ y ∂a, ∀ lam' ∈ Metric.ball lam r, HasFDerivAt (F · y) (F' lam' y) lam' := by
    refine ae_of_all _ fun y lam' _ ↦ ?_
    have hlin : HasFDerivAt (fun x ↦ inner ℝ x (φ y)) (innerSL ℝ (φ y)) lam' := by
      have h1 : (fun x : EuclideanSpace ℝ (Fin d) ↦ inner ℝ x (φ y)) =
          fun x ↦ innerSL ℝ (φ y) x := by ext x; rw [innerSL_apply_apply, real_inner_comm]
      rw [h1]; exact (innerSL ℝ (φ y)).hasFDerivAt
    simpa [F, F'] using hlin.exp
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds lam hr_pos)
    hF_meas (mem_naturalParamSpace_iff.mp (interior_subset hlam)) hF'_meas
    h_bound bound_integrable h_diff
  have hint_eq : (∫ y, F' lam y ∂a) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (∫ y, Real.exp (inner ℝ lam (φ y)) • φ y ∂a) := by
    rw [hF'_eq, (innerSL ℝ).integral_comp_comm hint_exp_phi]
    ext v; rw [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, real_inner_comm]
  rwa [hint_eq] at hderiv

/-- Gradient of the partition function $Z_\lambda$ on $\mathrm{int}(\Lambda)$:
$\nabla Z_\lambda = \int e^{\langle \lambda, \phi(y) \rangle} \phi(y)\, da(y)$. -/
theorem hasGradientAt_partitionFn {lam : EuclideanSpace ℝ (Fin d)}
    (hlam : lam ∈ interior (naturalParamSpace a φ)) :
    HasGradientAt (partitionFn a φ) (∫ y, Real.exp (inner ℝ lam (φ y)) • φ y ∂a) lam :=
  hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_partitionFn hlam)

/-- Differentiability and gradient of the log-partition function $A(\lambda) = \log Z_\lambda$
on $\mathrm{int}(\Lambda)$ (Remark `\ref{rem:gradient}`): $\nabla A(\lambda) = \mu_\lambda$. -/
theorem hasGradientAt_logPartitionFn [NeZero a] {lam : EuclideanSpace ℝ (Fin d)}
    (hlam : lam ∈ interior (naturalParamSpace a φ)) :
    HasGradientAt (logPartitionFn a φ) (expFamilyMoment a φ lam) lam := by
  have hZ_pos : 0 < partitionFn a φ lam := partitionFn_pos (interior_subset hlam)
  have hlog_grad : HasGradientAt (logPartitionFn a φ)
      ((partitionFn a φ lam)⁻¹ • ∫ y, Real.exp (inner ℝ lam (φ y)) • φ y ∂a) lam := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    exact (hasFDerivAt_partitionFn hlam).log hZ_pos.ne'
  have hmoment_eq : (partitionFn a φ lam)⁻¹ • ∫ y, Real.exp (inner ℝ lam (φ y)) • φ y ∂a =
      expFamilyMoment a φ lam := by
    rw [expFamilyMoment_def, momentVec_def, expFamilyMeasure_def, integral_tilted,
      ← partitionFn_def, ← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
    rw [div_eq_inv_mul, mul_smul, smul_comm]
  rwa [hmoment_eq] at hlog_grad

/-- The log-partition function $A(\lambda)$ is differentiable at every
$\lambda \in \mathrm{interior}(\Lambda)$. -/
theorem differentiableAt_logPartitionFn [NeZero a] {lam : EuclideanSpace ℝ (Fin d)}
    (hlam : lam ∈ interior (naturalParamSpace a φ)) :
    DifferentiableAt ℝ (logPartitionFn a φ) lam :=
  (hasGradientAt_logPartitionFn hlam).differentiableAt

/-- Explicit formula $\nabla A(\lambda) = \mu_\lambda$ for $\lambda \in \mathrm{interior}(\Lambda)$
(Remark `\ref{rem:gradient}`). -/
theorem gradient_logPartitionFn_eq [NeZero a] {lam : EuclideanSpace ℝ (Fin d)}
    (hlam : lam ∈ interior (naturalParamSpace a φ)) :
    gradient (logPartitionFn a φ) lam = expFamilyMoment a φ lam :=
  (hasGradientAt_logPartitionFn hlam).gradient

end GradientOfLogPartition

section BregmanDivergence

variable {Y : Type*} [MeasurableSpace Y] {d : ℕ}
variable {a : Measure Y} {φ : Y → EuclideanSpace ℝ (Fin d)}

/-- **Bregman divergence representation of within-family KL divergence**
(Equation `\eqref{eq:bregman}`): for $\lambda_1 \in \mathrm{int}(\Lambda)$ and
$\lambda_2 \in \Lambda$, $\mathrm{KL}(p_{\lambda_1} \,\|\, p_{\lambda_2}) = B_A(\lambda_2,
\lambda_1)$. -/
theorem toReal_klDiv_expFamilyMeasure_eq_bregmanDiv [NeZero a]
    {lam₁ lam₂ : EuclideanSpace ℝ (Fin d)}
    (hlam₁ : lam₁ ∈ interior (naturalParamSpace a φ))
    (hlam₂ : lam₂ ∈ naturalParamSpace a φ) :
    (InformationTheory.klDiv (expFamilyMeasure a φ lam₁)
        (expFamilyMeasure a φ lam₂)).toReal =
      bregmanDiv (logPartitionFn a φ) lam₂ lam₁ := by
  rw [toReal_klDiv_expFamilyMeasure (interior_subset hlam₁) hlam₂
      (integrable_expFamilyMeasure_of_mem_interior hlam₁),
    bregmanDiv_def, gradient_logPartitionFn_eq hlam₁]
  have hcomm : inner ℝ (expFamilyMoment a φ lam₁) (lam₁ - lam₂) =
      -inner ℝ (expFamilyMoment a φ lam₁) (lam₂ - lam₁) := by rw [← inner_neg_right, neg_sub]
  rw [hcomm]; ring

/-- **Three-point property of the Bregman divergence** of $A(\lambda)$
(Remark `\ref{rem:bregman_threepoint}`): for $\lambda_0, \lambda_1 \in \mathrm{int}(\Lambda)$ and
$\lambda_2 \in \Lambda$,
$B_A(\lambda_2, \lambda_0) = B_A(\lambda_1, \lambda_0) + B_A(\lambda_2, \lambda_1) +
\langle \nabla A(\lambda_0) - \nabla A(\lambda_1), \lambda_1 - \lambda_2 \rangle$. -/
theorem bregmanDiv_three_point_identity [NeZero a]
    {lam₀ lam₁ lam₂ : EuclideanSpace ℝ (Fin d)}
    (hlam₀ : lam₀ ∈ interior (naturalParamSpace a φ))
    (hlam₁ : lam₁ ∈ interior (naturalParamSpace a φ))
    (hlam₂ : lam₂ ∈ naturalParamSpace a φ) :
    bregmanDiv (logPartitionFn a φ) lam₂ lam₀ =
      bregmanDiv (logPartitionFn a φ) lam₁ lam₀ +
        bregmanDiv (logPartitionFn a φ) lam₂ lam₁ +
        inner ℝ (gradient (logPartitionFn a φ) lam₀ - gradient (logPartitionFn a φ) lam₁)
          (lam₁ - lam₂) := by
  let : IsProbabilityMeasure (expFamilyMeasure a φ lam₀) :=
    isProbabilityMeasure_expFamilyMeasure (interior_subset hlam₀)
  have hμ₀ := integrable_expFamilyMeasure_of_mem_interior hlam₀
  have h3 := generalized_three_point_identity (interior_subset hlam₁) hlam₂
    (integrable_expFamilyMeasure_of_mem_interior hlam₁) hμ₀
    (Or.inl (klDiv_expFamilyMeasure_ne_top (interior_subset hlam₀) (interior_subset hlam₁) hμ₀))
  rwa [toReal_klDiv_expFamilyMeasure_eq_bregmanDiv hlam₀ hlam₂,
    toReal_klDiv_expFamilyMeasure_eq_bregmanDiv hlam₀ (interior_subset hlam₁),
    toReal_klDiv_expFamilyMeasure_eq_bregmanDiv hlam₁ hlam₂,
    ← expFamilyMoment_def, ← gradient_logPartitionFn_eq hlam₀,
    ← gradient_logPartitionFn_eq hlam₁] at h3

end BregmanDivergence

section MomentSurjectivity

variable {Y : Type*} {d : ℕ}

/-- When the base measure $a$ is finite and $\phi$ is measurable with bounded range, the natural
parameter space $\Lambda$ is all of $\mathbb{R}^d$ (Section 4.3). -/
theorem naturalParamSpace_eq_univ_of_bddRange [MeasurableSpace Y] {a : Measure Y}
    [IsFiniteMeasure a] {φ : Y → EuclideanSpace ℝ (Fin d)}
    (hmeas : AEStronglyMeasurable φ a) (hbdd : Bornology.IsBounded (Set.range φ)) :
    naturalParamSpace a φ = Set.univ := by
  ext lam; simp only [mem_naturalParamSpace_iff, Set.mem_univ, iff_true]
  obtain ⟨C, _, hC⟩ := hbdd.exists_pos_norm_le
  have hexp_meas : AEStronglyMeasurable (fun y ↦ Real.exp (inner ℝ lam (φ y))) a :=
    ((innerSL ℝ lam).continuous.comp_aestronglyMeasurable
      hmeas).aemeasurable.exp.aestronglyMeasurable
  refine Integrable.mono' (integrable_const (Real.exp (‖lam‖ * C))) hexp_meas
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
  exact (real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (hC (φ y) (Set.mem_range_self y)) (norm_nonneg lam))

/-- Countable-space specialization of `naturalParamSpace_eq_univ_of_bddRange` for a `PMF`. -/
theorem naturalParamSpace_toMeasure_eq_univ_of_bddRange [Countable Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (a : PMF Y) {φ : Y → EuclideanSpace ℝ (Fin d)}
    (hbdd : Bornology.IsBounded (Set.range φ)) :
    naturalParamSpace a.toMeasure φ = Set.univ := by
  let : MeasurableSpace (EuclideanSpace ℝ (Fin d)) := borel _
  have : OpensMeasurableSpace (EuclideanSpace ℝ (Fin d)) := ⟨le_rfl⟩
  exact naturalParamSpace_eq_univ_of_bddRange
    (Measurable.aestronglyMeasurable fun _ _ ↦ MeasurableSet.of_discrete) hbdd

private lemma exists_finset_closedBall_subset_convexHull_image (hd : 0 < d)
    {φ : Y → EuclideanSpace ℝ (Fin d)} {μ : EuclideanSpace ℝ (Fin d)}
    (hμ : μ ∈ interior (convexHull ℝ (Set.range φ))) :
    ∃ (S : Finset Y) (r : ℝ), 0 < r ∧
      Metric.closedBall μ r ⊆ convexHull ℝ (φ '' (S : Set Y)) := by
  classical
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hμ)
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun j ↦ EuclideanSpace.single j (1 : ℝ)
  let pPos : Fin d → EuclideanSpace ℝ (Fin d) := fun j ↦ μ + (δ / 2) • e j
  let pNeg : Fin d → EuclideanSpace ℝ (Fin d) := fun j ↦ μ - (δ / 2) • e j
  have hpPos_mem : ∀ j : Fin d, pPos j ∈ convexHull ℝ (Set.range φ) := fun j ↦ hδ_ball (by
    rw [Metric.mem_ball, dist_eq_norm]
    simp [pPos, e, norm_smul, abs_of_pos hδ_pos, half_lt_self hδ_pos])
  have hpNeg_mem : ∀ j : Fin d, pNeg j ∈ convexHull ℝ (Set.range φ) := fun j ↦ hδ_ball (by
    rw [Metric.mem_ball, dist_eq_norm]
    simp [pNeg, e, norm_smul, abs_of_pos hδ_pos, half_lt_self hδ_pos])
  have hex_finset : ∀ x ∈ convexHull ℝ (Set.range φ),
      ∃ Sx : Finset Y, x ∈ convexHull ℝ (φ '' (Sx : Set Y)) := by
    intro x hx; rw [convexHull_eq_union_convexHull_finite_subsets] at hx
    simp only [Set.mem_iUnion, exists_prop] at hx; obtain ⟨T, hT_sub, hxT⟩ := hx
    choose g hg using fun v (hv : v ∈ T) ↦ hT_sub hv
    refine ⟨T.attach.image (fun v ↦ g v.1 v.2), convexHull_mono (fun v hv ↦ ?_) hxT⟩
    exact ⟨g v hv, Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩), hg v hv⟩
  choose SPos hSPos using fun j : Fin d ↦ hex_finset (pPos j) (hpPos_mem j)
  choose SNeg hSNeg using fun j : Fin d ↦ hex_finset (pNeg j) (hpNeg_mem j)
  let S : Finset Y := Finset.univ.biUnion SPos ∪ Finset.univ.biUnion SNeg
  have hS_pos : ∀ j : Fin d, pPos j ∈ convexHull ℝ (φ '' (S : Set Y)) := fun j ↦
    convexHull_mono (Set.image_mono fun y hy ↦ by
      simp only [S, Finset.mem_coe, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact Or.inl ⟨j, hy⟩) (hSPos j)
  have hS_neg : ∀ j : Fin d, pNeg j ∈ convexHull ℝ (φ '' (S : Set Y)) := fun j ↦
    convexHull_mono (Set.image_mono fun y hy ↦ by
      simp only [S, Finset.mem_coe, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact Or.inr ⟨j, hy⟩) (hSNeg j)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let r : ℝ := δ / (2 * (d : ℝ))
  refine ⟨S, r, by positivity, fun z hz ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  let wPos : Fin d → ℝ := fun j ↦ 1 / (2 * (d : ℝ)) + (z j - μ j) / δ
  let wNeg : Fin d → ℝ := fun j ↦ 1 / (2 * (d : ℝ)) - (z j - μ j) / δ
  have hw_nonneg : ∀ j : Fin d, 0 ≤ wPos j ∧ 0 ≤ wNeg j := by
    intro j
    have hcoord : |z j - μ j| ≤ r := calc
      |z j - μ j| = ‖(z - μ) j‖ := by simp [Real.norm_eq_abs]
      _ ≤ ‖z - μ‖ := PiLp.norm_apply_le _ j
      _ ≤ r := hz
    have hdiv : |(z j - μ j) / δ| ≤ 1 / (2 * (d : ℝ)) := by
      rw [abs_div, abs_of_pos hδ_pos, div_le_iff₀ hδ_pos]
      linarith [show δ / (2 * (d : ℝ)) = 1 / (2 * (d : ℝ)) * δ by ring]
    obtain ⟨hlo, hhi⟩ := abs_le.mp hdiv
    exact ⟨by linarith, by linarith⟩
  have hw_sum : ∑ j : Fin d, (wPos j + wNeg j) = 1 := by
    have h1 : ∀ j : Fin d, wPos j + wNeg j = 1 / (d : ℝ) := fun j ↦ by simp [wPos, wNeg]; ring
    simp [h1, mul_inv_cancel₀ hd_pos.ne']
  have hz_eq : ∑ j : Fin d, (wPos j • pPos j + wNeg j • pNeg j) = z := by
    ext j
    have hterm : ∀ i : Fin d, (wPos i • pPos i + wNeg i • pNeg i) j =
        (1 / (d : ℝ)) * μ j + (if i = j then z j - μ j else 0) := by
      intro i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pPos, pNeg, e, PiLp.sub_apply,
        PiLp.single_apply]
      by_cases hij : i = j
      · subst hij; simp only [reduceIte, wPos, wNeg, mul_one]; field_simp; ring
      · have hji : j ≠ i := Ne.symm hij
        simp only [hij, hji, reduceIte, wPos, wNeg, mul_zero, add_zero, sub_zero]; ring
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_congr rfl fun i _ ↦ hterm i]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, reduceIte, one_div]
    rw [mul_inv_cancel_left₀ hd_pos.ne']; ring
  rw [← hz_eq]
  have hcomb := (convex_convexHull ℝ (φ '' (S : Set Y))).sum_mem (t := Finset.univ)
    (w := fun p : Fin d × Bool ↦ if p.2 then wPos p.1 else wNeg p.1)
    (z := fun p : Fin d × Bool ↦ if p.2 then pPos p.1 else pNeg p.1)
    (fun p _ ↦ by cases p.2 <;> simp [(hw_nonneg p.1).1, (hw_nonneg p.1).2])
    (by rw [Fintype.sum_prod_type]; simp [hw_sum])
    (fun p _ ↦ by cases p.2 <;> simp [hS_pos p.1, hS_neg p.1])
  rw [Fintype.sum_prod_type] at hcomb; simpa [Fintype.sum_bool] using hcomb

private lemma exists_support_inner_ge_of_closedBall_subset
    {S : Finset Y} {φ : Y → EuclideanSpace ℝ (Fin d)} {μ u : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hr : 0 < r) (hu : ‖u‖ = 1)
    (hball : Metric.closedBall μ r ⊆ convexHull ℝ (φ '' (S : Set Y))) :
    ∃ y ∈ S, inner ℝ u μ + r ≤ inner ℝ u (φ y) := by
  classical
  have hz_mem : μ + r • u ∈ convexHull ℝ (φ '' (S : Set Y)) := hball (by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hu,
      mul_one]
    exact (abs_of_pos hr).le)
  have himg : φ '' (S : Set Y) = (S.image φ : Set (EuclideanSpace ℝ (Fin d))) := by ext x; simp
  rw [himg, Finset.convexHull_eq] at hz_mem
  obtain ⟨w, hw_nonneg, hw_sum, hw_comb⟩ := hz_mem
  have hex_pos : ∃ x₀ ∈ S.image φ, 0 < w x₀ := by
    by_contra hno; push Not at hno
    have hzero : ∑ x ∈ S.image φ, w x = 0 :=
      Finset.sum_eq_zero fun x hx ↦ le_antisymm (hno x hx) (hw_nonneg x hx)
    linarith
  obtain ⟨x₀, hx₀_mem, hwx₀⟩ := hex_pos
  by_contra hall; push Not at hall
  have hall_x : ∀ x ∈ S.image φ, inner ℝ u x < inner ℝ u μ + r := by
    intro x hx; obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp hx; exact hall y hyS
  have hlt : ∑ x ∈ S.image φ, w x * inner ℝ u x <
      ∑ x ∈ S.image φ, w x * (inner ℝ u μ + r) :=
    Finset.sum_lt_sum
      (fun x hx ↦ mul_le_mul_of_nonneg_left (hall_x x hx).le (hw_nonneg x hx))
      ⟨x₀, hx₀_mem, mul_lt_mul_of_pos_left (hall_x x₀ hx₀_mem) hwx₀⟩
  have hlhs : ∑ x ∈ S.image φ, w x * inner ℝ u x = inner ℝ u μ + r := by
    have hinner_comb : inner ℝ u (∑ x ∈ S.image φ, w x • x) = inner ℝ u (μ + r • u) := by
      rw [Finset.centerMass_eq_of_sum_1 _ id hw_sum] at hw_comb; simp only [id] at hw_comb
      rw [hw_comb]
    rw [inner_sum] at hinner_comb; simp only [inner_smul_right] at hinner_comb
    rw [hinner_comb, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hu]; ring
  rw [← Finset.sum_mul, hw_sum, one_mul, hlhs] at hlt; exact lt_irrefl _ hlt

/-- **Surjectivity of the moment map** (Proposition `\ref{prop:surjectivity}`): on a finite or
countably infinite sample space $Y$ with strictly positive base distribution $a(y) > 0$ and
$\Lambda = \mathbb{R}^d$, for every $\mu \in \mathrm{int}(\mathrm{conv}(\phi(Y)))$ there exists
$\lambda^* \in \mathbb{R}^d$ such that $\mu_{\lambda^*} = \mu$. -/
theorem surjective_expFamilyMoment_of_mem_interior_convexHull [Countable Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {a : PMF Y} (ha : ∀ y, 0 < a y)
    {φ : Y → EuclideanSpace ℝ (Fin d)} (hΛ : naturalParamSpace a.toMeasure φ = Set.univ)
    {μ : EuclideanSpace ℝ (Fin d)} (hμ : μ ∈ interior (convexHull ℝ (Set.range φ))) :
    ∃ lamStar : EuclideanSpace ℝ (Fin d), expFamilyMoment a.toMeasure φ lamStar = μ := by
  by_cases hd : d = 0
  · subst hd; exact ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨S, r, hr_pos, hball⟩ :=
    exists_finset_closedBall_subset_convexHull_image (Nat.pos_of_ne_zero hd) hμ
  have hS_ne : S.Nonempty := by
    have hμ_mem := hball (Metric.mem_closedBall_self hr_pos.le)
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hμ_mem
  let C : ℝ := S.inf' hS_ne (fun y ↦ Real.log (a y).toReal)
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun lam ↦ logPartitionFn a.toMeasure φ lam - inner ℝ lam μ
  have hcoercive : ∀ lam : EuclideanSpace ℝ (Fin d), r * ‖lam‖ + C ≤ f lam := by
    intro lam
    by_cases hlam0 : lam = 0
    · subst hlam0
      simp only [f, logPartitionFn_zero, norm_zero, mul_zero, zero_add, inner_zero_left, sub_zero]
      obtain ⟨y₀, hy₀⟩ := hS_ne
      have hay₀ : 0 < (a y₀).toReal := ENNReal.toReal_pos (ha y₀).ne' (PMF.apply_ne_top a y₀)
      have ha_le_one : (a y₀).toReal ≤ 1 :=
        (ENNReal.toReal_le_toReal (PMF.apply_ne_top a y₀) ENNReal.one_ne_top).mpr
          (PMF.coe_le_one a y₀)
      exact (Finset.inf'_le _ hy₀).trans (Real.log_nonpos hay₀.le ha_le_one)
    · have hnorm_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam0
      let u : EuclideanSpace ℝ (Fin d) := ‖lam‖⁻¹ • lam
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
          inv_mul_cancel₀ hnorm_pos.ne']
      obtain ⟨y₀, hy₀S, hy₀_ineq⟩ := exists_support_inner_ge_of_closedBall_subset hr_pos hu hball
      have hinner_lam : inner ℝ lam μ + r * ‖lam‖ ≤ inner ℝ lam (φ y₀) := by
        have hmul := mul_le_mul_of_nonneg_left hy₀_ineq hnorm_pos.le
        have hlam_u : ‖lam‖ • u = lam := smul_inv_smul₀ hnorm_pos.ne' lam
        rw [mul_add, ← real_inner_smul_left, ← real_inner_smul_left, hlam_u] at hmul; linarith
      have hlam_mem : lam ∈ naturalParamSpace a.toMeasure φ := by simp [hΛ]
      have hsum : Summable (fun y ↦ (a y).toReal * Real.exp (inner ℝ lam (φ y))) := by
        have hmeas_eq : a.toMeasure = Measure.sum fun y : Y ↦ a y • Measure.dirac y := by
          ext s hs; rw [a.toMeasure_apply hs, Measure.sum_apply _ hs]; congr with y
          rw [smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]; by_cases hy : y ∈ s <;> simp [hy]
        have hint : Integrable (fun y ↦ Real.exp (inner ℝ lam (φ y)))
            (Measure.sum fun y : Y ↦ a y • Measure.dirac y) :=
          hmeas_eq ▸ mem_naturalParamSpace_iff.mp hlam_mem
        simpa [Real.norm_of_nonneg (Real.exp_nonneg _)] using hint.summable_of_dirac
      have hterm_le : (a y₀).toReal * Real.exp (inner ℝ lam (φ y₀)) ≤
          partitionFn a.toMeasure φ lam := by
        rw [partitionFn_toMeasure, discretePartitionFn_def]
        exact hsum.le_tsum y₀ (fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_nonneg _))
      have hay₀_pos : 0 < (a y₀).toReal := ENNReal.toReal_pos (ha y₀).ne' (PMF.apply_ne_top a y₀)
      have hlog_le : Real.log (a y₀).toReal + inner ℝ lam (φ y₀) ≤
          logPartitionFn a.toMeasure φ lam := by
        rw [logPartitionFn_def, ← Real.log_exp (inner ℝ lam (φ y₀)),
          ← Real.log_mul hay₀_pos.ne' (Real.exp_pos _).ne']
        exact Real.log_le_log (mul_pos hay₀_pos (Real.exp_pos _)) hterm_le
      have hC_le : C ≤ Real.log (a y₀).toReal := Finset.inf'_le _ hy₀S
      dsimp only [f]; linarith
  have hf_grad : ∀ lam : EuclideanSpace ℝ (Fin d),
      HasGradientAt f (expFamilyMoment a.toMeasure φ lam - μ) lam := by
    intro lam
    have hlam_int : lam ∈ interior (naturalParamSpace a.toMeasure φ) := by simp [hΛ]
    have hlin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ inner ℝ x μ)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) μ) lam := by
      have h1 : (fun x : EuclideanSpace ℝ (Fin d) ↦ inner ℝ x μ) =
          fun x ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) μ x := by
        ext x; rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
      rw [h1]; exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) μ).hasFDerivAt
    rw [hasGradientAt_iff_hasFDerivAt, map_sub]
    exact (hasGradientAt_logPartitionFn hlam_int).hasFDerivAt.sub hlin
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun l ↦ (hf_grad l).continuousAt
  let R : ℝ := max 1 ((f 0 - C + 1) / r)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨lamStar, _, hlamStar_min⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).exists_isMinOn
      (Metric.nonempty_closedBall.mpr hR_pos.le) hf_cont.continuousOn
  have hglobal_min : IsLocalMin f lamStar := by
    refine Filter.Eventually.of_forall fun lam ↦ ?_
    by_cases hmem : lam ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
    · exact hlamStar_min hmem
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hmem
      have hrR : f 0 - C + 1 ≤ r * R :=
        ((div_le_iff₀ hr_pos).mp (le_max_right _ _)).trans_eq (mul_comm _ _)
      have hlt : f lamStar < f lam := calc
        f lamStar ≤ f 0 := hlamStar_min (Metric.mem_closedBall_self hR_pos.le)
        _ < r * R + C := by linarith
        _ < r * ‖lam‖ + C := add_lt_add_left (mul_lt_mul_of_pos_left hmem hr_pos) C
        _ ≤ f lam := hcoercive lam
      exact hlt.le
  have hzero_vec : expFamilyMoment a.toMeasure φ lamStar - μ = 0 :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective
      (by simpa using hglobal_min.hasFDerivAt_eq_zero (hf_grad lamStar).hasFDerivAt)
  exact ⟨lamStar, sub_eq_zero.mp hzero_vec⟩

/-- Discrete `PMF` version of `surjective_expFamilyMoment_of_mem_interior_convexHull`. -/
theorem surjective_discreteMomentVec_of_mem_interior_convexHull [Countable Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {a : PMF Y} (ha : ∀ y, 0 < a y)
    {φ : Y → EuclideanSpace ℝ (Fin d)} (hΛ : naturalParamSpace a.toMeasure φ = Set.univ)
    {μ : EuclideanSpace ℝ (Fin d)} (hμ : μ ∈ interior (convexHull ℝ (Set.range φ))) :
    ∃ (lamStar : EuclideanSpace ℝ (Fin d))
      (hlam : lamStar ∈ naturalParamSpace a.toMeasure φ),
      discreteMomentVec φ (discreteExpFamilyPMF a φ lamStar hlam) = μ := by
  obtain ⟨lamStar, hmom⟩ := surjective_expFamilyMoment_of_mem_interior_convexHull ha hΛ hμ
  have hlam : lamStar ∈ naturalParamSpace a.toMeasure φ := by simp [hΛ]
  refine ⟨lamStar, hlam, ?_⟩
  have hint : Integrable φ (discreteExpFamilyPMF a φ lamStar hlam).toMeasure := by
    rw [toMeasure_discreteExpFamilyPMF]
    exact integrable_expFamilyMeasure_of_mem_interior (by simp [hΛ])
  rw [← momentVec_toMeasure hint, toMeasure_discreteExpFamilyPMF, ← expFamilyMoment_def, hmom]

/-- Unconditional existence of a moment-matching natural parameter on finite sample spaces $Y$
with strictly positive base distribution $a(y) > 0$ for every
$\mu \in \mathrm{int}(\mathrm{conv}(\phi(Y)))$ (Proposition `\ref{prop:surjectivity}`). -/
theorem exists_moment_matching_param_of_finite [Finite Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {a : PMF Y} (ha : ∀ y, 0 < a y)
    {φ : Y → EuclideanSpace ℝ (Fin d)} {μ : EuclideanSpace ℝ (Fin d)}
    (hμ : μ ∈ interior (convexHull ℝ (Set.range φ))) :
    ∃ (lamStar : EuclideanSpace ℝ (Fin d))
      (hlam : lamStar ∈ naturalParamSpace a.toMeasure φ),
      expFamilyMoment a.toMeasure φ lamStar = μ ∧
      discreteMomentVec φ (discreteExpFamilyPMF a φ lamStar hlam) = μ := by
  have hΛ : naturalParamSpace a.toMeasure φ = Set.univ := naturalParamSpace_eq_univ_of_finite a φ
  obtain ⟨lamStar, hlam, hdisc⟩ := surjective_discreteMomentVec_of_mem_interior_convexHull ha hΛ hμ
  refine ⟨lamStar, hlam, ?_, hdisc⟩
  have hint : Integrable φ (discreteExpFamilyPMF a φ lamStar hlam).toMeasure := Integrable.of_finite
  rw [expFamilyMoment_def, ← toMeasure_discreteExpFamilyPMF a φ lamStar hlam,
    momentVec_toMeasure hint, hdisc]

/-- Combined unconditional existence of the I-projection onto $\mathcal{M}_\mu$ and reverse
I-projection onto the exponential family for $\mu \in \mathrm{int}(\mathrm{conv}(\phi(Y)))$ when
$\Lambda = \mathbb{R}^d$ (Section 4.3). -/
theorem exists_iProjection_and_reverseIProjection_of_mem_interior_convexHull [Countable Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {a : PMF Y} (ha : ∀ y, 0 < a y)
    {φ : Y → EuclideanSpace ℝ (Fin d)} (hΛ : naturalParamSpace a.toMeasure φ = Set.univ)
    {μ : EuclideanSpace ℝ (Fin d)} (hμ : μ ∈ interior (convexHull ℝ (Set.range φ))) :
    ∃ lamStar : EuclideanSpace ℝ (Fin d),
      expFamilyMoment a.toMeasure φ lamStar = μ ∧
      (∀ q ∈ momentSlice φ μ, InformationTheory.klDiv q a.toMeasure ≠ ⊤ →
        (InformationTheory.klDiv (expFamilyMeasure a.toMeasure φ lamStar) a.toMeasure).toReal ≤
          (InformationTheory.klDiv q a.toMeasure).toReal) ∧
      (∀ q ∈ momentSlice φ μ, InformationTheory.klDiv q a.toMeasure ≠ ⊤ →
        ∀ lam : EuclideanSpace ℝ (Fin d),
          (InformationTheory.klDiv q (expFamilyMeasure a.toMeasure φ lamStar)).toReal ≤
            (InformationTheory.klDiv q (expFamilyMeasure a.toMeasure φ lam)).toReal) := by
  obtain ⟨lamStar, hmom⟩ := surjective_expFamilyMoment_of_mem_interior_convexHull ha hΛ hμ
  have hlamStar : lamStar ∈ naturalParamSpace a.toMeasure φ := by simp [hΛ]
  have hμStar : Integrable φ (expFamilyMeasure a.toMeasure φ lamStar) :=
    integrable_expFamilyMeasure_of_mem_interior (by simp [hΛ])
  let : IsProbabilityMeasure (expFamilyMeasure a.toMeasure φ lamStar) :=
    isProbabilityMeasure_expFamilyMeasure hlamStar
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ naturalParamSpace a.toMeasure φ :=
    zero_mem_naturalParamSpace a.toMeasure φ
  refine ⟨lamStar, hmom, ?_, ?_⟩
  · intro q ⟨_, hq_int, hq_mom⟩ hfin
    have h3 := generalized_three_point_identity hlamStar h0 hμStar hq_int
      (Or.inr (by simpa [expFamilyMeasure_zero] using hfin))
    rw [expFamilyMeasure_zero, hq_mom, hmom, sub_self, inner_zero_left, add_zero] at h3
    linarith [ENNReal.toReal_nonneg (a := InformationTheory.klDiv q
      (expFamilyMeasure a.toMeasure φ lamStar))]
  · intro q ⟨_, hq_int, hq_mom⟩ hfin lam
    have hlam : lam ∈ naturalParamSpace a.toMeasure φ := by simp [hΛ]
    have hfinStar := (klDiv_expFamilyMeasure_ne_top_iff h0 hlamStar hq_int).mp
      (by simpa [expFamilyMeasure_zero] using hfin)
    have h3 := generalized_three_point_identity hlamStar hlam hμStar hq_int (Or.inl hfinStar)
    rw [hq_mom, hmom, sub_self, inner_zero_left, add_zero] at h3
    linarith [ENNReal.toReal_nonneg (a := InformationTheory.klDiv
      (expFamilyMeasure a.toMeasure φ lamStar) (expFamilyMeasure a.toMeasure φ lam))]

end MomentSurjectivity

section StrictConvexityAndNonVacuity

/-- **Strict convexity of $A(\lambda)$ under injective parametrization**
(Section 3): whenever $\Lambda = \mathbb{R}^d$ and
$\lambda \mapsto p_\lambda$ is injective, $A(\lambda)$ is strictly convex on $\mathbb{R}^d$. -/
theorem strictConvexOn_logPartitionFn_of_injOn {Y : Type*} [MeasurableSpace Y] {d : ℕ}
    {a : Measure Y} [NeZero a] {φ : Y → EuclideanSpace ℝ (Fin d)}
    (hΛ : naturalParamSpace a φ = Set.univ)
    (hinj : Set.InjOn (expFamilyMeasure a φ) Set.univ) :
    StrictConvexOn ℝ Set.univ (logPartitionFn a φ) := by
  have hstrict_supp : ∀ x y : EuclideanSpace ℝ (Fin d), x ≠ y →
      logPartitionFn a φ x + inner ℝ (expFamilyMoment a φ x) (y - x) < logPartitionFn a φ y := by
    intro x y hxy
    have hx : x ∈ naturalParamSpace a φ := by simp [hΛ]
    have hy : y ∈ naturalParamSpace a φ := by simp [hΛ]
    have hμx : Integrable φ (expFamilyMeasure a φ x) :=
      integrable_expFamilyMeasure_of_mem_interior (by simp [hΛ])
    let : IsProbabilityMeasure (expFamilyMeasure a φ x) := isProbabilityMeasure_expFamilyMeasure hx
    let : IsProbabilityMeasure (expFamilyMeasure a φ y) := isProbabilityMeasure_expFamilyMeasure hy
    have hkl := toReal_klDiv_expFamilyMeasure hx hy hμx
    have hkl_ne_top := klDiv_expFamilyMeasure_ne_top hx hy hμx
    have hkl_pos : 0 < (InformationTheory.klDiv (expFamilyMeasure a φ x)
        (expFamilyMeasure a φ y)).toReal := by
      refine lt_of_le_of_ne ENNReal.toReal_nonneg fun heq ↦ hxy ?_
      rw [eq_comm, ENNReal.toReal_eq_zero_iff] at heq
      exact hinj (Set.mem_univ x) (Set.mem_univ y)
        (InformationTheory.klDiv_eq_zero_iff.mp (heq.resolve_right hkl_ne_top))
    have hcomm : inner ℝ (expFamilyMoment a φ x) (x - y) =
        -inner ℝ (expFamilyMoment a φ x) (y - x) := by rw [← inner_neg_right, neg_sub]
    rw [hcomm] at hkl; linarith
  refine ⟨convex_univ, fun x _ y _ hxy u v hu hv huv ↦ ?_⟩
  let z : EuclideanSpace ℝ (Fin d) := u • x + v • y
  have hzx : z ≠ x := fun heq ↦ by
    have hdiff : v • (y - x) = 0 := calc
      v • (y - x) = z - (u + v) • x := by dsimp only [z]; module
      _ = 0 := by rw [heq, huv, one_smul, sub_self]
    rcases smul_eq_zero.mp hdiff with hv0 | hyx
    · exact hv.ne' hv0
    · exact hxy (sub_eq_zero.mp hyx).symm
  have hzy : z ≠ y := fun heq ↦ by
    have hdiff : u • (x - y) = 0 := calc
      u • (x - y) = z - (u + v) • y := by dsimp only [z]; module
      _ = 0 := by rw [heq, huv, one_smul, sub_self]
    rcases smul_eq_zero.mp hdiff with hu0 | hxy'
    · exact hu.ne' hu0
    · exact hxy (sub_eq_zero.mp hxy')
  have hux := mul_lt_mul_of_pos_left (hstrict_supp z x hzx) hu
  have hvy := mul_lt_mul_of_pos_left (hstrict_supp z y hzy) hv
  have hvec : u • (x - z) + v • (y - z) = 0 := by
    calc u • (x - z) + v • (y - z) = (1 - (u + v)) • (u • x + v • y) := by dsimp only [z]; module
      _ = 0 := by rw [huv, sub_self, zero_smul]
  have hlin_zero : u * inner ℝ (expFamilyMoment a φ z) (x - z) +
      v * inner ℝ (expFamilyMoment a φ z) (y - z) = 0 := by
    rw [← inner_smul_right, ← inner_smul_right, ← inner_add_right, hvec, inner_zero_right]
  have hFz : u * logPartitionFn a φ z + v * logPartitionFn a φ z = logPartitionFn a φ z := by
    linear_combination huv * logPartitionFn a φ z
  dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith

/-- Non-uniform probability weights $(1/2, 1/4, 1/4)$ on `Fin 3`. -/
@[expose] noncomputable def witnessWeights : Fin 3 → ℝ≥0∞
  | 0 => ENNReal.ofReal (1 / 2) | 1 => ENNReal.ofReal (1 / 4) | 2 => ENNReal.ofReal (1 / 4)

/-- Concrete non-uniform base probability mass function on `Fin 3` with weights
$(1/2, 1/4, 1/4)$ for intended-domain non-vacuity verification. -/
@[expose] noncomputable def witnessBasePMF : PMF (Fin 3) :=
  PMF.ofFintype witnessWeights (by
    rw [Fin.sum_univ_three]; dsimp only [witnessWeights]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one]
    congr 1; norm_num)

@[simp] lemma witnessBasePMF_apply (y : Fin 3) : witnessBasePMF y = witnessWeights y :=
  PMF.ofFintype_apply _ y

/-- Concrete 2-dimensional sufficient statistic $\phi : \mathrm{Fin}\ 3 \to \mathbb{R}^2$
mapping $0 \mapsto (0, 0)$, $1 \mapsto (1, 0)$, $2 \mapsto (0, 1)$. -/
@[expose] noncomputable def witnessStat : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => 0 | 1 => EuclideanSpace.single 0 (1 : ℝ) | 2 => EuclideanSpace.single 1 (1 : ℝ)

/-- Concrete interior target moment $\mu = (1/3, 1/3) \in \mathrm{int}(\Delta_2)$ in the open
standard 2-simplex. -/
@[expose] noncomputable def witnessTargetMoment : EuclideanSpace ℝ (Fin 2) :=
  (1 / 3 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) + (1 / 3 : ℝ) • EuclideanSpace.single 1 (1 : ℝ)

/-- Positivity of the non-uniform witness base distribution at every outcome. -/
theorem witnessBasePMF_pos (y : Fin 3) : 0 < witnessBasePMF y := by
  fin_cases y <;> simp [witnessBasePMF_apply, witnessWeights]

/-- The natural parameter space of the 3-outcome, 2-dimensional witness is all of $\mathbb{R}^2$. -/
theorem witness_naturalParamSpace_eq_univ :
    naturalParamSpace witnessBasePMF.toMeasure witnessStat = Set.univ :=
  naturalParamSpace_eq_univ_of_finite witnessBasePMF witnessStat

/-- The target moment $(1/3, 1/3)$ lies in the topological interior of
$\mathrm{conv}(\phi(\mathrm{Fin}\ 3))$. -/
theorem witnessTargetMoment_mem_interior_convexHull :
    witnessTargetMoment ∈ interior (convexHull ℝ (Set.range witnessStat)) := by
  rw [mem_interior_iff_mem_nhds]
  refine Filter.mem_of_superset
    (Metric.ball_mem_nhds witnessTargetMoment (by norm_num : (0 : ℝ) < 1 / 12)) ?_
  intro x hx; rw [Metric.mem_ball, dist_eq_norm] at hx
  have hx0 : |x 0 - 1 / 3| < 1 / 12 := by
    have h0 : ‖(x - witnessTargetMoment) 0‖ ≤ ‖x - witnessTargetMoment‖ := PiLp.norm_apply_le _ 0
    simpa [witnessTargetMoment, Real.norm_eq_abs] using h0.trans_lt hx
  have hx1 : |x 1 - 1 / 3| < 1 / 12 := by
    have h1 : ‖(x - witnessTargetMoment) 1‖ ≤ ‖x - witnessTargetMoment‖ := PiLp.norm_apply_le _ 1
    simpa [witnessTargetMoment, Real.norm_eq_abs] using h1.trans_lt hx
  obtain ⟨hx0_lo, hx0_hi⟩ := abs_lt.mp hx0; obtain ⟨hx1_lo, hx1_hi⟩ := abs_lt.mp hx1
  let w : Fin 3 → ℝ := fun | 0 => 1 - x 0 - x 1 | 1 => x 0 | 2 => x 1
  have hw_nonneg : ∀ y : Fin 3, 0 ≤ w y := fun y ↦ by fin_cases y <;> dsimp only [w] <;> linarith
  have hw_sum : ∑ y : Fin 3, w y = 1 := by rw [Fin.sum_univ_three]; dsimp only [w]; ring
  have hx_comb : ∑ y : Fin 3, w y • witnessStat y = x := by
    rw [Fin.sum_univ_three]; ext i; fin_cases i <;> simp [w, witnessStat]
  rw [← hx_comb]
  exact (convex_convexHull ℝ (Set.range witnessStat)).sum_mem (fun y _ ↦ hw_nonneg y) hw_sum
    (fun y _ ↦ subset_convexHull ℝ (Set.range witnessStat) (Set.mem_range_self y))

/-- Injectivity of the exponential family parametrization $p_\lambda$ on $\mathbb{R}^2$ for the
concrete witness. -/
theorem witness_expFamilyMeasure_injOn :
    Set.InjOn (expFamilyMeasure witnessBasePMF.toMeasure witnessStat) Set.univ := by
  intro lam₁ _ lam₂ _ hmeas_eq
  have hΛ : ∀ lam, lam ∈ naturalParamSpace witnessBasePMF.toMeasure witnessStat :=
    fun _ ↦ by simp [witness_naturalParamSpace_eq_univ]
  have hpmf_eq : discreteExpFamilyPMF witnessBasePMF witnessStat lam₁ (hΛ lam₁) =
      discreteExpFamilyPMF witnessBasePMF witnessStat lam₂ (hΛ lam₂) := by
    rw [← PMF.toMeasure_inj, toMeasure_discreteExpFamilyPMF, toMeasure_discreteExpFamilyPMF]
    exact hmeas_eq
  have happly := fun y : Fin 3 ↦ congrArg (fun q : PMF (Fin 3) ↦ (q y).toReal) hpmf_eq
  have h0 := happly 0; have h1 := happly 1; have h2 := happly 2
  rw [discreteExpFamilyPMF_apply, discreteExpFamilyPMF_apply] at h0 h1 h2
  have hZ1_pos : 0 < discretePartitionFn witnessBasePMF witnessStat lam₁ :=
    partitionFn_toMeasure witnessBasePMF witnessStat lam₁ ▸ partitionFn_pos (hΛ lam₁)
  have hZ2_pos : 0 < discretePartitionFn witnessBasePMF witnessStat lam₂ :=
    partitionFn_toMeasure witnessBasePMF witnessStat lam₂ ▸ partitionFn_pos (hΛ lam₂)
  have hw0 : (witnessBasePMF 0).toReal = 1 / 2 := by simp [witnessBasePMF_apply, witnessWeights]
  have hw1 : (witnessBasePMF 1).toReal = 1 / 4 := by simp [witnessBasePMF_apply, witnessWeights]
  have hw2 : (witnessBasePMF 2).toReal = 1 / 4 := by simp [witnessBasePMF_apply, witnessWeights]
  have hi0 : ∀ lam, inner ℝ lam (witnessStat 0) = 0 := fun _ ↦ by simp [witnessStat]
  have hi1 : ∀ lam, inner ℝ lam (witnessStat 1) = lam 0 :=
    fun _ ↦ by simp [witnessStat, EuclideanSpace.inner_single_right]
  have hi2 : ∀ lam, inner ℝ lam (witnessStat 2) = lam 1 :=
    fun _ ↦ by simp [witnessStat, EuclideanSpace.inner_single_right]
  rw [hw0, hi0, hi0, Real.exp_zero] at h0
  have hZ_eq : discretePartitionFn witnessBasePMF witnessStat lam₁ =
      discretePartitionFn witnessBasePMF witnessStat lam₂ := by field_simp at h0; linarith
  rw [hw1, hi1, hi1, hZ_eq] at h1; rw [hw2, hi2, hi2, hZ_eq] at h2
  have hexp0 : Real.exp (lam₁ 0) = Real.exp (lam₂ 0) := by field_simp at h1; linarith
  have hexp1 : Real.exp (lam₁ 1) = Real.exp (lam₂ 1) := by field_simp at h2; linarith
  ext i; fin_cases i <;> [exact Real.exp_injective hexp0; exact Real.exp_injective hexp1]

/-- Strict convexity of $A(\lambda)$ on $\mathbb{R}^2$ for the non-uniform 3-outcome witness. -/
theorem witness_strictConvexOn_logPartitionFn :
    StrictConvexOn ℝ Set.univ (logPartitionFn witnessBasePMF.toMeasure witnessStat) :=
  strictConvexOn_logPartitionFn_of_injOn
    witness_naturalParamSpace_eq_univ witness_expFamilyMeasure_injOn

end StrictConvexityAndNonVacuity

end Papers.arxiv_2604_28036
