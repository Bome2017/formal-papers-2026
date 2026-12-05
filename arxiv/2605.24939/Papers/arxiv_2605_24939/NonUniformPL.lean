module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyue Chen, David Šiška, Lukasz Szpruch,
   "Global linear convergence of entropy-regularized softmax policy gradient beyond tabular
   MDPs", arXiv:2605.24939 (v1), https://arxiv.org/abs/2605.24939v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_24939.DPP
public import Papers.arxiv_2605_24939.EigenvalueInterlacing
public import Papers.arxiv_2605_24939.Gradient

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Non-Uniform PŁ Inequalities for Regularized Log-Linear Policy Gradient

Optimal parameters under `QRealizability`, proximal log-density radius `plLogRadius`, the
gradient-FIM factorization `objGrad_eq_fimRho_mulVec`, affine and simplex quadratic value-gap
bounds, unconditional occupancy absolute continuity `occupancyMeasure_softmax_ac`, the §2
non-uniform PŁ theorem `nonUniform_PL_ineq`, occupancy-weighted explicit PŁ constants, and
appendix PŁ inequalities for `arXiv:2605.24939v1`.

## Main declarations

- `Papers.arxiv_2605_24939.exists_optimalParam_of_qRealizability`: existence and uniqueness of
  the optimal parameter `θStar` under `QRealizability`.
- `Papers.arxiv_2605_24939.plLogRadius`,
  `Papers.arxiv_2605_24939.norm_proximalLogit_le_plLogRadius`,
  `Papers.arxiv_2605_24939.exists_proximalParam_le`: effective log-density radius and proximal
  parameter realization.
- `Papers.arxiv_2605_24939.objGrad_eq_fimRho_mulVec`,
  `Papers.arxiv_2605_24939.norm_objGrad_ge_affine`,
  `Papers.arxiv_2605_24939.norm_objGrad_ge_simplex`: gradient-FIM factorization and gradient
  lower bounds.
- `Papers.arxiv_2605_24939.valueGap_le_norm_sq_affine`,
  `Papers.arxiv_2605_24939.valueGap_le_norm_sq_simplex`: quadratic value-gap upper bounds.
- `Papers.arxiv_2605_24939.occupancyMeasure_softmax_ac`,
  `Papers.arxiv_2605_24939.nonUniform_PL_ineq`,
  `Papers.arxiv_2605_24939.nonUniform_PL_ineq_of_paramBall`: absolute continuity of occupancy
  measures and the §2 non-uniform PŁ inequality.
- `Papers.arxiv_2605_24939.plConstAffineOcc`,
  `Papers.arxiv_2605_24939.nonUniform_PL_affine_occ`,
  `Papers.arxiv_2605_24939.plConstSimplexOcc`,
  `Papers.arxiv_2605_24939.nonUniform_PL_simplex_occ`,
  `Papers.arxiv_2605_24939.one_le_of_probMeasure_le_smul`,
  `Papers.arxiv_2605_24939.nonUniform_PL_appendix_affine`,
  `Papers.arxiv_2605_24939.nonUniform_PL_appendix_simplex`: occupancy-weighted and appendix
  explicit PŁ inequalities.

## Source correspondence

Corresponds to `log_lin_conv_arxiv.tex` (`arXiv:2605.24939v1`):
- Theorem (`\label{thm:main: non-uniform_PL_ineq}`, `L310–322`, `L1078–1193`):
  `nonUniform_PL_ineq`, `nonUniform_PL_appendix_affine`, `nonUniform_PL_appendix_simplex`.
- Equations (`\label{eq:grad_for_PL}`, `L1123–1129`,
  `L1144–1150`): `objGrad_eq_fimRho_mulVec` and occupancy lower bounds.

## Formalization Notes

None beyond standard Lean conventions; formalized under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2605_24939

/-! ### Optimal Parameter under `QRealizability` -/

section OptimalParam

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {p : ℕ}

private lemma featureScore_eq_of_inner_eq (g : S × A → EuclideanSpace ℝ (Fin p))
    (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (θ : EuclideanSpace ℝ (Fin p))
    (f : BoundedBorelMap (S × A) ℝ) (hf : ∀ s a, ⟪θ, g (s, a)⟫_ℝ = f (s, a)) :
    featureScore g hg hg_bdd θ = f := by
  ext ⟨s, a⟩
  rw [featureScore_apply, hf s a]

/-- Under `QRealizability` and `0 < τ`, there exists a unique optimal parameter `θStar`
satisfying `⟪θStar, g(s, a)⟫ = -τ⁻¹ * Q^*(s, a)` and `optimalPolicy = piTheta ... θStar`. -/
theorem exists_optimalParam_of_qRealizability
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ)
    (μ : Measure A) [IsProbabilityMeasure μ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (hQ : QRealizability P c γ τ hγ₀ hγ₁ μ g) :
    ∃! θStar : EuclideanSpace ℝ (Fin p),
      (∀ s a, ⟪θStar, g (s, a)⟫_ℝ = -τ⁻¹ * optimalQFun P c γ τ hγ₀ hγ₁ hτ μ (s, a)) ∧
        optimalPolicy P c γ τ hγ₀ hγ₁ hτ μ = piTheta μ g hg hg_bdd θStar := by
  rw [qRealizability_def] at hQ
  obtain ⟨θStar, hθStar, huniq⟩ := hQ (-(τ⁻¹) • optimalQFun P c γ τ hγ₀ hγ₁ hτ μ)
  have hQeq : ∀ s a, ⟪θStar, g (s, a)⟫_ℝ =
      -τ⁻¹ * optimalQFun P c γ τ hγ₀ hγ₁ hτ μ (s, a) := by
    intro s a
    rw [optimalQFun_eq_qValueFun_optimalPolicy]
    exact hθStar s a
  have hpol : optimalPolicy P c γ τ hγ₀ hγ₁ hτ μ = piTheta μ g hg hg_bdd θStar := by
    rw [optimalPolicy_def, piTheta_def]
    congr 1
    exact (featureScore_eq_of_inner_eq g hg hg_bdd θStar
      (-(τ⁻¹) • optimalQFun P c γ τ hγ₀ hγ₁ hτ μ) fun s a ↦ by
        rw [hQeq s a, BoundedBorelMap.smul_apply, smul_eq_mul]).symm
  refine ⟨θStar, ⟨hQeq, hpol⟩, fun θ' hθ' ↦ huniq θ' fun s a ↦ ?_⟩
  rw [← optimalQFun_eq_qValueFun_optimalPolicy]
  exact hθ'.1 s a

end OptimalParam

/-! ### Effective Log-Density Radius and Proximal Parameter Realization -/

section ProximalRadius

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {p : ℕ}

/-- Effective log-density radius `Rhat = max (2 / ((1 - γ) * τ) * (1 + γ * τ * R)) R`
(`L1121`, `L1164`). -/
def plLogRadius (γ τ R : ℝ) : ℝ :=
  max (2 / ((1 - γ) * τ) * (1 + γ * τ * R)) R

theorem plLogRadius_def (γ τ R : ℝ) :
    plLogRadius γ τ R = max (2 / ((1 - γ) * τ) * (1 + γ * τ * R)) R := by rfl

@[simp]
theorem plLogRadius_apply (γ τ R : ℝ) :
    plLogRadius γ τ R = max (2 / ((1 - γ) * τ) * (1 + γ * τ * R)) R := by rfl

private lemma le_plLogRadius_right (γ τ R : ℝ) : R ≤ plLogRadius γ τ R := by
  rw [plLogRadius_def]
  exact le_max_right _ _

/-- For `θ ∈ paramBall μ g hg hg_bdd R`, the proximal logit has log-density norm at most
`plLogRadius γ τ R` (`L1108–1110`). -/
theorem norm_proximalLogit_le_plLogRadius
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    {c : BoundedBorelMap (S × A) ℝ} (hc : ‖c‖ ≤ 1)
    {γ τ R : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ)
    (μ : Measure A) [IsProbabilityMeasure μ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ paramBall μ g hg hg_bdd R) :
    ‖logSoftmaxDensity μ (proximalLogit P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ))‖ ≤
      plLogRadius γ τ R := by
  have hlog_R : ‖logSoftmaxDensity μ (featureScore g hg hg_bdd θ)‖ ≤ R := by
    rwa [← logPiThetaDensity_def, ← mem_paramBall_iff]
  have hR : 0 ≤ R := (norm_nonneg _).trans hlog_R
  have h1g : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hprox_norm :
      ‖proximalLogit P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ)‖ ≤
        1 / ((1 - γ) * τ) * (1 + γ * τ * R) := by
    refine (BoundedBorelMap.norm_le (by positivity)).mpr fun ⟨s, a⟩ ↦ ?_
    rw [proximalLogit_apply, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hτ)]
    have hQ : |qValueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ) (s, a)| ≤
        (1 - γ)⁻¹ * (1 + γ * τ * R) :=
      (abs_qValueFun_le P hc hγ₀ hγ₁ hτ.le μ (featureScore g hg hg_bdd θ) s a).trans
        (by gcongr)
    calc τ⁻¹ * |qValueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ) (s, a)|
        ≤ τ⁻¹ * ((1 - γ)⁻¹ * (1 + γ * τ * R)) :=
          mul_le_mul_of_nonneg_left hQ (inv_pos.mpr hτ).le
      _ = 1 / ((1 - γ) * τ) * (1 + γ * τ * R) := by field_simp
  calc ‖logSoftmaxDensity μ (proximalLogit P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ))‖
      ≤ 2 * ‖proximalLogit P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ)‖ :=
        norm_logSoftmaxDensity_le μ _
    _ ≤ 2 * (1 / ((1 - γ) * τ) * (1 + γ * τ * R)) := by gcongr
    _ = 2 / ((1 - γ) * τ) * (1 + γ * τ * R) := by ring
    _ ≤ plLogRadius γ τ R := by
        rw [plLogRadius_def]
        exact le_max_left _ _

/-- Under `QRealizability` and `θ ∈ paramBall μ g hg hg_bdd R`, the proximal policy `π̄_θ` is
realized by a parameter `θ_pi ∈ paramBall μ g hg hg_bdd (plLogRadius γ τ R)` (`L1112`). -/
theorem exists_proximalParam_le
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    {c : BoundedBorelMap (S × A) ℝ} (hc : ‖c‖ ≤ 1)
    {γ τ R : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ)
    (μ : Measure A) [IsProbabilityMeasure μ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (hQ : QRealizability P c γ τ hγ₀ hγ₁ μ g)
    {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ paramBall μ g hg hg_bdd R) :
    ∃ θ_pi : EuclideanSpace ℝ (Fin p),
      (∀ s a, ⟪θ_pi, g (s, a)⟫_ℝ =
        -τ⁻¹ * qValueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ) (s, a)) ∧
      proximalPolicy P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ) =
        piTheta μ g hg hg_bdd θ_pi ∧
      θ_pi ∈ paramBall μ g hg hg_bdd (plLogRadius γ τ R) := by
  rw [qRealizability_def] at hQ
  obtain ⟨θ_pi, hθ_pi, _⟩ := hQ (featureScore g hg hg_bdd θ)
  have hfeat : featureScore g hg hg_bdd θ_pi =
      proximalLogit P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ) := by
    refine featureScore_eq_of_inner_eq g hg hg_bdd θ_pi _ fun s a ↦ ?_
    rw [proximalLogit_apply, hθ_pi s a]
  refine ⟨θ_pi, hθ_pi, ?_, ?_⟩
  · rw [proximalPolicy_def, piTheta_def, hfeat]
  · rw [mem_paramBall_iff, logPiThetaDensity_def, hfeat]
    exact norm_proximalLogit_le_plLogRadius P hc hγ₀ hγ₁ hτ μ g hg hg_bdd hθ

end ProximalRadius

/-! ### Gradient-FIM Factorization and Spectral Gradient Lower Bounds -/

section GradientFIM

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {p : ℕ}

private lemma integrable_centeredFeature_at (g : S × A → EuclideanSpace ℝ (Fin p))
    (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (π : Kernel S A) [IsMarkovKernel π]
    (s : S) : Integrable (fun a ↦ centeredFeature g π s a) (π s) := by
  have hca : ∀ a, ‖centeredFeature g π s a‖ ≤ 2 := fun a ↦ by
    calc ‖centeredFeature g π s a‖ = ‖g (s, a) - meanFeature g π s‖ := by rw [centeredFeature_def]
      _ ≤ ‖g (s, a)‖ + ‖meanFeature g π s‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (hg_bdd s a) (norm_meanFeature_le_one g hg hg_bdd π s)
      _ = 2 := one_add_one_eq_two
  exact Integrable.of_bound
    (measurable_centeredFeature_at g hg π s).aestronglyMeasurable 2 (.of_forall hca)

private lemma integrable_inner_centeredFeature_smul (g : S × A → EuclideanSpace ℝ (Fin p))
    (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (π : Kernel S A) [IsMarkovKernel π]
    (s : S) (v : EuclideanSpace ℝ (Fin p)) :
    Integrable (fun a ↦ ⟪v, centeredFeature g π s a⟫_ℝ • centeredFeature g π s a) (π s) := by
  have hm : Measurable (fun a ↦ centeredFeature g π s a) := measurable_centeredFeature_at g hg π s
  refine Integrable.of_bound
    (((innerSL ℝ v).continuous.measurable.comp hm).smul hm).aestronglyMeasurable
    (4 * ‖v‖) (.of_forall fun a ↦ ?_)
  have hca : ‖centeredFeature g π s a‖ ≤ 2 := by
    calc ‖centeredFeature g π s a‖ = ‖g (s, a) - meanFeature g π s‖ := by rw [centeredFeature_def]
      _ ≤ ‖g (s, a)‖ + ‖meanFeature g π s‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (hg_bdd s a) (norm_meanFeature_le_one g hg hg_bdd π s)
      _ = 2 := one_add_one_eq_two
  rw [norm_smul, Real.norm_eq_abs]
  calc |⟪v, centeredFeature g π s a⟫_ℝ| * ‖centeredFeature g π s a‖
      ≤ (‖v‖ * ‖centeredFeature g π s a‖) * ‖centeredFeature g π s a‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
    _ ≤ (‖v‖ * 2) * 2 := by gcongr
    _ = 4 * ‖v‖ := by ring

private lemma proj_integral_inner_centeredFeature (g : S × A → EuclideanSpace ℝ (Fin p))
    (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (π : Kernel S A) [IsMarkovKernel π]
    (s : S) (v : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    (∫ a, ⟪v, centeredFeature g π s a⟫_ℝ • centeredFeature g π s a ∂(π s)) i =
      (fimAt g π s *ᵥ v.ofLp) i := by
  have hint_vec := integrable_inner_centeredFeature_smul g hg hg_bdd π s v
  have hint_cf (j : Fin p) :
      Integrable (fun a ↦ centeredFeature g π s a i * centeredFeature g π s a j) (π s) := by
    have hm := measurable_centeredFeature_at g hg π s
    refine Integrable.of_bound (((EuclideanSpace.proj i).continuous.measurable.comp hm).mul
      ((EuclideanSpace.proj j).continuous.measurable.comp hm)).aestronglyMeasurable 4
      (.of_forall fun a ↦ ?_)
    have hca : ‖centeredFeature g π s a‖ ≤ 2 := by
      calc ‖centeredFeature g π s a‖ = ‖g (s, a) - meanFeature g π s‖ := by
            rw [centeredFeature_def]
        _ ≤ ‖g (s, a)‖ + ‖meanFeature g π s‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (hg_bdd s a) (norm_meanFeature_le_one g hg hg_bdd π s)
        _ = 2 := one_add_one_eq_two
    have hi : |centeredFeature g π s a i| ≤ 2 := by
      simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le _ i).trans hca
    have hj : |centeredFeature g π s a j| ≤ 2 := by
      simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le _ j).trans hca
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [abs_nonneg (centeredFeature g π s a i), abs_nonneg (centeredFeature g π s a j)]
  have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint_vec
  change (EuclideanSpace.proj (𝕜 := ℝ) i)
      (∫ a, ⟪v, centeredFeature g π s a⟫_ℝ • centeredFeature g π s a ∂(π s)) =
    (fimAt g π s *ᵥ v.ofLp) i
  rw [← hcomm]
  have hrewrite : (fun a ↦ (EuclideanSpace.proj (𝕜 := ℝ) i)
      (⟪v, centeredFeature g π s a⟫_ℝ • centeredFeature g π s a)) =
      fun a ↦ ∑ j : Fin p,
        (centeredFeature g π s a i * centeredFeature g π s a j) * v.ofLp j := by
    ext a
    change (⟪v, centeredFeature g π s a⟫_ℝ • centeredFeature g π s a).ofLp i = _
    rw [PiLp.smul_apply, smul_eq_mul,
      PiLp.inner_apply v (centeredFeature g π s a), Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change centeredFeature g π s a j * v.ofLp j * centeredFeature g π s a i = _
    ring
  rw [hrewrite, integral_finsetSum _ fun j _ ↦ (hint_cf j).mul_const (v.ofLp j)]
  simp only [Matrix.mulVec, dotProduct, fimAt_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_mul_const]

/-- Gradient-FIM factorization (`eq:grad_for_PL`, `L1123–1129`): when `θ_pi` realizes
`-τ⁻¹ * Q^{π_θ}`, `∇_θ V_τ^{π_θ}(ρ) = τ (1 - γ)⁻¹ G^{π_θ}(ρ) (θ - θ_pi)`. -/
theorem objGrad_eq_fimRho_mulVec
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : τ ≠ 0)
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure S) [IsProbabilityMeasure ρ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (θ θ_pi : EuclideanSpace ℝ (Fin p))
    (hθ_pi : ∀ s a, ⟪θ_pi, g (s, a)⟫_ℝ =
      -τ⁻¹ * qValueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ) (s, a)) :
    objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ =
      (τ * (1 - γ)⁻¹) • WithLp.toLp 2
        (fimRho P γ ρ g (piTheta μ g hg hg_bdd θ) *ᵥ (θ - θ_pi).ofLp) := by
  let πθ := piTheta μ g hg hg_bdd θ
  let dθ := occupancyMeasure P γ ρ πθ
  have : IsProbabilityMeasure dθ := isProbabilityMeasure_occupancyMeasure P hγ₀ hγ₁ ρ πθ
  let Qθ := qValueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ)
  let ℓθ := logPiThetaDensity μ g hg hg_bdd θ
  let v : EuclideanSpace ℝ (Fin p) := θ - θ_pi
  let cf := centeredFeature g πθ
  have hinner_eq : ∀ s,
      ∫ a, (Qθ (s, a) + τ * ℓθ (s, a)) • cf s a ∂(πθ s) =
        τ • ∫ a, ⟪v, cf s a⟫_ℝ • cf s a ∂(πθ s) := fun s ↦ by
    let const_s : ℝ :=
      τ * (⟪v, meanFeature g πθ s⟫_ℝ -
        Real.log (softmaxPartition μ (featureScore g hg hg_bdd θ) s))
    have hint_cf := integrable_centeredFeature_at g hg hg_bdd πθ s
    have hint_v := integrable_inner_centeredFeature_smul g hg hg_bdd πθ s v
    have hsplit : ∀ a, (Qθ (s, a) + τ * ℓθ (s, a)) • cf s a =
        τ • (⟪v, cf s a⟫_ℝ • cf s a) + const_s • cf s a := fun a ↦ by
      have hQa : Qθ (s, a) = -τ * ⟪θ_pi, g (s, a)⟫_ℝ := by
        calc Qθ (s, a) = -τ * (-τ⁻¹ * Qθ (s, a)) := by field_simp [hτ]
          _ = -τ * ⟪θ_pi, g (s, a)⟫_ℝ := by rw [← hθ_pi s a]
      have hℓa : ℓθ (s, a) =
          ⟪θ, g (s, a)⟫_ℝ - Real.log (softmaxPartition μ (featureScore g hg hg_bdd θ) s) :=
        logPiThetaDensity_apply μ g hg hg_bdd θ s a
      have hga : ⟪v, g (s, a)⟫_ℝ = ⟪v, cf s a⟫_ℝ + ⟪v, meanFeature g πθ s⟫_ℝ := by
        simp only [cf, centeredFeature_def, inner_sub_right]
        ring
      have hcoef : Qθ (s, a) + τ * ℓθ (s, a) = τ * ⟪v, cf s a⟫_ℝ + const_s := by
        calc Qθ (s, a) + τ * ℓθ (s, a)
            = τ * (⟪θ, g (s, a)⟫_ℝ - ⟪θ_pi, g (s, a)⟫_ℝ) -
                τ * Real.log (softmaxPartition μ (featureScore g hg hg_bdd θ) s) := by
              rw [hQa, hℓa]; ring
          _ = τ * ⟪v, g (s, a)⟫_ℝ -
                τ * Real.log (softmaxPartition μ (featureScore g hg hg_bdd θ) s) := by
              rw [← inner_sub_left]
          _ = τ * ⟪v, cf s a⟫_ℝ + const_s := by
              rw [hga]; dsimp only [const_s]; ring
      rw [hcoef, add_smul, smul_smul]
    rw [integral_congr_ae (.of_forall hsplit),
      integral_add (f := fun a ↦ τ • (⟪v, cf s a⟫_ℝ • cf s a)) (g := fun a ↦ const_s • cf s a)
        (hint_v.smul τ) (hint_cf.smul const_s),
      integral_smul, integral_smul, integral_centeredFeature g hg hg_bdd πθ s,
      smul_zero, add_zero]
  have hint_outer :
      Integrable (fun s ↦ ∫ a, ⟪v, cf s a⟫_ℝ • cf s a ∂(πθ s)) dθ := by
    have hm_outer : Measurable (fun s ↦ ∫ a, ⟪v, cf s a⟫_ℝ • cf s a ∂(πθ s)) := by
      have heq : (fun s ↦ ∫ a, ⟪v, cf s a⟫_ℝ • cf s a ∂(πθ s)) =
          fun s ↦ ∫ a, softmaxDensity μ (featureScore g hg hg_bdd θ) s a •
            (⟪v, cf s a⟫_ℝ • cf s a) ∂μ := funext fun s ↦ by
        change ∫ a, _ ∂(piTheta μ g hg hg_bdd θ s) = _
        rw [piTheta_def, integral_softmaxPolicy]
      rw [heq]
      have hcf_m : Measurable (Function.uncurry cf) :=
        measurable_centeredFeature_piTheta μ g hg hg_bdd θ
      have hm_dens : Measurable fun sa : S × A ↦
          softmaxDensity μ (featureScore g hg hg_bdd θ) sa.1 sa.2 :=
        measurable_softmaxDensity μ (featureScore g hg hg_bdd θ)
      have hm_prod : Measurable (Function.uncurry fun s a ↦
          softmaxDensity μ (featureScore g hg hg_bdd θ) s a • (⟪v, cf s a⟫_ℝ • cf s a)) :=
        hm_dens.smul (((innerSL ℝ v).continuous.measurable.comp hcf_m).smul hcf_m)
      exact (MeasureTheory.StronglyMeasurable.integral_prod_right hm_prod.stronglyMeasurable
        ).measurable
    refine Integrable.of_bound hm_outer.aestronglyMeasurable (4 * ‖v‖) (.of_forall fun s ↦ ?_)
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono (integrable_inner_centeredFeature_smul g hg hg_bdd πθ s v).norm
        (integrable_const (4 * ‖v‖)) fun a ↦ ?_).trans_eq (by simp))
    have hca : ‖cf s a‖ ≤ 2 := by
      dsimp only [cf]
      calc ‖centeredFeature g πθ s a‖ = ‖g (s, a) - meanFeature g πθ s‖ := by
            rw [centeredFeature_def]
        _ ≤ ‖g (s, a)‖ + ‖meanFeature g πθ s‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (hg_bdd s a) (norm_meanFeature_le_one g hg hg_bdd πθ s)
        _ = 2 := one_add_one_eq_two
    rw [norm_smul, Real.norm_eq_abs]
    calc |⟪v, cf s a⟫_ℝ| * ‖cf s a‖ ≤ (‖v‖ * ‖cf s a‖) * ‖cf s a‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
      _ ≤ (‖v‖ * 2) * 2 := by gcongr
      _ = 4 * ‖v‖ := by ring
  rw [objGrad_def]
  change (1 - γ)⁻¹ • ∫ s, ∫ a, (Qθ (s, a) + τ * ℓθ (s, a)) • cf s a ∂(πθ s) ∂dθ = _
  rw [integral_congr_ae (.of_forall hinner_eq), integral_smul, smul_smul, mul_comm (1 - γ)⁻¹ τ]
  congr 1
  ext i
  have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint_outer
  change (EuclideanSpace.proj (𝕜 := ℝ) i)
      (∫ s, ∫ a, ⟪v, cf s a⟫_ℝ • cf s a ∂(πθ s) ∂dθ) =
    (WithLp.toLp 2 (fimRho P γ ρ g (piTheta μ g hg hg_bdd θ) *ᵥ (θ - θ_pi).ofLp)).ofLp i
  rw [← hcomm]
  have hpt : (fun s ↦ (EuclideanSpace.proj (𝕜 := ℝ) i)
      (∫ a, ⟪v, cf s a⟫_ℝ • cf s a ∂(πθ s))) =
      fun s ↦ ∑ j : Fin p, fimAt g πθ s i j * v.ofLp j := funext fun s ↦ by
    change (∫ a, ⟪v, cf s a⟫_ℝ • cf s a ∂(πθ s)).ofLp i = _
    rw [proj_integral_inner_centeredFeature g hg hg_bdd πθ s v i]
    rfl
  rw [hpt, integral_finsetSum _ fun j _ ↦
    (integrable_fimAt_apply g hg hg_bdd πθ dθ i j).mul_const (v.ofLp j)]
  change ∑ j : Fin p, ∫ s, fimAt g πθ s i j * v.ofLp j ∂dθ = (fimRho P γ ρ g πθ *ᵥ v.ofLp) i
  simp only [Matrix.mulVec, dotProduct, fimRho_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_mul_const]

/-- Affine gradient lower bound (`L1134`) in terms of the on-policy occupancy measure `d_ρ^{π_θ}`.
-/
theorem norm_objGrad_ge_affine [Nonempty (Fin p)]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ)
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure S) [IsProbabilityMeasure ρ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (θ θ_pi : EuclideanSpace ℝ (Fin p))
    (hθ_pi : ∀ s a, ⟪θ_pi, g (s, a)⟫_ℝ =
      -τ⁻¹ * qValueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ) (s, a)) :
    (τ * (1 - γ)⁻¹ *
        ∫ s, (isHermitian_fimAt g (piTheta μ g hg hg_bdd θ) s).minEigenvalue
          ∂(occupancyMeasure P γ ρ (piTheta μ g hg hg_bdd θ))) * ‖θ - θ_pi‖ ≤
      ‖objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ‖ := by
  have h1g : 0 ≤ (1 - γ)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hγ₁).le
  rw [objGrad_eq_fimRho_mulVec P c hγ₀ hγ₁ hτ.ne' μ ρ g hg hg_bdd θ θ_pi hθ_pi, norm_smul,
    Real.norm_of_nonneg (mul_nonneg hτ.le h1g), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (norm_fimRho_mulVec_ge_affine P hγ₀ hγ₁ ρ g hg hg_bdd (piTheta μ g hg hg_bdd θ) (θ - θ_pi))
    (mul_nonneg hτ.le h1g)

/-- Simplex gradient lower bound (`L1176`) in terms of `d_ρ^{π_θ}` and `‖perpOnes p (θ - θ_pi)‖`.
-/
theorem norm_objGrad_ge_simplex [Nonempty (Fin p)]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ)
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure S) [IsProbabilityMeasure ρ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (hg_sum : ∀ s a, ∑ i : Fin p, g (s, a) i = 1)
    (θ θ_pi : EuclideanSpace ℝ (Fin p))
    (hθ_pi : ∀ s a, ⟪θ_pi, g (s, a)⟫_ℝ =
      -τ⁻¹ * qValueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ) (s, a)) :
    (τ * (1 - γ)⁻¹ *
        ∫ s, (isHermitian_featureCovAt g (piTheta μ g hg hg_bdd θ) s).minEigenvalue
          ∂(occupancyMeasure P γ ρ (piTheta μ g hg hg_bdd θ))) * ‖perpOnes p (θ - θ_pi)‖ ≤
      ‖objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ‖ := by
  have h1g : 0 ≤ (1 - γ)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hγ₁).le
  rw [objGrad_eq_fimRho_mulVec P c hγ₀ hγ₁ hτ.ne' μ ρ g hg hg_bdd θ θ_pi hθ_pi, norm_smul,
    Real.norm_of_nonneg (mul_nonneg hτ.le h1g), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (norm_fimRho_mulVec_ge_simplex P hγ₀ hγ₁ ρ g hg hg_bdd hg_sum
      (piTheta μ g hg hg_bdd θ) (θ - θ_pi))
    (mul_nonneg hτ.le h1g)

end GradientFIM

/-! ### Quadratic Value-Gap Upper Bounds -/

section ValueGapBounds

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {p : ℕ}

private lemma integrable_toReal_klDiv_softmaxPolicy (μ : Measure A) [IsProbabilityMeasure μ]
    (f h : BoundedBorelMap (S × A) ℝ) (ν : Measure S) [IsFiniteMeasure ν] :
    Integrable (fun s ↦ (klDiv (softmaxPolicy μ f s) (softmaxPolicy μ h s)).toReal) ν := by
  have heq : (fun s ↦ (klDiv (softmaxPolicy μ f s) (softmaxPolicy μ h s)).toReal) =
      fun s ↦ ∫ a, softmaxDensity μ f s a *
        (logSoftmaxDensity μ f (s, a) - logSoftmaxDensity μ h (s, a)) ∂μ := funext fun s ↦ by
    rw [toReal_klDiv_softmaxPolicy_softmaxPolicy, integral_softmaxPolicy]
    rfl
  have hm : Measurable (fun s ↦ (klDiv (softmaxPolicy μ f s) (softmaxPolicy μ h s)).toReal) := by
    rw [heq]
    exact (MeasureTheory.StronglyMeasurable.integral_prod_right
      ((measurable_softmaxDensity μ f).mul
        ((logSoftmaxDensity μ f).measurable.sub (logSoftmaxDensity μ h).measurable)
        ).stronglyMeasurable).measurable
  refine Integrable.of_bound hm.aestronglyMeasurable
    ‖logSoftmaxDensity μ f - logSoftmaxDensity μ h‖ (.of_forall fun s ↦ ?_)
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, toReal_klDiv_softmaxPolicy_softmaxPolicy]
  have hint : Integrable (fun a ↦ logSoftmaxDensity μ f (s, a) - logSoftmaxDensity μ h (s, a))
      (softmaxPolicy μ f s) :=
    ((BoundedBorelMap.compL (fun a ↦ (s, a)) (measurable_const.prodMk measurable_id)
      (logSoftmaxDensity μ f - logSoftmaxDensity μ h)).integrable _).congr
      (.of_forall fun a ↦ by simp)
  exact (integral_mono hint (integrable_const _) fun a ↦
    (le_abs_self _).trans ((BoundedBorelMap.norm_coe_le_norm
      (logSoftmaxDensity μ f - logSoftmaxDensity μ h) (s, a)))).trans_eq (by simp)

/-- Affine quadratic value-gap upper bound (`L1118–1120`). -/
theorem valueGap_le_norm_sq_affine
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    {c : BoundedBorelMap (S × A) ℝ} (hc : ‖c‖ ≤ 1)
    {γ τ R : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ)
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure S) [IsProbabilityMeasure ρ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    {θ θ_pi : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ paramBall μ g hg hg_bdd R)
    (hθ_pi : ∀ s a, ⟪θ_pi, g (s, a)⟫_ℝ =
      -τ⁻¹ * qValueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ) (s, a)) :
    valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd θ) -
      optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ ≤
      (τ * (1 - γ)⁻¹ / 2) * Real.exp (plLogRadius γ τ R) * ‖θ - θ_pi‖ ^ 2 := by
  let dStar := occupancyMeasure P γ ρ (optimalPolicy P c γ τ hγ₀ hγ₁ hτ μ)
  have : IsProbabilityMeasure dStar :=
    isProbabilityMeasure_occupancyMeasure P hγ₀ hγ₁ ρ (optimalPolicy P c γ τ hγ₀ hγ₁ hτ μ)
  have hθ_hat : θ ∈ paramBall μ g hg hg_bdd (plLogRadius γ τ R) := by
    rw [mem_paramBall_iff] at hθ ⊢
    exact hθ.trans (le_plLogRadius_right γ τ R)
  have hprox_hat := norm_proximalLogit_le_plLogRadius P hc hγ₀ hγ₁ hτ μ g hg hg_bdd hθ
  have hs_kl : ∀ s,
      (klDiv (softmaxPolicy μ (featureScore g hg hg_bdd θ) s)
        (proximalPolicy P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ) s)).toReal ≤
        (1 / 2) * Real.exp (plLogRadius γ τ R) * ‖θ - θ_pi‖ ^ 2 := fun s ↦ by
    rw [proximalPolicy_def, ← piTheta_def]
    exact klDiv_piTheta_softmaxPolicy_le_exp μ g hg hg_bdd θ θ_pi
      (proximalLogit P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ)) s
      (fun a ↦ by rw [proximalLogit_apply, hθ_pi s a]) hθ_hat hprox_hat
  have hint_kl : Integrable (fun s ↦
      (klDiv (softmaxPolicy μ (featureScore g hg hg_bdd θ) s)
        (proximalPolicy P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ) s)).toReal) dStar := by
    simpa only [proximalPolicy_def] using integrable_toReal_klDiv_softmaxPolicy μ
      (featureScore g hg hg_bdd θ)
      (proximalLogit P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ)) dStar
  have hsand := (sandwich_inequality P c γ τ hγ₀ hγ₁ μ hτ ρ (featureScore g hg hg_bdd θ)).2
  have hint_mono :
      ∫ s, (klDiv (softmaxPolicy μ (featureScore g hg hg_bdd θ) s)
        (proximalPolicy P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ) s)).toReal ∂dStar ≤
        (1 / 2) * Real.exp (plLogRadius γ τ R) * ‖θ - θ_pi‖ ^ 2 :=
    (integral_mono hint_kl (integrable_const _) hs_kl).trans_eq (by simp)
  have hcoeff : 0 ≤ τ * (1 - γ)⁻¹ := mul_nonneg hτ.le (inv_nonneg.mpr (sub_pos.mpr hγ₁).le)
  exact hsand.trans ((mul_le_mul_of_nonneg_left hint_mono hcoeff).trans_eq (by ring))

/-- Simplex quadratic value-gap upper bound (`L1160–1163`). -/
theorem valueGap_le_norm_sq_simplex
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    {c : BoundedBorelMap (S × A) ℝ} (hc : ‖c‖ ≤ 1)
    {γ τ R : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ)
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure S) [IsProbabilityMeasure ρ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (hg_sum : ∀ s a, ∑ i : Fin p, g (s, a) i = 1)
    {θ θ_pi : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ paramBall μ g hg hg_bdd R)
    (hθ_pi : ∀ s a, ⟪θ_pi, g (s, a)⟫_ℝ =
      -τ⁻¹ * qValueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ) (s, a)) :
    valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd θ) -
      optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ ≤
      (τ * (1 - γ)⁻¹ / 2) * Real.exp (plLogRadius γ τ R) * ‖perpOnes p (θ - θ_pi)‖ ^ 2 := by
  let dStar := occupancyMeasure P γ ρ (optimalPolicy P c γ τ hγ₀ hγ₁ hτ μ)
  have : IsProbabilityMeasure dStar :=
    isProbabilityMeasure_occupancyMeasure P hγ₀ hγ₁ ρ (optimalPolicy P c γ τ hγ₀ hγ₁ hτ μ)
  have hθ_hat : θ ∈ paramBall μ g hg hg_bdd (plLogRadius γ τ R) := by
    rw [mem_paramBall_iff] at hθ ⊢
    exact hθ.trans (le_plLogRadius_right γ τ R)
  have hprox_hat := norm_proximalLogit_le_plLogRadius P hc hγ₀ hγ₁ hτ μ g hg hg_bdd hθ
  have hs_kl : ∀ s,
      (klDiv (softmaxPolicy μ (featureScore g hg hg_bdd θ) s)
        (proximalPolicy P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ) s)).toReal ≤
        (1 / 2) * Real.exp (plLogRadius γ τ R) * ‖perpOnes p (θ - θ_pi)‖ ^ 2 := fun s ↦ by
    rw [proximalPolicy_def, ← piTheta_def]
    exact klDiv_piTheta_softmaxPolicy_le_perpOnes_exp μ g hg hg_bdd s (hg_sum s) θ θ_pi
      (proximalLogit P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ))
      (fun a ↦ by rw [proximalLogit_apply, hθ_pi s a]) hθ_hat hprox_hat
  have hint_kl : Integrable (fun s ↦
      (klDiv (softmaxPolicy μ (featureScore g hg hg_bdd θ) s)
        (proximalPolicy P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ) s)).toReal) dStar := by
    simpa only [proximalPolicy_def] using integrable_toReal_klDiv_softmaxPolicy μ
      (featureScore g hg hg_bdd θ)
      (proximalLogit P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ)) dStar
  have hsand := (sandwich_inequality P c γ τ hγ₀ hγ₁ μ hτ ρ (featureScore g hg hg_bdd θ)).2
  have hint_mono :
      ∫ s, (klDiv (softmaxPolicy μ (featureScore g hg hg_bdd θ) s)
        (proximalPolicy P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ) s)).toReal ∂dStar ≤
        (1 / 2) * Real.exp (plLogRadius γ τ R) * ‖perpOnes p (θ - θ_pi)‖ ^ 2 :=
    (integral_mono hint_kl (integrable_const _) hs_kl).trans_eq (by simp)
  have hcoeff : 0 ≤ τ * (1 - γ)⁻¹ := mul_nonneg hτ.le (inv_nonneg.mpr (sub_pos.mpr hγ₁).le)
  exact hsand.trans ((mul_le_mul_of_nonneg_left hint_mono hcoeff).trans_eq (by ring))

end ValueGapBounds

/-! ### Occupancy Absolute Continuity and §2 Non-Uniform PŁ Theorem -/

section NonUniformPLMain

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {p : ℕ}

private lemma occupancyMeasure_congr (P : Kernel (S × A) S) [IsMarkovKernel P] (γ : ℝ)
    (ρ : Measure S) {π₁ π₂ : Kernel S A} [IsMarkovKernel π₁] [IsMarkovKernel π₂]
    (h : π₁ = π₂) : occupancyMeasure P γ ρ π₁ = occupancyMeasure P γ ρ π₂ := by
  subst h; rfl

private lemma softmaxPolicy_le_smul_softmaxPolicy (μ : Measure A) [IsProbabilityMeasure μ]
    {f h : BoundedBorelMap (S × A) ℝ} {R : ℝ}
    (hf : ‖logSoftmaxDensity μ f‖ ≤ R) (hh : ‖logSoftmaxDensity μ h‖ ≤ R) (s : S) :
    softmaxPolicy μ f s ≤ ENNReal.ofReal (Real.exp (2 * R)) • softmaxPolicy μ h s := by
  refine Measure.le_iff.mpr fun E hE ↦ ?_
  rw [smul_apply, smul_eq_mul, softmaxPolicy_apply, softmaxPolicy_apply,
    withDensity_apply _ hE, withDensity_apply _ hE,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hE fun a _ ↦ ?_
  have hf_le : softmaxDensity μ f s a ≤ Real.exp R := by
    rw [← exp_logSoftmaxDensity_eq]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans
      (((logSoftmaxDensity μ f).norm_coe_le_norm (s, a)).trans hf))
  have hh_ge : Real.exp (-R) ≤ softmaxDensity μ h s a := by
    rw [← exp_logSoftmaxDensity_eq]
    exact Real.exp_le_exp.mpr (neg_le_of_abs_le
      (((logSoftmaxDensity μ h).norm_coe_le_norm (s, a)).trans hh))
  have hpt : softmaxDensity μ f s a ≤ Real.exp (2 * R) * softmaxDensity μ h s a := by
    calc softmaxDensity μ f s a ≤ Real.exp R := hf_le
      _ = Real.exp (2 * R) * Real.exp (-R) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (2 * R) * softmaxDensity μ h s a :=
          mul_le_mul_of_nonneg_left hh_ge (Real.exp_pos _).le
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal hpt

private lemma policyTransition_pow_le_smul (P : Kernel (S × A) S) [IsMarkovKernel P]
    (π₁ π₂ : Kernel S A) [IsMarkovKernel π₁] [IsMarkovKernel π₂] {K : ℝ≥0∞}
    (hK : ∀ s, π₁ s ≤ K • π₂ s) :
    ∀ (t : ℕ) (s : S), (policyTransition P π₁ ^ t) s ≤ K ^ t • (policyTransition P π₂ ^ t) s
  | 0, s => by
    rw [show (policyTransition P π₁ ^ 0 : Kernel S S) = Kernel.id from _root_.pow_zero _,
      show (policyTransition P π₂ ^ 0 : Kernel S S) = Kernel.id from _root_.pow_zero _,
      _root_.pow_zero, one_smul]
  | t + 1, s => by
    refine Measure.le_iff.mpr fun E hE ↦ ?_
    let κ₁ : Kernel S S := policyTransition P π₁ ^ t
    let κ₂ : Kernel S S := policyTransition P π₂ ^ t
    have hpow₁ : policyTransition P π₁ ^ (t + 1) = κ₁ ∘ₖ policyTransition P π₁ :=
      _root_.pow_succ _ t
    have hpow₂ : policyTransition P π₂ ^ (t + 1) = κ₂ ∘ₖ policyTransition P π₂ :=
      _root_.pow_succ _ t
    have hstep1 : ∀ (π : Kernel S A) [IsMarkovKernel π] (s₀ : S),
        policyTransition P π s₀ = ((π s₀).map (Prod.mk s₀)).bind P := fun π _ s₀ ↦ by
      rw [policyTransition_def, Kernel.comp_apply, Kernel.prod_apply, Kernel.id_apply,
        Measure.dirac_prod]
    have hm : Measurable (Prod.mk s : A → S × A) := measurable_const.prodMk measurable_id
    have htrans_le : policyTransition P π₁ s ≤ K • policyTransition P π₂ s := by
      refine Measure.le_iff.mpr fun F hF ↦ ?_
      rw [smul_apply, smul_eq_mul, hstep1 π₁ s, hstep1 π₂ s,
        Measure.bind_apply hF P.aemeasurable, Measure.bind_apply hF P.aemeasurable,
        lintegral_map (P.measurable_coe hF) hm, lintegral_map (P.measurable_coe hF) hm]
      exact (lintegral_mono' (hK s) le_rfl).trans_eq (lintegral_smul_measure _ _)
    rw [smul_apply, smul_eq_mul, hpow₁, hpow₂, Kernel.comp_apply, Kernel.comp_apply,
      Measure.bind_apply hE κ₁.aemeasurable, Measure.bind_apply hE κ₂.aemeasurable]
    calc ∫⁻ s', κ₁ s' E ∂(policyTransition P π₁ s)
        ≤ ∫⁻ s', K ^ t * κ₂ s' E ∂(policyTransition P π₁ s) :=
          lintegral_mono fun s' ↦ by
            simpa only [smul_apply, smul_eq_mul] using
              Measure.le_iff'.mp (policyTransition_pow_le_smul P π₁ π₂ hK t s') E
      _ = K ^ t * ∫⁻ s', κ₂ s' E ∂(policyTransition P π₁ s) :=
          lintegral_const_mul _ (κ₂.measurable_coe hE)
      _ ≤ K ^ t * (K * ∫⁻ s', κ₂ s' E ∂(policyTransition P π₂ s)) :=
          mul_le_mul_right ((lintegral_mono' htrans_le le_rfl).trans_eq
            (lintegral_smul_measure _ _)) _
      _ = K ^ (t + 1) * ∫⁻ s', κ₂ s' E ∂(policyTransition P π₂ s) := by
          rw [_root_.pow_succ, mul_assoc]

/-- Unconditional absolute continuity `d_ρ^{π_f} ≪ d_ρ^{π_h}` whenever both log-densities belong
to `B_b(S × A)` with `‖·‖ ≤ R`. -/
theorem occupancyMeasure_softmax_ac
    (P : Kernel (S × A) S) [IsMarkovKernel P] (γ : ℝ) (ρ : Measure S)
    (μ : Measure A) [IsProbabilityMeasure μ]
    {f h : BoundedBorelMap (S × A) ℝ} {R : ℝ}
    (hf : ‖logSoftmaxDensity μ f‖ ≤ R) (hh : ‖logSoftmaxDensity μ h‖ ≤ R) :
    occupancyMeasure P γ ρ (softmaxPolicy μ f) ≪
      occupancyMeasure P γ ρ (softmaxPolicy μ h) := by
  refine Measure.AbsolutelyContinuous.mk fun E hE hzero ↦ ?_
  let π₁ := softmaxPolicy μ f
  let π₂ := softmaxPolicy μ h
  have hpow := policyTransition_pow_le_smul P π₁ π₂
    (softmaxPolicy_le_smul_softmaxPolicy μ hf hh)
  rw [occupancyMeasure_def, Measure.bind_apply hE (occupancyKernel P γ π₂).aemeasurable,
    lintegral_eq_zero_iff ((occupancyKernel P γ π₂).measurable_coe hE)] at hzero
  rw [occupancyMeasure_def, Measure.bind_apply hE (occupancyKernel P γ π₁).aemeasurable,
    lintegral_eq_zero_iff ((occupancyKernel P γ π₁).measurable_coe hE)]
  filter_upwards [hzero] with s₀ hs₀
  simp only [Pi.zero_apply] at hs₀ ⊢
  rw [occupancyKernel_apply' P γ π₂ s₀ hE, tsum_eq_zero_iff] at hs₀
  rw [occupancyKernel_apply' P γ π₁ s₀ hE, tsum_eq_zero_iff]
  intro t
  rcases mul_eq_zero.mp (hs₀ t) with hwt | hpt
  · simp [hwt]
  · have hle := Measure.le_iff'.mp (hpow t s₀) E
    rw [smul_apply, smul_eq_mul, hpt, mul_zero, nonpos_iff_eq_zero] at hle
    simp [hle]

/-- **Main Theorem (Non-uniform PŁ inequality, §2 `thm:main: non-uniform_PL_ineq`, `L310–322`)**:
under `QRealizability`, `R ≥ ‖log(dπ^*/dμ)‖_{B_b}`, and `θ ∈ paramBall μ g hg hg_bdd R`, there
exists `C > 0` such that `0 ≤ V_τ^{π_θ}(ρ) - V_τ^*(ρ) ≤ C ‖∇_θ V_τ^{π_θ}(ρ)‖²`. -/
theorem nonUniform_PL_ineq
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    {c : BoundedBorelMap (S × A) ℝ} (hc : ‖c‖ ≤ 1)
    {γ τ R : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ)
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure S) [IsProbabilityMeasure ρ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (hQ : QRealizability P c γ τ hγ₀ hγ₁ μ g)
    (hR : ‖logSoftmaxDensity μ (-(τ⁻¹) • optimalQFun P c γ τ hγ₀ hγ₁ hτ μ)‖ ≤ R)
    {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ paramBall μ g hg hg_bdd R) :
    ∃ C > 0,
      0 ≤ valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd θ) -
        optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ ∧
      valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd θ) -
        optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ ≤
        C * ‖objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ‖ ^ 2 := by
  have hnonneg :
      0 ≤ valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd θ) -
        optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ :=
    sub_nonneg.mpr (optimalValueRho_le_valueRho P c γ τ hγ₀ hγ₁ hτ μ ρ _)
  rcases eq_or_lt_of_le hnonneg with hgap0 | hgap_pos
  · refine ⟨1, one_pos, hnonneg, ?_⟩
    rw [← hgap0]
    exact mul_nonneg zero_le_one (sq_nonneg _)
  · by_cases hgrad0 : objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ = 0
    · exfalso
      let πθ := piTheta μ g hg hg_bdd θ
      let dθ := occupancyMeasure P γ ρ πθ
      let dStar := occupancyMeasure P γ ρ (optimalPolicy P c γ τ hγ₀ hγ₁ hτ μ)
      have : IsProbabilityMeasure dθ := isProbabilityMeasure_occupancyMeasure P hγ₀ hγ₁ ρ πθ
      have : IsProbabilityMeasure dStar :=
        isProbabilityMeasure_occupancyMeasure P hγ₀ hγ₁ ρ (optimalPolicy P c γ τ hγ₀ hγ₁ hτ μ)
      obtain ⟨θ_pi, hθ_pi, _, _⟩ :=
        exists_proximalParam_le P hc hγ₀ hγ₁ hτ μ g hg hg_bdd hQ hθ
      have hmul0 : fimRho P γ ρ g πθ *ᵥ (θ - θ_pi).ofLp = 0 := by
        have hfac := objGrad_eq_fimRho_mulVec P c hγ₀ hγ₁ hτ.ne' μ ρ g hg hg_bdd θ θ_pi hθ_pi
        rw [hgrad0] at hfac
        have hcoeff_ne : τ * (1 - γ)⁻¹ ≠ 0 :=
          mul_ne_zero hτ.ne' (inv_ne_zero (sub_pos.mpr hγ₁).ne')
        exact WithLp.toLp_injective 2 ((smul_eq_zero.mp hfac.symm).resolve_left hcoeff_ne)
      have hquad0 :
          ∫ s, variance (fun a ↦ ⟪θ - θ_pi, g (s, a)⟫_ℝ) (πθ s) ∂dθ = 0 := by
        have hdot0 : (θ - θ_pi).ofLp ⬝ᵥ (fimRho P γ ρ g πθ *ᵥ (θ - θ_pi).ofLp) = 0 := by
          rw [hmul0, dotProduct_zero]
        rw [fimRho_dotProduct_mulVec_eq P hγ₀ hγ₁ ρ g hg hg_bdd πθ] at hdot0
        simpa only [fimAt_quadratic_eq_variance g hg hg_bdd πθ] using hdot0
      have hint_var :
          Integrable (fun s ↦ variance (fun a ↦ ⟪θ - θ_pi, g (s, a)⟫_ℝ) (πθ s)) dθ := by
        have h_eq : (fun s ↦ variance (fun a ↦ ⟪θ - θ_pi, g (s, a)⟫_ℝ) (πθ s)) =
            fun s ↦ ∑ i : Fin p, ∑ j : Fin p,
              (θ - θ_pi).ofLp i * fimAt g πθ s i j * (θ - θ_pi).ofLp j := funext fun s ↦ by
          rw [← fimAt_quadratic_eq_variance g hg hg_bdd πθ s (θ - θ_pi)]
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
        rw [h_eq]
        exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
          ((integrable_fimAt_apply g hg hg_bdd πθ dθ i j).const_mul _).mul_const _
      have hvar_ae :
          ∀ᵐ s ∂dθ, variance (fun a ↦ ⟪θ - θ_pi, g (s, a)⟫_ℝ) (πθ s) = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ variance_nonneg _ _)
          hint_var).mp hquad0
      have hθ_hat : θ ∈ paramBall μ g hg hg_bdd (plLogRadius γ τ R) := by
        rw [mem_paramBall_iff] at hθ ⊢
        exact hθ.trans (le_plLogRadius_right γ τ R)
      have hprox_hat := norm_proximalLogit_le_plLogRadius P hc hγ₀ hγ₁ hτ μ g hg hg_bdd hθ
      let W := Real.exp (-plLogRadius γ τ R)
      have hW : 0 < W := Real.exp_pos _
      have hfW : ∀ s a,
          softmaxDensity μ (featureScore g hg hg_bdd θ) s a ≤ W⁻¹ := fun s a ↦ by
        dsimp only [W]
        rw [← exp_logSoftmaxDensity_eq, Real.exp_neg, inv_inv]
        rw [mem_paramBall_iff, logPiThetaDensity_def] at hθ_hat
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans
          (((logSoftmaxDensity μ (featureScore g hg hg_bdd θ)).norm_coe_le_norm (s, a)).trans
            hθ_hat))
      have hpW : ∀ s a,
          softmaxDensity μ
            (proximalLogit P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ)) s a ≤ W⁻¹ :=
          fun s a ↦ by
        dsimp only [W]
        rw [← exp_logSoftmaxDensity_eq, Real.exp_neg, inv_inv]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans
          (((logSoftmaxDensity μ
            (proximalLogit P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ))).norm_coe_le_norm
              (s, a)).trans hprox_hat))
      have hkl_ae_dθ : ∀ᵐ s ∂dθ,
          (klDiv (softmaxPolicy μ (featureScore g hg hg_bdd θ) s)
            (proximalPolicy P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ) s)).toReal = 0 := by
        filter_upwards [hvar_ae] with s hs
        let X : A → ℝ := fun a ↦ ⟪θ - θ_pi, g (s, a)⟫_ℝ
        have hX_meas : Measurable X :=
          (innerSL ℝ (θ - θ_pi)).continuous.measurable.comp
            (hg.comp (measurable_const.prodMk measurable_id))
        have hX_mem : MemLp X 2 (πθ s) :=
          MemLp.of_bound hX_meas.aestronglyMeasurable ‖θ - θ_pi‖ (.of_forall fun a ↦ by
            rw [Real.norm_eq_abs]
            exact (abs_real_inner_le_norm _ _).trans
              (mul_le_of_le_one_right (norm_nonneg _) (hg_bdd s a)))
        have hac_mu : μ ≪ πθ s := by
          dsimp only [πθ]
          rw [piTheta_def]
          exact mu_ac_softmaxPolicy μ (featureScore g hg hg_bdd θ) s
        have hX_ae_mu : ∀ᵐ a ∂μ, X a = (πθ s)[X] :=
          hac_mu.ae_le (ae_eq_integral_of_variance_eq_zero hX_mem hs)
        let c_s : ℝ := (πθ s)[X]
        let f := featureScore g hg hg_bdd θ
        let h := proximalLogit P c γ τ hγ₀ hγ₁ μ f
        let φ : A → ℝ := fun a ↦ (f (s, a) - h (s, a)) - c_s
        have hφ_ae : φ =ᵐ[μ] 0 := by
          filter_upwards [hX_ae_mu] with a ha
          have hdiff : f (s, a) - h (s, a) = X a := by
            dsimp only [f, h, X]
            rw [featureScore_apply, proximalLogit_apply, inner_sub_left, hθ_pi s a]
          dsimp only [φ, Pi.zero_apply, c_s]
          rw [hdiff, ha, sub_self]
        have hφ_meas : AEStronglyMeasurable φ μ :=
          (((f.measurable.sub h.measurable).comp
            (measurable_const.prodMk measurable_id)).sub measurable_const).aestronglyMeasurable
        have hφ_sq_ae : (fun a ↦ φ a ^ 2) =ᵐ[μ] 0 := by
          filter_upwards [hφ_ae] with a ha
          simp only [Pi.zero_apply] at ha ⊢
          rw [ha]
          ring
        have hφ_sq : Integrable (fun a ↦ φ a ^ 2) μ :=
          (integrable_zero _ _ _).congr hφ_sq_ae.symm
        have hle0 := klDiv_softmaxPolicy_le_of_sub_eq_add_const μ f h s hW (hfW s) (hpW s)
          φ hφ_meas hφ_sq c_s (fun a ↦ by dsimp only [φ]; ring)
        have hint0 : ∫ a, φ a ^ 2 ∂μ = 0 := by
          rw [integral_congr_ae hφ_sq_ae]
          exact integral_zero A ℝ
        rw [hint0, mul_zero] at hle0
        rw [proximalPolicy_def]
        exact le_antisymm hle0 ENNReal.toReal_nonneg
      have hac : dStar ≪ dθ := by
        have hdStar_eq : dStar = occupancyMeasure P γ ρ
            (softmaxPolicy μ (-(τ⁻¹) • optimalQFun P c γ τ hγ₀ hγ₁ hτ μ)) :=
          occupancyMeasure_congr P γ ρ (optimalPolicy_def P c γ τ hγ₀ hγ₁ hτ μ)
        have hdθ_eq : dθ =
            occupancyMeasure P γ ρ (softmaxPolicy μ (featureScore g hg hg_bdd θ)) :=
          occupancyMeasure_congr P γ ρ (piTheta_def μ g hg hg_bdd θ)
        rw [hdStar_eq, hdθ_eq]
        rw [mem_paramBall_iff, logPiThetaDensity_def] at hθ
        exact occupancyMeasure_softmax_ac P γ ρ μ hR hθ
      have hkl_ae_dStar : ∀ᵐ s ∂dStar,
          (klDiv (softmaxPolicy μ (featureScore g hg hg_bdd θ) s)
            (proximalPolicy P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ) s)).toReal = 0 :=
        hac.ae_le hkl_ae_dθ
      have hsand := (sandwich_inequality P c γ τ hγ₀ hγ₁ μ hτ ρ (featureScore g hg hg_bdd θ)).2
      rw [integral_eq_zero_of_ae hkl_ae_dStar, mul_zero] at hsand
      linarith
    · have hnorm_pos : 0 < ‖objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr hgrad0)
      refine ⟨(valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd θ) -
          optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ) /
          ‖objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ‖ ^ 2,
        div_pos hgap_pos hnorm_pos, hnonneg, ?_⟩
      rw [div_mul_cancel₀ _ hnorm_pos.ne']

/-- Parameter-ball version of `nonUniform_PL_ineq` without an explicit radius assumption on
`optimalPolicy`. -/
theorem nonUniform_PL_ineq_of_paramBall
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    {c : BoundedBorelMap (S × A) ℝ} (hc : ‖c‖ ≤ 1)
    {γ τ R : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ)
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure S) [IsProbabilityMeasure ρ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (hQ : QRealizability P c γ τ hγ₀ hγ₁ μ g)
    {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ paramBall μ g hg hg_bdd R) :
    ∃ C > 0,
      0 ≤ valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd θ) -
        optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ ∧
      valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd θ) -
        optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ ≤
        C * ‖objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ‖ ^ 2 := by
  let R' := max R ‖logSoftmaxDensity μ (-(τ⁻¹) • optimalQFun P c γ τ hγ₀ hγ₁ hτ μ)‖
  have hθ' : θ ∈ paramBall μ g hg hg_bdd R' := by
    rw [mem_paramBall_iff] at hθ ⊢
    exact hθ.trans (le_max_left _ _)
  exact nonUniform_PL_ineq P hc hγ₀ hγ₁ hτ μ ρ g hg hg_bdd hQ (le_max_right _ _) hθ'

end NonUniformPLMain

/-! ### Occupancy-Weighted and Appendix Explicit PŁ Inequalities -/

section ExplicitPL

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {p : ℕ}

/-- Occupancy-weighted explicit PŁ constant in the affine setting. -/
def plConstAffineOcc [Nonempty (Fin p)]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (γ τ R : ℝ)
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure S)
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (θ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (1 - γ) / (2 * τ * Real.exp (-plLogRadius γ τ R)) *
    (∫ s, (isHermitian_fimAt g (piTheta μ g hg hg_bdd θ) s).minEigenvalue
      ∂(occupancyMeasure P γ ρ (piTheta μ g hg hg_bdd θ)))⁻¹ ^ 2

theorem plConstAffineOcc_def [Nonempty (Fin p)]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (γ τ R : ℝ)
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure S)
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (θ : EuclideanSpace ℝ (Fin p)) :
    plConstAffineOcc P γ τ R μ ρ g hg hg_bdd θ =
      (1 - γ) / (2 * τ * Real.exp (-plLogRadius γ τ R)) *
        (∫ s, (isHermitian_fimAt g (piTheta μ g hg hg_bdd θ) s).minEigenvalue
          ∂(occupancyMeasure P γ ρ (piTheta μ g hg hg_bdd θ)))⁻¹ ^ 2 := by rfl

theorem plConstAffineOcc_pos [Nonempty (Fin p)]
    (P : Kernel (S × A) S) [IsMarkovKernel P] {γ τ : ℝ} (R : ℝ) (hγ₁ : γ < 1) (hτ : 0 < τ)
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure S)
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (θ : EuclideanSpace ℝ (Fin p))
    (hEig : 0 < ∫ s, (isHermitian_fimAt g (piTheta μ g hg hg_bdd θ) s).minEigenvalue
      ∂(occupancyMeasure P γ ρ (piTheta μ g hg hg_bdd θ))) :
    0 < plConstAffineOcc P γ τ R μ ρ g hg hg_bdd θ := by
  rw [plConstAffineOcc_def]
  have h1g : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hexp : 0 < Real.exp (-plLogRadius γ τ R) := Real.exp_pos _
  exact mul_pos (div_pos h1g (by positivity)) (sq_pos_of_pos (inv_pos.mpr hEig))

/-- Explicit occupancy-weighted PŁ inequality in the affine setting
(no concentrability needed). -/
theorem nonUniform_PL_affine_occ [Nonempty (Fin p)]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    {c : BoundedBorelMap (S × A) ℝ} (hc : ‖c‖ ≤ 1)
    {γ τ R : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ)
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure S) [IsProbabilityMeasure ρ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (hQ : QRealizability P c γ τ hγ₀ hγ₁ μ g)
    {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ paramBall μ g hg hg_bdd R)
    (hEig : 0 < ∫ s, (isHermitian_fimAt g (piTheta μ g hg hg_bdd θ) s).minEigenvalue
      ∂(occupancyMeasure P γ ρ (piTheta μ g hg hg_bdd θ))) :
    0 ≤ valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd θ) -
        optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ ∧
      valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd θ) -
        optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ ≤
        plConstAffineOcc P γ τ R μ ρ g hg hg_bdd θ *
          ‖objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ‖ ^ 2 := by
  refine ⟨sub_nonneg.mpr (optimalValueRho_le_valueRho P c γ τ hγ₀ hγ₁ hτ μ ρ _), ?_⟩
  obtain ⟨θ_pi, hθ_pi, _, _⟩ := exists_proximalParam_le P hc hγ₀ hγ₁ hτ μ g hg hg_bdd hQ hθ
  have hgap := valueGap_le_norm_sq_affine P hc hγ₀ hγ₁ hτ μ ρ g hg hg_bdd hθ hθ_pi
  have hgrad := norm_objGrad_ge_affine P c hγ₀ hγ₁ hτ μ ρ g hg hg_bdd θ θ_pi hθ_pi
  let Λ := ∫ s, (isHermitian_fimAt g (piTheta μ g hg hg_bdd θ) s).minEigenvalue
    ∂(occupancyMeasure P γ ρ (piTheta μ g hg hg_bdd θ))
  have h1g : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hcoeff_pos : 0 < τ * (1 - γ)⁻¹ * Λ := mul_pos (mul_pos hτ (inv_pos.mpr h1g)) hEig
  have hnorm_le : ‖θ - θ_pi‖ ≤ (1 - γ) / τ * Λ⁻¹ *
      ‖objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ‖ := by
    have hmul := mul_le_mul_of_nonneg_left hgrad (inv_pos.mpr hcoeff_pos).le
    rw [← mul_assoc, inv_mul_cancel₀ hcoeff_pos.ne', one_mul] at hmul
    exact hmul.trans_eq (by field_simp)
  have hsq_le : ‖θ - θ_pi‖ ^ 2 ≤ ((1 - γ) / τ * Λ⁻¹) ^ 2 *
      ‖objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ‖ ^ 2 := by
    have hsq := sq_le_sq' (by linarith [norm_nonneg (θ - θ_pi), hnorm_le]) hnorm_le
    simpa only [mul_pow] using hsq
  have halg : (τ * (1 - γ)⁻¹ / 2) * Real.exp (plLogRadius γ τ R) * ((1 - γ) / τ * Λ⁻¹) ^ 2 =
      plConstAffineOcc P γ τ R μ ρ g hg hg_bdd θ := by
    rw [plConstAffineOcc_def, show Real.exp (plLogRadius γ τ R) =
      (Real.exp (-plLogRadius γ τ R))⁻¹ by rw [Real.exp_neg, inv_inv]]
    dsimp only [Λ]
    field_simp
  calc valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd θ) -
          optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ
      ≤ (τ * (1 - γ)⁻¹ / 2) * Real.exp (plLogRadius γ τ R) * ‖θ - θ_pi‖ ^ 2 := hgap
    _ ≤ (τ * (1 - γ)⁻¹ / 2) * Real.exp (plLogRadius γ τ R) *
          (((1 - γ) / τ * Λ⁻¹) ^ 2 * ‖objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq_le (by positivity)
    _ = plConstAffineOcc P γ τ R μ ρ g hg hg_bdd θ *
          ‖objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ‖ ^ 2 := by rw [← mul_assoc, halg]

/-- Occupancy-weighted explicit PŁ constant in the simplex setting. -/
def plConstSimplexOcc [Nonempty (Fin p)]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (γ τ R : ℝ)
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure S)
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (θ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (1 - γ) / (2 * τ * Real.exp (-plLogRadius γ τ R)) *
    (∫ s, (isHermitian_featureCovAt g (piTheta μ g hg hg_bdd θ) s).minEigenvalue
      ∂(occupancyMeasure P γ ρ (piTheta μ g hg hg_bdd θ)))⁻¹ ^ 2

theorem plConstSimplexOcc_def [Nonempty (Fin p)]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (γ τ R : ℝ)
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure S)
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (θ : EuclideanSpace ℝ (Fin p)) :
    plConstSimplexOcc P γ τ R μ ρ g hg hg_bdd θ =
      (1 - γ) / (2 * τ * Real.exp (-plLogRadius γ τ R)) *
        (∫ s, (isHermitian_featureCovAt g (piTheta μ g hg hg_bdd θ) s).minEigenvalue
          ∂(occupancyMeasure P γ ρ (piTheta μ g hg hg_bdd θ)))⁻¹ ^ 2 := by rfl

theorem plConstSimplexOcc_pos [Nonempty (Fin p)]
    (P : Kernel (S × A) S) [IsMarkovKernel P] {γ τ : ℝ} (R : ℝ) (hγ₁ : γ < 1) (hτ : 0 < τ)
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure S)
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (θ : EuclideanSpace ℝ (Fin p))
    (hEig : 0 < ∫ s, (isHermitian_featureCovAt g (piTheta μ g hg hg_bdd θ) s).minEigenvalue
      ∂(occupancyMeasure P γ ρ (piTheta μ g hg hg_bdd θ))) :
    0 < plConstSimplexOcc P γ τ R μ ρ g hg hg_bdd θ := by
  rw [plConstSimplexOcc_def]
  have h1g : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hexp : 0 < Real.exp (-plLogRadius γ τ R) := Real.exp_pos _
  exact mul_pos (div_pos h1g (by positivity)) (sq_pos_of_pos (inv_pos.mpr hEig))

/-- Explicit occupancy-weighted PŁ inequality in the simplex setting (no concentrability needed).
-/
theorem nonUniform_PL_simplex_occ [Nonempty (Fin p)]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    {c : BoundedBorelMap (S × A) ℝ} (hc : ‖c‖ ≤ 1)
    {γ τ R : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ)
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure S) [IsProbabilityMeasure ρ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (hg_sum : ∀ s a, ∑ i : Fin p, g (s, a) i = 1)
    (hQ : QRealizability P c γ τ hγ₀ hγ₁ μ g)
    {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ paramBall μ g hg hg_bdd R)
    (hEig : 0 < ∫ s, (isHermitian_featureCovAt g (piTheta μ g hg hg_bdd θ) s).minEigenvalue
      ∂(occupancyMeasure P γ ρ (piTheta μ g hg hg_bdd θ))) :
    0 ≤ valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd θ) -
        optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ ∧
      valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd θ) -
        optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ ≤
        plConstSimplexOcc P γ τ R μ ρ g hg hg_bdd θ *
          ‖objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ‖ ^ 2 := by
  refine ⟨sub_nonneg.mpr (optimalValueRho_le_valueRho P c γ τ hγ₀ hγ₁ hτ μ ρ _), ?_⟩
  obtain ⟨θ_pi, hθ_pi, _, _⟩ := exists_proximalParam_le P hc hγ₀ hγ₁ hτ μ g hg hg_bdd hQ hθ
  have hgap := valueGap_le_norm_sq_simplex P hc hγ₀ hγ₁ hτ μ ρ g hg hg_bdd hg_sum hθ hθ_pi
  have hgrad := norm_objGrad_ge_simplex P c hγ₀ hγ₁ hτ μ ρ g hg hg_bdd hg_sum θ θ_pi hθ_pi
  let Λ := ∫ s, (isHermitian_featureCovAt g (piTheta μ g hg hg_bdd θ) s).minEigenvalue
    ∂(occupancyMeasure P γ ρ (piTheta μ g hg hg_bdd θ))
  have h1g : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hcoeff_pos : 0 < τ * (1 - γ)⁻¹ * Λ := mul_pos (mul_pos hτ (inv_pos.mpr h1g)) hEig
  have hnorm_le : ‖perpOnes p (θ - θ_pi)‖ ≤ (1 - γ) / τ * Λ⁻¹ *
      ‖objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ‖ := by
    have hmul := mul_le_mul_of_nonneg_left hgrad (inv_pos.mpr hcoeff_pos).le
    rw [← mul_assoc, inv_mul_cancel₀ hcoeff_pos.ne', one_mul] at hmul
    exact hmul.trans_eq (by field_simp)
  have hsq_le : ‖perpOnes p (θ - θ_pi)‖ ^ 2 ≤ ((1 - γ) / τ * Λ⁻¹) ^ 2 *
      ‖objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ‖ ^ 2 := by
    have hsq := sq_le_sq' (by linarith [norm_nonneg (perpOnes p (θ - θ_pi)), hnorm_le]) hnorm_le
    simpa only [mul_pow] using hsq
  have halg : (τ * (1 - γ)⁻¹ / 2) * Real.exp (plLogRadius γ τ R) * ((1 - γ) / τ * Λ⁻¹) ^ 2 =
      plConstSimplexOcc P γ τ R μ ρ g hg hg_bdd θ := by
    rw [plConstSimplexOcc_def, show Real.exp (plLogRadius γ τ R) =
      (Real.exp (-plLogRadius γ τ R))⁻¹ by rw [Real.exp_neg, inv_inv]]
    dsimp only [Λ]
    field_simp
  calc valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd θ) -
          optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ
      ≤ (τ * (1 - γ)⁻¹ / 2) * Real.exp (plLogRadius γ τ R) * ‖perpOnes p (θ - θ_pi)‖ ^ 2 := hgap
    _ ≤ (τ * (1 - γ)⁻¹ / 2) * Real.exp (plLogRadius γ τ R) *
          (((1 - γ) / τ * Λ⁻¹) ^ 2 * ‖objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq_le (by positivity)
    _ = plConstSimplexOcc P γ τ R μ ρ g hg hg_bdd θ *
          ‖objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ‖ ^ 2 := by rw [← mul_assoc, halg]

/-- If `ν ≤ ENNReal.ofReal M • ρ` between probability measures, then `1 ≤ M`. -/
theorem one_le_of_probMeasure_le_smul
    {ν ρ : Measure S} [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] {M : ℝ}
    (hM : ∀ E, MeasurableSet E → ν E ≤ ENNReal.ofReal M * ρ E) : 1 ≤ M := by
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal M := by
    simpa only [measure_univ, mul_one] using hM Set.univ MeasurableSet.univ
  by_contra hlt
  push Not at hlt
  rcases le_or_gt M 0 with hM0 | hM0
  · rw [ENNReal.ofReal_eq_zero.mpr hM0] at h1
    simp at h1
  · have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rw [ENNReal.toReal_one, ENNReal.toReal_ofReal hM0.le] at htr
    linarith

/-- Appendix explicit PŁ inequality in the affine setting (`L1091–1096`). -/
theorem nonUniform_PL_appendix_affine [Nonempty (Fin p)]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    {c : BoundedBorelMap (S × A) ℝ} (hc : ‖c‖ ≤ 1)
    {γ τ R M : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ)
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure S) [IsProbabilityMeasure ρ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (hQ : QRealizability P c γ τ hγ₀ hγ₁ μ g)
    {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ paramBall μ g hg hg_bdd R)
    (hM : ∀ E, MeasurableSet E →
      occupancyMeasure P γ ρ (optimalPolicy P c γ τ hγ₀ hγ₁ hτ μ) E ≤ ENNReal.ofReal M * ρ E)
    (hEig : 0 < ∫ s, (isHermitian_fimAt g (piTheta μ g hg hg_bdd θ) s).minEigenvalue
      ∂(occupancyMeasure P γ ρ (optimalPolicy P c γ τ hγ₀ hγ₁ hτ μ))) :
    0 ≤ valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd θ) -
        optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ ∧
      valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd θ) -
        optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ ≤
        ((2 * (1 - γ) * τ * Real.exp (-plLogRadius γ τ R))⁻¹ * M ^ 2 *
          (∫ s, (isHermitian_fimAt g (piTheta μ g hg hg_bdd θ) s).minEigenvalue
            ∂(occupancyMeasure P γ ρ (optimalPolicy P c γ τ hγ₀ hγ₁ hτ μ)))⁻¹ ^ 2) *
          ‖objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ‖ ^ 2 := by
  let πθ := piTheta μ g hg hg_bdd θ
  let πStar := optimalPolicy P c γ τ hγ₀ hγ₁ hτ μ
  let dθ := occupancyMeasure P γ ρ πθ
  let dStar := occupancyMeasure P γ ρ πStar
  have : IsProbabilityMeasure dθ := isProbabilityMeasure_occupancyMeasure P hγ₀ hγ₁ ρ πθ
  have : IsProbabilityMeasure dStar := isProbabilityMeasure_occupancyMeasure P hγ₀ hγ₁ ρ πStar
  have h1g : 0 < 1 - γ := sub_pos.mpr hγ₁
  have h1M : 1 ≤ M := one_le_of_probMeasure_le_smul hM
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one h1M
  have hd_le : dStar ≤ ENNReal.ofReal (M / (1 - γ)) • dθ := by
    refine Measure.le_iff.mpr fun E hE ↦ ?_
    rw [smul_apply, smul_eq_mul]
    have hlow := one_sub_mul_le_occupancyMeasure P hγ₀ hγ₁ ρ πθ hE
    calc dStar E ≤ ENNReal.ofReal M * ρ E := hM E hE
      _ = ENNReal.ofReal (M / (1 - γ)) * (ENNReal.ofReal (1 - γ) * ρ E) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hM_pos.le h1g.le),
            div_mul_cancel₀ _ h1g.ne']
      _ ≤ ENNReal.ofReal (M / (1 - γ)) * dθ E := mul_le_mul_right hlow _
  have hint_le :
      ∫ s, (isHermitian_fimAt g πθ s).minEigenvalue ∂dStar ≤
        (M / (1 - γ)) * ∫ s, (isHermitian_fimAt g πθ s).minEigenvalue ∂dθ := by
    let φ : S → ℝ := fun s ↦ (isHermitian_fimAt g πθ s).minEigenvalue
    have hφ_nn : ∀ s, 0 ≤ φ s := minEigenvalue_fimAt_nonneg g hg hg_bdd πθ
    have hφ_int_star : Integrable φ dStar := integrable_minEigenvalue_fimAt g hg hg_bdd πθ dStar
    have hφ_int_θ : Integrable φ dθ := integrable_minEigenvalue_fimAt g hg hg_bdd πθ dθ
    have hlin : ∫⁻ s, ENNReal.ofReal (φ s) ∂dStar ≤
        ENNReal.ofReal (M / (1 - γ)) * ∫⁻ s, ENNReal.ofReal (φ s) ∂dθ :=
      (lintegral_mono' hd_le le_rfl).trans_eq (lintegral_smul_measure _ _)
    rw [← ofReal_integral_eq_lintegral_ofReal hφ_int_star (.of_forall hφ_nn),
      ← ofReal_integral_eq_lintegral_ofReal hφ_int_θ (.of_forall hφ_nn),
      ← ENNReal.ofReal_mul (div_nonneg hM_pos.le h1g.le)] at hlin
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
    rwa [ENNReal.toReal_ofReal (integral_nonneg hφ_nn),
      ENNReal.toReal_ofReal (mul_nonneg (div_nonneg hM_pos.le h1g.le)
        (integral_nonneg hφ_nn))] at htr
  have hEigθ : 0 < ∫ s, (isHermitian_fimAt g πθ s).minEigenvalue ∂dθ := by
    have hmul := mul_pos (div_pos h1g hM_pos) hEig
    have hinv := mul_le_mul_of_nonneg_left hint_le (div_pos h1g hM_pos).le
    have hcancel : (1 - γ) / M * (M / (1 - γ)) = 1 := by field_simp [h1g.ne', hM_pos.ne']
    rw [← mul_assoc, hcancel, one_mul] at hinv
    exact lt_of_lt_of_le hmul hinv
  obtain ⟨hnn, hocc⟩ :=
    nonUniform_PL_affine_occ P hc hγ₀ hγ₁ hτ μ ρ g hg hg_bdd hQ hθ hEigθ
  refine ⟨hnn, hocc.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))⟩
  let Iθ := ∫ s, (isHermitian_fimAt g πθ s).minEigenvalue ∂dθ
  let IStar := ∫ s, (isHermitian_fimAt g πθ s).minEigenvalue ∂dStar
  have hIθ_ne : Iθ ≠ 0 := hEigθ.ne'
  have hIStar_ne : IStar ≠ 0 := hEig.ne'
  have hinv_le : Iθ⁻¹ ≤ (M / (1 - γ)) * IStar⁻¹ := by
    have h1 := mul_le_mul_of_nonneg_right hint_le
      (mul_pos (inv_pos.mpr hEigθ) (inv_pos.mpr hEig)).le
    have h2 : (M / (1 - γ) * Iθ) * (Iθ⁻¹ * IStar⁻¹) = M / (1 - γ) * IStar⁻¹ := by
      field_simp [hIθ_ne, hIStar_ne, h1g.ne']
    have h3 : IStar * (Iθ⁻¹ * IStar⁻¹) = Iθ⁻¹ := by field_simp [hIStar_ne]
    linarith
  have hsq_le : Iθ⁻¹ ^ 2 ≤ ((M / (1 - γ)) * IStar⁻¹) ^ 2 := by
    have hsq := sq_le_sq' (by linarith [inv_pos.mpr hEigθ, hinv_le]) hinv_le
    exact hsq
  have hconst_le : plConstAffineOcc P γ τ R μ ρ g hg hg_bdd θ ≤
      (2 * (1 - γ) * τ * Real.exp (-plLogRadius γ τ R))⁻¹ * M ^ 2 * IStar⁻¹ ^ 2 := by
    rw [plConstAffineOcc_def]
    calc (1 - γ) / (2 * τ * Real.exp (-plLogRadius γ τ R)) * Iθ⁻¹ ^ 2
        ≤ (1 - γ) / (2 * τ * Real.exp (-plLogRadius γ τ R)) * ((M / (1 - γ)) * IStar⁻¹) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_le (by positivity)
      _ = (2 * (1 - γ) * τ * Real.exp (-plLogRadius γ τ R))⁻¹ * M ^ 2 * IStar⁻¹ ^ 2 := by
          have hexp_ne : Real.exp (-plLogRadius γ τ R) ≠ 0 := (Real.exp_pos _).ne'
          field_simp [h1g.ne', hτ.ne', hexp_ne]
  exact hconst_le

/-- Appendix explicit PŁ inequality in the simplex setting (`L1092`, `L1099`). -/
theorem nonUniform_PL_appendix_simplex [Nonempty (Fin p)]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    {c : BoundedBorelMap (S × A) ℝ} (hc : ‖c‖ ≤ 1)
    {γ τ R M : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ)
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure S) [IsProbabilityMeasure ρ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (hg_sum : ∀ s a, ∑ i : Fin p, g (s, a) i = 1)
    (hQ : QRealizability P c γ τ hγ₀ hγ₁ μ g)
    {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ paramBall μ g hg hg_bdd R)
    (hM : ∀ E, MeasurableSet E →
      occupancyMeasure P γ ρ (optimalPolicy P c γ τ hγ₀ hγ₁ hτ μ) E ≤ ENNReal.ofReal M * ρ E)
    (hEig : 0 < ∫ s, (isHermitian_featureCovAt g (piTheta μ g hg hg_bdd θ) s).minEigenvalue
      ∂(occupancyMeasure P γ ρ (piTheta μ g hg hg_bdd θ))) :
    0 ≤ valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd θ) -
        optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ ∧
      valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd θ) -
        optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ ≤
        ((2 * (1 - γ) * τ * Real.exp (-plLogRadius γ τ R))⁻¹ * M ^ 2 *
          (∫ s, (isHermitian_featureCovAt g (piTheta μ g hg hg_bdd θ) s).minEigenvalue
            ∂(occupancyMeasure P γ ρ (piTheta μ g hg hg_bdd θ)))⁻¹ ^ 2) *
          ‖objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ‖ ^ 2 := by
  let πStar := optimalPolicy P c γ τ hγ₀ hγ₁ hτ μ
  have : IsProbabilityMeasure (occupancyMeasure P γ ρ πStar) :=
    isProbabilityMeasure_occupancyMeasure P hγ₀ hγ₁ ρ πStar
  have h1M : 1 ≤ M := one_le_of_probMeasure_le_smul hM
  have h1g : 0 < 1 - γ := sub_pos.mpr hγ₁
  have h1g_le : 1 - γ ≤ 1 := by linarith
  have hsq : (1 - γ) ^ 2 ≤ M ^ 2 := by nlinarith
  have hcoeff : 1 - γ ≤ (1 - γ)⁻¹ * M ^ 2 := by
    calc 1 - γ = (1 - γ)⁻¹ * (1 - γ) ^ 2 := by field_simp [h1g.ne']
      _ ≤ (1 - γ)⁻¹ * M ^ 2 := mul_le_mul_of_nonneg_left hsq (inv_pos.mpr h1g).le
  obtain ⟨hnn, hocc⟩ :=
    nonUniform_PL_simplex_occ P hc hγ₀ hγ₁ hτ μ ρ g hg hg_bdd hg_sum hQ hθ hEig
  refine ⟨hnn, hocc.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))⟩
  rw [plConstSimplexOcc_def]
  have hden_pos : 0 < 2 * τ * Real.exp (-plLogRadius γ τ R) := by positivity
  have hle1 : (1 - γ) / (2 * τ * Real.exp (-plLogRadius γ τ R)) ≤
      (2 * (1 - γ) * τ * Real.exp (-plLogRadius γ τ R))⁻¹ * M ^ 2 := by
    calc (1 - γ) / (2 * τ * Real.exp (-plLogRadius γ τ R))
        ≤ ((1 - γ)⁻¹ * M ^ 2) / (2 * τ * Real.exp (-plLogRadius γ τ R)) :=
          div_le_div_of_nonneg_right hcoeff hden_pos.le
      _ = (2 * (1 - γ) * τ * Real.exp (-plLogRadius γ τ R))⁻¹ * M ^ 2 := by
          field_simp [h1g.ne', hden_pos.ne']
  exact mul_le_mul_of_nonneg_right hle1 (sq_nonneg _)

end ExplicitPL

end Papers.arxiv_2605_24939

end
