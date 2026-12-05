module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumar Kshitij Patel, Rustem Islamov,
   Sebastian U Stich, Aurelien Lucchi, Eduard Gorbunov, Lingxiao Wang, "What's in a Smoothness
   Constant? Tighter Rates for Local SGD with Bounded Second-order Heterogeneity",
   arXiv:2607.14731 (v1), https://arxiv.org/abs/2607.14731v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14731.LowerFirstOrder

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Combined Lower Bounds (Theorem 4, Table 1, and Corollary 1)

This module formalizes the orthogonal direct sum of distributed optimization instances sharing a
common sample space, the combined deterministic lower bound (Theorem 4), a four-block Table 1
lower bound combining Theorem 4 with the
homogeneous `H B^2 / (KR)` and Bernoulli noise `min (H B^2) (\sigma B / \sqrt{MKR})` terms
(`\label{tab:rates}`; Table 1's fifth homogeneous stochastic drift term is imported by citation
to Glasgow et al. (2022)), and Corollary 1 from
`arXiv:2607.14731v1`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_14731.prodProjLeft`, `Papers.arxiv_2607_14731.prodProjRight`,
  `Papers.arxiv_2607_14731.prodInl`, `Papers.arxiv_2607_14731.prodInr`,
  `Papers.arxiv_2607_14731.prodVec`, `Papers.arxiv_2607_14731.ProblemInstance.sumSameDist`,
  `Papers.arxiv_2607_14731.inZetaStarTauClassAt_sumSameDist`,
  `Papers.arxiv_2607_14731.integral_subopt_sumSameDist`: orthogonal direct-sum combinators for
  `ProblemInstance`, heterogeneity preservation, and exact trajectory expectation splitting.
* `Papers.arxiv_2607_14731.exists_combined_lower_bound`,
  `Papers.arxiv_2607_14731.exists_combined_lower_bound_two`: Theorem 4 combining the second-order
  (`\zeta_\star = 0`) and first-order (`\tau = 0`) lower bounds on `EuclideanSpace ℝ (Fin 5)`.
* `Papers.arxiv_2607_14731.bernoulliDist`,
  `Papers.arxiv_2607_14731.ProblemInstance.ofDetBernoulli`,
  `Papers.arxiv_2607_14731.homBlock`, `Papers.arxiv_2607_14731.noiseBlock`,
  `Papers.arxiv_2607_14731.exists_table_combined_lower_bound`,
  `Papers.arxiv_2607_14731.exists_table_combined_lower_bound_low_noise`: four-term Table 1 lower
  bounds on `EuclideanSpace ℝ (Fin 8)` across all `η : ℝ`.
* `Papers.arxiv_2607_14731.exists_zeta_lower_bound`,
  `Papers.arxiv_2607_14731.exists_zeta_table_lower_bound`: Corollary 1 lower bounds for the
  uniform first-order heterogeneity class `\mathcal{P}^{H, B, \sigma}_\zeta`.

## Source correspondence

From `neurips_2026.tex` (`arXiv:2607.14731v1`):

* Section 3, Table 1 (`\label{tab:rates}`, lines 397–418) and Section 4.3, Theorem 4
  (`\label{thm:lsgd_lb_informal}`, lines 808–823): `exists_combined_lower_bound`,
  `exists_table_combined_lower_bound`, `exists_table_combined_lower_bound_low_noise`.
* Section 4.4, Corollary 1 (`\label{cor:zeta_lower_bound}`, lines 881–895):
  `exists_zeta_lower_bound`, `exists_zeta_table_lower_bound`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Finset
open scoped RealInnerProductSpace BigOperators

namespace Papers.arxiv_2607_14731

/-! ### 1. Orthogonal Direct Sums on `EuclideanSpace` and `ProblemInstance.sumSameDist` -/

section DirectSumSameDist

/-- Left coordinate projection `EuclideanSpace ℝ (Fin (d₁ + d₂)) →L[ℝ] EuclideanSpace ℝ (Fin d₁)`.
-/
def prodProjLeft (d₁ d₂ : ℕ) :
    EuclideanSpace ℝ (Fin (d₁ + d₂)) →L[ℝ] EuclideanSpace ℝ (Fin d₁) where
  toFun x := WithLp.toLp 2 (fun i : Fin d₁ ↦ x (Fin.castAdd d₂ i))
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Right coordinate projection `EuclideanSpace ℝ (Fin (d₁ + d₂)) →L[ℝ] EuclideanSpace ℝ (Fin d₂)`.
-/
def prodProjRight (d₁ d₂ : ℕ) :
    EuclideanSpace ℝ (Fin (d₁ + d₂)) →L[ℝ] EuclideanSpace ℝ (Fin d₂) where
  toFun x := WithLp.toLp 2 (fun j : Fin d₂ ↦ x (Fin.natAdd d₁ j))
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Left isometric embedding `EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin (d₁ + d₂))`.
-/
def prodInl (d₁ d₂ : ℕ) :
    EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin (d₁ + d₂)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x₁ ↦ WithLp.toLp 2 (Fin.addCases (fun i ↦ x₁ i) (fun _ ↦ 0))
      map_add' := fun _ _ ↦ by ext k; refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) k
      map_smul' := fun _ _ ↦ by ext k; refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) k }

/-- Right isometric embedding `EuclideanSpace ℝ (Fin d₂) →L[ℝ] EuclideanSpace ℝ (Fin (d₁ + d₂))`.
-/
def prodInr (d₁ d₂ : ℕ) :
    EuclideanSpace ℝ (Fin d₂) →L[ℝ] EuclideanSpace ℝ (Fin (d₁ + d₂)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x₂ ↦ WithLp.toLp 2 (Fin.addCases (fun _ ↦ 0) (fun j ↦ x₂ j))
      map_add' := fun _ _ ↦ by ext k; refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) k
      map_smul' := fun _ _ ↦ by ext k; refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) k }

/-- Orthogonal concatenation `prodVec x₁ x₂ := prodInl d₁ d₂ x₁ + prodInr d₁ d₂ x₂`. -/
def prodVec {d₁ d₂ : ℕ} (x₁ : EuclideanSpace ℝ (Fin d₁)) (x₂ : EuclideanSpace ℝ (Fin d₂)) :
    EuclideanSpace ℝ (Fin (d₁ + d₂)) :=
  prodInl d₁ d₂ x₁ + prodInr d₁ d₂ x₂

/-- Definitional formula for `prodVec`. -/
theorem prodVec_def {d₁ d₂ : ℕ} (x₁ : EuclideanSpace ℝ (Fin d₁))
    (x₂ : EuclideanSpace ℝ (Fin d₂)) :
    prodVec x₁ x₂ = prodInl d₁ d₂ x₁ + prodInr d₁ d₂ x₂ := by rfl

@[simp] private lemma prodProjLeft_apply {d₁ d₂ : ℕ} (x : EuclideanSpace ℝ (Fin (d₁ + d₂)))
    (i : Fin d₁) : prodProjLeft d₁ d₂ x i = x (Fin.castAdd d₂ i) := rfl

@[simp] private lemma prodProjRight_apply {d₁ d₂ : ℕ} (x : EuclideanSpace ℝ (Fin (d₁ + d₂)))
    (j : Fin d₂) : prodProjRight d₁ d₂ x j = x (Fin.natAdd d₁ j) := rfl

@[simp] private lemma prodVec_castAdd {d₁ d₂ : ℕ} (x₁ : EuclideanSpace ℝ (Fin d₁))
    (x₂ : EuclideanSpace ℝ (Fin d₂)) (i : Fin d₁) :
    prodVec x₁ x₂ (Fin.castAdd d₂ i) = x₁ i := by simp [prodVec_def, prodInl, prodInr]

@[simp] private lemma prodVec_natAdd {d₁ d₂ : ℕ} (x₁ : EuclideanSpace ℝ (Fin d₁))
    (x₂ : EuclideanSpace ℝ (Fin d₂)) (j : Fin d₂) :
    prodVec x₁ x₂ (Fin.natAdd d₁ j) = x₂ j := by simp [prodVec_def, prodInl, prodInr]

@[simp] private lemma prodProjLeft_prodVec {d₁ d₂ : ℕ} (x₁ : EuclideanSpace ℝ (Fin d₁))
    (x₂ : EuclideanSpace ℝ (Fin d₂)) : prodProjLeft d₁ d₂ (prodVec x₁ x₂) = x₁ := by ext i; simp

@[simp] private lemma prodProjRight_prodVec {d₁ d₂ : ℕ} (x₁ : EuclideanSpace ℝ (Fin d₁))
    (x₂ : EuclideanSpace ℝ (Fin d₂)) : prodProjRight d₁ d₂ (prodVec x₁ x₂) = x₂ := by ext j; simp

@[simp] private lemma prodVec_prodProj {d₁ d₂ : ℕ} (x : EuclideanSpace ℝ (Fin (d₁ + d₂))) :
    prodVec (prodProjLeft d₁ d₂ x) (prodProjRight d₁ d₂ x) = x := by
  ext k; refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) k

private lemma prodVec_sub {d₁ d₂ : ℕ} (x₁ y₁ : EuclideanSpace ℝ (Fin d₁))
    (x₂ y₂ : EuclideanSpace ℝ (Fin d₂)) :
    prodVec (x₁ - y₁) (x₂ - y₂) = prodVec x₁ x₂ - prodVec y₁ y₂ := by
  simp only [prodVec_def, map_sub]; abel

private lemma prodVec_smul {d₁ d₂ : ℕ} (c : ℝ) (x₁ : EuclideanSpace ℝ (Fin d₁))
    (x₂ : EuclideanSpace ℝ (Fin d₂)) :
    prodVec (c • x₁) (c • x₂) = c • prodVec x₁ x₂ := by simp only [prodVec_def, map_smul, smul_add]

private lemma prodVec_zero {d₁ d₂ : ℕ} :
    prodVec (0 : EuclideanSpace ℝ (Fin d₁)) (0 : EuclideanSpace ℝ (Fin d₂)) = 0 := by
  simp [prodVec_def]

private lemma finAvgVec_prodVec {α : Type*} [Fintype α] {d₁ d₂ : ℕ}
    (u : α → EuclideanSpace ℝ (Fin d₁)) (v : α → EuclideanSpace ℝ (Fin d₂)) :
    finAvgVec (fun a ↦ prodVec (u a) (v a)) = prodVec (finAvgVec u) (finAvgVec v) := by
  simp only [finAvgVec_def, prodVec_def, Finset.sum_add_distrib, ← map_sum, ← map_smul, smul_add]

private lemma inner_prodVec {d₁ d₂ : ℕ} (x₁ y₁ : EuclideanSpace ℝ (Fin d₁))
    (x₂ y₂ : EuclideanSpace ℝ (Fin d₂)) :
    ⟪prodVec x₁ x₂, prodVec y₁ y₂⟫ = ⟪x₁, y₁⟫ + ⟪x₂, y₂⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_add,
    prodVec_castAdd, prodVec_natAdd]

private lemma norm_prodVec_sq {d₁ d₂ : ℕ} (x₁ : EuclideanSpace ℝ (Fin d₁))
    (x₂ : EuclideanSpace ℝ (Fin d₂)) : ‖prodVec x₁ x₂‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
  simp_rw [← real_inner_self_eq_norm_sq, inner_prodVec]

private lemma norm_prodProj_sq_add {d₁ d₂ : ℕ} (x : EuclideanSpace ℝ (Fin (d₁ + d₂))) :
    ‖prodProjLeft d₁ d₂ x‖ ^ 2 + ‖prodProjRight d₁ d₂ x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [← norm_prodVec_sq, prodVec_prodProj]

private lemma hasFDerivAt_sum {d₁ d₂ : ℕ}
    {f₁ : EuclideanSpace ℝ (Fin d₁) → ℝ} {f₂ : EuclideanSpace ℝ (Fin d₂) → ℝ}
    {g₁ : EuclideanSpace ℝ (Fin d₁)} {g₂ : EuclideanSpace ℝ (Fin d₂)}
    {x : EuclideanSpace ℝ (Fin (d₁ + d₂))}
    (hf₁ : HasFDerivAt f₁ (innerSL ℝ g₁) (prodProjLeft d₁ d₂ x))
    (hf₂ : HasFDerivAt f₂ (innerSL ℝ g₂) (prodProjRight d₁ d₂ x)) :
    HasFDerivAt (fun z ↦ f₁ (prodProjLeft d₁ d₂ z) + f₂ (prodProjRight d₁ d₂ z))
      (innerSL ℝ (prodVec g₁ g₂)) x := by
  have hd := (hf₁.comp x (prodProjLeft d₁ d₂).hasFDerivAt).add
    (hf₂.comp x (prodProjRight d₁ d₂).hasFDerivAt)
  refine hd.congr_fderiv ?_
  ext v; simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  conv_rhs => rw [← prodVec_prodProj v]
  rw [inner_prodVec]

/-- Direct-sum smoothness: `f₁ ∘ prodProjLeft + f₂ ∘ prodProjRight` has `(max L₁ L₂)`-Lipschitz
gradient. -/
theorem hasLipschitzGrad_sum {d₁ d₂ : ℕ} {L₁ L₂ : ℝ}
    {f₁ : EuclideanSpace ℝ (Fin d₁) → ℝ}
    {g₁ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁)}
    {f₂ : EuclideanSpace ℝ (Fin d₂) → ℝ}
    {g₂ : EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂)}
    (h₁ : TauCeti.HasLipschitzGrad L₁ f₁ g₁) (h₂ : TauCeti.HasLipschitzGrad L₂ f₂ g₂) :
    TauCeti.HasLipschitzGrad (max L₁ L₂)
      (fun x ↦ f₁ (prodProjLeft d₁ d₂ x) + f₂ (prodProjRight d₁ d₂ x))
      (fun x ↦ prodVec (g₁ (prodProjLeft d₁ d₂ x)) (g₂ (prodProjRight d₁ d₂ x))) := by
  have hmax0 : 0 ≤ max L₁ L₂ := le_max_of_le_left h₁.nonneg
  refine ⟨hmax0, fun x ↦ hasFDerivAt_sum (h₁.hasFDerivAt _) (h₂.hasFDerivAt _), fun x y ↦ ?_⟩
  refine le_of_sq_le_sq ?_ (mul_nonneg hmax0 (norm_nonneg _))
  rw [← prodVec_sub, norm_prodVec_sq, mul_pow, ← norm_prodProj_sq_add (x - y), map_sub, map_sub]
  have hl1 := pow_le_pow_left₀ (norm_nonneg _)
    (h₁.lipschitz (prodProjLeft d₁ d₂ x) (prodProjLeft d₁ d₂ y)) 2
  have hl2 := pow_le_pow_left₀ (norm_nonneg _)
    (h₂.lipschitz (prodProjRight d₁ d₂ x) (prodProjRight d₁ d₂ y)) 2
  rw [mul_pow] at hl1 hl2
  have hm1 : L₁ ^ 2 ≤ (max L₁ L₂) ^ 2 := pow_le_pow_left₀ h₁.nonneg (le_max_left L₁ L₂) 2
  have hm2 : L₂ ^ 2 ≤ (max L₁ L₂) ^ 2 := pow_le_pow_left₀ h₂.nonneg (le_max_right L₁ L₂) 2
  nlinarith [sq_nonneg ‖prodProjLeft d₁ d₂ x - prodProjLeft d₁ d₂ y‖,
    sq_nonneg ‖prodProjRight d₁ d₂ x - prodProjRight d₁ d₂ y‖]

/-- Direct-sum convexity: `f₁ ∘ prodProjLeft + f₂ ∘ prodProjRight` is convex on `univ`. -/
theorem convexOn_sum {d₁ d₂ : ℕ}
    {f₁ : EuclideanSpace ℝ (Fin d₁) → ℝ} {f₂ : EuclideanSpace ℝ (Fin d₂) → ℝ}
    (h₁ : ConvexOn ℝ univ f₁) (h₂ : ConvexOn ℝ univ f₂) :
    ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin (d₁ + d₂)) ↦
      f₁ (prodProjLeft d₁ d₂ x) + f₂ (prodProjRight d₁ d₂ x)) :=
  (h₁.comp_linearMap (prodProjLeft d₁ d₂).toLinearMap).add
    (h₂.comp_linearMap (prodProjRight d₁ d₂).toLinearMap)

/-- Orthogonal direct sum of two `M`-client problem instances sharing a common sample space `𝒵`
and client distributions `P₁.dist = P₂.dist`. -/
def ProblemInstance.sumSameDist {M d₁ d₂ : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (P₁ : ProblemInstance M d₁ 𝒵) (P₂ : ProblemInstance M d₂ 𝒵) :
    ProblemInstance M (d₁ + d₂) 𝒵 where
  dist := P₁.dist
  loss x z := P₁.loss (prodProjLeft d₁ d₂ x) z + P₂.loss (prodProjRight d₁ d₂ x) z
  gradLoss x z :=
    prodVec (P₁.gradLoss (prodProjLeft d₁ d₂ x) z) (P₂.gradLoss (prodProjRight d₁ d₂ x) z)
  F m x := P₁.F m (prodProjLeft d₁ d₂ x) + P₂.F m (prodProjRight d₁ d₂ x)
  gradF m x :=
    prodVec (P₁.gradF m (prodProjLeft d₁ d₂ x)) (P₂.gradF m (prodProjRight d₁ d₂ x))

/-- Distribution projection for `ProblemInstance.sumSameDist`. -/
@[simp]
theorem sumSameDist_dist {M d₁ d₂ : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (P₁ : ProblemInstance M d₁ 𝒵) (P₂ : ProblemInstance M d₂ 𝒵) :
    (P₁.sumSameDist P₂).dist = P₁.dist := by rfl

/-- Global objective formula for `ProblemInstance.sumSameDist`. -/
theorem sumSameDist_globalObj {M d₁ d₂ : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (P₁ : ProblemInstance M d₁ 𝒵) (P₂ : ProblemInstance M d₂ 𝒵)
    (x : EuclideanSpace ℝ (Fin (d₁ + d₂))) :
    (P₁.sumSameDist P₂).globalObj x =
      P₁.globalObj (prodProjLeft d₁ d₂ x) + P₂.globalObj (prodProjRight d₁ d₂ x) := by
  simp only [ProblemInstance.globalObj_def, ProblemInstance.sumSameDist, finAvg_add]

/-- Global gradient formula for `ProblemInstance.sumSameDist`. -/
theorem sumSameDist_globalGrad {M d₁ d₂ : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (P₁ : ProblemInstance M d₁ 𝒵) (P₂ : ProblemInstance M d₂ 𝒵)
    (x : EuclideanSpace ℝ (Fin (d₁ + d₂))) :
    (P₁.sumSameDist P₂).globalGrad x =
      prodVec (P₁.globalGrad (prodProjLeft d₁ d₂ x)) (P₂.globalGrad (prodProjRight d₁ d₂ x)) := by
  simp only [ProblemInstance.globalGrad_def, ProblemInstance.sumSameDist, finAvgVec_prodVec]

/-- Base class membership `InProblemClassAt` for `P₁.sumSameDist P₂` when `P₁.dist = P₂.dist`. -/
theorem inProblemClassAt_sumSameDist {M d₁ d₂ : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {P₁ : ProblemInstance M d₁ 𝒵} {P₂ : ProblemInstance M d₂ 𝒵}
    {H₁ B₁ σ₁ H₂ B₂ σ₂ H B σ : ℝ}
    {xStar₁ : EuclideanSpace ℝ (Fin d₁)} {xStar₂ : EuclideanSpace ℝ (Fin d₂)}
    (hdist : P₁.dist = P₂.dist)
    (h₁ : InProblemClassAt P₁ H₁ B₁ σ₁ xStar₁) (h₂ : InProblemClassAt P₂ H₂ B₂ σ₂ xStar₂)
    (hH : max H₁ H₂ ≤ H) (hB0 : 0 ≤ B) (hB : B₁ ^ 2 + B₂ ^ 2 ≤ B ^ 2)
    (hσ0 : 0 ≤ σ) (hσ : σ₁ ^ 2 + σ₂ ^ 2 ≤ σ ^ 2) :
    InProblemClassAt (P₁.sumSameDist P₂) H B σ (prodVec xStar₁ xStar₂) := by
  have hH0 : 0 ≤ H := (le_max_of_le_left h₁.H_nonneg).trans hH
  have hp₁ : Measurable (fun p : EuclideanSpace ℝ (Fin (d₁ + d₂)) × 𝒵 ↦
      (prodProjLeft d₁ d₂ p.1, p.2)) :=
    ((prodProjLeft d₁ d₂).continuous.measurable.comp measurable_fst).prodMk measurable_snd
  have hp₂ : Measurable (fun p : EuclideanSpace ℝ (Fin (d₁ + d₂)) × 𝒵 ↦
      (prodProjRight d₁ d₂ p.1, p.2)) :=
    ((prodProjRight d₁ d₂).continuous.measurable.comp measurable_fst).prodMk measurable_snd
  refine InProblemClassAt.mk h₁.M_pos hH0 hB0 hσ0 (fun m ↦ h₁.isProbabilityMeasure m)
    ((h₁.measurable_loss.comp hp₁).add (h₂.measurable_loss.comp hp₂))
    (((prodInl d₁ d₂).continuous.measurable.comp (h₁.measurable_gradLoss.comp hp₁)).add
      ((prodInr d₁ d₂).continuous.measurable.comp (h₂.measurable_gradLoss.comp hp₂)))
    (fun x z ↦ hasFDerivAt_sum (h₁.hasFDerivAt_loss _ z) (h₂.hasFDerivAt_loss _ z))
    ?_ (fun m ↦ convexOn_sum (h₁.convexOn m) (h₂.convexOn m))
    (fun m ↦ (hasLipschitzGrad_sum (h₁.hasLipschitzGrad m) (h₂.hasLipschitzGrad m)).mono hH)
    ?_ ?_ ?_ ?_
  · intro m x
    have hd : P₁.dist m = P₂.dist m := congr_fun hdist m
    have hi1 := h₁.integrable_loss m (prodProjLeft d₁ d₂ x)
    have hi2 : Integrable (P₂.loss (prodProjRight d₁ d₂ x)) (P₁.dist m) :=
      hd ▸ h₂.integrable_loss m (prodProjRight d₁ d₂ x)
    refine ⟨hi1.add hi2, ?_⟩
    dsimp [ProblemInstance.sumSameDist]
    rw [integral_add hi1 hi2, h₁.integral_loss, hd, h₂.integral_loss]
  · intro m x
    have hd : P₁.dist m = P₂.dist m := congr_fun hdist m
    have hi1 := h₁.integrable_gradLoss m (prodProjLeft d₁ d₂ x)
    have hi2 : Integrable (P₂.gradLoss (prodProjRight d₁ d₂ x)) (P₁.dist m) :=
      hd ▸ h₂.integrable_gradLoss m (prodProjRight d₁ d₂ x)
    have hc1 := (prodInl d₁ d₂).integrable_comp hi1; have hc2 := (prodInr d₁ d₂).integrable_comp hi2
    refine ⟨hc1.add hc2, ?_⟩
    dsimp [ProblemInstance.sumSameDist, prodVec]
    rw [integral_add hc1 hc2, (prodInl d₁ d₂).integral_comp_comm hi1,
      (prodInr d₁ d₂).integral_comp_comm hi2, h₁.unbiased, hd, h₂.unbiased]
  · intro m x
    have hd : P₁.dist m = P₂.dist m := congr_fun hdist m
    have hi1 := h₁.integrable_noise_sq m (prodProjLeft d₁ d₂ x)
    have hi2 : Integrable
        (fun z ↦ ‖P₂.gradLoss (prodProjRight d₁ d₂ x) z -
          P₂.gradF m (prodProjRight d₁ d₂ x)‖ ^ 2) (P₁.dist m) :=
      hd ▸ h₂.integrable_noise_sq m (prodProjRight d₁ d₂ x)
    have hrew : (fun z : 𝒵 ↦
        ‖prodVec (P₁.gradLoss (prodProjLeft d₁ d₂ x) z) (P₂.gradLoss (prodProjRight d₁ d₂ x) z) -
          prodVec (P₁.gradF m (prodProjLeft d₁ d₂ x))
            (P₂.gradF m (prodProjRight d₁ d₂ x))‖ ^ 2) =
        fun z ↦ ‖P₁.gradLoss (prodProjLeft d₁ d₂ x) z -
            P₁.gradF m (prodProjLeft d₁ d₂ x)‖ ^ 2 +
          ‖P₂.gradLoss (prodProjRight d₁ d₂ x) z -
            P₂.gradF m (prodProjRight d₁ d₂ x)‖ ^ 2 := by
      ext z; rw [← prodVec_sub, norm_prodVec_sq]
    dsimp [ProblemInstance.sumSameDist]
    refine ⟨hrew ▸ hi1.add hi2, ?_⟩
    rw [hrew, integral_add hi1 hi2]
    have hv2 : ∫ z, ‖P₂.gradLoss (prodProjRight d₁ d₂ x) z -
        P₂.gradF m (prodProjRight d₁ d₂ x)‖ ^ 2 ∂(P₁.dist m) ≤ σ₂ ^ 2 :=
      hd ▸ h₂.variance_le m (prodProjRight d₁ d₂ x)
    exact (add_le_add (h₁.variance_le m _) hv2).trans hσ
  · intro x _
    change (P₁.sumSameDist P₂).globalObj (prodVec xStar₁ xStar₂) ≤
      (P₁.sumSameDist P₂).globalObj x
    rw [sumSameDist_globalObj, sumSameDist_globalObj, prodProjLeft_prodVec,
      prodProjRight_prodVec]
    exact add_le_add (h₁.globalObj_xStar_le _) (h₂.globalObj_xStar_le _)
  · refine le_of_sq_le_sq ?_ hB0
    rw [norm_prodVec_sq]
    exact (add_le_add (pow_le_pow_left₀ (norm_nonneg _) h₁.norm_xStar_le 2)
      (pow_le_pow_left₀ (norm_nonneg _) h₂.norm_xStar_le 2)).trans hB

/-- Full `\mathcal{P}^{H, B, \sigma}_{\zeta_\star, \tau}` membership for `P₁.sumSameDist P₂`. -/
theorem inZetaStarTauClassAt_sumSameDist {M d₁ d₂ : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {P₁ : ProblemInstance M d₁ 𝒵} {P₂ : ProblemInstance M d₂ 𝒵}
    {H₁ B₁ σ₁ ζ₁ τ₁ H₂ B₂ σ₂ ζ₂ τ₂ H B σ ζStar τ : ℝ}
    {xStar₁ : EuclideanSpace ℝ (Fin d₁)} {xStar₂ : EuclideanSpace ℝ (Fin d₂)}
    (hdist : P₁.dist = P₂.dist)
    (h₁ : InZetaStarTauClassAt P₁ H₁ B₁ σ₁ ζ₁ τ₁ xStar₁)
    (h₂ : InZetaStarTauClassAt P₂ H₂ B₂ σ₂ ζ₂ τ₂ xStar₂)
    (hH : max H₁ H₂ ≤ H) (hB0 : 0 ≤ B) (hB : B₁ ^ 2 + B₂ ^ 2 ≤ B ^ 2)
    (hσ0 : 0 ≤ σ) (hσ : σ₁ ^ 2 + σ₂ ^ 2 ≤ σ ^ 2)
    (hζ0 : 0 ≤ ζStar) (hζ : ζ₁ ^ 2 + ζ₂ ^ 2 ≤ ζStar ^ 2) (hτ : max τ₁ τ₂ ≤ τ) :
    InZetaStarTauClassAt (P₁.sumSameDist P₂) H B σ ζStar τ (prodVec xStar₁ xStar₂) := by
  obtain ⟨h₁_base, h₁_zeta, h₁_tau⟩ := inZetaStarTauClassAt_iff.mp h₁
  obtain ⟨h₂_base, h₂_zeta, h₂_tau⟩ := inZetaStarTauClassAt_iff.mp h₂
  rw [hasOptHeterogeneity_iff] at h₁_zeta h₂_zeta
  rw [hasSecondOrderHeterogeneity_iff] at h₁_tau h₂_tau
  have hτ0 : 0 ≤ τ := h₁_tau.1.trans ((le_max_left τ₁ τ₂).trans hτ)
  rw [inZetaStarTauClassAt_iff, hasOptHeterogeneity_iff, hasSecondOrderHeterogeneity_iff]
  refine ⟨inProblemClassAt_sumSameDist hdist h₁_base h₂_base hH hB0 hB hσ0 hσ,
    ⟨hζ0, ?_⟩, ⟨hτ0, fun x y ↦ ?_⟩⟩
  · have hrew : (fun m : Fin M ↦ ‖(P₁.sumSameDist P₂).gradF m (prodVec xStar₁ xStar₂)‖ ^ 2) =
        fun m ↦ ‖P₁.gradF m xStar₁‖ ^ 2 + ‖P₂.gradF m xStar₂‖ ^ 2 := by
      ext m; dsimp [ProblemInstance.sumSameDist]
      rw [prodProjLeft_prodVec, prodProjRight_prodVec, norm_prodVec_sq]
    rw [hrew, finAvg_add]
    exact (add_le_add h₁_zeta.2 h₂_zeta.2).trans hζ
  · have hrew : (fun m : Fin M ↦
        ‖((P₁.sumSameDist P₂).gradF m x - (P₁.sumSameDist P₂).gradF m y) -
          ((P₁.sumSameDist P₂).globalGrad x - (P₁.sumSameDist P₂).globalGrad y)‖ ^ 2) =
        fun m ↦
          ‖(P₁.gradF m (prodProjLeft d₁ d₂ x) - P₁.gradF m (prodProjLeft d₁ d₂ y)) -
            (P₁.globalGrad (prodProjLeft d₁ d₂ x) -
              P₁.globalGrad (prodProjLeft d₁ d₂ y))‖ ^ 2 +
          ‖(P₂.gradF m (prodProjRight d₁ d₂ x) - P₂.gradF m (prodProjRight d₁ d₂ y)) -
            (P₂.globalGrad (prodProjRight d₁ d₂ x) -
              P₂.globalGrad (prodProjRight d₁ d₂ y))‖ ^ 2 := by
      ext m; rw [sumSameDist_globalGrad, sumSameDist_globalGrad]
      dsimp only [ProblemInstance.sumSameDist]
      rw [← prodVec_sub, ← prodVec_sub, ← prodVec_sub, norm_prodVec_sq]
    rw [hrew, finAvg_add]
    have ht1 := h₁_tau.2 (prodProjLeft d₁ d₂ x) (prodProjLeft d₁ d₂ y)
    have ht2 := h₂_tau.2 (prodProjRight d₁ d₂ x) (prodProjRight d₁ d₂ y)
    have hτ1 : τ₁ ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ h₁_tau.1 ((le_max_left τ₁ τ₂).trans hτ) 2
    have hτ2 : τ₂ ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ h₂_tau.1 ((le_max_right τ₁ τ₂).trans hτ) 2
    rw [← norm_prodProj_sq_add (x - y), map_sub, map_sub]
    nlinarith [sq_nonneg ‖prodProjLeft d₁ d₂ x - prodProjLeft d₁ d₂ y‖,
      sq_nonneg ‖prodProjRight d₁ d₂ x - prodProjRight d₁ d₂ y‖]

private lemma localSGD_sumSameDist {M d₁ d₂ : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (P₁ : ProblemInstance M d₁ 𝒵) (P₂ : ProblemInstance M d₂ 𝒵) (K : ℕ) (η : ℝ) :
    ∀ (t : ℕ) (ω : SampleHist M 𝒵 t) (m : Fin M),
      localSGD (P₁.sumSameDist P₂) K η t ω m =
        prodVec (localSGD P₁ K η t ω m) (localSGD P₂ K η t ω m)
  | 0, _, _ => by simp only [localSGD_zero, prodVec_zero]
  | t + 1, ω', m => by
    have ih := fun n ↦ localSGD_sumSameDist P₁ P₂ K η t (histInit ω') n
    have hhalf : tentativeLocalSGD (P₁.sumSameDist P₂) K η t (histInit ω') (histLast ω') =
        fun n ↦ prodVec (tentativeLocalSGD P₁ K η t (histInit ω') (histLast ω') n)
          (tentativeLocalSGD P₂ K η t (histInit ω') (histLast ω') n) := by
      funext n
      rw [tentativeLocalSGD_def, tentativeLocalSGD_def, tentativeLocalSGD_def, ih n]
      change prodVec _ _ - η • prodVec
          (P₁.gradLoss (prodProjLeft d₁ d₂ (prodVec _ _)) (histLast ω' n))
          (P₂.gradLoss (prodProjRight d₁ d₂ (prodVec _ _)) (histLast ω' n)) = _
      rw [prodProjLeft_prodVec, prodProjRight_prodVec, ← prodVec_smul, ← prodVec_sub]
    by_cases hmod : (t + 1) % K = 0
    · rw [localSGD_succ_of_mod_eq_zero _ η hmod, localSGD_succ_of_mod_eq_zero _ η hmod,
        localSGD_succ_of_mod_eq_zero _ η hmod, hhalf, finAvgVec_prodVec]
    · rw [localSGD_succ_of_mod_ne_zero _ η hmod, localSGD_succ_of_mod_ne_zero _ η hmod,
        localSGD_succ_of_mod_ne_zero _ η hmod, hhalf]

private lemma ghostIter_sumSameDist {M d₁ d₂ : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (P₁ : ProblemInstance M d₁ 𝒵) (P₂ : ProblemInstance M d₂ 𝒵)
    (K : ℕ) (η : ℝ) (t : ℕ) (ω : SampleHist M 𝒵 t) :
    ghostIter (P₁.sumSameDist P₂) K η t ω =
      prodVec (ghostIter P₁ K η t ω) (ghostIter P₂ K η t ω) := by
  have hls : localSGD (P₁.sumSameDist P₂) K η t ω =
      fun m ↦ prodVec (localSGD P₁ K η t ω m) (localSGD P₂ K η t ω m) :=
    funext (localSGD_sumSameDist P₁ P₂ K η t ω)
  rw [ghostIter_def, ghostIter_def, ghostIter_def, hls]
  exact finAvgVec_prodVec _ _

/-- Exact additive splitting of expected suboptimality for `ghostIter` under `sumSameDist`. -/
theorem integral_subopt_sumSameDist {M d₁ d₂ : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {P₁ : ProblemInstance M d₁ 𝒵} {P₂ : ProblemInstance M d₂ 𝒵}
    {H₁ B₁ σ₁ H₂ B₂ σ₂ : ℝ}
    {xStar₁ : EuclideanSpace ℝ (Fin d₁)} {xStar₂ : EuclideanSpace ℝ (Fin d₂)}
    (hdist : P₁.dist = P₂.dist)
    (h₁ : InProblemClassAt P₁ H₁ B₁ σ₁ xStar₁) (h₂ : InProblemClassAt P₂ H₂ B₂ σ₂ xStar₂)
    (K : ℕ) (η : ℝ) (t : ℕ) :
    ∫ ω, ((P₁.sumSameDist P₂).globalObj (ghostIter (P₁.sumSameDist P₂) K η t ω) -
        (P₁.sumSameDist P₂).globalObj (prodVec xStar₁ xStar₂))
        ∂((P₁.sumSameDist P₂).histLaw t) =
      (∫ ω, (P₁.globalObj (ghostIter P₁ K η t ω) - P₁.globalObj xStar₁) ∂(P₁.histLaw t)) +
      (∫ ω, (P₂.globalObj (ghostIter P₂ K η t ω) - P₂.globalObj xStar₂) ∂(P₂.histLaw t)) := by
  have hlaw1 : (P₁.sumSameDist P₂).histLaw t = P₁.histLaw t := by
    simp only [ProblemInstance.histLaw_def, ProblemInstance.stepLaw_def, sumSameDist_dist]
  have hlaw2 : P₂.histLaw t = P₁.histLaw t := by
    simp only [ProblemInstance.histLaw_def, ProblemInstance.stepLaw_def, hdist]
  have hi1 := h₁.integrable_globalObj_ghostIter_sub K η t
  have hi2 : Integrable (fun ω ↦ P₂.globalObj (ghostIter P₂ K η t ω) - P₂.globalObj xStar₂)
      (P₁.histLaw t) :=
    hlaw2 ▸ h₂.integrable_globalObj_ghostIter_sub K η t
  have hpt : (fun ω ↦ (P₁.sumSameDist P₂).globalObj (ghostIter (P₁.sumSameDist P₂) K η t ω) -
      (P₁.sumSameDist P₂).globalObj (prodVec xStar₁ xStar₂)) =
      fun ω ↦ (P₁.globalObj (ghostIter P₁ K η t ω) - P₁.globalObj xStar₁) +
        (P₂.globalObj (ghostIter P₂ K η t ω) - P₂.globalObj xStar₂) := by
    ext ω
    rw [sumSameDist_globalObj, sumSameDist_globalObj, ghostIter_sumSameDist,
      prodProjLeft_prodVec, prodProjRight_prodVec, prodProjLeft_prodVec, prodProjRight_prodVec]
    ring
  rw [hlaw1, hlaw2, hpt, integral_add hi1 hi2]

end DirectSumSameDist

/-! ### 2. Combined Deterministic Lower Bound (Theorem 4, `thm:lsgd_lb_informal`) -/

section Theorem4

private lemma scale_tauZeroTarget_le {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {R : ℕ} {H B ζStar : ℝ} (hH : 0 ≤ H) :
    c ^ 2 * tauZeroTarget R H B ζStar ≤ tauZeroTarget R H (c * B) ζStar := by
  rw [tauZeroTarget_def, tauZeroTarget_def, mul_min_of_nonneg _ _ (sq_nonneg c),
    mul_min_of_nonneg _ _ (sq_nonneg c)]
  refine min_le_min ?_ (min_le_min ?_ ?_)
  · rw [mul_pow]; linarith [show c ^ 2 * (H * B ^ 2) = H * (c ^ 2 * B ^ 2) by ring]
  · exact mul_le_of_le_one_left (div_nonneg (sq_nonneg _) hH) (pow_le_one₀ hc0 hc1)
  · rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg R) _)
    rw [mul_pow, show H * ζStar ^ 2 * (c ^ 4 * B ^ 4) =
      c ^ 4 * (H * ζStar ^ 2 * B ^ 4) by ring, Real.mul_rpow (pow_nonneg hc0 4) (by positivity)]
    have hc4 : c ^ 2 ≤ (c ^ 4) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_natCast c 4, ← Real.rpow_mul hc0, ← Real.rpow_natCast c 2]
      rcases hc0.eq_or_lt with rfl | hpos
      · norm_num
      · exact Real.rpow_le_rpow_of_exponent_ge hpos hc1 (by norm_num)
    exact mul_le_mul_of_nonneg_right hc4 (Real.rpow_nonneg (by positivity) _)

private lemma half_tauZeroTarget_le_div_sqrt2 {R : ℕ} {H B ζStar : ℝ} (hH : 0 ≤ H) :
    (1 / 2 : ℝ) * tauZeroTarget R H B ζStar ≤ tauZeroTarget R H (B / Real.sqrt 2) ζStar := by
  have h1s : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
  have hle : 1 / Real.sqrt 2 ≤ 1 := (div_le_one (Real.sqrt_pos.mpr zero_lt_two)).mpr
    (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))
  simpa only [h1s, one_div_mul_eq_div] using scale_tauZeroTarget_le (by positivity) hle hH

/-- **Combined deterministic lower bound (Theorem 4)** for
arbitrary `M ≥ 2`: there exists a deterministic convex `H`-smooth instance in
`\mathcal{P}^{H, B, \sigma}_{\zeta_\star, \tau}` on `EuclideanSpace ℝ (Fin 5)` whose final Local
SGD iterate `\bar{x}_{KR}` incurs expected suboptimality at least
`(1 / 331776) * (min (H B^2 / R) (\tau B^2 / \sqrt{R}) + tauZeroTarget R H B \zeta_\star)` for
every step-size `η : ℝ`. -/
theorem exists_combined_lower_bound {M K R : ℕ} (hM : 2 ≤ M) (hK : 2 ≤ K) (hR : 1 ≤ R)
    {H B σ ζStar τ : ℝ} (hH : 0 ≤ H) (hB : 0 ≤ B) (hσ : 0 ≤ σ) (hζ : 0 ≤ ζStar) (hτ : 0 ≤ τ) :
    ∃ (P : ProblemInstance M 5 (Fin M)) (xStar : EuclideanSpace ℝ (Fin 5)),
      InZetaStarTauClassAt P H B σ ζStar τ xStar ∧
        ∀ η : ℝ,
          (1 / 331776 : ℝ) *
              (min (H * B ^ 2 / (R : ℝ)) (τ * B ^ 2 / Real.sqrt (R : ℝ)) +
                tauZeroTarget R H B ζStar) ≤
            ∫ ω, (P.globalObj (ghostIter P K η (K * R) ω) - P.globalObj xStar)
              ∂(P.histLaw (K * R)) := by
  let B₀ : ℝ := B / Real.sqrt 2; have hB₀ : 0 ≤ B₀ := div_nonneg hB (Real.sqrt_nonneg 2)
  have hB_sq : B₀ ^ 2 + B₀ ^ 2 ≤ B ^ 2 := by
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    dsimp only [B₀]; rw [div_pow, h2]; ring_nf; exact le_rfl
  let P₁ := secondOrderInstance M R H B₀ τ; let P₂ := tauZeroInstance M R H B₀ ζStar
  let P := P₁.sumSameDist P₂; let xStar := prodVec (secondOrderOpt B₀) (tauZeroOpt B₀)
  have hdist : P₁.dist = P₂.dist := by
    ext m
    simp only [P₁, P₂, secondOrderInstance_def, tauZeroInstance_def,
      ProblemInstance.ofDeterministic_dist]
  have h1 := inZetaStarTauClassAt_secondOrderInstance (R := R) hM hR hH hB₀ le_rfl hτ
  have h2 := inZetaStarTauClassAt_tauZeroInstance (R := R) hM hH hB₀ le_rfl hζ
  have h1_base := (inZetaStarTauClassAt_iff.mp h1).1
  have h2_base := (inZetaStarTauClassAt_iff.mp h2).1
  have hinst : InZetaStarTauClassAt P H B σ ζStar τ xStar :=
    inZetaStarTauClassAt_sumSameDist hdist h1 h2 (max_self H).le hB hB_sq hσ
      (by rw [zero_pow two_ne_zero, zero_add]; exact sq_nonneg σ) hζ
      (by rw [zero_pow two_ne_zero, zero_add]) (by rw [max_eq_left hτ])
  refine ⟨P, xStar, hinst, fun η ↦ ?_⟩
  rw [integral_subopt_sumSameDist hdist h1_base h2_base K η (K * R)]
  have hdet1 := secondOrder_detGhostIter_subopt_ge hM (by omega : 1 ≤ K) hR hH B₀ hτ η
  have hdet2 := tauZero_detGhostIter_subopt_ge hM hK hR hH hB₀ hζ η
  rw [secondOrderInstance_def] at h1_base hdet1; rw [tauZeroInstance_def] at h2_base hdet2
  rw [← integral_globalObj_ghostIter_ofDeterministic h1_base K η (K * R),
    ← secondOrderInstance_def] at hdet1
  rw [← integral_globalObj_ghostIter_ofDeterministic h2_base K η (K * R),
    ← tauZeroInstance_def] at hdet2
  have hhalf1 : (1 / 331776 : ℝ) * min (H * B ^ 2 / (R : ℝ)) (τ * B ^ 2 / Real.sqrt (R : ℝ)) ≤
      (3 / 256 : ℝ) * min (H * B₀ ^ 2 / (R : ℝ)) (τ * B₀ ^ 2 / Real.sqrt (R : ℝ)) := by
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    rw [show H * B₀ ^ 2 / (R : ℝ) = (1 / 2 : ℝ) * (H * B ^ 2 / (R : ℝ)) by
        dsimp only [B₀]; rw [div_pow, h2]; ring,
      show τ * B₀ ^ 2 / Real.sqrt (R : ℝ) = (1 / 2 : ℝ) * (τ * B ^ 2 / Real.sqrt (R : ℝ)) by
        dsimp only [B₀]; rw [div_pow, h2]; ring, ← mul_min_of_nonneg _ _ (by norm_num)]
    have hnn : 0 ≤ min (H * B ^ 2 / (R : ℝ)) (τ * B ^ 2 / Real.sqrt (R : ℝ)) :=
      le_min (by positivity) (by positivity)
    nlinarith
  have hhalf2 : (1 / 331776 : ℝ) * tauZeroTarget R H B ζStar ≤
      (1 / 165888 : ℝ) * tauZeroTarget R H B₀ ζStar := by
    have hle := half_tauZeroTarget_le_div_sqrt2 (R := R) (B := B) (ζStar := ζStar) hH; nlinarith
  linarith

/-- Two-client (`M = 2`) specialization of Theorem 4. -/
theorem exists_combined_lower_bound_two {K R : ℕ} (hK : 2 ≤ K) (hR : 1 ≤ R)
    {H B ζStar τ : ℝ} (hH : 0 ≤ H) (hB : 0 ≤ B) (hζ : 0 ≤ ζStar) (hτ : 0 ≤ τ) :
    ∃ (P : ProblemInstance 2 5 (Fin 2)) (xStar : EuclideanSpace ℝ (Fin 5)),
      InZetaStarTauClassAt P H B 0 ζStar τ xStar ∧
        ∀ η : ℝ, 0 < η →
          (1 / 331776 : ℝ) *
              (min (H * B ^ 2 / (R : ℝ)) (τ * B ^ 2 / Real.sqrt (R : ℝ)) +
                tauZeroTarget R H B ζStar) ≤
            ∫ ω, (P.globalObj (ghostIter P K η (K * R) ω) - P.globalObj xStar)
              ∂(P.histLaw (K * R)) := by
  obtain ⟨P, xStar, hP, hlb⟩ := exists_combined_lower_bound (le_refl 2) hK hR hH hB le_rfl hζ hτ
  exact ⟨P, xStar, hP, fun η _ ↦ hlb η⟩

end Theorem4

/-! ### 3. Bernoulli Lifting, Homogeneous `HB^2/(KR)` Block, and Stochastic Noise Block -/

section TableBlocks

/-- Uniform Bernoulli sample distribution `((m, true) + (m, false)) / 2` on `Fin M × Bool`. -/
def bernoulliDist (M : ℕ) (m : Fin M) : Measure (Fin M × Bool) :=
  (2⁻¹ : ENNReal) • (Measure.dirac (m, true) + Measure.dirac (m, false))

/-- Definitional formula for `bernoulliDist`. -/
theorem bernoulliDist_def (M : ℕ) (m : Fin M) :
    bernoulliDist M m = (2⁻¹ : ENNReal) • (Measure.dirac (m, true) + Measure.dirac (m, false)) := by
  rfl

/-- Lift a deterministic `(F, gradF)` instance onto the shared sample space `Fin M × Bool` with
`bernoulliDist M`. -/
def ProblemInstance.ofDetBernoulli {M d : ℕ}
    (F : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ProblemInstance M d (Fin M × Bool) where
  dist := bernoulliDist M
  loss x z := F z.1 x
  gradLoss x z := gradF z.1 x
  F := F
  gradF := gradF

/-- Distribution projection for `ProblemInstance.ofDetBernoulli`. -/
@[simp]
theorem ofDetBernoulli_dist {M d : ℕ}
    (F : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    (ProblemInstance.ofDetBernoulli F gradF).dist = bernoulliDist M := by rfl

private lemma isProbabilityMeasure_bernoulliDist (M : ℕ) (m : Fin M) :
    IsProbabilityMeasure (bernoulliDist M m) := by
  refine ⟨?_⟩
  simp only [bernoulliDist, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    indicator_univ, Pi.one_apply, smul_eq_mul]
  rw [show (1 : ENNReal) + 1 = 2 by norm_num]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

private lemma hint_bernoulli {M : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (m : Fin M) (g : Fin M × Bool → E) :
    Integrable g (bernoulliDist M m) ∧
      ∫ z, g z ∂(bernoulliDist M m) = (2⁻¹ : ℝ) • (g (m, true) + g (m, false)) := by
  have hi_t : Integrable g (Measure.dirac (m, true)) := integrable_dirac (by simp)
  have hi_f : Integrable g (Measure.dirac (m, false)) := integrable_dirac (by simp)
  refine ⟨(hi_t.add_measure hi_f).smul_measure (ENNReal.inv_ne_top.mpr two_ne_zero), ?_⟩
  rw [bernoulliDist, integral_smul_measure, integral_add_measure hi_t hi_f, integral_dirac,
    integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat]

private lemma inZetaStarTauClassAt_ofDetBernoulli {M d : ℕ}
    {F : Fin M → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {H B σ₀ ζStar τ : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    (h : InZetaStarTauClassAt (ProblemInstance.ofDeterministic F gradF) H B σ₀ ζStar τ xStar) :
    InZetaStarTauClassAt (ProblemInstance.ofDetBernoulli F gradF) H B 0 ζStar τ xStar := by
  obtain ⟨hP0, hζ, hτ⟩ := inZetaStarTauClassAt_iff.mp h
  have hsmooth := hP0.hasLipschitzGrad; have hconv := hP0.convexOn; have hmin := hP0.isMinOn
  simp only [ProblemInstance.ofDeterministic_F, ProblemInstance.ofDeterministic_gradF] at hsmooth
  simp only [ProblemInstance.ofDeterministic_F] at hconv
  have hmin' : IsMinOn (ProblemInstance.ofDetBernoulli F gradF).globalObj univ xStar :=
    fun x hx ↦ by
      have hmx := hmin hx
      simpa only [ProblemInstance.globalObj_def, ProblemInstance.ofDeterministic_F,
        ProblemInstance.ofDetBernoulli] using hmx
  have hbase : InProblemClassAt (ProblemInstance.ofDetBernoulli F gradF) H B 0 xStar := by
    refine InProblemClassAt.mk hP0.M_pos hP0.H_nonneg hP0.B_nonneg le_rfl
      (fun m ↦ isProbabilityMeasure_bernoulliDist M m)
      (measurable_from_prod_countable_left fun z ↦ (hsmooth z.1).continuous.measurable)
      (measurable_from_prod_countable_left fun z ↦ (hsmooth z.1).continuous_grad.measurable)
      (fun x z ↦ (hsmooth z.1).hasFDerivAt x)
      (fun m x ↦ by
        rw [ofDetBernoulli_dist]; refine ⟨(hint_bernoulli m _).1, ?_⟩
        rw [(hint_bernoulli m _).2]; simp [ProblemInstance.ofDetBernoulli]; ring)
      hconv hsmooth
      (fun m x ↦ by
        rw [ofDetBernoulli_dist]; refine ⟨(hint_bernoulli m _).1, ?_⟩
        rw [(hint_bernoulli m _).2]; simp only [ProblemInstance.ofDetBernoulli]
        rw [← two_smul ℝ, smul_smul]; norm_num)
      (fun m x ↦ by
        rw [ofDetBernoulli_dist]; refine ⟨(hint_bernoulli m _).1, ?_⟩
        rw [(hint_bernoulli m _).2]; simp [ProblemInstance.ofDetBernoulli])
      hmin' hP0.norm_xStar_le
  rw [inZetaStarTauClassAt_iff, hasOptHeterogeneity_iff, hasSecondOrderHeterogeneity_iff]
  rw [hasOptHeterogeneity_iff] at hζ; rw [hasSecondOrderHeterogeneity_iff] at hτ
  simp only [ProblemInstance.globalGrad_def, ProblemInstance.ofDeterministic_gradF,
    ProblemInstance.ofDetBernoulli] at hζ hτ ⊢
  exact ⟨hbase, hζ, hτ⟩

private lemma localSGD_ofDetBernoulli_at {M d : ℕ}
    {F : Fin M → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (K : ℕ) (η : ℝ) :
    ∀ (t : ℕ) (ω : SampleHist M (Fin M × Bool) t),
      (∀ (s : Fin t) (m : Fin M), (ω s m).1 = m) → ∀ (m : Fin M),
      localSGD (ProblemInstance.ofDetBernoulli F gradF) K η t ω m =
        detLocalSGD gradF K η t m
  | 0, _, _, _ => by rw [localSGD_zero, detLocalSGD_zero]
  | t + 1, ω', hω, m => by
    have hinit : ∀ (s : Fin t) (n : Fin M), (histInit ω' s n).1 = n := fun s n ↦ by
      rw [histInit_apply]; exact hω (Fin.castSucc s) n
    have hlast : ∀ n : Fin M, (histLast ω' n).1 = n := fun n ↦ by
      rw [histLast_apply]; exact hω (Fin.last t) n
    have ih := localSGD_ofDetBernoulli_at (F := F) (gradF := gradF) K η t (histInit ω') hinit
    have htent : tentativeLocalSGD (ProblemInstance.ofDetBernoulli F gradF) K η t (histInit ω')
        (histLast ω') =
        fun n ↦ detLocalSGD gradF K η t n - η • gradF n (detLocalSGD gradF K η t n) := by
      ext n i; rw [tentativeLocalSGD_def, ih n]; dsimp [ProblemInstance.ofDetBernoulli]
      rw [hlast n]
    by_cases hmod : (t + 1) % K = 0
    · rw [localSGD_succ_of_mod_eq_zero _ η hmod, detLocalSGD_succ, htent]
      simp only [hmod, ↓reduceIte]
    · rw [localSGD_succ_of_mod_ne_zero _ η hmod, detLocalSGD_succ, congr_fun htent m]
      simp only [hmod, ↓reduceIte]

private lemma integral_globalObj_ghostIter_ofDetBernoulli {M d : ℕ}
    {F : Fin M → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} (K : ℕ) (η : ℝ) (t : ℕ) :
    ∫ ω, ((ProblemInstance.ofDetBernoulli F gradF).globalObj
        (ghostIter (ProblemInstance.ofDetBernoulli F gradF) K η t ω) -
      (ProblemInstance.ofDetBernoulli F gradF).globalObj xStar)
        ∂((ProblemInstance.ofDetBernoulli F gradF).histLaw t) =
      (ProblemInstance.ofDeterministic F gradF).globalObj (detGhostIter gradF K η t) -
        (ProblemInstance.ofDeterministic F gradF).globalObj xStar := by
  let P := ProblemInstance.ofDetBernoulli F gradF
  have hprob_dist : ∀ m : Fin M, IsProbabilityMeasure (P.dist m) :=
    fun m ↦ isProbabilityMeasure_bernoulliDist M m
  have hprob_step : IsProbabilityMeasure P.stepLaw := by
    rw [ProblemInstance.stepLaw_def]; infer_instance
  have hprob_hist : IsProbabilityMeasure (P.histLaw t) := by
    rw [ProblemInstance.histLaw_def]; infer_instance
  have hae : ∀ᵐ ω ∂(P.histLaw t), ∀ (s : Fin t) (m : Fin M), (ω s m).1 = m := by
    rw [ae_all_iff]; intro s; rw [ae_all_iff]; intro m
    have hmp_s : MeasurePreserving (Function.eval s) (P.histLaw t) P.stepLaw := by
      rw [ProblemInstance.histLaw_def]; exact measurePreserving_eval _ s
    have hmp_m : MeasurePreserving (Function.eval m) P.stepLaw (P.dist m) := by
      rw [ProblemInstance.stepLaw_def]; exact measurePreserving_eval _ m
    have mp := hmp_m.comp hmp_s
    rw [ae_iff]
    have hpre : {ω : SampleHist M (Fin M × Bool) t | ¬ (ω s m).1 = m} =
        (Function.eval m ∘ Function.eval s) ⁻¹' (Prod.fst ⁻¹' ({m}ᶜ)) := rfl
    rw [hpre, mp.measure_preimage
      ((measurableSet_singleton m).compl.preimage measurable_fst).nullMeasurableSet]
    simp [P, bernoulliDist]
  have hcongr : (fun ω ↦ P.globalObj (ghostIter P K η t ω) - P.globalObj xStar) =ᵐ[P.histLaw t]
      fun _ ↦ (ProblemInstance.ofDeterministic F gradF).globalObj (detGhostIter gradF K η t) -
        (ProblemInstance.ofDeterministic F gradF).globalObj xStar := by
    filter_upwards [hae] with ω hω
    have hg : ghostIter P K η t ω = detGhostIter gradF K η t := by
      rw [ghostIter_def, detGhostIter_def]
      congr 1; funext m; exact localSGD_ofDetBernoulli_at K η t ω hω m
    rw [hg]
    simp only [ProblemInstance.globalObj_def, P, ProblemInstance.ofDetBernoulli,
      ProblemInstance.ofDeterministic_F]
  rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]

/-- Small curvature `H / (4 K R)` of the homogeneous `H B^2 / (K R)` block. -/
def homCurv (K R : ℕ) (H : ℝ) : ℝ := H / (4 * (K : ℝ) * (R : ℝ))

/-- Definitional formula for `homCurv`. -/
theorem homCurv_def (K R : ℕ) (H : ℝ) : homCurv K R H = H / (4 * (K : ℝ) * (R : ℝ)) := by rfl

/-- Minimizer `(-B / 3, -B / 3)` of the 2D homogeneous block on `EuclideanSpace ℝ (Fin 2)`. -/
def homOpt (B : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (-B / 3) • EuclideanSpace.single 0 (1 : ℝ) + (-B / 3) • EuclideanSpace.single 1 (1 : ℝ)

/-- Definitional formula for `homOpt`. -/
theorem homOpt_def (B : ℝ) :
    homOpt B =
      (-B / 3) • EuclideanSpace.single 0 (1 : ℝ) + (-B / 3) • EuclideanSpace.single 1 (1 : ℝ) := by
  rfl

/-- Objective `(homCurv / 2) * (x 0 + B / 3)^2 + (H / 2) * (x 1 + B / 3)^2` of the homogeneous
block. -/
def homClientObj (M K R : ℕ) (H B : ℝ) (_m : Fin M) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (homCurv K R H / 2) * (x 0 + B / 3) ^ 2 + (H / 2) * (x 1 + B / 3) ^ 2

/-- Definitional formula for `homClientObj`. -/
theorem homClientObj_def (M K R : ℕ) (H B : ℝ) (m : Fin M) (x : EuclideanSpace ℝ (Fin 2)) :
    homClientObj M K R H B m x =
      (homCurv K R H / 2) * (x 0 + B / 3) ^ 2 + (H / 2) * (x 1 + B / 3) ^ 2 := by rfl

/-- Gradient of `homClientObj`. -/
def homClientGrad (M K R : ℕ) (H B : ℝ) (_m : Fin M) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (homCurv K R H * (x 0 + B / 3)) • EuclideanSpace.single 0 (1 : ℝ) +
    (H * (x 1 + B / 3)) • EuclideanSpace.single 1 (1 : ℝ)

/-- Definitional formula for `homClientGrad`. -/
theorem homClientGrad_def (M K R : ℕ) (H B : ℝ) (m : Fin M) (x : EuclideanSpace ℝ (Fin 2)) :
    homClientGrad M K R H B m x =
      (homCurv K R H * (x 0 + B / 3)) • EuclideanSpace.single 0 (1 : ℝ) +
        (H * (x 1 + B / 3)) • EuclideanSpace.single 1 (1 : ℝ) := by rfl

/-- Homogeneous 2D `H B^2 / (K R)` lower-bound block on `Fin M × Bool`. -/
def homBlock (M K R : ℕ) (H B : ℝ) : ProblemInstance M 2 (Fin M × Bool) :=
  ProblemInstance.ofDetBernoulli (homClientObj M K R H B) (homClientGrad M K R H B)

/-- Definitional formula for `homBlock`. -/
theorem homBlock_def (M K R : ℕ) (H B : ℝ) :
    homBlock M K R H B =
      ProblemInstance.ofDetBernoulli (homClientObj M K R H B) (homClientGrad M K R H B) := by rfl

private lemma convexOn_half_sq_coord2 {d : ℕ} (k : Fin d) {lam : ℝ} (hlam : 0 ≤ lam) (c : ℝ) :
    ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin d) ↦ (lam / 2) * (x k + c) ^ 2) :=
  convexOn_coord (f := fun s ↦ (lam / 2) * (s + c) ^ 2) k
    ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ by
      simp only [smul_eq_mul]
      have hb' : b = 1 - a := by linarith
      have hid : a * ((lam / 2) * (s + c) ^ 2) + b * ((lam / 2) * (t + c) ^ 2) -
          (lam / 2) * ((a * s + b * t) + c) ^ 2 = (lam / 2) * (a * b) * (s - t) ^ 2 := by
        rw [hb']; ring
      nlinarith [mul_nonneg (div_nonneg hlam zero_le_two) (mul_nonneg ha hb), sq_nonneg (s - t)]⟩

private lemma hasLipschitzGrad_half_sq_coord2 {d : ℕ} (k : Fin d) {lam : ℝ} (hlam : 0 ≤ lam)
    (c : ℝ) :
    TauCeti.HasLipschitzGrad lam
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (lam / 2) * (x k + c) ^ 2)
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (lam * (x k + c)) • EuclideanSpace.single k 1) :=
  hasLipschitzGrad_coord (f := fun s ↦ (lam / 2) * (s + c) ^ 2) (f' := fun s ↦ lam * (s + c))
    k hlam (fun s ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ x + c) 1 s := (hasDerivAt_id s).add_const c
      have h2 := (h1.fun_pow 2).const_mul (lam / 2)
      refine h2.congr_deriv ?_; simp [pow_one]; ring)
    (fun s₁ s₂ ↦ by
      rw [show lam * (s₁ + c) - lam * (s₂ + c) = lam * (s₁ - s₂) by ring, abs_mul,
        abs_of_nonneg hlam])

private lemma inZetaStarTauClassAt_homBlockDet {M K R : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K) (hR : 1 ≤ R)
    {H B : ℝ} (hH : 0 ≤ H) (hB : 0 ≤ B) :
    InZetaStarTauClassAt
      (ProblemInstance.ofDeterministic (homClientObj M K R H B) (homClientGrad M K R H B))
      H B 0 0 0 (homOpt B) := by
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM; let m₀ : Fin M := ⟨0, hM⟩
  have hKR : (1 : ℝ) ≤ 4 * (K : ℝ) * (R : ℝ) := by
    have : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK; have : (1 : ℝ) ≤ R := Nat.one_le_cast.mpr hR
    nlinarith
  have hμ0 : 0 ≤ homCurv K R H := by rw [homCurv_def]; positivity
  have hμH : homCurv K R H ≤ H := by rw [homCurv_def]; exact div_le_self hH hKR
  have hconv : ∀ m : Fin M, ConvexOn ℝ univ (homClientObj M K R H B m) := fun _ ↦
    (convexOn_half_sq_coord2 0 hμ0 (B / 3)).add (convexOn_half_sq_coord2 1 hH (B / 3))
  have hsmooth : ∀ m : Fin M, TauCeti.HasLipschitzGrad H
      (homClientObj M K R H B m) (homClientGrad M K R H B m) := fun m ↦ by
    have h0 := hasLipschitzGrad_half_sq_coord2 (d := 2) 0 hμ0 (B / 3)
    have h1 := hasLipschitzGrad_half_sq_coord2 (d := 2) 1 hH (B / 3)
    refine ⟨hH, fun x ↦ ((h0.hasFDerivAt x).add (h1.hasFDerivAt x)).congr_fderiv
      (by ext w; simp [homClientGrad_def]), fun x y ↦ ?_⟩
    refine le_of_sq_le_sq ?_ (mul_nonneg hH (norm_nonneg _))
    have hdiff : homClientGrad M K R H B m₀ x - homClientGrad M K R H B m₀ y =
        (homCurv K R H * (x 0 - y 0)) • EuclideanSpace.single 0 (1 : ℝ) +
          (H * (x 1 - y 1)) • EuclideanSpace.single 1 (1 : ℝ) := by
      ext i; fin_cases i <;> simp [homClientGrad_def] <;> ring
    have hgrad_norm : ‖homClientGrad M K R H B m₀ x - homClientGrad M K R H B m₀ y‖ ^ 2 =
        (homCurv K R H * (x 0 - y 0)) ^ 2 + (H * (x 1 - y 1)) ^ 2 := by
      rw [hdiff, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, Fin.isValue, Fin.reduceEq,
        ↓reduceIte, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add,
        RCLike.inner_apply, conj_trivial]; ring
    have hx_norm : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = ‖x - y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]; ring
    have h_diff_eq : homClientGrad M K R H B m x - homClientGrad M K R H B m y =
        homClientGrad M K R H B m₀ x - homClientGrad M K R H B m₀ y := rfl
    rw [h_diff_eq, hgrad_norm, mul_pow, mul_pow, mul_pow, ← hx_norm]
    have hμ2 : homCurv K R H ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ hμ0 hμH 2
    nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
  have hmin : IsMinOn
      (ProblemInstance.ofDeterministic (homClientObj M K R H B) (homClientGrad M K R H B)).globalObj
      univ (homOpt B) := fun x _ ↦ by
    simp only [ProblemInstance.globalObj_def, ProblemInstance.ofDeterministic_F,
      homClientObj_def, homOpt_def]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add,
      show -B / 3 + B / 3 = 0 by ring, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact finAvg_mono fun _ ↦ add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
      (mul_nonneg (by positivity) (sq_nonneg _))
  have hnorm : ‖homOpt B‖ ≤ B := by
    refine le_of_sq_le_sq ?_ hB
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [homOpt_def, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, Fin.isValue,
      Fin.reduceEq, ↓reduceIte, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add,
      RCLike.inner_apply, conj_trivial]
    nlinarith [sq_nonneg B]
  have hP := inProblemClassAt_ofDeterministic hM hB le_rfl hconv hsmooth hmin hnorm
  rw [inZetaStarTauClassAt_iff, hasOptHeterogeneity_iff, hasSecondOrderHeterogeneity_iff]
  refine ⟨hP, ⟨le_rfl, ?_⟩, ⟨le_rfl, fun x y ↦ ?_⟩⟩
  · have hz : ∀ m : Fin M, homClientGrad M K R H B m (homOpt B) = 0 := fun _ ↦ by
      ext i; fin_cases i <;>
        simp [homClientGrad_def, homOpt_def, show -B / 3 + B / 3 = 0 by ring]
    simp only [ProblemInstance.ofDeterministic_gradF, hz, norm_zero, zero_pow two_ne_zero,
      finAvg_zero, le_refl]
  · have hconst : ∀ m : Fin M, homClientGrad M K R H B m = homClientGrad M K R H B m₀ :=
      fun _ ↦ rfl
    have hglob : ∀ z, (ProblemInstance.ofDeterministic (homClientObj M K R H B)
        (homClientGrad M K R H B)).globalGrad z = homClientGrad M K R H B m₀ z := fun z ↦ by
      rw [ProblemInstance.globalGrad_def]; simp_rw [ProblemInstance.ofDeterministic_gradF, hconst]
      exact finAvgVec_const _
    simp only [ProblemInstance.ofDeterministic_gradF, hglob, hconst, sub_self, norm_zero,
      zero_pow two_ne_zero, finAvg_zero, zero_mul, le_refl]

/-- Membership of `homBlock` in `\mathcal{P}^{H, B, 0}_{0, 0}`. -/
theorem inZetaStarTauClassAt_homBlock {M K R : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K) (hR : 1 ≤ R)
    {H B : ℝ} (hH : 0 ≤ H) (hB : 0 ≤ B) :
    InZetaStarTauClassAt (homBlock M K R H B) H B 0 0 0 (homOpt B) :=
  inZetaStarTauClassAt_ofDetBernoulli (inZetaStarTauClassAt_homBlockDet hM hK hR hH hB)

/-- Lower bound `(1 / 288) * H B^2 / (K R)` on `homBlock` for every step-size `η : ℝ`. -/
theorem homBlock_subopt_ge {M K R : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K) (hR : 1 ≤ R)
    {H B : ℝ} (hH : 0 ≤ H) (η : ℝ) :
    (1 / 288 : ℝ) * (H * B ^ 2 / ((K : ℝ) * (R : ℝ))) ≤
      ∫ ω, ((homBlock M K R H B).globalObj (ghostIter (homBlock M K R H B) K η (K * R) ω) -
        (homBlock M K R H B).globalObj (homOpt B)) ∂((homBlock M K R H B).histLaw (K * R)) := by
  rw [homBlock_def, integral_globalObj_ghostIter_ofDetBernoulli K η (K * R)]
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  have heval : ∀ x : EuclideanSpace ℝ (Fin 2),
      (ProblemInstance.ofDeterministic (homClientObj M K R H B)
        (homClientGrad M K R H B)).globalObj x =
      (homCurv K R H / 2) * (x 0 + B / 3) ^ 2 + (H / 2) * (x 1 + B / 3) ^ 2 := fun x ↦ by
    rw [ProblemInstance.globalObj_def]; simp [homClientObj_def]
  have hopt : (ProblemInstance.ofDeterministic (homClientObj M K R H B)
      (homClientGrad M K R H B)).globalObj (homOpt B) = 0 := by
    rw [heval]; simp [homOpt_def, show -B / 3 + B / 3 = 0 by ring]
  rw [hopt, sub_zero, heval]
  have hμ0 : 0 ≤ homCurv K R H := by rw [homCurv_def]; positivity
  have hq0 : 0 ≤ (homCurv K R H / 2) * (detGhostIter (homClientGrad M K R H B) K η (K * R) 0 +
      B / 3) ^ 2 := by positivity
  have hh0 : 0 ≤ (H / 2) * (detGhostIter (homClientGrad M K R H B) K η (K * R) 1 +
      B / 3) ^ 2 := by positivity
  rcases hH.eq_or_lt with rfl | hH_pos
  · simp [homCurv_def]
  · by_cases hη : η ≤ 2 / H
    · have hc0 := detGhostIter_coord_eq (homClientGrad M K R H B) 0
        (fun _ s ↦ homCurv K R H * (s + B / 3))
        (fun m x ↦ by simp [homClientGrad_def]) K η (K * R)
      have haux := tauZeroAux_lower_bound (K := K) (R := R) hM hK hR hμ0 B η (fun _ ↦ by
        have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hR_ne : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hid : 1 / (2 * homCurv K R H * (K : ℝ) * (R : ℝ)) = 2 / H := by
          rw [homCurv_def]; field_simp [hH_pos.ne', hK_ne, hR_ne]; ring
        rwa [hid])
      rw [← hc0] at haux
      have hval : (1 / 288 : ℝ) * (H * B ^ 2 / ((K : ℝ) * (R : ℝ))) =
          (1 / 72 : ℝ) * homCurv K R H * B ^ 2 := by
        rw [homCurv_def]; ring
      linarith
    · push Not at hη
      have hc1 := detGhostIter_coord_eq (homClientGrad M K R H B) 1
        (fun _ s ↦ H * (s + B / 3)) (fun m x ↦ by simp [homClientGrad_def]) K η (K * R)
      have hguard := tauZeroGuard_lower_bound (K := K) (R := R) hM hH B η (Or.inr ⟨hH_pos, hη⟩)
      rw [← hc1] at hguard
      have hKR1 : (1 : ℝ) ≤ (K : ℝ) * (R : ℝ) := by
        have : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK; have : (1 : ℝ) ≤ R := Nat.one_le_cast.mpr hR
        nlinarith
      have hle : (1 / 288 : ℝ) * (H * B ^ 2 / ((K : ℝ) * (R : ℝ))) ≤ (1 / 18 : ℝ) * H * B ^ 2 :=
        calc (1 / 288 : ℝ) * (H * B ^ 2 / ((K : ℝ) * (R : ℝ)))
            ≤ (1 / 288 : ℝ) * (H * B ^ 2 / 1) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left (by positivity) zero_lt_one hKR1) (by positivity)
          _ ≤ (1 / 18 : ℝ) * H * B ^ 2 := by nlinarith [mul_nonneg hH_pos.le (sq_nonneg B)]
      linarith

/-- Curvature `\mu_s = \min\{H, \sigma / (B \sqrt{MKR})\}` of the stochastic noise block. -/
def noiseCurv (M K R : ℕ) (H B σ : ℝ) : ℝ :=
  if 0 < H ∧ 0 < B then min H (σ / (B * Real.sqrt ((M : ℝ) * (K : ℝ) * (R : ℝ)))) else 0

/-- Definitional formula for `noiseCurv`. -/
theorem noiseCurv_def (M K R : ℕ) (H B σ : ℝ) :
    noiseCurv M K R H B σ =
      if 0 < H ∧ 0 < B then min H (σ / (B * Real.sqrt ((M : ℝ) * (K : ℝ) * (R : ℝ)))) else 0 := by
  rfl

/-- Symmetric Rademacher sign `±1` on `Bool`. -/
def noiseSgn (b : Bool) : ℝ := if b then 1 else -1

/-- Minimizer `-B e_0` of the 1D stochastic noise block. -/
def noiseOpt (B : ℝ) : EuclideanSpace ℝ (Fin 1) := (-B) • EuclideanSpace.single 0 (1 : ℝ)

/-- Definitional formula for `noiseOpt`. -/
theorem noiseOpt_def (B : ℝ) : noiseOpt B = (-B) • EuclideanSpace.single 0 (1 : ℝ) := by rfl

/-- Client objective `(noiseCurv / 2) * (x 0 + B)^2` of the 1D stochastic noise block. -/
def noiseClientObj (M K R : ℕ) (H B σ : ℝ) (_m : Fin M) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (noiseCurv M K R H B σ / 2) * (x 0 + B) ^ 2

/-- Definitional formula for `noiseClientObj`. -/
theorem noiseClientObj_def (M K R : ℕ) (H B σ : ℝ) (m : Fin M)
    (x : EuclideanSpace ℝ (Fin 1)) :
    noiseClientObj M K R H B σ m x = (noiseCurv M K R H B σ / 2) * (x 0 + B) ^ 2 := by rfl

/-- Client gradient `(noiseCurv * (x 0 + B)) • e_0` of the 1D stochastic noise block. -/
def noiseClientGrad (M K R : ℕ) (H B σ : ℝ) (_m : Fin M) (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  (noiseCurv M K R H B σ * (x 0 + B)) • EuclideanSpace.single 0 (1 : ℝ)

/-- Definitional formula for `noiseClientGrad`. -/
theorem noiseClientGrad_def (M K R : ℕ) (H B σ : ℝ) (m : Fin M)
    (x : EuclideanSpace ℝ (Fin 1)) :
    noiseClientGrad M K R H B σ m x =
      (noiseCurv M K R H B σ * (x 0 + B)) • EuclideanSpace.single 0 (1 : ℝ) := by rfl

/-- Stochastic 1D noise block on `Fin M × Bool` with variance `σ^2`. -/
def noiseBlock (M K R : ℕ) (H B σ : ℝ) : ProblemInstance M 1 (Fin M × Bool) where
  dist := bernoulliDist M
  loss x z := noiseClientObj M K R H B σ z.1 x + σ * noiseSgn z.2 * x 0
  gradLoss x z :=
    noiseClientGrad M K R H B σ z.1 x + (σ * noiseSgn z.2) • EuclideanSpace.single 0 (1 : ℝ)
  F := noiseClientObj M K R H B σ
  gradF := noiseClientGrad M K R H B σ

/-- Definitional formula for `noiseBlock`. -/
theorem noiseBlock_def (M K R : ℕ) (H B σ : ℝ) :
    noiseBlock M K R H B σ =
      { dist := bernoulliDist M
        loss := fun x z ↦ noiseClientObj M K R H B σ z.1 x + σ * noiseSgn z.2 * x 0
        gradLoss := fun x z ↦
          noiseClientGrad M K R H B σ z.1 x + (σ * noiseSgn z.2) • EuclideanSpace.single 0 (1 : ℝ)
        F := noiseClientObj M K R H B σ
        gradF := noiseClientGrad M K R H B σ } := by rfl

private lemma noiseCurv_bounds (M K R : ℕ) {H B σ : ℝ} (hH : 0 ≤ H) (hσ : 0 ≤ σ) :
    0 ≤ noiseCurv M K R H B σ ∧ noiseCurv M K R H B σ ≤ H := by
  rw [noiseCurv_def]; split_ifs with hHB
  · exact ⟨le_min hH (div_nonneg hσ (mul_nonneg hHB.2.le (Real.sqrt_nonneg _))), min_le_left _ _⟩
  · exact ⟨le_rfl, hH⟩

/-- Membership of `noiseBlock` in `\mathcal{P}^{H, B, \sigma}_{0, 0}` at `noiseOpt B`. -/
theorem inZetaStarTauClassAt_noiseBlock {M K R : ℕ} (hM : 1 ≤ M)
    {H B σ : ℝ} (hH : 0 ≤ H) (hB : 0 ≤ B) (hσ : 0 ≤ σ) :
    InZetaStarTauClassAt (noiseBlock M K R H B σ) H B σ 0 0 (noiseOpt B) := by
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM; let m₀ : Fin M := ⟨0, hM⟩
  have hμ := noiseCurv_bounds M K R (B := B) hH hσ
  have hconv : ∀ m : Fin M, ConvexOn ℝ univ (noiseClientObj M K R H B σ m) := fun _ ↦
    convexOn_half_sq_coord2 0 hμ.1 B
  have hsmooth : ∀ m : Fin M, TauCeti.HasLipschitzGrad H
      (noiseClientObj M K R H B σ m) (noiseClientGrad M K R H B σ m) := fun _ ↦
    (hasLipschitzGrad_half_sq_coord2 (d := 1) 0 hμ.1 B).mono hμ.2
  have hlin : ∀ z : Fin M × Bool,
      TauCeti.HasLipschitzGrad 0 (fun x : EuclideanSpace ℝ (Fin 1) ↦ σ * noiseSgn z.2 * x 0)
        (fun _ ↦ (σ * noiseSgn z.2) • EuclideanSpace.single 0 (1 : ℝ)) := fun z ↦ by
    refine ⟨le_rfl, fun x ↦ ?_, fun _ _ ↦ by simp⟩
    have hid : (fun y : EuclideanSpace ℝ (Fin 1) ↦ σ * noiseSgn z.2 * y 0) =
        fun y ↦ innerSL ℝ ((σ * noiseSgn z.2) • EuclideanSpace.single 0 (1 : ℝ)) y := by
      ext y; simp [innerSL_apply_apply, PiLp.inner_apply]
    rw [hid]; exact (innerSL ℝ _).hasFDerivAt
  have hmin : IsMinOn (noiseBlock M K R H B σ).globalObj univ (noiseOpt B) := fun x _ ↦ by
    change (noiseBlock M K R H B σ).globalObj (noiseOpt B) ≤
      (noiseBlock M K R H B σ).globalObj x
    simp only [ProblemInstance.globalObj_def, noiseBlock, noiseClientObj_def, noiseOpt_def,
      PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one, neg_add_cancel,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, finAvg_const]
    exact mul_nonneg (div_nonneg hμ.1 zero_le_two) (sq_nonneg _)
  have hnorm : ‖noiseOpt B‖ ≤ B := by
    simp [noiseOpt_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg hB]
  have hbase : InProblemClassAt (noiseBlock M K R H B σ) H B σ (noiseOpt B) := by
    refine InProblemClassAt.mk hM hH hB hσ (fun m ↦ isProbabilityMeasure_bernoulliDist M m)
      (measurable_from_prod_countable_left fun z ↦
        (continuous_add.comp ((hsmooth z.1).continuous.prodMk (hlin z).continuous)).measurable)
      (measurable_from_prod_countable_left fun z ↦
        (continuous_add.comp
          ((hsmooth z.1).continuous_grad.prodMk (hlin z).continuous_grad)).measurable)
      (fun x z ↦
        (((hsmooth z.1).hasFDerivAt x).fun_add ((hlin z).hasFDerivAt x)).congr_fderiv
          (by ext w; simp [noiseBlock]))
      (fun m x ↦ by
        dsimp only [noiseBlock]; refine ⟨(hint_bernoulli m _).1, ?_⟩
        rw [(hint_bernoulli m _).2]; simp [noiseSgn]; ring)
      hconv hsmooth
      (fun m x ↦ by
        dsimp only [noiseBlock]; refine ⟨(hint_bernoulli m _).1, ?_⟩
        rw [(hint_bernoulli m _).2]; ext i; simp [noiseSgn]; ring)
      (fun m x ↦ by
        dsimp only [noiseBlock]; refine ⟨(hint_bernoulli m _).1, ?_⟩
        rw [(hint_bernoulli m _).2]
        simp [noiseSgn, norm_smul, Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg σ])
      hmin hnorm
  rw [inZetaStarTauClassAt_iff, hasOptHeterogeneity_iff, hasSecondOrderHeterogeneity_iff]
  refine ⟨hbase, ⟨le_rfl, ?_⟩, ⟨le_rfl, fun x y ↦ ?_⟩⟩
  · have hz : ∀ m : Fin M, (noiseBlock M K R H B σ).gradF m (noiseOpt B) = 0 := fun _ ↦ by
      ext i; simp [noiseBlock, noiseClientGrad_def, noiseOpt_def]
    simp [hz]
  · have hconst : ∀ m : Fin M,
        (noiseBlock M K R H B σ).gradF m = noiseClientGrad M K R H B σ m₀ := fun _ ↦ rfl
    have hglob : ∀ z, (noiseBlock M K R H B σ).globalGrad z = noiseClientGrad M K R H B σ m₀ z :=
      fun z ↦ by rw [ProblemInstance.globalGrad_def]; simp_rw [hconst]; exact finAvgVec_const _
    simp only [hglob, hconst, sub_self, norm_zero, zero_pow two_ne_zero, finAvg_zero, zero_mul,
      le_refl]

private lemma norm_fin1_sq (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ ^ 2 = (v 0) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, RCLike.inner_apply, conj_trivial]; ring

private lemma noiseBlock_second_moment_eq {M K R : ℕ} (hM : 1 ≤ M)
    {H B σ : ℝ} (hH : 0 ≤ H) (hB : 0 ≤ B) (hσ : 0 ≤ σ) (η : ℝ) :
    ∀ t : ℕ,
      ∫ ω, (ghostIter (noiseBlock M K R H B σ) K η t ω 0 + B) ^ 2
          ∂((noiseBlock M K R H B σ).histLaw t) =
        ((1 - η * noiseCurv M K R H B σ) ^ 2) ^ t * B ^ 2 +
          (η ^ 2 * σ ^ 2 / (M : ℝ)) *
            ∑ j ∈ Finset.range t, ((1 - η * noiseCurv M K R H B σ) ^ 2) ^ j
  | 0 => by
    have hP := (inZetaStarTauClassAt_iff.mp
      (inZetaStarTauClassAt_noiseBlock (K := K) (R := R) hM hH hB hσ)).1
    have : IsProbabilityMeasure ((noiseBlock M K R H B σ).histLaw 0) :=
      hP.isProbabilityMeasure_histLaw 0
    simp [ghostIter_zero, probReal_univ]
  | t + 1 => by
    have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
    let P := noiseBlock M K R H B σ; let μ := noiseCurv M K R H B σ
    let a := (1 - η * μ) ^ 2
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    have hP := (inZetaStarTauClassAt_iff.mp
      (inZetaStarTauClassAt_noiseBlock (K := K) (R := R) hM hH hB hσ)).1
    have : ∀ m : Fin M, IsProbabilityMeasure (P.dist m) :=
      fun m ↦ isProbabilityMeasure_bernoulliDist M m
    have := hP.isProbabilityMeasure_stepLaw; have := hP.isProbabilityMeasure_histLaw t
    have := hP.isProbabilityMeasure_histLaw (t + 1)
    have htower := (hP.integral_histLaw_succ (t := t)
      (g := fun ω' ↦ (ghostIter P K η (t + 1) ω' 0 + B) ^ 2) Integrable.of_finite).2
    let ξ : Fin M → (Fin M × Bool) → EuclideanSpace ℝ (Fin 1) :=
      fun _ u ↦ (η * σ * noiseSgn u.2) • e₀
    have hξ_meas : ∀ m : Fin M, Measurable (ξ m) := fun _ ↦ measurable_of_finite _
    have hξ_sq : ∀ m : Fin M, Integrable (fun u ↦ ‖ξ m u‖ ^ 2) (P.dist m) := fun _ ↦
      Integrable.of_finite
    have hξ_zero : ∀ m : Fin M, ∫ u, ξ m u ∂(P.dist m) = 0 := fun m ↦ by
      change ∫ u, ξ m u ∂(bernoulliDist M m) = 0
      rw [(hint_bernoulli m (ξ m)).2]; simp [ξ, noiseSgn]
    have hvar : ∫ z : StepSample M (Fin M × Bool), ‖finAvgVec (fun m ↦ ξ m (z m))‖ ^ 2 ∂P.stepLaw =
        η ^ 2 * σ ^ 2 / (M : ℝ) := by
      rw [ProblemInstance.stepLaw_def, integral_norm_finAvgVec_indep_sq hξ_meas hξ_sq hξ_zero,
        Fintype.card_fin]
      have hterm : ∀ m : Fin M, ∫ u, ‖ξ m u‖ ^ 2 ∂(P.dist m) = η ^ 2 * σ ^ 2 := fun m ↦ by
        change ∫ u, ‖ξ m u‖ ^ 2 ∂(bernoulliDist M m) = η ^ 2 * σ ^ 2
        rw [(hint_bernoulli m _).2]
        simp [ξ, e₀, noiseSgn, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
      simp_rw [hterm, finAvg_const, div_eq_inv_mul]
    have havg_meas : Measurable (fun z : StepSample M (Fin M × Bool) ↦
        finAvgVec (fun m : Fin M ↦ ξ m (z m))) := measurable_of_finite _
    have havg_zero : ∫ z : StepSample M (Fin M × Bool),
        finAvgVec (fun m : Fin M ↦ ξ m (z m)) ∂P.stepLaw = 0 := by
      simp_rw [finAvgVec_def]
      rw [integral_smul, integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
      have hm0 : ∀ m : Fin M, ∫ z : StepSample M (Fin M × Bool), ξ m (z m) ∂P.stepLaw = 0 :=
        fun m ↦ by rw [hP.integral_stepLaw_eval m (hξ_meas m).aestronglyMeasurable, hξ_zero m]
      simp [hm0]
    have hinner : ∀ ω : SampleHist M (Fin M × Bool) t,
        ∫ z : StepSample M (Fin M × Bool),
            (ghostIter P K η (t + 1) (histSnoc ω z) 0 + B) ^ 2 ∂P.stepLaw =
          a * (ghostIter P K η t ω 0 + B) ^ 2 + η ^ 2 * σ ^ 2 / (M : ℝ) := fun ω ↦ by
      let u : EuclideanSpace ℝ (Fin 1) := ((1 - η * μ) * (ghostIter P K η t ω 0 + B)) • e₀
      have hsq : ∀ z : StepSample M (Fin M × Bool),
          (ghostIter P K η (t + 1) (histSnoc ω z) 0 + B) ^ 2 =
            ‖u - finAvgVec (fun m : Fin M ↦ ξ m (z m))‖ ^ 2 := fun z ↦ by
        rw [norm_fin1_sq, ghostIter_histSnoc P K η hM ω z, PiLp.sub_apply, PiLp.sub_apply,
          PiLp.smul_apply, smul_eq_mul, finAvgVec_apply, finAvgVec_apply]
        have h1 : finAvg (fun m : Fin M ↦ P.gradLoss (localSGD P K η t ω m) (z m) 0) =
            μ * (ghostIter P K η t ω 0 + B) + finAvg (fun m : Fin M ↦ σ * noiseSgn (z m).2) := by
          have hpt : (fun m : Fin M ↦ P.gradLoss (localSGD P K η t ω m) (z m) 0) =
              fun m ↦ μ * localSGD P K η t ω m 0 + μ * B + σ * noiseSgn (z m).2 := by
            ext m; simp [P, noiseBlock, noiseClientGrad_def, μ]; ring
          rw [hpt, finAvg_add, finAvg_add, finAvg_const_mul, finAvg_const, ← finAvgVec_apply,
            ← ghostIter_def]; ring
        have h2 : u 0 - finAvg (fun m : Fin M ↦ ξ m (z m) 0) =
            (1 - η * μ) * (ghostIter P K η t ω 0 + B) -
              η * finAvg (fun m : Fin M ↦ σ * noiseSgn (z m).2) := by
          simp only [u, PiLp.smul_apply, e₀, PiLp.single_apply, ↓reduceIte,
            smul_eq_mul, mul_one, ξ, ← mul_assoc, ← finAvg_const_mul]
        rw [h1, h2]; congr 1; ring
      simp_rw [hsq]
      rw [integral_norm_sub_sq_of_integral_eq_zero u havg_meas Integrable.of_finite havg_zero,
        norm_fin1_sq, hvar]; simp [u, e₀, a]; ring
    have hsum : a * ∑ j ∈ Finset.range t, a ^ j + 1 = ∑ j ∈ Finset.range (t + 1), a ^ j := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ (pow_succ' a j).symm
    dsimp only [a, μ] at hsum
    rw [htower, integral_congr_ae (Filter.Eventually.of_forall hinner),
      integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
      integral_const, probReal_univ, one_smul, noiseBlock_second_moment_eq hM hH hB hσ η t,
      ← hsum, mul_add, ← mul_assoc, mul_left_comm a (η ^ 2 * σ ^ 2 / (M : ℝ)), add_assoc,
      mul_add_one]
    dsimp only [a, μ]; rw [← pow_succ']

/-- Lower bound `(1 / 64) * min (H B^2) (σ B / \sqrt{MKR})` on `noiseBlock` for all `η : ℝ`. -/
theorem noiseBlock_subopt_ge {M K R : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K) (hR : 1 ≤ R)
    {H B σ : ℝ} (hH : 0 ≤ H) (hB : 0 ≤ B) (hσ : 0 ≤ σ) (η : ℝ) :
    (1 / 64 : ℝ) * min (H * B ^ 2) (σ * B / Real.sqrt ((M : ℝ) * (K : ℝ) * (R : ℝ))) ≤
      ∫ ω, ((noiseBlock M K R H B σ).globalObj
          (ghostIter (noiseBlock M K R H B σ) K η (K * R) ω) -
        (noiseBlock M K R H B σ).globalObj (noiseOpt B))
        ∂((noiseBlock M K R H B σ).histLaw (K * R)) := by
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  set P := noiseBlock M K R H B σ; let μ := noiseCurv M K R H B σ
  have hP := (inZetaStarTauClassAt_iff.mp
    (inZetaStarTauClassAt_noiseBlock (K := K) (R := R) hM hH hB hσ)).1
  have hprob : IsProbabilityMeasure (P.histLaw (K * R)) := hP.isProbabilityMeasure_histLaw (K * R)
  have hμ0 : 0 ≤ μ := (noiseCurv_bounds M K R hH hσ).1
  have hF : ∀ m : Fin M, P.F m = noiseClientObj M K R H B σ m := fun _ ↦ rfl
  have hobj_opt : P.globalObj (noiseOpt B) = 0 := by
    rw [ProblemInstance.globalObj_def]; simp [hF, noiseClientObj_def, noiseOpt_def]
  have hobj_eq : ∀ ω, P.globalObj (ghostIter P K η (K * R) ω) - P.globalObj (noiseOpt B) =
      (μ / 2) * (ghostIter P K η (K * R) ω 0 + B) ^ 2 := fun ω ↦ by
    rw [hobj_opt, sub_zero, ProblemInstance.globalObj_def]
    simp only [hF, noiseClientObj_def, finAvg_const, μ]
  simp_rw [hobj_eq]; dsimp only [P]
  rw [integral_const_mul, noiseBlock_second_moment_eq hM hH hB hσ η (K * R)]
  rcases hH.eq_or_lt with rfl | hH_pos
  · rw [zero_mul, min_eq_left (by positivity), mul_zero]; positivity
  rcases hB.eq_or_lt with rfl | hB_pos
  · simp only [zero_pow two_ne_zero, mul_zero, zero_div, min_self, zero_add]
    exact mul_nonneg (div_nonneg hμ0 zero_le_two)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (sq_nonneg _) _))
  rcases hσ.eq_or_lt with rfl | hσ_pos
  · rw [zero_mul, zero_div, min_eq_right (by positivity), mul_zero]; positivity
  set T : ℕ := K * R; have hT1 : 1 ≤ T := Nat.mul_pos hK hR
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT1
  have hMKR_pos : (0 : ℝ) < (M : ℝ) * (K : ℝ) * (R : ℝ) := by positivity
  have hμ_eq : μ = min H (σ / (B * Real.sqrt ((M : ℝ) * (K : ℝ) * (R : ℝ)))) := by
    simp [μ, noiseCurv_def, hH_pos, hB_pos]
  have hμ_pos : 0 < μ := by rw [hμ_eq]; exact lt_min hH_pos (by positivity)
  have hmin_eq : min (H * B ^ 2) (σ * B / Real.sqrt ((M : ℝ) * (K : ℝ) * (R : ℝ))) = μ * B ^ 2 := by
    rw [hμ_eq, min_mul_of_nonneg _ _ (sq_nonneg B)]
    congr 1; field_simp [(Real.sqrt_pos.mpr hMKR_pos).ne']
  have hμ_le_noise : μ * B ^ 2 ≤ σ ^ 2 / ((M : ℝ) * (T : ℝ) * μ) := by
    have hsq := pow_le_pow_left₀ hμ_pos.le (hμ_eq ▸ min_le_right _ _ :
      μ ≤ σ / (B * Real.sqrt ((M : ℝ) * (K : ℝ) * (R : ℝ)))) 2
    rw [div_pow, mul_pow, Real.sq_sqrt hMKR_pos.le] at hsq
    rw [le_div_iff₀ (by positivity)]
    calc μ * B ^ 2 * ((M : ℝ) * (T : ℝ) * μ)
        = (μ ^ 2 * (B ^ 2 * ((M : ℝ) * (K : ℝ) * (R : ℝ)))) := by dsimp only [T]; push_cast; ring
      _ ≤ σ ^ 2 := (le_div_iff₀ (by positivity)).mp hsq
  rw [hmin_eq]
  set a : ℝ := (1 - η * μ) ^ 2; have ha0 : 0 ≤ a := sq_nonneg _
  have hsum_nn : 0 ≤ (η ^ 2 * σ ^ 2 / (M : ℝ)) * ∑ j ∈ Finset.range T, a ^ j :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ pow_nonneg ha0 j)
  have hpow_nn : 0 ≤ a ^ T * B ^ 2 := mul_nonneg (pow_nonneg ha0 T) (sq_nonneg B)
  by_cases hsmall : η ≤ 1 / (2 * μ * (T : ℝ))
  · have hpow_ge : (1 / 4 : ℝ) ≤ a ^ T := by
      have h12 : (1 / 2 : ℝ) ≤ (1 - η * μ) ^ T := by
        by_cases hη0 : η ≤ 0
        · exact (by norm_num : (1 / 2 : ℝ) ≤ 1).trans (one_le_pow₀ (by nlinarith))
        · push Not at hη0
          have hημ : η * μ ≤ 1 / (2 * (T : ℝ)) := by
            rw [le_div_iff₀ (by positivity)] at hsmall ⊢; nlinarith
          have hT1' : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT1
          have hbase0 : 0 ≤ 1 - 1 / (2 * (T : ℝ)) := by
            have : 1 / (2 * (T : ℝ)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
            linarith
          have hbern := one_add_mul_sub_le_pow (by linarith : (-1 : ℝ) ≤ 1 - 1 / (2 * (T : ℝ))) T
          have hsimp : 1 + (T : ℝ) * ((1 - 1 / (2 * (T : ℝ))) - 1) = 1 / 2 := by
            field_simp [hT_pos.ne']; ring
          rw [hsimp] at hbern
          exact hbern.trans (pow_le_pow_left₀ hbase0 (by linarith) T)
      have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) h12 2
      have hrew : ((1 - η * μ) ^ T) ^ 2 = a ^ T := by
        dsimp only [a]; rw [← pow_mul, Nat.mul_comm T 2, pow_mul]
      linarith
    have h1 : (1 / 64 : ℝ) * (μ * B ^ 2) ≤ (μ / 2) * (a ^ T * B ^ 2) := by
      nlinarith [mul_nonneg hμ_pos.le (sq_nonneg B)]
    linarith [h1, mul_nonneg (div_nonneg hμ_pos.le zero_le_two) hsum_nn]
  · push Not at hsmall
    have hη_pos : 0 < η := lt_trans (by positivity) hsmall
    by_cases hbig : (1 / 4 : ℝ) ≤ η * μ
    · have hsum_ge : 1 ≤ ∑ j ∈ Finset.range T, a ^ j :=
        calc (1 : ℝ) = a ^ 0 := (pow_zero a).symm
          _ ≤ ∑ j ∈ Finset.range T, a ^ j :=
              Finset.single_le_sum (fun j _ ↦ pow_nonneg ha0 j) (Finset.mem_range.mpr (by omega))
      have hterm1 : (1 / 64 : ℝ) * (μ * B ^ 2) ≤ (μ / 2) * (η ^ 2 * σ ^ 2 / (M : ℝ)) := by
        have hT_ge1 : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT1
        have h1 : σ ^ 2 / (32 * (M : ℝ) * (T : ℝ) * μ) ≤ σ ^ 2 / (32 * (M : ℝ) * μ) := by
          have := le_mul_of_one_le_right (by positivity : 0 ≤ 32 * (M : ℝ) * μ) hT_ge1
          exact div_le_div_of_nonneg_left (sq_nonneg σ) (by positivity) (by linarith)
        have h2 : σ ^ 2 / (32 * (M : ℝ) * μ) ≤ (μ / 2) * (η ^ 2 * σ ^ 2 / (M : ℝ)) := by
          have hsq : (1 / 16 : ℝ) ≤ (η * μ) ^ 2 := by nlinarith
          have hid : (μ / 2) * (η ^ 2 * σ ^ 2 / (M : ℝ)) =
              ((η * μ) ^ 2 * σ ^ 2) / (2 * (M : ℝ) * μ) := by
            field_simp [hμ_pos.ne', hM_pos.ne']
          rw [hid, div_le_div_iff₀ (by positivity) (by positivity)]
          have hs := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq (sq_nonneg σ))
            (by positivity : 0 ≤ 32 * (M : ℝ) * μ)
          linarith
        have := mul_le_mul_of_nonneg_left hμ_le_noise (by norm_num : (0 : ℝ) ≤ 1 / 64)
        have : 0 ≤ σ ^ 2 / ((M : ℝ) * (T : ℝ) * μ) := by positivity
        linarith [show σ ^ 2 / (32 * (M : ℝ) * (T : ℝ) * μ) =
          (1 / 32 : ℝ) * (σ ^ 2 / ((M : ℝ) * (T : ℝ) * μ)) by ring]
      have hle_s := le_mul_of_one_le_right (by positivity : 0 ≤ η ^ 2 * σ ^ 2 / (M : ℝ)) hsum_ge
      exact hterm1.trans (mul_le_mul_of_nonneg_left (by linarith [hpow_nn]) (by positivity))
    · push Not at hbig
      let θ : ℝ := 2 * (η * μ); have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
      have hθ_half : θ < 1 / 2 := by dsimp only [θ]; linarith
      have hθ_T : 1 / (T : ℝ) < θ := by
        rw [div_lt_iff₀ hT_pos]; dsimp only [θ]
        linarith [(div_lt_iff₀ (by positivity : 0 < 2 * μ * (T : ℝ))).mp hsmall]
      have h1_sub_a : 1 - a ≤ θ := by dsimp only [a, θ]; nlinarith [sq_nonneg (η * μ)]
      let N : ℕ := Nat.floor (1 / (2 * θ))
      have hN1 : 1 ≤ N := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ (by positivity)]; linarith)
      have hN_le_T : N ≤ T := by
        have h1θ : 1 / θ < (T : ℝ) :=
          (div_lt_iff₀ hθ_pos).mpr (by linarith [(div_lt_iff₀ hT_pos).mp hθ_T])
        have h2θ : 1 / (2 * θ) < 1 / θ := by rw [div_lt_div_iff₀ (by positivity) hθ_pos]; linarith
        exact (Nat.cast_lt.mp ((Nat.floor_le (by positivity)).trans_lt (h2θ.trans h1θ))).le
      have hN_ge : 1 / (4 * θ) ≤ (N : ℝ) := by
        have hlt := Nat.lt_floor_add_one (1 / (2 * θ))
        have h1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
        dsimp only [N] at hlt h1 ⊢
        linarith [show 1 / (2 * θ) = 2 * (1 / (4 * θ)) by ring]
      have hterm : ∀ j ∈ Finset.range N, (1 / 2 : ℝ) ≤ a ^ j := fun j hj ↦ by
        have hj_le : (j : ℝ) ≤ 1 / (2 * θ) :=
          ((Nat.cast_le (α := ℝ)).mpr (Finset.mem_range.mp hj).le).trans
            (Nat.floor_le (by positivity))
        have hjθ : (j : ℝ) * θ ≤ 1 / 2 :=
          (le_div_iff₀ hθ_pos).mp (hj_le.trans (by rw [div_div]))
        have hlin : (1 / 2 : ℝ) ≤ 1 + (j : ℝ) * (a - 1) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) j]
        exact hlin.trans (one_add_mul_sub_le_pow (by linarith : (-1 : ℝ) ≤ a) j)
      have hsum_ge : 1 / (16 * η * μ) ≤ ∑ j ∈ Finset.range T, a ^ j := by
        have hc : ∑ _j ∈ Finset.range N, (1 / 2 : ℝ) = (N : ℝ) / 2 := by simp [nsmul_eq_mul]; ring
        have h1 : (N : ℝ) / 2 ≤ ∑ j ∈ Finset.range N, a ^ j := hc ▸ Finset.sum_le_sum hterm
        have h2 : ∑ j ∈ Finset.range N, a ^ j ≤ ∑ j ∈ Finset.range T, a ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN_le_T)
            fun j _ _ ↦ pow_nonneg ha0 j
        have hid : 1 / (16 * η * μ) = (1 / (4 * θ)) / 2 := by dsimp only [θ]; ring
        linarith
      have hid1 : η * σ ^ 2 / (32 * (M : ℝ)) =
          (μ / 2) * ((η ^ 2 * σ ^ 2 / (M : ℝ)) * (1 / (16 * η * μ))) := by
        field_simp [hμ_pos.ne', hη_pos.ne', hM_pos.ne']; ring
      have hid2 : σ ^ 2 / (64 * (M : ℝ) * (T : ℝ) * μ) =
          (1 / (2 * μ * (T : ℝ))) * σ ^ 2 / (32 * (M : ℝ)) := by
        field_simp [hμ_pos.ne', hT_pos.ne', hM_pos.ne']; ring
      have hmain : (1 / 64 : ℝ) * (μ * B ^ 2) ≤
          (μ / 2) * ((η ^ 2 * σ ^ 2 / (M : ℝ)) * ∑ j ∈ Finset.range T, a ^ j) := by
        calc (1 / 64 : ℝ) * (μ * B ^ 2)
            ≤ (1 / 64 : ℝ) * (σ ^ 2 / ((M : ℝ) * (T : ℝ) * μ)) :=
              mul_le_mul_of_nonneg_left hμ_le_noise (by norm_num)
          _ = σ ^ 2 / (64 * (M : ℝ) * (T : ℝ) * μ) := by ring
          _ ≤ η * σ ^ 2 / (32 * (M : ℝ)) := by
              rw [hid2]; exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right hsmall.le (sq_nonneg σ)) (by positivity)
          _ ≤ (μ / 2) * ((η ^ 2 * σ ^ 2 / (M : ℝ)) * ∑ j ∈ Finset.range T, a ^ j) := by
              rw [hid1]; exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hsum_ge (by positivity)) (by positivity)
      exact hmain.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hpow_nn) (by positivity))

end TableBlocks

/-! ### 4. Table 1 Combined Lower Bounds and Corollary 1 (`cor:zeta_lower_bound`) -/

section Table1AndCor1

private lemma quarter_tauZeroTarget_le_div_two {R : ℕ} {H B ζStar : ℝ} (hH : 0 ≤ H) :
    (1 / 4 : ℝ) * tauZeroTarget R H B ζStar ≤ tauZeroTarget R H (B / 2) ζStar := by
  simpa only [show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num,
    show (1 / 2 : ℝ) * B = B / 2 by ring] using
    scale_tauZeroTarget_le (c := (1 / 2 : ℝ)) (R := R) (H := H) (B := B) (ζStar := ζStar)
      (by norm_num) (by norm_num) hH

/-- **Four-Term Table 1 Combined Lower Bound**: for all `2 ≤ M`, `2 ≤ K`,
`1 ≤ R`, `0 ≤ H`, `0 ≤ B`, `0 ≤ σ`, `0 ≤ ζStar`, and `0 ≤ τ`, there exists an `M`-client instance
in `\mathcal{P}^{H, B, \sigma}_{\zeta_\star, \tau}` on `EuclideanSpace ℝ (Fin 8)` achieving subopt
at least `(1 / 663552)` times four of the five Table 1 terms (`H B^2 / (KR)`,
`min (H B^2 / R) (τ B^2 / √R)`, `tauZeroTarget R H B ζStar`, `min (H B^2) (σ B / √(MKR))`; the
fifth drift term `min (σ B / √(KR)) ((H σ^2 B^4)^{1/3} / (K^{1/3} R^{2/3}))` is cited in Table 1
from Glasgow et al. (2022)) uniformly for all `η : ℝ`. -/
theorem exists_table_combined_lower_bound {M K R : ℕ} (hM : 2 ≤ M) (hK : 2 ≤ K) (hR : 1 ≤ R)
    {H B σ ζStar τ : ℝ} (hH : 0 ≤ H) (hB : 0 ≤ B) (hσ : 0 ≤ σ) (hζ : 0 ≤ ζStar) (hτ : 0 ≤ τ) :
    ∃ (P : ProblemInstance M 8 (Fin M × Bool)) (xStar : EuclideanSpace ℝ (Fin 8)),
      InZetaStarTauClassAt P H B σ ζStar τ xStar ∧
        ∀ η : ℝ,
          (1 / 663552 : ℝ) *
              (H * B ^ 2 / ((K : ℝ) * (R : ℝ)) +
                min (H * B ^ 2 / (R : ℝ)) (τ * B ^ 2 / Real.sqrt (R : ℝ)) +
                tauZeroTarget R H B ζStar +
                min (H * B ^ 2) (σ * B / Real.sqrt ((M : ℝ) * (K : ℝ) * (R : ℝ)))) ≤
            ∫ ω, (P.globalObj (ghostIter P K η (K * R) ω) - P.globalObj xStar)
              ∂(P.histLaw (K * R)) := by
  have hM1 : 1 ≤ M := by omega
  let B₀ : ℝ := B / 2; let B₁ : ℝ := B / Real.sqrt 2
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  have hB₁ : 0 ≤ B₁ := by dsimp only [B₁]; positivity
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hB₀_sq : B₀ ^ 2 + B₀ ^ 2 ≤ B₁ ^ 2 := by
    dsimp only [B₀, B₁]; rw [div_pow, div_pow, h2]; ring_nf; exact le_rfl
  have hB₁_sq : B₁ ^ 2 + B₁ ^ 2 ≤ B ^ 2 := by
    dsimp only [B₁]; rw [div_pow, h2]; ring_nf; exact le_rfl
  let P₁ := ProblemInstance.ofDetBernoulli
    (secondOrderClientObj M R H B₀ τ) (secondOrderClientGrad M R H B₀ τ)
  let P₂ := ProblemInstance.ofDetBernoulli
    (tauZeroClientObj M R H B₀ ζStar) (tauZeroClientGrad M R H B₀ ζStar)
  let P₃ := homBlock M K R H B₀; let P₄ := noiseBlock M K R H B₀ σ
  let P₁₂ := P₁.sumSameDist P₂; let P₃₄ := P₃.sumSameDist P₄
  let P : ProblemInstance M 8 (Fin M × Bool) := P₁₂.sumSameDist P₃₄
  let x₁ := secondOrderOpt B₀; let x₂ := tauZeroOpt B₀; let x₃ := homOpt B₀; let x₄ := noiseOpt B₀
  let xStar : EuclideanSpace ℝ (Fin 8) := prodVec (prodVec x₁ x₂) (prodVec x₃ x₄)
  have hd₁ := inZetaStarTauClassAt_secondOrderInstance (R := R) hM hR hH hB₀ le_rfl hτ
  have hd₂ := inZetaStarTauClassAt_tauZeroInstance (R := R) hM hH hB₀ le_rfl hζ
  rw [secondOrderInstance_def] at hd₁; rw [tauZeroInstance_def] at hd₂
  have h1 := inZetaStarTauClassAt_ofDetBernoulli hd₁
  have h2 := inZetaStarTauClassAt_ofDetBernoulli hd₂
  have h3 := inZetaStarTauClassAt_homBlock hM1 (by omega : 1 ≤ K) hR hH hB₀
  have h4 := inZetaStarTauClassAt_noiseBlock (K := K) (R := R) hM1 hH hB₀ hσ
  have h12 : InZetaStarTauClassAt P₁₂ H B₁ 0 ζStar τ (prodVec x₁ x₂) :=
    inZetaStarTauClassAt_sumSameDist rfl h1 h2 (max_self H).le hB₁ hB₀_sq le_rfl
      (by norm_num) hζ (by rw [zero_pow two_ne_zero, zero_add]) (by rw [max_eq_left hτ])
  have h34 : InZetaStarTauClassAt P₃₄ H B₁ σ 0 0 (prodVec x₃ x₄) :=
    inZetaStarTauClassAt_sumSameDist rfl h3 h4 (max_self H).le hB₁ hB₀_sq hσ
      (by rw [zero_pow two_ne_zero, zero_add]) le_rfl (by norm_num) (by rw [max_self])
  have hinst : InZetaStarTauClassAt P H B σ ζStar τ xStar :=
    inZetaStarTauClassAt_sumSameDist rfl h12 h34 (max_self H).le hB hB₁_sq hσ
      (by rw [zero_pow two_ne_zero, zero_add]) hζ (by rw [zero_pow two_ne_zero, add_zero])
      (by rw [max_eq_left hτ])
  refine ⟨P, xStar, hinst, fun η ↦ ?_⟩
  rw [integral_subopt_sumSameDist (by rfl : P₁₂.dist = P₃₄.dist)
      (inZetaStarTauClassAt_iff.mp h12).1 (inZetaStarTauClassAt_iff.mp h34).1 K η (K * R),
    integral_subopt_sumSameDist (by rfl : P₁.dist = P₂.dist)
      (inZetaStarTauClassAt_iff.mp h1).1 (inZetaStarTauClassAt_iff.mp h2).1 K η (K * R),
    integral_subopt_sumSameDist (by rfl : P₃.dist = P₄.dist)
      (inZetaStarTauClassAt_iff.mp h3).1 (inZetaStarTauClassAt_iff.mp h4).1 K η (K * R)]
  have hlb1 : (1 / 663552 : ℝ) * min (H * B ^ 2 / (R : ℝ)) (τ * B ^ 2 / Real.sqrt (R : ℝ)) ≤
      ∫ ω, (P₁.globalObj (ghostIter P₁ K η (K * R) ω) - P₁.globalObj x₁)
        ∂(P₁.histLaw (K * R)) := by
    have hdet := secondOrder_detGhostIter_subopt_ge hM (by omega : 1 ≤ K) hR hH B₀ hτ η
    rw [secondOrderInstance_def,
      ← integral_globalObj_ghostIter_ofDetBernoulli K η (K * R),
      show H * B₀ ^ 2 / (R : ℝ) = (1 / 4 : ℝ) * (H * B ^ 2 / (R : ℝ)) by dsimp [B₀]; ring,
      show τ * B₀ ^ 2 / Real.sqrt (R : ℝ) = (1 / 4 : ℝ) * (τ * B ^ 2 / Real.sqrt (R : ℝ)) by
        dsimp [B₀]; ring, ← mul_min_of_nonneg _ _ (by norm_num)] at hdet
    linarith [show 0 ≤ min (H * B ^ 2 / (R : ℝ)) (τ * B ^ 2 / Real.sqrt (R : ℝ)) from
      le_min (by positivity) (by positivity)]
  have hlb2 : (1 / 663552 : ℝ) * tauZeroTarget R H B ζStar ≤
      ∫ ω, (P₂.globalObj (ghostIter P₂ K η (K * R) ω) - P₂.globalObj x₂)
        ∂(P₂.histLaw (K * R)) := by
    have hdet := tauZero_detGhostIter_subopt_ge hM hK hR hH hB₀ hζ η
    rw [tauZeroInstance_def,
      ← integral_globalObj_ghostIter_ofDetBernoulli K η (K * R)] at hdet
    nlinarith [quarter_tauZeroTarget_le_div_two (R := R) (B := B) (ζStar := ζStar) hH]
  have hlb3 : (1 / 663552 : ℝ) * (H * B ^ 2 / ((K : ℝ) * (R : ℝ))) ≤
      ∫ ω, (P₃.globalObj (ghostIter P₃ K η (K * R) ω) - P₃.globalObj x₃)
        ∂(P₃.histLaw (K * R)) := by
    have hhom := homBlock_subopt_ge (M := M) (B := B₀) hM1 (by omega : 1 ≤ K) hR hH η
    rw [show H * B₀ ^ 2 / ((K : ℝ) * (R : ℝ)) = (1 / 4 : ℝ) * (H * B ^ 2 / ((K : ℝ) * (R : ℝ)))
      by dsimp [B₀]; ring] at hhom
    linarith [show 0 ≤ H * B ^ 2 / ((K : ℝ) * (R : ℝ)) by positivity]
  have hlb4 : (1 / 663552 : ℝ) *
        min (H * B ^ 2) (σ * B / Real.sqrt ((M : ℝ) * (K : ℝ) * (R : ℝ))) ≤
      ∫ ω, (P₄.globalObj (ghostIter P₄ K η (K * R) ω) - P₄.globalObj x₄)
        ∂(P₄.histLaw (K * R)) := by
    have hq : (1 / 4 : ℝ) * min (H * B ^ 2) (σ * B / Real.sqrt ((M : ℝ) * (K : ℝ) * (R : ℝ))) ≤
        min (H * B₀ ^ 2) (σ * B₀ / Real.sqrt ((M : ℝ) * (K : ℝ) * (R : ℝ))) := by
      rw [mul_min_of_nonneg _ _ (by norm_num)]
      refine min_le_min (by dsimp only [B₀]; ring_nf; exact le_rfl) ?_
      rw [show (1 / 4 : ℝ) * (σ * B / Real.sqrt ((M : ℝ) * (K : ℝ) * (R : ℝ))) =
          (1 / 2 : ℝ) * (σ * B₀ / Real.sqrt ((M : ℝ) * (K : ℝ) * (R : ℝ))) by
        dsimp only [B₀]; ring]
      exact mul_le_of_le_one_left (by positivity) (by norm_num)
    have hmin_nn : 0 ≤ min (H * B ^ 2) (σ * B / Real.sqrt ((M : ℝ) * (K : ℝ) * (R : ℝ))) :=
      le_min (by positivity) (by positivity)
    exact (by linarith : (1 / 663552 : ℝ) *
        min (H * B ^ 2) (σ * B / Real.sqrt ((M : ℝ) * (K : ℝ) * (R : ℝ))) ≤
      (1 / 64 : ℝ) * min (H * B₀ ^ 2) (σ * B₀ / Real.sqrt ((M : ℝ) * (K : ℝ) * (R : ℝ)))).trans
      (noiseBlock_subopt_ge hM1 (by omega : 1 ≤ K) hR hH hB₀ hσ η)
  linarith

/-- Uncapped stochastic Table 1 lower bound in the low-noise regime
`\sigma B / \sqrt{M K R} ≤ H B^2`. -/
theorem exists_table_combined_lower_bound_low_noise {M K R : ℕ} (hM : 2 ≤ M) (hK : 2 ≤ K)
    (hR : 1 ≤ R) {H B σ ζStar τ : ℝ} (hH : 0 ≤ H) (hB : 0 ≤ B) (hσ : 0 ≤ σ) (hζ : 0 ≤ ζStar)
    (hτ : 0 ≤ τ)
    (hlow : σ * B / Real.sqrt ((M : ℝ) * (K : ℝ) * (R : ℝ)) ≤ H * B ^ 2) :
    ∃ (P : ProblemInstance M 8 (Fin M × Bool)) (xStar : EuclideanSpace ℝ (Fin 8)),
      InZetaStarTauClassAt P H B σ ζStar τ xStar ∧
        ∀ η : ℝ,
          (1 / 663552 : ℝ) *
              (H * B ^ 2 / ((K : ℝ) * (R : ℝ)) +
                min (H * B ^ 2 / (R : ℝ)) (τ * B ^ 2 / Real.sqrt (R : ℝ)) +
                tauZeroTarget R H B ζStar +
                σ * B / Real.sqrt ((M : ℝ) * (K : ℝ) * (R : ℝ))) ≤
            ∫ ω, (P.globalObj (ghostIter P K η (K * R) ω) - P.globalObj xStar)
              ∂(P.histLaw (K * R)) := by
  obtain ⟨P, xStar, hP, hlb⟩ := exists_table_combined_lower_bound hM hK hR hH hB hσ hζ hτ
  refine ⟨P, xStar, hP, fun η ↦ ?_⟩
  simpa only [min_eq_right hlow] using hlb η

/-- **Corollary 1 (`\label{cor:zeta_lower_bound}`, deterministic form)** for the uniform
first-order heterogeneity class `\mathcal{P}^{H, B, \sigma}_\zeta`: directly derived from the
`\tau = 0` lower bound (`exists_tauZero_lower_bound`) via
`InZetaStarTauClassAt.inZetaClassAt_of_tau_eq_zero`. -/
theorem exists_zeta_lower_bound {M K R : ℕ} (hM : 2 ≤ M) (hK : 2 ≤ K) (hR : 1 ≤ R)
    {H B σ ζ : ℝ} (hH : 0 ≤ H) (hB : 0 ≤ B) (hσ : 0 ≤ σ) (hζ : 0 ≤ ζ) :
    ∃ (P : ProblemInstance M 3 (Fin M)) (xStar : EuclideanSpace ℝ (Fin 3)),
      InZetaClassAt P H B σ ζ xStar ∧
        ∀ η : ℝ,
          (1 / 165888 : ℝ) * tauZeroTarget R H B ζ ≤
            ∫ ω, (P.globalObj (ghostIter P K η (K * R) ω) - P.globalObj xStar)
              ∂(P.histLaw (K * R)) := by
  obtain ⟨P, xStar, hP, hlb⟩ := exists_tauZero_lower_bound hM hK hR hH hB hσ hζ
  exact ⟨P, xStar, hP.inZetaClassAt_of_tau_eq_zero, hlb⟩

/-- **Corollary 1 (`\label{cor:zeta_lower_bound}`, stochastic Table 1 form)** for the uniform
first-order heterogeneity class `\mathcal{P}^{H, B, \sigma}_\zeta`: includes `H B^2 / (KR)`,
`tauZeroTarget R H B \zeta`, and `min (H B^2) (\sigma B / \sqrt{MKR})` for all `η : ℝ`. -/
theorem exists_zeta_table_lower_bound {M K R : ℕ} (hM : 2 ≤ M) (hK : 2 ≤ K) (hR : 1 ≤ R)
    {H B σ ζ : ℝ} (hH : 0 ≤ H) (hB : 0 ≤ B) (hσ : 0 ≤ σ) (hζ : 0 ≤ ζ) :
    ∃ (P : ProblemInstance M 8 (Fin M × Bool)) (xStar : EuclideanSpace ℝ (Fin 8)),
      InZetaClassAt P H B σ ζ xStar ∧
        ∀ η : ℝ,
          (1 / 663552 : ℝ) *
              (H * B ^ 2 / ((K : ℝ) * (R : ℝ)) +
                tauZeroTarget R H B ζ +
                min (H * B ^ 2) (σ * B / Real.sqrt ((M : ℝ) * (K : ℝ) * (R : ℝ)))) ≤
            ∫ ω, (P.globalObj (ghostIter P K η (K * R) ω) - P.globalObj xStar)
              ∂(P.histLaw (K * R)) := by
  obtain ⟨P, xStar, hP, hlb⟩ := exists_table_combined_lower_bound hM hK hR hH hB hσ hζ le_rfl
  refine ⟨P, xStar, hP.inZetaClassAt_of_tau_eq_zero, fun η ↦ ?_⟩
  have h0 : min (H * B ^ 2 / (R : ℝ)) (0 * B ^ 2 / Real.sqrt (R : ℝ)) = 0 := by
    rw [zero_mul, zero_div, min_eq_right (by positivity)]
  simpa only [h0, add_zero] using hlb η

end Table1AndCor1

end Papers.arxiv_2607_14731

end
