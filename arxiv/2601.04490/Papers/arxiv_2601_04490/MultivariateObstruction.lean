module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armen Petrosyan, "A Weighted Kolmogorov
   Metric under Sub-Cubic Moments: Admissible Parameters and an Obstruction", arXiv:2601.04490
   (v2), https://arxiv.org/abs/2601.04490. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_04490.Defs
public import Papers.arxiv_2601_04490.MetricAndWeights
public import Papers.arxiv_2601_04490.OperationalFramework
public import Papers.arxiv_2601_04490.FourierGaussianCounterexample
public import Papers.arxiv_2601_04490.RefutedTheorems
public import Papers.arxiv_2601_04490.Impossibility
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Covariance

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Papers.arxiv_2601_04490.RegularVariationTail
import Papers.arxiv_2601_04490.TruncationAndMoments
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Multivariate Extension, v1 Refutations, and v2 Coordinate-Embedding Lower Bound

Formalizes the multivariate objects and obstructions for `arXiv:2601.04490v2`
(`esson_born.tex`) in `namespace Papers.arxiv_2601_04490` under
standard Lean axioms. Appendix A Item 4 (`esson_born.tex:589-590`) retracts v1 Theorem 6.2 and
notes that the univariate lower bound already
refutes the multivariate $O(n^{-1/2})$ rate claim by coordinate embedding. This module preserves
the v1 disproofs (`refute_thm_multi_constants`, `refute_thm_multi_nhalf`, `refute_thm_multi`) and
adds the general v2 embedding lower bound
(`exists_multivariate_lower_bound_of_hasSymmetricRegVarTail`) and non-$O(n^{-1/2})$ corollary
(`not_isBigO_neg_half_multivariate_of_hasSymmetricRegVarTail`).
-/

public section

noncomputable section

namespace Papers.arxiv_2601_04490

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Topology Asymptotics ENNReal NNReal MatrixOrder

/-! ### 1. Canonical Multivariate Carriers and Standardization -/

/-- Canonical Euclidean norm `‖x‖₂ = √(∑ k, (x k)^2)` on `Fin d → ℝ`, defined via
`EuclideanSpace ℝ (Fin d)`. -/
def euclidNorm {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ‖WithLp.toLp 2 x‖

/-- Unfolding identity for `euclidNorm`. -/
lemma euclidNorm_def {d : ℕ} (x : Fin d → ℝ) : euclidNorm x = ‖WithLp.toLp 2 x‖ := by rfl

/-- Explicit sum-of-squares formula for `euclidNorm`. -/
theorem euclidNorm_eq_sqrt_sum_sq {d : ℕ} (x : Fin d → ℝ) :
    euclidNorm x = √(∑ k : Fin d, (x k) ^ 2) := by
  rw [euclidNorm_def, EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs]

/-- Nonnegativity of `euclidNorm`. -/
theorem euclidNorm_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ euclidNorm x := by
  rw [euclidNorm_def]; exact norm_nonneg _

/-- Evaluation of `euclidNorm` at `0`. -/
@[simp] theorem euclidNorm_zero (d : ℕ) : euclidNorm (0 : Fin d → ℝ) = 0 := by
  rw [euclidNorm_eq_sqrt_sum_sq]; simp

/-- Continuity of `euclidNorm`. -/
theorem continuous_euclidNorm (d : ℕ) : Continuous (euclidNorm : (Fin d → ℝ) → ℝ) := by
  rw [show (euclidNorm : (Fin d → ℝ) → ℝ) = fun x ↦ √(∑ k : Fin d, (x k) ^ 2) from
    funext euclidNorm_eq_sqrt_sum_sq]
  exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun k _ ↦ (continuous_apply k).pow 2)

/-- Multivariate regular exhaustion `h : (Fin d → ℝ) → [0, ∞)` with `h(x) ≍ ‖x‖₂` as
`‖x‖₂ → ∞` (from `arXiv:2601.04490v1` Section 6; retracted in `v2` Appendix A Item 4). -/
def IsMultivariateRegularExhaustion {d : ℕ} (h : (Fin d → ℝ) → ℝ) (c₁ c₂ t₀ : ℝ) : Prop :=
  Measurable h ∧ (∀ x : Fin d → ℝ, 0 ≤ h x) ∧
    Tendsto h (cocompact (Fin d → ℝ)) atTop ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 ≤ t₀ ∧
    ∀ x : Fin d → ℝ, t₀ ≤ euclidNorm x → c₁ * euclidNorm x ≤ h x ∧ h x ≤ c₂ * euclidNorm x

/-- Characterization of `IsMultivariateRegularExhaustion`. -/
@[simp]
lemma isMultivariateRegularExhaustion_iff {d : ℕ} {h : (Fin d → ℝ) → ℝ} {c₁ c₂ t₀ : ℝ} :
    IsMultivariateRegularExhaustion h c₁ c₂ t₀ ↔
      Measurable h ∧ (∀ x : Fin d → ℝ, 0 ≤ h x) ∧
        Tendsto h (cocompact (Fin d → ℝ)) atTop ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 ≤ t₀ ∧
        ∀ x : Fin d → ℝ, t₀ ≤ euclidNorm x → c₁ * euclidNorm x ≤ h x ∧ h x ≤ c₂ * euclidNorm x :=
  Iff.rfl

/-- Local boundedness of a multivariate exhaustion on closed Euclidean balls `{x | ‖x‖₂ ≤ R}`. -/
def IsLocallyBoundedMultivariateExhaustion {d : ℕ} (h : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ R : ℝ, 0 ≤ R → BddAbove (h '' {x : Fin d → ℝ | euclidNorm x ≤ R})

/-- Characterization of `IsLocallyBoundedMultivariateExhaustion`. -/
@[simp]
lemma isLocallyBoundedMultivariateExhaustion_iff {d : ℕ} {h : (Fin d → ℝ) → ℝ} :
    IsLocallyBoundedMultivariateExhaustion h ↔
      ∀ R : ℝ, 0 ≤ R → BddAbove (h '' {x : Fin d → ℝ | euclidNorm x ≤ R}) :=
  Iff.rfl

/-- The Euclidean norm `euclidNorm` satisfies `IsMultivariateRegularExhaustion (1, 1, 0)`. -/
theorem isMultivariateRegularExhaustion_euclidNorm (d : ℕ) :
    IsMultivariateRegularExhaustion (euclidNorm (d := d)) 1 1 0 := by
  refine isMultivariateRegularExhaustion_iff.mpr ⟨(continuous_euclidNorm d).measurable,
    euclidNorm_nonneg, ?_, one_pos, one_pos, le_rfl, fun x _ ↦ by simp⟩
  have h1 : ∀ x : Fin d → ℝ, ‖x‖ ≤ euclidNorm x := fun x ↦ by
    rw [pi_norm_le_iff_of_nonneg (euclidNorm_nonneg x), euclidNorm_eq_sqrt_sum_sq]
    intro k
    have hk : (x k) ^ 2 ≤ ∑ j : Fin d, (x j) ^ 2 :=
      Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
    simpa only [Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using Real.sqrt_le_sqrt hk
  exact tendsto_atTop_mono h1 tendsto_norm_cocompact_atTop

/-- The Euclidean norm `euclidNorm` satisfies `IsLocallyBoundedMultivariateExhaustion`. -/
theorem isLocallyBoundedMultivariateExhaustion_euclidNorm (d : ℕ) :
    IsLocallyBoundedMultivariateExhaustion (euclidNorm (d := d)) := fun R _ ↦
  ⟨R, fun _ ⟨_, hx, hy⟩ ↦ hy ▸ hx⟩

/-- Covariance matrix `Σ_{kl} = cov[X_k, X_l; P]` of `X : Ω → Fin d → ℝ`
(`arXiv:2601.04490v1` Section 6). -/
def sampleCovMatrix {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (X : Ω → Fin d → ℝ)
    (P : Measure Ω) : Matrix (Fin d) (Fin d) ℝ :=
  fun k l ↦ cov[fun ω ↦ X ω k, fun ω ↦ X ω l; P]

/-- Unfolding identity for `sampleCovMatrix`. -/
lemma sampleCovMatrix_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (X : Ω → Fin d → ℝ)
    (P : Measure Ω) :
    sampleCovMatrix X P = fun k l ↦ cov[fun ω ↦ X ω k, fun ω ↦ X ω l; P] := by rfl

/-- Entrywise evaluation lemma for `sampleCovMatrix`. -/
@[simp]
lemma sampleCovMatrix_apply {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (X : Ω → Fin d → ℝ)
    (P : Measure Ω) (k l : Fin d) :
    sampleCovMatrix X P k l = cov[fun ω ↦ X ω k, fun ω ↦ X ω l; P] := by rfl

/-- Standardized multivariate partial sum
$Z_n = \Sigma^{-1/2} \frac{1}{\sqrt{n}} \sum_{j=0}^{n-1} (X_j - \mu)$
(`arXiv:2601.04490v1` Section 6). -/
def multiStdPartialSum {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (X : ℕ → Ω → Fin d → ℝ)
    (P : Measure Ω) (n : ℕ) (ω : Ω) : Fin d → ℝ :=
  Matrix.mulVec (CFC.sqrt (sampleCovMatrix (X 0) P))⁻¹
    ((√(n : ℝ))⁻¹ • ∑ j ∈ Finset.range n, fun k ↦ X j ω k - P[fun ω' ↦ X 0 ω' k])

/-- Unfolding identity for `multiStdPartialSum`. -/
lemma multiStdPartialSum_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (X : ℕ → Ω → Fin d → ℝ)
    (P : Measure Ω) (n : ℕ) :
    multiStdPartialSum X P n = fun ω ↦ Matrix.mulVec (CFC.sqrt (sampleCovMatrix (X 0) P))⁻¹
      ((√(n : ℝ))⁻¹ • ∑ j ∈ Finset.range n, fun k ↦ X j ω k - P[fun ω' ↦ X 0 ω' k]) := by
  rfl

/-- Evaluation lemma for `multiStdPartialSum`. -/
@[simp]
lemma multiStdPartialSum_apply {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (X : ℕ → Ω → Fin d → ℝ)
    (P : Measure Ω) (n : ℕ) (ω : Ω) :
    multiStdPartialSum X P n ω = Matrix.mulVec (CFC.sqrt (sampleCovMatrix (X 0) P))⁻¹
      ((√(n : ℝ))⁻¹ • ∑ j ∈ Finset.range n, fun k ↦ X j ω k - P[fun ω' ↦ X 0 ω' k]) := by
  rfl

/-- Standard `d`-dimensional Gaussian measure $\Phi_d = \mathcal{N}(0, I_d)$ on `Fin d → ℝ`. -/
def stdGaussianPi (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ gaussianReal 0 1

/-- Unfolding identity for `stdGaussianPi`. -/
lemma stdGaussianPi_def (d : ℕ) :
    stdGaussianPi d = Measure.pi fun _ : Fin d ↦ gaussianReal 0 1 := by rfl

/-- Canonical bridge identifying `stdGaussianPi d` with the pushforward of Mathlib's
`ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))` along `WithLp.ofLp`. -/
theorem stdGaussianPi_eq_map_stdGaussian (d : ℕ) :
    stdGaussianPi d = (stdGaussian (EuclideanSpace ℝ (Fin d))).map WithLp.ofLp := by
  have hm_of : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable
  have hm_to : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable
  rw [stdGaussianPi_def, ← map_pi_eq_stdGaussian, Measure.map_map hm_of hm_to,
    show (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) ∘ WithLp.toLp 2 = id from rfl,
    Measure.map_id]

/-- `stdGaussianPi d` is a probability measure. -/
instance isProbabilityMeasure_stdGaussianPi (d : ℕ) : IsProbabilityMeasure (stdGaussianPi d) := by
  rw [stdGaussianPi_def]; infer_instance

/-- Multivariate $(2+\delta)$-tail remainder
$\mathbb{E}[\|X - \mu\|_2^{2+\delta} \mathbf{1}_{\{h(X) > R\}}]$. -/
def multiTailRemainder {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (h : (Fin d → ℝ) → ℝ)
    (X : Ω → Fin d → ℝ) (P : Measure Ω) (δ R : ℝ) : ℝ :=
  ∫ ω, {y : Fin d → ℝ | R < h y}.indicator
    (fun y ↦ euclidNorm (fun k ↦ y k - P[fun ω' ↦ X ω' k]) ^ (2 + δ)) (X ω) ∂P

/-- Unfolding identity for `multiTailRemainder`. -/
lemma multiTailRemainder_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (h : (Fin d → ℝ) → ℝ)
    (X : Ω → Fin d → ℝ) (P : Measure Ω) (δ R : ℝ) :
    multiTailRemainder h X P δ R = ∫ ω, {y : Fin d → ℝ | R < h y}.indicator
      (fun y ↦ euclidNorm (fun k ↦ y k - P[fun ω' ↦ X ω' k]) ^ (2 + δ)) (X ω) ∂P := by
  rfl

/-- Nonnegativity of `multiTailRemainder`. -/
theorem multiTailRemainder_nonneg {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (h : (Fin d → ℝ) → ℝ)
    (X : Ω → Fin d → ℝ) (P : Measure Ω) (δ R : ℝ) :
    0 ≤ multiTailRemainder h X P δ R := by
  rw [multiTailRemainder_def]
  exact integral_nonneg fun ω ↦ Set.indicator_nonneg
    (fun _ _ ↦ Real.rpow_nonneg (euclidNorm_nonneg _) _) _

private lemma cfc_sqrt_smul_one_inv {d : ℕ} {c : ℝ} (hc : 0 < c) :
    (CFC.sqrt (c • (1 : Matrix (Fin d) (Fin d) ℝ)))⁻¹ =
      (√c)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  let B : Matrix (Fin d) (Fin d) ℝ := √c • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hB_nn : (0 : Matrix (Fin d) (Fin d) ℝ) ≤ B :=
    Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.one.smul (Real.sqrt_nonneg c))
  have hBB : B * B = c • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    dsimp only [B]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hc.le, one_mul]
  rw [CFC.sqrt_unique hBB hB_nn]
  refine Matrix.inv_eq_right_inv ?_
  dsimp only [B]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr hc).ne', one_smul, one_mul]

private lemma jointCdf_pi {d : ℕ} (μ : Fin d → Measure ℝ) [∀ k, IsProbabilityMeasure (μ k)]
    (x : Fin d → ℝ) :
    jointCdf (Measure.pi μ) x = ∏ k : Fin d, cdf (μ k) (x k) := by
  rw [jointCdf_apply, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [cdf_eq_real, measureReal_def]

private lemma sampleCovMatrix_pi_diag {d : ℕ} {μ : Fin d → Measure ℝ}
    [∀ k, IsProbabilityMeasure (μ k)] {σ2 : Fin d → ℝ}
    (hmean : ∀ k : Fin d, ∫ x, x ∂(μ k) = 0)
    (hvar : ∀ k : Fin d, Var[id; μ k] = σ2 k)
    (hmem : ∀ k : Fin d, MemLp id 2 (μ k)) :
    (∀ k : Fin d, ∫ ω : ℕ → Fin d → ℝ, ω 0 k ∂(Measure.infinitePi fun _ : ℕ ↦ Measure.pi μ) = 0) ∧
      sampleCovMatrix (fun ω : ℕ → Fin d → ℝ ↦ ω 0)
        (Measure.infinitePi fun _ : ℕ ↦ Measure.pi μ) = Matrix.diagonal σ2 := by
  let P : Measure (ℕ → Fin d → ℝ) := Measure.infinitePi fun _ : ℕ ↦ Measure.pi μ
  let X : ℕ → (ℕ → Fin d → ℝ) → Fin d → ℝ := fun j ω ↦ ω j
  have hm0 : Measurable (X 0) := measurable_pi_apply 0
  have hmap0 : P.map (X 0) = Measure.pi μ := Measure.infinitePi_map_eval _ 0
  have heval_mp (k : Fin d) : MeasurePreserving (fun y : Fin d → ℝ ↦ y k) (Measure.pi μ) (μ k) :=
    measurePreserving_eval μ k
  have hmem_k (k : Fin d) : MemLp (fun y : Fin d → ℝ ↦ y k) 2 (Measure.pi μ) :=
    (hmem k).comp_measurePreserving (heval_mp k)
  refine ⟨fun k ↦ ?_, Matrix.ext fun k l ↦ ?_⟩
  · change ∫ ω, (fun y : Fin d → ℝ ↦ y k) (X 0 ω) ∂P = 0
    rw [← integral_map hm0.aemeasurable (continuous_apply k).aestronglyMeasurable, hmap0]
    exact (integral_map (μ := Measure.pi μ) (φ := fun y : Fin d → ℝ ↦ y k) (f := fun x : ℝ ↦ x)
      (measurable_pi_apply k).aemeasurable continuous_id.aestronglyMeasurable).symm.trans
      (by rw [(heval_mp k).map_eq, hmean k])
  · rw [sampleCovMatrix_apply, Matrix.diagonal_apply]
    change cov[(fun y : Fin d → ℝ ↦ y k) ∘ X 0, (fun y : Fin d → ℝ ↦ y l) ∘ X 0; P] = _
    rw [← covariance_map (continuous_apply k).aestronglyMeasurable
      (continuous_apply l).aestronglyMeasurable hm0.aemeasurable, hmap0]
    by_cases hkl : k = l
    · subst hkl
      simp only [↓reduceIte]
      rw [covariance_self (continuous_apply k).aemeasurable]
      exact ((heval_mp k).variance_fun_comp measurable_id.aemeasurable).trans (hvar k)
    · simp only [hkl, ↓reduceIte]
      have hind : iIndepFun (fun (i : Fin d) (y : Fin d → ℝ) ↦ y i) (Measure.pi μ) :=
        iIndepFun_pi (X := fun _ x ↦ x) fun _ ↦ aemeasurable_id
      exact (hind.indepFun hkl).covariance_eq_zero (hmem_k k) (hmem_k l)

/-! ### 2. Refutation of `thm:multi` Sentence 1 (Constant Independence) for All `d ≥ 1` -/

private def threePointSymmLaw (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal (p / 2) • Measure.dirac (-1) +
    ENNReal.ofReal (p / 2) • Measure.dirac 1 +
    ENNReal.ofReal (1 - p) • Measure.dirac 0

private lemma isProbabilityMeasure_threePointSymmLaw {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (threePointSymmLaw p) := by
  refine ⟨?_⟩
  simp only [threePointSymmLaw, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (Set.mem_univ _),
    Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) (by linarith),
    ← ENNReal.ofReal_add (by linarith) (by linarith),
    show p / 2 + p / 2 + (1 - p) = 1 by ring, ENNReal.ofReal_one]

private lemma integrable_smul_dirac {c : ℝ≥0∞} (hc : c ≠ ∞) (x : ℝ) (f : ℝ → ℝ) :
    Integrable f (c • Measure.dirac x) :=
  (integrable_dirac (by simp : ‖f x‖ₑ < ∞)).smul_measure hc

private lemma integrable_threePointSymmLaw (p : ℝ) (f : ℝ → ℝ) :
    Integrable f (threePointSymmLaw p) :=
  ((integrable_smul_dirac ENNReal.ofReal_ne_top _ f).add_measure
    (integrable_smul_dirac ENNReal.ofReal_ne_top _ f)).add_measure
    (integrable_smul_dirac ENNReal.ofReal_ne_top _ f)

private lemma integral_threePointSymmLaw {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : ℝ → ℝ) :
    ∫ x, f x ∂(threePointSymmLaw p) = (p / 2) * f (-1) + (p / 2) * f 1 + (1 - p) * f 0 := by
  rw [threePointSymmLaw, integral_add_measure
    ((integrable_smul_dirac ENNReal.ofReal_ne_top _ f).add_measure
      (integrable_smul_dirac ENNReal.ofReal_ne_top _ f))
    (integrable_smul_dirac ENNReal.ofReal_ne_top _ f),
    integral_add_measure (integrable_smul_dirac ENNReal.ofReal_ne_top _ f)
      (integrable_smul_dirac ENNReal.ofReal_ne_top _ f),
    integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal (by linarith)]
  simp only [smul_eq_mul]

private lemma ae_threePointSymmLaw_abs_le_one {p : ℝ} :
    ∀ᵐ x ∂(threePointSymmLaw p), |x| ≤ 1 := by
  refine ae_iff.mpr ?_
  have hnot (x : ℝ) (hx : x ∈ ({-1, 1, 0} : Set ℝ)) : ¬ ¬ |x| ≤ 1 := by
    rcases hx with rfl | rfl | rfl <;> norm_num
  have hsub : {x : ℝ | ¬ |x| ≤ 1} ⊆ ({-1, 1, 0} : Set ℝ)ᶜ := fun x hx hmem ↦ hnot x hmem hx
  have hm : MeasurableSet ({-1, 1, 0} : Set ℝ)ᶜ := (Set.toFinite {-1, 1, 0}).measurableSet.compl
  refine measure_mono_null hsub ?_
  simp only [threePointSymmLaw, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hm]
  norm_num

private lemma one_sub_mul_le_one_sub_pow {p : ℝ} (_hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ m : ℕ, 1 - (m : ℝ) * p ≤ (1 - p) ^ m := by
  intro m
  induction m with
  | zero => simp
  | succ k ih =>
      have hk : 0 ≤ (k : ℝ) * p ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg p)
      have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
      calc 1 - ((k + 1 : ℕ) : ℝ) * p
          = (1 - (k : ℝ) * p) * (1 - p) - (k : ℝ) * p ^ 2 := by push_cast; ring
        _ ≤ (1 - (k : ℝ) * p) * (1 - p) := sub_le_self _ hk
        _ ≤ (1 - p) ^ k * (1 - p) := mul_le_mul_of_nonneg_right ih h1p
        _ = (1 - p) ^ (k + 1) := (pow_succ (1 - p) k).symm

/-- Formal refutation of retracted `arXiv:2601.04490v1` Theorem 6.2 (`thm:multi`; catalogued in
`v2` Appendix A Item 4, `esson_born.tex:589-590`), Sentence 1, for EVERY dimension `d ≥ 1`, `δ > 0`,
`q > 0`, and every locally bounded multivariate regular exhaustion `h`: no constants `A, B, C`
independent of the distribution can bound `multivariateWeightedKolmogorovMeasureDist h q (L(Z_n),
  Φ_d)`. -/
theorem refute_thm_multi_constants {d : ℕ} (hd : 1 ≤ d) {h : (Fin d → ℝ) → ℝ} {c₁ c₂ t₀ δ q : ℝ}
    (hh : IsMultivariateRegularExhaustion h c₁ c₂ t₀)
    (hlb : IsLocallyBoundedMultivariateExhaustion h) (hδ0 : 0 < δ) (hq : 0 < q) :
    ¬ ∃ A B C : ℝ, ∀ (P : Measure (ℕ → Fin d → ℝ)) [IsProbabilityMeasure P]
      (X : ℕ → (ℕ → Fin d → ℝ) → Fin d → ℝ),
      iIndepFun X P → (∀ j : ℕ, IdentDistrib (X j) (X 0) P P) →
      (sampleCovMatrix (X 0) P).PosDef →
      Integrable (fun ω ↦ euclidNorm (fun k ↦ X 0 ω k - P[fun ω' ↦ X 0 ω' k]) ^ (2 + δ)) P →
      ∀ n : ℕ, 1 ≤ n → ∀ R : ℝ, 0 < R →
        multivariateWeightedKolmogorovMeasureDist h q
          (P.map (multiStdPartialSum X P n)) (stdGaussianPi d) ≤
          A * (1 + R) ^ (1 - δ) / √(n : ℝ) + B * multiTailRemainder h (X 0) P δ R +
            C * (1 + R) ^ (-q) := by
  rintro ⟨A, B, C, hbound⟩
  obtain ⟨hh_meas, hh_nn, _, _, hc₂, ht₀, hh_bd⟩ := isMultivariateRegularExhaustion_iff.mp hh
  have hlb' := isLocallyBoundedMultivariateExhaustion_iff.mp hlb
  let w₀ : ℝ := (1 + h 0) ^ (-q)
  have hw₀ : 0 < w₀ := Real.rpow_pos_of_pos (by linarith [hh_nn 0]) (-q)
  let M₀ : ℝ := sSup (h '' {x : Fin d → ℝ | euclidNorm x ≤ t₀})
  have hM₀_nn : 0 ≤ M₀ :=
    (hh_nn 0).trans (le_csSup (hlb' t₀ ht₀) ⟨0, by simp [ht₀], rfl⟩)
  obtain ⟨M₁, hM₁⟩ := ((tendsto_rpow_atTop hq).eventually
    (eventually_gt_atTop ((max C 1) * 16 / w₀))).exists_forall_of_atTop
  let R : ℝ := max (max M₀ (c₂ * (d : ℝ)) + 1) (max M₁ 1)
  have hR_pos : 0 < R := by positivity
  have hR_bd : max M₀ (c₂ * (d : ℝ)) + 1 ≤ R := le_max_left _ _
  have hRM₁ : M₁ ≤ R := (le_max_left M₁ 1).trans (le_max_right _ _)
  have hC_term : C * (1 + R) ^ (-q) ≤ w₀ / 16 := by
    have hpow : (max C 1) * 16 / w₀ < (1 + R) ^ q :=
      (hM₁ R hRM₁).trans (Real.rpow_lt_rpow (by linarith [le_max_right M₁ 1]) (by linarith) hq)
    have hinv : (1 + R) ^ (-q) ≤ w₀ / ((max C 1) * 16) := by
      rw [Real.rpow_neg (by linarith), le_div_iff₀ (by positivity : (0 : ℝ) < max C 1 * 16),
        inv_mul_le_iff₀ (Real.rpow_pos_of_pos (by linarith) q)]
      linarith [(div_lt_iff₀ hw₀).mp hpow]
    calc C * (1 + R) ^ (-q) ≤ max C 1 * (1 + R) ^ (-q) :=
          mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.rpow_nonneg (by linarith) _)
      _ ≤ max C 1 * (w₀ / (max C 1 * 16)) := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = w₀ / 16 := by
          have hne : max C 1 ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_right C 1)).ne'
          field_simp [hne]
  obtain ⟨N₁, hN₁⟩ := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
    tendsto_natCast_atTop_atTop).eventually
    (eventually_gt_atTop ((max A 1) * (1 + R) ^ (1 - δ) * 16 / w₀)) |>.exists_forall_of_atTop
  let n : ℕ := max N₁ 1
  have hn1 : 1 ≤ n := le_max_right N₁ 1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hA_term : A * (1 + R) ^ (1 - δ) / √(n : ℝ) ≤ w₀ / 16 := by
    have hgt : max A 1 * (1 + R) ^ (1 - δ) * 16 / w₀ < √(n : ℝ) := by
      rw [Real.sqrt_eq_rpow]; exact hN₁ n (le_max_left N₁ 1)
    have h1 : A * (1 + R) ^ (1 - δ) / √(n : ℝ) ≤
        max A 1 * (1 + R) ^ (1 - δ) / √(n : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left A 1)
        (Real.rpow_nonneg (by linarith) _)) (Real.sqrt_nonneg _)
    have h2 : max A 1 * (1 + R) ^ (1 - δ) / √(n : ℝ) ≤ w₀ / 16 := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hn_pos) (by norm_num : (0 : ℝ) < 16)]
      have h3 := (div_lt_iff₀ hw₀).mp hgt
      linarith
    exact h1.trans h2
  let p : ℝ := (4 * (n : ℝ) * (d : ℝ))⁻¹
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hp_pos : 0 < p := by positivity
  have hp_lt1 : p < 1 := inv_lt_one_of_one_lt₀ (by
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith)
  have _hprob3 : IsProbabilityMeasure (threePointSymmLaw p) :=
    isProbabilityMeasure_threePointSymmLaw hp_pos.le hp_lt1.le
  let μ_p : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ threePointSymmLaw p
  have _hprob_pi : IsProbabilityMeasure μ_p := inferInstance
  let P : Measure (ℕ → Fin d → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ_p
  have _hprob_P : IsProbabilityMeasure P := inferInstance
  let X : ℕ → (ℕ → Fin d → ℝ) → Fin d → ℝ := fun j ω ↦ ω j
  have hmX (j : ℕ) : Measurable (X j) := measurable_pi_apply j
  have hind : iIndepFun X P := iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
  have hident (j : ℕ) : IdentDistrib (X j) (X 0) P P :=
    ⟨(hmX j).aemeasurable, (hmX 0).aemeasurable, by simp only [X, P, Measure.infinitePi_map_eval]⟩
  have hmean1 : ∫ x, x ∂(threePointSymmLaw p) = 0 := by
    rw [integral_threePointSymmLaw hp_pos.le hp_lt1.le]; ring
  have hvar1 : Var[id; threePointSymmLaw p] = p := by
    rw [variance_eq_integral aemeasurable_id]
    simp only [id_eq]
    rw [hmean1, integral_threePointSymmLaw hp_pos.le hp_lt1.le]; ring
  have hmem1 : MemLp id 2 (threePointSymmLaw p) :=
    (memLp_two_iff_integrable_sq aemeasurable_id.aestronglyMeasurable).mpr
      (integrable_threePointSymmLaw p _)
  have hcov := sampleCovMatrix_pi_diag (μ := fun _ : Fin d ↦ threePointSymmLaw p)
    (σ2 := fun _ : Fin d ↦ p) (fun _ ↦ hmean1) (fun _ ↦ hvar1) (fun _ ↦ hmem1)
  have hSigma_eq : sampleCovMatrix (X 0) P = p • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [hcov.2]; ext k l; simp [Matrix.diagonal_apply, Matrix.one_apply]
  have hSigma_pos : (sampleCovMatrix (X 0) P).PosDef := by
    rw [hSigma_eq]; exact Matrix.PosDef.one.smul hp_pos
  have hae_norm : ∀ᵐ ω ∂P, euclidNorm (X 0 ω) ≤ √(d : ℝ) := by
    have hmap0 : P.map (X 0) = μ_p := Measure.infinitePi_map_eval _ 0
    have h_ae_coord (k : Fin d) : ∀ᵐ ω ∂P, |X 0 ω k| ≤ 1 := by
      have hm_k : Measurable (fun ω : ℕ → Fin d → ℝ ↦ X 0 ω k) :=
        (measurable_pi_apply k).comp (hmX 0)
      have hmap_k : P.map (fun ω ↦ X 0 ω k) = threePointSymmLaw p := by
        have hcomp : (fun ω : ℕ → Fin d → ℝ ↦ X 0 ω k) = (fun y : Fin d → ℝ ↦ y k) ∘ X 0 := rfl
        rw [hcomp, ← Measure.map_map (measurable_pi_apply k) (hmX 0), hmap0,
          (measurePreserving_eval (fun _ : Fin d ↦ threePointSymmLaw p) k).map_eq]
      have hae : ∀ᵐ y ∂(P.map (fun ω ↦ X 0 ω k)), y ∈ {x : ℝ | |x| ≤ 1} := by
        rw [hmap_k]; exact ae_threePointSymmLaw_abs_le_one
      exact (ae_map_iff hm_k.aemeasurable
        (measurableSet_le continuous_abs.measurable measurable_const)).mp hae
    have h_ae_P : ∀ᵐ ω ∂P, ∀ k : Fin d, |X 0 ω k| ≤ 1 := ae_all_iff.mpr h_ae_coord
    filter_upwards [h_ae_P] with ω hω
    rw [euclidNorm_eq_sqrt_sum_sq]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ k : Fin d, (X 0 ω k) ^ 2 ≤ ∑ _ : Fin d, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ by
            rw [← sq_abs (X 0 ω k)]; exact pow_le_one₀ (abs_nonneg _) (hω k)
      _ = d := by simp
  have hint_norm : Integrable (fun ω ↦
      euclidNorm (fun k ↦ X 0 ω k - P[fun ω' ↦ X 0 ω' k]) ^ (2 + δ)) P := by
    have hae_bd : ∀ᵐ ω ∂P, ‖euclidNorm (fun k ↦ X 0 ω k - P[fun ω' ↦ X 0 ω' k]) ^ (2 + δ)‖ ≤
        (√(d : ℝ)) ^ (2 + δ) := by
      filter_upwards [hae_norm] with ω hω
      have h0 : (fun k ↦ X 0 ω k - P[fun ω' ↦ X 0 ω' k]) = X 0 ω := by
        ext k; rw [hcov.1 k, sub_zero]
      rw [h0, Real.norm_of_nonneg (Real.rpow_nonneg (euclidNorm_nonneg _) _)]
      exact Real.rpow_le_rpow (euclidNorm_nonneg _) hω (by linarith)
    have hmeas : AEMeasurable (fun ω ↦
        euclidNorm (fun k ↦ X 0 ω k - P[fun ω' ↦ X 0 ω' k]) ^ (2 + δ)) P :=
      (((continuous_euclidNorm d).comp (continuous_pi fun k ↦
        (continuous_apply k).sub continuous_const)).rpow_const
        fun _ ↦ Or.inr (by linarith)).measurable.comp_aemeasurable (hmX 0).aemeasurable
    exact Integrable.of_mem_Icc 0 ((√(d : ℝ)) ^ (2 + δ)) hmeas
      (hae_bd.mono fun ω hω ↦ ⟨Real.rpow_nonneg (euclidNorm_nonneg _) _,
        by rwa [Real.norm_of_nonneg (Real.rpow_nonneg (euclidNorm_nonneg _) _)] at hω⟩)
  have htail_zero : multiTailRemainder h (X 0) P δ R = 0 := by
    rw [multiTailRemainder_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae_norm] with ω hω
    have hsqd : √(d : ℝ) ≤ d := by
      calc √(d : ℝ) ≤ √((d : ℝ) ^ 2) := Real.sqrt_le_sqrt
            (le_self_pow₀ (by exact_mod_cast hd) (by norm_num))
        _ = d := Real.sqrt_sq hd_pos.le
    have h_not : ¬ R < h (X 0 ω) := by
      rcases le_or_gt t₀ (euclidNorm (X 0 ω)) with hbig | hsmall
      · have hle := (hh_bd (X 0 ω) hbig).2
        have hc2_le : c₂ * euclidNorm (X 0 ω) ≤ c₂ * d :=
          mul_le_mul_of_nonneg_left (hω.trans hsqd) hc₂.le
        linarith [le_max_right M₀ (c₂ * (d : ℝ))]
      · have hm0 : h (X 0 ω) ≤ M₀ := le_csSup (hlb' t₀ ht₀) ⟨X 0 ω, hsmall.le, rfl⟩
        linarith [le_max_left M₀ (c₂ * (d : ℝ))]
    rw [Set.indicator_of_notMem h_not]; rfl
  have hmeas_sum : Measurable (multiStdPartialSum X P n) := by
    rw [multiStdPartialSum_def]
    refine measurable_pi_iff.mpr fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    exact Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul
      (measurable_const.mul (Finset.measurable_sum (Finset.range n) fun j _ ↦
        ((measurable_pi_apply k).comp (hmX j)).sub_const _))
  have hE_cdf : 3 / 4 ≤ jointCdf (P.map (multiStdPartialSum X P n)) 0 := by
    let E : Set (ℕ → Fin d → ℝ) := Set.pi (Finset.range n : Set ℕ) fun _ ↦ ({0} : Set (Fin d → ℝ))
    have hE_sub : E ⊆ {ω | ∀ k : Fin d, multiStdPartialSum X P n ω k ≤ 0} := fun ω hω k ↦ by
      have hsum0 : ∑ j ∈ Finset.range n, (fun i ↦ X j ω i - P[fun ω' ↦ X 0 ω' i]) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hXj : ω j = 0 := hω j hj
        ext i; simp only [X, hXj, Pi.zero_apply]
        rw [show (∫ ω', X 0 ω' i ∂P) = 0 from hcov.1 i, sub_zero]
      rw [multiStdPartialSum_apply, hsum0, smul_zero, Matrix.mulVec_zero, Pi.zero_apply]
    have h_zero_singleton : μ_p {0} = ENNReal.ofReal (1 - p) ^ d := by
      have hpi : ({0} : Set (Fin d → ℝ)) = Set.pi Set.univ fun _ : Fin d ↦ ({0} : Set ℝ) := by
        ext x; simp [funext_iff]
      rw [hpi, Measure.pi_pi]
      have h1 : threePointSymmLaw p {0} = ENNReal.ofReal (1 - p) := by
        simp only [threePointSymmLaw, add_apply, smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ))]
        norm_num
      simp [h1]
    have hPE : P.real E = (1 - p) ^ (n * d) := by
      rw [measureReal_def, Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton 0)]
      simp only [h_zero_singleton, Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm d n,
        ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - p)]
    have hber : 3 / 4 ≤ P.real E := by
      rw [hPE]
      have h1 := one_sub_mul_le_one_sub_pow hp_pos.le hp_lt1.le (n * d)
      have hnd : ((n * d : ℕ) : ℝ) * p = 1 / 4 := by
        dsimp only [p]; push_cast; field_simp [hn_pos.ne', hd_pos.ne']
      linarith
    rw [jointCdf_map P hmeas_sum.aemeasurable 0]
    exact hber.trans (measureReal_mono hE_sub)
  have hG_cdf : jointCdf (stdGaussianPi d) 0 ≤ 1 / 2 := by
    rw [stdGaussianPi_def, jointCdf_pi]
    have h0 : cdf (gaussianReal 0 1) 0 = 1 / 2 :=
      TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
    simp only [Pi.zero_apply, h0, Finset.prod_const, Finset.card_fin]
    exact pow_le_of_le_one (by norm_num) (by norm_num) (Nat.ne_zero_of_lt hd)
  have hlow_dist : w₀ / 4 ≤ multivariateWeightedKolmogorovMeasureDist h q
      (P.map (multiStdPartialSum X P n)) (stdGaussianPi d) := by
    have h_prob_map : IsProbabilityMeasure (P.map (multiStdPartialSum X P n)) :=
      (Measure.isProbabilityMeasure_map_iff hmeas_sum.aemeasurable).mpr _hprob_P
    have hbd := mul_abs_sub_le_multivariateWeightedKolmogorovDist (h := h) q
      (bddAbove_multivariateWeightedKolmogorovDist_range hh_nn hq.le
        (jointCdf_nonneg (P.map (multiStdPartialSum X P n))) (jointCdf_le_one _)
        (jointCdf_nonneg (stdGaussianPi d)) (jointCdf_le_one _)) 0
    have habs : 1 / 4 ≤ |jointCdf (P.map (multiStdPartialSum X P n)) 0 -
        jointCdf (stdGaussianPi d) 0| :=
      (by linarith : 1 / 4 ≤ jointCdf (P.map (multiStdPartialSum X P n)) 0 -
        jointCdf (stdGaussianPi d) 0).trans (le_abs_self _)
    have hmul : w₀ / 4 ≤ (1 + h 0) ^ (-q) * |jointCdf (P.map (multiStdPartialSum X P n)) 0 -
        jointCdf (stdGaussianPi d) 0| := by
      simpa only [div_eq_mul_inv, w₀, one_mul] using mul_le_mul_of_nonneg_left habs hw₀.le
    exact hmul.trans ((multivariateWeightedKolmogorovMeasureDist_def _ _ _ _).symm ▸ hbd)
  have hup := hbound P X hind hident hSigma_pos hint_norm n hn1 R hR_pos
  rw [htail_zero, mul_zero, add_zero] at hup
  linarith

/-! ### 3. Multivariate Witness (`multiGaussSymPareto`) and Joint Non-Vacuity (`d ≥ 1`) -/

/-- Coordinate probability measure for the multivariate obstruction witness:
`gaussSymParetoMeasure` in coordinate `0` and `gaussianReal 0 6` in coordinates `k ≥ 1`. -/
def multiGaussSymParetoCoord {d : ℕ} (k : Fin d) : Measure ℝ :=
  if (k : ℕ) = 0 then gaussSymParetoMeasure else gaussianReal 0 6

/-- Product law `multiGaussSymParetoMeasure d` on `Fin d → ℝ` with diagonal covariance `6 · I_d`. -/
def multiGaussSymParetoMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi (multiGaussSymParetoCoord (d := d))

/-- Infinite product probability space for i.i.d. `multiGaussSymParetoMeasure d` vectors. -/
def multiGaussSymParetoProb (d : ℕ) : Measure (ℕ → Fin d → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ multiGaussSymParetoMeasure d

/-- Sequence of i.i.d. random vectors `X_j(ω) = ω(j)` on `multiGaussSymParetoProb d`. -/
def multiGaussSymParetoRV (d : ℕ) (j : ℕ) (ω : ℕ → Fin d → ℝ) : Fin d → ℝ := ω j

/-- Unfolding identity for `multiGaussSymParetoCoord`. -/
lemma multiGaussSymParetoCoord_def {d : ℕ} (k : Fin d) :
    multiGaussSymParetoCoord k =
      if (k : ℕ) = 0 then gaussSymParetoMeasure else gaussianReal 0 6 := by rfl

/-- Unfolding identity for `multiGaussSymParetoMeasure`. -/
lemma multiGaussSymParetoMeasure_def (d : ℕ) :
    multiGaussSymParetoMeasure d = Measure.pi (multiGaussSymParetoCoord (d := d)) := by rfl

/-- Unfolding identity for `multiGaussSymParetoProb`. -/
lemma multiGaussSymParetoProb_def (d : ℕ) :
    multiGaussSymParetoProb d = Measure.infinitePi fun _ : ℕ ↦ multiGaussSymParetoMeasure d := by
  rfl

/-- Evaluation lemma for `multiGaussSymParetoRV`. -/
@[simp] lemma multiGaussSymParetoRV_apply (d : ℕ) (j : ℕ) (ω : ℕ → Fin d → ℝ) :
    multiGaussSymParetoRV d j ω = ω j := by rfl

/-- Each coordinate measure `multiGaussSymParetoCoord k` is a probability measure. -/
instance isProbabilityMeasure_multiGaussSymParetoCoord {d : ℕ} (k : Fin d) :
    IsProbabilityMeasure (multiGaussSymParetoCoord k) := by
  rw [multiGaussSymParetoCoord_def]; split_ifs <;> infer_instance

/-- `multiGaussSymParetoMeasure d` is a probability measure. -/
instance isProbabilityMeasure_multiGaussSymParetoMeasure (d : ℕ) :
    IsProbabilityMeasure (multiGaussSymParetoMeasure d) := by
  rw [multiGaussSymParetoMeasure_def]; infer_instance

/-- `multiGaussSymParetoProb d` is a probability measure. -/
instance isProbabilityMeasure_multiGaussSymParetoProb (d : ℕ) :
    IsProbabilityMeasure (multiGaussSymParetoProb d) := by
  rw [multiGaussSymParetoProb_def]; infer_instance

private lemma integrable_rpow_nine_quarters_coord {d : ℕ} (k : Fin d) :
    Integrable (fun x : ℝ ↦ |x| ^ (9 / 4 : ℝ)) (multiGaussSymParetoCoord k) := by
  rw [multiGaussSymParetoCoord_def]
  split_ifs
  · exact integrable_rpow_nine_quarters_gaussSymParetoMeasure
  · have hmem3 : MemLp id ((3 : ℕ) : ℝ≥0∞) (gaussianReal 0 6) := by
      simpa using memLp_id_gaussianReal (μ := 0) (v := 6) 3
    have h3 : Integrable (fun x : ℝ ↦ |x| ^ (3 : ℝ)) (gaussianReal 0 6) := by
      simpa only [Real.norm_eq_abs, id_eq, ← Real.rpow_natCast, Nat.cast_ofNat] using
        hmem3.integrable_norm_pow (by norm_num)
    exact (integrable_norm_rpow_of_le (p := 9 / 4) (q := 3) (f := id)
      continuous_id.aestronglyMeasurable (by norm_num) (by norm_num) (by norm_num)
      (by simpa only [Real.norm_eq_abs, id_eq] using h3)).congr
      (ae_of_all _ fun _ ↦ by simp only [Real.norm_eq_abs, id_eq])

private lemma memLp_two_multiGaussSymParetoCoord {d : ℕ} (k : Fin d) :
    MemLp id 2 (multiGaussSymParetoCoord k) := by
  refine (memLp_two_iff_integrable_sq aemeasurable_id.aestronglyMeasurable).mpr ?_
  have h94 := integrable_rpow_nine_quarters_coord k
  refine ((integrable_const (1 : ℝ)).add h94).mono' (continuous_id.pow 2).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  simp only [Real.norm_eq_abs, id_eq, Pi.add_apply, abs_pow]
  rcases le_or_gt |x| 1 with hle | hgt
  · have hsq : |x| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) hle
    linarith [Real.rpow_nonneg (abs_nonneg x) (9 / 4 : ℝ)]
  · have hx94 : |x| ^ 2 ≤ |x| ^ (9 / 4 : ℝ) := by
      rw [← Real.rpow_natCast |x| 2, Nat.cast_ofNat]
      exact Real.rpow_le_rpow_of_exponent_le hgt.le (by norm_num)
    linarith [Real.rpow_nonneg (abs_nonneg x) (9 / 4 : ℝ)]

private lemma multiGaussSymPareto_mean_cov {d : ℕ} :
    (∀ k : Fin d, (multiGaussSymParetoProb d)[fun ω ↦ multiGaussSymParetoRV d 0 ω k] = 0) ∧
      sampleCovMatrix (multiGaussSymParetoRV d 0) (multiGaussSymParetoProb d) =
        (6 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hm (k : Fin d) : ∫ x, x ∂(multiGaussSymParetoCoord k) = 0 := by
    rw [multiGaussSymParetoCoord_def]; split_ifs
    · exact integral_id_gaussSymParetoMeasure
    · exact integral_id_gaussianReal
  have hv (k : Fin d) : Var[id; multiGaussSymParetoCoord k] = 6 := by
    rw [multiGaussSymParetoCoord_def]; split_ifs
    · exact variance_id_gaussSymParetoMeasure
    · simp [variance_id_gaussianReal]
  have hcov := sampleCovMatrix_pi_diag (μ := multiGaussSymParetoCoord (d := d))
    (σ2 := fun _ ↦ (6 : ℝ)) hm hv memLp_two_multiGaussSymParetoCoord
  refine ⟨fun k ↦ hcov.1 k, ?_⟩
  rw [show multiGaussSymParetoRV d 0 = fun ω ↦ ω 0 from rfl, multiGaussSymParetoProb_def,
    multiGaussSymParetoMeasure_def, hcov.2]
  ext k l; simp [Matrix.diagonal_apply, Matrix.one_apply]

private lemma integrable_euclidNorm_rpow_multiGaussSymPareto {d : ℕ} (hd : 1 ≤ d) :
    Integrable (fun ω ↦ euclidNorm (multiGaussSymParetoRV d 0 ω) ^ (9 / 4 : ℝ))
      (multiGaussSymParetoProb d) := by
  have hm0 : Measurable (multiGaussSymParetoRV d 0) := measurable_pi_apply 0
  have hcoord (k : Fin d) :
      Integrable (fun ω ↦ |multiGaussSymParetoRV d 0 ω k| ^ (9 / 4 : ℝ))
        (multiGaussSymParetoProb d) := by
    have hmap : (multiGaussSymParetoProb d).map (fun ω ↦ multiGaussSymParetoRV d 0 ω k) =
        multiGaussSymParetoCoord k := by
      have hcomp : (fun ω ↦ multiGaussSymParetoRV d 0 ω k) =
          (fun y : Fin d → ℝ ↦ y k) ∘ multiGaussSymParetoRV d 0 := rfl
      rw [hcomp, ← Measure.map_map (measurable_pi_apply k) hm0]
      change ((multiGaussSymParetoProb d).map (fun ω : ℕ → Fin d → ℝ ↦ ω 0)).map
        (fun y : Fin d → ℝ ↦ y k) = multiGaussSymParetoCoord k
      rw [multiGaussSymParetoProb_def, Measure.infinitePi_map_eval _ 0,
        multiGaussSymParetoMeasure_def, (measurePreserving_eval multiGaussSymParetoCoord k).map_eq]
    exact (integrable_map_measure
      (continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num)).aestronglyMeasurable
      ((measurable_pi_apply k).comp hm0).aemeasurable).mp
      (hmap ▸ integrable_rpow_nine_quarters_coord k)
  let C : ℝ := (√(d : ℝ)) ^ (9 / 4 : ℝ)
  refine ((integrable_finsetSum Finset.univ fun k _ ↦ hcoord k).const_mul C).mono'
    (((continuous_euclidNorm d).rpow_const fun _ ↦ Or.inr (by norm_num)).measurable.comp
      hm0).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (euclidNorm_nonneg _) _)]
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_max_image Finset.univ
    (fun k : Fin d ↦ |multiGaussSymParetoRV d 0 ω k|) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hsum_sq : ∑ k : Fin d, (multiGaussSymParetoRV d 0 ω k) ^ 2 ≤
      (d : ℝ) * |multiGaussSymParetoRV d 0 ω k₀| ^ 2 := by
    calc ∑ k : Fin d, (multiGaussSymParetoRV d 0 ω k) ^ 2
        ≤ ∑ _ : Fin d, |multiGaussSymParetoRV d 0 ω k₀| ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ by
            rw [← sq_abs (multiGaussSymParetoRV d 0 ω k)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hk₀ k (Finset.mem_univ _)) 2
      _ = (d : ℝ) * |multiGaussSymParetoRV d 0 ω k₀| ^ 2 := by simp
  have hnorm_le : euclidNorm (multiGaussSymParetoRV d 0 ω) ≤
      √(d : ℝ) * |multiGaussSymParetoRV d 0 ω k₀| := by
    rw [euclidNorm_eq_sqrt_sum_sq]
    exact (Real.sqrt_le_sqrt hsum_sq).trans_eq (by
      rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (abs_nonneg _)])
  have hk0_le_sum : |multiGaussSymParetoRV d 0 ω k₀| ^ (9 / 4 : ℝ) ≤
      ∑ k : Fin d, |multiGaussSymParetoRV d 0 ω k| ^ (9 / 4 : ℝ) :=
    Finset.single_le_sum (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ k₀)
  calc euclidNorm (multiGaussSymParetoRV d 0 ω) ^ (9 / 4 : ℝ)
      ≤ (√(d : ℝ) * |multiGaussSymParetoRV d 0 ω k₀|) ^ (9 / 4 : ℝ) :=
        Real.rpow_le_rpow (euclidNorm_nonneg _) hnorm_le (by norm_num)
    _ = C * |multiGaussSymParetoRV d 0 ω k₀| ^ (9 / 4 : ℝ) :=
        Real.mul_rpow (Real.sqrt_nonneg _) (abs_nonneg _)
    _ ≤ C * ∑ k : Fin d, |multiGaussSymParetoRV d 0 ω k| ^ (9 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left hk0_le_sum (Real.rpow_nonneg (Real.sqrt_nonneg _) _)

private lemma not_integrable_euclidNorm_cube_multiGaussSymPareto {d : ℕ} (hd : 1 ≤ d) :
    ¬ Integrable (fun ω ↦ euclidNorm (multiGaussSymParetoRV d 0 ω) ^ 3)
      (multiGaussSymParetoProb d) := by
  intro hint
  have hm0 : Measurable (multiGaussSymParetoRV d 0) := measurable_pi_apply 0
  let k0 : Fin d := ⟨0, hd⟩
  have hk0_le (ω : ℕ → Fin d → ℝ) :
      |multiGaussSymParetoRV d 0 ω k0| ^ 3 ≤ euclidNorm (multiGaussSymParetoRV d 0 ω) ^ 3 := by
    have h1 : |multiGaussSymParetoRV d 0 ω k0| ≤ euclidNorm (multiGaussSymParetoRV d 0 ω) := by
      rw [euclidNorm_eq_sqrt_sum_sq, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k0))
    exact pow_le_pow_left₀ (abs_nonneg _) h1 3
  have hint0 : Integrable (fun ω ↦ |multiGaussSymParetoRV d 0 ω k0| ^ 3)
      (multiGaussSymParetoProb d) :=
    hint.mono' (((continuous_abs.pow 3).measurable.comp ((measurable_pi_apply k0).comp
      hm0)).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hk0_le ω)
  have hmap : (multiGaussSymParetoProb d).map (fun ω ↦ multiGaussSymParetoRV d 0 ω k0) =
      gaussSymParetoMeasure := by
    have hcomp : (fun ω ↦ multiGaussSymParetoRV d 0 ω k0) =
        (fun y : Fin d → ℝ ↦ y k0) ∘ multiGaussSymParetoRV d 0 := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply k0) hm0]
    change ((multiGaussSymParetoProb d).map (fun ω : ℕ → Fin d → ℝ ↦ ω 0)).map
      (fun y : Fin d → ℝ ↦ y k0) = gaussSymParetoMeasure
    rw [multiGaussSymParetoProb_def, Measure.infinitePi_map_eval _ 0,
      multiGaussSymParetoMeasure_def, (measurePreserving_eval multiGaussSymParetoCoord k0).map_eq,
      multiGaussSymParetoCoord_def]
    simp [k0]
  have hint_gs : Integrable (fun x : ℝ ↦ |x| ^ 3) gaussSymParetoMeasure :=
    hmap ▸ (integrable_map_measure (continuous_abs.pow 3).aestronglyMeasurable
      ((measurable_pi_apply k0).comp hm0).aemeasurable).mpr hint0
  have hint_rv : Integrable (fun ω ↦ |gaussSymParetoRV 0 ω| ^ 3) gaussSymParetoProb :=
    (integrable_map_measure (continuous_abs.pow 3).aestronglyMeasurable
      (measurable_gaussSymParetoRV 0).aemeasurable).mp
      (by rwa [map_gaussSymParetoRV])
  exact not_integrable_cube_gaussSymParetoRV hint_rv

private lemma multiGaussSymParetoRV_tailRemainder_le {d : ℕ} (hd : 1 ≤ d)
    {h : (Fin d → ℝ) → ℝ} {c₁ c₂ t₀ : ℝ} (hh : IsMultivariateRegularExhaustion h c₁ c₂ t₀)
    (hlb : IsLocallyBoundedMultivariateExhaustion h) :
    ∃ K > 0, ∃ R₀ > 0, ∀ R ≥ R₀,
      multiTailRemainder h (multiGaussSymParetoRV d 0) (multiGaussSymParetoProb d) (1 / 4) R ≤
        K * R ^ (-1 / 4 : ℝ) := by
  let P := multiGaussSymParetoProb d
  let X := multiGaussSymParetoRV d
  let Z : (ℕ → Fin d → ℝ) → ℝ := fun ω ↦ euclidNorm (X 0 ω)
  have hm0 : Measurable (X 0) := measurable_pi_apply 0
  have hmZ : Measurable Z := (continuous_euclidNorm d).measurable.comp hm0
  have hint94 := integrable_euclidNorm_rpow_multiGaussSymPareto hd
  have hintZ : Integrable Z P := by
    refine ((integrable_const (1 : ℝ)).add hint94).mono' hmZ.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (euclidNorm_nonneg _), Pi.add_apply]
    rcases le_or_gt (Z ω) 1 with hle | hgt
    · linarith [Real.rpow_nonneg (euclidNorm_nonneg (X 0 ω)) (9 / 4 : ℝ)]
    · have hz : Z ω ≤ Z ω ^ (9 / 4 : ℝ) := by
        conv_lhs => rw [← Real.rpow_one (Z ω)]
        exact Real.rpow_le_rpow_of_exponent_le hgt.le (by norm_num)
      linarith
  obtain ⟨C₀, hC₀, htail0⟩ := tail_gaussSymParetoMeasure_le
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp htail0
  have hg_int3 : Integrable (fun u : ℝ ↦ |u| ^ 3) (gaussianReal 0 6) := by
    have hmem3 : MemLp id ((3 : ℕ) : ℝ≥0∞) (gaussianReal 0 6) := by
      simpa using memLp_id_gaussianReal (μ := 0) (v := 6) 3
    simpa only [Real.norm_eq_abs, id_eq] using hmem3.integrable_norm_pow (by norm_num)
  let M₃ : ℝ := ∫ u : ℝ, |u| ^ 3 ∂(gaussianReal 0 6)
  have hM₃_nn : 0 ≤ M₃ := integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3
  let Cd : ℝ := (C₀ + (d : ℝ) * M₃) * (d : ℝ) ^ (5 / 2 : ℝ)
  have hCd_pos : 0 < Cd := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    positivity
  have hZ_tail : ∀ᶠ x in atTop, (P.map Z).real {y : ℝ | x < |y|} ≤ Cd * x ^ (-5 / 2 : ℝ) := by
    refine (eventually_ge_atTop ((d : ℝ) * max T₀ 1)).mono fun x hx ↦ ?_
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hxd_ge1 : 1 ≤ x / d := (le_div_iff₀ hd_pos).mpr (by nlinarith [le_max_right T₀ 1])
    have hxd_geT : T₀ ≤ x / d := (le_div_iff₀ hd_pos).mpr (by nlinarith [le_max_left T₀ 1])
    have hxd_pos : 0 < x / d := zero_lt_one.trans_le hxd_ge1
    have hx_pos : 0 < x := by linarith [mul_pos hd_pos hxd_pos, div_mul_cancel₀ x hd_pos.ne']
    have hsub : {ω | x < |Z ω|} ⊆ ⋃ k : Fin d, {ω | x / d < |X 0 ω k|} := fun ω hω ↦ by
      rw [Set.mem_iUnion]
      by_contra! hle
      simp only [Set.mem_ofPred_eq, not_lt] at hle
      have hsq : ∑ k : Fin d, (X 0 ω k) ^ 2 ≤ x ^ 2 := by
        calc ∑ k : Fin d, (X 0 ω k) ^ 2 ≤ ∑ _ : Fin d, (x / d) ^ 2 :=
              Finset.sum_le_sum fun k _ ↦ by
                rw [← sq_abs (X 0 ω k)]; exact pow_le_pow_left₀ (abs_nonneg _) (hle k) 2
          _ = (d : ℝ) * (x / d) ^ 2 := by simp
          _ = x ^ 2 / d := by field_simp [hd_pos.ne']
          _ ≤ x ^ 2 := div_le_self (sq_nonneg x) hd_ge1
      have hnorm : |Z ω| ≤ x := by
        dsimp only [Z]; rw [abs_of_nonneg (euclidNorm_nonneg _), euclidNorm_eq_sqrt_sum_sq]
        exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hx_pos.le)
      exact hnorm.not_gt hω
    have hunion_le : (P.map Z).real {y : ℝ | x < |y|} ≤
        ∑ k : Fin d, P.real {ω | x / d < |X 0 ω k|} := by
      rw [map_measureReal_apply hmZ (measurableSet_lt measurable_const continuous_abs.measurable)]
      have hle_meas : P {ω | x < |Z ω|} ≤ ∑ k : Fin d, P {ω | x / d < |X 0 ω k|} :=
        (measure_mono hsub).trans (measure_iUnion_fintype_le P _)
      have hne_top (k : Fin d) : P {ω | x / d < |X 0 ω k|} ≠ ⊤ := measure_ne_top _ _
      simp only [measureReal_def]
      rw [← ENNReal.toReal_sum fun k _ ↦ hne_top k]
      exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun k _ ↦ hne_top k) hle_meas
    have hcoord_le (k : Fin d) : P.real {ω | x / d < |X 0 ω k|} ≤
        (if (k : ℕ) = 0 then C₀ else M₃) * (x / d) ^ (-5 / 2 : ℝ) := by
      have hmap_k : P.map (fun ω ↦ X 0 ω k) = multiGaussSymParetoCoord k := by
        have hcomp : (fun ω ↦ X 0 ω k) = (fun y : Fin d → ℝ ↦ y k) ∘ X 0 := rfl
        rw [hcomp, ← Measure.map_map (measurable_pi_apply k) hm0]
        change ((multiGaussSymParetoProb d).map (fun ω : ℕ → Fin d → ℝ ↦ ω 0)).map
          (fun y : Fin d → ℝ ↦ y k) = multiGaussSymParetoCoord k
        rw [multiGaussSymParetoProb_def, Measure.infinitePi_map_eval _ 0,
          multiGaussSymParetoMeasure_def,
          (measurePreserving_eval multiGaussSymParetoCoord k).map_eq]
      have hreal : P.real {ω | x / d < |X 0 ω k|} =
          (multiGaussSymParetoCoord k).real {y : ℝ | x / d < |y|} :=
        (map_measureReal_apply (f := fun ω ↦ X 0 ω k) ((measurable_pi_apply k).comp hm0)
          (measurableSet_lt measurable_const continuous_abs.measurable)).symm.trans
            (by rw [hmap_k])
      rw [hreal, multiGaussSymParetoCoord_def]
      split_ifs
      · exact hT₀ (x / d) hxd_geT
      · have hsub3 : {y : ℝ | x / d < |y|} ⊆ {y : ℝ | (x / d) ^ 3 ≤ |y| ^ 3} := fun y hy ↦
          pow_le_pow_left₀ hxd_pos.le (le_of_lt hy) 3
        have hmul3 := (mul_le_mul_of_nonneg_left (measureReal_mono hsub3)
          (pow_nonneg hxd_pos.le 3)).trans (mul_meas_ge_le_integral_of_nonneg
          (μ := gaussianReal 0 6) (ae_of_all _ fun u ↦ pow_nonneg (abs_nonneg u) 3)
          hg_int3 ((x / d) ^ 3))
        have hdiv3 : (gaussianReal 0 6).real {y : ℝ | x / d < |y|} ≤ M₃ * (x / d) ^ (-3 : ℝ) := by
          rw [show (-3 : ℝ) = -(3 : ℕ) by norm_num, Real.rpow_neg hxd_pos.le, Real.rpow_natCast,
            ← div_eq_mul_inv]
          exact (le_div_iff₀' (pow_pos hxd_pos 3)).mpr hmul3
        exact hdiv3.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hxd_ge1 (by norm_num)) hM₃_nn)
    have hsum_bd : ∑ k : Fin d, (if (k : ℕ) = 0 then C₀ else M₃) ≤ C₀ + (d : ℝ) * M₃ := by
      have hpt : ∀ k : Fin d, (if (k : ℕ) = 0 then C₀ else M₃) ≤
          (if k = ⟨0, hd⟩ then C₀ else 0) + M₃ := fun k ↦ by
        by_cases hk : k = ⟨0, hd⟩
        · subst hk
          simp [hM₃_nn]
        · have hk0 : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
          simp only [hk, hk0, ↓reduceIte, zero_add, le_refl]
      calc ∑ k : Fin d, (if (k : ℕ) = 0 then C₀ else M₃)
          ≤ ∑ k : Fin d, ((if k = ⟨0, hd⟩ then C₀ else 0) + M₃) := Finset.sum_le_sum fun k _ ↦ hpt k
        _ = C₀ + (d : ℝ) * M₃ := by simp [Finset.sum_add_distrib]
    have hrpow : (x / d) ^ (-5 / 2 : ℝ) = (d : ℝ) ^ (5 / 2 : ℝ) * x ^ (-5 / 2 : ℝ) := by
      rw [Real.div_rpow hx_pos.le hd_pos.le, show (-5 / 2 : ℝ) = -(5 / 2 : ℝ) by norm_num,
        Real.rpow_neg hx_pos.le, Real.rpow_neg hd_pos.le, div_inv_eq_mul, mul_comm]
    calc (P.map Z).real {y : ℝ | x < |y|}
        ≤ ∑ k : Fin d, (if (k : ℕ) = 0 then C₀ else M₃) * (x / d) ^ (-5 / 2 : ℝ) :=
          hunion_le.trans (Finset.sum_le_sum fun k _ ↦ hcoord_le k)
      _ = (∑ k : Fin d, (if (k : ℕ) = 0 then C₀ else M₃)) * (x / d) ^ (-5 / 2 : ℝ) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (C₀ + (d : ℝ) * M₃) * (x / d) ^ (-5 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hsum_bd (Real.rpow_nonneg hxd_pos.le _)
      _ = Cd * x ^ (-5 / 2 : ℝ) := by rw [hrpow]; dsimp only [Cd]; ring
  obtain ⟨K₁, hK₁, R₁, hR₁, htailZ⟩ := tailRemainder_le_of_tail_rpow_le hCd_pos
    (by norm_num : (2 + 1 / 4 : ℝ) < 5 / 2) (by norm_num) isRegularExhaustion_abs_zero
    isLocallyBoundedExhaustion_abs hintZ (by simpa only [neg_div] using hZ_tail)
  obtain ⟨hh_meas, _, _, _, hc₂, ht₀, hh_bd⟩ := isMultivariateRegularExhaustion_iff.mp hh
  have hlb' := isLocallyBoundedMultivariateExhaustion_iff.mp hlb
  let B : ℝ := sSup (h '' {x : Fin d → ℝ | euclidNorm x ≤ t₀})
  let μZ : ℝ := P[Z]
  have hμZ_nn : 0 ≤ μZ := integral_nonneg fun _ ↦ euclidNorm_nonneg _
  let K : ℝ := (2 : ℝ) ^ (9 / 4 : ℝ) * K₁ * (2 * c₂) ^ (1 / 4 : ℝ)
  let R₀ : ℝ := max (2 * c₂ * R₁) (max (B + 1) (4 * c₂ * μZ))
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨K, by positivity, R₀, hR₀_pos, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := hR₀_pos.trans_le hR
  have hR_R₁ : R₁ ≤ R / (2 * c₂) := (le_div_iff₀' (by positivity)).mpr
    ((le_max_left _ _).trans hR)
  have hR_B : B + 1 ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hR_μ : 4 * c₂ * μZ ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  have hmean0 := multiGaussSymPareto_mean_cov (d := d)
  have htail_pt : ∀ ω, {y : Fin d → ℝ | R < h y}.indicator
      (fun y ↦ euclidNorm (fun k ↦ y k - P[fun ω' ↦ X 0 ω' k]) ^ (2 + (1 / 4 : ℝ))) (X 0 ω) ≤
      (2 : ℝ) ^ (9 / 4 : ℝ) * {z : ℝ | R / (2 * c₂) < |z|}.indicator
        (fun z ↦ |z - μZ| ^ (2 + (1 / 4 : ℝ))) (Z ω) := fun ω ↦ by
    have hsub0 : (fun k ↦ X 0 ω k - P[fun ω' ↦ X 0 ω' k]) = X 0 ω := by
      ext k; rw [hmean0.1 k, sub_zero]
    by_cases hmR : R < h (X 0 ω)
    · have ht_gt : t₀ < euclidNorm (X 0 ω) := by
        by_contra! hle
        have hle_B : h (X 0 ω) ≤ B := le_csSup (hlb' t₀ ht₀) ⟨X 0 ω, hle, rfl⟩
        linarith
      have hZ_gt : R / c₂ < Z ω := (div_lt_iff₀' hc₂).mpr (hmR.trans_le (hh_bd (X 0 ω) ht_gt.le).2)
      have hZ_half : R / (2 * c₂) < Z ω := by
        have : R / (2 * c₂) < R / c₂ := by
          rw [div_lt_div_iff₀ (by positivity) hc₂]; nlinarith
        exact this.trans hZ_gt
      have hZ_diff : Z ω ≤ 2 * |Z ω - μZ| := by
        have hμ_le : μZ ≤ Z ω / 2 := by
          have hμ1 : μZ ≤ R / (4 * c₂) := (le_div_iff₀' (by positivity)).mpr hR_μ
          have hμ2 : R / (4 * c₂) ≤ R / (2 * c₂) / 2 := by
            rw [div_div, show (2 : ℝ) * c₂ * 2 = 4 * c₂ by ring]
          linarith
        linarith [le_abs_self (Z ω - μZ)]
      have hZ_half' : R / (2 * c₂) < |Z ω| := by
        rwa [abs_of_nonneg (euclidNorm_nonneg _)]
      rw [Set.indicator_of_mem hmR, Set.indicator_of_mem hZ_half', hsub0,
        show (2 + 1 / 4 : ℝ) = 9 / 4 by norm_num, ← Real.mul_rpow zero_le_two (abs_nonneg _)]
      exact Real.rpow_le_rpow (euclidNorm_nonneg _) hZ_diff (by norm_num)
    · rw [Set.indicator_of_notMem hmR]
      exact mul_nonneg (by positivity) (Set.indicator_nonneg
        (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
  have hind_int : Integrable (fun ω ↦ {y : Fin d → ℝ | R < h y}.indicator
      (fun y ↦ euclidNorm (fun k ↦ y k - P[fun ω' ↦ X 0 ω' k]) ^ (2 + (1 / 4 : ℝ))) (X 0 ω))
      P := by
    have hm_ind : Measurable ({y : Fin d → ℝ | R < h y}.indicator
        (fun y ↦ euclidNorm (fun k ↦ y k - P[fun ω' ↦ X 0 ω' k]) ^ (2 + (1 / 4 : ℝ)))) :=
      (((continuous_euclidNorm d).comp (continuous_pi fun k ↦
        (continuous_apply k).sub continuous_const)).rpow_const
        fun _ ↦ Or.inr (by norm_num)).measurable.indicator
        (measurableSet_lt measurable_const hh_meas)
    refine hint94.mono' (hm_ind.comp hm0).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    have hnn : 0 ≤ {y : Fin d → ℝ | R < h y}.indicator
        (fun y ↦ euclidNorm (fun k ↦ y k - P[fun ω' ↦ X 0 ω' k]) ^ (2 + (1 / 4 : ℝ)))
        (X 0 ω) :=
      Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (euclidNorm_nonneg _) _) _
    rw [Real.norm_of_nonneg hnn]
    by_cases hmR : R < h (X 0 ω)
    · have hsub0 : (fun k ↦ X 0 ω k - P[fun ω' ↦ X 0 ω' k]) = X 0 ω := by
        ext k; rw [hmean0.1 k, sub_zero]
      rw [Set.indicator_of_mem hmR, hsub0, show (2 + 1 / 4 : ℝ) = 9 / 4 by norm_num]
    · rw [Set.indicator_of_notMem hmR]; exact Real.rpow_nonneg (euclidNorm_nonneg _) _
  have hZ_ind_int : Integrable (fun ω ↦ {z : ℝ | R / (2 * c₂) < |z|}.indicator
      (fun z ↦ |z - μZ| ^ (2 + (1 / 4 : ℝ))) (Z ω)) P := by
    have hm_ind : Measurable ({z : ℝ | R / (2 * c₂) < |z|}.indicator
        (fun z : ℝ ↦ |z - μZ| ^ (2 + (1 / 4 : ℝ)))) :=
      (((continuous_id.sub continuous_const).abs.rpow_const
        fun _ ↦ Or.inr (by norm_num)).measurable).indicator
        (measurableSet_lt measurable_const continuous_abs.measurable)
    refine (((hint94.add (integrable_const (μZ ^ (9 / 4 : ℝ)))).const_mul
      ((2 : ℝ) ^ (9 / 4 : ℝ)))).mono' (hm_ind.comp hmZ).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    have hnn : 0 ≤ {z : ℝ | R / (2 * c₂) < |z|}.indicator
        (fun z ↦ |z - μZ| ^ (2 + (1 / 4 : ℝ))) (Z ω) :=
      Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
    rw [Real.norm_of_nonneg hnn, Pi.add_apply]
    have hbd : |Z ω - μZ| ^ (2 + (1 / 4 : ℝ)) ≤
        (2 : ℝ) ^ (9 / 4 : ℝ) * (Z ω ^ (9 / 4 : ℝ) + μZ ^ (9 / 4 : ℝ)) := by
      have hmax : Z ω ^ (9 / 4 : ℝ) + μZ ^ (9 / 4 : ℝ) ≥ (max (Z ω) μZ) ^ (9 / 4 : ℝ) := by
        rcases le_total (Z ω) μZ with h | h
        · rw [max_eq_right h]; linarith [Real.rpow_nonneg (euclidNorm_nonneg (X 0 ω)) (9 / 4 : ℝ)]
        · rw [max_eq_left h]; linarith [Real.rpow_nonneg hμZ_nn (9 / 4 : ℝ)]
      have h1 : |Z ω - μZ| ≤ 2 * max (Z ω) μZ := by
        have := abs_sub (Z ω) μZ
        rw [abs_of_nonneg (euclidNorm_nonneg _), abs_of_nonneg hμZ_nn] at this
        linarith [le_max_left (Z ω) μZ, le_max_right (Z ω) μZ]
      rw [show (2 + 1 / 4 : ℝ) = 9 / 4 by norm_num]
      exact ((Real.rpow_le_rpow (abs_nonneg _) h1 (by norm_num)).trans_eq
        (Real.mul_rpow zero_le_two (le_max_of_le_left (euclidNorm_nonneg _)))).trans
        (mul_le_mul_of_nonneg_left hmax (by positivity))
    by_cases hmem : R / (2 * c₂) < |Z ω|
    · rw [Set.indicator_of_mem hmem]; exact hbd
    · rw [Set.indicator_of_notMem hmem]
      exact mul_nonneg (by positivity)
        (add_nonneg (Real.rpow_nonneg (euclidNorm_nonneg _) _) (Real.rpow_nonneg hμZ_nn _))
  have hrhs_le := (integral_mono hind_int (hZ_ind_int.const_mul _) htail_pt).trans_eq
    (integral_const_mul _ _)
  have h14 := htailZ (R / (2 * c₂)) hR_R₁
  rw [tailRemainder_def] at h14
  have hpow_eq : (R / (2 * c₂)) ^ (-(5 / 2 - (2 + 1 / 4) : ℝ)) =
      (2 * c₂) ^ (1 / 4 : ℝ) * R ^ (-1 / 4 : ℝ) := by
    rw [show -(5 / 2 - (2 + 1 / 4) : ℝ) = -(1 / 4 : ℝ) by norm_num,
      show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by norm_num,
      Real.div_rpow hR_pos.le (by positivity), Real.rpow_neg hR_pos.le,
      Real.rpow_neg (by positivity : 0 ≤ 2 * c₂), div_inv_eq_mul, mul_comm]
  rw [multiTailRemainder_def]
  calc ∫ ω, {y : Fin d → ℝ | R < h y}.indicator
        (fun y ↦ euclidNorm (fun k ↦ y k - P[fun ω' ↦ X 0 ω' k]) ^ (2 + (1 / 4 : ℝ)))
        (X 0 ω) ∂P
      ≤ (2 : ℝ) ^ (9 / 4 : ℝ) *
          ∫ ω, {z : ℝ | R / (2 * c₂) < |z|}.indicator
            (fun z ↦ |z - μZ| ^ (2 + (1 / 4 : ℝ))) (Z ω) ∂P := hrhs_le
    _ ≤ (2 : ℝ) ^ (9 / 4 : ℝ) * (K₁ * (R / (2 * c₂)) ^ (-(5 / 2 - (2 + 1 / 4) : ℝ))) :=
        mul_le_mul_of_nonneg_left h14 (by positivity)
    _ = K * R ^ (-1 / 4 : ℝ) := by rw [hpow_eq]; dsimp only [K]; ring

/-- Joint non-vacuity witness for the multivariate assumptions of retracted `arXiv:2601.04490v1`
Theorem 6.2 (`thm:multi`; `v2` Appendix A Item 4, `esson_born.tex:589-590`) in every dimension
`d ≥ 1`: `multiGaussSymParetoProb d` and `multiGaussSymParetoRV d` have zero mean, positive definite
covariance `6 · I_d`, finite `2 + 1/4` Euclidean-norm moment, infinite third moment, and
`O(R ^ (-1 / 4))` multivariate tail remainder. -/
theorem nonvacuity_multivariate_gaussSymPareto {d : ℕ} (hd : 1 ≤ d) :
    iIndepFun (multiGaussSymParetoRV d) (multiGaussSymParetoProb d) ∧
      (∀ j : ℕ, IdentDistrib (multiGaussSymParetoRV d j) (multiGaussSymParetoRV d 0)
        (multiGaussSymParetoProb d) (multiGaussSymParetoProb d)) ∧
      (∀ k : Fin d, (multiGaussSymParetoProb d)[fun ω ↦ multiGaussSymParetoRV d 0 ω k] = 0) ∧
      sampleCovMatrix (multiGaussSymParetoRV d 0) (multiGaussSymParetoProb d) =
        (6 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
      (sampleCovMatrix (multiGaussSymParetoRV d 0) (multiGaussSymParetoProb d)).PosDef ∧
      Integrable (fun ω ↦ euclidNorm (fun k ↦ multiGaussSymParetoRV d 0 ω k -
        (multiGaussSymParetoProb d)[fun ω' ↦ multiGaussSymParetoRV d 0 ω' k]) ^
          (2 + (1 / 4 : ℝ))) (multiGaussSymParetoProb d) ∧
      ¬ Integrable (fun ω ↦ euclidNorm (multiGaussSymParetoRV d 0 ω) ^ 3)
        (multiGaussSymParetoProb d) ∧
      IsMultivariateRegularExhaustion (euclidNorm (d := d)) 1 1 0 ∧
      IsLocallyBoundedMultivariateExhaustion (euclidNorm (d := d)) ∧
      ∃ K > 0, ∃ R₀ > 0, ∀ R ≥ R₀,
        multiTailRemainder (euclidNorm (d := d)) (multiGaussSymParetoRV d 0)
          (multiGaussSymParetoProb d) (1 / 4) R ≤ K * R ^ (-(1 / 4 : ℝ)) := by
  have hm_mean := multiGaussSymPareto_mean_cov (d := d)
  have hSigma_pos : (sampleCovMatrix (multiGaussSymParetoRV d 0)
      (multiGaussSymParetoProb d)).PosDef := by
    rw [hm_mean.2]; exact Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 6)
  have hint : Integrable (fun ω ↦ euclidNorm (fun k ↦ multiGaussSymParetoRV d 0 ω k -
      (multiGaussSymParetoProb d)[fun ω' ↦ multiGaussSymParetoRV d 0 ω' k]) ^ (2 + (1 / 4 : ℝ)))
      (multiGaussSymParetoProb d) := by
    have heq : (fun ω ↦ euclidNorm (fun k ↦ multiGaussSymParetoRV d 0 ω k -
        (multiGaussSymParetoProb d)[fun ω' ↦ multiGaussSymParetoRV d 0 ω' k]) ^
          (2 + (1 / 4 : ℝ))) =
        fun ω ↦ euclidNorm (multiGaussSymParetoRV d 0 ω) ^ (9 / 4 : ℝ) := by
      ext ω; rw [show (2 + 1 / 4 : ℝ) = 9 / 4 by norm_num]; congr 2; ext k
      rw [hm_mean.1 k, sub_zero]
    rw [heq]; exact integrable_euclidNorm_rpow_multiGaussSymPareto hd
  have htail := multiGaussSymParetoRV_tailRemainder_le hd
    (isMultivariateRegularExhaustion_euclidNorm d)
    (isLocallyBoundedMultivariateExhaustion_euclidNorm d)
  refine ⟨iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id,
    fun j ↦ ⟨(measurable_pi_apply j).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
      change Measure.map (fun ω : ℕ → Fin d → ℝ ↦ ω j) (multiGaussSymParetoProb d) =
        Measure.map (fun ω : ℕ → Fin d → ℝ ↦ ω 0) (multiGaussSymParetoProb d)
      rw [multiGaussSymParetoProb_def, Measure.infinitePi_map_eval,
        Measure.infinitePi_map_eval]⟩,
    hm_mean.1, hm_mean.2, hSigma_pos, hint, not_integrable_euclidNorm_cube_multiGaussSymPareto hd,
    isMultivariateRegularExhaustion_euclidNorm d,
    isLocallyBoundedMultivariateExhaustion_euclidNorm d, ?_⟩
  simpa only [neg_div] using htail

/-! ### 4. Fourier Product Identification and Refutation of `thm:multi` Sentence 2 (`d ≥ 1`) -/

private lemma charFun_stdPartialSum_gaussSymPareto_eq' (n : ℕ) (u : ℝ) :
    charFun (gaussSymParetoProb.map (stdPartialSum gaussSymParetoRV gaussSymParetoProb n)) u =
      (charFun gaussSymParetoMeasure (u / (√6 * √(n : ℝ)))) ^ n := by
  have h1 : charFun (gaussSymParetoProb.map
      (stdPartialSum gaussSymParetoRV gaussSymParetoProb n)) u =
      ((charFun (gaussSymParetoProb.map
        (stdPartialSum gaussSymParetoRV gaussSymParetoProb n)) u).re : ℂ) :=
    Complex.ext rfl (by simp only [Complex.ofReal_im, charFun_stdPartialSum_gaussSymPareto_im])
  have h2 : charFun gaussSymParetoMeasure (u / (√6 * √(n : ℝ))) =
      ((charFun gaussSymParetoMeasure (u / (√6 * √(n : ℝ)))).re : ℂ) :=
    Complex.ext rfl (by simp only [Complex.ofReal_im, charFun_gaussSymParetoMeasure_im])
  rw [h1, h2, ← Complex.ofReal_pow, charFun_stdPartialSum_gaussSymPareto_re]

private lemma map_multiStdPartialSum_gaussSymPareto_eq {d n : ℕ} (hn : 1 ≤ n) :
    (multiGaussSymParetoProb d).map
        (multiStdPartialSum (multiGaussSymParetoRV d) (multiGaussSymParetoProb d) n) =
      Measure.pi fun k : Fin d ↦
        if (k : ℕ) = 0 then
          gaussSymParetoProb.map (stdPartialSum gaussSymParetoRV gaussSymParetoProb n)
        else gaussianReal 0 1 := by
  let P := multiGaussSymParetoProb d
  let X := multiGaussSymParetoRV d
  let μ_out : Fin d → Measure ℝ := fun k ↦
    if (k : ℕ) = 0 then
      gaussSymParetoProb.map (stdPartialSum gaussSymParetoRV gaussSymParetoProb n)
    else gaussianReal 0 1
  have _hprob_out (k : Fin d) : IsProbabilityMeasure (μ_out k) := by
    dsimp only [μ_out]; split_ifs
    · refine (Measure.isProbabilityMeasure_map_iff ?_).mpr isProbabilityMeasure_gaussSymParetoProb
      rw [stdPartialSum_def]
      exact (Finset.measurable_sum (Finset.range n) fun j _ ↦
        (measurable_gaussSymParetoRV j).sub_const _).const_mul _ |>.aemeasurable
    · infer_instance
  have hmean_cov := multiGaussSymPareto_mean_cov (d := d)
  let r : ℝ := (√6 * √(n : ℝ))⁻¹
  have hZ_eq (ω : ℕ → Fin d → ℝ) :
      multiStdPartialSum X P n ω = r • ∑ j ∈ Finset.range n, X j ω := by
    rw [multiStdPartialSum_apply, hmean_cov.2, cfc_sqrt_smul_one_inv (by norm_num : (0 : ℝ) < 6),
      Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
    congr 1
    · dsimp only [r]; ring
    · ext k; simp only [Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show (∫ ω', X 0 ω' k ∂P) = 0 from hmean_cov.1 k, sub_zero]
  have hmeas_sum : Measurable (multiStdPartialSum X P n) := by
    rw [funext hZ_eq]
    exact (Finset.measurable_sum (Finset.range n) fun j _ ↦ measurable_pi_apply j).const_smul r
  have _hprob_map : IsProbabilityMeasure (P.map (multiStdPartialSum X P n)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas_sum.aemeasurable).mpr
      (isProbabilityMeasure_multiGaussSymParetoProb d)
  rw [← charFun_eq_pi_iff]
  intro t
  let toLp2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) := WithLp.toLp 2
  have hm_toLp : Measurable toLp2 := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable
  let Y : ℕ → (ℕ → Fin d → ℝ) → EuclideanSpace ℝ (Fin d) := fun j ω ↦ toLp2 (X j ω)
  have hm_Y (j : ℕ) : Measurable (Y j) := hm_toLp.comp (measurable_pi_apply j)
  have htoLp_eq (ω : ℕ → Fin d → ℝ) :
      toLp2 (multiStdPartialSum X P n ω) = r • ∑ j ∈ Finset.range n, Y j ω := by
    rw [hZ_eq]; ext k; simp [toLp2, Y, PiLp.smul_apply, Finset.sum_apply]
  have hind : iIndepFun Y P :=
    (iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id).comp
      (fun _ ↦ toLp2) fun _ ↦ hm_toLp
  have hind_s : iIndepFun ((Finset.range n).restrict Y) P := hind.restrict (Finset.range n)
  have hsum_aem : AEMeasurable (fun ω ↦ ∑ j ∈ Finset.range n, Y j ω) P :=
    (Finset.measurable_sum (Finset.range n) fun j _ ↦ hm_Y j).aemeasurable
  have hcf_map : (P.map (multiStdPartialSum X P n)).map toLp2 =
      P.map (fun ω ↦ r • ∑ j ∈ Finset.range n, Y j ω) := by
    rw [Measure.map_map hm_toLp hmeas_sum]; exact congrArg (P.map ·) (funext htoLp_eq)
  rw [hcf_map, charFun_map_smul_comp hsum_aem,
    congrFun (iIndepFun.charFun_map_fun_finsetSum_eq_prod
      (fun j _ ↦ (hm_Y j).aemeasurable) hind_s) (r • t)]
  simp only [Finset.prod_apply]
  have hterm (j : ℕ) :
      charFun (P.map (Y j)) (r • t) =
        ∏ k : Fin d, charFun (multiGaussSymParetoCoord k) (r * t k) := by
    have hmap_j : P.map (Y j) = (multiGaussSymParetoMeasure d).map toLp2 := by
      rw [show Y j = toLp2 ∘ fun ω : ℕ → Fin d → ℝ ↦ ω j from rfl,
        ← Measure.map_map hm_toLp (measurable_pi_apply j),
        show P = Measure.infinitePi fun _ : ℕ ↦ multiGaussSymParetoMeasure d from rfl,
        Measure.infinitePi_map_eval]
    rw [hmap_j, multiGaussSymParetoMeasure_def, charFun_pi]
    rfl
  simp_rw [hterm, Finset.prod_comm (f := fun _ k ↦ charFun (multiGaussSymParetoCoord k) (r * t k)),
    Finset.prod_const, Finset.card_range]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  dsimp only [μ_out, multiGaussSymParetoCoord]
  split_ifs
  · rw [show r * t k = t k / (√6 * √(n : ℝ)) from by dsimp only [r]; ring,
      ← charFun_stdPartialSum_gaussSymPareto_eq']
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hr_real : (n : ℝ) * (6 * (r * t k) ^ 2 / 2) = (t k) ^ 2 / 2 := by
      dsimp only [r]
      rw [mul_pow, inv_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (Nat.cast_nonneg n)]
      field_simp [hn_ne]
    rw [charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_nat_mul]
    congr 1
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_ofNat, NNReal.coe_one,
      Complex.ofReal_ofNat, Complex.ofReal_one, one_mul, mul_neg]
    have hc := congrArg (fun x : ℝ ↦ -(x : ℂ)) hr_real
    push_cast at hc
    simpa only [Complex.ofReal_mul] using hc

private lemma exists_multivariate_embedding_const {d : ℕ} (hd : 1 ≤ d) {h : (Fin d → ℝ) → ℝ}
    {c₁ c₂ t₀ q : ℝ} (hh : IsMultivariateRegularExhaustion h c₁ c₂ t₀)
    (hlb : IsLocallyBoundedMultivariateExhaustion h) (hq : 0 ≤ q) :
    ∃ C > 0, ∀ (P_n : Measure ℝ) [IsProbabilityMeasure P_n],
      C * weightedKolmogorovMeasureDist abs q P_n (gaussianReal 0 1) ≤
        multivariateWeightedKolmogorovMeasureDist h q
          (Measure.pi fun k : Fin d ↦ if k.val = 0 then P_n else gaussianReal 0 1)
          (stdGaussianPi d) := by
  obtain ⟨_, hh_nn, _, _, hc₂, ht₀, hh_bd⟩ := isMultivariateRegularExhaustion_iff.mp hh
  let M₀ : ℝ := sSup (h '' {x : Fin d → ℝ | euclidNorm x ≤ t₀})
  let K : ℝ := max (max 1 c₂) (1 + M₀)
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one ((le_max_left 1 c₂).trans (le_max_left _ _))
  have hw (x : Fin d → ℝ) : K ^ (-q) * (1 + euclidNorm x) ^ (-q) ≤ (1 + h x) ^ (-q) := by
    rw [← Real.mul_rpow hK.le (by linarith [euclidNorm_nonneg x])]
    refine Real.rpow_le_rpow_of_nonpos (by linarith [hh_nn x]) ?_ (neg_nonpos.mpr hq)
    rcases le_or_gt t₀ (euclidNorm x) with hb | hs
    · nlinarith [(hh_bd x hb).2, euclidNorm_nonneg x,
        (le_max_left 1 c₂).trans (le_max_left _ (1 + M₀)),
        (le_max_right 1 c₂).trans (le_max_left _ (1 + M₀))]
    · nlinarith [le_csSup (isLocallyBoundedMultivariateExhaustion_iff.mp hlb t₀ ht₀)
        ⟨x, hs.le, rfl⟩, euclidNorm_nonneg x,
        (le_max_left 1 c₂).trans (le_max_left _ (1 + M₀)), le_max_right (max 1 c₂) (1 + M₀)]
  let d0 : Fin d := ⟨0, hd⟩
  let C : ℝ := K ^ (-q) * ((2 : ℝ) ^ (d - 1))⁻¹
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun P_n _ ↦ ?_⟩
  let μ_out (k : Fin d) : Measure ℝ := if k.val = 0 then P_n else gaussianReal 0 1
  have _ (k : Fin d) : IsProbabilityMeasure (μ_out k) := by
    dsimp only [μ_out]; split_ifs <;> infer_instance
  have h1d : weightedKolmogorovMeasureDist abs q P_n (gaussianReal 0 1) ≤
      C⁻¹ * multivariateWeightedKolmogorovMeasureDist h q (Measure.pi μ_out) (stdGaussianPi d) := by
    rw [weightedKolmogorovMeasureDist_le_iff (fun _ ↦ abs_nonneg _) hq]; intro t
    let x : Fin d → ℝ := fun k ↦ if k = d0 then t else 0
    have hxn : euclidNorm x = |t| := by
      rw [euclidNorm_eq_sqrt_sum_sq, Finset.sum_eq_single d0 (fun k _ hk ↦ by simp [x, hk])
        (fun h ↦ absurd (Finset.mem_univ d0) h)]
      simp [x, Real.sqrt_sq_eq_abs]
    have hpr (ν : Fin d → Measure ℝ) (hν : ∀ k ≠ d0, ν k = gaussianReal 0 1) :
        ∏ k ∈ Finset.univ.erase d0, cdf (ν k) (x k) = ((2 : ℝ) ^ (d - 1))⁻¹ := by
      rw [Finset.prod_congr rfl fun k hk ↦ by
        have hk' := (Finset.mem_erase.mp hk).1
        rw [hν k hk', show x k = 0 by simp [x, hk'],
          TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero, one_div],
        Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ d0), Finset.card_univ,
        Fintype.card_fin, inv_pow]
    have hxd : |jointCdf (Measure.pi μ_out) x - jointCdf (stdGaussianPi d) x| =
        ((2 : ℝ) ^ (d - 1))⁻¹ * |cdf P_n t - cdf (gaussianReal 0 1) t| := by
      rw [stdGaussianPi_def, jointCdf_pi, jointCdf_pi,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d0),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d0),
        show μ_out d0 = P_n by simp [μ_out, d0], show x d0 = t by simp [x],
        hpr μ_out fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hk,
        hpr _ fun _ _ ↦ rfl, ← sub_mul, abs_mul, mul_comm,
        abs_of_nonneg (inv_nonneg.mpr (pow_nonneg zero_le_two (d - 1)))]
    have hpt := (mul_le_mul_of_nonneg_right (hw x) (abs_nonneg _)).trans <|
      mul_abs_sub_le_multivariateWeightedKolmogorovDist (h := h) q
        (bddAbove_multivariateWeightedKolmogorovDist_range hh_nn hq
          (jointCdf_nonneg (Measure.pi μ_out)) (jointCdf_le_one _)
          (jointCdf_nonneg (stdGaussianPi d)) (jointCdf_le_one _)) x
    rw [hxn, hxd, ← multivariateWeightedKolmogorovMeasureDist_def] at hpt
    have hmul := mul_le_mul_of_nonneg_left hpt (inv_nonneg.mpr hC.le)
    rw [show K ^ (-q) * (1 + |t|) ^ (-q) * (((2 : ℝ) ^ (d - 1))⁻¹ *
        |cdf P_n t - cdf (gaussianReal 0 1) t|) =
      C * (exhaustionWeight abs q t * |cdf P_n t - cdf (gaussianReal 0 1) t|) by
        rw [exhaustionWeight_apply]; dsimp only [C]; ring, inv_mul_cancel_left₀ hC.ne'] at hmul
    exact hmul
  simpa only [mul_inv_cancel_left₀ hC.ne'] using mul_le_mul_of_nonneg_left h1d hC.le

/-- Dimension-independent $n^{-1/4}$ lower bound on the multivariate weighted Kolmogorov distance
between the standardized partial sums of `multiGaussSymParetoRV d` and `stdGaussianPi d`, valid
for every `d ≥ 1`, every locally bounded multivariate regular exhaustion `h`, and every `q ≥ 0`. -/
theorem exists_multivariateWeightedKolmogorovMeasureDist_gaussSymPareto_lower_bound {d : ℕ}
    (hd : 1 ≤ d) {h : (Fin d → ℝ) → ℝ} {c₁ c₂ t₀ q : ℝ}
    (hh : IsMultivariateRegularExhaustion h c₁ c₂ t₀)
    (hlb : IsLocallyBoundedMultivariateExhaustion h) (hq : 0 ≤ q) :
    ∃ c > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀,
      c * (n : ℝ) ^ (-1 / 4 : ℝ) ≤
        multivariateWeightedKolmogorovMeasureDist h q
          ((multiGaussSymParetoProb d).map
            (multiStdPartialSum (multiGaussSymParetoRV d) (multiGaussSymParetoProb d) n))
          (stdGaussianPi d) := by
  obtain ⟨C, hC, hemb⟩ := exists_multivariate_embedding_const hd hh hlb hq
  obtain ⟨c₁d, hc₁d, N₀, hN₀, hlow1d⟩ :=
    exists_weightedKolmogorovMeasureDist_abs_gaussSymPareto_lower_bound hq
  refine ⟨C * c₁d, by positivity, N₀, hN₀, fun n hn ↦ ?_⟩
  rw [map_multiStdPartialSum_gaussSymPareto_eq (hN₀.trans hn)]
  have _ : IsProbabilityMeasure
      (gaussSymParetoProb.map (stdPartialSum gaussSymParetoRV gaussSymParetoProb n)) :=
    (Measure.isProbabilityMeasure_map_iff (by
      rw [stdPartialSum_def]
      exact (Finset.measurable_sum _ fun j _ ↦
        (measurable_gaussSymParetoRV j).sub_const _).const_mul _ |>.aemeasurable)).mpr
      isProbabilityMeasure_gaussSymParetoProb
  exact (mul_assoc C c₁d _).symm ▸ (mul_le_mul_of_nonneg_left (hlow1d n hn) hC.le).trans (hemb _)

/-- Witnessed Case 2 counterexample to Theorem 6.2 (`\label{thm:multi}`, Sentence 2) for every
dimension `d ≥ 1`, every locally bounded multivariate regular exhaustion `h`, and every
`q > 0`. -/
theorem refute_thm_multi_nhalf {d : ℕ} (hd : 1 ≤ d) {h : (Fin d → ℝ) → ℝ} {c₁ c₂ t₀ q : ℝ}
    (hh : IsMultivariateRegularExhaustion h c₁ c₂ t₀)
    (hlb : IsLocallyBoundedMultivariateExhaustion h) (hq : 0 < q) :
    let β : ℝ := max 2 (2 * q)⁻¹
    let P := multiGaussSymParetoProb d
    let X := multiGaussSymParetoRV d
    iIndepFun X P ∧ (∀ j : ℕ, IdentDistrib (X j) (X 0) P P) ∧
      (sampleCovMatrix (X 0) P).PosDef ∧
      Integrable (fun ω ↦ euclidNorm (fun k ↦ X 0 ω k - P[fun ω' ↦ X 0 ω' k]) ^
        (2 + (1 / 4 : ℝ))) P ∧
      ¬ Integrable (fun ω ↦ euclidNorm (X 0 ω) ^ 3) P ∧
      (∃ K > 0, ∃ R₀ > 0, ∀ R ≥ R₀,
        multiTailRemainder h (X 0) P (1 / 4) R ≤ K * R ^ (-(1 / 4 : ℝ))) ∧
      0 < β ∧ 1 / 2 ≤ β * (1 / 4) ∧ 1 / 2 ≤ β * q ∧
      ¬ Asymptotics.IsBigO atTop (fun n : ℕ ↦ multivariateWeightedKolmogorovMeasureDist h q
        (P.map (multiStdPartialSum X P n)) (stdGaussianPi d))
        (fun n : ℕ ↦ (n : ℝ) ^ (-1 / 2 : ℝ)) := by
  intro β P X
  obtain ⟨_, hh_nn, _, _, _, _, _⟩ := isMultivariateRegularExhaustion_iff.mp hh
  obtain ⟨hind, hident, _, _, hSigma_pos, hint, hno3, _, _, _⟩ :=
    nonvacuity_multivariate_gaussSymPareto hd
  obtain ⟨c, hc, N₀, _, hlow⟩ :=
    exists_multivariateWeightedKolmogorovMeasureDist_gaussSymPareto_lower_bound hd hh hlb hq.le
  have htail : ∃ K > 0, ∃ R₀ > 0, ∀ R ≥ R₀,
      multiTailRemainder h (X 0) P (1 / 4) R ≤ K * R ^ (-(1 / 4 : ℝ)) := by
    simpa only [neg_div] using multiGaussSymParetoRV_tailRemainder_le hd hh hlb
  have hβ_ge2 : (2 : ℝ) ≤ β := le_max_left 2 (2 * q)⁻¹
  have hβ_ge_q : (2 * q)⁻¹ ≤ β := le_max_right 2 (2 * q)⁻¹
  have hβq : (1 / 2 : ℝ) ≤ β * q := by
    have hmul := mul_le_mul_of_nonneg_right hβ_ge_q hq.le
    rw [show (2 * q)⁻¹ * q = 1 / 2 by field_simp [hq.ne']] at hmul
    exact hmul
  have hf_nn : ∀ n : ℕ, 0 ≤ multivariateWeightedKolmogorovMeasureDist h q
      (P.map (multiStdPartialSum X P n)) (stdGaussianPi d) := fun n ↦ by
    rw [multivariateWeightedKolmogorovMeasureDist_def]
    exact multivariateWeightedKolmogorovDist_nonneg hh_nn q _ _
  refine ⟨hind, hident, hSigma_pos, hint, hno3, htail, lt_of_lt_of_le (by norm_num) hβ_ge2,
    by linarith, hβq, not_isBigO_neg_half_of_lower_neg_quarter hf_nn hc hlow⟩

/-- Formal refutation of both sentences of retracted `arXiv:2601.04490v1` Theorem 6.2 (`thm:multi`;
catalogued in `v2` Appendix A Item 4, `esson_born.tex:589-590`) strictly under standard Lean axioms
in every dimension `d ≥ 1`. -/
theorem refute_thm_multi {d : ℕ} (hd : 1 ≤ d) :
    (∀ {h : (Fin d → ℝ) → ℝ} {c₁ c₂ t₀ δ q : ℝ},
      IsMultivariateRegularExhaustion h c₁ c₂ t₀ →
      IsLocallyBoundedMultivariateExhaustion h → 0 < δ → δ ≤ 1 → 0 < q →
      ¬ ∃ A B C : ℝ, ∀ (P : Measure (ℕ → Fin d → ℝ)) [IsProbabilityMeasure P]
        (X : ℕ → (ℕ → Fin d → ℝ) → Fin d → ℝ),
        iIndepFun X P → (∀ j : ℕ, IdentDistrib (X j) (X 0) P P) →
        (sampleCovMatrix (X 0) P).PosDef →
        Integrable (fun ω ↦ euclidNorm (fun k ↦ X 0 ω k - P[fun ω' ↦ X 0 ω' k]) ^ (2 + δ)) P →
        ∀ n : ℕ, 1 ≤ n → ∀ R : ℝ, 0 < R →
          multivariateWeightedKolmogorovMeasureDist h q
            (P.map (multiStdPartialSum X P n)) (stdGaussianPi d) ≤
            A * (1 + R) ^ (1 - δ) / √(n : ℝ) + B * multiTailRemainder h (X 0) P δ R +
              C * (1 + R) ^ (-q)) ∧
    ¬ ∀ (P : Measure (ℕ → Fin d → ℝ)) [IsProbabilityMeasure P]
      (X : ℕ → (ℕ → Fin d → ℝ) → Fin d → ℝ) (h : (Fin d → ℝ) → ℝ) (c₁ c₂ t₀ δ η K R₀ β q : ℝ),
      iIndepFun X P → (∀ j : ℕ, IdentDistrib (X j) (X 0) P P) →
      (sampleCovMatrix (X 0) P).PosDef →
      0 < δ → δ ≤ 1 →
      Integrable (fun ω ↦ euclidNorm (fun k ↦ X 0 ω k - P[fun ω' ↦ X 0 ω' k]) ^ (2 + δ)) P →
      IsMultivariateRegularExhaustion h c₁ c₂ t₀ →
      0 < η → 0 < K → 0 < R₀ →
      (∀ R ≥ R₀, multiTailRemainder h (X 0) P δ R ≤ K * R ^ (-η)) →
      0 < β → 0 < q → 1 / 2 ≤ β * η → 1 / 2 ≤ β * q →
      Asymptotics.IsBigO atTop (fun n : ℕ ↦
        multivariateWeightedKolmogorovMeasureDist h q
          (P.map (multiStdPartialSum X P n)) (stdGaussianPi d))
        (fun n : ℕ ↦ (n : ℝ) ^ (-1 / 2 : ℝ)) := by
  refine ⟨fun hh hlb hδ0 _ hq ↦ refute_thm_multi_constants hd hh hlb hδ0 hq, fun hall ↦ ?_⟩
  have hw := refute_thm_multi_nhalf hd (isMultivariateRegularExhaustion_euclidNorm d)
    (isLocallyBoundedMultivariateExhaustion_euclidNorm d) (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨hind, hident, hSigma_pos, hint, _, ⟨K, hK, R₀, hR₀, htail⟩, hβ, hβη, hβq, hnoO⟩ := hw
  exact hnoO (hall (multiGaussSymParetoProb d) (multiGaussSymParetoRV d) (euclidNorm (d := d))
    1 1 0 (1 / 4) (1 / 4) K R₀ (max 2 (2 * (1 / 4 : ℝ))⁻¹) (1 / 4) hind hident hSigma_pos
    (by norm_num) (by norm_num) hint (isMultivariateRegularExhaustion_euclidNorm d)
    (by norm_num) hK hR₀ htail hβ (by norm_num) hβη hβq)

/-! ### 5. General Coordinate-Embedding Lower Bound (v2 Appendix A, Item 4) -/

/-- General coordinate-embedding lower bound for every dimension `d ≥ 1`, locally bounded
multivariate regular exhaustion `h`, `q ≥ 0`, and symmetric regularly varying 1D probability law
`ρ`: embedding `ρ` in coordinate `0` with independent standard Gaussians in coordinates `k ≥ 1`
gives an i.i.d. `d`-dimensional sequence with positive definite covariance and eventual
`n ^ (-((α - 2) / 2))` lower bound in `multivariateWeightedKolmogorovMeasureDist h q`. -/
theorem exists_multivariate_lower_bound_of_hasSymmetricRegVarTail {d : ℕ} (hd : 1 ≤ d)
    {h : (Fin d → ℝ) → ℝ} {c₁ c₂ t₀ q α c₀ : ℝ}
    (hh : IsMultivariateRegularExhaustion h c₁ c₂ t₀)
    (hlb : IsLocallyBoundedMultivariateExhaustion h) (hq : 0 ≤ q)
    {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (hρ : HasSymmetricRegVarTail id ρ α c₀) :
    let μ_coord : Fin d → Measure ℝ := fun k ↦ if k.val = 0 then ρ else gaussianReal 0 1
    let P : Measure (ℕ → Fin d → ℝ) := Measure.infinitePi fun _ : ℕ ↦ Measure.pi μ_coord
    let X : ℕ → (ℕ → Fin d → ℝ) → Fin d → ℝ := fun j ω ↦ ω j
    iIndepFun X P ∧ (∀ j : ℕ, IdentDistrib (X j) (X 0) P P) ∧ (sampleCovMatrix (X 0) P).PosDef ∧
      ∃ c > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀, c * (n : ℝ) ^ (-((α - 2) / 2)) ≤
        multivariateWeightedKolmogorovMeasureDist h q
          (P.map (multiStdPartialSum X P n)) (stdGaussianPi d) := by
  intro μ_coord P X
  obtain ⟨_, hsymm, hvar, hα2, hα3, hc₀, htend⟩ := hasSymmetricRegVarTail_iff.mp hρ
  have _ (k : Fin d) : IsProbabilityMeasure (μ_coord k) := by
    dsimp only [μ_coord]; split_ifs <;> infer_instance
  let σ2 : Fin d → ℝ := fun k ↦ if k.val = 0 then Var[id; ρ] else 1
  have hσ2 (k : Fin d) : 0 < σ2 k := by dsimp only [σ2]; split_ifs <;> linarith
  have hcov := sampleCovMatrix_pi_diag (μ := μ_coord) (σ2 := σ2)
    (fun k ↦ by dsimp only [μ_coord]; split_ifs; exacts
      [integral_eq_zero_of_hasSymmetricRegVarTail hρ, integral_id_gaussianReal])
    (fun k ↦ by dsimp only [μ_coord, σ2]; split_ifs <;> simp [variance_id_gaussianReal])
    (fun k ↦ by
      dsimp only [μ_coord]; split_ifs
      · exact (memLp_two_iff_integrable_sq aemeasurable_id.aestronglyMeasurable).mpr
          ((integrable_rpow_of_hasSymmetricRegVarTail hρ (by norm_num : (0 : ℝ) ≤ 2) hα2).congr
            (ae_of_all _ fun _ ↦ by simp))
      · exact memLp_id_gaussianReal 2)
  refine ⟨iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id, fun j ↦
    ⟨(measurable_pi_apply j).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
      simp [X, P, Measure.infinitePi_map_eval]⟩,
    hcov.2.symm ▸ Matrix.posDef_diagonal_iff.mpr hσ2, ?_⟩
  let P₁ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ρ
  let X₁ : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  have hmp0 := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ρ) 0
  have hid0 : IdentDistrib (X₁ 0) id P₁ ρ :=
    ⟨(measurable_pi_apply 0).aemeasurable, aemeasurable_id, hmp0.map_eq.trans Measure.map_id.symm⟩
  have hind₁ : iIndepFun X₁ P₁ := iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
  have hid₁ (j : ℕ) : IdentDistrib (X₁ j) (X₁ 0) P₁ P₁ :=
    ⟨(measurable_pi_apply j).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
      simp [X₁, P₁, Measure.infinitePi_map_eval]⟩
  have hX₁ : HasSymmetricRegVarTail (X₁ 0) P₁ α c₀ := hasSymmetricRegVarTail_iff.mpr
    ⟨(measurable_pi_apply 0).aemeasurable, by
      rw [show (fun ω : ℕ → ℝ ↦ -X₁ 0 ω) = (fun y : ℝ ↦ -y) ∘ X₁ 0 from rfl,
        ← Measure.map_map (g := fun y : ℝ ↦ -y) measurable_neg (measurable_pi_apply 0), hmp0.map_eq]
      simpa using hsymm, hid0.variance_eq.symm ▸ hvar, hα2, hα3, hc₀, htend.congr fun x ↦ by
      have hm : MeasurableSet {y : ℝ | x < |y|} :=
        measurableSet_lt measurable_const continuous_abs.measurable
      simpa [Measure.real, Set.preimage] using
        congrArg (fun u ↦ x ^ α * u.toReal) (hmp0.measure_preimage hm.nullMeasurableSet).symm⟩
  obtain ⟨C_emb, hCe, hemb⟩ := exists_multivariate_embedding_const hd hh hlb hq
  obtain ⟨c₁d, hc₁d, ⟨N₀, hN₀, hlow1d⟩, _⟩ := thm_lower_exhaustionWeight hind₁ hid₁ hX₁
    isRegularExhaustion_abs (isLocallyBoundedExhaustion_of_continuous continuous_abs) hq
  refine ⟨C_emb * c₁d, by positivity, N₀, hN₀, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hN₀.trans hn)
  let P_n := P₁.map (stdPartialSum X₁ P₁ n)
  let μ_out (k : Fin d) := if k.val = 0 then P_n else gaussianReal 0 1
  have _ : IsProbabilityMeasure P_n := (Measure.isProbabilityMeasure_map_iff (by
    rw [stdPartialSum_def]
    exact (Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).sub_const _).const_mul _
      |>.aemeasurable)).mpr inferInstance
  have _ (k : Fin d) : IsProbabilityMeasure (μ_out k) := by
    dsimp only [μ_out]; split_ifs <;> infer_instance
  let r (k : Fin d) := (√(σ2 k) * √(n : ℝ))⁻¹
  let f (y : Fin d → ℝ) (k : Fin d) := r k * y k
  have hsqrt : (CFC.sqrt (Matrix.diagonal σ2))⁻¹ = Matrix.diagonal fun k ↦ (√(σ2 k))⁻¹ := by
    rw [CFC.sqrt_unique (b := Matrix.diagonal fun k ↦ √(σ2 k))
      (by simp [Matrix.diagonal_mul_diagonal, funext fun k ↦ Real.mul_self_sqrt (hσ2 k).le])
      (Matrix.nonneg_iff_posSemidef.mpr
        (Matrix.posSemidef_diagonal_iff.mpr fun _ ↦ Real.sqrt_nonneg _))]
    exact Matrix.inv_eq_right_inv (by simp [Matrix.diagonal_mul_diagonal,
      funext fun k ↦ mul_inv_cancel₀ (Real.sqrt_pos.mpr (hσ2 k)).ne'])
  have hZ (ω : ℕ → Fin d → ℝ) : multiStdPartialSum X P n ω = ∑ j ∈ Finset.range n, f (X j ω) := by
    rw [multiStdPartialSum_apply, hcov.2, hsqrt]; ext k
    simp only [f, r, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      show (∫ ω', X 0 ω' k ∂P) = 0 from hcov.1 k, sub_zero, Finset.mul_sum, mul_inv_rev]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hmf : Measurable f :=
    measurable_pi_iff.mpr fun k ↦ measurable_const.mul (measurable_pi_apply k)
  have hms : Measurable (multiStdPartialSum X P n) := by
    rw [funext hZ]; exact Finset.measurable_sum _ fun j _ ↦ hmf.comp (measurable_pi_apply j)
  have _ : IsProbabilityMeasure (P.map (multiStdPartialSum X P n)) :=
    (Measure.isProbabilityMeasure_map_iff hms.aemeasurable).mpr inferInstance
  have hmap : P.map (multiStdPartialSum X P n) = Measure.pi μ_out := by
    rw [← charFun_eq_pi_iff]; intro t
    let L : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) := WithLp.toLp 2
    have hmL : Measurable L := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable
    let Y (j : ℕ) (ω : ℕ → Fin d → ℝ) := L (f (X j ω))
    have hindY : iIndepFun ((Finset.range n).restrict Y) P :=
      ((iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id).comp
        (fun _ ↦ L ∘ f) fun _ ↦ hmL.comp hmf).restrict (Finset.range n)
    rw [Measure.map_map hmL hms, show L ∘ multiStdPartialSum X P n = fun ω ↦ ∑ j ∈ Finset.range n,
      Y j ω from funext fun ω ↦ by simp only [Function.comp_apply, hZ]; ext k; simp [L, Y],
      congrFun (iIndepFun.charFun_map_fun_finsetSum_eq_prod (X := Y)
        (fun j _ ↦ (hmL.comp (hmf.comp (measurable_pi_apply j))).aemeasurable) hindY) t]
    simp only [Finset.prod_apply]
    have ht (j : ℕ) : charFun (P.map (Y j)) t = ∏ k : Fin d, charFun (μ_coord k) (r k * t k) := by
      have hmj : P.map (Y j) = (Measure.pi μ_coord).map (L ∘ f) := by
        rw [show Y j = (L ∘ f) ∘ X j from rfl,
          ← Measure.map_map (hmL.comp hmf) (measurable_pi_apply j),
          show P.map (X j) = Measure.pi μ_coord from Measure.infinitePi_map_eval _ j]
      rw [hmj, ← charFun_pi (t := L fun k ↦ r k * t k), charFun_apply, charFun_apply,
        integral_map (hmL.comp hmf).aemeasurable (by fun_prop : Continuous _).aestronglyMeasurable,
        integral_map hmL.aemeasurable (by fun_prop : Continuous _).aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      simp only [Function.comp_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, L, f]
      exact congrArg (fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I))
        (Finset.sum_congr rfl fun k _ ↦ by ring)
    simp_rw [ht, Finset.prod_comm (f := fun _ k ↦ charFun (μ_coord k) (r k * t k)),
      Finset.prod_const, Finset.card_range]
    refine Finset.prod_congr rfl fun k _ ↦ ?_; dsimp only [μ_out, μ_coord, r, σ2]; split_ifs
    · rw [← hid0.variance_eq, show (√Var[X₁ 0; P₁] * √(n : ℝ))⁻¹ * t k =
        t k / (√Var[X₁ 0; P₁] * √(n : ℝ)) by ring, ← hmp0.map_eq,
        ← charFun_stdPartialSum_eq_pow hind₁ hid₁ hX₁ n (t k)]
    · rw [charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_nat_mul]; congr 1
      have hr : (n : ℝ) * (((√1 * √(n : ℝ))⁻¹ * t k) ^ 2 / 2) = (t k) ^ 2 / 2 := by
        rw [Real.sqrt_one, one_mul, mul_pow, inv_pow, Real.sq_sqrt hn_pos.le]
        field_simp [hn_pos.ne']
      have hc := congrArg (fun x : ℝ ↦ -(x : ℂ)) hr; push_cast at hc
      simpa [Complex.ofReal_mul] using hc
  rw [hmap]
  have hlow_n : c₁d * (n : ℝ) ^ (-((α - 2) / 2)) ≤ weightedKolmogorovMeasureDist abs q P_n
      (gaussianReal 0 1) := by
    have hc : (n : ℝ) ^ ((α - 2) / 2) * (n : ℝ) ^ (-((α - 2) / 2)) = 1 := by
      rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
    exact (mul_le_mul_of_nonneg_right (hlow1d n hn) (Real.rpow_nonneg hn_pos.le _)).trans_eq
      (by rw [mul_right_comm, hc, one_mul])
  exact (mul_assoc C_emb c₁d _).symm ▸ (mul_le_mul_of_nonneg_left hlow_n hCe.le).trans (hemb P_n)

/-- Non-$O(n^{-1/2})$ multivariate rate obstruction by coordinate embedding for every dimension
`d ≥ 1`, locally bounded multivariate regular exhaustion `h`, `q ≥ 0`, and symmetric regularly
varying 1D probability law `ρ`. -/
theorem not_isBigO_neg_half_multivariate_of_hasSymmetricRegVarTail {d : ℕ} (hd : 1 ≤ d)
    {h : (Fin d → ℝ) → ℝ} {c₁ c₂ t₀ q α c₀ : ℝ}
    (hh : IsMultivariateRegularExhaustion h c₁ c₂ t₀)
    (hlb : IsLocallyBoundedMultivariateExhaustion h) (hq : 0 ≤ q)
    {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (hρ : HasSymmetricRegVarTail id ρ α c₀) :
    let μ_coord : Fin d → Measure ℝ := fun k ↦ if k.val = 0 then ρ else gaussianReal 0 1
    let P : Measure (ℕ → Fin d → ℝ) := Measure.infinitePi fun _ : ℕ ↦ Measure.pi μ_coord
    let X : ℕ → (ℕ → Fin d → ℝ) → Fin d → ℝ := fun j ω ↦ ω j
    ¬ Asymptotics.IsBigO atTop
      (fun n : ℕ ↦ multivariateWeightedKolmogorovMeasureDist h q
        (P.map (multiStdPartialSum X P n)) (stdGaussianPi d))
      (fun n : ℕ ↦ (n : ℝ) ^ (-1 / 2 : ℝ)) := by
  intro μ_coord P X hO
  obtain ⟨_, _, _, _, hα3, _, _⟩ := hasSymmetricRegVarTail_iff.mp hρ
  obtain ⟨_, _, _, c, hc, N₀, hN₀, hlow⟩ :=
    exists_multivariate_lower_bound_of_hasSymmetricRegVarTail hd hh hlb hq hρ
  obtain ⟨M, hM⟩ := hO.bound
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((3 - α) / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : (0 : ℝ) < (3 - α) / 2)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn, hMc, hbd⟩ :=
    ((eventually_ge_atTop N₀).and ((htend.eventually (eventually_gt_atTop (M / c))).and hM)).exists
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hN₀.trans hn)
  rw [Real.norm_of_nonneg ((mul_nonneg hc.le (Real.rpow_nonneg hn_pos.le _)).trans (hlow n hn)),
    Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at hbd
  have h1 := mul_le_mul_of_nonneg_right ((hlow n hn).trans hbd) (Real.rpow_nonneg hn_pos.le (1 / 2))
  rw [mul_assoc, ← Real.rpow_add hn_pos, show -((α - 2) / 2) + 1 / 2 = (3 - α) / 2 by ring,
    mul_assoc, ← Real.rpow_add hn_pos, show (-1 / 2 : ℝ) + 1 / 2 = 0 by ring, Real.rpow_zero,
    mul_one] at h1
  linarith [(div_lt_iff₀ hc).mp hMc]

end Papers.arxiv_2601_04490
