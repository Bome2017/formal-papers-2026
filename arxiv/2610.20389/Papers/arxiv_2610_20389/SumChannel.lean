module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Kazemi, Mert Ozates, "Exact Joint
   MAP Decoding for Unknown Load and Message Counts in Orthogonal Unsourced Random Access",
   arXiv:2610.20389 (v1), https://arxiv.org/abs/2610.20389v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Probability.Independence.Conditional
public import Papers.arxiv_2610_20389.Model
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sum-Only Statistic, Orthogonal Centering Projection, and Scalar Load Channel

This module formalizes the orthogonal decomposition `Y = (1^T Y / M) 1 + P Y`, the scalar load
channel (`\ref{eq:scalar}`), noise independence `W ⟂ P Z`, and conditional independence
`T ⟂ R | K` from Section IV (*What a Sum-Only Receiver Discards*) of Mohammad Kazemi and Mert
Ozates, *Exact Joint MAP Decoding for Unknown Load and Message Counts in Orthogonal Unsourced
Random Access*, `arXiv:2610.20389v1`, under standard Lean axioms.

## Mathematical overview

1. **Sum-Only Statistic `T = 1^T Y` and Orthogonal Centering Projection `P = I - 1 1^T / M`**:
   - `sumStat y = ∑ m, y m = ⟪onesVec M, y⟫` extracts the total received energy across all `M`
     orthogonal resources, while `residualStat y = (centeringMatrix M).toEuclideanLin y` projects
     `y` onto `(ℝ ∙ onesVec M)ᗮ`.
   - For `M > 0`, `centeringMatrix M` is symmetric, idempotent, positive semidefinite, annihilates
     `onesVec M`, and agrees with `Submodule.starProjection (ℝ ∙ onesVec M)ᗮ`.

2. **Scalar Load Channel (`eq:scalar`)**:
   - Under `loadObservationKernel Kmax M a σ p q` (and on the coupled generative product space
     `uraModelGenMeasure π p σ`), `T = a K + W` with `W ~ N(0, M σ²)`.

3. **Noise Independence `W ⟂ P Z` and Conditional Independence `T ⟂ R | K`**:
   - For `M > 0` and `Z ~ N(0, σ² I_M)`, `W = sumStat Z` and `P Z = residualStat Z` have zero
     cross-covariance and are independent (`IndepFun`).
   - Conditioned on `K = q`, `T` and `R` are independent (`IndepFun` under
     `loadObservationKernel`, and `CondIndepFun` given `K` jointly on `uraModelGenMeasure` and
     `uraJointMeasure`).

## Main declarations

* `Papers.arxiv_2610_20389.onesVec`, `Papers.arxiv_2610_20389.sumStat`,
  `Papers.arxiv_2610_20389.centeringMatrix`, `Papers.arxiv_2610_20389.residualStat`:
  all-ones vector, sum statistic `T`, centering projection matrix `P`, and residual `R = P Y`.
* `Papers.arxiv_2610_20389.loadObservationKernel`,
  `Papers.arxiv_2610_20389.uraModelGenMeasure`,
  `Papers.arxiv_2610_20389.map_sumStat_loadObservationKernel`: load-level observation kernel,
  generative noise space, and scalar Gaussian channel `eq:scalar`.
* `Papers.arxiv_2610_20389.indepFun_sumStat_residualStat_multivariateGaussian`,
  `Papers.arxiv_2610_20389.indepFun_sumStat_residualStat_loadObservationKernel`,
  `Papers.arxiv_2610_20389.condIndepFun_sumStat_residualStat_uraModelGenMeasure`,
  `Papers.arxiv_2610_20389.condIndepFun_sumStat_residualStat_uraJointMeasure`: noise
  independence `W ⟂ P Z` and conditional independence `T ⟂ R | K`.

## Source correspondence

* `main.tex` lines 105–120: Section IV (*What a Sum-Only Receiver
  Discards*, `\label{eq:scalar}` and the independence claims in Proposition 1).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_20389

open Convexity MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

/-! ### 1. Sum-only statistic `T = 1^T Y` and centering projection `P = I - 1 1^T / M` -/

/-- All-ones vector `1 ∈ ℝ^M` in `EuclideanSpace ℝ (Fin M)`. -/
noncomputable def onesVec (M : ℕ) : EuclideanSpace ℝ (Fin M) :=
  WithLp.toLp 2 (fun _ ↦ 1)

theorem onesVec_def (M : ℕ) :
    onesVec M = WithLp.toLp 2 (fun _ ↦ 1) := by
  rfl

@[simp, grind =]
theorem onesVec_apply (M : ℕ) (m : Fin M) :
    onesVec M m = 1 := by
  rfl

theorem inner_onesVec_self (M : ℕ) :
    ⟪onesVec M, onesVec M⟫ = (M : ℝ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct]

/-- Sum-only statistic `T = 1^T y = ∑ m, y m`. -/
noncomputable def sumStat {M : ℕ} (y : EuclideanSpace ℝ (Fin M)) : ℝ :=
  ∑ m, y m

theorem sumStat_def {M : ℕ} :
    sumStat (M := M) = fun y ↦ ∑ m, y m := by
  rfl

@[simp, grind =]
theorem sumStat_apply {M : ℕ} (y : EuclideanSpace ℝ (Fin M)) :
    sumStat y = ∑ m, y m := by
  rfl

/-- `sumStat y` equals the Euclidean inner product `⟪onesVec M, y⟫`. -/
theorem sumStat_eq_inner_onesVec {M : ℕ} (y : EuclideanSpace ℝ (Fin M)) :
    sumStat y = ⟪onesVec M, y⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct]

theorem sumStat_add {M : ℕ} (x y : EuclideanSpace ℝ (Fin M)) :
    sumStat (x + y) = sumStat x + sumStat y := by
  simp [sumStat_apply, Finset.sum_add_distrib]

theorem sumStat_smul {M : ℕ} (c : ℝ) (y : EuclideanSpace ℝ (Fin M)) :
    sumStat (c • y) = c * sumStat y := by
  simp [sumStat_apply, Finset.mul_sum]

theorem sumStat_onesVec (M : ℕ) :
    sumStat (onesVec M) = (M : ℝ) := by
  simp

theorem sumStat_multinomialToEuclidean {M : ℕ} (n : Fin M → ℕ) :
    sumStat (multinomialToEuclidean n) = (totalLoad n : ℝ) := by
  simp [sumStat_apply, totalLoad_apply]

@[fun_prop]
theorem measurable_sumStat {M : ℕ} :
    Measurable (sumStat (M := M)) := by
  unfold sumStat
  fun_prop

/-- Centering projection matrix `P = I - 1 1^T / M` on `Fin M`. -/
noncomputable def centeringMatrix (M : ℕ) : Matrix (Fin M) (Fin M) ℝ :=
  1 - ((M : ℝ)⁻¹) • Matrix.of (fun _ _ ↦ 1)

theorem centeringMatrix_def (M : ℕ) :
    centeringMatrix M = 1 - ((M : ℝ)⁻¹) • Matrix.of (fun _ _ ↦ 1) := by
  rfl

@[simp, grind =]
theorem centeringMatrix_apply (M : ℕ) (i j : Fin M) :
    centeringMatrix M i j = (if i = j then 1 else 0) - (M : ℝ)⁻¹ := by
  classical
  simp [centeringMatrix_def, Matrix.one_apply]

/-- `centeringMatrix M` is symmetric for every `M`. -/
theorem centeringMatrix_transpose (M : ℕ) :
    (centeringMatrix M).transpose = centeringMatrix M := by
  ext i j
  simp [eq_comm]

/-- For `M > 0`, `centeringMatrix M` is idempotent (`P^2 = P`). -/
theorem centeringMatrix_mul_self {M : ℕ} (hM : 0 < M) :
    centeringMatrix M * centeringMatrix M = centeringMatrix M := by
  classical
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  ext i j
  simp only [Matrix.mul_apply, centeringMatrix_apply]
  have hexp :
      ∑ k : Fin M, ((if i = k then (1 : ℝ) else 0) - (M : ℝ)⁻¹) *
        ((if k = j then (1 : ℝ) else 0) - (M : ℝ)⁻¹) =
      (∑ k : Fin M, (if i = k then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0)) -
        (M : ℝ)⁻¹ * (∑ k : Fin M, (if i = k then (1 : ℝ) else 0)) -
        (M : ℝ)⁻¹ * (∑ k : Fin M, (if k = j then (1 : ℝ) else 0)) +
        ∑ _k : Fin M, (M : ℝ)⁻¹ * (M : ℝ)⁻¹ := by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    ring_nf
  have h1 :
      (∑ k : Fin M, (if i = k then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0)) =
        if i = j then 1 else 0 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [Ne.symm hki]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have h2 : (∑ k : Fin M, (if i = k then (1 : ℝ) else 0)) = 1 := by
    simp
  have h3 : (∑ k : Fin M, (if k = j then (1 : ℝ) else 0)) = 1 := by
    simp
  rw [hexp, h1, h2, h3]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hM0]
  ring_nf

/-- For `M > 0`, `centeringMatrix M` is positive semidefinite. -/
theorem centeringMatrix_posSemidef {M : ℕ} (hM : 0 < M) :
    (centeringMatrix M).PosSemidef := by
  have hsq : centeringMatrix M = (centeringMatrix M).conjTranspose * centeringMatrix M := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, centeringMatrix_transpose,
      centeringMatrix_mul_self hM]
  rw [hsq]
  exact Matrix.posSemidef_conjTranspose_mul_self (centeringMatrix M)

/-- For `M > 0`, `centeringMatrix M` annihilates the all-ones vector. -/
theorem centeringMatrix_mulVec_one {M : ℕ} (hM : 0 < M) :
    (centeringMatrix M).mulVec (fun _ ↦ 1) = 0 := by
  classical
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  ext i
  simp only [Matrix.mulVec, dotProduct, centeringMatrix_apply, mul_one, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Pi.zero_apply]
  field_simp [hM0]
  ring

/-- For `M ≥ 2`, `centeringMatrix M` is nonzero. -/
theorem centeringMatrix_ne_zero {M : ℕ} (hM : 2 ≤ M) :
    centeringMatrix M ≠ 0 := by
  intro h0
  have hposM : 0 < M := by omega
  have hgt1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  let i₀ : Fin M := ⟨0, hposM⟩
  have hentry := congr_fun (congr_fun h0 i₀) i₀
  simp only [centeringMatrix_apply, ↓reduceIte, Matrix.zero_apply] at hentry
  have hinv : (M : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt1
  linarith

/-- Orthogonal residual `R = P y = y - (1^T y / M) 1` discarded by the sum-only statistic. -/
noncomputable def residualStat {M : ℕ} (y : EuclideanSpace ℝ (Fin M)) :
    EuclideanSpace ℝ (Fin M) :=
  (centeringMatrix M).toEuclideanLin y

theorem residualStat_def {M : ℕ} :
    residualStat (M := M) = fun y ↦ (centeringMatrix M).toEuclideanLin y := by
  rfl

@[simp, grind =]
theorem residualStat_apply {M : ℕ} (y : EuclideanSpace ℝ (Fin M)) (i : Fin M) :
    residualStat y i = y i - (M : ℝ)⁻¹ * sumStat y := by
  classical
  change (centeringMatrix M).mulVec y.ofLp i = y.ofLp i - (M : ℝ)⁻¹ * ∑ m, y.ofLp m
  simp only [Matrix.mulVec, dotProduct, centeringMatrix_apply, sub_mul,
    Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.mul_sum]

theorem residualStat_add {M : ℕ} (x y : EuclideanSpace ℝ (Fin M)) :
    residualStat (x + y) = residualStat x + residualStat y := by
  simp [residualStat_def]

theorem residualStat_smul {M : ℕ} (c : ℝ) (y : EuclideanSpace ℝ (Fin M)) :
    residualStat (c • y) = c • residualStat y := by
  simp [residualStat_def]

/-- For `M > 0`, `residualStat` annihilates every scalar multiple of `onesVec M`. -/
theorem residualStat_smul_onesVec {M : ℕ} (hM : 0 < M) (c : ℝ) :
    residualStat (c • onesVec M) = 0 := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  ext i
  simp only [residualStat_apply, PiLp.smul_apply, onesVec_apply, smul_eq_mul, mul_one,
    sumStat_smul, sumStat_onesVec, PiLp.zero_apply]
  field_simp [hM0]
  ring

/-- For `M > 0`, `residualStat` is idempotent (`R(R(y)) = R(y)`). -/
theorem residualStat_idempotent {M : ℕ} (hM : 0 < M) (y : EuclideanSpace ℝ (Fin M)) :
    residualStat (residualStat y) = residualStat y := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  ext i
  simp only [residualStat_apply, sumStat_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hM0]
  ring

@[fun_prop]
theorem measurable_residualStat {M : ℕ} :
    Measurable (residualStat (M := M)) := by
  unfold residualStat
  fun_prop

/-- For `M > 0`, `residualStat` coincides with orthogonal projection `Submodule.starProjection`
onto the orthogonal complement `(ℝ ∙ onesVec M)ᗮ`. -/
theorem residualStat_eq_starProjection_orthogonal {M : ℕ} (hM : 0 < M)
    (y : EuclideanSpace ℝ (Fin M)) :
    residualStat y = (ℝ ∙ onesVec M)ᗮ.starProjection y := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hproj_span :
      (ℝ ∙ onesVec M).starProjection y = ((M : ℝ)⁻¹ * sumStat y) • onesVec M := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (K := ℝ ∙ onesVec M) ?_ ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · intro v hv
      rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
      rw [inner_sub_left, inner_smul_left, inner_smul_right, inner_smul_right,
        real_inner_comm (onesVec M) y, ← sumStat_eq_inner_onesVec, inner_onesVec_self]
      simp only [conj_trivial]
      field_simp [hM0]
      ring
  rw [Submodule.starProjection_orthogonal_val, hproj_span]
  ext i
  simp [residualStat_apply]

/-! ### 2. Load-level observation kernel, generative space, and scalar load channel (`eq:scalar`) -/

/-- Load-level observation Markov kernel `q ↦ Law(Y | K = q)` on `EuclideanSpace ℝ (Fin M)`. -/
noncomputable def loadObservationKernel (Kmax M : ℕ) (a σ : ℝ)
    (p : StdSimplex ℝ≥0 (Fin M)) :
    Kernel (Fin (Kmax + 1)) (EuclideanSpace ℝ (Fin M)) :=
  Kernel.ofFunOfCountable fun q ↦
    (uraObservationKernel Kmax M a σ) ∘ₘ
      ((multinomialMeasure (q : ℕ) p).map (fun n ↦ (q, n)))

theorem loadObservationKernel_apply (Kmax M : ℕ) (a σ : ℝ)
    (p : StdSimplex ℝ≥0 (Fin M)) (q : Fin (Kmax + 1)) :
    loadObservationKernel Kmax M a σ p q =
      (uraObservationKernel Kmax M a σ) ∘ₘ
        ((multinomialMeasure (q : ℕ) p).map (fun n ↦ (q, n))) := by
  rfl

instance isMarkovKernel_loadObservationKernel (Kmax M : ℕ) (a σ : ℝ)
    (p : StdSimplex ℝ≥0 (Fin M)) :
    IsMarkovKernel (loadObservationKernel Kmax M a σ p) := by
  refine ⟨fun q ↦ ?_⟩
  rw [loadObservationKernel_apply]
  have : IsProbabilityMeasure (multinomialMeasure (q : ℕ) p) :=
    isProbabilityMeasure_multinomialMeasure (q : ℕ) p
  have : IsProbabilityMeasure ((multinomialMeasure (q : ℕ) p).map (fun n ↦ (q, n))) :=
    ⟨by
      rw [Measure.map_apply (Measurable.of_discrete (f := fun n ↦ (q, n))) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
  infer_instance

/-- Direct multinomial mixture representation of `loadObservationKernel Kmax M a σ p q`. -/
theorem loadObservationKernel_eq_bind_multinomial (Kmax M : ℕ) (a σ : ℝ)
    (p : StdSimplex ℝ≥0 (Fin M)) (q : Fin (Kmax + 1)) :
    loadObservationKernel Kmax M a σ p q =
      (multinomialMeasure (q : ℕ) p).bind fun n ↦
        multivariateGaussian (a • multinomialToEuclidean n)
          ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)) := by
  rw [loadObservationKernel_apply,
    Measure.bind_map (Measurable.of_discrete (f := fun n ↦ (q, n))).aemeasurable
      (uraObservationKernel Kmax M a σ).aemeasurable]
  simp only [uraObservationKernel_apply]

/-- Integrating `loadObservationKernel` against `categoricalMeasure π` reproduces the marginal
observation law `(uraObservationKernel Kmax M a σ) ∘ₘ (loadCountPrior π p)`. -/
theorem comp_loadObservationKernel_categoricalMeasure {Kmax M : ℕ}
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M)) (a σ : ℝ) :
    (loadObservationKernel Kmax M a σ p) ∘ₘ (categoricalMeasure π) =
      (uraObservationKernel Kmax M a σ) ∘ₘ (loadCountPrior π p) := by
  rw [loadCountPrior_eq_bind_categoricalMeasure,
    Measure.bind_bind (Measurable.of_discrete (f := fun q : Fin (Kmax + 1) ↦
      (multinomialMeasure (q : ℕ) p).map (fun n ↦ (q, n)))).aemeasurable
      (uraObservationKernel Kmax M a σ).aemeasurable]
  rfl

/-- Coupled generative probability measure `loadCountPrior π p × N(0, σ² I_M)` on
`((K, N), Z)`, realizing `Y = a N + Z` with explicit additive Gaussian noise `Z`. -/
noncomputable def uraModelGenMeasure {Kmax M : ℕ}
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M)) (σ : ℝ) :
    Measure ((Fin (Kmax + 1) × (Fin M → ℕ)) × EuclideanSpace ℝ (Fin M)) :=
  (loadCountPrior π p).prod
    (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)))

instance isProbabilityMeasure_uraModelGenMeasure {Kmax M : ℕ}
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M)) (σ : ℝ) :
    IsProbabilityMeasure (uraModelGenMeasure π p σ) := by
  rw [uraModelGenMeasure]
  infer_instance

/-- Active user load `K` on the generative space `((K, N), Z)`. -/
def genLoad {Kmax M : ℕ}
    (ω : (Fin (Kmax + 1) × (Fin M → ℕ)) × EuclideanSpace ℝ (Fin M)) :
    Fin (Kmax + 1) :=
  ω.1.1

/-- Message-count vector `N` on the generative space `((K, N), Z)`. -/
def genCounts {Kmax M : ℕ}
    (ω : (Fin (Kmax + 1) × (Fin M → ℕ)) × EuclideanSpace ℝ (Fin M)) :
    Fin M → ℕ :=
  ω.1.2

/-- Additive white Gaussian noise `Z ~ N(0, σ² I_M)` on the generative space `((K, N), Z)`. -/
def genNoise {Kmax M : ℕ}
    (ω : (Fin (Kmax + 1) × (Fin M → ℕ)) × EuclideanSpace ℝ (Fin M)) :
    EuclideanSpace ℝ (Fin M) :=
  ω.2

/-- Received signal `Y = a N + Z` on the generative space `((K, N), Z)`. -/
noncomputable def genSignal {Kmax M : ℕ} (a : ℝ)
    (ω : (Fin (Kmax + 1) × (Fin M → ℕ)) × EuclideanSpace ℝ (Fin M)) :
    EuclideanSpace ℝ (Fin M) :=
  a • multinomialToEuclidean (genCounts ω) + genNoise ω

@[fun_prop]
theorem measurable_genLoad {Kmax M : ℕ} :
    Measurable (genLoad (Kmax := Kmax) (M := M)) := by
  unfold genLoad
  fun_prop

@[fun_prop]
theorem measurable_genCounts {Kmax M : ℕ} :
    Measurable (genCounts (Kmax := Kmax) (M := M)) := by
  unfold genCounts
  fun_prop

@[fun_prop]
theorem measurable_genNoise {Kmax M : ℕ} :
    Measurable (genNoise (Kmax := Kmax) (M := M)) := by
  unfold genNoise
  fun_prop

@[fun_prop]
theorem measurable_genSignal {Kmax M : ℕ} (a : ℝ) :
    Measurable (genSignal (Kmax := Kmax) (M := M) a) := by
  unfold genSignal
  exact (measurable_multinomialToEuclidean.comp measurable_genCounts).const_smul a |>.add
    measurable_genNoise

private lemma posSemidef_sq_smul_one (M : ℕ) (σ : ℝ) :
    ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)).PosSemidef :=
  Matrix.PosSemidef.smul Matrix.PosSemidef.one (sq_nonneg σ)

private lemma measurable_embedLoad {Kmax M : ℕ} (q : Fin (Kmax + 1)) :
    Measurable (fun nz : (Fin M → ℕ) × EuclideanSpace ℝ (Fin M) ↦ ((q, nz.1), nz.2)) :=
  (measurable_const.prodMk measurable_fst).prodMk measurable_snd

/-- The triple `(K, N, Y)` induced by `uraModelGenMeasure π p σ` has the exact same joint law as
`uraJointMeasure π p a σ`. -/
theorem map_genSignal_uraModelGenMeasure_eq_uraJointMeasure {Kmax M : ℕ}
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M)) (a σ : ℝ) :
    (uraModelGenMeasure π p σ).map (fun ω ↦ ((genLoad ω, genCounts ω), genSignal a ω)) =
      uraJointMeasure π p a σ := by
  let ν := multivariateGaussian (0 : EuclideanSpace ℝ (Fin M))
    ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ))
  have hmeas : Measurable
      (fun ω : (Fin (Kmax + 1) × (Fin M → ℕ)) × EuclideanSpace ℝ (Fin M) ↦
        ((genLoad ω, genCounts ω), genSignal a ω)) :=
    (measurable_genLoad.prodMk measurable_genCounts).prodMk (measurable_genSignal a)
  ext A hA
  rw [Measure.map_apply hmeas hA, uraModelGenMeasure, Measure.prod_apply (hmeas hA),
    uraJointMeasure_def, Measure.compProd_apply hA]
  refine lintegral_congr fun qn ↦ ?_
  have hshift :
      uraObservationKernel Kmax M a σ qn =
        ν.map (fun z ↦ a • multinomialToEuclidean qn.2 + z) := by
    rw [uraObservationKernel_apply]
    have h := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin M))
      (posSemidef_sq_smul_one M σ) (a • multinomialToEuclidean qn.2) 1
    simpa [ν] using h.symm
  have hsec_meas :
      Measurable (fun z : EuclideanSpace ℝ (Fin M) ↦ (qn, z)) :=
    measurable_const.prodMk measurable_id
  have hmap_qn := Measure.map_apply (μ := ν)
    (by fun_prop : Measurable (fun z ↦ a • multinomialToEuclidean qn.2 + z))
    (hA.preimage hsec_meas)
  rw [hshift, hmap_qn]
  rfl

/-- Product representation of `loadObservationKernel Kmax M a σ p q` as the pushforward of
`(multinomialMeasure q p).prod (N(0, σ² I_M))` under `(n, z) ↦ a n + z`. -/
theorem loadObservationKernel_eq_map_prod_multinomial_gaussian (Kmax M : ℕ) (a σ : ℝ)
    (p : StdSimplex ℝ≥0 (Fin M)) (q : Fin (Kmax + 1)) :
    loadObservationKernel Kmax M a σ p q =
      ((multinomialMeasure (q : ℕ) p).prod
        (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)))).map
          (fun nz ↦ a • multinomialToEuclidean nz.1 + nz.2) := by
  have : IsProbabilityMeasure (multinomialMeasure (q : ℕ) p) :=
    isProbabilityMeasure_multinomialMeasure (q : ℕ) p
  let ν := multivariateGaussian (0 : EuclideanSpace ℝ (Fin M))
    ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ))
  have hf : Measurable
      (fun nz : (Fin M → ℕ) × EuclideanSpace ℝ (Fin M) ↦
        a • multinomialToEuclidean nz.1 + nz.2) :=
    (measurable_multinomialToEuclidean.comp measurable_fst).const_smul a |>.add measurable_snd
  ext A hA
  rw [Measure.map_apply hf hA, Measure.prod_apply (hf hA),
    loadObservationKernel_eq_bind_multinomial,
    Measure.bind_apply hA (Measurable.of_discrete (f := fun n : Fin M → ℕ ↦
      multivariateGaussian (a • multinomialToEuclidean n)
        ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)))).aemeasurable]
  refine lintegral_congr fun n ↦ ?_
  have hshift :
      multivariateGaussian (a • multinomialToEuclidean n)
          ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)) =
        ν.map (fun z ↦ a • multinomialToEuclidean n + z) := by
    have h := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin M))
      (posSemidef_sq_smul_one M σ) (a • multinomialToEuclidean n) 1
    simpa [ν] using h.symm
  have hmap_n := Measure.map_apply (μ := ν)
    (by fun_prop : Measurable (fun z ↦ a • multinomialToEuclidean n + z)) hA
  rw [hshift, hmap_n]
  rfl

/-- Mixture decomposition of `uraModelGenMeasure π p σ` over `q : Fin (Kmax + 1)`. -/
theorem uraModelGenMeasure_eq_sum {Kmax M : ℕ}
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M)) (σ : ℝ) :
    uraModelGenMeasure π p σ =
      ∑ q : Fin (Kmax + 1),
        (π.weights q : ℝ≥0∞) •
          ((multinomialMeasure (q : ℕ) p).prod
            (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)))).map
              (fun nz ↦ ((q, nz.1), nz.2)) := by
  let ν := multivariateGaussian (0 : EuclideanSpace ℝ (Fin M))
    ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ))
  ext A hA
  rw [uraModelGenMeasure, Measure.prod_apply hA, loadCountPrior_def, _root_.sum_apply]
  have hsum :
      (∫⁻ qn, ν (Prod.mk qn ⁻¹' A) ∂
        ∑ q : Fin (Kmax + 1), (π.weights q : ℝ≥0∞) • (multinomialMeasure (q : ℕ) p).map (q, ·)) =
      ∑ q : Fin (Kmax + 1), (π.weights q : ℝ≥0∞) *
        ∫⁻ n, ν (Prod.mk (q, n) ⁻¹' A) ∂(multinomialMeasure (q : ℕ) p) := by
    have hmeas_sec : Measurable (fun qn : Fin (Kmax + 1) × (Fin M → ℕ) ↦ ν (Prod.mk qn ⁻¹' A)) :=
      measurable_measure_prodMk_left hA
    induction (Finset.univ : Finset (Fin (Kmax + 1))) using Finset.induction_on with
    | empty => simp
    | @insert q s hq ih =>
      rw [Finset.sum_insert hq, Finset.sum_insert hq, MeasureTheory.lintegral_add_measure, ih,
        lintegral_smul_measure,
        lintegral_map hmeas_sec (Measurable.of_discrete (f := fun n : Fin M → ℕ ↦ (q, n)))]
      rfl
  rw [hsum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  let μq := (multinomialMeasure (q : ℕ) p).prod ν
  rw [smul_apply, smul_eq_mul, Measure.map_apply (μ := μq) (measurable_embedLoad q) hA,
    Measure.prod_apply ((measurable_embedLoad q) hA)]
  rfl

/-- Fiber measure identity `(uraModelGenMeasure π p σ) (K ⁻¹' {q} ∩ Y ⁻¹' E) =
π_q P(Y ∈ E | K = q)`. -/
theorem uraModelGenMeasure_inter_genLoad_genSignal {Kmax M : ℕ}
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M)) (a σ : ℝ)
    (q : Fin (Kmax + 1)) {E : Set (EuclideanSpace ℝ (Fin M))} (hE : MeasurableSet E) :
    uraModelGenMeasure π p σ (genLoad ⁻¹' {q} ∩ (genSignal a) ⁻¹' E) =
      (π.weights q : ℝ≥0∞) * loadObservationKernel Kmax M a σ p q E := by
  have hset : MeasurableSet (genLoad ⁻¹' {q} ∩ (genSignal a) ⁻¹' E) :=
    (measurable_genLoad (MeasurableSet.singleton q)).inter ((measurable_genSignal a) hE)
  rw [uraModelGenMeasure_eq_sum, _root_.sum_apply, Finset.sum_eq_single q]
  · let μq := (multinomialMeasure (q : ℕ) p).prod
      (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)))
    let gq : (Fin M → ℕ) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M) :=
      fun nz ↦ a • multinomialToEuclidean nz.1 + nz.2
    have hgq : Measurable gq :=
      (measurable_multinomialToEuclidean.comp measurable_fst).const_smul a |>.add measurable_snd
    have hmap_lhs := Measure.map_apply (μ := μq) (measurable_embedLoad q) hset
    have hmap_rhs := Measure.map_apply (μ := μq) hgq hE
    rw [smul_apply, smul_eq_mul, hmap_lhs,
      loadObservationKernel_eq_map_prod_multinomial_gaussian Kmax M a σ p q]
    change (π.weights q : ℝ≥0∞) * μq ((fun nz ↦ ((q, nz.1), nz.2)) ⁻¹'
        (genLoad ⁻¹' {q} ∩ (genSignal a) ⁻¹' E)) =
      (π.weights q : ℝ≥0∞) * (μq.map gq) E
    rw [hmap_rhs]
    congr 2
    ext nz
    simp [gq, genLoad, genSignal, genCounts, genNoise]
  · intro r _ hrq
    let μr := (multinomialMeasure (r : ℕ) p).prod
      (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)))
    rw [smul_apply, smul_eq_mul, Measure.map_apply (μ := μr) (measurable_embedLoad r) hset]
    have hemp :
        (fun nz : (Fin M → ℕ) × EuclideanSpace ℝ (Fin M) ↦ ((r, nz.1), nz.2)) ⁻¹'
          (genLoad ⁻¹' {q} ∩ (genSignal a) ⁻¹' E) = ∅ := by
      ext nz
      simp [genLoad, hrq]
    rw [hemp, measure_empty, mul_zero]
  · intro hq_mem
    exact absurd (Finset.mem_univ q) hq_mem

/-- Pointwise scalar identity `T = a K + W` (`eq:scalar`) whenever `totalLoad N = K`. -/
theorem sumStat_genSignal_eq_of_totalLoad_eq {Kmax M : ℕ} (a : ℝ)
    (ω : (Fin (Kmax + 1) × (Fin M → ℕ)) × EuclideanSpace ℝ (Fin M))
    (hq : totalLoad (genCounts ω) = (genLoad ω : ℕ)) :
    sumStat (genSignal a ω) = a * (genLoad ω : ℝ) + sumStat (genNoise ω) := by
  rw [genSignal, sumStat_add, sumStat_smul, sumStat_multinomialToEuclidean, hq]

/-- Almost-sure scalar channel equation `T = a K + W` (`eq:scalar`) under `uraModelGenMeasure`. -/
theorem ae_sumStat_genSignal_eq {Kmax M : ℕ}
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M)) (a σ : ℝ) :
    ∀ᵐ ω ∂(uraModelGenMeasure π p σ),
      sumStat (genSignal a ω) = a * (genLoad ω : ℝ) + sumStat (genNoise ω) := by
  rw [ae_iff]
  have hsub :
      {ω : (Fin (Kmax + 1) × (Fin M → ℕ)) × EuclideanSpace ℝ (Fin M) |
        ¬ sumStat (genSignal a ω) = a * (genLoad ω : ℝ) + sumStat (genNoise ω)} ⊆
      {ω | totalLoad (genCounts ω) ≠ (genLoad ω : ℕ)} := by
    intro ω hω hq
    exact hω (sumStat_genSignal_eq_of_totalLoad_eq a ω hq)
  have hmeas_bad :
      MeasurableSet
        {ω : (Fin (Kmax + 1) × (Fin M → ℕ)) × EuclideanSpace ℝ (Fin M) |
          totalLoad (genCounts ω) ≠ (genLoad ω : ℕ)} := by
    have h1 : Measurable
        (fun ω : (Fin (Kmax + 1) × (Fin M → ℕ)) × EuclideanSpace ℝ (Fin M) ↦
          totalLoad (genCounts ω)) :=
      Measurable.of_discrete.comp measurable_genCounts
    have h2 : Measurable
        (fun ω : (Fin (Kmax + 1) × (Fin M → ℕ)) × EuclideanSpace ℝ (Fin M) ↦
          (genLoad ω : ℕ)) :=
      Measurable.of_discrete.comp measurable_genLoad
    exact (measurableSet_eq_fun h1 h2).compl
  refine measure_mono_null hsub ?_
  rw [uraModelGenMeasure_eq_sum, _root_.sum_apply]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  let μq := (multinomialMeasure (q : ℕ) p).prod
    (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)))
  rw [smul_apply, smul_eq_mul, Measure.map_apply (μ := μq) (measurable_embedLoad q) hmeas_bad]
  have hpre :
      (fun nz : (Fin M → ℕ) × EuclideanSpace ℝ (Fin M) ↦ ((q, nz.1), nz.2)) ⁻¹'
        {ω | totalLoad (genCounts ω) ≠ (genLoad ω : ℕ)} =
      {n : Fin M → ℕ | totalLoad n ≠ (q : ℕ)} ×ˢ Set.univ := by
    ext nz
    simp [genCounts, genLoad]
  rw [hpre, Measure.prod_prod]
  have hmult0 : multinomialMeasure (q : ℕ) p {n : Fin M → ℕ | totalLoad n ≠ (q : ℕ)} = 0 := by
    have h1 := multinomialMeasure_sum_eq (q : ℕ) p
    have : IsProbabilityMeasure (multinomialMeasure (q : ℕ) p) :=
      isProbabilityMeasure_multinomialMeasure (q : ℕ) p
    have hc :
        ({k : Fin M → ℕ | ∑ i, k i = (q : ℕ)})ᶜ = {n : Fin M → ℕ | totalLoad n ≠ (q : ℕ)} := by
      ext n
      simp [totalLoad_apply]
    rw [← hc, prob_compl_eq_zero_iff MeasurableSet.of_discrete]
    exact h1
  simp only [hmult0, measure_univ, mul_one, mul_zero]

/-- Summing the coordinates of an isotropic multivariate Gaussian `N(m, σ² I_M)` gives the 1D
Gaussian `N(1^T m, M σ²)`. -/
theorem map_sumStat_multivariateGaussian_iso (M : ℕ) (m : EuclideanSpace ℝ (Fin M)) (σ : ℝ) :
    (multivariateGaussian m ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ))).map sumStat =
      gaussianReal (sumStat m) ⟨M * σ ^ 2, by positivity⟩ := by
  let L : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ := innerSL ℝ (onesVec M)
  let μ := multivariateGaussian m ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ))
  have hL_eq : (⇑L) = sumStat := by
    ext y
    exact (sumStat_eq_inner_onesVec y).symm
  have hint : ∫ x, L x ∂μ = sumStat m := by
    rw [L.integral_comp_id_comm IsGaussian.integrable_id, integral_id_multivariateGaussian, hL_eq]
  have hvar : Var[L; μ] = (M : ℝ) * σ ^ 2 := by
    rw [← covariance_self L.measurable.aemeasurable]
    change cov[fun u ↦ ⟪onesVec M, u⟫, fun u ↦ ⟪onesVec M, u⟫; μ] = (M : ℝ) * σ ^ 2
    rw [← covarianceBilin_apply_eq_cov (IsGaussian.memLp_two_id (μ := μ)) (onesVec M) (onesVec M),
      covarianceBilin_multivariateGaussian (posSemidef_sq_smul_one M σ)]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply,
      onesVec_apply, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring_nf
  have hnn : 0 ≤ (M : ℝ) * σ ^ 2 := by positivity
  have hmap : μ.map sumStat = gaussianReal (sumStat m) ⟨(M : ℝ) * σ ^ 2, hnn⟩ := by
    have hL : μ.map L = gaussianReal (L m) ((M : ℝ) * σ ^ 2).toNNReal := by
      have hLm : ∫ x, L x ∂μ = L m := hint.trans (by rw [hL_eq])
      rw [IsGaussian.map_eq_gaussianReal L, hLm, hvar]
    rw [← hL_eq, hL, hL_eq]
    congr 1
    ext
    simp [hnn]
    rfl
  exact hmap

/-- Noise sum `W = sumStat (genNoise ω)` has distribution `N(0, M σ²)` under
`uraModelGenMeasure`. -/
theorem map_sumStat_genNoise_uraModelGenMeasure {Kmax M : ℕ}
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M)) (σ : ℝ) :
    (uraModelGenMeasure π p σ).map (sumStat ∘ genNoise) =
      gaussianReal 0 ⟨M * σ ^ 2, by positivity⟩ := by
  change ((loadCountPrior π p).prod
    (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)))).map
      (sumStat ∘ Prod.snd) = _
  rw [← Measure.map_map measurable_sumStat measurable_snd, Measure.map_snd_prod,
    measure_univ, one_smul, map_sumStat_multivariateGaussian_iso, sumStat_apply]
  simp

/-- **Scalar Load Channel (`eq:scalar`)**: conditioned on `K = q`, the sum-only statistic `T`
follows `N(a q, M σ²)`. -/
theorem map_sumStat_loadObservationKernel (Kmax M : ℕ) (a σ : ℝ)
    (p : StdSimplex ℝ≥0 (Fin M)) (q : Fin (Kmax + 1)) :
    (loadObservationKernel Kmax M a σ p q).map sumStat =
      gaussianReal (a * (q : ℝ)) ⟨M * σ ^ 2, by positivity⟩ := by
  have : IsProbabilityMeasure (multinomialMeasure (q : ℕ) p) :=
    isProbabilityMeasure_multinomialMeasure (q : ℕ) p
  rw [loadObservationKernel_eq_bind_multinomial,
    Measure.map_bind (Measurable.of_discrete (f := fun n : Fin M → ℕ ↦
      multivariateGaussian (a • multinomialToEuclidean n)
        ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)))).aemeasurable
      measurable_sumStat.aemeasurable]
  have hcongr :
      (fun n : Fin M → ℕ ↦
        (multivariateGaussian (a • multinomialToEuclidean n)
          ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ))).map sumStat) =ᵐ[multinomialMeasure (q : ℕ) p]
      fun _ ↦ gaussianReal (a * (q : ℝ)) ⟨M * σ ^ 2, by positivity⟩ := by
    have hae : ∀ᵐ n ∂(multinomialMeasure (q : ℕ) p), ∑ i, n i = (q : ℕ) := by
      rw [ae_iff]
      have hcompl : {a : Fin M → ℕ | ¬∑ i, a i = ↑q} = {a | ∑ i, a i = ↑q}ᶜ := rfl
      rw [hcompl, prob_compl_eq_zero_iff MeasurableSet.of_discrete]
      exact multinomialMeasure_sum_eq (q : ℕ) p
    filter_upwards [hae] with n hn
    rw [map_sumStat_multivariateGaussian_iso, sumStat_smul, sumStat_multinomialToEuclidean,
      totalLoad_apply, hn]
  rw [Measure.bind_congr_right hcongr, Measure.bind_const, measure_univ, one_smul]

/-! ### 3. Noise independence `W ⟂ P Z` and conditional independence `T ⟂ R | K` -/

/-- For `M > 0`, the noise sum `W = sumStat Z` and residual projection `R_Z = residualStat Z` are
independent under `Z ~ N(0, σ² I_M)`. -/
theorem indepFun_sumStat_residualStat_multivariateGaussian {M : ℕ} (hM : 0 < M) (σ : ℝ) :
    IndepFun sumStat residualStat
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin M))
        ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ))) := by
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin M))
    ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ))
  let L₁ : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ := innerSL ℝ (onesVec M)
  let L₂ : EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M) :=
    (centeringMatrix M).toEuclideanLin.toContinuousLinearMap
  have hgauss : HasGaussianLaw (fun z ↦ (sumStat z, residualStat z)) μ := by
    have heq : (fun z ↦ (sumStat z, residualStat z)) = (L₁.prod L₂) ∘ id := by
      ext z
      · exact sumStat_eq_inner_onesVec z
      · simp [L₂, residualStat_def]
    rw [heq]
    exact (IsGaussian.hasGaussianLaw_id (μ := μ)).map (L₁.prod L₂)
  refine hgauss.indepFun_of_covariance_inner fun x v ↦ ?_
  let M₁ : Matrix Unit (Fin M) ℝ := Matrix.of (fun _ _ ↦ 1)
  let xVec : EuclideanSpace ℝ Unit := WithLp.toLp 2 (fun _ ↦ x)
  have h1 : (fun z : EuclideanSpace ℝ (Fin M) ↦ ⟪x, sumStat z⟫) =
      fun z ↦ ⟪xVec, M₁.toEuclideanLin z⟫ := by
    ext z
    simp [xVec, M₁, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin,
      Matrix.toLin'_apply, Matrix.mulVec, dotProduct, sumStat_apply, mul_comm]
  have h2 : (fun z : EuclideanSpace ℝ (Fin M) ↦ ⟪v, residualStat z⟫) =
      fun z ↦ ⟪v, (centeringMatrix M).toEuclideanLin z⟫ := rfl
  rw [h1, h2, covariance_inner_matrix_multivariateGaussian _ (posSemidef_sq_smul_one M σ)]
  have hzero :
      M₁ * ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)) * (centeringMatrix M).transpose = 0 := by
    rw [centeringMatrix_transpose, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    have hM₁P : M₁ * centeringMatrix M = 0 := by
      ext u j
      have hcol := congr_fun (centeringMatrix_mulVec_one hM) j
      simp only [Matrix.mulVec, dotProduct, mul_one] at hcol
      simp only [M₁, Matrix.mul_apply, Matrix.of_apply, one_mul, Matrix.zero_apply]
      rw [← centeringMatrix_transpose] at hcol
      simpa using hcol
    rw [hM₁P, smul_zero]
  rw [hzero, Matrix.zero_mulVec, dotProduct_zero]

/-- At every fixed load `q`, the sum statistic `sumStat` and residual projection `residualStat`
are independent under `loadObservationKernel Kmax M a σ p q` (`M > 0`). -/
theorem indepFun_sumStat_residualStat_loadObservationKernel {Kmax M : ℕ} (hM : 0 < M)
    (a σ : ℝ) (p : StdSimplex ℝ≥0 (Fin M)) (q : Fin (Kmax + 1)) :
    IndepFun sumStat residualStat (loadObservationKernel Kmax M a σ p q) := by
  have : IsProbabilityMeasure (multinomialMeasure (q : ℕ) p) :=
    isProbabilityMeasure_multinomialMeasure (q : ℕ) p
  let μN := multinomialMeasure (q : ℕ) p
  let μZ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin M))
    ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ))
  let ν := μN.prod μZ
  let yMap : (Fin M → ℕ) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M) :=
    fun nz ↦ a • multinomialToEuclidean nz.1 + nz.2
  have hyMap : Measurable yMap :=
    (measurable_multinomialToEuclidean.comp measurable_fst).const_smul a |>.add measurable_snd
  have hindep_Z := indepFun_sumStat_residualStat_multivariateGaussian hM σ
  have hprod_Z :
      μZ.map (fun z ↦ (sumStat z, residualStat z)) = (μZ.map sumStat).prod (μZ.map residualStat) :=
    (indepFun_iff_map_prod_eq_prod_map_map measurable_sumStat.aemeasurable
      measurable_residualStat.aemeasurable).mp hindep_Z
  have hprod_NZ :
      ν.map (fun nz ↦ (sumStat nz.2, (nz.1, residualStat nz.2))) =
        (ν.map (fun nz ↦ sumStat nz.2)).prod (ν.map (fun nz ↦ (nz.1, residualStat nz.2))) := by
    have h1 :
        ν.map (fun nz ↦ (sumStat nz.2, (nz.1, residualStat nz.2))) =
          (μZ.map sumStat).prod (μN.prod (μZ.map residualStat)) := by
      ext A hA
      have hm1 : Measurable
          (fun nz : (Fin M → ℕ) × EuclideanSpace ℝ (Fin M) ↦
            (sumStat nz.2, (nz.1, residualStat nz.2))) :=
        (measurable_sumStat.comp measurable_snd).prodMk
          (measurable_fst.prodMk (measurable_residualStat.comp measurable_snd))
      rw [Measure.map_apply hm1 hA, Measure.prod_apply (hm1 hA), Measure.prod_apply hA,
        lintegral_map (measurable_measure_prodMk_left hA) measurable_sumStat]
      have hsec : ∀ t : ℝ,
          (μN.prod (μZ.map residualStat)) (Prod.mk t ⁻¹' A) =
            ∫⁻ n, (μZ.map residualStat) (Prod.mk n ⁻¹' (Prod.mk t ⁻¹' A)) ∂μN := by
        intro t
        have hmt : Measurable (fun p : (Fin M → ℕ) × EuclideanSpace ℝ (Fin M) ↦ (t, p)) :=
          measurable_const.prodMk measurable_id
        rw [Measure.prod_apply (hA.preimage hmt)]
      simp_rw [hsec]
      have hinner :
          (fun n : Fin M → ℕ ↦
            μZ (Prod.mk n ⁻¹' ((fun nz ↦ (sumStat nz.2, (nz.1, residualStat nz.2))) ⁻¹' A))) =
          fun n : Fin M → ℕ ↦
            ∫⁻ t, (μZ.map residualStat) (Prod.mk n ⁻¹' (Prod.mk t ⁻¹' A)) ∂(μZ.map sumStat) := by
        ext n
        have hsec_n : MeasurableSet {tr : ℝ × EuclideanSpace ℝ (Fin M) | (tr.1, (n, tr.2)) ∈ A} :=
          hA.preimage (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
        have hpre_n :
            Prod.mk n ⁻¹' ((fun nz : (Fin M → ℕ) × EuclideanSpace ℝ (Fin M) ↦
              (sumStat nz.2, (nz.1, residualStat nz.2))) ⁻¹' A) =
            (fun z ↦ (sumStat z, residualStat z)) ⁻¹'
              {tr : ℝ × EuclideanSpace ℝ (Fin M) | (tr.1, (n, tr.2)) ∈ A} := rfl
        rw [hpre_n, ← Measure.map_apply (measurable_sumStat.prodMk measurable_residualStat) hsec_n,
          hprod_Z, Measure.prod_apply hsec_n]
        rfl
      simp_rw [hinner]
      have hmeas_nt :
          Measurable (fun nt : (Fin M → ℕ) × ℝ ↦
            (μZ.map residualStat) (Prod.mk nt.1 ⁻¹' (Prod.mk nt.2 ⁻¹' A))) := by
        have hA' : MeasurableSet
            {ntr : ((Fin M → ℕ) × ℝ) × EuclideanSpace ℝ (Fin M) |
              (ntr.1.2, (ntr.1.1, ntr.2)) ∈ A} :=
          hA.preimage ((measurable_snd.comp measurable_fst).prodMk
            ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
        exact measurable_measure_prodMk_left hA'
      have hswap := lintegral_lintegral_swap (μ := μN) (ν := μZ.map sumStat)
        (f := fun n t ↦ (μZ.map residualStat) (Prod.mk n ⁻¹' (Prod.mk t ⁻¹' A)))
        hmeas_nt.aemeasurable
      have hmeas_t :
          Measurable (fun t : ℝ ↦
            ∫⁻ n, (μZ.map residualStat) (Prod.mk n ⁻¹' (Prod.mk t ⁻¹' A)) ∂μN) :=
        (hmeas_nt.comp (measurable_snd.prodMk measurable_fst)).lintegral_prod_right'
      rw [hswap, lintegral_map hmeas_t measurable_sumStat]
    have h2 : ν.map (fun nz ↦ sumStat nz.2) = μZ.map sumStat := by
      change ν.map (sumStat ∘ Prod.snd) = μZ.map sumStat
      rw [← Measure.map_map measurable_sumStat measurable_snd, Measure.map_snd_prod,
        measure_univ, one_smul]
    have h3 : ν.map (fun nz ↦ (nz.1, residualStat nz.2)) = μN.prod (μZ.map residualStat) := by
      ext A hA
      have hm3 : Measurable (fun nz : (Fin M → ℕ) × EuclideanSpace ℝ (Fin M) ↦
          (nz.1, residualStat nz.2)) :=
        measurable_fst.prodMk (measurable_residualStat.comp measurable_snd)
      rw [Measure.map_apply hm3 hA, Measure.prod_apply (hm3 hA), Measure.prod_apply hA]
      refine lintegral_congr fun n ↦ ?_
      have hpre_eq :
          Prod.mk n ⁻¹' ((fun nz : (Fin M → ℕ) × EuclideanSpace ℝ (Fin M) ↦
            (nz.1, residualStat nz.2)) ⁻¹' A) =
          residualStat ⁻¹' (Prod.mk n ⁻¹' A) := rfl
      have hmn : Measurable (fun r : EuclideanSpace ℝ (Fin M) ↦ (n, r)) :=
        measurable_const.prodMk measurable_id
      have hmap_r := Measure.map_apply (μ := μZ) measurable_residualStat (hA.preimage hmn)
      rw [hpre_eq, hmap_r]
    rw [h1, h2, h3]
  have hindep_raw :
      IndepFun (fun nz : (Fin M → ℕ) × EuclideanSpace ℝ (Fin M) ↦ sumStat nz.2)
        (fun nz ↦ (nz.1, residualStat nz.2)) ν :=
    (indepFun_iff_map_prod_eq_prod_map_map (measurable_sumStat.comp measurable_snd).aemeasurable
      (measurable_fst.prodMk (measurable_residualStat.comp measurable_snd)).aemeasurable).mpr
      hprod_NZ
  have hindep_shifted :
      IndepFun (fun nz : (Fin M → ℕ) × EuclideanSpace ℝ (Fin M) ↦ a * (q : ℝ) + sumStat nz.2)
        (residualStat ∘ yMap) ν := by
    have hcomp := hindep_raw.comp
      (φ := fun t : ℝ ↦ a * (q : ℝ) + t)
      (ψ := fun p : (Fin M → ℕ) × EuclideanSpace ℝ (Fin M) ↦
        a • residualStat (multinomialToEuclidean p.1) + p.2)
      (measurable_const.add measurable_id)
      ((measurable_residualStat.comp (measurable_multinomialToEuclidean.comp
        measurable_fst)).const_smul a |>.add measurable_snd)
    have heq2 : residualStat ∘ yMap =
        (fun p : (Fin M → ℕ) × EuclideanSpace ℝ (Fin M) ↦
          a • residualStat (multinomialToEuclidean p.1) + p.2) ∘
          fun nz ↦ (nz.1, residualStat nz.2) := by
      funext nz
      exact (residualStat_add _ _).trans
        (by rw [residualStat_smul a (multinomialToEuclidean nz.1)]; rfl)
    rw [heq2]
    exact hcomp
  have hae_sum :
      (fun nz : (Fin M → ℕ) × EuclideanSpace ℝ (Fin M) ↦ a * (q : ℝ) + sumStat nz.2) =ᵐ[ν]
        sumStat ∘ yMap := by
    have haeN : ∀ᵐ n ∂μN, ∑ i, n i = (q : ℕ) := by
      rw [ae_iff]
      have hcompl : {a : Fin M → ℕ | ¬∑ i, a i = ↑q} = {a | ∑ i, a i = ↑q}ᶜ := rfl
      rw [hcompl, prob_compl_eq_zero_iff MeasurableSet.of_discrete]
      exact multinomialMeasure_sum_eq (q : ℕ) p
    have hae_fst : ∀ᵐ nz ∂ν, ∑ i, nz.1 i = (q : ℕ) :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst haeN
    filter_upwards [hae_fst] with nz hnz
    dsimp only [Function.comp_def, yMap]
    rw [sumStat_add, sumStat_smul, sumStat_multinomialToEuclidean, totalLoad_apply, hnz]
  have hindep_yMap : IndepFun (sumStat ∘ yMap) (residualStat ∘ yMap) ν :=
    hindep_shifted.congr hae_sum Filter.EventuallyEq.rfl
  rw [loadObservationKernel_eq_map_prod_multinomial_gaussian Kmax M a σ p q]
  exact (indepFun_iff_map_prod_eq_prod_map_map measurable_sumStat.aemeasurable
    measurable_residualStat.aemeasurable).mpr (by
      rw [Measure.map_map (measurable_sumStat.prodMk measurable_residualStat) hyMap,
        Measure.map_map measurable_sumStat hyMap, Measure.map_map measurable_residualStat hyMap]
      exact (indepFun_iff_map_prod_eq_prod_map_map
        (measurable_sumStat.comp hyMap).aemeasurable
        (measurable_residualStat.comp hyMap).aemeasurable).mp hindep_yMap)

/-- Conditional independence `X ⟂ Y | K` for a finite-valued conditioning variable
`K : Ω → Fin (Kmax + 1)` reduces to independence of `(X, Y)` on every positively weighted fiber
`K ⁻¹' {q}`. -/
private lemma condIndepFun_of_fin_fibers {Ω α β : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace α] [MeasurableSpace β] {Kmax : ℕ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {K : Ω → Fin (Kmax + 1)} (hK : Measurable K)
    {X : Ω → α} (hX : Measurable X) {Y : Ω → β} (hY : Measurable Y)
    (hfiber : ∀ q : Fin (Kmax + 1), 0 < μ (K ⁻¹' {q}) →
      ∀ (s : Set α) (t : Set β), MeasurableSet s → MeasurableSet t →
        μ (K ⁻¹' {q} ∩ (X ⁻¹' s ∩ Y ⁻¹' t)) * μ (K ⁻¹' {q}) =
          μ (K ⁻¹' {q} ∩ X ⁻¹' s) * μ (K ⁻¹' {q} ∩ Y ⁻¹' t)) :
    CondIndepFun (MeasurableSpace.comap K inferInstance) hK.comap_le X Y μ := by
  have hmK : MeasurableSpace.comap K inferInstance ≤ mΩ := hK.comap_le
  have : SigmaFinite (μ.trim hmK) := inferInstance
  rw [condIndepFun_iff_condExp_inter_preimage_eq_mul hX hY]
  intro s t hs ht
  have hXY : MeasurableSet (X ⁻¹' s ∩ Y ⁻¹' t) := (hX hs).inter (hY ht)
  have hXs : MeasurableSet (X ⁻¹' s) := hX hs
  have hYt : MeasurableSet (Y ⁻¹' t) := hY ht
  let fXY : Ω → ℝ := fun ω ↦
    if μ (K ⁻¹' {K ω}) = 0 then 0 else
      μ.real (K ⁻¹' {K ω} ∩ (X ⁻¹' s ∩ Y ⁻¹' t)) / μ.real (K ⁻¹' {K ω})
  let fX : Ω → ℝ := fun ω ↦
    if μ (K ⁻¹' {K ω}) = 0 then 0 else
      μ.real (K ⁻¹' {K ω} ∩ X ⁻¹' s) / μ.real (K ⁻¹' {K ω})
  let fY : Ω → ℝ := fun ω ↦
    if μ (K ⁻¹' {K ω}) = 0 then 0 else
      μ.real (K ⁻¹' {K ω} ∩ Y ⁻¹' t) / μ.real (K ⁻¹' {K ω})
  have hce_atom :
      ∀ (E : Set Ω) (hE : MeasurableSet E)
        (g : Ω → ℝ) (hg_eq : ∀ ω, g ω =
          if μ (K ⁻¹' {K ω}) = 0 then 0 else μ.real (K ⁻¹' {K ω} ∩ E) / μ.real (K ⁻¹' {K ω})),
        μ[E.indicator (1 : Ω → ℝ) | MeasurableSpace.comap K inferInstance] =ᵐ[μ] g := by
    intro E hE g hg_eq
    have hg_meas : StronglyMeasurable[MeasurableSpace.comap K inferInstance] g := by
      have hfun : g = (fun q : Fin (Kmax + 1) ↦
          if μ (K ⁻¹' {q}) = 0 then 0 else μ.real (K ⁻¹' {q} ∩ E) / μ.real (K ⁻¹' {q})) ∘ K := by
        ext ω
        exact hg_eq ω
      rw [hfun]
      exact Measurable.of_discrete.stronglyMeasurable.comp_measurable
        (Measurable.of_comap_le le_rfl)
    have hg_meas' : StronglyMeasurable g := hg_meas.mono hmK
    have hg_int : Integrable g μ :=
      Integrable.of_bound hg_meas'.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ by
        rw [hg_eq]
        split_ifs with h0
        · simp
        · have hpos_r : 0 < μ.real (K ⁻¹' {K ω}) :=
            ENNReal.toReal_pos h0 (measure_ne_top _ _)
          rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg),
            div_le_one hpos_r]
          exact measureReal_mono Set.inter_subset_left)
    refine (ae_eq_condExp_of_forall_setIntegral_eq hmK
      ((integrable_const (1 : ℝ)).indicator hE)
      (fun _ _ _ ↦ hg_int.integrableOn) ?_ hg_meas.aestronglyMeasurable).symm
    intro S hS _
    rcases hS with ⟨U, _, rfl⟩
    classical
    have hsplit : ∀ (φ : Ω → ℝ), Integrable φ μ →
        ∫ ω in K ⁻¹' U, φ ω ∂μ = ∑ q ∈ Finset.univ.filter (· ∈ U), ∫ ω in K ⁻¹' {q}, φ ω ∂μ := by
      intro φ hφ
      have hunion : K ⁻¹' U = ⋃ q ∈ Finset.univ.filter (· ∈ U), K ⁻¹' {q} := by
        ext ω
        simp
      rw [hunion, integral_biUnion_finset]
      · intro q _
        exact hK (MeasurableSet.singleton q)
      · intro q _ r _ hqr
        exact Disjoint.preimage K (Set.disjoint_singleton.mpr hqr)
      · intro q _
        exact hφ.integrableOn
    rw [hsplit _ hg_int, hsplit _ ((integrable_const (1 : ℝ)).indicator hE)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hKq : MeasurableSet (K ⁻¹' {q}) := hK (MeasurableSet.singleton q)
    rw [setIntegral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]
    have hconst : ∀ ω ∈ K ⁻¹' {q}, g ω =
        if μ (K ⁻¹' {q}) = 0 then 0 else μ.real (K ⁻¹' {q} ∩ E) / μ.real (K ⁻¹' {q}) := by
      intro ω hω
      rw [hg_eq]
      simp at hω
      simp [hω]
    rw [setIntegral_congr_fun hKq hconst, setIntegral_const, smul_eq_mul]
    split_ifs with h0
    · have h0' : μ (K ⁻¹' {q} ∩ E) = 0 := measure_mono_null Set.inter_subset_left h0
      simp [Measure.real, h0, h0']
    · have hr0 : μ.real (K ⁻¹' {q}) ≠ 0 :=
        (ENNReal.toReal_pos h0 (measure_ne_top _ _)).ne'
      rw [mul_comm, div_mul_cancel₀ _ hr0]
  filter_upwards [hce_atom _ hXY fXY (fun _ ↦ rfl), hce_atom _ hXs fX (fun _ ↦ rfl),
    hce_atom _ hYt fY (fun _ ↦ rfl)] with ω h1 h2 h3
  change μ[(X ⁻¹' s ∩ Y ⁻¹' t).indicator 1 | MeasurableSpace.comap K inferInstance] ω =
    μ[(X ⁻¹' s).indicator 1 | MeasurableSpace.comap K inferInstance] ω *
      μ[(Y ⁻¹' t).indicator 1 | MeasurableSpace.comap K inferInstance] ω
  rw [h1, h2, h3]
  dsimp only [fXY, fX, fY]
  split_ifs with h0
  · simp
  · have hpos : 0 < μ (K ⁻¹' {K ω}) := pos_iff_ne_zero.mpr h0
    have hmul_enn := hfiber (K ω) hpos s t hs ht
    have hmul_real :
        μ.real (K ⁻¹' {K ω} ∩ (X ⁻¹' s ∩ Y ⁻¹' t)) * μ.real (K ⁻¹' {K ω}) =
          μ.real (K ⁻¹' {K ω} ∩ X ⁻¹' s) * μ.real (K ⁻¹' {K ω} ∩ Y ⁻¹' t) := by
      have h := congr_arg ENNReal.toReal hmul_enn
      simpa only [Measure.real, ENNReal.toReal_mul] using h
    have hr0 : μ.real (K ⁻¹' {K ω}) ≠ 0 :=
      (ENNReal.toReal_pos h0 (measure_ne_top _ _)).ne'
    field_simp [hr0]
    exact hmul_real

/-- **Conditional Independence (`T ⟂ R | K`)** on `uraModelGenMeasure π p σ` for `M > 0`. -/
theorem condIndepFun_sumStat_residualStat_uraModelGenMeasure {Kmax M : ℕ} (hM : 0 < M)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M)) (a σ : ℝ) :
    CondIndepFun (MeasurableSpace.comap genLoad inferInstance) measurable_genLoad.comap_le
      (sumStat ∘ genSignal a) (residualStat ∘ genSignal a) (uraModelGenMeasure π p σ) := by
  let μ := uraModelGenMeasure π p σ
  refine condIndepFun_of_fin_fibers measurable_genLoad
    (measurable_sumStat.comp (measurable_genSignal a))
    (measurable_residualStat.comp (measurable_genSignal a)) fun q _ s t hs ht ↦ ?_
  have hK_univ : μ (genLoad ⁻¹' {q}) = (π.weights q : ℝ≥0∞) := by
    have h := uraModelGenMeasure_inter_genLoad_genSignal π p a σ q MeasurableSet.univ
    simpa using h
  have h1 := uraModelGenMeasure_inter_genLoad_genSignal π p a σ q
    ((measurable_sumStat hs).inter (measurable_residualStat ht))
  have h2 := uraModelGenMeasure_inter_genLoad_genSignal π p a σ q (measurable_sumStat hs)
  have h3 := uraModelGenMeasure_inter_genLoad_genSignal π p a σ q (measurable_residualStat ht)
  have hindep := indepFun_sumStat_residualStat_loadObservationKernel hM a σ p q
  have hprod := indepFun_iff_measure_inter_preimage_eq_mul.mp hindep s t hs ht
  change μ (genLoad ⁻¹' {q} ∩ (genSignal a) ⁻¹' (sumStat ⁻¹' s ∩ residualStat ⁻¹' t)) *
      μ (genLoad ⁻¹' {q}) =
    μ (genLoad ⁻¹' {q} ∩ (genSignal a) ⁻¹' (sumStat ⁻¹' s)) *
      μ (genLoad ⁻¹' {q} ∩ (genSignal a) ⁻¹' (residualStat ⁻¹' t))
  rw [h1, h2, h3, hK_univ, hprod]
  ring

/-- **Conditional Independence (`T ⟂ R | K`)** on the joint Bayesian measure
`uraJointMeasure π p a σ` for `M > 0`. -/
theorem condIndepFun_sumStat_residualStat_uraJointMeasure {Kmax M : ℕ} (hM : 0 < M)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M)) (a σ : ℝ) :
    CondIndepFun
      (MeasurableSpace.comap
        (fun ω : (Fin (Kmax + 1) × (Fin M → ℕ)) × EuclideanSpace ℝ (Fin M) ↦ ω.1.1)
        inferInstance)
      (measurable_fst.comp measurable_fst).comap_le
      (fun ω ↦ sumStat ω.2) (fun ω ↦ residualStat ω.2) (uraJointMeasure π p a σ) := by
  let μJ := uraJointMeasure π p a σ
  let KJ : (Fin (Kmax + 1) × (Fin M → ℕ)) × EuclideanSpace ℝ (Fin M) → Fin (Kmax + 1) :=
    fun ω ↦ ω.1.1
  let φ : (Fin (Kmax + 1) × (Fin M → ℕ)) × EuclideanSpace ℝ (Fin M) →
      (Fin (Kmax + 1) × (Fin M → ℕ)) × EuclideanSpace ℝ (Fin M) :=
    fun ω ↦ ((genLoad ω, genCounts ω), genSignal a ω)
  have hφ : Measurable φ :=
    (measurable_genLoad.prodMk measurable_genCounts).prodMk (measurable_genSignal a)
  have hfiber_J :
      ∀ (q : Fin (Kmax + 1)) (E : Set (EuclideanSpace ℝ (Fin M))),
        MeasurableSet E →
          μJ (KJ ⁻¹' {q} ∩ Prod.snd ⁻¹' E) =
            (π.weights q : ℝ≥0∞) * loadObservationKernel Kmax M a σ p q E := by
    intro q E hE
    have hset : MeasurableSet (KJ ⁻¹' {q} ∩ Prod.snd ⁻¹' E) :=
      ((measurable_fst.comp measurable_fst) (MeasurableSet.singleton q)).inter (measurable_snd hE)
    rw [show μJ = uraJointMeasure π p a σ from rfl,
      ← map_genSignal_uraModelGenMeasure_eq_uraJointMeasure π p a σ,
      Measure.map_apply hφ hset]
    exact uraModelGenMeasure_inter_genLoad_genSignal π p a σ q hE
  refine condIndepFun_of_fin_fibers (measurable_fst.comp measurable_fst)
    (measurable_sumStat.comp measurable_snd) (measurable_residualStat.comp measurable_snd)
    fun q _ s t hs ht ↦ ?_
  have hK_univ : μJ (KJ ⁻¹' {q}) = (π.weights q : ℝ≥0∞) := by
    have h := hfiber_J q Set.univ MeasurableSet.univ
    simpa using h
  have h1 := hfiber_J q (sumStat ⁻¹' s ∩ residualStat ⁻¹' t)
    ((measurable_sumStat hs).inter (measurable_residualStat ht))
  have h2 := hfiber_J q (sumStat ⁻¹' s) (measurable_sumStat hs)
  have h3 := hfiber_J q (residualStat ⁻¹' t) (measurable_residualStat ht)
  have hindep := indepFun_sumStat_residualStat_loadObservationKernel hM a σ p q
  have hprod := indepFun_iff_measure_inter_preimage_eq_mul.mp hindep s t hs ht
  change μJ (KJ ⁻¹' {q} ∩ Prod.snd ⁻¹' (sumStat ⁻¹' s ∩ residualStat ⁻¹' t)) * μJ (KJ ⁻¹' {q}) =
    μJ (KJ ⁻¹' {q} ∩ Prod.snd ⁻¹' (sumStat ⁻¹' s)) *
      μJ (KJ ⁻¹' {q} ∩ Prod.snd ⁻¹' (residualStat ⁻¹' t))
  rw [h1, h2, h3, hK_univ, hprod]
  ring

end Papers.arxiv_2610_20389
