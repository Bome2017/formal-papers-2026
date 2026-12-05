module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Kania, Abhinav Chakraborty, Edward
   Kennedy, Larry Wasserman, Sivaraman Balakrishnan, "Optimal Inference with Black-box
   Predictions", arXiv:2608.10155, https://arxiv.org/abs/2608.10155. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10155.MixtureBounds

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Projection

/-!
# Directional and Master Quadratic Gaussian Tests (`arXiv:2608.10155`)

This module establishes the pushforward law, type-I validity, and Chebyshev type-II power bounds
for directional and general positive-semidefinite quadratic statistics in the Gaussian sequence
model $X \sim \mathcal{N}(\theta, I_d / n)$ of `arXiv:2608.10155`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_10155.gaussianSeqMeasure_eq_map_stdGaussian`: pushforward representation
  $P_\theta = \mathrm{Law}(\theta + n^{-1/2} G)$ for $G \sim \mathcal{N}(0, I_d)$.
* `Papers.arxiv_2608_10155.dirStat_quantileTest_isValidTest`,
  `Papers.arxiv_2608_10155.likelihoodRatioTest_isValidTest`,
  `Papers.arxiv_2608_10155.worstCosineTest_isValidTest`,
  `Papers.arxiv_2608_10155.dirStat_quantileTest_worstCaseTypeIIError_le`: validity and power of
  directional Gaussian projection tests ($\psi_{\mathrm{LR}}$ and $\psi_{\mathrm{CS}}$).
* `Papers.arxiv_2608_10155.quadStat_mean_and_variance`,
  `Papers.arxiv_2608_10155.quadStat_quantileTest_isValidTest`,
  `Papers.arxiv_2608_10155.quadStat_quantileTest_worstCaseTypeIIError_le`: mean, variance,
  validity, and power of positive-semidefinite quadratic statistics $n \langle X, B X \rangle$.

## Source correspondence

* `guess.tex`: `\label{eq:likelihood_ratio_test}`,
  `\label{eq:variance_projection_test}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_10155

open MeasureTheory ProbabilityTheory Metric Set Submodule
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Standard Gaussian Pushforward Representation of `gaussianSeqMeasure` -/

/-- For $n > 0$, $P_\theta = \mathcal{N}(\theta, I_d / n)$ is the pushforward of the standard
Gaussian `stdGaussian (EuclideanSpace ℝ (Fin d))` under $g \mapsto \theta + n^{-1/2} g$. -/
theorem gaussianSeqMeasure_eq_map_stdGaussian {d n : ℕ} (hn : 0 < n)
    (θ : EuclideanSpace ℝ (Fin d)) :
    gaussianSeqMeasure d n θ =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (fun g ↦ θ + (Real.sqrt (n : ℝ))⁻¹ • g) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hS : (((n : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))).PosSemidef :=
    Matrix.PosSemidef.one.smul (inv_nonneg.mpr hn_pos.le)
  apply Measure.ext_of_charFun; funext t
  rw [gaussianSeqMeasure_def, charFun_multivariateGaussian hS t, charFun_apply]
  have hPhi : Measurable (fun g : EuclideanSpace ℝ (Fin d) ↦ θ + (Real.sqrt (n : ℝ))⁻¹ • g) := by
    fun_prop
  rw [integral_map hPhi.aemeasurable (by fun_prop)]
  have hFactor : ∀ g : EuclideanSpace ℝ (Fin d),
      Complex.exp ((⟪θ + (Real.sqrt (n : ℝ))⁻¹ • g, t⟫ : ℝ) * Complex.I) =
        Complex.exp ((⟪t, θ⟫ : ℝ) * Complex.I) *
          Complex.exp ((⟪g, (Real.sqrt (n : ℝ))⁻¹ • t⟫ : ℝ) * Complex.I) := fun g ↦ by
    rw [← Complex.exp_add]; congr 1
    rw [inner_add_left, real_inner_comm θ t, inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real]; push_cast; ring
  simp_rw [hFactor]
  rw [integral_const_mul, ← charFun_apply, charFun_stdGaussian, ← Complex.exp_add]; congr 1
  have hDot : t.ofLp ⬝ᵥ (((n : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ t.ofLp) =
      (n : ℝ)⁻¹ * ‖t‖ ^ 2 := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
  have hNormSmul : (‖(Real.sqrt (n : ℝ))⁻¹ • t‖ : ℂ) ^ 2 = ↑((n : ℝ)⁻¹ * ‖t‖ ^ 2) := by
    have hReal : ‖(Real.sqrt (n : ℝ))⁻¹ • t‖ ^ 2 = (n : ℝ)⁻¹ * ‖t‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, Real.sq_sqrt hn_pos.le]
    exact_mod_cast hReal
  rw [hDot, hNormSmul]; ring

/-- For $n > 0$, $P_0 = \mathcal{N}(0, I_d / n)$ is the pushforward of `stdGaussian` under
$g \mapsto n^{-1/2} g$. -/
theorem nullSeqMeasure_eq_map_stdGaussian {d n : ℕ} (hn : 0 < n) :
    nullSeqMeasure d n =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun g ↦ (Real.sqrt (n : ℝ))⁻¹ • g) := by
  rw [nullSeqMeasure_def, gaussianSeqMeasure_eq_map_stdGaussian hn 0]
  simp

/-! ### 2. Directional Projection Statistics and Tests -/

/-- Explicit sample-complexity constant $C_{\mathrm{dir}}(\alpha, \beta) =
(\alpha^{-1/2} + \beta^{-1/2})^2$ for directional Gaussian tests. -/
def dirPowerConst (α β : ℝ) : ℝ :=
  (Real.sqrt (1 / α) + Real.sqrt (1 / β)) ^ 2

lemma dirPowerConst_def (α β : ℝ) :
    dirPowerConst α β = (Real.sqrt (1 / α) + Real.sqrt (1 / β)) ^ 2 := by rfl

theorem dirPowerConst_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    0 < dirPowerConst α β := by
  rw [dirPowerConst_def]
  positivity

private def dirStatCLM {d : ℕ} (n : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin d)) :=
  Real.sqrt (n : ℝ) • innerSL ℝ ((‖v‖)⁻¹ • v)

private lemma dirStat_eq_clm {d : ℕ} (n : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    dirStat n v = dirStatCLM n v := by
  ext x
  simp only [dirStat_apply, dirStatCLM, smul_apply, innerSL_apply_apply, smul_eq_mul]
  rw [real_inner_comm]

private lemma measurable_dirStat {d : ℕ} (n : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    Measurable (dirStat n v) := by
  rw [dirStat_eq_clm]
  exact (dirStatCLM n v).continuous.measurable

private lemma memLp_dirStat {d : ℕ} (n m : ℕ) (v θ : EuclideanSpace ℝ (Fin d)) :
    MemLp (dirStat n v) 2 (gaussianSeqMeasure d m θ) := by
  rw [dirStat_eq_clm, gaussianSeqMeasure_def]
  exact (dirStatCLM n v).comp_memLp' (IsGaussian.memLp_id _ 2 (by simp))

private lemma integral_dirStat {d : ℕ} (n : ℕ) (v θ : EuclideanSpace ℝ (Fin d)) :
    ∫ x, dirStat n v x ∂gaussianSeqMeasure d n θ = Real.sqrt (n : ℝ) * ⟪θ, (‖v‖)⁻¹ • v⟫ := by
  rw [dirStat_eq_clm, gaussianSeqMeasure_def]
  have hInt : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (multivariateGaussian θ ((n : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))) :=
    IsGaussian.integrable_id
  have hComm := (dirStatCLM n v).integral_comp_id_comm hInt
  rw [integral_id_multivariateGaussian] at hComm
  simpa only [id_eq, dirStatCLM, smul_apply, innerSL_apply_apply, smul_eq_mul,
    real_inner_comm ((‖v‖)⁻¹ • v) θ] using hComm

private lemma variance_dirStat_eq {d n : ℕ} (hn : 0 < n)
    (v θ : EuclideanSpace ℝ (Fin d)) :
    variance (dirStat n v) (gaussianSeqMeasure d n θ) = ‖(‖v‖)⁻¹ • v‖ ^ 2 := by
  set u : EuclideanSpace ℝ (Fin d) := (‖v‖)⁻¹ • v
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hSqrtNe : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  rw [gaussianSeqMeasure_eq_map_stdGaussian hn θ]
  have hPhi : Measurable (fun g : EuclideanSpace ℝ (Fin d) ↦ θ + (Real.sqrt (n : ℝ))⁻¹ • g) := by
    fun_prop
  rw [variance_map (measurable_dirStat n v).aemeasurable hPhi.aemeasurable]
  have hComp : (dirStat n v ∘ fun g : EuclideanSpace ℝ (Fin d) ↦ θ + (Real.sqrt (n : ℝ))⁻¹ • g) =
      fun g ↦ innerSL ℝ u g + Real.sqrt (n : ℝ) * ⟪θ, u⟫ := by
    ext g
    rw [Function.comp_apply, dirStat_apply, innerSL_apply_apply]
    change Real.sqrt (n : ℝ) * ⟪θ + (Real.sqrt (n : ℝ))⁻¹ • g, u⟫ =
      ⟪u, g⟫ + Real.sqrt (n : ℝ) * ⟪θ, u⟫
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_comm g u]
    field_simp [hSqrtNe]
    ring
  rw [hComp, variance_add_const (innerSL ℝ u).continuous.aestronglyMeasurable,
    variance_dual_stdGaussian, innerSL_apply_norm]

/-- Every directional quantile test under $P_0$ is valid at level $\alpha \in (0, 1)$. -/
theorem dirStat_quantileTest_isValidTest {d : ℕ} (n : ℕ) (v : EuclideanSpace ℝ (Fin d))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsValidTest α {nullSeqMeasure d n} (quantileTest {nullSeqMeasure d n} (dirStat n v) α) := by
  refine quantileTest_isValidTest (measurable_dirStat n v) hα0 hα1 ?_ ?_
  · rintro P rfl
    infer_instance
  · rw [Set.image_singleton]
    exact bddAbove_singleton

/-- The likelihood-ratio test $\psi_{\mathrm{LR}}^\alpha$ is valid at level $\alpha \in (0, 1)$. -/
theorem likelihoodRatioTest_isValidTest {d m : ℕ} (n : ℕ)
    (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m → ℝ≥0)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsValidTest α {nullSeqMeasure d n} (likelihoodRatioTest n θHat r α) := by
  rw [likelihoodRatioTest_def]
  exact dirStat_quantileTest_isValidTest n _ hα0 hα1

/-- When $S_\epsilon \cap B_r \neq \emptyset$, `minProjVec θHat ε r` lies in `predSpan θHat`. -/
theorem minProjVec_mem_predSpan {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) (h : (sepSphere d ε ∩ predBall θHat r).Nonempty) :
    minProjVec θHat ε r ∈ predSpan θHat := by
  have hClosNe : (closure ((predProj θHat) '' (sepSphere d ε ∩ predBall θHat r))).Nonempty :=
    (h.image _).closure
  have hMem := (minProjVec_spec θHat ε r hClosNe).1
  have hClosed : IsClosed (predSpan θHat : Set (EuclideanSpace ℝ (Fin d))) :=
    Submodule.isClosed_of_finiteDimensional (predSpan θHat)
  have hSub : ((predProj θHat) '' (sepSphere d ε ∩ predBall θHat r)) ⊆
      (predSpan θHat : Set (EuclideanSpace ℝ (Fin d))) := by
    rintro _ ⟨θ, _, rfl⟩
    rw [predProj_apply]
    exact Submodule.starProjection_apply_mem (predSpan θHat) θ
  exact (closure_minimal hSub hClosed) hMem

/-- When $S_\epsilon \cap B_r \neq \emptyset$, `minProjVec θHat ε r ∈ predSpan θHat` and
`predProj θHat` is self-adjoint idempotent, so $\psi_{\mathrm{CS}}^\alpha$ coincides with the
directional quantile test along `minProjVec`. -/
theorem worstCosineTest_eq_dirStat_quantileTest {d m : ℕ} (n : ℕ)
    (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (ε : ℝ) (r : Fin m → ℝ≥0) (α : ℝ)
    (h : (sepSphere d ε ∩ predBall θHat r).Nonempty) :
    worstCosineTest n θHat ε r α =
      quantileTest {nullSeqMeasure d n} (dirStat n (minProjVec θHat ε r)) α := by
  rw [worstCosineTest_def]
  congr 1
  ext x
  simp only [dirStat_apply, predProj_apply]
  congr 1
  set v := minProjVec θHat ε r
  have hv : (‖v‖)⁻¹ • v ∈ predSpan θHat :=
    (predSpan θHat).smul_mem _ (minProjVec_mem_predSpan θHat ε r h)
  rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hv]

/-- The worst-case cosine similarity test $\psi_{\mathrm{CS}}^\alpha$ is valid at level
$\alpha \in (0, 1)$. -/
theorem worstCosineTest_isValidTest {d m : ℕ} (n : ℕ)
    (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (ε : ℝ) (r : Fin m → ℝ≥0)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsValidTest α {nullSeqMeasure d n} (worstCosineTest n θHat ε r α) := by
  rw [worstCosineTest_def]
  have hMeas : Measurable (fun x ↦ dirStat n (minProjVec θHat ε r) (predProj θHat x)) :=
    (measurable_dirStat n _).comp (predProj θHat).continuous.measurable
  refine quantileTest_isValidTest hMeas hα0 hα1 ?_ ?_
  · rintro P rfl
    infer_instance
  · rw [Set.image_singleton]
    exact bddAbove_singleton

/-- Type-II error control for directional Gaussian tests: if $\gamma > 0$, every $\theta \in S$
satisfies $\langle \theta, v / \|v\|_2 \rangle \ge \gamma$, and
$n \gamma^2 \ge C_{\mathrm{dir}}(\alpha, \beta)$, then the directional quantile test has worst-case
type-II error $\le \beta$ across $\{P_\theta : \theta \in S\}$. -/
theorem dirStat_quantileTest_worstCaseTypeIIError_le {d n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {v : EuclideanSpace ℝ (Fin d)}
    {α β γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hγ : 0 < γ)
    (hAlign : ∀ θ ∈ S, γ ≤ ⟪θ, (‖v‖)⁻¹ • v⟫)
    (hn : dirPowerConst α β ≤ (n : ℝ) * γ ^ 2) :
    worstCaseTypeIIError (gaussianSeqMeasure d n '' S)
      (quantileTest {nullSeqMeasure d n} (dirStat n v) α) ≤ β := by
  by_cases hSne : S.Nonempty
  · obtain ⟨θ₀, hθ₀⟩ := hSne
    have hv_ne : v ≠ 0 := by
      intro hv0
      have h0 := hAlign θ₀ hθ₀
      simp [hv0] at h0
      linarith
    have hn_pos_real : (0 : ℝ) < n := by
      by_contra hn0
      have hn_eq : n = 0 := by
        have hle : (n : ℝ) ≤ 0 := not_lt.mp hn0
        exact Nat.eq_zero_of_le_zero (by exact_mod_cast hle)
      rw [hn_eq] at hn
      have hPos := dirPowerConst_pos hα0 hβ
      simp at hn
      linarith
    have hn_pos : 0 < n := Nat.cast_pos.mp hn_pos_real
    have hu_norm : ‖(‖v‖)⁻¹ • v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv_ne)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
    have hVar : ∀ θ, variance (dirStat n v) (gaussianSeqMeasure d n θ) = 1 := by
      intro θ
      rw [variance_dirStat_eq hn_pos v θ, hu_norm, one_pow]
    have hSqrt : Real.sqrt (1 / α) + Real.sqrt (1 / β) ≤ Real.sqrt (n : ℝ) * γ := by
      have hLhsNonneg : 0 ≤ Real.sqrt (1 / α) + Real.sqrt (1 / β) := by positivity
      rw [dirPowerConst_def] at hn
      have hRhsSq : (n : ℝ) * γ ^ 2 = (Real.sqrt (n : ℝ) * γ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hn_pos_real.le]
      rw [hRhsSq] at hn
      have hSqrtLe := Real.sqrt_le_sqrt hn
      rwa [Real.sqrt_sq hLhsNonneg, Real.sqrt_sq (by positivity)] at hSqrtLe
    have hPow := quantileTest_isPowerfulTest_of_moment_cond
      (P₀ := {nullSeqMeasure d n}) (P₁ := gaussianSeqMeasure d n '' S)
      (Set.singleton_nonempty (nullSeqMeasure d n)) (measurable_dirStat n v)
      (M := Real.sqrt (1 / α)) hα0 hα1 hβ
      (fun P hP ↦ by
        rcases Set.mem_singleton_iff.mp hP with rfl
        refine ⟨inferInstance, ?_, ?_⟩
        · rw [nullSeqMeasure_def]; exact memLp_dirStat n n v 0
        · rw [nullSeqMeasure_def, integral_dirStat, hVar 0]
          simp)
      (fun P hP ↦ by
        rcases hP with ⟨θ, hθS, rfl⟩
        refine ⟨inferInstance, memLp_dirStat n n v θ, ?_, fun hV0 ↦ ?_⟩
        · rw [integral_dirStat, hVar θ]
          have hStep : Real.sqrt (n : ℝ) * γ ≤ Real.sqrt (n : ℝ) * ⟪θ, (‖v‖)⁻¹ • v⟫ :=
            mul_le_mul_of_nonneg_left (hAlign θ hθS) (Real.sqrt_nonneg _)
          linarith
        · rw [hVar θ] at hV0
          norm_num at hV0)
    exact (isPowerfulTest_iff.mp hPow.1).2
  · rw [Set.not_nonempty_iff_eq_empty.mp hSne, Set.image_empty, worstCaseTypeIIError_empty]
    exact hβ.le

/-! ### 3. Master Positive-Semidefinite Quadratic Statistic and Concrete Tests -/

/-- Scaled quadratic statistic $T_B(x) = n \langle x, B x \rangle$ for $B \in \mathbb{R}^{d \times
d}$. -/
def quadStat {d : ℕ} (n : ℕ) (B : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (n : ℝ) * ⟪x, B.toEuclideanLin x⟫

@[simp, grind =]
lemma quadStat_apply {d : ℕ} (n : ℕ) (B : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    quadStat n B x = (n : ℝ) * ⟪x, B.toEuclideanLin x⟫ := by rfl

/-- Explicit sample-complexity constant for positive-semidefinite quadratic Gaussian tests. -/
def quadPowerConst (α β : ℝ) : ℝ :=
  max (2 * (Real.sqrt (2 / α) + Real.sqrt (2 / β))) (16 / β)

lemma quadPowerConst_def (α β : ℝ) :
    quadPowerConst α β = max (2 * (Real.sqrt (2 / α) + Real.sqrt (2 / β))) (16 / β) := by rfl

theorem quadPowerConst_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    0 < quadPowerConst α β := by
  rw [quadPowerConst_def]
  exact lt_max_of_lt_left (by positivity)

private lemma continuous_quadStat {d : ℕ} (n : ℕ) (B : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (quadStat n B) := by
  have hEq : quadStat n B = fun x ↦ (n : ℝ) * ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) B x⟫ := by
    ext x
    simp [quadStat_apply, Matrix.toEuclideanCLM_apply]
  rw [hEq]
  fun_prop

private lemma measurable_quadStat {d : ℕ} (n : ℕ) (B : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (quadStat n B) :=
  (continuous_quadStat n B).measurable

private lemma memLp_quadStat {d n m : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    MemLp (quadStat n B) 2 (gaussianSeqMeasure d m θ) := by
  set L := Matrix.toEuclideanCLM (𝕜 := ℝ) B
  have hBound : ∀ x : EuclideanSpace ℝ (Fin d), |quadStat n B x| ≤ (n : ℝ) * ‖L‖ * ‖x‖ ^ 2 := by
    intro x
    have hEq : quadStat n B x = (n : ℝ) * ⟪x, L x⟫ := by
      simp [quadStat_apply, L, Matrix.toEuclideanCLM_apply]
    rw [hEq, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    have hInner : |⟪x, L x⟫| ≤ ‖L‖ * ‖x‖ ^ 2 := by
      calc
        |⟪x, L x⟫| ≤ ‖x‖ * ‖L x‖ := abs_real_inner_le_norm x (L x)
        _ ≤ ‖x‖ * (‖L‖ * ‖x‖) := mul_le_mul_of_nonneg_left (L.le_opNorm x) (norm_nonneg x)
        _ = ‖L‖ * ‖x‖ ^ 2 := by ring
    calc
      (n : ℝ) * |⟪x, L x⟫| ≤ (n : ℝ) * (‖L‖ * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hInner (Nat.cast_nonneg n)
      _ = (n : ℝ) * ‖L‖ * ‖x‖ ^ 2 := by ring
  rw [gaussianSeqMeasure_def]
  have hMem4 := IsGaussian.memLp_id
    (multivariateGaussian θ ((m : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))) 4 (by simp)
  have hInt4 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 4)
      (multivariateGaussian θ ((m : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
    simpa using hMem4.integrable_norm_pow (by norm_num)
  have hDom : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ((n : ℝ) * ‖L‖ * ‖x‖ ^ 2) ^ 2)
      (multivariateGaussian θ ((m : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
    have hRewrite : (fun x : EuclideanSpace ℝ (Fin d) ↦ ((n : ℝ) * ‖L‖ * ‖x‖ ^ 2) ^ 2) =
        fun x ↦ ((n : ℝ) * ‖L‖) ^ 2 * ‖x‖ ^ 4 := by
      ext x; ring
    rw [hRewrite]
    exact hInt4.const_mul _
  refine (memLp_two_iff_integrable_sq (measurable_quadStat n B).aestronglyMeasurable).mpr ?_
  refine hDom.mono' ((measurable_quadStat n B).pow_const 2).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_sq]
  refine sq_le_sq.mpr ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) * ‖L‖ * ‖x‖ ^ 2)]
  exact hBound x

private lemma gaussianReal_one_moments (a : ℝ) :
    MemLp (fun y : ℝ ↦ (a + y) ^ 2) 2 (gaussianReal 0 1) ∧
      (∫ y : ℝ, (a + y) ^ 2 ∂gaussianReal 0 1 = 1 + a ^ 2) ∧
      variance (fun y : ℝ ↦ (a + y) ^ 2) (gaussianReal 0 1) = 2 + 4 * a ^ 2 := by
  set μ := gaussianReal 0 1
  have hChiProb : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have hMapSq := TauCeti.Probability.gaussianReal_map_sq
  have hInt1 : Integrable (fun y : ℝ ↦ y) μ := IsGaussian.integrable_id
  have hMem2 : MemLp (id : ℝ → ℝ) 2 μ := IsGaussian.memLp_id μ 2 (by simp)
  have hMem4 : MemLp (id : ℝ → ℝ) 4 μ := IsGaussian.memLp_id μ 4 (by simp)
  have hInt2 : Integrable (fun y : ℝ ↦ y ^ 2) μ := by
    simpa [Real.norm_eq_abs, sq_abs] using hMem2.integrable_norm_pow (by norm_num)
  have hInt4 : Integrable (fun y : ℝ ↦ y ^ 4) μ := by
    have h4 : ∀ y : ℝ, |y| ^ 4 = y ^ 4 := fun y ↦ by
      calc
        |y| ^ 4 = (|y| ^ 2) ^ 2 := by ring
        _ = (y ^ 2) ^ 2 := by rw [sq_abs]
        _ = y ^ 4 := by ring
    simpa [Real.norm_eq_abs, h4] using hMem4.integrable_norm_pow (by norm_num)
  have hInt3 : Integrable (fun y : ℝ ↦ y ^ 3) μ := by
    have hMem3 : MemLp (id : ℝ → ℝ) 3 μ := IsGaussian.memLp_id μ 3 (by simp)
    have hDom : Integrable (fun y : ℝ ↦ |y| ^ 3) μ := by
      simpa [Real.norm_eq_abs] using hMem3.integrable_norm_pow (by norm_num)
    refine hDom.mono' (by fun_prop) (Filter.Eventually.of_forall fun y ↦ ?_)
    simp
  have hMean1 : ∫ y : ℝ, y ∂μ = 0 := by simp [μ]
  have hMean2 : ∫ y : ℝ, y ^ 2 ∂μ = 1 := by
    have hMap := integral_map (μ := μ) (φ := fun y : ℝ ↦ y ^ 2) (by fun_prop)
      (f := fun u : ℝ ↦ u) (by fun_prop)
    rw [hMapSq, TauCeti.Probability.integral_id_chiSquaredMeasure zero_le_one] at hMap
    exact hMap.symm
  have hMean3 : ∫ y : ℝ, y ^ 3 ∂μ = 0 := by
    have hNeg := gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1)
    simp only [neg_zero] at hNeg
    have hMap := integral_map (μ := μ) (φ := fun y : ℝ ↦ -y) (by fun_prop)
      (f := fun y : ℝ ↦ y ^ 3) (by fun_prop)
    rw [hNeg] at hMap
    have hOdd : ∀ y : ℝ, (-y) ^ 3 = -(y ^ 3) := fun y ↦ by ring
    simp_rw [hOdd] at hMap
    rw [integral_neg] at hMap
    linarith
  have hMean4 : ∫ y : ℝ, y ^ 4 ∂μ = 3 := by
    have hVarChi := TauCeti.Probability.variance_id_chiSquaredMeasure zero_le_one
    have hIdChi : MemLp id 2 (TauCeti.Probability.chiSquaredMeasure 1) := by
      rw [← hMapSq]
      refine (memLp_map_measure_iff measurable_id.aestronglyMeasurable (by fun_prop)).mpr ?_
      refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
      convert hInt4 using 1
      ext y
      dsimp only [Function.comp_def, id_eq]
      ring
    rw [variance_eq_sub hIdChi] at hVarChi
    simp only [id_eq, Pi.pow_apply] at hVarChi
    rw [TauCeti.Probability.integral_id_chiSquaredMeasure zero_le_one] at hVarChi
    have hSqChi : ∫ u : ℝ, u ^ 2 ∂TauCeti.Probability.chiSquaredMeasure 1 = 3 := by linarith
    have hMap := integral_map (μ := μ) (φ := fun y : ℝ ↦ y ^ 2) (by fun_prop)
      (f := fun u : ℝ ↦ u ^ 2) (by fun_prop)
    rw [hMapSq, hSqChi] at hMap
    have hPow : ∀ y : ℝ, (y ^ 2) ^ 2 = y ^ 4 := fun y ↦ by ring
    simp_rw [hPow] at hMap
    exact hMap.symm
  let f20 : ℝ → ℝ := fun _ ↦ a ^ 2
  let f21 : ℝ → ℝ := fun y ↦ (2 * a) * y
  let f22 : ℝ → ℝ := fun y ↦ y ^ 2
  have hf20 : Integrable f20 μ := integrable_const _
  have hf21 : Integrable f21 μ := hInt1.const_mul _
  have hf22 : Integrable f22 μ := hInt2
  have hExpand2Pt : ∀ y : ℝ, (a + y) ^ 2 = (f20 + f21) y + f22 y := fun y ↦ by
    simp only [Pi.add_apply, f20, f21, f22]; ring
  let f40 : ℝ → ℝ := fun _ ↦ a ^ 4
  let f41 : ℝ → ℝ := fun y ↦ (4 * a ^ 3) * y
  let f42 : ℝ → ℝ := fun y ↦ (6 * a ^ 2) * y ^ 2
  let f43 : ℝ → ℝ := fun y ↦ (4 * a) * y ^ 3
  let f44 : ℝ → ℝ := fun y ↦ y ^ 4
  have hf40 : Integrable f40 μ := integrable_const _
  have hf41 : Integrable f41 μ := hInt1.const_mul _
  have hf42 : Integrable f42 μ := hInt2.const_mul _
  have hf43 : Integrable f43 μ := hInt3.const_mul _
  have hf44 : Integrable f44 μ := hInt4
  have hExpand4 : (fun y : ℝ ↦ ((a + y) ^ 2) ^ 2) = (((f40 + f41) + f42) + f43) + f44 := by
    ext y; simp only [Pi.add_apply, f40, f41, f42, f43, f44]; ring
  have hExpand4Pt : ∀ y : ℝ, ((a + y) ^ 2) ^ 2 =
      (((f40 + f41) + f42) + f43) y + f44 y := fun y ↦ by
    simp only [Pi.add_apply, f40, f41, f42, f43, f44]; ring
  have hSqInt : Integrable (fun y : ℝ ↦ ((a + y) ^ 2) ^ 2) μ := by
    rw [hExpand4]
    exact (((hf40.add hf41).add hf42).add hf43).add hf44
  have hMem : MemLp (fun y : ℝ ↦ (a + y) ^ 2) 2 μ :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr hSqInt
  have hMean : ∫ y : ℝ, (a + y) ^ 2 ∂μ = 1 + a ^ 2 := by
    simp_rw [hExpand2Pt]
    rw [integral_add (hf20.add hf21) hf22]
    simp only [Pi.add_apply]
    rw [integral_add hf20 hf21]
    dsimp only [f20, f21, f22]
    rw [integral_const, probReal_univ, one_smul, integral_const_mul, hMean1, hMean2]
    ring
  refine ⟨hMem, hMean, ?_⟩
  rw [variance_eq_sub hMem]
  change (∫ y : ℝ, ((a + y) ^ 2) ^ 2 ∂μ) - (∫ y : ℝ, (a + y) ^ 2 ∂μ) ^ 2 = 2 + 4 * a ^ 2
  rw [hMean]
  simp_rw [hExpand4Pt]
  rw [integral_add (((hf40.add hf41).add hf42).add hf43) hf44]
  change (∫ y : ℝ, (((f40 + f41) + f42) y + f43 y) ∂μ) + ∫ y : ℝ, f44 y ∂μ - (1 + a ^ 2) ^ 2 =
    2 + 4 * a ^ 2
  rw [integral_add ((hf40.add hf41).add hf42) hf43]
  change ((∫ y : ℝ, ((f40 + f41) y + f42 y) ∂μ) + ∫ y : ℝ, f43 y ∂μ) + ∫ y : ℝ, f44 y ∂μ -
    (1 + a ^ 2) ^ 2 = 2 + 4 * a ^ 2
  rw [integral_add (hf40.add hf41) hf42]
  change (((∫ y : ℝ, (f40 y + f41 y) ∂μ) + ∫ y : ℝ, f42 y ∂μ) + ∫ y : ℝ, f43 y ∂μ) +
    ∫ y : ℝ, f44 y ∂μ - (1 + a ^ 2) ^ 2 = 2 + 4 * a ^ 2
  rw [integral_add hf40 hf41]
  dsimp only [f40, f41, f42, f43, f44]
  rw [integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_const_mul, hMean1, hMean2, hMean3, hMean4]
  ring

private lemma integral_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  suffices hBoth : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧
      ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ from hBoth.2
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact ⟨integrable_zero _ _ _, by simp⟩
  | @insert a s ha ih =>
      have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
      obtain ⟨hs_int, hs_eq⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      simp_rw [Finset.sum_insert ha]
      exact ⟨ha_int.add hs_int, by rw [integral_add ha_int hs_int, hs_eq]⟩

private lemma matrix_mul_toEuclideanLin_apply {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  let e := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toLin_mul e e e, LinearMap.comp_apply,
    ← Matrix.toEuclideanLin_eq_toLin_orthonormal]

private lemma quad_mul_self_spectral {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.IsHermitian) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, (B * B).toEuclideanLin x⟫ =
      ∑ j : Fin d, hB.eigenvalues j ^ 2 * ⟪hB.eigenvectorBasis j, x⟫ ^ 2 := by
  rw [matrix_mul_toEuclideanLin_apply]
  conv_lhs => rw [← hB.eigenvectorBasis.sum_repr' x]
  rw [map_sum, map_sum]
  simp_rw [map_smul, hB.toEuclideanLin_eigenvectorBasis, map_smul,
    hB.toEuclideanLin_eigenvectorBasis, smul_smul]
  rw [hB.eigenvectorBasis.orthonormal.inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.conj_to_real, RCLike.ofReal_real_eq_id, id_eq]
  ring

/-- Exact mean and variance of $T_B(X) = n \langle X, B X \rangle$ under $P_\theta =
\mathcal{N}(\theta, I_d / n)$ for symmetric $B$. -/
theorem quadStat_mean_and_variance {d n : ℕ} (hn : 0 < n)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsHermitian)
    (θ : EuclideanSpace ℝ (Fin d)) :
    (∫ x, quadStat n B x ∂gaussianSeqMeasure d n θ =
      B.trace + (n : ℝ) * ⟪θ, B.toEuclideanLin θ⟫) ∧
    variance (quadStat n B) (gaussianSeqMeasure d n θ) =
      2 * (B * B).trace + 4 * (n : ℝ) * ⟪θ, (B * B).toEuclideanLin θ⟫ := by
  set b := hB.eigenvectorBasis
  set lam := hB.eigenvalues
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hSqrtNe : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hQuadSpectral : ∀ x : EuclideanSpace ℝ (Fin d),
      ⟪x, B.toEuclideanLin x⟫ = ∑ j : Fin d, lam j * ⟪b j, x⟫ ^ 2 := by
    intro x
    conv_lhs => rw [← b.sum_repr' x]
    have hSpec := hB.inner_toEuclideanLin_sum_smul_eigenvectorBasis (fun j ↦ ⟪b j, x⟫)
    simpa [b, lam, Real.norm_eq_abs, sq_abs] using hSpec
  have hQuadSqSpectral : ∀ x : EuclideanSpace ℝ (Fin d),
      ⟪x, (B * B).toEuclideanLin x⟫ = ∑ j : Fin d, lam j ^ 2 * ⟪b j, x⟫ ^ 2 :=
    quad_mul_self_spectral hB
  have hTrace1 : B.trace = ∑ j : Fin d, lam j := by
    simpa [lam] using hB.trace_eq_sum_eigenvalues
  have hTrace2 : (B * B).trace = ∑ j : Fin d, lam j ^ 2 := by
    simpa [sq, lam] using hB.trace_pow_eq_sum_eigenvalues_pow 2
  set ν : Measure (Fin d → ℝ) := Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)
  let Φ : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ θ + (Real.sqrt (n : ℝ))⁻¹ • ∑ i : Fin d, z i • b i
  have hΦ_meas : Measurable Φ := by unfold Φ; fun_prop
  have hLaw : gaussianSeqMeasure d n θ = ν.map Φ := by
    rw [gaussianSeqMeasure_eq_map_stdGaussian hn θ, stdGaussian_eq_map_pi_orthonormalBasis b,
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  set a : Fin d → ℝ := fun j ↦ Real.sqrt (n : ℝ) * ⟪b j, θ⟫
  let X : Fin d → ℝ → ℝ := fun j y ↦ lam j * (a j + y) ^ 2
  have hCompApp : ∀ z : Fin d → ℝ, quadStat n B (Φ z) = ∑ j : Fin d, X j (z j) := by
    intro z
    simp only [quadStat_apply, X, a]
    rw [hQuadSpectral (Φ z), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hCoord : ⟪b j, Φ z⟫ = ⟪b j, θ⟫ + (Real.sqrt (n : ℝ))⁻¹ * z j := by
      dsimp only [Φ]
      rw [inner_add_right, inner_smul_right, inner_sum]
      congr 2
      have hOrtho : ∀ i : Fin d, ⟪b j, z i • b i⟫ = if j = i then z i else 0 := by
        intro i
        rw [inner_smul_right]
        by_cases hij : j = i
        · subst hij; simp [b.orthonormal.1 j]
        · simp [hij, b.orthonormal.2 hij]
      simp [hOrtho]
    rw [hCoord]
    have hAlg : (n : ℝ) * (⟪b j, θ⟫ + (Real.sqrt (n : ℝ))⁻¹ * z j) ^ 2 =
        (Real.sqrt (n : ℝ) * ⟪b j, θ⟫ + z j) ^ 2 := by
      have hSq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      calc
        (n : ℝ) * (⟪b j, θ⟫ + (Real.sqrt (n : ℝ))⁻¹ * z j) ^ 2
          = (Real.sqrt (n : ℝ)) ^ 2 * (⟪b j, θ⟫ + (Real.sqrt (n : ℝ))⁻¹ * z j) ^ 2 := by rw [hSq]
        _ = (Real.sqrt (n : ℝ) * (⟪b j, θ⟫ + (Real.sqrt (n : ℝ))⁻¹ * z j)) ^ 2 := by rw [← mul_pow]
        _ = (Real.sqrt (n : ℝ) * ⟪b j, θ⟫ + z j) ^ 2 := by
            congr 1
            field_simp [hSqrtNe]
    rw [← mul_assoc, mul_comm (n : ℝ) (lam j), mul_assoc, hAlg]
  have hComp : (quadStat n B ∘ Φ) = ∑ j : Fin d, fun z : Fin d → ℝ ↦ X j (z j) := by
    ext z
    simp only [Function.comp_apply, Finset.sum_apply]
    exact hCompApp z
  have hX_moments : ∀ j : Fin d,
      MemLp (X j) 2 (gaussianReal 0 1) ∧
      (∫ y, X j y ∂gaussianReal 0 1 = lam j + (n : ℝ) * (lam j * ⟪b j, θ⟫ ^ 2)) ∧
      variance (X j) (gaussianReal 0 1) =
        2 * lam j ^ 2 + 4 * (n : ℝ) * (lam j ^ 2 * ⟪b j, θ⟫ ^ 2) := by
    intro j
    obtain ⟨hMem, hM, hV⟩ := gaussianReal_one_moments (a j)
    have ha_sq : a j ^ 2 = (n : ℝ) * ⟪b j, θ⟫ ^ 2 := by
      dsimp only [a]
      rw [mul_pow, Real.sq_sqrt hn_pos.le]
    refine ⟨hMem.const_mul (lam j), ?_, ?_⟩
    · dsimp only [X]
      rw [integral_const_mul, hM, ha_sq]
      ring
    · dsimp only [X]
      rw [variance_const_mul, hV, ha_sq]
      ring
  constructor
  · rw [hLaw, integral_map hΦ_meas.aemeasurable (measurable_quadStat n B).aestronglyMeasurable]
    simp_rw [hCompApp]
    rw [integral_finset_sum_fun ν Finset.univ (f := fun j x ↦ X j (x j)) fun j _ ↦
      ((hX_moments j).1.comp_measurePreserving (measurePreserving_eval _ j)).integrable
        one_le_two]
    have hCoordInt : ∀ j : Fin d,
        ∫ z : Fin d → ℝ, X j (z j) ∂ν = ∫ y, X j y ∂gaussianReal 0 1 := by
      intro j
      have hPres := measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) j
      have hMap := integral_map (μ := ν) (φ := Function.eval j)
        (measurable_pi_apply j).aemeasurable (f := X j)
        (by dsimp only [ν]; rw [hPres.map_eq]; exact (hX_moments j).1.aestronglyMeasurable)
      dsimp only [ν] at hMap ⊢
      rw [hPres.map_eq] at hMap
      exact hMap.symm
    have hSumMean : (∑ j : Fin d, ∫ z : Fin d → ℝ, X j (z j) ∂ν) =
        ∑ j : Fin d, (lam j + (n : ℝ) * (lam j * ⟪b j, θ⟫ ^ 2)) :=
      Finset.sum_congr rfl fun j _ ↦ (hCoordInt j).trans (hX_moments j).2.1
    rw [hSumMean, Finset.sum_add_distrib, ← Finset.mul_sum, ← hTrace1, ← hQuadSpectral θ]
  · rw [hLaw, variance_map (measurable_quadStat n B).aemeasurable hΦ_meas.aemeasurable, hComp]
    rw [variance_sum_pi (fun j ↦ (hX_moments j).1)]
    have hSumVar : (∑ j : Fin d, variance (X j) (gaussianReal 0 1)) =
        ∑ j : Fin d, (2 * lam j ^ 2 + 4 * (n : ℝ) * (lam j ^ 2 * ⟪b j, θ⟫ ^ 2)) :=
      Finset.sum_congr rfl fun j _ ↦ (hX_moments j).2.2
    rw [hSumVar, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hTrace2,
      ← hQuadSqSpectral θ]

/-- Every quadratic quantile test under $P_0$ is valid at level $\alpha \in (0, 1)$. -/
theorem quadStat_quantileTest_isValidTest {d : ℕ} (n : ℕ) (B : Matrix (Fin d) (Fin d) ℝ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsValidTest α {nullSeqMeasure d n} (quantileTest {nullSeqMeasure d n} (quadStat n B) α) := by
  refine quantileTest_isValidTest (measurable_quadStat n B) hα0 hα1 ?_ ?_
  · rintro P rfl
    infer_instance
  · rw [Set.image_singleton]
    exact bddAbove_singleton

/-- Master power theorem for positive-semidefinite quadratic Gaussian tests: if $B \succeq 0$,
$\|B\|_{\mathrm{op}} \le 1$, $\mathrm{Tr}(B^2) \ge 1$, every $\theta \in S$ satisfies
$\langle \theta, B \theta \rangle \ge q > 0$, and
$n q \ge C_{\mathrm{quad}}(\alpha, \beta) \sqrt{\mathrm{Tr}(B^2)}$, then the quantile test of
`quadStat n B` has worst-case type-II error $\le \beta$ across $\{P_\theta : \theta \in S\}$. -/
theorem quadStat_quantileTest_worstCaseTypeIIError_le {d n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.PosSemidef) (hNorm : ‖B‖ ≤ 1) (hTr : 1 ≤ (B * B).trace)
    {α β q : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hq : 0 < q)
    (hLower : ∀ θ ∈ S, q ≤ ⟪θ, B.toEuclideanLin θ⟫)
    (hn : quadPowerConst α β * Real.sqrt ((B * B).trace) ≤ (n : ℝ) * q) :
    worstCaseTypeIIError (gaussianSeqMeasure d n '' S)
      (quantileTest {nullSeqMeasure d n} (quadStat n B) α) ≤ β := by
  set D := (B * B).trace
  have hSqrtD_ge_one : 1 ≤ Real.sqrt D := Real.one_le_sqrt.mpr hTr
  have hn_pos : 0 < n := by
    have hPosLhs : 0 < quadPowerConst α β * Real.sqrt D :=
      mul_pos (quadPowerConst_pos hα0 hβ) (lt_of_lt_of_le zero_lt_one hSqrtD_ge_one)
    have hPosRhs : 0 < (n : ℝ) * q := lt_of_lt_of_le hPosLhs hn
    have hn_real : (0 : ℝ) < n := pos_of_mul_pos_left hPosRhs hq.le
    exact Nat.cast_pos.mp hn_real
  have hHerm : B.IsHermitian := hB.isHermitian
  have hDomQuad : ∀ θ : EuclideanSpace ℝ (Fin d),
      0 ≤ ⟪θ, (B * B).toEuclideanLin θ⟫ ∧
        ⟪θ, (B * B).toEuclideanLin θ⟫ ≤ ⟪θ, B.toEuclideanLin θ⟫ := by
    intro θ
    set b := hHerm.eigenvectorBasis
    set lam := hHerm.eigenvalues
    have h1 : ⟪θ, B.toEuclideanLin θ⟫ = ∑ j : Fin d, lam j * ⟪b j, θ⟫ ^ 2 := by
      conv_lhs => rw [← b.sum_repr' θ]
      simpa [b, lam, Real.norm_eq_abs, sq_abs] using
        hHerm.inner_toEuclideanLin_sum_smul_eigenvectorBasis (fun j ↦ ⟪b j, θ⟫)
    have h2 : ⟪θ, (B * B).toEuclideanLin θ⟫ = ∑ j : Fin d, lam j ^ 2 * ⟪b j, θ⟫ ^ 2 :=
      quad_mul_self_spectral hHerm θ
    rw [h1, h2]
    refine ⟨Finset.sum_nonneg fun j _ ↦ by positivity, Finset.sum_le_sum fun j _ ↦ ?_⟩
    have hLam0 : 0 ≤ lam j := hB.eigenvalues_nonneg j
    have hLam1 : lam j ≤ 1 := by
      have hAbs : |lam j| ≤ ‖B‖ := by
        rw [hHerm.l2_opNorm_eq_norm_eigenvalues]
        exact norm_le_pi_norm hHerm.eigenvalues j
      exact (le_abs_self (lam j)).trans (hAbs.trans hNorm)
    have hSqLe : lam j ^ 2 ≤ lam j := by nlinarith
    exact mul_le_mul_of_nonneg_right hSqLe (sq_nonneg _)
  set M := B.trace + Real.sqrt (2 * D / α)
  have hPow := quantileTest_isPowerfulTest_of_moment_cond
    (P₀ := {nullSeqMeasure d n}) (P₁ := gaussianSeqMeasure d n '' S)
    (Set.singleton_nonempty (nullSeqMeasure d n)) (measurable_quadStat n B)
    (M := M) hα0 hα1 hβ
    (fun P hP ↦ by
      rcases Set.mem_singleton_iff.mp hP with rfl
      refine ⟨inferInstance, ?_, ?_⟩
      · rw [nullSeqMeasure_def]; exact memLp_quadStat B 0
      · obtain ⟨hMean0, hVar0⟩ := quadStat_mean_and_variance hn_pos hHerm 0
        rw [nullSeqMeasure_def, hMean0, hVar0]
        simp [M, D])
    (fun P hP ↦ by
      rcases hP with ⟨θ, hθS, rfl⟩
      obtain ⟨hMean, hVar⟩ := quadStat_mean_and_variance hn_pos hHerm θ
      obtain ⟨hSqNonneg, hSqLe⟩ := hDomQuad θ
      set u := (n : ℝ) * ⟪θ, B.toEuclideanLin θ⟫
      have hu_ge : (n : ℝ) * q ≤ u :=
        mul_le_mul_of_nonneg_left (hLower θ hθS) (Nat.cast_nonneg n)
      have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_ge
      refine ⟨inferInstance, memLp_quadStat B θ, ?_, fun hV0 ↦ ?_⟩
      · rw [hMean, hVar]
        have hVarUpper : (2 * D + 4 * (n : ℝ) * ⟪θ, (B * B).toEuclideanLin θ⟫) / β ≤
            2 * D / β + 4 * u / β := by
          rw [← add_div]
          have h4Le : 4 * (n : ℝ) * ⟪θ, (B * B).toEuclideanLin θ⟫ ≤ 4 * u := by
            have hMul := mul_le_mul_of_nonneg_left hSqLe (by positivity : (0 : ℝ) ≤ 4 * n)
            simpa only [u, mul_assoc] using hMul
          exact div_le_div_of_nonneg_right (by linarith) hβ.le
        have hSqrtAdd : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
            Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
          intro x y hx hy
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          have hProd : 0 ≤ 2 * Real.sqrt x * Real.sqrt y := by positivity
          calc
            x + y = (Real.sqrt x) ^ 2 + (Real.sqrt y) ^ 2 := by
              rw [Real.sq_sqrt hx, Real.sq_sqrt hy]
            _ ≤ (Real.sqrt x + Real.sqrt y) ^ 2 := by nlinarith
        have hSqrtSplit :
            Real.sqrt ((2 * D + 4 * (n : ℝ) * ⟪θ, (B * B).toEuclideanLin θ⟫) / β) ≤
              Real.sqrt (2 * D / β) + 2 * Real.sqrt (u / β) := by
          calc
            Real.sqrt ((2 * D + 4 * (n : ℝ) * ⟪θ, (B * B).toEuclideanLin θ⟫) / β)
              ≤ Real.sqrt (2 * D / β + 4 * u / β) := Real.sqrt_le_sqrt hVarUpper
            _ ≤ Real.sqrt (2 * D / β) + Real.sqrt (4 * u / β) :=
                hSqrtAdd _ _ (by positivity) (by positivity)
            _ = Real.sqrt (2 * D / β) + 2 * Real.sqrt (u / β) := by
                congr 1
                have h4 : 4 * u / β = 4 * (u / β) := by ring
                have hSqrt4 : Real.sqrt 4 = 2 := by
                  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
                rw [h4, Real.sqrt_mul (by positivity), hSqrt4]
        have hHalf1 : Real.sqrt (2 * D / α) + Real.sqrt (2 * D / β) ≤ u / 2 := by
          have hC1 : 2 * (Real.sqrt (2 / α) + Real.sqrt (2 / β)) ≤ quadPowerConst α β :=
            le_max_left _ _
          have hMul : 2 * (Real.sqrt (2 / α) + Real.sqrt (2 / β)) * Real.sqrt D ≤ u :=
            (mul_le_mul_of_nonneg_right hC1 (Real.sqrt_nonneg D)).trans (hn.trans hu_ge)
          have hSplitD : ∀ r > 0, Real.sqrt (2 * D / r) = Real.sqrt (2 / r) * Real.sqrt D := by
            intro r hr
            have hEq : 2 * D / r = (2 / r) * D := by ring
            rw [hEq, Real.sqrt_mul (by positivity)]
          rw [hSplitD α hα0, hSplitD β hβ]
          linarith
        have hHalf2 : 2 * Real.sqrt (u / β) ≤ u / 2 := by
          have hC2 : 16 / β ≤ quadPowerConst α β := le_max_right _ _
          have h16 : 16 / β ≤ u := by
            calc
              16 / β = (16 / β) * 1 := (mul_one _).symm
              _ ≤ quadPowerConst α β * Real.sqrt D :=
                  mul_le_mul hC2 hSqrtD_ge_one zero_le_one (quadPowerConst_pos hα0 hβ).le
              _ ≤ u := hn.trans hu_ge
          have hSq : (2 * Real.sqrt (u / β)) ^ 2 ≤ (u / 2) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
            have hMulU := mul_le_mul_of_nonneg_right h16 hu_pos.le
            have hEqL : 16 / β * u = 4 * (4 * (u / β)) := by ring
            linarith
          have hSqrtLe := Real.sqrt_le_sqrt hSq
          rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hSqrtLe
        dsimp only [M, u] at *
        linarith
      · rw [hVar] at hV0
        have hPosVar : 0 < 2 * D + 4 * (n : ℝ) * ⟪θ, (B * B).toEuclideanLin θ⟫ := by
          have : 0 ≤ 4 * (n : ℝ) * ⟪θ, (B * B).toEuclideanLin θ⟫ :=
            mul_nonneg (by positivity) hSqNonneg
          linarith
        linarith)
  exact (isPowerfulTest_iff.mp hPow.1).2

end Papers.arxiv_2608_10155
