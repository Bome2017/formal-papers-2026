module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Vävinggren, Francis Bach,
   André M. H. Teixeira, Dave Zachariah, and Antônio H. Ribeiro, "A Robust Optimization
   Approach to Sparse Principal Component Analysis", arXiv:2606.03553 (v1),
   https://arxiv.org/abs/2606.03553.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.Probability.Concentration.HansonWright.Basic
public import PaperLib.Probability.Concentration.SubGamma
public import Papers.arxiv_2606_03553.SpikedModel
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spiked Covariance Gap Concentration and High-Probability Proposition 6 (`arXiv:2606.03553v1`)

This module formalizes the stochastic covariance-gap concentration analysis from Appendix B.6
("Rates mentioned in the remark") and the resulting high-probability estimation error corollary for
Proposition 6 in David Vävinggren, Francis Bach, André M. H. Teixeira, Dave Zachariah, and
Antônio H. Ribeiro, *A Robust Optimization Approach to Sparse Principal Component Analysis*
(`arXiv:2606.03553v1`).

## Main declarations

* `spikedCrossVec`, `spikedNoiseMatrix`, `empiricalCovMatrix_spikedDataMatrix_eq`,
  `spikedCovMatrix_sub_empiricalCovMatrix_eq`,
  `matrixMaxNorm_spikedCovMatrix_sub_empiricalCovMatrix_le`: exact algebraic decomposition of
  $\Sigma_* - \widehat{\Sigma}$ under the generative spiked model and the three-term triangle
  inequality `(*) + (**) + (***)`.
* `hasTwoSidedSubGammaMGF_mul_of_indep_gaussianReal`, `measureReal_sum_mul_gaussianReal_ge_le`:
  exact MGF calculation $\mathbb{E}[e^{t X Y}] = (1 - t^2)^{-1/2}$ giving two-sided sub-gamma
  parameters `(1, 1)` for products of independent standard Gaussians and the two-regime
  Bernstein tail bound (`c = 1/4`).
* `hasLaw_sum_sq_spikedZ`, `hasTwoSidedSubGammaMGF_sum_sq_sub_spikedZ`,
  `measureReal_abs_mean_sq_sub_one_ge_le`, `measureReal_spiked_rankOne_term_le`,
  `measureReal_spiked_rankOne_term_quantile_le`: term `(*)` chi-squared concentration.
* `measureReal_abs_spikedCrossVec_ge_le`, `measureReal_spiked_cross_term_le`:
  term `(**)` cross-product Gaussian sub-exponential concentration with union bound over `Fin d`.
* `measureReal_abs_noiseCov_sub_one_entry_le`, `measureReal_spiked_noise_term_le`:
  term `(***)` empirical noise covariance concentration with union bound over `Fin d × Fin d`.
* `measureReal_matrixMaxNorm_spikedCov_sub_empiricalCov_le`, `spikedCovConcConst`,
  `measureReal_matrixMaxNorm_spikedCov_sub_empiricalCov_sqrt_log_le`:
  combined `1 - 6\gamma` concentration rate and explicit $\mathcal{O}(\sqrt{\ln d / n})$ bound.
* `measureReal_advPCA_spiked_estimation_error_high_prob`,
  `measureReal_advPCA_spiked_estimation_error_high_prob_selector`,
  `exists_nontrivial_spikedConcentration_witness`:
  high-probability (`1 - 8\gamma`) Proposition 6 corollary and canonical nontrivial witness.

## Source correspondence

Corresponds to `main_preprint.tex` (`arXiv:2606.03553v1`),
Section 6 (Proposition 6 Remark, line 486) and Appendix B.6 (lines 1351--1498):
* Covariance-gap decomposition and triangle bound (lines 1359--1374): `spikedCrossVec`,
  `spikedNoiseMatrix`, `empiricalCovMatrix_spikedDataMatrix_eq`,
  `spikedCovMatrix_sub_empiricalCovMatrix_eq`,
  `matrixMaxNorm_spikedCovMatrix_sub_empiricalCovMatrix_le`.
* Term `(*)` chi-squared concentration (lines 1375--1397): `hasLaw_sum_sq_spikedZ`,
  `hasTwoSidedSubGammaMGF_sum_sq_sub_spikedZ`, `measureReal_abs_mean_sq_sub_one_ge_le`,
  `measureReal_spiked_rankOne_term_le`, `measureReal_spiked_rankOne_term_quantile_le`.
* Term `(**)` cross-product Bernstein union bound (lines 1399--1458):
  `hasTwoSidedSubGammaMGF_mul_of_indep_gaussianReal`, `measureReal_sum_mul_gaussianReal_ge_le`,
  `measureReal_abs_spikedCrossVec_ge_le`, `measureReal_spiked_cross_term_le`.
* Term `(***)` noise-matrix union bound (lines 1460--1489):
  `measureReal_abs_noiseCov_sub_one_entry_le`, `measureReal_spiked_noise_term_le`.
* Combined $\mathcal{O}(\sqrt{\ln d / n})$ rate and high-probability Proposition 6 corollary
  (lines 486 and 1491--1496): `measureReal_matrixMaxNorm_spikedCov_sub_empiricalCov_le`,
  `spikedCovConcConst`, `measureReal_matrixMaxNorm_spikedCov_sub_empiricalCov_sqrt_log_le`,
  `measureReal_advPCA_spiked_estimation_error_high_prob`,
  `measureReal_advPCA_spiked_estimation_error_high_prob_selector`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix NNReal

namespace Papers.arxiv_2606_03553

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### 1. Exact covariance-gap decomposition and triangle inequality -/

/-- Empirical sample cross-average vector $\frac{1}{n} \sum_{i=1}^n z_i w_i \in \mathbb{R}^d$. -/
def spikedCrossVec {Ω' : Type*} {n d : ℕ} (z : Fin n → Ω' → ℝ)
    (w : Fin n → Fin d → Ω' → ℝ) (ω : Ω') : Fin d → ℝ :=
  fun j ↦ (1 / (n : ℝ)) * ∑ i : Fin n, z i ω * w i j ω

/-- Definitional equality for `spikedCrossVec`. -/
lemma spikedCrossVec_def {Ω' : Type*} {n d : ℕ} (z : Fin n → Ω' → ℝ)
    (w : Fin n → Fin d → Ω' → ℝ) (ω : Ω') :
    spikedCrossVec z w ω = fun j ↦ (1 / (n : ℝ)) * ∑ i : Fin n, z i ω * w i j ω := by rfl

/-- Coordinate evaluation of `spikedCrossVec`. -/
@[simp] lemma spikedCrossVec_apply {Ω' : Type*} {n d : ℕ} (z : Fin n → Ω' → ℝ)
    (w : Fin n → Fin d → Ω' → ℝ) (ω : Ω') (j : Fin d) :
    spikedCrossVec z w ω j = (1 / (n : ℝ)) * ∑ i : Fin n, z i ω * w i j ω := by rfl

/-- Empirical isotropic noise matrix $W \in \mathbb{R}^{n \times d}$ with $(i,j)$-entry
$w_{ij}(\omega)$. -/
def spikedNoiseMatrix {Ω' : Type*} {n d : ℕ} (w : Fin n → Fin d → Ω' → ℝ) (ω : Ω') :
    Matrix (Fin n) (Fin d) ℝ :=
  Matrix.of fun i j ↦ w i j ω

/-- Definitional equality for `spikedNoiseMatrix`. -/
lemma spikedNoiseMatrix_def {Ω' : Type*} {n d : ℕ} (w : Fin n → Fin d → Ω' → ℝ) (ω : Ω') :
    spikedNoiseMatrix w ω = Matrix.of fun i j ↦ w i j ω := by rfl

/-- Entrywise evaluation of `spikedNoiseMatrix`. -/
@[simp] lemma spikedNoiseMatrix_apply {Ω' : Type*} {n d : ℕ} (w : Fin n → Fin d → Ω' → ℝ)
    (ω : Ω') (i : Fin n) (j : Fin d) : spikedNoiseMatrix w ω i j = w i j ω := by rfl

private lemma matrixMaxNorm_one_sub {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    matrixMaxNorm (1 - M) = matrixMaxNorm (M - 1) := by
  rw [show (1 : Matrix (Fin m) (Fin m) ℝ) - M = -(M - 1) by abel, matrixMaxNorm_neg]

private lemma measureReal_iUnion_finset_le {ι : Type*}
    (s : Finset ι) (E : ι → Set Ω) : P.real (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, P.real (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (measureReal_union_le _ _).trans (add_le_add le_rfl ih)

private lemma measureReal_iUnion_le {ι : Type*} [Fintype ι]
    (E : ι → Set Ω) : P.real (⋃ i : ι, E i) ≤ ∑ i : ι, P.real (E i) := by
  rw [show (⋃ i : ι, E i) = ⋃ i ∈ (Finset.univ : Finset ι), E i by simp]
  exact measureReal_iUnion_finset_le Finset.univ E

private lemma one_sub_measureReal_le_compl [IsProbabilityMeasure P] (U : Set Ω) :
    1 - P.real U ≤ P.real Uᶜ := by
  have huniv : P.real (U ∪ Uᶜ) = 1 := by simp
  have hle := measureReal_union_le (μ := P) U Uᶜ
  rw [huniv] at hle
  linarith

private lemma measureReal_compl_le_of_le [IsProbabilityMeasure P] {U : Set Ω}
    (hU : NullMeasurableSet U P) {a : ℝ} (ha : 1 - a ≤ P.real U) : P.real Uᶜ ≤ a := by
  rw [probReal_compl_eq_one_sub₀ hU]; linarith

/-- **Exact expansion of `empiricalCovMatrix (spikedDataMatrix τ βStar z w ω)`.** For `τ ≥ 0`,
$\widehat{\Sigma}$ decomposes into rank-1 signal, cross terms, and noise covariance. -/
theorem empiricalCovMatrix_spikedDataMatrix_eq {Ω' : Type*} {n d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (βStar : Fin d → ℝ) (z : Fin n → Ω' → ℝ) (w : Fin n → Fin d → Ω' → ℝ) (ω : Ω') :
    empiricalCovMatrix (spikedDataMatrix τ βStar z w ω) =
      (τ * ((1 / (n : ℝ)) * ∑ i : Fin n, z i ω ^ 2)) • Matrix.vecMulVec βStar βStar +
        √τ • Matrix.vecMulVec βStar (spikedCrossVec z w ω) +
        (√τ • Matrix.vecMulVec βStar (spikedCrossVec z w ω))ᵀ +
        empiricalCovMatrix (spikedNoiseMatrix w ω) := by
  ext j k
  simp only [empiricalCovMatrix_apply, spikedDataMatrix_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    spikedCrossVec_apply, spikedNoiseMatrix_apply]
  have hsum : (∑ i : Fin n, (√τ * (z i ω * βStar j) + w i j ω) *
      (√τ * (z i ω * βStar k) + w i k ω)) =
      (√τ ^ 2 * (βStar j * βStar k)) * ∑ i : Fin n, z i ω ^ 2 +
        √τ * βStar j * ∑ i : Fin n, z i ω * w i k ω +
        √τ * βStar k * ∑ i : Fin n, z i ω * w i j ω +
        ∑ i : Fin n, w i j ω * w i k ω := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum, Real.sq_sqrt hτ]; ring

/-- **Exact decomposition of $\Sigma_* - \widehat{\Sigma}$ under the spiked model.** For
$n > 0$ and $\tau \ge 0$, $\Sigma_* - \widehat{\Sigma}$ splits into the scalar signal-norm gap,
two symmetric cross-product rank-1 terms, and $I_d - \frac{1}{n} W^\top W$. -/
theorem spikedCovMatrix_sub_empiricalCovMatrix_eq {Ω' : Type*} {n d : ℕ} (hn : 0 < n) {τ : ℝ}
    (hτ : 0 ≤ τ) (βStar : Fin d → ℝ) (z : Fin n → Ω' → ℝ) (w : Fin n → Fin d → Ω' → ℝ)
    (ω : Ω') :
    spikedCovMatrix τ βStar - empiricalCovMatrix (spikedDataMatrix τ βStar z w ω) =
      -(τ * ((1 / (n : ℝ)) * ∑ i : Fin n, z i ω ^ 2 - 1)) • Matrix.vecMulVec βStar βStar -
        √τ • Matrix.vecMulVec (spikedCrossVec z w ω) βStar -
        (√τ • Matrix.vecMulVec (spikedCrossVec z w ω) βStar)ᵀ +
        (1 - empiricalCovMatrix (spikedNoiseMatrix w ω)) := by
  have _ := hn
  rw [empiricalCovMatrix_spikedDataMatrix_eq hτ βStar z w ω, spikedCovMatrix_def]
  ext j k
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, mul_comm (βStar k) (spikedCrossVec z w ω j)]
  ring

/-- **Three-term $\ell_\infty$ covariance-gap triangle inequality (`(*) + (**) + (***)`).** For
$n > 0$ and $\tau \ge 0$,
$\|\Sigma_* - \widehat{\Sigma}\|_\infty \le \tau |n^{-1}\sum z_i^2 - 1| \|\beta_*\|_\infty^2 +
2\sqrt{\tau}\|\beta_*\|_\infty \|n^{-1}\sum z_i w_i\|_\infty +
\|n^{-1} W^\top W - I_d\|_\infty$. -/
theorem matrixMaxNorm_spikedCovMatrix_sub_empiricalCovMatrix_le {Ω' : Type*} {n d : ℕ} (hn : 0 < n)
    {τ : ℝ} (hτ : 0 ≤ τ) (βStar : Fin d → ℝ) (z : Fin n → Ω' → ℝ) (w : Fin n → Fin d → Ω' → ℝ)
    (ω : Ω') :
    matrixMaxNorm (spikedCovMatrix τ βStar -
        empiricalCovMatrix (spikedDataMatrix τ βStar z w ω)) ≤
      τ * |(1 / (n : ℝ)) * ∑ i : Fin n, z i ω ^ 2 - 1| * lInfVecNorm βStar ^ 2 +
        2 * √τ * lInfVecNorm βStar * lInfVecNorm (spikedCrossVec z w ω) +
        matrixMaxNorm (empiricalCovMatrix (spikedNoiseMatrix w ω) - 1) := by
  let M1 : Matrix (Fin d) (Fin d) ℝ :=
    (-(τ * ((1 / (n : ℝ)) * ∑ i : Fin n, z i ω ^ 2 - 1))) • Matrix.vecMulVec βStar βStar
  let M2 : Matrix (Fin d) (Fin d) ℝ := √τ • Matrix.vecMulVec (spikedCrossVec z w ω) βStar
  let M3 : Matrix (Fin d) (Fin d) ℝ := 1 - empiricalCovMatrix (spikedNoiseMatrix w ω)
  have heq : spikedCovMatrix τ βStar -
      empiricalCovMatrix (spikedDataMatrix τ βStar z w ω) = M1 - M2 - M2ᵀ + M3 := by
    simpa [M1, M2, M3, neg_smul] using
      spikedCovMatrix_sub_empiricalCovMatrix_eq hn hτ βStar z w ω
  rw [heq]
  have htri : matrixMaxNorm (M1 - M2 - M2ᵀ + M3) ≤
      matrixMaxNorm M1 + 2 * matrixMaxNorm M2 + matrixMaxNorm M3 := by
    have h1 := matrixMaxNorm_add_le (M1 - M2 - M2ᵀ) M3
    have h2 := matrixMaxNorm_sub_le (M1 - M2) M2ᵀ
    have h3 := matrixMaxNorm_sub_le M1 M2
    rw [matrixMaxNorm_transpose] at h2
    linarith
  have hM1 : matrixMaxNorm M1 =
      τ * |(1 / (n : ℝ)) * ∑ i : Fin n, z i ω ^ 2 - 1| * lInfVecNorm βStar ^ 2 := by
    rw [show M1 = (-(τ * ((1 / (n : ℝ)) * ∑ i : Fin n, z i ω ^ 2 - 1))) •
        Matrix.vecMulVec βStar βStar from rfl,
      matrixMaxNorm_smul, abs_neg, abs_mul, abs_of_nonneg hτ, matrixMaxNorm_vecMulVec_self]
  have hM2 : matrixMaxNorm M2 =
      √τ * lInfVecNorm βStar * lInfVecNorm (spikedCrossVec z w ω) := by
    rw [show M2 = √τ • Matrix.vecMulVec (spikedCrossVec z w ω) βStar from rfl,
      matrixMaxNorm_smul, abs_of_nonneg (Real.sqrt_nonneg τ), matrixMaxNorm_vecMulVec]
    ring
  have hM3 : matrixMaxNorm M3 = matrixMaxNorm (empiricalCovMatrix (spikedNoiseMatrix w ω) - 1) :=
    matrixMaxNorm_one_sub _
  rw [hM1, hM2, hM3] at htri
  linarith

/-! ### 2. Product-Gaussian sub-gamma MGF and Bernstein concentration -/

private lemma isProbabilityMeasure_of_hasLaw' {X : Ω → ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hX : HasLaw X μ P) : IsProbabilityMeasure P := ⟨by
  rw [show (Set.univ : Set Ω) = X ⁻¹' Set.univ from rfl,
    ← Measure.map_apply_of_aemeasurable hX.aemeasurable MeasurableSet.univ, hX.map_eq]
  exact measure_univ⟩

/-- **Two-sided sub-gamma MGF for products of independent standard Gaussians.** If `X` and `Y`
are independent `gaussianReal 0 1` random variables under `P`, then for `|t| < 1`,
$\mathbb{E}[\exp(t X Y)] = (1 - t^2)^{-1/2} \le \exp(t^2 / (2(1 - |t|)))$, yielding
`HasTwoSidedSubGammaMGF (fun ω ↦ X ω * Y ω) 1 1 P`. -/
theorem hasTwoSidedSubGammaMGF_mul_of_indep_gaussianReal {X Y : Ω → ℝ} (hind : X ⟂ᵢ[P] Y)
    (hX : HasLaw X (gaussianReal 0 1) P) (hY : HasLaw Y (gaussianReal 0 1) P) :
    HasTwoSidedSubGammaMGF (fun ω ↦ X ω * Y ω) 1 1 P := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw' hX
  let μ0 : Measure ℝ := gaussianReal 0 1
  have hprod : P.map (fun ω ↦ (X ω, Y ω)) = μ0.prod μ0 := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hind,
      hX.map_eq, hY.map_eq]
  have haeXY : AEMeasurable (fun ω ↦ (X ω, Y ω)) P := hX.aemeasurable.prodMk hY.aemeasurable
  rw [hasTwoSidedSubGammaMGF_iff_abs]
  have hint_prod : ∀ t : ℝ, |t| < 1 →
      Integrable (fun p : ℝ × ℝ ↦ Real.exp (t * (p.1 * p.2))) (μ0.prod μ0) := fun t ht ↦ by
    have ht2 : t ^ 2 < 1 := by
      have : |t| ^ 2 < 1 ^ 2 := by gcongr
      simpa [sq_abs] using this
    rw [integrable_prod_iff' (by fun_prop)]
    refine ⟨Filter.Eventually.of_forall fun y ↦ ?_, ?_⟩
    · have hxy : (fun x : ℝ ↦ Real.exp (t * (x * y))) = fun x : ℝ ↦ Real.exp ((t * y) * x) :=
        funext fun x ↦ by congr 1; ring
      rw [hxy]
      exact integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (t * y)
    · have hinner : (fun y : ℝ ↦ ∫ x : ℝ, ‖Real.exp (t * (x * y))‖ ∂μ0) =
          fun y : ℝ ↦ Real.exp (1 * ((t ^ 2 / 2) * y ^ 2)) := funext fun y ↦ by
        simp_rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
          show ∀ x, t * (x * y) = (t * y) * x by intro x; ring]
        change mgf id μ0 (t * y) = _
        rw [mgf_id_gaussianReal]
        simp only [zero_mul, zero_add, NNReal.coe_one, one_mul]
        congr 1; ring
      rw [hinner]
      exact (TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff
        (t ^ 2 / 2) 1).mpr (by linarith)
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have ht1 : |t| < 1 := by push_cast at ht; linarith
    have hcont : Continuous fun p : ℝ × ℝ ↦ Real.exp (t * (p.1 * p.2)) := by fun_prop
    exact (integrable_map_measure hcont.aestronglyMeasurable haeXY).mp
      (hprod.symm ▸ hint_prod t ht1)
  · have ht1 : |t| < 1 := by push_cast at ht; linarith
    have ht2 : t ^ 2 < 1 := by
      have : |t| ^ 2 < 1 ^ 2 := by gcongr
      simpa [sq_abs] using this
    have h1t2 : 0 < 1 - t ^ 2 := sub_pos.mpr ht2
    have h1ab : 0 < 1 - |t| := sub_pos.mpr ht1
    have hmgf_eq : mgf (fun ω ↦ X ω * Y ω) P t = (1 - t ^ 2) ^ (-1 / 2 : ℝ) := by
      have hcont : Continuous fun p : ℝ × ℝ ↦ Real.exp (t * (p.1 * p.2)) := by fun_prop
      change ∫ ω, (fun p : ℝ × ℝ ↦ Real.exp (t * (p.1 * p.2))) (X ω, Y ω) ∂P = _
      rw [← integral_map haeXY hcont.aestronglyMeasurable, hprod,
        integral_prod_symm _ (hint_prod t ht1)]
      have hinner : (fun y : ℝ ↦ ∫ x : ℝ, Real.exp (t * (x * y)) ∂μ0) =
          fun y : ℝ ↦ Real.exp (1 * ((t ^ 2 / 2) * y ^ 2)) := funext fun y ↦ by
        simp_rw [show ∀ x, t * (x * y) = (t * y) * x by intro x; ring]
        change mgf id μ0 (t * y) = _
        rw [mgf_id_gaussianReal]
        simp only [zero_mul, zero_add, NNReal.coe_one, one_mul]
        congr 1; ring
      simp_rw [hinner]
      change mgf (fun y ↦ (t ^ 2 / 2) * y ^ 2) μ0 1 = _
      rw [TauCeti.Probability.mgf_mul_sq_gaussianReal (by linarith)]
      congr 1; ring
    rw [hmgf_eq, Real.rpow_def_of_pos h1t2,
      show Real.log (1 - t ^ 2) * (-1 / 2 : ℝ) = (1 / 2 : ℝ) * Real.log ((1 - t ^ 2)⁻¹) by
        rw [Real.log_inv]; ring]
    refine Real.exp_le_exp.mpr ?_
    have hlog : Real.log ((1 - t ^ 2)⁻¹) ≤ (1 - t ^ 2)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr h1t2)
    have hinv_sub : (1 - t ^ 2)⁻¹ - 1 = t ^ 2 / (1 - t ^ 2) := by
      field_simp [h1t2.ne']; ring
    have hden : 1 - |t| ≤ 1 - t ^ 2 := by
      have hsq_le : t ^ 2 ≤ |t| := by
        rw [← sq_abs t, sq]; exact mul_le_of_le_one_right (abs_nonneg t) ht1.le
      linarith
    have hdiv_le : t ^ 2 / (1 - t ^ 2) ≤ t ^ 2 / (1 - |t|) :=
      div_le_div_of_nonneg_left (sq_nonneg t) h1ab hden
    push_cast
    calc (1 / 2 : ℝ) * Real.log ((1 - t ^ 2)⁻¹)
        ≤ (1 / 2 : ℝ) * ((1 - t ^ 2)⁻¹ - 1) := by linarith
      _ = (1 / 2 : ℝ) * (t ^ 2 / (1 - t ^ 2)) := by rw [hinv_sub]
      _ ≤ (1 / 2 : ℝ) * (t ^ 2 / (1 - |t|)) := by linarith
      _ = 1 * t ^ 2 / (2 * (1 - 1 * |t|)) := by
          rw [div_mul_div_comm, show (2 : ℝ) * (1 - |t|) = 2 * (1 - 1 * |t|) by ring]

/-- **Two-regime sub-exponential Bernstein tail bound for sums of independent product Gaussians.**
For $n > 0$ and independent mean-zero product Gaussians $X_i Y_i$ satisfying
`HasTwoSidedSubGammaMGF (fun ω ↦ X i ω * Y i ω) 1 1 P`,
$\mathbb{P}(|n^{-1/2} \sum_{i=1}^n X_i Y_i| \ge t)$ is bounded by $2 e^{-t^2 / 4}$ when
$t \le \sqrt{n}$ and by $2 e^{-t\sqrt{n} / 4}$ when $\sqrt{n} \le t$. -/
theorem measureReal_sum_mul_gaussianReal_ge_le [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {S : Fin n → Ω → ℝ} (hind : iIndepFun S P)
    (hS : ∀ i : Fin n, HasTwoSidedSubGammaMGF (S i) 1 1 P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |(1 / √(n : ℝ)) * ∑ i : Fin n, S i ω|} ≤
      if t ≤ √(n : ℝ) then 2 * Real.exp (-(1 / 4 : ℝ) * t ^ 2)
      else 2 * Real.exp (-(1 / 4 : ℝ) * t * √(n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsum_sg : HasTwoSidedSubGammaMGF (fun ω ↦ ∑ i : Fin n, S i ω) (n : ℝ≥0) 1 P := by
    have h := HasTwoSidedSubGammaMGF.sum_of_iIndepFun hind (v := fun _ ↦ (1 : ℝ≥0))
      (c := fun _ ↦ (1 : ℝ≥0)) (s := Finset.univ) fun i _ ↦ hS i
    have hsup : (Finset.univ : Finset (Fin n)).sup (fun _ ↦ (1 : ℝ≥0)) = 1 := by
      have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
      simpa using Finset.sup_const Finset.univ_nonempty (1 : ℝ≥0)
    simpa [hsup] using h
  have hset : {ω | t ≤ |(1 / √(n : ℝ)) * ∑ i : Fin n, S i ω|} =
      {ω | √(n : ℝ) * t ≤ |∑ i : Fin n, S i ω|} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hsqn_pos), one_div,
      inv_mul_eq_div, le_div_iff₀ hsqn_pos]
    constructor <;> intro h <;> linarith
  rw [hset]
  have htail := hsum_sg.measureReal_abs_ge_le (mul_nonneg hsqn_pos.le ht)
  refine htail.trans ?_
  split_ifs with hle
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
    have hden_pos : 0 < 2 * ((n : ℝ) + 1 * (√(n : ℝ) * t)) := by positivity
    have hden_le : 2 * ((n : ℝ) + 1 * (√(n : ℝ) * t)) ≤ 4 * (n : ℝ) := by
      have h1 : √(n : ℝ) * t ≤ √(n : ℝ) * √(n : ℝ) :=
        mul_le_mul_of_nonneg_left hle hsqn_pos.le
      rw [Real.mul_self_sqrt hn_pos.le] at h1
      linarith
    have hnum : (√(n : ℝ) * t) ^ 2 = (n : ℝ) * t ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hn_pos.le]
    push_cast
    rw [hnum, show -(1 / 4 : ℝ) * t ^ 2 = -(t ^ 2 / 4) by ring, neg_div, neg_le_neg_iff,
      div_le_div_iff₀ (by positivity) hden_pos]
    nlinarith
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
    have hge : √(n : ℝ) ≤ t := le_of_not_ge hle
    have hden_pos : 0 < 2 * ((n : ℝ) + 1 * (√(n : ℝ) * t)) := by positivity
    have hden_le : 2 * ((n : ℝ) + 1 * (√(n : ℝ) * t)) ≤ 4 * (√(n : ℝ) * t) := by
      have h1 : (n : ℝ) ≤ √(n : ℝ) * t := by
        calc (n : ℝ) = √(n : ℝ) * √(n : ℝ) := (Real.mul_self_sqrt hn_pos.le).symm
          _ ≤ √(n : ℝ) * t := mul_le_mul_of_nonneg_left hge hsqn_pos.le
      linarith
    have hnum : (√(n : ℝ) * t) ^ 2 = (n : ℝ) * t ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hn_pos.le]
    push_cast
    rw [hnum, show -(1 / 4 : ℝ) * t * √(n : ℝ) = -((√(n : ℝ) * t) / 4) by ring, neg_div,
      neg_le_neg_iff, div_le_div_iff₀ (by positivity) hden_pos]
    have hfac : (√(n : ℝ) * t) * (4 * (√(n : ℝ) * t)) = 4 * (n : ℝ) * t ^ 2 := by
      linear_combination 4 * t ^ 2 * Real.sq_sqrt hn_pos.le
    nlinarith [mul_nonneg hn_pos.le (sq_nonneg t)]

/-! ### 3. Concentration of terms `(*)`, `(**)`, and `(***)` -/

/-- **Chi-squared law for latent spike scores.** Under `IsSpikedGaussianMatrixDraw P z w`,
$\sum_{i=1}^n z_i^2 \sim \chi^2(n)$. -/
theorem hasLaw_sum_sq_spikedZ {n d : ℕ} {z : Fin n → Ω → ℝ} {w : Fin n → Fin d → Ω → ℝ}
    (hdraw : IsSpikedGaussianMatrixDraw P z w) :
    HasLaw (fun ω ↦ ∑ i : Fin n, z i ω ^ 2) (TauCeti.Probability.chiSquaredMeasure n) P := by
  simpa using TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian hdraw.indep_z hdraw.hasLaw_z

/-- **Two-sided sub-gamma MGF for centered $\chi^2(n)$ latent spike sum.**
$\sum_{i=1}^n (z_i^2 - 1)$ has `HasTwoSidedSubGammaMGF` with parameters `(2 * n, 2)`. -/
theorem hasTwoSidedSubGammaMGF_sum_sq_sub_spikedZ {n d : ℕ} {z : Fin n → Ω → ℝ}
    {w : Fin n → Fin d → Ω → ℝ} (hdraw : IsSpikedGaussianMatrixDraw P z w) :
    HasTwoSidedSubGammaMGF (fun ω ↦ ∑ i : Fin n, z i ω ^ 2 - (n : ℝ)) (2 * n) 2 P := by
  have hlaw := hasLaw_sum_sq_spikedZ hdraw
  have h1 := hasTwoSidedSubGammaMGF_sub_chiSquaredMeasure (n : ℝ≥0)
  simp only [NNReal.coe_natCast] at h1
  rw [← hlaw.map_eq] at h1
  simpa [Function.comp_def] using h1.of_map hlaw.aemeasurable

private lemma hasTwoSidedSubGammaMGF_sum_sq_sub_one_direct {n d : ℕ}
    [IsProbabilityMeasure P] {z : Fin n → Ω → ℝ} {w : Fin n → Fin d → Ω → ℝ}
    (hdraw : IsSpikedGaussianMatrixDraw P z w) :
    HasTwoSidedSubGammaMGF (fun ω ↦ ∑ i : Fin n, (z i ω ^ 2 - 1)) (2 * n) 2 P := by
  have hindSq : iIndepFun (fun i ω ↦ z i ω ^ 2 - 1) P :=
    hdraw.indep_z.comp (fun _ x ↦ x ^ 2 - 1) fun _ ↦ by fun_prop
  have hsum := HasTwoSidedSubGammaMGF.sum_of_iIndepFun hindSq (v := fun _ ↦ (2 : ℝ≥0))
    (c := fun _ ↦ (2 : ℝ≥0)) (s := Finset.univ)
    fun i _ ↦ hasTwoSidedSubGammaMGF_sq_sub_one_gaussianReal (hdraw.hasLaw_z i)
  have hsup : (Finset.univ : Finset (Fin n)).sup (fun _ ↦ (2 : ℝ≥0)) ≤ 2 :=
    Finset.sup_le fun _ _ ↦ le_rfl
  simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using hsum.mono le_rfl hsup

/-- **Term `(*)` sub-exponential chi-squared tail bound.** For $n > 0$ and $0 \le t \le 1$,
$\mathbb{P}(|\frac{1}{n}\sum_{i=1}^n z_i^2 - 1| \ge t) \le 2 e^{-n t^2 / 8}$. -/
theorem measureReal_abs_mean_sq_sub_one_ge_le [IsProbabilityMeasure P] {n d : ℕ} (hn : 0 < n)
    {z : Fin n → Ω → ℝ} {w : Fin n → Fin d → Ω → ℝ}
    (hdraw : IsSpikedGaussianMatrixDraw P z w) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    P.real {ω | t ≤ |(1 / (n : ℝ)) * ∑ i : Fin n, z i ω ^ 2 - 1|} ≤
      2 * Real.exp (-(n : ℝ) * t ^ 2 / 8) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsg := hasTwoSidedSubGammaMGF_sum_sq_sub_one_direct hdraw
  have hset : {ω | t ≤ |(1 / (n : ℝ)) * ∑ i : Fin n, z i ω ^ 2 - 1|} =
      {ω | (n : ℝ) * t ≤ |∑ i : Fin n, (z i ω ^ 2 - 1)|} := by
    ext ω; simp only [Set.mem_ofPred_eq, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show (1 / (n : ℝ)) * ∑ i : Fin n, z i ω ^ 2 - 1 =
        (1 / (n : ℝ)) * ((∑ i : Fin n, z i ω ^ 2) - (n : ℝ)) by field_simp [hn_pos.ne'],
      abs_mul, abs_of_pos (one_div_pos.mpr hn_pos), one_div, inv_mul_eq_div,
      le_div_iff₀ hn_pos, mul_one, mul_comm t (n : ℝ)]
  rw [hset]
  refine (hsg.measureReal_abs_ge_le (mul_nonneg hn_pos.le ht0)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
  have hden_pos : 0 < 2 * (2 * (n : ℝ) + 2 * ((n : ℝ) * t)) := by positivity
  have hden_le : 2 * (2 * (n : ℝ) + 2 * ((n : ℝ) * t)) ≤ 8 * (n : ℝ) := by nlinarith
  push_cast
  rw [show -(((n : ℝ) * t) ^ 2) / (2 * (2 * (n : ℝ) + 2 * ((n : ℝ) * t))) =
      -((n : ℝ) ^ 2 * t ^ 2 / (2 * (2 * (n : ℝ) + 2 * ((n : ℝ) * t)))) by ring,
    show -(n : ℝ) * t ^ 2 / 8 = -((n : ℝ) * t ^ 2 / 8) by ring, neg_le_neg_iff,
    div_le_div_iff₀ (by positivity) hden_pos]
  nlinarith [mul_nonneg hn_pos.le (sq_nonneg t)]

/-- **Term `(*)` high-probability bound (`1 - 2\gamma`).** For $n > 0$, $\tau \ge 0$,
$\gamma \in (0, 1/2)$, and $8 \ln(\gamma^{-1}) \le n$, with probability at least $1 - 2\gamma$,
$\tau |n^{-1} \sum_{i=1}^n z_i^2 - 1| \|\beta_*\|_\infty^2 \le
\tau \frac{2\sqrt{2}}{\sqrt{n}} \sqrt{\ln(\gamma^{-1})} \|\beta_*\|_\infty^2$. -/
theorem measureReal_spiked_rankOne_term_le [IsProbabilityMeasure P] {n d : ℕ} (hn : 0 < n)
    {τ γ : ℝ} (hτ : 0 ≤ τ) (hγ : γ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hn_large : 8 * Real.log γ⁻¹ ≤ (n : ℝ)) (βStar : Fin d → ℝ)
    {z : Fin n → Ω → ℝ} {w : Fin n → Fin d → Ω → ℝ}
    (hdraw : IsSpikedGaussianMatrixDraw P z w) :
    1 - 2 * γ ≤ P.real {ω |
      τ * |(1 / (n : ℝ)) * ∑ i : Fin n, z i ω ^ 2 - 1| * lInfVecNorm βStar ^ 2 ≤
        τ * (2 * √2 / √(n : ℝ)) * √(Real.log γ⁻¹) * lInfVecNorm βStar ^ 2} := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hγ_inv : 1 < γ⁻¹ := (one_lt_inv₀ hγ.1).mpr (by linarith [hγ.2])
  have hlog_pos : 0 < Real.log γ⁻¹ := Real.log_pos hγ_inv
  let t : ℝ := (2 * √2 / √(n : ℝ)) * √(Real.log γ⁻¹)
  have ht0 : 0 ≤ t := by positivity
  have ht_sq : t ^ 2 = 8 * Real.log γ⁻¹ / (n : ℝ) := by
    dsimp only [t]
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hn_pos.le,
      Real.sq_sqrt hlog_pos.le]
    ring
  have ht1 : t ≤ 1 := by
    rw [← abs_of_nonneg ht0, ← sq_le_one_iff_abs_le_one]
    rw [ht_sq, div_le_one hn_pos]
    exact hn_large
  have htail := measureReal_abs_mean_sq_sub_one_ge_le hn hdraw ht0 ht1
  have hexp_eq : Real.exp (-(n : ℝ) * t ^ 2 / 8) = γ := by
    rw [ht_sq, show -(n : ℝ) * (8 * Real.log γ⁻¹ / (n : ℝ)) / 8 = -Real.log γ⁻¹ by
      field_simp [hn_pos.ne'], Real.exp_neg, Real.exp_log (zero_lt_one.trans hγ_inv), inv_inv]
  rw [hexp_eq] at htail
  let E : Set Ω := {ω | t < |(1 / (n : ℝ)) * ∑ i : Fin n, z i ω ^ 2 - 1|}
  have hsubE : E ⊆ {ω | t ≤ |(1 / (n : ℝ)) * ∑ i : Fin n, z i ω ^ 2 - 1|} :=
    fun _ hω ↦ Set.mem_ofPred.mpr (le_of_lt hω)
  have hE : P.real E ≤ 2 * γ := (measureReal_mono hsubE).trans htail
  have hcompl := one_sub_measureReal_le_compl (P := P) E
  have hsub : Eᶜ ⊆ {ω | τ * |(1 / (n : ℝ)) * ∑ i : Fin n, z i ω ^ 2 - 1| *
      lInfVecNorm βStar ^ 2 ≤ τ * t * lInfVecNorm βStar ^ 2} := fun ω hω ↦ by
    have hle : |(1 / (n : ℝ)) * ∑ i : Fin n, z i ω ^ 2 - 1| ≤ t := not_lt.mp hω
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hle hτ) (sq_nonneg (lInfVecNorm βStar))
  refine (le_trans (by linarith) (hcompl.trans (measureReal_mono hsub))).trans_eq ?_
  congr 1; ext ω; simp [t, mul_assoc]

/-- **Unconditional small-`n` quantile bound for term `(*)` (`1 - 2\gamma`).** Holds for all
$n > 0$ and $\gamma \in (0, 1/2)$ without requiring $8 \ln(\gamma^{-1}) \le n$. -/
theorem measureReal_spiked_rankOne_term_quantile_le [IsProbabilityMeasure P] {n d : ℕ}
    (hn : 0 < n) {τ γ : ℝ} (hτ : 0 ≤ τ) (hγ : γ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (βStar : Fin d → ℝ) {z : Fin n → Ω → ℝ} {w : Fin n → Fin d → Ω → ℝ}
    (hdraw : IsSpikedGaussianMatrixDraw P z w) :
    1 - 2 * γ ≤ P.real {ω |
      τ * |(1 / (n : ℝ)) * ∑ i : Fin n, z i ω ^ 2 - 1| * lInfVecNorm βStar ^ 2 ≤
        τ * (2 * √(Real.log γ⁻¹ / (n : ℝ)) + 2 * Real.log γ⁻¹ / (n : ℝ)) *
          lInfVecNorm βStar ^ 2} := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hγ_inv : 1 < γ⁻¹ := (one_lt_inv₀ hγ.1).mpr (by linarith [hγ.2])
  have hlog_nn : 0 ≤ Real.log γ⁻¹ := (Real.log_pos hγ_inv).le
  have hsg := hasTwoSidedSubGammaMGF_sum_sq_sub_one_direct hdraw
  have hq := hsg.measureReal_abs_ge_quantile_le (Or.inl (by positivity : (0 : ℝ≥0) < 2 * n))
    hlog_nn
  rw [Real.exp_neg, Real.exp_log (zero_lt_one.trans hγ_inv), inv_inv] at hq
  let q : ℝ := √(2 * ((2 * n : ℝ≥0) : ℝ) * Real.log γ⁻¹) + 2 * Real.log γ⁻¹
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hq_div : q / (n : ℝ) = 2 * √(Real.log γ⁻¹ / (n : ℝ)) + 2 * Real.log γ⁻¹ / (n : ℝ) := by
    dsimp only [q]; push_cast
    rw [show 2 * (2 * (n : ℝ)) * Real.log γ⁻¹ = 4 * ((n : ℝ) ^ 2 * (Real.log γ⁻¹ / (n : ℝ))) by
      field_simp [hn_pos.ne']; ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hn_pos.le, h4]
    field_simp [hn_pos.ne']
  let E : Set Ω := {ω | q < |∑ i : Fin n, (z i ω ^ 2 - 1)|}
  have hsubE : E ⊆ {ω | q ≤ |∑ i : Fin n, (z i ω ^ 2 - 1)|} :=
    fun _ hω ↦ Set.mem_ofPred.mpr (le_of_lt hω)
  have hE : P.real E ≤ 2 * γ := (measureReal_mono hsubE).trans (by simpa [q] using hq)
  have hcompl := one_sub_measureReal_le_compl (P := P) E
  have hsub : Eᶜ ⊆ {ω | τ * |(1 / (n : ℝ)) * ∑ i : Fin n, z i ω ^ 2 - 1| *
      lInfVecNorm βStar ^ 2 ≤
        τ * (2 * √(Real.log γ⁻¹ / (n : ℝ)) + 2 * Real.log γ⁻¹ / (n : ℝ)) *
          lInfVecNorm βStar ^ 2} := fun ω hω ↦ by
    have hle : |∑ i : Fin n, (z i ω ^ 2 - 1)| ≤ q := not_lt.mp hω
    have hmean : |(1 / (n : ℝ)) * ∑ i : Fin n, z i ω ^ 2 - 1| ≤ q / (n : ℝ) := by
      have heq : (1 / (n : ℝ)) * ∑ i : Fin n, z i ω ^ 2 - 1 =
          (∑ i : Fin n, (z i ω ^ 2 - 1)) / (n : ℝ) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        field_simp [hn_pos.ne']
      rw [heq, abs_div, abs_of_pos hn_pos]
      exact div_le_div_of_nonneg_right hle hn_pos.le
    rw [← hq_div]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmean hτ)
      (sq_nonneg (lInfVecNorm βStar))
  exact le_trans (by linarith) (hcompl.trans (measureReal_mono hsub))

/-- **Coordinatewise product-Gaussian Bernstein tail bound for term `(**)`.** For each `j : Fin d`
and `t ≥ 0`, $\mathbb{P}(|n^{-1/2}\sum_{i=1}^n z_i w_{ij}| \ge t)$ obeys the two-regime bound
with explicit constant $c_1 = 1/4$. -/
theorem measureReal_abs_spikedCrossVec_ge_le [IsProbabilityMeasure P] {n d : ℕ} (hn : 0 < n)
    {z : Fin n → Ω → ℝ} {w : Fin n → Fin d → Ω → ℝ}
    (hdraw : IsSpikedGaussianMatrixDraw P z w) (j : Fin d) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ √(n : ℝ) * |spikedCrossVec z w ω j|} ≤
      if t ≤ √(n : ℝ) then 2 * Real.exp (-(1 / 4 : ℝ) * t ^ 2)
      else 2 * Real.exp (-(1 / 4 : ℝ) * t * √(n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hind : iIndepFun (fun i ω ↦ z i ω * w i j ω) P :=
    (hdraw.indep_rows.comp (fun (_ : Fin n) (r : Unit ⊕ Fin d → ℝ) ↦
      r (Sum.inl ()) * r (Sum.inr j)) fun _ ↦
        (measurable_pi_apply _).mul (measurable_pi_apply _)).congr
      fun _ ↦ ae_of_all _ fun _ ↦ rfl
  have hS : ∀ i : Fin n, HasTwoSidedSubGammaMGF (fun ω ↦ z i ω * w i j ω) 1 1 P := fun i ↦ by
    have hind_zw : z i ⟂ᵢ[P] w i j :=
      hdraw.indep.indepFun (show (i, Sum.inl ()) ≠ (i, Sum.inr j) by simp)
    exact hasTwoSidedSubGammaMGF_mul_of_indep_gaussianReal hind_zw
      (hdraw.hasLaw_z i) (hdraw.hasLaw_w i j)
  have hset : {ω | t ≤ √(n : ℝ) * |spikedCrossVec z w ω j|} =
      {ω | t ≤ |(1 / √(n : ℝ)) * ∑ i : Fin n, z i ω * w i j ω|} := by
    ext ω; simp only [Set.mem_ofPred_eq, spikedCrossVec_apply]
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hn_pos), ← mul_assoc,
      show √(n : ℝ) * (1 / (n : ℝ)) = 1 / √(n : ℝ) by
        rw [mul_one_div, div_eq_div_iff hn_pos.ne' (Real.sqrt_pos.mpr hn_pos).ne', one_mul,
          Real.mul_self_sqrt hn_pos.le],
      abs_mul, abs_of_pos (one_div_pos.mpr (Real.sqrt_pos.mpr hn_pos))]
  rw [hset]
  exact measureReal_sum_mul_gaussianReal_ge_le hn hind hS ht

/-- **Term `(**)` high-probability two-regime union bound (`1 - 2\gamma`).** For $n > 0$,
$d > 0$, $\tau \ge 0$, $\gamma \in (0, 1/2)$, with constant $c_1 = 1/4$ (so $c_1^{-1} = 4$),
with probability at least $1 - 2\gamma$,
$2 \sqrt{\tau} \|\beta_*\|_\infty \|n^{-1}\sum_{i=1}^n z_i w_i\|_\infty \le
2 \sqrt{\tau} \|\beta_*\|_\infty \cdot \begin{cases} 4 \ln(d/\gamma) / n & n \le 4\ln(d/\gamma), \\
\sqrt{4 \ln(d/\gamma) / n} & n \ge 4\ln(d/\gamma). \end{cases}$ -/
theorem measureReal_spiked_cross_term_le [IsProbabilityMeasure P] {n d : ℕ} (hn : 0 < n)
    (hd : 0 < d) {τ γ : ℝ} (hτ : 0 ≤ τ) (hγ : γ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (βStar : Fin d → ℝ) {z : Fin n → Ω → ℝ} {w : Fin n → Fin d → Ω → ℝ}
    (hdraw : IsSpikedGaussianMatrixDraw P z w) :
    let thresh := 4 * Real.log ((d : ℝ) / γ)
    1 - 2 * γ ≤ P.real {ω |
      2 * √τ * lInfVecNorm βStar * lInfVecNorm (spikedCrossVec z w ω) ≤
        2 * √τ * lInfVecNorm βStar *
          (if (n : ℝ) ≤ thresh then thresh / (n : ℝ) else √(thresh / (n : ℝ)))} := by
  dsimp only
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1_lt : 1 < (d : ℝ) / γ := by
    rw [one_lt_div hγ.1]
    have h1d : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith [hγ.2]
  have hlog_pos : 0 < Real.log ((d : ℝ) / γ) := Real.log_pos h1_lt
  let thresh : ℝ := 4 * Real.log ((d : ℝ) / γ)
  let t : ℝ := if (n : ℝ) ≤ thresh then thresh / √(n : ℝ) else √thresh
  have ht0 : 0 ≤ t := by dsimp only [t]; split_ifs <;> positivity
  have ht_div : t / √(n : ℝ) =
      if (n : ℝ) ≤ thresh then thresh / (n : ℝ) else √(thresh / (n : ℝ)) := by
    dsimp only [t]; split_ifs
    · rw [div_div, Real.mul_self_sqrt hn_pos.le]
    · rw [Real.sqrt_div (by positivity)]
  have htail_j : ∀ j : Fin d, P.real {ω | t ≤ √(n : ℝ) * |spikedCrossVec z w ω j|} ≤
      2 * (γ / (d : ℝ)) := fun j ↦ by
    have h0 := measureReal_abs_spikedCrossVec_ge_le hn hdraw j ht0
    refine h0.trans ?_
    by_cases hnle : (n : ℝ) ≤ thresh
    · have ht_ge : √(n : ℝ) ≤ t := by
        dsimp only [t]; simp only [hnle, ↓reduceIte, le_div_iff₀ hsqn_pos]
        simpa [Real.mul_self_sqrt hn_pos.le] using hnle
      have hexp_eq : Real.exp (-(1 / 4 : ℝ) * t * √(n : ℝ)) = γ / (d : ℝ) := by
        dsimp only [t]; simp only [hnle, ↓reduceIte]
        have harg : -(1 / 4 : ℝ) * (thresh / √(n : ℝ)) * √(n : ℝ) = -Real.log ((d : ℝ) / γ) := by
          dsimp only [thresh]; field_simp [hsqn_pos.ne']
        rw [harg, Real.exp_neg, Real.exp_log (zero_lt_one.trans h1_lt), inv_div]
      by_cases hlt : t ≤ √(n : ℝ)
      · have hteq : t = √(n : ℝ) := le_antisymm hlt ht_ge
        simp only [hlt, ↓reduceIte]
        rw [show -(1 / 4 : ℝ) * t ^ 2 = -(1 / 4 : ℝ) * t * √(n : ℝ) by
          rw [hteq, sq]; ring, hexp_eq]
      · simp only [hlt, ↓reduceIte, hexp_eq]; exact le_rfl
    · have hn_gt : thresh < (n : ℝ) := lt_of_not_ge hnle
      have htle : t ≤ √(n : ℝ) := by
        dsimp only [t]; simp only [hnle, ↓reduceIte]
        exact Real.sqrt_le_sqrt hn_gt.le
      have hexp_eq : Real.exp (-(1 / 4 : ℝ) * t ^ 2) = γ / (d : ℝ) := by
        dsimp only [t]; simp only [hnle, ↓reduceIte]
        rw [Real.sq_sqrt (by positivity),
          show -(1 / 4 : ℝ) * thresh = -Real.log ((d : ℝ) / γ) by dsimp only [thresh]; ring,
          Real.exp_neg, Real.exp_log (zero_lt_one.trans h1_lt), inv_div]
      simp only [htle, ↓reduceIte, hexp_eq]; exact le_rfl
  let E : Fin d → Set Ω := fun j ↦ {ω | t < √(n : ℝ) * |spikedCrossVec z w ω j|}
  have hU_le : P.real (⋃ j : Fin d, E j) ≤ 2 * γ := by
    refine (measureReal_iUnion_le (P := P) E).trans ?_
    calc ∑ j : Fin d, P.real (E j)
        ≤ ∑ _j : Fin d, 2 * (γ / (d : ℝ)) := Finset.sum_le_sum fun j _ ↦ by
          have hsubE : E j ⊆ {ω | t ≤ √(n : ℝ) * |spikedCrossVec z w ω j|} :=
            fun _ hω ↦ Set.mem_ofPred.mpr (le_of_lt hω)
          exact (measureReal_mono hsubE).trans (htail_j j)
      _ = (d : ℝ) * (2 * (γ / (d : ℝ))) := by simp [nsmul_eq_mul]
      _ = 2 * γ := by field_simp [hd_pos.ne']
  have hcompl := one_sub_measureReal_le_compl (P := P) (⋃ j : Fin d, E j)
  have hsub : (⋃ j : Fin d, E j)ᶜ ⊆ {ω |
      2 * √τ * lInfVecNorm βStar * lInfVecNorm (spikedCrossVec z w ω) ≤
        2 * √τ * lInfVecNorm βStar *
          (if (n : ℝ) ≤ thresh then thresh / (n : ℝ) else √(thresh / (n : ℝ)))} := fun ω hω ↦ by
    have hnot : ∀ j : Fin d, √(n : ℝ) * |spikedCrossVec z w ω j| ≤ t := fun j ↦
      not_lt.mp fun hj ↦ hω (Set.mem_iUnion.mpr ⟨j, hj⟩)
    have hlInf : lInfVecNorm (spikedCrossVec z w ω) ≤ t / √(n : ℝ) :=
      (lInfVecNorm_le_iff (div_nonneg ht0 hsqn_pos.le)).mpr fun j ↦
        (le_div_iff₀ hsqn_pos).mpr (by rw [mul_comm]; exact hnot j)
    rw [ht_div] at hlInf
    have _ := hτ
    exact mul_le_mul_of_nonneg_left hlInf
      (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg τ)) (lInfVecNorm_nonneg βStar))
  exact le_trans (by linarith) (hcompl.trans (measureReal_mono hsub))

/-- **Entrywise Bernstein tail bound for term `(***)` noise covariance error.** For every
$(j, k) \in \mathrm{Fin}\,d \times \mathrm{Fin}\,d$ (both diagonal and off-diagonal) and $u \ge 0$,
$\mathbb{P}(|(n^{-1} W^\top W - I_d)_{jk}| \ge u)$ satisfies the two-regime bound with
$c_2 = 1 / 8$. -/
theorem measureReal_abs_noiseCov_sub_one_entry_le [IsProbabilityMeasure P] {n d : ℕ}
    (hn : 0 < n) {z : Fin n → Ω → ℝ} {w : Fin n → Fin d → Ω → ℝ}
    (hdraw : IsSpikedGaussianMatrixDraw P z w) (j k : Fin d) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | u ≤ |(empiricalCovMatrix (spikedNoiseMatrix w ω) - 1) j k|} ≤
      if u ≤ 1 then 2 * Real.exp (-(1 / 8 : ℝ) * (n : ℝ) * u ^ 2)
      else 2 * Real.exp (-(1 / 8 : ℝ) * (n : ℝ) * u) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsg_sum : HasTwoSidedSubGammaMGF (fun ω ↦ ∑ i : Fin n,
      (w i j ω * w i k ω - (if j = k then (1 : ℝ) else 0))) (2 * (n : ℝ≥0)) 2 P := by
    have hind : iIndepFun
        (fun i ω ↦ w i j ω * w i k ω - (if j = k then (1 : ℝ) else 0)) P :=
      (hdraw.indep_rows.comp (fun (_ : Fin n) (r : Unit ⊕ Fin d → ℝ) ↦
        r (Sum.inr j) * r (Sum.inr k) - (if j = k then (1 : ℝ) else 0))
        fun _ ↦ by fun_prop).congr fun _ ↦ ae_of_all _ fun _ ↦ rfl
    have hterm : ∀ i : Fin n, HasTwoSidedSubGammaMGF
        (fun ω ↦ w i j ω * w i k ω - (if j = k then (1 : ℝ) else 0)) 2 2 P := fun i ↦ by
      by_cases hjk : j = k
      · subst hjk
        simpa [sq] using hasTwoSidedSubGammaMGF_sq_sub_one_gaussianReal (hdraw.hasLaw_w i j)
      · simp only [hjk, ↓reduceIte, sub_zero]
        have hind_ww : w i j ⟂ᵢ[P] w i k :=
          hdraw.indep.indepFun (show (i, Sum.inr j) ≠ (i, Sum.inr k) by simp [hjk])
        exact (hasTwoSidedSubGammaMGF_mul_of_indep_gaussianReal hind_ww
          (hdraw.hasLaw_w i j) (hdraw.hasLaw_w i k)).mono one_le_two one_le_two
    have hsum := HasTwoSidedSubGammaMGF.sum_of_iIndepFun hind (v := fun _ ↦ (2 : ℝ≥0))
      (c := fun _ ↦ (2 : ℝ≥0)) (s := Finset.univ) fun i _ ↦ hterm i
    have hsup : (Finset.univ : Finset (Fin n)).sup (fun _ ↦ (2 : ℝ≥0)) ≤ 2 :=
      Finset.sup_le fun _ _ ↦ le_rfl
    simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using hsum.mono le_rfl hsup
  have hset : {ω | u ≤ |(empiricalCovMatrix (spikedNoiseMatrix w ω) - 1) j k|} =
      {ω | (n : ℝ) * u ≤
        |∑ i : Fin n, (w i j ω * w i k ω - (if j = k then (1 : ℝ) else 0))|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Matrix.sub_apply, empiricalCovMatrix_apply,
      spikedNoiseMatrix_apply, Matrix.one_apply, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show (1 / (n : ℝ)) * (∑ i : Fin n, w i j ω * w i k ω) -
        (if j = k then (1 : ℝ) else 0) =
        (1 / (n : ℝ)) * ((∑ i : Fin n, w i j ω * w i k ω) -
          (n : ℝ) * (if j = k then (1 : ℝ) else 0)) by field_simp [hn_pos.ne'],
      abs_mul, abs_of_pos (one_div_pos.mpr hn_pos), one_div, inv_mul_eq_div, le_div_iff₀ hn_pos]
    constructor <;> intro h <;> linarith
  rw [hset]
  have htail := hsg_sum.measureReal_abs_ge_le (mul_nonneg hn_pos.le hu)
  refine htail.trans ?_
  split_ifs with hu1
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
    have hden_pos : 0 < 2 * (2 * (n : ℝ) + 2 * ((n : ℝ) * u)) := by positivity
    have hden_le : 2 * (2 * (n : ℝ) + 2 * ((n : ℝ) * u)) ≤ 8 * (n : ℝ) := by nlinarith
    push_cast
    rw [show -(((n : ℝ) * u) ^ 2) / (2 * (2 * (n : ℝ) + 2 * ((n : ℝ) * u))) =
        -((n : ℝ) ^ 2 * u ^ 2 / (2 * (2 * (n : ℝ) + 2 * ((n : ℝ) * u)))) by ring,
      show -(1 / 8 : ℝ) * (n : ℝ) * u ^ 2 = -((n : ℝ) * u ^ 2 / 8) by ring,
      neg_le_neg_iff, div_le_div_iff₀ (by positivity) hden_pos]
    nlinarith [mul_nonneg hn_pos.le (sq_nonneg u)]
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
    have hu_gt : 1 ≤ u := le_of_not_ge hu1
    have hden_pos : 0 < 2 * (2 * (n : ℝ) + 2 * ((n : ℝ) * u)) := by positivity
    have hden_le : 2 * (2 * (n : ℝ) + 2 * ((n : ℝ) * u)) ≤ 8 * ((n : ℝ) * u) := by
      have : (n : ℝ) ≤ (n : ℝ) * u := le_mul_of_one_le_right hn_pos.le hu_gt
      linarith
    push_cast
    rw [show -(((n : ℝ) * u) ^ 2) / (2 * (2 * (n : ℝ) + 2 * ((n : ℝ) * u))) =
        -((n : ℝ) ^ 2 * u ^ 2 / (2 * (2 * (n : ℝ) + 2 * ((n : ℝ) * u)))) by ring,
      show -(1 / 8 : ℝ) * (n : ℝ) * u = -((n : ℝ) * u / 8) by ring,
      neg_le_neg_iff, div_le_div_iff₀ (by positivity) hden_pos]
    nlinarith [mul_nonneg hn_pos.le hu]

/-- **Term `(***)` high-probability two-regime union bound (`1 - 2\gamma`).** For $n > 0$,
$d > 0$, and $\gamma \in (0, 1/2)$, with constant $c_2 = 1/8$ (so $2 / c_2 = 16$),
with probability at least $1 - 2\gamma$,
$\|n^{-1} W^\top W - I_d\|_\infty \le \begin{cases} 16 \ln(d/\sqrt{\gamma}) / n &
n \le 16\ln(d/\sqrt{\gamma}), \\ \sqrt{16 \ln(d/\sqrt{\gamma}) / n} &
n \ge 16\ln(d/\sqrt{\gamma}). \end{cases}$ -/
theorem measureReal_spiked_noise_term_le [IsProbabilityMeasure P] {n d : ℕ} (hn : 0 < n)
    (hd : 0 < d) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {z : Fin n → Ω → ℝ} {w : Fin n → Fin d → Ω → ℝ}
    (hdraw : IsSpikedGaussianMatrixDraw P z w) :
    let thresh := 16 * Real.log ((d : ℝ) / √γ)
    1 - 2 * γ ≤ P.real {ω |
      matrixMaxNorm (empiricalCovMatrix (spikedNoiseMatrix w ω) - 1) ≤
        if (n : ℝ) ≤ thresh then thresh / (n : ℝ) else √(thresh / (n : ℝ))} := by
  dsimp only
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsqγ_pos : 0 < √γ := Real.sqrt_pos.mpr hγ.1
  have h1_lt : 1 < (d : ℝ) / √γ := by
    rw [one_lt_div hsqγ_pos]
    have h1d : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hsq1 : √γ < 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hγ.1.le (by linarith [hγ.2])
    linarith
  have hlog_pos : 0 < Real.log ((d : ℝ) / √γ) := Real.log_pos h1_lt
  let thresh : ℝ := 16 * Real.log ((d : ℝ) / √γ)
  let u : ℝ := if (n : ℝ) ≤ thresh then thresh / (n : ℝ) else √(thresh / (n : ℝ))
  have hu0 : 0 ≤ u := by dsimp only [u]; split_ifs <;> positivity
  have htail_jk : ∀ p : Fin d × Fin d,
      P.real {ω | u ≤ |(empiricalCovMatrix (spikedNoiseMatrix w ω) - 1) p.1 p.2|} ≤
        2 * (γ / (d : ℝ) ^ 2) := fun ⟨j, k⟩ ↦ by
    have h0 := measureReal_abs_noiseCov_sub_one_entry_le hn hdraw j k hu0
    refine h0.trans ?_
    have hexp_log : Real.exp (-2 * Real.log ((d : ℝ) / √γ)) = γ / (d : ℝ) ^ 2 := by
      rw [show -2 * Real.log ((d : ℝ) / √γ) = -Real.log (((d : ℝ) / √γ) ^ 2) by
          rw [Real.log_pow]; ring,
        Real.exp_neg, Real.exp_log (pow_pos (zero_lt_one.trans h1_lt) 2),
        div_pow, Real.sq_sqrt hγ.1.le, inv_div]
    by_cases hnle : (n : ℝ) ≤ thresh
    · have hu_ge : 1 ≤ u := by
        dsimp only [u]; simp only [hnle, ↓reduceIte, one_le_div hn_pos]
      have hexp_eq : Real.exp (-(1 / 8 : ℝ) * (n : ℝ) * u) = γ / (d : ℝ) ^ 2 := by
        dsimp only [u]; simp only [hnle, ↓reduceIte]
        rw [show -(1 / 8 : ℝ) * (n : ℝ) * (thresh / (n : ℝ)) = -2 * Real.log ((d : ℝ) / √γ) by
          dsimp only [thresh]; field_simp [hn_pos.ne']; ring]
        exact hexp_log
      by_cases hu1 : u ≤ 1
      · have hueq : u = 1 := le_antisymm hu1 hu_ge
        simp only [hu1, ↓reduceIte]
        rw [show -(1 / 8 : ℝ) * (n : ℝ) * u ^ 2 = -(1 / 8 : ℝ) * (n : ℝ) * u by
          rw [hueq]; ring, hexp_eq]
      · simp only [hu1, ↓reduceIte, hexp_eq]; exact le_rfl
    · have hn_gt : thresh < (n : ℝ) := lt_of_not_ge hnle
      have hu1 : u ≤ 1 := by
        dsimp only [u]; simp only [hnle, ↓reduceIte]
        exact Real.sqrt_le_one.mpr ((div_le_one hn_pos).mpr hn_gt.le)
      have hexp_eq : Real.exp (-(1 / 8 : ℝ) * (n : ℝ) * u ^ 2) = γ / (d : ℝ) ^ 2 := by
        dsimp only [u]; simp only [hnle, ↓reduceIte]
        rw [Real.sq_sqrt (by positivity),
          show -(1 / 8 : ℝ) * (n : ℝ) * (thresh / (n : ℝ)) = -2 * Real.log ((d : ℝ) / √γ) by
            dsimp only [thresh]; field_simp [hn_pos.ne']; ring]
        exact hexp_log
      simp only [hu1, ↓reduceIte, hexp_eq]; exact le_rfl
  let E : Fin d × Fin d → Set Ω :=
    fun p ↦ {ω | u < |(empiricalCovMatrix (spikedNoiseMatrix w ω) - 1) p.1 p.2|}
  have hU_le : P.real (⋃ p : Fin d × Fin d, E p) ≤ 2 * γ := by
    refine (measureReal_iUnion_le (P := P) E).trans ?_
    calc ∑ p : Fin d × Fin d, P.real (E p)
        ≤ ∑ _p : Fin d × Fin d, 2 * (γ / (d : ℝ) ^ 2) := Finset.sum_le_sum fun p _ ↦ by
          have hsubE : E p ⊆
              {ω | u ≤ |(empiricalCovMatrix (spikedNoiseMatrix w ω) - 1) p.1 p.2|} :=
            fun _ hω ↦ Set.mem_ofPred.mpr (le_of_lt hω)
          exact (measureReal_mono hsubE).trans (htail_jk p)
      _ = ((d * d : ℕ) : ℝ) * (2 * (γ / (d : ℝ) ^ 2)) := by
          simp [Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      _ = 2 * γ := by push_cast; field_simp [hd_pos.ne']
  have hcompl := one_sub_measureReal_le_compl (P := P) (⋃ p : Fin d × Fin d, E p)
  have hsub : (⋃ p : Fin d × Fin d, E p)ᶜ ⊆
      {ω | matrixMaxNorm (empiricalCovMatrix (spikedNoiseMatrix w ω) - 1) ≤ u} := fun ω hω ↦ by
    refine (matrixMaxNorm_le_iff hu0).mpr fun j k ↦ ?_
    exact not_lt.mp fun hjk ↦ hω (Set.mem_iUnion.mpr ⟨(j, k), hjk⟩)
  exact le_trans (by linarith) (hcompl.trans (measureReal_mono hsub))

/-! ### 4. Combined `O(sqrt(ln d / n))` rate and high-probability Proposition 6 corollary -/

private lemma aemeasurable_spikedCrossVec_norm {n d : ℕ} {z : Fin n → Ω → ℝ}
    {w : Fin n → Fin d → Ω → ℝ} (hdraw : IsSpikedGaussianMatrixDraw P z w) :
    AEMeasurable (fun ω ↦ lInfVecNorm (spikedCrossVec z w ω)) P := by
  simp_rw [lInfVecNorm_def, PiLp.norm_toLp]
  refine continuous_norm.measurable.comp_aemeasurable (AEMeasurable.of_eval fun j ↦ ?_)
  change AEMeasurable (fun ω ↦ (1 / (n : ℝ)) * ∑ i : Fin n, z i ω * w i j ω) P
  exact aemeasurable_const.mul (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
    (hdraw.hasLaw_z i).aemeasurable.mul (hdraw.hasLaw_w i j).aemeasurable)

private lemma aemeasurable_noiseCov_norm {n d : ℕ} {z : Fin n → Ω → ℝ}
    {w : Fin n → Fin d → Ω → ℝ} (hdraw : IsSpikedGaussianMatrixDraw P z w) :
    AEMeasurable (fun ω ↦ matrixMaxNorm (empiricalCovMatrix (spikedNoiseMatrix w ω) - 1)) P := by
  simp_rw [matrixMaxNorm_def, PiLp.norm_toLp]
  refine continuous_norm.measurable.comp_aemeasurable (AEMeasurable.of_eval fun ⟨j, k⟩ ↦ ?_)
  dsimp only
  simp only [Matrix.sub_apply, empiricalCovMatrix_apply, spikedNoiseMatrix_apply,
    Matrix.one_apply]
  exact (aemeasurable_const.mul (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
    (hdraw.hasLaw_w i j).aemeasurable.mul (hdraw.hasLaw_w i k).aemeasurable)).sub
    aemeasurable_const

private lemma aemeasurable_spikedCov_sub_empiricalCov {n d : ℕ} (τ : ℝ) (βStar : Fin d → ℝ)
    {z : Fin n → Ω → ℝ} {w : Fin n → Fin d → Ω → ℝ}
    (hdraw : IsSpikedGaussianMatrixDraw P z w) :
    AEMeasurable (fun ω ↦ matrixMaxNorm (spikedCovMatrix τ βStar -
      empiricalCovMatrix (spikedDataMatrix τ βStar z w ω))) P := by
  simp_rw [matrixMaxNorm_def, PiLp.norm_toLp]
  refine continuous_norm.measurable.comp_aemeasurable (AEMeasurable.of_eval fun ⟨j, k⟩ ↦ ?_)
  dsimp only
  simp only [Matrix.sub_apply, empiricalCovMatrix_apply, spikedDataMatrix_apply]
  refine aemeasurable_const.sub (aemeasurable_const.mul
    (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ ?_))
  exact ((aemeasurable_const.mul ((hdraw.hasLaw_z i).aemeasurable.mul
    aemeasurable_const)).add (hdraw.hasLaw_w i j).aemeasurable).mul
    ((aemeasurable_const.mul ((hdraw.hasLaw_z i).aemeasurable.mul
      aemeasurable_const)).add (hdraw.hasLaw_w i k).aemeasurable)

private lemma aemeasurable_l1_spikedDataMatrix_mulVec {n d : ℕ} (τ : ℝ) (βStar u : Fin d → ℝ)
    {z : Fin n → Ω → ℝ} {w : Fin n → Fin d → Ω → ℝ}
    (hdraw : IsSpikedGaussianMatrixDraw P z w) :
    AEMeasurable (fun ω ↦ (1 / (n : ℝ)) *
      l1VecNorm (spikedDataMatrix τ βStar z w ω *ᵥ u)) P := by
  simp_rw [l1VecNorm_def, Matrix.mulVec, dotProduct, spikedDataMatrix_apply]
  refine aemeasurable_const.mul (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ ?_)
  exact (Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
    (((aemeasurable_const.mul ((hdraw.hasLaw_z i).aemeasurable.mul
      aemeasurable_const)).add (hdraw.hasLaw_w i j).aemeasurable).mul
      aemeasurable_const)).norm

/-- **Combined three-term non-asymptotic spiked covariance-gap bound (`1 - 6\gamma`).** Combines
terms `(*)`, `(**)`, and `(***)` via the union bound under $n \ge 8 \ln(\gamma^{-1})$. -/
theorem measureReal_matrixMaxNorm_spikedCov_sub_empiricalCov_le [IsProbabilityMeasure P]
    {n d : ℕ} (hn : 0 < n) (hd : 0 < d) {τ γ : ℝ} (hτ : 0 ≤ τ)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hn_large : 8 * Real.log γ⁻¹ ≤ (n : ℝ))
    (βStar : Fin d → ℝ) {z : Fin n → Ω → ℝ} {w : Fin n → Fin d → Ω → ℝ}
    (hdraw : IsSpikedGaussianMatrixDraw P z w) :
    let t1 := τ * (2 * √2 / √(n : ℝ)) * √(Real.log γ⁻¹) * lInfVecNorm βStar ^ 2
    let thresh2 := 4 * Real.log ((d : ℝ) / γ)
    let t2 := 2 * √τ * lInfVecNorm βStar *
      (if (n : ℝ) ≤ thresh2 then thresh2 / (n : ℝ) else √(thresh2 / (n : ℝ)))
    let thresh3 := 16 * Real.log ((d : ℝ) / √γ)
    let t3 := if (n : ℝ) ≤ thresh3 then thresh3 / (n : ℝ) else √(thresh3 / (n : ℝ))
    1 - 6 * γ ≤ P.real {ω |
      matrixMaxNorm (spikedCovMatrix τ βStar -
        empiricalCovMatrix (spikedDataMatrix τ βStar z w ω)) ≤ t1 + t2 + t3} := by
  dsimp only
  set t1 : ℝ := τ * (2 * √2 / √(n : ℝ)) * √(Real.log γ⁻¹) * lInfVecNorm βStar ^ 2
  set thresh2 : ℝ := 4 * Real.log ((d : ℝ) / γ)
  set t2 : ℝ := 2 * √τ * lInfVecNorm βStar *
    (if (n : ℝ) ≤ thresh2 then thresh2 / (n : ℝ) else √(thresh2 / (n : ℝ)))
  set thresh3 : ℝ := 16 * Real.log ((d : ℝ) / √γ)
  set t3 : ℝ := if (n : ℝ) ≤ thresh3 then thresh3 / (n : ℝ) else √(thresh3 / (n : ℝ))
  let G1 : Set Ω := {ω | τ * |(1 / (n : ℝ)) * ∑ i : Fin n, z i ω ^ 2 - 1| *
    lInfVecNorm βStar ^ 2 ≤ t1}
  let G2 : Set Ω := {ω | 2 * √τ * lInfVecNorm βStar * lInfVecNorm (spikedCrossVec z w ω) ≤ t2}
  let G3 : Set Ω := {ω | matrixMaxNorm (empiricalCovMatrix (spikedNoiseMatrix w ω) - 1) ≤ t3}
  have hG1 : 1 - 2 * γ ≤ P.real G1 :=
    measureReal_spiked_rankOne_term_le hn hτ hγ hn_large βStar hdraw
  have hG2 : 1 - 2 * γ ≤ P.real G2 := measureReal_spiked_cross_term_le hn hd hτ hγ βStar hdraw
  have hG3 : 1 - 2 * γ ≤ P.real G3 := measureReal_spiked_noise_term_le hn hd hγ hdraw
  have hG1_ae : AEMeasurable (fun ω ↦ τ * |(1 / (n : ℝ)) * ∑ i : Fin n, z i ω ^ 2 - 1| *
      lInfVecNorm βStar ^ 2) P :=
    ((aemeasurable_const.mul (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      (hdraw.hasLaw_z i).aemeasurable.pow_const 2)).sub aemeasurable_const).norm.const_mul _
      |>.mul aemeasurable_const
  have hG2_ae : AEMeasurable
      (fun ω ↦ 2 * √τ * lInfVecNorm βStar * lInfVecNorm (spikedCrossVec z w ω)) P :=
    aemeasurable_const.mul (aemeasurable_spikedCrossVec_norm hdraw)
  have hG3_ae : AEMeasurable
      (fun ω ↦ matrixMaxNorm (empiricalCovMatrix (spikedNoiseMatrix w ω) - 1)) P :=
    aemeasurable_noiseCov_norm hdraw
  have hE : P.real (G1ᶜ ∪ G2ᶜ ∪ G3ᶜ) ≤ 6 * γ := by
    have h1 := measureReal_compl_le_of_le (hG1_ae.nullMeasurable measurableSet_Iic) hG1
    have h2 := measureReal_compl_le_of_le (hG2_ae.nullMeasurable measurableSet_Iic) hG2
    have h3 := measureReal_compl_le_of_le (hG3_ae.nullMeasurable measurableSet_Iic) hG3
    exact ((measureReal_union_le _ _).trans
      (add_le_add ((measureReal_union_le _ _).trans (add_le_add h1 h2)) h3)).trans (by linarith)
  have hsub : (G1ᶜ ∪ G2ᶜ ∪ G3ᶜ)ᶜ ⊆ {ω | matrixMaxNorm (spikedCovMatrix τ βStar -
      empiricalCovMatrix (spikedDataMatrix τ βStar z w ω)) ≤ t1 + t2 + t3} := fun ω hω ↦ by
    have h1 : τ * |(1 / (n : ℝ)) * ∑ i : Fin n, z i ω ^ 2 - 1| * lInfVecNorm βStar ^ 2 ≤ t1 :=
      not_not.mp fun h ↦ hω (Or.inl (Or.inl h))
    have h2 : 2 * √τ * lInfVecNorm βStar * lInfVecNorm (spikedCrossVec z w ω) ≤ t2 :=
      not_not.mp fun h ↦ hω (Or.inl (Or.inr h))
    have h3 : matrixMaxNorm (empiricalCovMatrix (spikedNoiseMatrix w ω) - 1) ≤ t3 :=
      not_not.mp fun h ↦ hω (Or.inr h)
    exact (matrixMaxNorm_spikedCovMatrix_sub_empiricalCovMatrix_le hn hτ βStar z w ω).trans
      (add_le_add (add_le_add h1 h2) h3)
  exact le_trans (by linarith [one_sub_measureReal_le_compl (P := P) (G1ᶜ ∪ G2ᶜ ∪ G3ᶜ)])
    (measureReal_mono hsub)

/-- Explicit dimension-free constant for the $\mathcal{O}(\sqrt{\ln(d) / n})$ covariance-gap rate
depending only on $\tau$, $\|\beta_*\|_\infty$, and $\gamma$. -/
def spikedCovConcConst {d : ℕ} (τ : ℝ) (βStar : Fin d → ℝ) (γ : ℝ) : ℝ :=
  let r := Real.log γ⁻¹ / Real.log 2
  τ * (2 * √2) * √r * lInfVecNorm βStar ^ 2 +
    4 * √τ * lInfVecNorm βStar * √(1 + r) +
    4 * √(2 + r)

/-- Definitional equality for `spikedCovConcConst`. -/
lemma spikedCovConcConst_def {d : ℕ} (τ : ℝ) (βStar : Fin d → ℝ) (γ : ℝ) :
    spikedCovConcConst τ βStar γ =
      τ * (2 * √2) * √(Real.log γ⁻¹ / Real.log 2) * lInfVecNorm βStar ^ 2 +
        4 * √τ * lInfVecNorm βStar * √(1 + Real.log γ⁻¹ / Real.log 2) +
        4 * √(2 + Real.log γ⁻¹ / Real.log 2) := by rfl

/-- Nonnegativity of `spikedCovConcConst` for $\tau \ge 0$ and $\gamma \in (0, 1)$. -/
lemma spikedCovConcConst_nonneg {d : ℕ} {τ γ : ℝ} (hτ : 0 ≤ τ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (βStar : Fin d → ℝ) : 0 ≤ spikedCovConcConst τ βStar γ := by
  have hr : 0 ≤ Real.log γ⁻¹ / Real.log 2 :=
    div_nonneg (Real.log_pos ((one_lt_inv₀ hγ0).mpr hγ1)).le (Real.log_pos one_lt_two).le
  rw [spikedCovConcConst_def]
  exact add_nonneg (add_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg hτ (mul_nonneg zero_le_two (Real.sqrt_nonneg 2)))
      (Real.sqrt_nonneg _)) (sq_nonneg _))
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg τ))
      (lInfVecNorm_nonneg βStar)) (Real.sqrt_nonneg _)))
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))

/-- **High-probability $\mathcal{O}(\sqrt{\ln(d) / n})$ spiked covariance-gap rate
(`1 - 6\gamma`).** For $2 \le d$, $\tau \ge 0$, $\gamma \in (0, 1/2)$, and
$n \ge \max(8\ln(\gamma^{-1}), 4\ln(d/\gamma), 16\ln(d/\sqrt{\gamma}))$,
$\|\Sigma_* - \widehat{\Sigma}\|_\infty \le C(\tau, \|\beta_*\|_\infty, \gamma) \sqrt{\ln(d)/n}$
with probability at least $1 - 6\gamma$. -/
theorem measureReal_matrixMaxNorm_spikedCov_sub_empiricalCov_sqrt_log_le
    [IsProbabilityMeasure P] {n d : ℕ} (hn : 0 < n) (hd : 2 ≤ d) {τ γ : ℝ} (hτ : 0 ≤ τ)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hn1 : 8 * Real.log γ⁻¹ ≤ (n : ℝ))
    (hn2 : 4 * Real.log ((d : ℝ) / γ) ≤ (n : ℝ))
    (hn3 : 16 * Real.log ((d : ℝ) / √γ) ≤ (n : ℝ))
    (βStar : Fin d → ℝ) {z : Fin n → Ω → ℝ} {w : Fin n → Fin d → Ω → ℝ}
    (hdraw : IsSpikedGaussianMatrixDraw P z w) :
    1 - 6 * γ ≤ P.real {ω |
      matrixMaxNorm (spikedCovMatrix τ βStar -
        empiricalCovMatrix (spikedDataMatrix τ βStar z w ω)) ≤
          spikedCovConcConst τ βStar γ * √(Real.log (d : ℝ) / (n : ℝ))} := by
  have hd_pos : 0 < d := lt_of_lt_of_le (by decide) hd
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h2d : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_gt0 : (0 : ℝ) < d := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogd : Real.log 2 ≤ Real.log (d : ℝ) := Real.log_le_log zero_lt_two h2d
  have hlogd_nn : 0 ≤ Real.log (d : ℝ) := hlog2.le.trans hlogd
  have hγ_inv : 1 < γ⁻¹ := (one_lt_inv₀ hγ.1).mpr (by linarith [hγ.2])
  have hlogγ_pos : 0 < Real.log γ⁻¹ := Real.log_pos hγ_inv
  let r : ℝ := Real.log γ⁻¹ / Real.log 2
  have hr_nn : 0 ≤ r := div_nonneg hlogγ_pos.le hlog2.le
  have hr_eq : Real.log γ⁻¹ ≤ r * Real.log (d : ℝ) := by
    dsimp only [r]; rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    exact mul_le_mul_of_nonneg_left hlogd hlogγ_pos.le
  have hlog_cross : Real.log ((d : ℝ) / γ) ≤ (1 + r) * Real.log (d : ℝ) := by
    rw [Real.log_div hd_gt0.ne' hγ.1.ne', sub_eq_add_neg, ← Real.log_inv]; linarith
  have hlog_noise : 2 * Real.log ((d : ℝ) / √γ) ≤ (2 + r) * Real.log (d : ℝ) := by
    rw [Real.log_div hd_gt0.ne' (Real.sqrt_pos.mpr hγ.1).ne', Real.log_sqrt hγ.1.le,
      mul_sub, mul_div_cancel₀ _ two_ne_zero, sub_eq_add_neg, ← Real.log_inv]
    linarith
  have hmain :=
    measureReal_matrixMaxNorm_spikedCov_sub_empiricalCov_le hn hd_pos hτ hγ hn1 βStar hdraw
  dsimp only at hmain
  refine hmain.trans (measureReal_mono fun ω (hω : _ ≤ _) ↦ Set.mem_ofPred.mpr (hω.trans ?_))
  set L : ℝ := √(Real.log (d : ℝ) / (n : ℝ))
  have ht1 : τ * (2 * √2 / √(n : ℝ)) * √(Real.log γ⁻¹) * lInfVecNorm βStar ^ 2 ≤
      τ * (2 * √2) * √r * lInfVecNorm βStar ^ 2 * L := by
    have hsq : √(Real.log γ⁻¹) / √(n : ℝ) ≤ √r * L := by
      rw [← Real.sqrt_div hlogγ_pos.le, ← Real.sqrt_mul hr_nn]
      refine Real.sqrt_le_sqrt ?_
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right hr_eq hn_pos.le
    have hpre : τ * (2 * √2 / √(n : ℝ)) * √(Real.log γ⁻¹) * lInfVecNorm βStar ^ 2 =
        (τ * (2 * √2) * lInfVecNorm βStar ^ 2) * (√(Real.log γ⁻¹) / √(n : ℝ)) := by ring
    have hpost : τ * (2 * √2) * √r * lInfVecNorm βStar ^ 2 * L =
        (τ * (2 * √2) * lInfVecNorm βStar ^ 2) * (√r * L) := by ring
    rw [hpre, hpost]
    exact mul_le_mul_of_nonneg_left hsq
      (mul_nonneg (mul_nonneg hτ (mul_nonneg zero_le_two (Real.sqrt_nonneg 2))) (sq_nonneg _))
  have ht2 : 2 * √τ * lInfVecNorm βStar *
      (if (n : ℝ) ≤ 4 * Real.log ((d : ℝ) / γ) then 4 * Real.log ((d : ℝ) / γ) / (n : ℝ)
        else √(4 * Real.log ((d : ℝ) / γ) / (n : ℝ))) ≤
      4 * √τ * lInfVecNorm βStar * √(1 + r) * L := by
    have hif : (if (n : ℝ) ≤ 4 * Real.log ((d : ℝ) / γ) then 4 * Real.log ((d : ℝ) / γ) / (n : ℝ)
        else √(4 * Real.log ((d : ℝ) / γ) / (n : ℝ))) =
        √(4 * Real.log ((d : ℝ) / γ) / (n : ℝ)) := by
      split_ifs with h
      · have heq : 4 * Real.log ((d : ℝ) / γ) = (n : ℝ) := le_antisymm hn2 h
        rw [heq, div_self hn_pos.ne', Real.sqrt_one]
      · rfl
    have hsq : √(4 * Real.log ((d : ℝ) / γ) / (n : ℝ)) ≤ 2 * √(1 + r) * L := by
      have h4 : √(4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      rw [← h4, ← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
    rw [hif]
    calc 2 * √τ * lInfVecNorm βStar * √(4 * Real.log ((d : ℝ) / γ) / (n : ℝ))
        ≤ 2 * √τ * lInfVecNorm βStar * (2 * √(1 + r) * L) :=
          mul_le_mul_of_nonneg_left hsq
            (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg τ)) (lInfVecNorm_nonneg βStar))
      _ = 4 * √τ * lInfVecNorm βStar * √(1 + r) * L := by ring
  have ht3 : (if (n : ℝ) ≤ 16 * Real.log ((d : ℝ) / √γ) then
      16 * Real.log ((d : ℝ) / √γ) / (n : ℝ) else √(16 * Real.log ((d : ℝ) / √γ) / (n : ℝ))) ≤
      4 * √(2 + r) * L := by
    have hif : (if (n : ℝ) ≤ 16 * Real.log ((d : ℝ) / √γ) then
        16 * Real.log ((d : ℝ) / √γ) / (n : ℝ) else √(16 * Real.log ((d : ℝ) / √γ) / (n : ℝ))) =
        √(16 * Real.log ((d : ℝ) / √γ) / (n : ℝ)) := by
      split_ifs with h
      · have heq : 16 * Real.log ((d : ℝ) / √γ) = (n : ℝ) := le_antisymm hn3 h
        rw [heq, div_self hn_pos.ne', Real.sqrt_one]
      · rfl
    rw [hif]
    have h16 : √(16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h16, ← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have hpos3 : 0 ≤ (2 + r) * Real.log (d : ℝ) := mul_nonneg (by positivity) hlogd_nn
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (by nlinarith) hn_pos.le
  rw [spikedCovConcConst_def, add_mul, add_mul]
  exact add_le_add (add_le_add ht1 ht2) ht3

/-- **High-probability spiked covariance estimation error bound (Proposition 6 corollary,
`1 - 8\gamma`).** Under the generative rank-$1$ spiked Gaussian model with $n > 0$, $d \ge 2$,
$\tau \ge 0$, $\delta \ge 0$, $\gamma \in (0, 1/2)$, and
$n \ge \max(8\ln(\gamma^{-1}), 4\ln(d/\gamma), 16\ln(d/\sqrt{\gamma}))$, with probability at least
$1 - 8\gamma$, every global empirical risk minimizer $\widehat{\beta}$ of
`advPCARisk (X(\omega)) α δ` satisfies the combined $\Sigma_*$-norm estimation error bound. -/
theorem measureReal_advPCA_spiked_estimation_error_high_prob [IsProbabilityMeasure P]
    {n d : ℕ} (hn : 0 < n) (hd : 2 ≤ d) {τ δ γ : ℝ} (hτ : 0 ≤ τ) (hδ : 0 ≤ δ)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hn1 : 8 * Real.log γ⁻¹ ≤ (n : ℝ))
    (hn2 : 4 * Real.log ((d : ℝ) / γ) ≤ (n : ℝ))
    (hn3 : 16 * Real.log ((d : ℝ) / √γ) ≤ (n : ℝ))
    (α βStar : Fin d → ℝ) {z : Fin n → Ω → ℝ} {w : Fin n → Fin d → Ω → ℝ}
    (hdraw : IsSpikedGaussianMatrixDraw P z w) :
    let σ_y := √(quadForm (spikedCovMatrix τ βStar) (α - βStar))
    let X : Ω → Matrix (Fin n) (Fin d) ℝ := spikedDataMatrix τ βStar z w
    1 - 8 * γ ≤ P.real {ω | ∀ βHat : Fin d → ℝ, IsMinOn (advPCARisk (X ω) α δ) Set.univ βHat →
      quadForm (spikedCovMatrix τ βStar) (βHat - βStar) ≤
        spikedCovConcConst τ βStar γ * √(Real.log (d : ℝ) / (n : ℝ)) *
            l1VecNorm (βHat - βStar) ^ 2 +
          (4 / (n : ℝ)) * ((α - βStar) ⬝ᵥ ((X ω)ᵀ *ᵥ ((X ω) *ᵥ (βHat - βStar)))) +
          4 * δ * (√2 * σ_y / √Real.pi + (√2 * σ_y / √(n : ℝ)) * √(Real.log (γ⁻¹ / 2))) *
            max (l1VecNorm βStar - l1VecNorm βHat) 0 +
          2 * δ ^ 2 * (l1VecNorm βStar ^ 2 + l1VecNorm βHat ^ 2)} := by
  dsimp only
  set σ_y : ℝ := √(quadForm (spikedCovMatrix τ βStar) (α - βStar))
  set B_l1 : ℝ := √2 * σ_y / √Real.pi + (√2 * σ_y / √(n : ℝ)) * √(Real.log (γ⁻¹ / 2))
  set G_cov : Set Ω := {ω | matrixMaxNorm (spikedCovMatrix τ βStar -
    empiricalCovMatrix (spikedDataMatrix τ βStar z w ω)) ≤
      spikedCovConcConst τ βStar γ * √(Real.log (d : ℝ) / (n : ℝ))}
  set G_l1 : Set Ω := {ω | (1 / (n : ℝ)) *
    l1VecNorm (spikedDataMatrix τ βStar z w ω *ᵥ (α - βStar)) ≤ B_l1}
  have hcov := measureReal_matrixMaxNorm_spikedCov_sub_empiricalCov_sqrt_log_le hn hd hτ hγ
    hn1 hn2 hn3 βStar hdraw
  have hl1 := measureReal_spiked_l1VecNorm_le hn hτ hγ α βStar hdraw
  dsimp only at hl1
  have hcov_null : NullMeasurableSet G_cov P :=
    (aemeasurable_spikedCov_sub_empiricalCov τ βStar hdraw).nullMeasurable measurableSet_Iic
  have hl1_null : NullMeasurableSet G_l1 P :=
    (aemeasurable_l1_spikedDataMatrix_mulVec τ βStar (α - βStar) hdraw).nullMeasurable
      measurableSet_Iic
  have hE : P.real (G_covᶜ ∪ G_l1ᶜ) ≤ 8 * γ := by
    have hc1 := measureReal_compl_le_of_le hcov_null hcov
    have hc2 := measureReal_compl_le_of_le hl1_null hl1
    exact (measureReal_union_le _ _).trans (by linarith)
  have hsub : (G_covᶜ ∪ G_l1ᶜ)ᶜ ⊆ {ω | ∀ βHat : Fin d → ℝ,
      IsMinOn (advPCARisk (spikedDataMatrix τ βStar z w ω) α δ) Set.univ βHat →
        quadForm (spikedCovMatrix τ βStar) (βHat - βStar) ≤
          spikedCovConcConst τ βStar γ * √(Real.log (d : ℝ) / (n : ℝ)) *
              l1VecNorm (βHat - βStar) ^ 2 +
            (4 / (n : ℝ)) * ((α - βStar) ⬝ᵥ
              ((spikedDataMatrix τ βStar z w ω)ᵀ *ᵥ
                ((spikedDataMatrix τ βStar z w ω) *ᵥ (βHat - βStar)))) +
            4 * δ * B_l1 * max (l1VecNorm βStar - l1VecNorm βHat) 0 +
            2 * δ ^ 2 * (l1VecNorm βStar ^ 2 + l1VecNorm βHat ^ 2)} := fun ω hω βHat hmin ↦ by
    have hcov_ω : matrixMaxNorm (spikedCovMatrix τ βStar -
        empiricalCovMatrix (spikedDataMatrix τ βStar z w ω)) ≤
        spikedCovConcConst τ βStar γ * √(Real.log (d : ℝ) / (n : ℝ)) :=
      not_not.mp fun h ↦ hω (Or.inl h)
    have hl1_ω : (1 / (n : ℝ)) *
        l1VecNorm (spikedDataMatrix τ βStar z w ω *ᵥ (α - βStar)) ≤ B_l1 :=
      not_not.mp fun h ↦ hω (Or.inr h)
    have hdet := advPCA_spiked_estimation_error_l1_bound hn hτ hδ
      (spikedDataMatrix τ βStar z w ω) α βStar hmin
    have hterm1 : matrixMaxNorm (spikedCovMatrix τ βStar -
          empiricalCovMatrix (spikedDataMatrix τ βStar z w ω)) *
          l1VecNorm (βHat - βStar) ^ 2 ≤
        spikedCovConcConst τ βStar γ * √(Real.log (d : ℝ) / (n : ℝ)) *
          l1VecNorm (βHat - βStar) ^ 2 :=
      mul_le_mul_of_nonneg_right hcov_ω (sq_nonneg _)
    have hterm3 : (4 * δ / (n : ℝ)) *
          l1VecNorm (spikedDataMatrix τ βStar z w ω *ᵥ (α - βStar)) *
          (l1VecNorm βStar - l1VecNorm βHat) ≤
        4 * δ * B_l1 * max (l1VecNorm βStar - l1VecNorm βHat) 0 := by
      rw [show (4 * δ / (n : ℝ)) *
            l1VecNorm (spikedDataMatrix τ βStar z w ω *ᵥ (α - βStar)) =
          4 * δ * ((1 / (n : ℝ)) *
            l1VecNorm (spikedDataMatrix τ βStar z w ω *ᵥ (α - βStar))) by ring]
      calc 4 * δ * ((1 / (n : ℝ)) *
              l1VecNorm (spikedDataMatrix τ βStar z w ω *ᵥ (α - βStar))) *
            (l1VecNorm βStar - l1VecNorm βHat)
          ≤ 4 * δ * ((1 / (n : ℝ)) *
              l1VecNorm (spikedDataMatrix τ βStar z w ω *ᵥ (α - βStar))) *
            max (l1VecNorm βStar - l1VecNorm βHat) 0 :=
            mul_le_mul_of_nonneg_left (le_max_left _ _)
              (mul_nonneg (mul_nonneg (by norm_num) hδ)
                (mul_nonneg (by positivity) (l1VecNorm_nonneg _)))
        _ ≤ 4 * δ * B_l1 * max (l1VecNorm βStar - l1VecNorm βHat) 0 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hl1_ω (mul_nonneg (by norm_num) hδ))
              (le_max_right _ _)
    linarith
  exact le_trans (by linarith [one_sub_measureReal_le_compl (P := P) (G_covᶜ ∪ G_l1ᶜ)])
    (measureReal_mono hsub)

/-- Selector specialization of `measureReal_advPCA_spiked_estimation_error_high_prob` for any
family of empirical risk minimizers `βHat : Ω → Fin d → ℝ`. -/
theorem measureReal_advPCA_spiked_estimation_error_high_prob_selector [IsProbabilityMeasure P]
    {n d : ℕ} (hn : 0 < n) (hd : 2 ≤ d) {τ δ γ : ℝ} (hτ : 0 ≤ τ) (hδ : 0 ≤ δ)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hn1 : 8 * Real.log γ⁻¹ ≤ (n : ℝ))
    (hn2 : 4 * Real.log ((d : ℝ) / γ) ≤ (n : ℝ))
    (hn3 : 16 * Real.log ((d : ℝ) / √γ) ≤ (n : ℝ))
    (α βStar : Fin d → ℝ) {z : Fin n → Ω → ℝ} {w : Fin n → Fin d → Ω → ℝ}
    (hdraw : IsSpikedGaussianMatrixDraw P z w) (βHat : Ω → Fin d → ℝ)
    (hmin : ∀ ω : Ω, IsMinOn (advPCARisk (spikedDataMatrix τ βStar z w ω) α δ) Set.univ (βHat ω)) :
    let σ_y := √(quadForm (spikedCovMatrix τ βStar) (α - βStar))
    let X : Ω → Matrix (Fin n) (Fin d) ℝ := spikedDataMatrix τ βStar z w
    1 - 8 * γ ≤ P.real {ω |
      quadForm (spikedCovMatrix τ βStar) (βHat ω - βStar) ≤
        spikedCovConcConst τ βStar γ * √(Real.log (d : ℝ) / (n : ℝ)) *
            l1VecNorm (βHat ω - βStar) ^ 2 +
          (4 / (n : ℝ)) * ((α - βStar) ⬝ᵥ ((X ω)ᵀ *ᵥ ((X ω) *ᵥ (βHat ω - βStar)))) +
          4 * δ * (√2 * σ_y / √Real.pi + (√2 * σ_y / √(n : ℝ)) * √(Real.log (γ⁻¹ / 2))) *
            max (l1VecNorm βStar - l1VecNorm (βHat ω)) 0 +
          2 * δ ^ 2 * (l1VecNorm βStar ^ 2 + l1VecNorm (βHat ω) ^ 2)} :=
  (measureReal_advPCA_spiked_estimation_error_high_prob hn hd hτ hδ hγ hn1 hn2 hn3
    α βStar hdraw).trans (measureReal_mono fun ω hω ↦ hω (βHat ω) (hmin ω))

/-- **Non-degenerate probabilistic witness for Proposition 6 concentration.** On the canonical
Gaussian probability space `SpikedCanonicalSpace 100 2` with $n = 100$, $d = 2$, $\tau = 1$,
$\delta = 1/10$, $\gamma = 1/16$, $\beta_* = e_0$, and $\alpha = e_1 \ne \beta_*$, all sample-size
thresholds hold jointly and both the $\mathcal{O}(\sqrt{\ln(d)/n})$ covariance-gap bound and the
combined Proposition 6 estimation error bound hold with probability at least
$1 - 8\gamma = 1/2 > 0$. -/
theorem exists_nontrivial_spikedConcentration_witness :
    ∃ (n d : ℕ) (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀)
      (τ δ γ : ℝ) (α βStar : Fin d → ℝ)
      (z : Fin n → Ω₀ → ℝ) (w : Fin n → Fin d → Ω₀ → ℝ),
      IsProbabilityMeasure P₀ ∧ 0 < n ∧ 2 ≤ d ∧ 0 < τ ∧ 0 < δ ∧
      γ ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ l2VecNormSq βStar = 1 ∧ α ≠ βStar ∧
      IsSpikedGaussianMatrixDraw P₀ z w ∧
      8 * Real.log γ⁻¹ ≤ (n : ℝ) ∧
      4 * Real.log ((d : ℝ) / γ) ≤ (n : ℝ) ∧
      16 * Real.log ((d : ℝ) / √γ) ≤ (n : ℝ) ∧
      0 < 1 - 8 * γ ∧
      (let σ_y := √(quadForm (spikedCovMatrix τ βStar) (α - βStar))
       let X := spikedDataMatrix τ βStar z w
       1 - 6 * γ ≤ P₀.real {ω | matrixMaxNorm (spikedCovMatrix τ βStar -
         empiricalCovMatrix (X ω)) ≤
           spikedCovConcConst τ βStar γ * √(Real.log (d : ℝ) / (n : ℝ))} ∧
       1 - 8 * γ ≤ P₀.real {ω | ∀ βHat : Fin d → ℝ,
         IsMinOn (advPCARisk (X ω) α δ) Set.univ βHat →
           quadForm (spikedCovMatrix τ βStar) (βHat - βStar) ≤
             spikedCovConcConst τ βStar γ * √(Real.log (d : ℝ) / (n : ℝ)) *
                 l1VecNorm (βHat - βStar) ^ 2 +
               (4 / (n : ℝ)) * ((α - βStar) ⬝ᵥ ((X ω)ᵀ *ᵥ ((X ω) *ᵥ (βHat - βStar)))) +
               4 * δ * (√2 * σ_y / √Real.pi + (√2 * σ_y / √(n : ℝ)) * √(Real.log (γ⁻¹ / 2))) *
                 max (l1VecNorm βStar - l1VecNorm βHat) 0 +
               2 * δ ^ 2 * (l1VecNorm βStar ^ 2 + l1VecNorm βHat ^ 2)}) := by
  let βStar : Fin 2 → ℝ := ![1, 0]
  let α : Fin 2 → ℝ := ![0, 1]
  have hdraw := isSpikedGaussianMatrixDraw_canonical 100 2
  have hexp2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hlog_pow : ∀ k : ℕ, Real.log ((2 : ℝ) ^ (k + 1)) < ((k + 1 : ℕ) : ℝ) := fun k ↦ by
    rw [Real.log_lt_iff_lt_exp (by positivity), ← mul_one ((k + 1 : ℕ) : ℝ), Real.exp_nat_mul]
    exact pow_lt_pow_left₀ hexp2 zero_le_two (Nat.succ_ne_zero k)
  have hn1 : 8 * Real.log ((1 / 16 : ℝ)⁻¹) ≤ ((100 : ℕ) : ℝ) := by
    have h : Real.log (16 : ℝ) < 4 := by
      simpa [show (2 : ℝ) ^ (3 + 1) = 16 by norm_num] using hlog_pow 3
    norm_num; linarith
  have hn2 : 4 * Real.log ((2 : ℝ) / (1 / 16 : ℝ)) ≤ ((100 : ℕ) : ℝ) := by
    have h : Real.log (32 : ℝ) < 5 := by
      simpa [show (2 : ℝ) ^ (4 + 1) = 32 by norm_num] using hlog_pow 4
    norm_num; linarith
  have hn3 : 16 * Real.log ((2 : ℝ) / √(1 / 16 : ℝ)) ≤ ((100 : ℕ) : ℝ) := by
    have hsq : √(1 / 16 : ℝ) = 1 / 4 := by
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h : Real.log (8 : ℝ) < 3 := by
      simpa [show (2 : ℝ) ^ (2 + 1) = 8 by norm_num] using hlog_pow 2
    rw [hsq]; norm_num; linarith
  have hβ : l2VecNormSq βStar = 1 := by rw [l2VecNormSq_def, Fin.sum_univ_two]; norm_num [βStar]
  have hne : α ≠ βStar := fun h ↦ by
    have h0 := congrFun h 0; norm_num [α, βStar] at h0
  have hcov := measureReal_matrixMaxNorm_spikedCov_sub_empiricalCov_sqrt_log_le
    (P := spikedCanonicalMeasure 100 2) (τ := 1) (γ := 1 / 16) (by decide) le_rfl
    zero_le_one ⟨by norm_num, by norm_num⟩ hn1 hn2 hn3 βStar hdraw
  have hp6 := measureReal_advPCA_spiked_estimation_error_high_prob
    (P := spikedCanonicalMeasure 100 2) (τ := 1) (δ := 1 / 10) (γ := 1 / 16) (by decide) le_rfl
    zero_le_one (by norm_num) ⟨by norm_num, by norm_num⟩ hn1 hn2 hn3 α βStar hdraw
  exact ⟨100, 2, SpikedCanonicalSpace 100 2, inferInstance, spikedCanonicalMeasure 100 2,
    1, 1 / 10, 1 / 16, α, βStar, spikedCanonicalZ 100 2, spikedCanonicalW 100 2,
    inferInstance, by decide, le_rfl, zero_lt_one, by norm_num, ⟨by norm_num, by norm_num⟩,
    hβ, hne, hdraw, hn1, hn2, hn3, by norm_num, hcov, hp6⟩

end Papers.arxiv_2606_03553

end
