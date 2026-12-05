module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junjie Guo, "Forward Tangent-Centered
   Sinkhorn DRO: Exact Nominal Recovery from Optimal Transport to KL", arXiv:2610.30144 (v1),
   https://arxiv.org/abs/2610.30144v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30144.AsymptoticCalibration
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Generalized Chi-Square Spectral Decomposition and CDF Regularity

Formalizes the spectral decomposition of the asymptotic generalized chi-square limit
(`main.tex:350-354`, `appendix.tex:402-415`), zero-cost chi-square exactness, high-temperature
convergence to the Fisher chi-square law, and CDF continuity, strict monotonicity on
$[0, \infty)$, and positive quantile modulus for `arXiv:2610.30144v1`.

## Main declarations

* `generalizedChiSquareMeasure`: law of $\sum_r w_r \chi^2_{1, r}$ for independent $\chi^2_1$.
* `weightedHessianMatrix`, `rank_weightedHessianMatrix`, `weightedHessianPosEigs`,
  `weightedHessianPosEigs_pos`: positive semidefinite $(\Sigma^\star)^{1/2} H_{\gamma, p^\star}
  (\Sigma^\star)^{1/2}$ of rank $m - 1$ and its positive eigenvalues.
* `hasLaw_quadFormLp_generalizedChiSquare`, `exists_generalizedChiSquare_spectral`:
  $Z^{\mathsf T} H_{\gamma, p^\star} Z =_d \sum_{r=1}^{m-1} \lambda_r \chi^2_{1, r}$.
* `weightedHessianPosEigs_zero_cost`, `hasLaw_quadFormLp_zero_cost`,
  `tendstoInDistribution_inv_smul_quadFormLp_atTop`: $C = 0$ exact $\gamma \chi^2_{m-1}$ law
  and $\gamma \to \infty$ Fisher chi-square convergence.
* `continuous_cdf_generalizedChiSquareMeasure`,
  `strictMonoOn_cdf_generalizedChiSquareMeasure_Ici`,
  `asymptoticCalibrationQuantile`, `quantileModulus_asymptotic_pos`: CDF regularity and positive
  quantile modulus for $m \ge 2$.

## Source correspondence

* `main.tex` (`\label{thm:calibration}`, lines 350–355).
* `appendix.tex` (lines 402–415).

## Formalization notes

None.
-/

public section

open Finset Real Filter MeasureTheory ProbabilityTheory WithLp TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology RealInnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2610_30144

open scoped Papers.arxiv_2610_30144

section GeneralizedChiSquareDistribution

private lemma measurable_weightedSum {k : ℕ} (w : Fin k → ℝ) :
    Measurable (fun y : Fin k → ℝ ↦ ∑ r, w r * y r) :=
  Finset.measurable_sum _ fun r _ ↦ measurable_const.mul (measurable_pi_apply r)

/-- Law of a weighted sum $\sum_{r=0}^{k-1} w_r \chi^2_{1, r}$ of $k$ independent $\chi^2_1$
random variables. -/
noncomputable def generalizedChiSquareMeasure {k : ℕ} (w : Fin k → ℝ) : Measure ℝ :=
  (Measure.pi fun _ : Fin k ↦ chiSquaredMeasure 1).map (fun y ↦ ∑ r, w r * y r)

lemma generalizedChiSquareMeasure_def {k : ℕ} (w : Fin k → ℝ) :
    generalizedChiSquareMeasure w =
      (Measure.pi fun _ : Fin k ↦ chiSquaredMeasure 1).map (fun y ↦ ∑ r, w r * y r) :=
  (rfl)

scoped instance isProbabilityMeasure_generalizedChiSquareMeasure {k : ℕ} (w : Fin k → ℝ) :
    IsProbabilityMeasure (generalizedChiSquareMeasure w) := by
  have := isProbabilityMeasure_chiSquaredMeasure zero_le_one
  rw [generalizedChiSquareMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_weightedSum w).aemeasurable).mpr
    inferInstance

/-- For $k = 0$, the empty weighted sum has Dirac law $\delta_0$. -/
theorem generalizedChiSquareMeasure_zero (w : Fin 0 → ℝ) :
    generalizedChiSquareMeasure w = Measure.dirac 0 := by
  have := isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have hzero : (fun y : Fin 0 → ℝ ↦ ∑ r, w r * y r) = fun _ ↦ (0 : ℝ) := by ext y; simp
  rw [generalizedChiSquareMeasure_def, hzero, Measure.map_const, measure_univ, one_smul]

/-- For equal weights $w_r \equiv c$, the generalized chi-square law equals the scaled
$\chi^2_k$ distribution $c \cdot \chi^2_k$. -/
theorem generalizedChiSquareMeasure_const_eq {k : ℕ} (c : ℝ) :
    generalizedChiSquareMeasure (fun _ : Fin k ↦ c) =
      (chiSquaredMeasure (k : ℝ)).map (c * ·) := by
  have := isProbabilityMeasure_chiSquaredMeasure zero_le_one
  let P_pi : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ chiSquaredMeasure 1
  have hindep : iIndepFun (fun (r : Fin k) (y : Fin k → ℝ) ↦ y r) P_pi :=
    ProbabilityTheory.iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hlaw (r : Fin k) : HasLaw (fun y : Fin k → ℝ ↦ y r) (chiSquaredMeasure 1) P_pi :=
    ⟨(measurable_pi_apply r).aemeasurable, (measurePreserving_eval _ r).map_eq⟩
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_chiSquared hindep hlaw
  rw [show (∑ _ : Fin k, (1 : ℝ)) = (k : ℝ) by simp] at hsum
  rw [generalizedChiSquareMeasure_def, ← hsum.map_eq, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; ext y; simp [Finset.mul_sum]

/-- A generalized chi-square distribution with nonnegative weights is supported on
$[0, \infty)$. -/
theorem ae_nonneg_generalizedChiSquareMeasure {k : ℕ} {w : Fin k → ℝ} (hw : ∀ r, 0 ≤ w r) :
    ∀ᵐ x ∂generalizedChiSquareMeasure w, 0 ≤ x := by
  have := isProbabilityMeasure_chiSquaredMeasure zero_le_one
  rw [generalizedChiSquareMeasure_def,
    ae_map_iff (measurable_weightedSum w).aemeasurable measurableSet_Ici]
  have hcoord : ∀ r : Fin k, ∀ᵐ y ∂(Measure.pi fun _ : Fin k ↦ chiSquaredMeasure 1), 0 ≤ y r :=
    fun r ↦ (measurePreserving_eval _ r).quasiMeasurePreserving.ae
      (ae_nonneg_chiSquaredMeasure 1)
  exact (ae_all_iff.mpr hcoord).mono fun y hy ↦
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (hw r) (hy r)

end GeneralizedChiSquareDistribution

section WeightedHessianSpectrum

variable {m : ℕ}

/-- Symmetry of $H_{\gamma, p}(u)$ as a Hermitian matrix. -/
theorem localMetricH_isHermitian (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) (p u : Fin m → ℝ) :
    (localMetricH C γ p u).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact localMetricH_transpose C γ p u

/-- Positive semidefiniteness of $H_{\gamma, p}(u)$ on $\mathbb{R}^m$ for $\gamma > 0$ and
$p \in \Delta_m^\circ$. -/
theorem localMetricH_posSemidef (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ)
    {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m) (u : Fin m → ℝ) :
    (localMetricH C γ p u).PosSemidef := by
  have : NeZero m := neZero_of_mem_simplex (interiorSimplex_subset_simplex m hp)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (localMetricH_isHermitian C γ p u) fun x ↦ ?_
  set H := localMetricH C γ p u
  let c : ℝ := (∑ j, x j) / (m : ℝ)
  let v : Fin m → ℝ := fun j ↦ x j - c
  have hx_eq : x = v + c • onesVec m := by ext j; simp [v]
  have hH_mul : H.mulVec x = H.mulVec v := by
    rw [hx_eq, Matrix.mulVec_add, Matrix.mulVec_smul, localMetricH_mulVec_onesVec C hγ hp u,
      smul_zero, add_zero]
  have hdot_ones : dotProduct (onesVec m) (H.mulVec v) = 0 := by
    simpa [dotProduct] using
      mem_tangentSpace_iff.1 (localMetricH_mulVec_mem_tangentSpace C hγ hp u v)
  have hdot : star x ⬝ᵥ H.mulVec x = ∑ j, ∑ k, v j * (H j k * v k) := by
    rw [star_trivial, hH_mul, hx_eq, add_dotProduct, smul_dotProduct, hdot_ones, smul_zero,
      add_zero, symm_quadraticForm_eq_dot_mulVec (localMetricH_transpose C γ p u) v]
    rfl
  rw [hdot]
  by_cases hv0 : v = 0
  · simp [hv0]
  · exact (localMetricH_quadraticForm_pos C hγ hp u (sub_mean_mem_tangentSpace x) hv0).le

/-- Weighted asymptotic Hessian matrix $(\Sigma^\star)^{1/2} H_{\gamma, p} (\Sigma^\star)^{1/2}$
where $\Sigma^\star = \mathrm{Diag}(p) - p p^{\mathsf T}$. -/
noncomputable def weightedHessianMatrix (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (p : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  CFC.sqrt (multinomialCov p) * localMetricH C γ p (semiDualPotential C γ p p) *
    CFC.sqrt (multinomialCov p)

lemma weightedHessianMatrix_def (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) (p : Fin m → ℝ) :
    weightedHessianMatrix C γ p =
      CFC.sqrt (multinomialCov p) * localMetricH C γ p (semiDualPotential C γ p p) *
        CFC.sqrt (multinomialCov p) :=
  (rfl)

/-- The weighted Hessian matrix $(\Sigma^\star)^{1/2} H_{\gamma, p} (\Sigma^\star)^{1/2}$ is
Hermitian. -/
theorem weightedHessianMatrix_isHermitian (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (p : Fin m → ℝ) :
    (weightedHessianMatrix C γ p).IsHermitian :=
  Matrix.isHermitian_sqrt_mul_mul_sqrt (multinomialCov p) (localMetricH_isHermitian C γ p _)

private lemma inner_toEuclideanLin_eq_dotProduct (M : Matrix (Fin m) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    inner ℝ v (M.toEuclideanLin v) = star v.ofLp ⬝ᵥ M.mulVec v.ofLp := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    dotProduct_comm]

/-- The weighted Hessian matrix $(\Sigma^\star)^{1/2} H_{\gamma, p} (\Sigma^\star)^{1/2}$ is
positive semidefinite for $\gamma > 0$ and $p \in \Delta_m^\circ$. -/
theorem weightedHessianMatrix_posSemidef (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ)
    {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m) :
    (weightedHessianMatrix C γ p).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (weightedHessianMatrix_isHermitian C γ p) fun x ↦ ?_
  set H := localMetricH C γ p (semiDualPotential C γ p p)
  let xLp : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 x
  let y : EuclideanSpace ℝ (Fin m) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (multinomialCov p)) xLp
  rw [show star x ⬝ᵥ (weightedHessianMatrix C γ p).mulVec x =
      inner ℝ xLp ((weightedHessianMatrix C γ p).toEuclideanLin xLp) from
    (inner_toEuclideanLin_eq_dotProduct _ xLp).symm, weightedHessianMatrix_def,
    ← Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin, inner_toEuclideanLin_eq_dotProduct]
  exact (localMetricH_posSemidef C hγ hp _).dotProduct_mulVec_nonneg y.ofLp

lemma sqrt_multinomialCov_isHermitian (p : Fin m → ℝ) :
    (CFC.sqrt (multinomialCov p)).IsHermitian :=
  (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (multinomialCov p))).isHermitian

lemma sqrt_multinomialCov_mulVec_onesVec {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m) :
    (CFC.sqrt (multinomialCov p)).mulVec (onesVec m) = 0 := by
  have : NeZero m := neZero_of_mem_simplex (interiorSimplex_subset_simplex m hp)
  set S := multinomialCov p
  set R := CFC.sqrt S
  have hRR : R * R = S := CFC.sqrt_mul_sqrt_self S
    (multinomialCov_posSemidef (interiorSimplex_subset_simplex m hp)).nonneg
  have hS_ones : S.mulVec (onesVec m) = 0 := by
    change (multinomialCov p).mulVec (onesVec m) = 0
    rw [← localCovarianceM_zero_cost_eq_multinomialCov hp zero_lt_one]
    exact localCovarianceM_mulVec_onesVec 0 1 p (semiDualPotential 0 1 p p)
  let xLp : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (onesVec m)
  have hR_symm : R.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (sqrt_multinomialCov_isHermitian p)
  have hnorm_sq : ‖R.toEuclideanLin xLp‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, hR_symm xLp (R.toEuclideanLin xLp)]
    have hRx : R.toEuclideanLin (R.toEuclideanLin xLp) = 0 := by
      ext j
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, ← hRR, xLp] using
        congrFun hS_ones j
    rw [hRx, inner_zero_right]
  exact congrArg WithLp.ofLp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq))

/-- Kernel characterization: $\ker((\Sigma^\star)^{1/2} H_{\gamma, p} (\Sigma^\star)^{1/2}) =
\mathrm{span}\{\mathbf{1}\}$ for $\gamma > 0$ and $p \in \Delta_m^\circ$. -/
theorem ker_weightedHessianMatrix_toEuclideanLin (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ}
    (hγ : 0 < γ) {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m) :
    LinearMap.ker (weightedHessianMatrix C γ p).toEuclideanLin =
      Submodule.span ℝ {WithLp.toLp 2 (onesVec m)} := by
  have : NeZero m := neZero_of_mem_simplex (interiorSimplex_subset_simplex m hp)
  set S := multinomialCov p
  set R := CFC.sqrt S
  set H := localMetricH C γ p (semiDualPotential C γ p p)
  set K := weightedHessianMatrix C γ p
  have hRR : R * R = S := CFC.sqrt_mul_sqrt_self S
    (multinomialCov_posSemidef (interiorSimplex_subset_simplex m hp)).nonneg
  refine le_antisymm ?_ ?_
  · intro x hx
    have hinner0 : inner ℝ x (K.toEuclideanLin x) = 0 := by
      rw [LinearMap.mem_ker.mp hx, inner_zero_right]
    dsimp only [K] at hinner0
    rw [weightedHessianMatrix_def, ← Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin] at hinner0
    set y : EuclideanSpace ℝ (Fin m) := Matrix.toEuclideanCLM (𝕜 := ℝ) R x
    have hy_tang : y.ofLp ∈ tangentSpace m := by
      rw [mem_tangentSpace_iff]
      have hR_ones : R.toEuclideanLin (WithLp.toLp 2 (onesVec m)) = 0 := by
        ext j; exact congrFun (sqrt_multinomialCov_mulVec_onesVec hp) j
      have hR_symm : R.toEuclideanLin.IsSymmetric :=
        Matrix.isSymmetric_toEuclideanLin_iff.mpr (sqrt_multinomialCov_isHermitian p)
      have hsum : ∑ j, y.ofLp j = inner ℝ (WithLp.toLp 2 (onesVec m)) (R.toEuclideanLin x) := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, onesVec_apply,
          show y = R.toEuclideanLin x from rfl]
      rw [hsum, ← hR_symm (WithLp.toLp 2 (onesVec m)) x, hR_ones, inner_zero_left]
    have hqf0 : ∑ j, ∑ k, y.ofLp j * (H j k * y.ofLp k) = 0 := by
      rw [symm_quadraticForm_eq_dot_mulVec (localMetricH_transpose C γ p _) y.ofLp]
      rw [inner_toEuclideanLin_eq_dotProduct, star_trivial] at hinner0; exact hinner0
    have hy0 : y.ofLp = 0 := by
      by_contra hne
      exact (localMetricH_quadraticForm_pos C hγ hp _ hy_tang hne).ne' hqf0
    have hRx : R.mulVec x.ofLp = 0 := by
      simpa [y, Matrix.toEuclideanCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
        using hy0
    have hSx : (localCovarianceM 0 1 p (semiDualPotential 0 1 p p)).mulVec x.ofLp = 0 := by
      rw [localCovarianceM_zero_cost_eq_multinomialCov hp zero_lt_one]
      change S.mulVec x.ofLp = 0
      rw [← hRR, ← Matrix.mulVec_mulVec, hRx, Matrix.mulVec_zero]
    obtain ⟨c, hc⟩ := (localCovarianceM_mulVec_eq_zero_iff 0 zero_lt_one hp _ x.ofLp).1 hSx
    rw [show x = c • WithLp.toLp 2 (onesVec m) by ext j; simp [hc j]]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker]
    have hK_ones : K.mulVec (onesVec m) = 0 := by
      dsimp only [K]
      rw [weightedHessianMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        sqrt_multinomialCov_mulVec_onesVec hp, Matrix.mulVec_zero, Matrix.mulVec_zero]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, hK_ones]; rfl

/-- Rank of the weighted Hessian: $\mathrm{rank}((\Sigma^\star)^{1/2} H_{\gamma, p}
(\Sigma^\star)^{1/2}) = m - 1$ for $\gamma > 0$ and $p \in \Delta_m^\circ$. -/
theorem rank_weightedHessianMatrix (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ)
    {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m) :
    (weightedHessianMatrix C γ p).rank = m - 1 := by
  have : NeZero m := neZero_of_mem_simplex (interiorSimplex_subset_simplex m hp)
  have h1 : WithLp.toLp 2 (onesVec m) ≠ (0 : EuclideanSpace ℝ (Fin m)) := fun h0 ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp ⟨0, NeZero.pos m⟩) h0
    simp at this
  have hker :
      Module.finrank ℝ (LinearMap.ker (weightedHessianMatrix C γ p).toEuclideanLin) = 1 := by
    rw [ker_weightedHessianMatrix_toEuclideanLin C hγ hp, finrank_span_singleton h1]
  have hrk := LinearMap.finrank_range_add_finrank_ker (weightedHessianMatrix C γ p).toEuclideanLin
  rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, hker, finrank_euclideanSpace_fin] at hrk
  omega

/-- The $m - 1$ leading sorted eigenvalues $\lambda_0 \ge \cdots \ge \lambda_{m-2}$ of
$(\Sigma^\star)^{1/2} H_{\gamma, p} (\Sigma^\star)^{1/2}$. -/
noncomputable def weightedHessianPosEigs (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (p : Fin m → ℝ) (r : Fin (m - 1)) : ℝ :=
  (weightedHessianMatrix_isHermitian C γ p).eigenvalues₀
    ⟨r.1, (Nat.lt_of_lt_of_le r.2 (Nat.sub_le m 1)).trans_eq (Fintype.card_fin m).symm⟩

lemma weightedHessianPosEigs_def (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) (p : Fin m → ℝ)
    (r : Fin (m - 1)) :
    weightedHessianPosEigs C γ p r =
      (weightedHessianMatrix_isHermitian C γ p).eigenvalues₀
        ⟨r.1, (Nat.lt_of_lt_of_le r.2 (Nat.sub_le m 1)).trans_eq (Fintype.card_fin m).symm⟩ :=
  (rfl)

/-- Every sorted eigenvalue of $(\Sigma^\star)^{1/2} H_{\gamma, p} (\Sigma^\star)^{1/2}$ at
index $i \ge m - 1$ is zero. -/
theorem weightedHessianMatrix_eigenvalues₀_eq_zero_of_ge (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ}
    (hγ : 0 < γ) {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m)
    (i : Fin (Fintype.card (Fin m))) (hi : m - 1 ≤ i.1) :
    (weightedHessianMatrix_isHermitian C γ p).eigenvalues₀ i = 0 :=
  (weightedHessianMatrix_posSemidef C hγ hp).eigenvalues₀_eq_zero_of_rank_le
    (rank_weightedHessianMatrix C hγ hp).le i hi

/-- All $m - 1$ leading sorted eigenvalues of
$(\Sigma^\star)^{1/2} H_{\gamma, p} (\Sigma^\star)^{1/2}$ are strictly positive. -/
theorem weightedHessianPosEigs_pos (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ)
    {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m) (r : Fin (m - 1)) :
    0 < weightedHessianPosEigs C γ p r := by
  classical
  set hK := weightedHessianMatrix_isHermitian C γ p
  let s_nz : Finset (Fin (Fintype.card (Fin m))) := Finset.univ.filter (hK.eigenvalues₀ · ≠ 0)
  let s_lt : Finset (Fin (Fintype.card (Fin m))) := Finset.univ.filter (·.1 < m - 1)
  have hsub : s_nz ⊆ s_lt := fun i hi ↦ by
    simp only [s_nz, s_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_contra hnot
    exact hi (weightedHessianMatrix_eigenvalues₀_eq_zero_of_ge C hγ hp i (not_lt.mp hnot))
  have hcard_nz : s_nz.card = m - 1 := by
    have h1 := hK.rank_eq_card_non_zero_eigenvalues₀
    rw [rank_weightedHessianMatrix C hγ hp, Fintype.card_subtype] at h1
    exact h1.symm
  have hcard_lt : s_lt.card = m - 1 := by
    have hle : m - 1 ≤ Fintype.card (Fin m) := (Nat.sub_le m 1).trans_eq (Fintype.card_fin m).symm
    let f : Fin (m - 1) ≃ {i : Fin (Fintype.card (Fin m)) // i.1 < m - 1} :=
      ⟨fun j ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 hle⟩, j.2⟩, fun i ↦ ⟨i.1.1, i.2⟩,
        fun _ ↦ rfl, fun _ ↦ Subtype.ext (Fin.ext rfl)⟩
    rw [← Fintype.card_fin (m - 1), Fintype.card_congr f, Fintype.card_subtype]
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard_nz, hcard_lt])
  let ir : Fin (Fintype.card (Fin m)) :=
    ⟨r.1, (Nat.lt_of_lt_of_le r.2 (Nat.sub_le m 1)).trans_eq (Fintype.card_fin m).symm⟩
  have hir_mem : ir ∈ s_nz := by rw [heq]; simp [s_lt, ir, r.2]
  simp only [s_nz, Finset.mem_filter, Finset.mem_univ, true_and] at hir_mem
  exact lt_of_le_of_ne ((weightedHessianMatrix_posSemidef C hγ hp).eigenvalues₀_nonneg ir)
    (Ne.symm hir_mem)

end WeightedHessianSpectrum

section SpectralRepresentation

variable {m : ℕ}

private lemma quadFormLp_eq_inner_toEuclideanLin {H : Matrix (Fin m) (Fin m) ℝ}
    (hH_symm : Hᵀ = H) (y : EuclideanSpace ℝ (Fin m)) :
    quadFormLp H y = inner ℝ y (H.toEuclideanLin y) := by
  rw [quadFormLp_def, quadFormVec_def, symm_quadraticForm_eq_dot_mulVec hH_symm y.ofLp,
    inner_toEuclideanLin_eq_dotProduct, star_trivial]; rfl

/-- **Spectral generalized chi-square representation** (`main.tex:350-352`,
`appendix.tex:402-404`): if $Z \sim \mathcal{N}(0, \Sigma^\star)$ with $\Sigma^\star =
\mathrm{Diag}(p^\star) - p^\star (p^\star)^{\mathsf T}$ and $p^\star \in \Delta_m^\circ$, then
$Z^{\mathsf T} H_{\gamma, p^\star} Z$ has the generalized chi-square law
$\sum_{r=0}^{m-2} \lambda_r \chi^2_{1, r}$, where $\lambda_0, \ldots, \lambda_{m-2} > 0$ are
the positive eigenvalues of $(\Sigma^\star)^{1/2} H_{\gamma, p^\star} (\Sigma^\star)^{1/2}$. -/
theorem hasLaw_quadFormLp_generalizedChiSquare
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {Z : Ω' → EuclideanSpace ℝ (Fin m)}
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ)
    {p_star : Fin m → ℝ} (hp_star : p_star ∈ interiorSimplex m)
    (hZ : HasLaw Z (multivariateGaussian 0 (multinomialCov p_star)) P') :
    HasLaw
      (fun ω' ↦ quadFormLp (localMetricH C γ p_star (semiDualPotential C γ p_star p_star))
        (Z ω'))
      (generalizedChiSquareMeasure (weightedHessianPosEigs C γ p_star)) P' := by
  have : NeZero m := neZero_of_mem_simplex (interiorSimplex_subset_simplex m hp_star)
  set S := multinomialCov p_star
  set H := localMetricH C γ p_star (semiDualPotential C γ p_star p_star)
  set K := weightedHessianMatrix C γ p_star
  set hK := weightedHessianMatrix_isHermitian C γ p_star
  have hQ_meas : Measurable (quadFormLp H) := (continuous_quadFormLp H).measurable
  refine ⟨hQ_meas.comp_aemeasurable hZ.aemeasurable, ?_⟩
  change Measure.map (quadFormLp H ∘ Z) P' = _
  rw [((⟨hQ_meas.aemeasurable, rfl⟩ : HasLaw (quadFormLp H) _ _).comp hZ).map_eq,
    multivariateGaussian_zero_eq_map_stdGaussian_sqrt S,
    Measure.map_map hQ_meas (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)).continuous.measurable]
  have hquad_K : quadFormLp H ∘ (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)) =
      fun x : EuclideanSpace ℝ (Fin m) ↦ inner ℝ x (K.toEuclideanLin x) := by
    ext x
    rw [Function.comp_apply,
      quadFormLp_eq_inner_toEuclideanLin (localMetricH_transpose C γ p_star _),
      Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin]; rfl
  let e : Fin (Fintype.card (Fin m)) ≃ Fin m :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
  let b := hK.eigenvectorBasis.reindex e.symm
  have hinner_b :
      Measurable (fun x : EuclideanSpace ℝ (Fin m) ↦ inner ℝ x (K.toEuclideanLin x)) :=
    (continuous_id.inner K.toEuclideanLin.continuous_of_finiteDimensional).measurable
  rw [hquad_K, stdGaussian_eq_map_pi_orthonormalBasis b, Measure.map_map hinner_b (by fun_prop)]
  have hinner_coord :
      (fun x ↦ inner ℝ x (K.toEuclideanLin x)) ∘
        (fun x : Fin (Fintype.card (Fin m)) → ℝ ↦ ∑ i, x i • b i) =
      fun x ↦ ∑ i : Fin (Fintype.card (Fin m)), hK.eigenvalues₀ i * x i ^ 2 := by
    ext x
    have hsum_eq : (∑ i : Fin (Fintype.card (Fin m)), x i • b i) =
        ∑ j : Fin m, x (e.symm j) • hK.eigenvectorBasis j := by
      simp_rw [show ∀ i, b i = hK.eigenvectorBasis (e i) from fun i ↦ by simp [b]]
      exact Fintype.sum_equiv e _ _ fun i ↦ by simp
    rw [Function.comp_apply, hsum_eq, hK.inner_toEuclideanLin_sum_smul_eigenvectorBasis]
    refine Fintype.sum_equiv e.symm _ _ fun j ↦ ?_
    have hej := hK.eigenvalues_apply_equivOfCardEq (e.symm j)
    rw [Equiv.apply_symm_apply] at hej; simp [hej]
  have hcard_eq : (m - 1) + 1 = Fintype.card (Fin m) :=
    (Nat.sub_add_cancel (NeZero.pos m)).trans (Fintype.card_fin m).symm
  let e_succ : Fin ((m - 1) + 1) ≃ Fin (Fintype.card (Fin m)) :=
    (Fin.castOrderIso hcard_eq).toEquiv
  rw [hinner_coord, (measurePreserving_piCongrLeft
      (fun _ : Fin (Fintype.card (Fin m)) ↦ gaussianReal (0 : ℝ) 1) e_succ).map_eq.symm,
    Measure.map_map (by fun_prop) (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e_succ).measurable]
  have hsum_succ :
      (fun x : Fin (Fintype.card (Fin m)) → ℝ ↦ ∑ i, hK.eigenvalues₀ i * x i ^ 2) ∘
        MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e_succ =
      (fun z : Fin (m - 1) → ℝ ↦ ∑ r, weightedHessianPosEigs C γ p_star r * z r ^ 2) ∘
        (fun x : Fin ((m - 1) + 1) → ℝ ↦ fun r : Fin (m - 1) ↦ x r.castSucc) := by
    ext x
    have hreidx := (Fintype.sum_equiv e_succ (fun k ↦ hK.eigenvalues₀ (e_succ k) * x k ^ 2)
      (fun i ↦ hK.eigenvalues₀ i * ((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e_succ x) i) ^ 2)
      fun k ↦ by rw [MeasurableEquiv.piCongrLeft_apply_apply]).symm
    rw [Function.comp_apply, hreidx, Fin.sum_univ_castSucc,
      weightedHessianMatrix_eigenvalues₀_eq_zero_of_ge C hγ hp_star _ (by simp [e_succ]),
      zero_mul, add_zero]; rfl
  have hmp_proj : MeasurePreserving
      (fun x : Fin ((m - 1) + 1) → ℝ ↦ fun r : Fin (m - 1) ↦ x r.castSucc)
      (Measure.pi fun _ : Fin ((m - 1) + 1) ↦ gaussianReal (0 : ℝ) 1)
      (Measure.pi fun _ : Fin (m - 1) ↦ gaussianReal (0 : ℝ) 1) := by
    rw [show (fun x : Fin ((m - 1) + 1) → ℝ ↦ fun r : Fin (m - 1) ↦ x r.castSucc) =
        Prod.snd ∘ MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) (Fin.last (m - 1)) by
      ext x r; simp [MeasurableEquiv.piFinSuccAbove_apply, Fin.init_def]]
    exact measurePreserving_snd.comp (measurePreserving_piFinSuccAbove
      (fun _ : Fin ((m - 1) + 1) ↦ gaussianReal (0 : ℝ) 1) (Fin.last (m - 1)))
  have hsq_pi :
      (Measure.pi fun _ : Fin (m - 1) ↦ gaussianReal (0 : ℝ) 1).map
        (fun z : Fin (m - 1) → ℝ ↦ fun r ↦ z r ^ 2) =
      Measure.pi fun _ : Fin (m - 1) ↦ chiSquaredMeasure 1 := by
    rw [Measure.pi_map_pi fun _ ↦ (by fun_prop : AEMeasurable (fun t : ℝ ↦ t ^ 2) _)]
    simp_rw [gaussianReal_map_sq]
  rw [hsum_succ, ← Measure.map_map (by fun_prop) hmp_proj.measurable, hmp_proj.map_eq,
    generalizedChiSquareMeasure_def, ← hsq_pi, Measure.map_map (by fun_prop) (by fun_prop)]; rfl

/-- Explicit `main.tex:352` spectral formulation: there exist i.i.d. $\chi^2_1$ random variables
$\chi_0, \ldots, \chi_{m-2}$ on a probability space $(\Omega_\chi, \mathbb{P}_\chi)$ such that
$Z^{\mathsf T} H_{\gamma, p^\star} Z =_d \sum_{r=0}^{m-2} \lambda_r \chi_r$. -/
theorem exists_generalizedChiSquare_spectral
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {Z : Ω' → EuclideanSpace ℝ (Fin m)}
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ)
    {p_star : Fin m → ℝ} (hp_star : p_star ∈ interiorSimplex m)
    (hZ : HasLaw Z (multivariateGaussian 0 (multinomialCov p_star)) P') :
    ∃ (Ω_χ : Type) (_ : MeasurableSpace Ω_χ) (P_χ : Measure Ω_χ)
      (χ : Fin (m - 1) → Ω_χ → ℝ),
      IsProbabilityMeasure P_χ ∧ iIndepFun χ P_χ ∧
        (∀ r, HasLaw (χ r) (chiSquaredMeasure 1) P_χ) ∧
        P'.map (fun ω' ↦
          quadFormLp (localMetricH C γ p_star (semiDualPotential C γ p_star p_star)) (Z ω')) =
        P_χ.map (fun ω ↦ ∑ r, weightedHessianPosEigs C γ p_star r * χ r ω) := by
  have := isProbabilityMeasure_chiSquaredMeasure zero_le_one
  refine ⟨Fin (m - 1) → ℝ, inferInstance, Measure.pi fun _ ↦ chiSquaredMeasure 1,
    fun r ω ↦ ω r, inferInstance,
    ProbabilityTheory.iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id,
    fun r ↦ ⟨(measurable_pi_apply r).aemeasurable, (measurePreserving_eval _ r).map_eq⟩,
    (hasLaw_quadFormLp_generalizedChiSquare C hγ hp_star hZ).map_eq⟩

end SpectralRepresentation

section ZeroCostAndHighTemperature

variable {m : ℕ}

private lemma mulVec_tangentSpace_of_sqrt_multinomialCov {p : Fin m → ℝ}
    (hp : p ∈ interiorSimplex m) (v : Fin m → ℝ) :
    (CFC.sqrt (multinomialCov p)).mulVec v ∈ tangentSpace m := by
  rw [mem_tangentSpace_iff]
  have hR_trans : (CFC.sqrt (multinomialCov p))ᵀ = CFC.sqrt (multinomialCov p) := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      sqrt_multinomialCov_isHermitian p
  have hdot : dotProduct (onesVec m) ((CFC.sqrt (multinomialCov p)).mulVec v) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hR_trans,
      sqrt_multinomialCov_mulVec_onesVec hp, zero_dotProduct]
  simpa [dotProduct, onesVec_apply] using hdot

private lemma weightedHessianMatrix_zero_cost_mulVec {γ : ℝ} (hγ : 0 < γ)
    {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m) {v : Fin m → ℝ} (hv : v ∈ tangentSpace m) :
    (weightedHessianMatrix 0 γ p).mulVec v = γ • v := by
  have : NeZero m := neZero_of_mem_simplex (interiorSimplex_subset_simplex m hp)
  set S := multinomialCov p
  set R := CFC.sqrt S
  have hRR : R * R = S := CFC.sqrt_mul_sqrt_self S
    (multinomialCov_posSemidef (interiorSimplex_subset_simplex m hp)).nonneg
  have hH0 : localMetricH 0 γ p (semiDualPotential 0 γ p p) = γ • matrixMoorePenrose S := by
    simpa [smul_smul, mul_inv_cancel₀ hγ.ne'] using
      congrArg (γ • ·) (inv_smul_localMetricH_zero_cost_eq hp hγ)
  rw [weightedHessianMatrix_def, hH0, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec]
  congr 1
  let y : Fin m → ℝ := R.mulVec v
  have hy_tang : y ∈ tangentSpace m := mulVec_tangentSpace_of_sqrt_multinomialCov hp v
  let z : Fin m → ℝ := (matrixMoorePenrose S).mulVec y
  have hSz : S.mulVec z = y := by
    dsimp only [z, S]
    rw [← localCovarianceM_zero_cost_eq_multinomialCov hp zero_lt_one]
    exact localCovarianceM_mulVec_matrixMoorePenrose 0 zero_lt_one hp _ hy_tang
  let w : Fin m → ℝ := R.mulVec z - v
  have hw_tang : w ∈ tangentSpace m :=
    (tangentSpace m).sub_mem (mulVec_tangentSpace_of_sqrt_multinomialCov hp z) hv
  have hSw : (localCovarianceM 0 1 p (semiDualPotential 0 1 p p)).mulVec w = 0 := by
    have hRw : R.mulVec w = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hRR, hSz, sub_self]
    rw [localCovarianceM_zero_cost_eq_multinomialCov hp zero_lt_one]
    change S.mulVec w = 0
    rw [← hRR, ← Matrix.mulVec_mulVec, hRw, Matrix.mulVec_zero]
  obtain ⟨c, hc⟩ := (localCovarianceM_mulVec_eq_zero_iff 0 zero_lt_one hp _ w).1 hSw
  have hmc : (m : ℝ) * c = 0 := by
    calc (m : ℝ) * c = ∑ j, w j := by simp [hc]
      _ = 0 := mem_tangentSpace_iff.1 hw_tang
  have hc0 : c = 0 := (mul_eq_zero.mp hmc).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne m))
  have hw0 : w = 0 := funext fun j ↦ by simp [hc j, hc0]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact sub_eq_zero.mp hw0

/-- When $C = 0$, all $m - 1$ positive eigenvalues of
$(\Sigma^\star)^{1/2} H_{\gamma, p} (\Sigma^\star)^{1/2}$ equal $\gamma$ (`main.tex:354`,
`appendix.tex:409`). -/
theorem weightedHessianPosEigs_zero_cost {γ : ℝ} (hγ : 0 < γ) {p : Fin m → ℝ}
    (hp : p ∈ interiorSimplex m) (r : Fin (m - 1)) :
    weightedHessianPosEigs 0 γ p r = γ := by
  set hK := weightedHessianMatrix_isHermitian (0 : Matrix (Fin m) (Fin m) ℝ) γ p
  let e : Fin (Fintype.card (Fin m)) ≃ Fin m :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
  let ir : Fin (Fintype.card (Fin m)) :=
    ⟨r.1, (Nat.lt_of_lt_of_le r.2 (Nat.sub_le m 1)).trans_eq (Fintype.card_fin m).symm⟩
  let j : Fin m := e ir
  let v : EuclideanSpace ℝ (Fin m) := hK.eigenvectorBasis j
  have hv_eig : (weightedHessianMatrix 0 γ p).toEuclideanLin v =
      weightedHessianPosEigs 0 γ p r • v := by
    rw [weightedHessianPosEigs_def, ← hK.eigenvalues_apply_equivOfCardEq ir]
    exact hK.toEuclideanLin_eigenvectorBasis j
  have hv_tang : v.ofLp ∈ tangentSpace m := by
    rw [mem_tangentSpace_iff]
    have hK_symm : (weightedHessianMatrix 0 γ p).toEuclideanLin.IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr hK
    have hones_ker :
        (weightedHessianMatrix 0 γ p).toEuclideanLin (WithLp.toLp 2 (onesVec m)) = 0 :=
      (LinearMap.mem_ker.mp ((ker_weightedHessianMatrix_toEuclideanLin 0 hγ hp).ge
        (Submodule.subset_span (Set.mem_singleton _))))
    have hmul0 : weightedHessianPosEigs 0 γ p r * ∑ l, v.ofLp l = 0 := by
      have hsum : ∑ l, v.ofLp l = inner ℝ (WithLp.toLp 2 (onesVec m)) v := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, onesVec_apply]
      rw [hsum, ← real_inner_smul_right, ← hv_eig, ← hK_symm, hones_ker, inner_zero_left]
    exact (mul_eq_zero.mp hmul0).resolve_left (weightedHessianPosEigs_pos 0 hγ hp r).ne'
  have hv_mul : (weightedHessianMatrix 0 γ p).toEuclideanLin v = γ • v := by
    ext l
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
      congrFun (weightedHessianMatrix_zero_cost_mulVec hγ hp hv_tang) l
  exact smul_left_injective ℝ (hK.eigenvectorBasis.orthonormal.ne_zero j)
    (hv_eig.symm.trans hv_mul)

/-- Exact zero-cost calibration law (`main.tex:354`, `appendix.tex:409`): for $C = 0$ and
$Z \sim \mathcal{N}(0, \Sigma^\star)$, $\gamma^{-1} Z^{\mathsf T} H_{\gamma, p^\star} Z \sim
\chi^2_{m - 1}$. -/
theorem hasLaw_quadFormLp_zero_cost
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {Z : Ω' → EuclideanSpace ℝ (Fin m)}
    {γ : ℝ} (hγ : 0 < γ) {p_star : Fin m → ℝ} (hp_star : p_star ∈ interiorSimplex m)
    (hZ : HasLaw Z (multivariateGaussian 0 (multinomialCov p_star)) P') :
    HasLaw
      (fun ω' ↦ γ⁻¹ * quadFormLp (localMetricH 0 γ p_star (semiDualPotential 0 γ p_star p_star))
        (Z ω'))
      (chiSquaredMeasure ((m - 1 : ℕ) : ℝ)) P' := by
  have hgen := hasLaw_quadFormLp_generalizedChiSquare 0 hγ hp_star hZ
  rw [show weightedHessianPosEigs 0 γ p_star = fun _ : Fin (m - 1) ↦ γ from
    funext (weightedHessianPosEigs_zero_cost hγ hp_star),
    generalizedChiSquareMeasure_const_eq] at hgen
  have hscale :=
    ((⟨(measurable_const.mul measurable_id).aemeasurable, rfl⟩ :
      HasLaw (fun x : ℝ ↦ γ⁻¹ * x)
        (((chiSquaredMeasure ((m - 1 : ℕ) : ℝ)).map (γ * ·)).map (γ⁻¹ * ·)) _).comp hgen)
  have hmap_id :
      ((chiSquaredMeasure ((m - 1 : ℕ) : ℝ)).map (γ * ·)).map (γ⁻¹ * ·) =
        chiSquaredMeasure ((m - 1 : ℕ) : ℝ) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop),
      show ((fun x : ℝ ↦ γ⁻¹ * x) ∘ fun x : ℝ ↦ γ * x) = id from
        funext fun x ↦ inv_mul_cancel_left₀ hγ.ne' x,
      Measure.map_id]
  rwa [hmap_id] at hscale

/-- The quadratic form of the Fisher pseudoinverse $(\Sigma^\star)^\dagger$ at
$Z \sim \mathcal{N}(0, \Sigma^\star)$ has the exact $\chi^2_{m-1}$ law. -/
theorem hasLaw_quadFormLp_matrixMoorePenrose_chiSquared
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {Z : Ω' → EuclideanSpace ℝ (Fin m)}
    {p_star : Fin m → ℝ} (hp_star : p_star ∈ interiorSimplex m)
    (hZ : HasLaw Z (multivariateGaussian 0 (multinomialCov p_star)) P') :
    HasLaw
      (fun ω' ↦ quadFormLp (matrixMoorePenrose (multinomialCov p_star)) (Z ω'))
      (chiSquaredMeasure ((m - 1 : ℕ) : ℝ)) P' := by
  have h0 := hasLaw_quadFormLp_zero_cost zero_lt_one hp_star hZ
  have hH1 := inv_smul_localMetricH_zero_cost_eq hp_star zero_lt_one
  rw [inv_one, one_smul] at hH1
  simpa [hH1] using h0

/-- **High-temperature convergence of the normalized generalized chi-square limit**
(`main.tex:354`, `appendix.tex:407-415`): as $\gamma \to \infty$,
$\gamma^{-1} Z^{\mathsf T} H_{\gamma, p^\star} Z \Rightarrow
Z^{\mathsf T} (\Sigma^\star)^\dagger Z \sim \chi^2_{m - 1}$. -/
theorem tendstoInDistribution_inv_smul_quadFormLp_atTop
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → EuclideanSpace ℝ (Fin m)}
    (C : Matrix (Fin m) (Fin m) ℝ) {p_star : Fin m → ℝ} (hp_star : p_star ∈ interiorSimplex m)
    (hZ : HasLaw Z (multivariateGaussian 0 (multinomialCov p_star)) P') :
    TendstoInDistribution
      (fun (γ : ℝ) ω' ↦
        γ⁻¹ * quadFormLp (localMetricH C γ p_star (semiDualPotential C γ p_star p_star)) (Z ω'))
      atTop
      (fun ω' ↦ quadFormLp (matrixMoorePenrose (multinomialCov p_star)) (Z ω'))
      (fun _ ↦ P') P' := by
  let X : ℝ → Ω' → ℝ := fun γ ω' ↦
    γ⁻¹ * quadFormLp (localMetricH C γ p_star (semiDualPotential C γ p_star p_star)) (Z ω')
  have hX_meas (γ : ℝ) : AEMeasurable (X γ) P' :=
    (measurable_const.mul (continuous_quadFormLp _).measurable).comp_aemeasurable hZ.aemeasurable
  have hW_meas : AEMeasurable
      (fun ω' ↦ quadFormLp (matrixMoorePenrose (multinomialCov p_star)) (Z ω')) P' :=
    (continuous_quadFormLp _).measurable.comp_aemeasurable hZ.aemeasurable
  rw [MeasureTheory.tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hX_meas hW_meas]
  intro φ
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖φ‖)
    (Filter.Eventually.of_forall fun γ ↦
      (φ.continuous.measurable.comp_aemeasurable (hX_meas γ)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun γ ↦ Filter.Eventually.of_forall fun ω' ↦ by
      simpa only [Real.norm_eq_abs] using φ.norm_coe_le_norm (X γ ω'))
    (integrable_const ‖φ‖)
    (Filter.Eventually.of_forall fun ω' ↦ ?_)
  have hcont_mat : Continuous (fun M : Matrix (Fin m) (Fin m) ℝ ↦ quadFormLp M (Z ω')) := by
    simp_rw [quadFormLp_def, quadFormVec_def]
    have hjk (j k : Fin m) : Continuous (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M j k) :=
      (continuous_apply k).comp (continuous_apply j)
    fun_prop
  refine φ.continuous.continuousAt.tendsto.comp ((hcont_mat.continuousAt.tendsto.comp
    (tendsto_inv_smul_localMetricH_atTop hp_star C)).congr' ?_)
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with γ _
  simp only [Function.comp_def, X, quadFormLp_def, quadFormVec_def, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

end ZeroCostAndHighTemperature

section CdfRegularityAndQuantileModulus

variable {m : ℕ}

/-- For $k \ge 1$ and strictly positive weights $w_r > 0$, the generalized chi-square law has
no atoms. -/
theorem generalizedChiSquareMeasure_singleton_eq_zero {k : ℕ} [NeZero k] {w : Fin k → ℝ}
    (hw : ∀ r, 0 < w r) (x : ℝ) :
    generalizedChiSquareMeasure w {x} = 0 := by
  obtain ⟨n, hk⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne k)
  subst hk
  have := isProbabilityMeasure_chiSquaredMeasure zero_le_one
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  let mp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ chiSquaredMeasure 1) 0
  let g : ℝ × (Fin n → ℝ) → ℝ := fun p ↦ w 0 * p.1 + ∑ r : Fin n, w r.succ * p.2 r
  have hg_meas : Measurable g := by fun_prop
  have hcomp : (fun y : Fin (n + 1) → ℝ ↦ ∑ r, w r * y r) = g ∘ e := by
    ext y; rw [Function.comp_apply, Fin.sum_univ_succ]; rfl
  rw [generalizedChiSquareMeasure_def, hcomp, ← Measure.map_map hg_meas e.measurable, mp.map_eq,
    Measure.map_apply hg_meas (measurableSet_singleton x),
    Measure.prod_apply_symm (hg_meas (measurableSet_singleton x))]
  refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun z ↦ ?_)
  have hpre : (fun t : ℝ ↦ (t, z)) ⁻¹' (g ⁻¹' {x}) =
      {(x - ∑ r : Fin n, w r.succ * z r) / w 0} := by
    ext t; simp only [Set.mem_preimage, Set.mem_singleton_iff, g]
    have hw0 := (hw 0).ne'
    exact ⟨fun h ↦ (eq_div_iff hw0).2 (by linarith),
      fun h ↦ by rw [h, mul_div_cancel₀ _ hw0]; ring⟩
  dsimp only; rw [hpre, chiSquaredMeasure_singleton one_pos]; rfl

/-- `NullSingletonClass` instance theorem for the generalized chi-square law with $k \ge 1$ and
positive weights. -/
theorem nullSingletonClass_generalizedChiSquareMeasure {k : ℕ} [NeZero k] {w : Fin k → ℝ}
    (hw : ∀ r, 0 < w r) :
    NullSingletonClass (generalizedChiSquareMeasure w) :=
  ⟨fun x ↦ generalizedChiSquareMeasure_singleton_eq_zero hw x⟩

/-- Continuity of the generalized chi-square CDF when $k \ge 1$ and all weights are positive. -/
theorem continuous_cdf_generalizedChiSquareMeasure {k : ℕ} [NeZero k] {w : Fin k → ℝ}
    (hw : ∀ r, 0 < w r) :
    Continuous (cdf (generalizedChiSquareMeasure w)) := by
  let _ := nullSingletonClass_generalizedChiSquareMeasure hw
  exact Measure.continuous_cdf_of_noAtoms (generalizedChiSquareMeasure w)

/-- For nonnegative weights, the generalized chi-square measure assigns zero mass to
$(-\infty, 0)$. -/
theorem generalizedChiSquareMeasure_Iio_zero {k : ℕ} {w : Fin k → ℝ} (hw : ∀ r, 0 ≤ w r) :
    generalizedChiSquareMeasure w (Set.Iio 0) = 0 := by
  have hae := ae_iff.1 (ae_nonneg_generalizedChiSquareMeasure hw)
  convert hae using 2; ext x; simp [not_le]

/-- For $k \ge 1$ and positive weights, the generalized chi-square CDF vanishes on
$(-\infty, 0]$. -/
theorem cdf_generalizedChiSquareMeasure_of_nonpos {k : ℕ} [NeZero k] {w : Fin k → ℝ}
    (hw : ∀ r, 0 < w r) {x : ℝ} (hx : x ≤ 0) :
    cdf (generalizedChiSquareMeasure w) x = 0 := by
  let _ := nullSingletonClass_generalizedChiSquareMeasure hw
  have h0 : cdf (generalizedChiSquareMeasure w) 0 = 0 :=
    Measure.cdf_eq_zero_of_measure_Iio_eq_zero _
      (generalizedChiSquareMeasure_Iio_zero fun r ↦ (hw r).le)
  exact le_antisymm (((isCdf_cdf _).monotone hx).trans_eq h0) ((isCdf_cdf _).nonneg x)

private lemma chiSquaredMeasure_one_Ioc_pos {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    0 < chiSquaredMeasure 1 (Set.Ioc u v) := by
  rw [chiSquaredMeasure_eq_withDensity one_pos, withDensity_apply _ measurableSet_Ioc]
  let c : ℝ := chiSquaredPDFReal 1 v
  have hden : 0 < (2 : ℝ) ^ ((1 : ℝ) / 2) * Real.Gamma ((1 : ℝ) / 2) :=
    mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.Gamma_pos_of_pos (by norm_num))
  have hc_pos : 0 < c := by
    dsimp only [c]; rw [chiSquaredPDFReal_of_nonneg (hu.trans huv).le]
    exact div_pos (mul_pos (Real.rpow_pos_of_pos (hu.trans huv) _) (Real.exp_pos _)) hden
  have hle : ∀ x ∈ Set.Ioc u v, ENNReal.ofReal c ≤ chiSquaredPDF 1 x := fun x hx ↦ by
    have hx_pos : 0 < x := hu.trans hx.1
    dsimp only [c]; rw [chiSquaredPDF_eq_ofReal]; refine ENNReal.ofReal_le_ofReal ?_
    rw [chiSquaredPDFReal_of_nonneg (hu.trans huv).le, chiSquaredPDFReal_of_nonneg hx_pos.le]
    exact div_le_div_of_nonneg_right
      (mul_le_mul (Real.rpow_le_rpow_of_nonpos hx_pos hx.2 (by norm_num))
        (Real.exp_le_exp.mpr (by linarith [hx.2])) (Real.exp_pos _).le
        (Real.rpow_pos_of_pos hx_pos _).le) hden.le
  refine lt_of_lt_of_le ?_ ((setLIntegral_const (Set.Ioc u v) (ENNReal.ofReal c)).symm.trans_le
    (MeasureTheory.setLIntegral_mono' measurableSet_Ioc hle))
  rw [Real.volume_Ioc]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc_pos).ne'
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)).ne'

/-- Every nonempty open interval $(a, b) \subseteq (0, \infty)$ receives strictly positive mass
under the generalized chi-square distribution when $k \ge 1$ and all weights are positive. -/
theorem generalizedChiSquareMeasure_Ioo_pos {k : ℕ} [NeZero k] {w : Fin k → ℝ}
    (hw : ∀ r, 0 < w r) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    0 < generalizedChiSquareMeasure w (Set.Ioo a b) := by
  have := isProbabilityMeasure_chiSquaredMeasure zero_le_one
  let S : ℝ := ∑ r : Fin k, w r
  have hS_pos : 0 < S := Finset.sum_pos (fun r _ ↦ hw r) Finset.univ_nonempty
  let u : ℝ := (a + (b - a) / 4) / S
  let v : ℝ := (a + 3 * (b - a) / 4) / S
  have hu_pos : 0 < u := div_pos (by linarith) hS_pos
  have huv : u < v := div_lt_div_of_pos_right (by linarith) hS_pos
  let B : Set (Fin k → ℝ) := Set.pi Set.univ fun _ ↦ Set.Ioc u v
  have hB_sub : B ⊆ (fun y : Fin k → ℝ ↦ ∑ r, w r * y r) ⁻¹' Set.Ioo a b := fun y hy ↦ by
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ioc, B] at hy
    refine ⟨?_, ?_⟩
    · calc a < S * u := by dsimp only [u]; rw [mul_div_cancel₀ _ hS_pos.ne']; linarith
        _ = ∑ r, w r * u := by simp only [S, Finset.sum_mul]
        _ < ∑ r, w r * y r := Finset.sum_lt_sum
            (fun r _ ↦ (mul_lt_mul_of_pos_left (hy r).1 (hw r)).le)
            ⟨⟨0, NeZero.pos k⟩, Finset.mem_univ _,
              mul_lt_mul_of_pos_left (hy ⟨0, NeZero.pos k⟩).1 (hw _)⟩
    · calc ∑ r, w r * y r ≤ ∑ r, w r * v :=
            Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hy r).2 (hw r).le
        _ = S * v := by simp only [S, Finset.sum_mul]
        _ < b := by dsimp only [v]; rw [mul_div_cancel₀ _ hS_pos.ne']; linarith
  rw [generalizedChiSquareMeasure_def,
    Measure.map_apply (measurable_weightedSum w) measurableSet_Ioo]
  refine (pos_iff_ne_zero.mpr ?_).trans_le (measure_mono hB_sub)
  rw [Measure.pi_pi]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ (chiSquaredMeasure_one_Ioc_pos hu_pos huv).ne'

/-- For $k \ge 1$ and positive weights, the generalized chi-square CDF is strictly increasing on
$[0, \infty)$. -/
theorem strictMonoOn_cdf_generalizedChiSquareMeasure_Ici {k : ℕ} [NeZero k] {w : Fin k → ℝ}
    (hw : ∀ r, 0 < w r) :
    StrictMonoOn (cdf (generalizedChiSquareMeasure w)) (Set.Ici 0) := by
  intro a ha b _ hab
  rw [← Measure.measure_Ioc_pos_iff_cdf_lt]
  exact (generalizedChiSquareMeasure_Ioo_pos hw ha hab).trans_le
    (measure_mono Set.Ioo_subset_Ioc_self)

/-- For $k \ge 1$, positive weights, and $q \in (0, 1)$, the generalized chi-square
$q$-quantile is strictly positive. -/
theorem genInvCdf_generalizedChiSquareMeasure_pos {k : ℕ} [NeZero k] {w : Fin k → ℝ}
    (hw : ∀ r, 0 < w r) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < genInvCdf (cdf (generalizedChiSquareMeasure w)) q := by
  rw [(isCdf_cdf _).lt_genInvCdf_iff hq0 hq1, cdf_generalizedChiSquareMeasure_of_nonpos hw le_rfl]
  exact hq0

/-- For $k \ge 1$, positive weights, $q \in (0, 1)$, and $\varepsilon > 0$, the quantile stability
modulus of the generalized chi-square CDF is strictly positive. -/
theorem quantileModulus_generalizedChiSquareMeasure_pos {k : ℕ} [NeZero k] {w : Fin k → ℝ}
    (hw : ∀ r, 0 < w r) {q ε : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hε : 0 < ε) :
    0 < quantileModulus (cdf (generalizedChiSquareMeasure w)) q ε := by
  let G : ℝ → ℝ := cdf (generalizedChiSquareMeasure w)
  let xq : ℝ := genInvCdf G q
  have hxq_pos : 0 < xq := genInvCdf_generalizedChiSquareMeasure_pos hw hq0 hq1
  have hGxq : G xq = q :=
    (isCdf_cdf _).apply_genInvCdf (continuous_cdf_generalizedChiSquareMeasure hw) hq0 hq1
  have hstrict := strictMonoOn_cdf_generalizedChiSquareMeasure_Ici hw
  have hright : q < G (xq + ε) := by
    rw [← hGxq]; exact hstrict hxq_pos.le (Set.mem_Ici.mpr (by linarith)) (by linarith)
  have hleft : G (xq - ε) < q := by
    rcases le_or_gt 0 (xq - ε) with hge | hlt
    · rw [← hGxq]; exact hstrict (Set.mem_Ici.mpr hge) hxq_pos.le (by linarith)
    · dsimp only [G]; rw [cdf_generalizedChiSquareMeasure_of_nonpos hw hlt.le]; exact hq0
  rw [quantileModulus_apply]; exact lt_min (by linarith) (by linarith)

/-- Asymptotic calibration $q$-quantile $q_{1-\alpha}^\star$ of the generalized chi-square limit
$Z^{\mathsf T} H_{\gamma, p} Z$. -/
noncomputable def asymptoticCalibrationQuantile (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (p : Fin m → ℝ) (q : ℝ) : ℝ :=
  genInvCdf (cdf (generalizedChiSquareMeasure (weightedHessianPosEigs C γ p))) q

lemma asymptoticCalibrationQuantile_def (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (p : Fin m → ℝ) (q : ℝ) :
    asymptoticCalibrationQuantile C γ p q =
      genInvCdf (cdf (generalizedChiSquareMeasure (weightedHessianPosEigs C γ p))) q :=
  (rfl)

/-- For $m \ge 2$, $\gamma > 0$, $p \in \Delta_m^\circ$, and $q \in (0, 1)$, the asymptotic
calibration quantile is strictly positive. -/
theorem asymptoticCalibrationQuantile_pos (hm : 2 ≤ m) (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ}
    (hγ : 0 < γ) {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) :
    0 < asymptoticCalibrationQuantile C γ p q := by
  have : NeZero (m - 1) := ⟨by omega⟩
  rw [asymptoticCalibrationQuantile_def]
  exact genInvCdf_generalizedChiSquareMeasure_pos (weightedHessianPosEigs_pos C hγ hp) hq0 hq1

/-- For $m \ge 2$, $\gamma > 0$, $p \in \Delta_m^\circ$, $q \in (0, 1)$, and $\varepsilon > 0$,
the quantile stability modulus of the asymptotic generalized chi-square CDF is strictly
positive. -/
theorem quantileModulus_asymptotic_pos (hm : 2 ≤ m) (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ}
    (hγ : 0 < γ) {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m) {q ε : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (hε : 0 < ε) :
    0 < quantileModulus
      (cdf (generalizedChiSquareMeasure (weightedHessianPosEigs C γ p))) q ε := by
  have : NeZero (m - 1) := ⟨by omega⟩
  exact quantileModulus_generalizedChiSquareMeasure_pos (weightedHessianPosEigs_pos C hγ hp)
    hq0 hq1 hε

end CdfRegularityAndQuantileModulus

end Papers.arxiv_2610_30144

end
