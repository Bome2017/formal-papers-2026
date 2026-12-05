module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Bing, Chao Wang, "Adaptive Kernel Ridge
   Regression with Linear Structure: Sharp Oracle Inequalities and Minimax Optimality",
   arXiv:2605.11806, https://arxiv.org/abs/2605.11806. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2605_11806.MatrixSpectralTools
public import Papers.arxiv_2605_11806.OperatorJensen
public import Papers.arxiv_2605_11806.SubRoot

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Positivity

/-!
# Random-Design Spectral Tools and Matrix Jensen Bounds (`arXiv:2605.11806`)

Provides the scalar complexity estimates, matrix-convexity Jensen inequalities, and empirical
RKHS filter trace identity used in the random-design oracle inequalities (Theorems 3 and 5,
Section 3.2 and Appendices A.3, C.3) of Bing and Wang (`arXiv:2605.11806`):

* Elementary harmonic/minimum bound `a * b / (a + b) ≤ min a b` and kernel complexity trace bound
  `tsum_div_add_le_kernelComplexity` (`\eqref{eq_kernel_comple}`).
* Population covariance matrix `popCovMatrix`, sample covariance unbiasedness, and
  operator-Jensen inequality for `traceEffectiveDim mu M = (M * (M + μ I_d)⁻¹).trace`,
  bounding `𝔼[Tr(whΣ (whΣ + μ I_d)⁻¹)] ≤ Tr(Σ (Σ + μ I_d)⁻¹)` via
  `OperatorJensen.integral_filterQuadForm_le`.
* Trace identity between the empirical RKHS filter operator `whT_K (whT_K + λ I)⁻¹` and the
  empirical kernel ridge matrix `K (K + λ I_n)⁻¹` via `RKHS.sampleEvalOp` for any
  `HilbertBasis ι ℝ H`.
-/

@[expose] public section

namespace Papers.arxiv_2605_11806

open Matrix MeasureTheory ProbabilityTheory RKHS ContinuousLinearMap InnerProductSpace Filter
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder Topology

/-! ### Elementary complexity and trace bounds -/

section ComplexityAlgebra

theorem mul_div_add_le_min {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a * b / (a + b) ≤ min a b := by
  have hab : 0 < a + b := by linarith
  refine le_min ?_ ?_
  · rw [div_le_iff₀ hab]
    nlinarith
  · rw [div_le_iff₀ hab]
    nlinarith [mul_nonneg ha hb.le]

theorem div_add_le_min_div {m lam : ℝ} (hm : 0 ≤ m) (hlam : 0 < lam) :
    m / (m + lam) ≤ lam⁻¹ * min lam m := by
  have h := mul_div_add_le_min hm hlam
  rw [min_comm] at h
  have h1 := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hlam.le)
  have heq : lam⁻¹ * (m * lam / (m + lam)) = m / (m + lam) := by
    field_simp [hlam.ne']
  rwa [heq] at h1

theorem tsum_div_add_le_kernelComplexity {n : ℕ} (hn : 0 < n) {μ : ℕ → ℝ}
    (hμ_nn : ∀ j, 0 ≤ μ j) (hμ_sum : Summable μ) {lam : ℝ} (hlam : 0 < lam) :
    ∑' j : ℕ, μ j / (μ j + lam) ≤ (n : ℝ) * lam⁻¹ * kernelComplexity n μ lam ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum_min := summable_min_eigenvalue hμ_nn hμ_sum hlam.le
  have hsum_rhs : Summable (fun j : ℕ ↦ lam⁻¹ * min lam (μ j)) := hsum_min.mul_left lam⁻¹
  have hsum_lhs : Summable (fun j : ℕ ↦ μ j / (μ j + lam)) :=
    Summable.of_nonneg_of_le (fun j ↦ div_nonneg (hμ_nn j) (by linarith [hμ_nn j]))
      (fun j ↦ div_add_le_min_div (hμ_nn j) hlam) hsum_rhs
  calc ∑' j : ℕ, μ j / (μ j + lam)
      ≤ ∑' j : ℕ, lam⁻¹ * min lam (μ j) :=
        hsum_lhs.tsum_le_tsum (fun j ↦ div_add_le_min_div (hμ_nn j) hlam) hsum_rhs
    _ = lam⁻¹ * ∑' j : ℕ, min lam (μ j) := tsum_mul_left
    _ = (n : ℝ) * lam⁻¹ * kernelComplexity n μ lam ^ 2 := by
        rw [kernelComplexity_sq hμ_nn hlam.le]
        field_simp [hn_pos.ne']

end ComplexityAlgebra

/-! ### Concavity and Jensen's inequality for finite-dimensional effective dimension -/

section MatrixTraceJensen

variable {d : ℕ}

/-- Matrix effective dimension `Tr(M (M + μ I_d)⁻¹)` for `M : Matrix (Fin d) (Fin d) ℝ`. -/
noncomputable def traceEffectiveDim (mu : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (M * (M + mu • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹).trace

theorem traceEffectiveDim_def (mu : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    traceEffectiveDim mu M = (M * (M + mu • 1)⁻¹).trace := rfl

private lemma isPositive_toEuclideanCLM {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) M).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff']
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [isSelfAdjoint_iff']
    change star (Matrix.toEuclideanCLM (𝕜 := ℝ) M) = Matrix.toEuclideanCLM (𝕜 := ℝ) M
    rw [← map_star]
    exact congrArg (Matrix.toEuclideanCLM (𝕜 := ℝ)) hM.1
  · rw [RCLike.nonneg_iff]
    refine ⟨?_, rfl⟩
    rw [RCLike.re_to_real, real_inner_comm, Matrix.inner_toEuclideanCLM]
    simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg v.ofLp

theorem traceEffectiveDim_eq_sum_filterQuadForm {mu : ℝ} (hmu : 0 < mu)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef) :
    traceEffectiveDim mu M =
      ∑ j : Fin d, filterQuadForm (EuclideanSpace.basisFun (Fin d) ℝ j) mu
        (Matrix.toEuclideanCLM (𝕜 := ℝ) M) := by
  let _ : Invertible (M + mu • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
    (posSemidef_add_smul_posDef hM hmu).isUnit.invertible
  let T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) M
  have hT_pos : T.IsPositive := isPositive_toEuclideanCLM hM
  let B := ContinuousLinearMap.posAddSmulEquiv T hT_pos hmu
  let R := Matrix.toEuclideanCLM (𝕜 := ℝ) (M + mu • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹
  have hB_inv : B.symm.toContinuousLinearMap = R := by
    refine ContinuousLinearMap.ext fun z ↦ B.injective ?_
    change B (B.symm z) = B (R z)
    rw [B.apply_symm_apply, eq_comm]
    change (B : _ →L[ℝ] _) (R z) = z
    rw [ContinuousLinearMap.posAddSmulEquiv_toCLM]
    have hmul : (T + mu • (1 : _ →L[ℝ] _)).comp R = 1 := by
      have hlin : T + mu • (1 : _ →L[ℝ] _) =
          Matrix.toEuclideanCLM (𝕜 := ℝ) (M + mu • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
        rw [map_add, map_smul, map_one]
      rw [hlin]
      change Matrix.toEuclideanCLM (𝕜 := ℝ) (M + mu • 1) * R = 1
      rw [← map_mul, Matrix.mul_inv_of_invertible, map_one]
    exact DFunLike.congr_fun hmul z
  have hTR : T.comp B.symm.toContinuousLinearMap =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (M * (M + mu • 1)⁻¹) := by
    rw [hB_inv]
    change T * R = _
    rw [← map_mul]
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  rw [traceEffectiveDim_def, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [filterQuadForm_of_isPositive (e j) hmu hT_pos, hTR, Matrix.inner_toEuclideanCLM]
  have hej : ∀ k : Fin d, (e j).ofLp k = if j = k then 1 else 0 := fun k ↦ by
    rw [← EuclideanSpace.basisFun_inner (Fin d) ℝ (e j) k, real_inner_comm,
      orthonormal_iff_ite.mp e.orthonormal j k]
  simp only [Matrix.diag_apply, dotProduct, Matrix.mulVec, hej, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero]

/-- Population covariance matrix `Σ = 𝔼_{X ~ ρ}[X Xᵀ] : Matrix (Fin d) (Fin d) ℝ`. -/
noncomputable def popCovMatrix {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    [MeasurableSpace ↥𝒳] (ρ : Measure ↥𝒳) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun j k ↦ ∫ x : ↥𝒳, (x : EuclideanSpace ℝ (Fin d)) j *
    (x : EuclideanSpace ℝ (Fin d)) k ∂ρ

theorem popCovMatrix_def {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    [MeasurableSpace ↥𝒳] (ρ : Measure ↥𝒳) :
    popCovMatrix ρ = Matrix.of fun j k ↦ ∫ x : ↥𝒳, (x : EuclideanSpace ℝ (Fin d)) j *
      (x : EuclideanSpace ℝ (Fin d)) k ∂ρ := rfl

private lemma integrable_coord_mul_coord {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    [MeasurableSpace ↥𝒳] [BorelSpace ↥𝒳] {ρ : Measure ↥𝒳}
    (hX2 : Integrable (fun x : ↥𝒳 ↦ ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) ρ) (j k : Fin d) :
    Integrable (fun x : ↥𝒳 ↦ (x : EuclideanSpace ℝ (Fin d)) j *
      (x : EuclideanSpace ℝ (Fin d)) k) ρ := by
  have hcont : Continuous (fun x : ↥𝒳 ↦ (x : EuclideanSpace ℝ (Fin d)) j *
      (x : EuclideanSpace ℝ (Fin d)) k) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp continuous_subtype_val).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).comp continuous_subtype_val)
  refine Integrable.mono' hX2 hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, sq]
  have hj : |(x : EuclideanSpace ℝ (Fin d)) j| ≤ ‖(x : EuclideanSpace ℝ (Fin d))‖ := by
    simpa only [Real.norm_eq_abs] using
      PiLp.norm_apply_le (p := 2) (x : EuclideanSpace ℝ (Fin d)) j
  have hk : |(x : EuclideanSpace ℝ (Fin d)) k| ≤ ‖(x : EuclideanSpace ℝ (Fin d))‖ := by
    simpa only [Real.norm_eq_abs] using
      PiLp.norm_apply_le (p := 2) (x : EuclideanSpace ℝ (Fin d)) k
  exact mul_le_mul hj hk (abs_nonneg _) (norm_nonneg _)

theorem popCovMatrix_posSemidef {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    [MeasurableSpace ↥𝒳] [BorelSpace ↥𝒳] {ρ : Measure ↥𝒳}
    (hX2 : Integrable (fun x : ↥𝒳 ↦ ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) ρ) :
    (popCovMatrix ρ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · ext j k
    simp only [Matrix.conjTranspose_apply, star_trivial, popCovMatrix_def, Matrix.of_apply]
    refine integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
  · simp only [star_trivial, popCovMatrix_def, dotProduct, Matrix.mulVec, Matrix.of_apply]
    have hint : ∀ j k : Fin d, Integrable (fun x : ↥𝒳 ↦ (v j * v k) *
        ((x : EuclideanSpace ℝ (Fin d)) j * (x : EuclideanSpace ℝ (Fin d)) k)) ρ :=
      fun j k ↦ (integrable_coord_mul_coord hX2 j k).const_mul _
    have hsum_eq : (∑ j : Fin d, v j * ∑ k : Fin d,
          (∫ x : ↥𝒳, (x : EuclideanSpace ℝ (Fin d)) j *
            (x : EuclideanSpace ℝ (Fin d)) k ∂ρ) * v k) =
        ∫ x : ↥𝒳, (∑ j : Fin d, v j * (x : EuclideanSpace ℝ (Fin d)) j) ^ 2 ∂ρ := by
      have h1 : (∑ j : Fin d, v j * ∑ k : Fin d,
            (∫ x : ↥𝒳, (x : EuclideanSpace ℝ (Fin d)) j *
              (x : EuclideanSpace ℝ (Fin d)) k ∂ρ) * v k) =
          ∑ j : Fin d, ∑ k : Fin d, ∫ x : ↥𝒳, (v j * v k) *
            ((x : EuclideanSpace ℝ (Fin d)) j * (x : EuclideanSpace ℝ (Fin d)) k) ∂ρ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show v j * ((∫ x : ↥𝒳, (x : EuclideanSpace ℝ (Fin d)) j *
              (x : EuclideanSpace ℝ (Fin d)) k ∂ρ) * v k) =
            (v j * v k) * ∫ x : ↥𝒳, (x : EuclideanSpace ℝ (Fin d)) j *
              (x : EuclideanSpace ℝ (Fin d)) k ∂ρ by ring, ← integral_const_mul]
      rw [h1]
      simp_rw [← integral_finsetSum _ fun k _ ↦ hint _ k]
      rw [← integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint j k]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum_eq]
    exact integral_nonneg fun x ↦ sq_nonneg _

theorem popCovMatrix_isSymm {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    [MeasurableSpace ↥𝒳] [BorelSpace ↥𝒳] {ρ : Measure ↥𝒳}
    (hX2 : Integrable (fun x : ↥𝒳 ↦ ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) ρ) :
    (popCovMatrix ρ).IsSymm :=
  (popCovMatrix_posSemidef hX2).isHermitian.isSymm

private lemma integral_sampleCov_entry_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 0 < n) {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    [MeasurableSpace ↥𝒳] [BorelSpace ↥𝒳] {ρ : Measure ↥𝒳}
    (X : Fin n → Ω → ↥𝒳) (hX_meas : ∀ i, Measurable (X i))
    (hX_dist : ∀ i, Measure.map (X i) P = ρ)
    (hX2 : Integrable (fun x : ↥𝒳 ↦ ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) ρ)
    (j k : Fin d) :
    Integrable (fun ω ↦
      ((n : ℝ)⁻¹ • ProbabilityTheory.gramMatrix (designMatrix (fun i ↦ X i ω))) j k) P ∧
      ∫ ω, ((n : ℝ)⁻¹ • ProbabilityTheory.gramMatrix (designMatrix (fun i ↦ X i ω))) j k ∂P =
        popCovMatrix ρ j k := by
  let g : ↥𝒳 → ℝ := fun x ↦ (x : EuclideanSpace ℝ (Fin d)) j *
    (x : EuclideanSpace ℝ (Fin d)) k
  have hg_cont : Continuous g :=
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp continuous_subtype_val).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).comp continuous_subtype_val)
  have hg_int : Integrable g ρ := integrable_coord_mul_coord hX2 j k
  have hi_int : ∀ i : Fin n, Integrable (fun ω ↦ g (X i ω)) P := fun i ↦ by
    have hmap : Integrable g (Measure.map (X i) P) := by rwa [hX_dist i]
    exact (integrable_map_measure hmap.aestronglyMeasurable (hX_meas i).aemeasurable).mp hmap
  have hi_eq : ∀ i : Fin n, ∫ ω, g (X i ω) ∂P = popCovMatrix ρ j k := fun i ↦ by
    have h := integral_map (hX_meas i).aemeasurable hg_cont.aestronglyMeasurable (μ := P)
    rw [hX_dist i] at h
    simpa only [popCovMatrix_def, Matrix.of_apply] using h.symm
  have heq : (fun ω ↦
        ((n : ℝ)⁻¹ • ProbabilityTheory.gramMatrix (designMatrix (fun i ↦ X i ω))) j k) =
      fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, g (X i ω) := by
    ext ω
    simp only [Matrix.smul_apply, smul_eq_mul, ProbabilityTheory.gramMatrix_def,
      Matrix.mul_apply, Matrix.transpose_apply, designMatrix_apply, g]
  rw [heq]
  refine ⟨(integrable_finsetSum _ fun i _ ↦ hi_int i).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hi_int i]
  simp_rw [hi_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_pos.mpr hn).ne', one_mul]

/-- Sample covariance effective-dimension expectation bound (`app_pf_thm_random_ridge`):
`𝔼[Tr(whΣ (whΣ + μ I_d)⁻¹)] ≤ ∑ j, τ_j / (τ_j + μ)`. -/
theorem integral_traceEffectiveDim_sampleCov_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    [MeasurableSpace ↥𝒳] [BorelSpace ↥𝒳]
    {ρ : Measure ↥𝒳} (X : Fin n → Ω → ↥𝒳) (hX_meas : ∀ i, Measurable (X i))
    (hX_dist : ∀ i, Measure.map (X i) P = ρ)
    (hX2 : Integrable (fun x : ↥𝒳 ↦ ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) ρ)
    {mu : ℝ} (hmu : 0 < mu) :
    ∫ ω, traceEffectiveDim mu
      ((n : ℝ)⁻¹ • ProbabilityTheory.gramMatrix (designMatrix (fun i ↦ X i ω))) ∂P ≤
      ∑ j : Fin d, sortedEig (popCovMatrix_isSymm hX2) j /
        (sortedEig (popCovMatrix_isSymm hX2) j + mu) := by
  let S_hat : Ω → Matrix (Fin d) (Fin d) ℝ :=
    fun ω ↦ (n : ℝ)⁻¹ • ProbabilityTheory.gramMatrix (designMatrix (fun i ↦ X i ω))
  let T_hat : Ω → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (S_hat ω)
  have hS_psd : ∀ ω, (S_hat ω).PosSemidef := fun ω ↦
    (gramMatrix_posSemidef (designMatrix (fun i ↦ X i ω))).smul (inv_nonneg.mpr (Nat.cast_nonneg n))
  have hT_pos : ∀ᵐ ω ∂P, (T_hat ω).IsPositive :=
    ae_of_all _ fun ω ↦ isPositive_toEuclideanCLM (hS_psd ω)
  let E : Fin d → Fin d → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    fun j k ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.single j k (1 : ℝ))
  have hT_decomp : ∀ ω, T_hat ω = ∑ j : Fin d, ∑ k : Fin d, (S_hat ω j k) • E j k := fun ω ↦ by
    have hM : S_hat ω = ∑ j : Fin d, ∑ k : Fin d, (S_hat ω j k) • Matrix.single j k (1 : ℝ) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single (S_hat ω)]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ext a b
      simp [Matrix.single]
    change Matrix.toEuclideanCLM (𝕜 := ℝ) (S_hat ω) = _
    conv_lhs => rw [hM]
    simp only [map_sum, map_smul, E]
  have hEntry : ∀ j k : Fin d, Integrable (fun ω ↦ S_hat ω j k) P ∧
      ∫ ω, S_hat ω j k ∂P = popCovMatrix ρ j k := fun j k ↦
    integral_sampleCov_entry_eq hn X hX_meas hX_dist hX2 j k
  have hT_int : Integrable T_hat P := by
    have hsum_int : Integrable
        (fun ω ↦ ∑ j : Fin d, ∑ k : Fin d, (S_hat ω j k) • E j k) P :=
      integrable_finsetSum _ fun j _ ↦
        integrable_finsetSum _ fun k _ ↦ (hEntry j k).1.smul_const (E j k)
    simpa only [← funext hT_decomp] using hsum_int
  have hT_mean : ∫ ω, T_hat ω ∂P = Matrix.toEuclideanCLM (𝕜 := ℝ) (popCovMatrix ρ) := by
    have heq_fn : T_hat = fun ω ↦ ∑ j : Fin d, ∑ k : Fin d, (S_hat ω j k) • E j k :=
      funext hT_decomp
    rw [heq_fn, integral_finsetSum _ fun j _ ↦
        integrable_finsetSum _ fun k _ ↦ (hEntry j k).1.smul_const (E j k)]
    have hpop : popCovMatrix ρ =
        ∑ j : Fin d, ∑ k : Fin d, (popCovMatrix ρ j k) • Matrix.single j k (1 : ℝ) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single (popCovMatrix ρ)]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ext a b
      simp [Matrix.single]
    conv_rhs => rw [hpop]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ (hEntry j k).1.smul_const (E j k)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_smul_const, (hEntry j k).2]
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have hint_fq : ∀ j : Fin d, Integrable (fun ω ↦ filterQuadForm (e j) mu (T_hat ω)) P :=
    fun j ↦ integrable_filterQuadForm (e j) hmu hT_int hT_pos
  have hle_j : ∀ j : Fin d, ∫ ω, filterQuadForm (e j) mu (T_hat ω) ∂P ≤
      filterQuadForm (e j) mu (Matrix.toEuclideanCLM (𝕜 := ℝ) (popCovMatrix ρ)) := fun j ↦ by
    simpa only [hT_mean] using integral_filterQuadForm_le (e j) hmu hT_int hT_pos
  calc ∫ ω, traceEffectiveDim mu (S_hat ω) ∂P
      = ∫ ω, ∑ j : Fin d, filterQuadForm (e j) mu (T_hat ω) ∂P := by
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        exact traceEffectiveDim_eq_sum_filterQuadForm hmu (hS_psd ω)
    _ = ∑ j : Fin d, ∫ ω, filterQuadForm (e j) mu (T_hat ω) ∂P :=
        integral_finsetSum _ fun j _ ↦ hint_fq j
    _ ≤ ∑ j : Fin d, filterQuadForm (e j) mu (Matrix.toEuclideanCLM (𝕜 := ℝ) (popCovMatrix ρ)) :=
        Finset.sum_le_sum fun j _ ↦ hle_j j
    _ = traceEffectiveDim mu (popCovMatrix ρ) :=
        (traceEffectiveDim_eq_sum_filterQuadForm hmu (popCovMatrix_posSemidef hX2)).symm
    _ = ∑ j : Fin d, sortedEig (popCovMatrix_isSymm hX2) j /
          (sortedEig (popCovMatrix_isSymm hX2) j + mu) := by
        rw [traceEffectiveDim_def, trace_mul_add_smul_inv (popCovMatrix_posSemidef hX2) hmu]

end MatrixTraceJensen

/-! ### Empirical RKHS filter operator and trace equality with `K (K + λ I_n)⁻¹` -/

section EmpiricalFilterTrace

variable {n : ℕ} {X : Type*}
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

/-- Empirical RKHS filter operator `whT_K (whT_K + λ I)⁻¹ : H →L[ℝ] H`. -/
noncomputable def empiricalFilterOp (pts : Fin n → X) {lam : ℝ} (hlam : 0 < lam) : H →L[ℝ] H :=
  (RKHS.empiricalCovOp H pts).comp
    (RKHS.empiricalResolvent H pts hlam).symm.toContinuousLinearMap

theorem empiricalFilterOp_def (pts : Fin n → X) {lam : ℝ} (hlam : 0 < lam) :
    empiricalFilterOp H pts hlam =
      (RKHS.empiricalCovOp H pts).comp
        (RKHS.empiricalResolvent H pts hlam).symm.toContinuousLinearMap :=
  rfl

/-- `sampleEvalOp ∘L (sampleEvalOp).adjoint` on `EuclideanSpace ℝ (Fin n)` equals the linear map
induced by `kernelMatrix H pts`. -/
theorem sampleEvalOp_comp_adjoint (pts : Fin n → X) :
    (RKHS.sampleEvalOp H pts).comp (RKHS.sampleEvalOp H pts).adjoint =
      (kernelMatrix H pts).toEuclideanLin.toContinuousLinearMap := by
  ext z i
  simp only [ContinuousLinearMap.comp_apply, RKHS.sampleEvalOp_apply,
    RKHS.adjoint_sampleEvalOp_apply, smul_eq_mul, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLpLin_apply, WithLp.ofLp_toLp]
  have heval_sum : (∑ j : Fin n, RKHS.kerFun H (pts j) (z j)) (pts i) =
      ∑ j : Fin n, RKHS.kernel H (pts i) (pts j) 1 * z j := by
    rw [← RKHS.eval_apply (H := H) (pts i), map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RKHS.eval_apply, RKHS.kerFun_apply]
    have hsm : RKHS.kernel H (pts i) (pts j) (z j) =
        z j • RKHS.kernel H (pts i) (pts j) 1 := by
      simpa only [smul_eq_mul, mul_one] using
        (RKHS.kernel H (pts i) (pts j)).map_smul (z j) 1
    rw [hsm, smul_eq_mul, mul_comm]
  have hcoe_smul : ((Real.sqrt (n : ℝ))⁻¹ • ∑ j : Fin n, RKHS.kerFun H (pts j) (z j)) (pts i) =
      (Real.sqrt (n : ℝ))⁻¹ * ((∑ j : Fin n, RKHS.kerFun H (pts j) (z j)) (pts i)) := by
    rw [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [hcoe_smul, heval_sum, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n),
    Finset.mul_sum, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [kernelMatrix_apply, mul_assoc]

/-- Trace identity between the empirical RKHS filter operator `whT_K (whT_K + λ I)⁻¹` and the
empirical kernel ridge matrix `K (K + λ I_n)⁻¹` (`app_proof_thm_random`, Lemma 8 in
`bing2025kernel`). Holds with respect to any `HilbertBasis ι ℝ H`. -/
theorem hasSum_inner_empiricalFilter_eq_trace_kernelMatrix {ι : Type*}
    (b : HilbertBasis ι ℝ H) (pts : Fin n → X) {lam : ℝ} (hlam : 0 < lam) :
    HasSum (fun j : ι ↦ ⟪b j, empiricalFilterOp H pts hlam (b j)⟫_ℝ)
      ((kernelMatrix H pts * (kernelMatrix H pts + lam • 1)⁻¹).trace) := by
  let S := RKHS.sampleEvalOp H pts
  let K_M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := S.comp S.adjoint
  have hK_M_pos : K_M.IsPositive := by
    rw [ContinuousLinearMap.isPositive_iff']
    refine ⟨?_, fun z ↦ ?_⟩
    · rw [isSelfAdjoint_iff', ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
    · rw [RCLike.nonneg_iff]
      refine ⟨?_, rfl⟩
      simp only [RCLike.re_to_real, K_M, ContinuousLinearMap.comp_apply]
      rw [← ContinuousLinearMap.adjoint_inner_right]
      exact real_inner_self_nonneg
  let R_M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.posAddSmulEquiv K_M hK_M_pos hlam).symm.toContinuousLinearMap
  let R_H : H →L[ℝ] H := (RKHS.empiricalResolvent H pts hlam).symm.toContinuousLinearMap
  have hpush : S.comp R_H = R_M.comp S := by
    let B_M := ContinuousLinearMap.posAddSmulEquiv K_M hK_M_pos hlam
    let B_H := RKHS.empiricalResolvent H pts hlam
    have hcomp_eq : (B_M : _ →L[ℝ] _).comp S = S.comp (B_H : H →L[ℝ] H) := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearMap.posAddSmulEquiv_apply, RKHS.empiricalResolvent_apply,
        RKHS.empiricalCovOp_eq_adjoint_comp_sampleEvalOp, ContinuousLinearMap.comp_apply,
        map_add, map_smul]
      rfl
    refine ContinuousLinearMap.ext fun v ↦ B_M.injective ?_
    have h1 : B_M ((S.comp R_H) v) = ((B_M : _ →L[ℝ] _).comp S) (R_H v) := rfl
    have h2 : B_M ((R_M.comp S) v) = S v := B_M.apply_symm_apply (S v)
    rw [h1, h2, hcomp_eq, ContinuousLinearMap.comp_apply]
    exact congrArg S (B_H.apply_symm_apply v)
  have hfilter_eq : empiricalFilterOp H pts hlam = (S.adjoint.comp R_M).comp S := by
    calc empiricalFilterOp H pts hlam
        = (RKHS.empiricalCovOp H pts).comp R_H := rfl
      _ = (S.adjoint.comp S).comp R_H := by rw [RKHS.empiricalCovOp_eq_adjoint_comp_sampleEvalOp]
      _ = S.adjoint.comp (S.comp R_H) := ContinuousLinearMap.comp_assoc _ _ _
      _ = S.adjoint.comp (R_M.comp S) := by rw [hpush]
      _ = (S.adjoint.comp R_M).comp S := (ContinuousLinearMap.comp_assoc _ _ _).symm
  let e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    EuclideanSpace.basisFun (Fin n) ℝ
  let u : Fin n → H := fun i ↦ S.adjoint (e i)
  have hterm : ∀ j : ι, ⟪b j, empiricalFilterOp H pts hlam (b j)⟫_ℝ =
      ∑ i : Fin n, ∑ k : Fin n, ⟪e i, R_M (e k)⟫_ℝ * (⟪u i, b j⟫_ℝ * ⟪b j, u k⟫_ℝ) := fun j ↦ by
    have hin : ⟪b j, empiricalFilterOp H pts hlam (b j)⟫_ℝ = ⟪S (b j), R_M (S (b j))⟫_ℝ := by
      rw [hfilter_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_inner_right]
    rw [hin]
    have hS1 : S (b j) = ∑ i : Fin n, ⟪e i, S (b j)⟫_ℝ • e i := by
      simpa only [e.repr_apply_apply] using (e.sum_repr (S (b j))).symm
    conv_lhs => rw [hS1, map_sum]
    simp_rw [map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hi_adj : ⟪e i, S (b j)⟫_ℝ = ⟪u i, b j⟫_ℝ := by
      simp only [u, ContinuousLinearMap.adjoint_inner_left]
    have hk_adj : ⟪e k, S (b j)⟫_ℝ = ⟪b j, u k⟫_ℝ := by
      rw [real_inner_comm, ContinuousLinearMap.adjoint_inner_right]
    rw [hi_adj, hk_adj]
    ring
  have hsum_hasSum : HasSum
      (fun j : ι ↦ ∑ i : Fin n, ∑ k : Fin n,
        ⟪e i, R_M (e k)⟫_ℝ * (⟪u i, b j⟫_ℝ * ⟪b j, u k⟫_ℝ))
      (∑ i : Fin n, ∑ k : Fin n, ⟪e i, R_M (e k)⟫_ℝ * ⟪u i, u k⟫_ℝ) :=
    hasSum_sum fun i _ ↦ hasSum_sum fun k _ ↦
      (b.hasSum_inner_mul_inner (u i) (u k)).mul_left (⟪e i, R_M (e k)⟫_ℝ)
  have hRHS_eq : ∑ i : Fin n, ∑ k : Fin n, ⟪e i, R_M (e k)⟫_ℝ * ⟪u i, u k⟫_ℝ =
      (kernelMatrix H pts * (kernelMatrix H pts + lam • 1)⁻¹).trace := by
    have hu_inner : ∀ i k : Fin n, ⟪u i, u k⟫_ℝ = ⟪e i, K_M (e k)⟫_ℝ := fun i k ↦ by
      simp only [u, K_M, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
    have hparseval : ∀ k : Fin n,
        ∑ i : Fin n, ⟪e i, R_M (e k)⟫_ℝ * ⟪e i, K_M (e k)⟫_ℝ =
          ⟪R_M (e k), K_M (e k)⟫_ℝ := fun k ↦ by
      simpa only [real_inner_comm (e _) (R_M _)] using
        e.sum_inner_mul_inner (R_M (e k)) (K_M (e k))
    have hKM_sym : IsSelfAdjoint K_M := hK_M_pos.isSelfAdjoint
    have hRM_eq : ∀ k : Fin n,
        ⟪R_M (e k), K_M (e k)⟫_ℝ = ⟪e k, (K_M.comp R_M) (e k)⟫_ℝ := fun k ↦ by
      calc ⟪R_M (e k), K_M (e k)⟫_ℝ
          = ⟪K_M (R_M (e k)), e k⟫_ℝ := by
              rw [← ContinuousLinearMap.adjoint_inner_left, hKM_sym.adjoint_eq]
        _ = ⟪e k, (K_M.comp R_M) (e k)⟫_ℝ := by
              rw [real_inner_comm]
              rfl
    have hKR_mat : K_M.comp R_M =
        (kernelMatrix H pts *
          (kernelMatrix H pts + lam • 1)⁻¹).toEuclideanLin.toContinuousLinearMap := by
      let K := kernelMatrix H pts
      let _ : Invertible (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
        (posSemidef_add_smul_posDef (kernelMatrix_posSemidef H pts) hlam).isUnit.invertible
      have hKM_mat : K_M = K.toEuclideanLin.toContinuousLinearMap :=
        sampleEvalOp_comp_adjoint H pts
      have hBM_mat : (ContinuousLinearMap.posAddSmulEquiv K_M hK_M_pos hlam :
          EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
          (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin.toContinuousLinearMap := by
        ext z i
        rw [ContinuousLinearMap.posAddSmulEquiv_toCLM, add_apply, smul_apply, one_apply_eq_self,
          hKM_mat]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, WithLp.ofLp_toLp,
          Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply]
      have hRM_mat : R_M = (K + lam • 1)⁻¹.toEuclideanLin.toContinuousLinearMap := by
        refine ContinuousLinearMap.ext fun z ↦ ?_
        let B_M := ContinuousLinearMap.posAddSmulEquiv K_M hK_M_pos hlam
        apply B_M.injective
        have hspec : B_M (R_M z) = z := B_M.apply_symm_apply z
        have hrhs : B_M ((K + lam • 1)⁻¹.toEuclideanLin.toContinuousLinearMap z) = z := by
          change (B_M : _ →L[ℝ] _) ((K + lam • 1)⁻¹.toEuclideanLin.toContinuousLinearMap z) = z
          rw [hBM_mat]
          ext j
          simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, WithLp.ofLp_toLp,
            Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
        exact hspec.trans hrhs.symm
      rw [hKM_mat, hRM_mat]
      ext z i
      simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
        Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec, K]
    have hsum_comm : ∑ i : Fin n, ∑ k : Fin n, ⟪e i, R_M (e k)⟫_ℝ * ⟪u i, u k⟫_ℝ =
        ∑ k : Fin n, ⟪e k, (K_M.comp R_M) (e k)⟫_ℝ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp_rw [hu_inner]
      rw [hparseval k, hRM_eq k]
    rw [hsum_comm, hKR_mat, Matrix.trace]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_eq : ⟪e k, ((kernelMatrix H pts *
          (kernelMatrix H pts + lam • 1)⁻¹).toEuclideanLin.toContinuousLinearMap) (e k)⟫_ℝ =
        ((kernelMatrix H pts * (kernelMatrix H pts + lam • 1)⁻¹) *ᵥ (e k).ofLp) k := by
      rw [EuclideanSpace.basisFun_inner (Fin n) ℝ]
      rfl
    have hek : ∀ j : Fin n, (e k).ofLp j = if j = k then 1 else 0 := fun j ↦ by
      rw [← EuclideanSpace.basisFun_inner (Fin n) ℝ (e k) j]
      exact orthonormal_iff_ite.mp e.orthonormal j k
    rw [hk_eq]
    simp only [Matrix.diag_apply, Matrix.mulVec, dotProduct, hek, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hfun : (fun j : ι ↦ ∑ i : Fin n, ∑ k : Fin n,
      ⟪e i, R_M (e k)⟫_ℝ * (⟪u i, b j⟫_ℝ * ⟪b j, u k⟫_ℝ)) =
      fun j : ι ↦ ⟪b j, empiricalFilterOp H pts hlam (b j)⟫_ℝ :=
    funext fun j ↦ (hterm j).symm
  rw [← hRHS_eq, ← hfun]
  exact hsum_hasSum

theorem tsum_inner_empiricalFilter_eq_trace_kernelMatrix {ι : Type*}
    (b : HilbertBasis ι ℝ H) (pts : Fin n → X) {lam : ℝ} (hlam : 0 < lam) :
    ∑' j : ι, ⟪b j, empiricalFilterOp H pts hlam (b j)⟫_ℝ =
      (kernelMatrix H pts * (kernelMatrix H pts + lam • 1)⁻¹).trace :=
  (hasSum_inner_empiricalFilter_eq_trace_kernelMatrix H b pts hlam).tsum_eq

end EmpiricalFilterTrace

end Papers.arxiv_2605_11806
