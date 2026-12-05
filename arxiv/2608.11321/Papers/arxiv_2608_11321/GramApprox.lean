module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Avrachenkov, Lucas S. Sibemberg,
   Alexander Van Werde, "Spectral graph clustering with inhomogeneous latent geometry",
   arXiv:2608.11321 (v1), https://arxiv.org/abs/2608.11321. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11321.BlockEigenData
public import Papers.arxiv_2608_11321.MatrixConcentration
public import Papers.arxiv_2608_11321.SymmOrthogonalize
public import TauCeti.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Variance

/-!
# Gram Matrix Concentration and Sampled Kernel Approximation

Quantitative concentration and finite-rank approximation of the rescaled adjacency matrix
`(n ρ_n)^{-1} A` for Avrachenkov, Sibemberg, and Van Werde, *Spectral graph clustering with
inhomogeneous latent geometry* (`arXiv:2608.11321v1`), Sections 3 and Appendix A.2:

* `sampleKernelMat`, `BlockEigenData.evalMat`, and `BlockEigenData.evalGramMat`: the sampled
  kernel matrix `K_n`, truncated eigenfunction evaluation matrix `U_n`, and Gram matrix `U_nᵀ U_n`.
* `l2_opNorm_inv_smul_condExpAdj_sub_sampleKernelMat_le`: `‖(n ρ)^{-1} 𝔼[A|Z] - K_n‖ ≤ 1 / n`.
* `BlockEigenData.integral_frobeniusNormSq_sampleKernelMat_sub`: expected squared Frobenius
  truncation bound `∫ ‖K_n - U_n D_S U_nᵀ‖_F^2 ≤ tail(S) + C_S^2 / n`.
* `BlockEigenData.tendstoInProb_frobeniusNorm_evalGramMat`: Chebyshev WLLN `‖U_nᵀ U_n - I‖_F → 0`
  in probability.
* `BlockEigenData.eventually_prob_spectral_approx`: unified high-probability event combining
  Matrix Bernstein, kernel truncation, Gram concentration, and symmetric orthogonalization.

All results in this module are proved under standard Lean axioms.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2608_11321

/-! ### 1. Sampled Kernel Matrix, Evaluation Matrix, and Gram Matrix -/

section Matrices

variable {d k : ℕ} (M : MultiClusterModel d k)

/-- Sampled kernel matrix `K_n(v, w) = n⁻¹ 𝒜((X_v, σ_v), (X_w, σ_w))`. -/
noncomputable def sampleKernelMat (n : ℕ) (z : Fin n → M.X × Fin k) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun v w ↦ (n : ℝ)⁻¹ * M.blockKernel (z v) (z w)

lemma sampleKernelMat_def (n : ℕ) (z : Fin n → M.X × Fin k) :
    sampleKernelMat M n z = Matrix.of fun v w ↦ (n : ℝ)⁻¹ * M.blockKernel (z v) (z w) := by rfl

@[simp]
lemma sampleKernelMat_apply (n : ℕ) (z : Fin n → M.X × Fin k) (v w : Fin n) :
    sampleKernelMat M n z v w = (n : ℝ)⁻¹ * M.blockKernel (z v) (z w) := by rfl

lemma sampleKernelMat_isSymm (n : ℕ) (z : Fin n → M.X × Fin k) :
    (sampleKernelMat M n z).IsSymm := by
  ext v w
  simp only [Matrix.transpose_apply, sampleKernelMat_apply, M.blockKernel_symm]

lemma measurable_sampleKernelMat (n : ℕ) : Measurable (sampleKernelMat M n) := by
  refine Measurable.of_eval_matrix _ fun v w ↦ ?_
  simp only [sampleKernelMat_apply]
  have hpair : Measurable (fun z : Fin n → M.X × Fin k ↦ (z v, z w)) :=
    (measurable_pi_apply v).prodMk (measurable_pi_apply w)
  exact measurable_const.mul (M.measurable_blockKernel.comp hpair)

/-- Deterministic diagonal difference bound `‖(n ρ)⁻¹ 𝔼[A | Z] - K_n‖ ≤ n⁻¹`. -/
lemma l2_opNorm_inv_smul_condExpAdj_sub_sampleKernelMat_le {n : ℕ} (hn : 1 ≤ n)
    {ρ : ℝ} (hρ : 0 < ρ) (z : Fin n → M.X × Fin k) :
    ‖((n : ℝ) * ρ)⁻¹ • condExpAdj M ρ z - sampleKernelMat M n z‖ ≤ (n : ℝ)⁻¹ := by
  let diagVec : Fin n → ℝ := fun v ↦ -((n : ℝ)⁻¹ * M.blockKernel (z v) (z v))
  have hdiag : ((n : ℝ) * ρ)⁻¹ • condExpAdj M ρ z - sampleKernelMat M n z =
      Matrix.diagonal diagVec := by
    ext v w
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, condExpAdj_apply,
      sampleKernelMat_apply, Matrix.diagonal_apply]
    by_cases hvw : v = w
    · subst hvw; simp [diagVec]
    · simp only [hvw, ↓reduceIte]
      have hρ_ne : ρ ≠ 0 := hρ.ne'
      field_simp [hρ_ne]
      ring
  rw [hdiag, Matrix.l2_opNorm_diagonal]
  have hn_nn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  refine (pi_norm_le_iff_of_nonneg hn_nn).mpr fun v ↦ ?_
  rw [Real.norm_eq_abs]
  simp only [diagVec, abs_neg, abs_of_nonneg (mul_nonneg hn_nn (M.blockKernel_nonneg _ _))]
  exact mul_le_of_le_one_right hn_nn (M.blockKernel_le_one _ _)

end Matrices

namespace BlockEigenData

section EvalGram

variable {d k : ℕ} {M : MultiClusterModel d k} (D : BlockEigenData M)

/-- Evaluation matrix `U_n` with `(v, j)` entry `n^{-1/2} Ψ_{f j}(X_v, σ_v)`. -/
noncomputable def evalMat {r : ℕ} (f : Fin r ↪ Fin k × M.kernelEigenIdx) (n : ℕ)
    (z : Fin n → M.X × Fin k) : Matrix (Fin n) (Fin r) ℝ :=
  Matrix.of fun v j ↦ Real.sqrt (n : ℝ)⁻¹ * D.contEigenfun (f j) (z v)

lemma evalMat_def {r : ℕ} (f : Fin r ↪ Fin k × M.kernelEigenIdx) (n : ℕ)
    (z : Fin n → M.X × Fin k) :
    D.evalMat f n z = Matrix.of fun v j ↦ Real.sqrt (n : ℝ)⁻¹ * D.contEigenfun (f j) (z v) := by
  rfl

@[simp]
lemma evalMat_apply {r : ℕ} (f : Fin r ↪ Fin k × M.kernelEigenIdx) (n : ℕ)
    (z : Fin n → M.X × Fin k) (v : Fin n) (j : Fin r) :
    D.evalMat f n z v j = Real.sqrt (n : ℝ)⁻¹ * D.contEigenfun (f j) (z v) := by rfl

/-- Gram matrix `G_{n,S} = U_nᵀ U_n` of the sampled continuous eigenfunctions. -/
noncomputable def evalGramMat {r : ℕ} (f : Fin r ↪ Fin k × M.kernelEigenIdx) (n : ℕ)
    (z : Fin n → M.X × Fin k) : Matrix (Fin r) (Fin r) ℝ :=
  gramMatrix (D.evalMat f n z)

lemma evalGramMat_def {r : ℕ} (f : Fin r ↪ Fin k × M.kernelEigenIdx) (n : ℕ)
    (z : Fin n → M.X × Fin k) :
    D.evalGramMat f n z = gramMatrix (D.evalMat f n z) := by rfl

@[simp]
lemma evalGramMat_apply {r : ℕ} (f : Fin r ↪ Fin k × M.kernelEigenIdx) (n : ℕ)
    (z : Fin n → M.X × Fin k) (i j : Fin r) :
    D.evalGramMat f n z i j =
      (n : ℝ)⁻¹ * ∑ v : Fin n, D.contEigenfun (f i) (z v) * D.contEigenfun (f j) (z v) := by
  rw [evalGramMat_def, gramMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [evalMat_apply, evalMat_apply]
  have hsq : Real.sqrt (n : ℝ)⁻¹ * Real.sqrt (n : ℝ)⁻¹ = (n : ℝ)⁻¹ :=
    Real.mul_self_sqrt (inv_nonneg.mpr (Nat.cast_nonneg n))
  linear_combination (D.contEigenfun (f i) (z v) * D.contEigenfun (f j) (z v)) * hsq

lemma finiteRankKernelMat_evalMat_apply {r : ℕ} (f : Fin r ↪ Fin k × M.kernelEigenIdx) (n : ℕ)
    (z : Fin n → M.X × Fin k) (v w : Fin n) :
    finiteRankKernelMat (D.evalMat f n z) (fun j ↦ D.eigPair (f j)) v w =
      (n : ℝ)⁻¹ * D.truncKernel (Finset.univ.map f) (z v) (z w) := by
  rw [finiteRankKernelMat_def, Matrix.mul_apply, D.truncKernel_apply, Finset.sum_map,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, evalMat_apply]
  have hsq : Real.sqrt (n : ℝ)⁻¹ * Real.sqrt (n : ℝ)⁻¹ = (n : ℝ)⁻¹ :=
    Real.mul_self_sqrt (inv_nonneg.mpr (Nat.cast_nonneg n))
  linear_combination
    (D.eigPair (f j) * D.contEigenfun (f j) (z v) * D.contEigenfun (f j) (z w)) * hsq

lemma measurable_finiteRankKernelMat_evalMat {r : ℕ} (f : Fin r ↪ Fin k × M.kernelEigenIdx)
    (n : ℕ) :
    Measurable (fun z : Fin n → M.X × Fin k ↦
      finiteRankKernelMat (D.evalMat f n z) (fun j ↦ D.eigPair (f j))) := by
  refine Measurable.of_eval_matrix _ fun v w ↦ ?_
  simp_rw [finiteRankKernelMat_evalMat_apply]
  have hpair : Measurable (fun z : Fin n → M.X × Fin k ↦ (z v, z w)) :=
    (measurable_pi_apply v).prodMk (measurable_pi_apply w)
  have hker : Measurable (fun z : Fin n → M.X × Fin k ↦
      D.truncKernel (Finset.univ.map f) (z v) (z w)) :=
    (D.measurable_truncKernel (Finset.univ.map f)).comp hpair
  exact measurable_const.mul hker

lemma measurable_frobeniusNorm_evalGramMat_sub_one {r : ℕ}
    (f : Fin r ↪ Fin k × M.kernelEigenIdx) (n : ℕ) :
    Measurable (fun z : Fin n → M.X × Fin k ↦ frobeniusNorm (D.evalGramMat f n z - 1)) := by
  have heq : (fun z : Fin n → M.X × Fin k ↦ frobeniusNorm (D.evalGramMat f n z - 1)) =
      fun z ↦ Real.sqrt (∑ i : Fin r, ∑ j : Fin r,
        (D.evalGramMat f n z i j - (1 : Matrix (Fin r) (Fin r) ℝ) i j) ^ 2) := by
    ext z; rw [frobeniusNorm_def, frobeniusNormSq_apply]; rfl
  rw [heq]
  refine (Finset.measurable_sum Finset.univ fun i _ ↦
    Finset.measurable_sum Finset.univ fun j _ ↦ ?_).sqrt
  have hentry : Measurable (fun z : Fin n → M.X × Fin k ↦ D.evalGramMat f n z i j) := by
    simp_rw [evalGramMat_apply]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun v _ ↦
      ((D.measurable_contEigenfun (f i)).comp (measurable_pi_apply v)).mul
        ((D.measurable_contEigenfun (f j)).comp (measurable_pi_apply v)))
  exact (hentry.sub measurable_const).pow_const 2

end EvalGram

/-! ### 2. Expected Squared Frobenius Truncation Error and Markov Tail -/

section Truncation

variable {d k : ℕ} {M : MultiClusterModel d k} (D : BlockEigenData M)

lemma integral_frobeniusNormSq_sampleKernelMat_sub
    {r : ℕ} {f : Fin r ↪ Fin k × M.kernelEigenIdx}
    (hf : ∀ j : Fin r, M.kernelEigenvalues (f j).2 ≠ 0)
    {C : ℝ} (hC : ∀ z₁ z₂ : M.X × Fin k, |D.truncErr (Finset.univ.map f) z₁ z₂| ≤ C)
    {n : ℕ} (hn : 1 ≤ n) :
    ∫ z : Fin n → M.X × Fin k,
        frobeniusNormSq (sampleKernelMat M n z -
          finiteRankKernelMat (D.evalMat f n z) (fun j ↦ D.eigPair (f j)))
        ∂(latentClusterPiMeasure M n) ≤
      ((∑' p : Fin k × M.kernelEigenIdx, (D.eigPair p) ^ 2) -
        ∑ p ∈ Finset.univ.map f, (D.eigPair p) ^ 2) + C ^ 2 / (n : ℝ) := by
  have : IsProbabilityMeasure M.latentClusterMeasure := M.isProbabilityMeasure_latentClusterMeasure
  have : IsProbabilityMeasure (latentClusterPiMeasure M n) :=
    isProbabilityMeasure_latentClusterPiMeasure M n
  let S := Finset.univ.map f
  have hS : ∀ p ∈ S, M.kernelEigenvalues p.2 ≠ 0 := fun p hp ↦ by
    rcases Finset.mem_map.mp hp with ⟨j, _, rfl⟩; exact hf j
  let tailS : ℝ :=
    (∑' p : Fin k × M.kernelEigenIdx, (D.eigPair p) ^ 2) - ∑ p ∈ S, (D.eigPair p) ^ 2
  have htail_eq : ∫ p : (M.X × Fin k) × (M.X × Fin k), (D.truncErr S p.1 p.2) ^ 2
      ∂(M.latentClusterMeasure.prod M.latentClusterMeasure) = tailS := D.integral_truncErr_sq hS
  have hfrob_eq : ∀ z : Fin n → M.X × Fin k,
      frobeniusNormSq (sampleKernelMat M n z -
        finiteRankKernelMat (D.evalMat f n z) (fun j ↦ D.eigPair (f j))) =
      (n : ℝ)⁻¹ ^ 2 * ∑ v : Fin n, ∑ w : Fin n, (D.truncErr S (z v) (z w)) ^ 2 := fun z ↦ by
    rw [frobeniusNormSq_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Matrix.sub_apply, sampleKernelMat_apply, finiteRankKernelMat_evalMat_apply,
      ← mul_sub, ← D.truncErr_apply S (z v) (z w), mul_pow]
  have hint_vw : ∀ v w : Fin n,
      Integrable (fun z : Fin n → M.X × Fin k ↦ (D.truncErr S (z v) (z w)) ^ 2)
        (latentClusterPiMeasure M n) := fun v w ↦ by
    have hpair : Measurable (fun z : Fin n → M.X × Fin k ↦ (z v, z w)) :=
      (measurable_pi_apply v).prodMk (measurable_pi_apply w)
    have hm0 : Measurable (fun z : Fin n → M.X × Fin k ↦ D.truncErr S (z v) (z w)) :=
      (D.measurable_truncErr S).comp hpair
    refine Integrable.of_bound (hm0.pow_const 2).aestronglyMeasurable (C ^ 2)
      (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC (z v) (z w)) 2
  have hbound_vw : ∀ v w : Fin n,
      ∫ z : Fin n → M.X × Fin k, (D.truncErr S (z v) (z w)) ^ 2 ∂(latentClusterPiMeasure M n) ≤
        tailS + if v = w then C ^ 2 else 0 := fun v w ↦ by
    by_cases hvw : v = w
    · subst hvw
      have hle : ∫ z : Fin n → M.X × Fin k, (D.truncErr S (z v) (z v)) ^ 2
          ∂(latentClusterPiMeasure M n) ≤ C ^ 2 := by
        calc ∫ z, (D.truncErr S (z v) (z v)) ^ 2 ∂(latentClusterPiMeasure M n)
            ≤ ∫ _ : Fin n → M.X × Fin k, C ^ 2 ∂(latentClusterPiMeasure M n) :=
              integral_mono (hint_vw v v) (integrable_const _) fun z ↦ by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hC (z v) (z v)) 2
          _ = C ^ 2 := by simp
      have htail_nn : 0 ≤ tailS := by rw [← htail_eq]; exact integral_nonneg fun _ ↦ sq_nonneg _
      simp only [↓reduceIte]; linarith
    · simp only [hvw, ↓reduceIte, add_zero]
      have hmp : MeasurePreserving (fun z : Fin n → M.X × Fin k ↦ (z v, z w))
          (latentClusterPiMeasure M n) (M.latentClusterMeasure.prod M.latentClusterMeasure) := by
        rw [latentClusterPiMeasure_def]
        exact TauCeti.measurePreserving_eval_pair (fun _ : Fin n ↦ M.latentClusterMeasure) hvw
      have hg_meas : AEStronglyMeasurable
          (fun p : (M.X × Fin k) × (M.X × Fin k) ↦ (D.truncErr S p.1 p.2) ^ 2)
          ((latentClusterPiMeasure M n).map (fun z ↦ (z v, z w))) := by
        rw [hmp.map_eq]; exact ((D.measurable_truncErr S).pow_const 2).aestronglyMeasurable
      have heq_int := MeasureTheory.integral_map hmp.measurable.aemeasurable hg_meas
      rw [hmp.map_eq, htail_eq] at heq_int; exact heq_int.symm.le
  have hsum_le : (∑ v : Fin n, ∑ w : Fin n,
      ∫ z : Fin n → M.X × Fin k, (D.truncErr S (z v) (z w)) ^ 2 ∂(latentClusterPiMeasure M n)) ≤
      (n : ℝ) * (n : ℝ) * tailS + (n : ℝ) * C ^ 2 := by
    calc ∑ v : Fin n, ∑ w : Fin n,
          ∫ z, (D.truncErr S (z v) (z w)) ^ 2 ∂(latentClusterPiMeasure M n)
        ≤ ∑ v : Fin n, ∑ w : Fin n, (tailS + if v = w then C ^ 2 else 0) :=
          Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun w _ ↦ hbound_vw v w
      _ = (n : ℝ) * (n : ℝ) * tailS + (n : ℝ) * C ^ 2 := by simp [Finset.sum_add_distrib]; ring
  have hswap : (∑ v : Fin n, ∫ z : Fin n → M.X × Fin k,
      ∑ w : Fin n, (D.truncErr S (z v) (z w)) ^ 2 ∂(latentClusterPiMeasure M n)) =
      ∑ v : Fin n, ∑ w : Fin n,
        ∫ z, (D.truncErr S (z v) (z w)) ^ 2 ∂(latentClusterPiMeasure M n) :=
    Finset.sum_congr rfl fun v _ ↦ integral_finsetSum Finset.univ fun w _ ↦ hint_vw v w
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  simp_rw [hfrob_eq]
  rw [integral_const_mul, integral_finsetSum _ fun v _ ↦
    integrable_finsetSum _ fun w _ ↦ hint_vw v w, hswap]
  calc (n : ℝ)⁻¹ ^ 2 * ∑ v : Fin n, ∑ w : Fin n,
        ∫ z, (D.truncErr S (z v) (z w)) ^ 2 ∂(latentClusterPiMeasure M n)
      ≤ (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * (n : ℝ) * tailS + (n : ℝ) * C ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
    _ = tailS + C ^ 2 / (n : ℝ) := by field_simp [hn_pos.ne']

lemma prob_norm_sampleKernelMat_sub_finiteRank_le {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (Smp : BlockLatentSpaceSample M ρ hρ Ω)
    {r : ℕ} {f : Fin r ↪ Fin k × M.kernelEigenIdx}
    (hf : ∀ j : Fin r, M.kernelEigenvalues (f j).2 ≠ 0)
    {C : ℝ} (hC : ∀ z₁ z₂ : M.X × Fin k, |D.truncErr (Finset.univ.map f) z₁ z₂| ≤ C)
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    (Smp.prob n).real {ω : Ω n | ε ≤ ‖sampleKernelMat M n (Smp.Z n ω) -
        finiteRankKernelMat (D.evalMat f n (Smp.Z n ω)) (fun j ↦ D.eigPair (f j))‖} ≤
      (((∑' p : Fin k × M.kernelEigenIdx, (D.eigPair p) ^ 2) -
          ∑ p ∈ Finset.univ.map f, (D.eigPair p) ^ 2) + C ^ 2 / (n : ℝ)) / ε ^ 2 := by
  have : IsProbabilityMeasure (Smp.prob n) := Smp.instProb n
  have : IsProbabilityMeasure (latentClusterPiMeasure M n) :=
    isProbabilityMeasure_latentClusterPiMeasure M n
  let fn : (Fin n → M.X × Fin k) → ℝ := fun z ↦
    frobeniusNormSq (sampleKernelMat M n z -
      finiteRankKernelMat (D.evalMat f n z) (fun j ↦ D.eigPair (f j)))
  have hfn_meas : Measurable fn := by
    simp only [fn, frobeniusNormSq_apply]
    refine Finset.measurable_sum Finset.univ fun v _ ↦ Finset.measurable_sum Finset.univ fun w _ ↦
      ((Measurable.eval_matrix (measurable_sampleKernelMat M n)).sub
        (Measurable.eval_matrix (D.measurable_finiteRankKernelMat_evalMat f n))).pow_const 2
  have hfn_int : Integrable fn (latentClusterPiMeasure M n) := by
    let B : ℝ := (n : ℝ) * (n : ℝ) * ((n : ℝ)⁻¹ ^ 2 * C ^ 2)
    refine Integrable.of_bound hfn_meas.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (frobeniusNormSq_nonneg _)]
    simp only [frobeniusNormSq_apply]
    have hterm : ∀ v w : Fin n, (sampleKernelMat M n z -
        finiteRankKernelMat (D.evalMat f n z) (fun j ↦ D.eigPair (f j))) v w ^ 2 ≤
        (n : ℝ)⁻¹ ^ 2 * C ^ 2 := fun v w ↦ by
      rw [Matrix.sub_apply, sampleKernelMat_apply, finiteRankKernelMat_evalMat_apply,
        ← mul_sub, ← D.truncErr_apply (Finset.univ.map f) (z v) (z w), mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hC (z v) (z w)) 2
    calc ∑ v : Fin n, ∑ w : Fin n, (sampleKernelMat M n z -
          finiteRankKernelMat (D.evalMat f n z) (fun j ↦ D.eigPair (f j))) v w ^ 2
        ≤ ∑ _ : Fin n, ∑ _ : Fin n, (n : ℝ)⁻¹ ^ 2 * C ^ 2 :=
          Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun w _ ↦ hterm v w
      _ = B := by simp [B]; ring
  have hsub : {ω : Ω n | ε ≤ ‖sampleKernelMat M n (Smp.Z n ω) -
        finiteRankKernelMat (D.evalMat f n (Smp.Z n ω)) (fun j ↦ D.eigPair (f j))‖} ⊆
      (Smp.Z n) ⁻¹' {z : Fin n → M.X × Fin k | ε ^ 2 ≤ fn z} := fun ω hω ↦ by
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hω ⊢
    have hle_frob := hω.trans (l2_opNorm_le_frobeniusNorm _)
    have hsq := pow_le_pow_left₀ hε.le hle_frob 2
    rwa [frobeniusNorm_sq] at hsq
  have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun z ↦ frobeniusNormSq_nonneg _) hfn_int (ε ^ 2)
  have hint_bd := D.integral_frobeniusNormSq_sampleKernelMat_sub hf hC hn
  have hmeas_set : MeasurableSet {z : Fin n → M.X × Fin k | ε ^ 2 ≤ fn z} :=
    hfn_meas measurableSet_Ici
  have hmeas_z : (Smp.prob n).real ((Smp.Z n) ⁻¹' {z | ε ^ 2 ≤ fn z}) =
      (latentClusterPiMeasure M n).real {z | ε ^ 2 ≤ fn z} := by
    rw [measureReal_def, measureReal_def, ← Smp.map_Z_eq n,
      Measure.map_apply (Smp.measurable_Z n) hmeas_set]
  calc (Smp.prob n).real {ω | ε ≤ ‖sampleKernelMat M n (Smp.Z n ω) -
          finiteRankKernelMat (D.evalMat f n (Smp.Z n ω)) (fun j ↦ D.eigPair (f j))‖}
      ≤ (Smp.prob n).real ((Smp.Z n) ⁻¹' {z | ε ^ 2 ≤ fn z}) := measureReal_mono hsub
    _ = (latentClusterPiMeasure M n).real {z | ε ^ 2 ≤ fn z} := hmeas_z
    _ ≤ (∫ z, fn z ∂(latentClusterPiMeasure M n)) / ε ^ 2 :=
        (le_div_iff₀' (sq_pos_of_pos hε)).mpr hmarkov
    _ ≤ (((∑' p : Fin k × M.kernelEigenIdx, (D.eigPair p) ^ 2) -
          ∑ p ∈ Finset.univ.map f, (D.eigPair p) ^ 2) + C ^ 2 / (n : ℝ)) / ε ^ 2 :=
        div_le_div_of_nonneg_right hint_bd (sq_nonneg ε)

end Truncation

/-! ### 3. Chebyshev WLLN for the Sample Gram Matrix -/

section GramWLLN

variable {d k : ℕ} {M : MultiClusterModel d k} (D : BlockEigenData M)

lemma integral_contEigenfun_mul_self {p : Fin k × M.kernelEigenIdx}
    (hp : M.kernelEigenvalues p.2 ≠ 0) :
    ∫ z : M.X × Fin k, D.contEigenfun p z * D.contEigenfun p z ∂M.latentClusterMeasure = 1 := by
  classical
  have hinner : ∫ z : M.X × Fin k, D.contEigenfun p z * D.contEigenfun p z
      ∂M.latentClusterMeasure = ⟪D.tensorEigenfun p.1 p.2, D.tensorEigenfun p.1 p.2⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [D.contEigenfun_ae_eq hp] with z hz
    simp only [RCLike.inner_apply, conj_trivial, hz]
  rw [hinner, D.tensorEigenfun_apply, M.inner_tensorLp, D.h_orth p.1 p.1,
    orthonormal_iff_ite.mp M.kernelEigenbasis.orthonormal p.2 p.2]
  simp

lemma integral_contEigenfun_mul_ne {p q : Fin k × M.kernelEigenIdx}
    (hp : M.kernelEigenvalues p.2 ≠ 0) (hq : M.kernelEigenvalues q.2 ≠ 0) (hpq : p ≠ q) :
    ∫ z : M.X × Fin k, D.contEigenfun p z * D.contEigenfun q z ∂M.latentClusterMeasure = 0 := by
  classical
  have hinner : ∫ z : M.X × Fin k, D.contEigenfun p z * D.contEigenfun q z
      ∂M.latentClusterMeasure = ⟪D.tensorEigenfun p.1 p.2, D.tensorEigenfun q.1 q.2⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [D.contEigenfun_ae_eq hp, D.contEigenfun_ae_eq hq] with z hzp hzq
    simp only [RCLike.inner_apply, conj_trivial, hzp, hzq, mul_comm]
  rw [hinner, D.tensorEigenfun_apply, D.tensorEigenfun_apply, M.inner_tensorLp, D.h_orth p.1 q.1,
    orthonormal_iff_ite.mp M.kernelEigenbasis.orthonormal p.2 q.2]
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2
  · exact (hpq (Prod.ext h1 h2)).elim
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

private lemma prob_abs_gramEntry_sub_le {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (Smp : BlockLatentSpaceSample M ρ hρ Ω)
    {r : ℕ} (f : Fin r ↪ Fin k × M.kernelEigenIdx)
    (hf : ∀ j : Fin r, M.kernelEigenvalues (f j).2 ≠ 0) (i j : Fin r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ}, 1 ≤ n → ∀ {ε : ℝ}, 0 < ε →
      (Smp.prob n).real {ω : Ω n | ε ≤
        |D.evalGramMat f n (Smp.Z n ω) i j - (1 : Matrix (Fin r) (Fin r) ℝ) i j|} ≤
        C ^ 2 / ((n : ℝ) * ε ^ 2) := by
  have : IsProbabilityMeasure M.latentClusterMeasure := M.isProbabilityMeasure_latentClusterMeasure
  obtain ⟨Bi, hBi_nn, hBi⟩ := D.abs_contEigenfun_le_bound (f i)
  obtain ⟨Bj, hBj_nn, hBj⟩ := D.abs_contEigenfun_le_bound (f j)
  refine ⟨Bi * Bj, mul_nonneg hBi_nn hBj_nn, fun {n} hn {ε} hε ↦ ?_⟩
  have : IsProbabilityMeasure (latentClusterPiMeasure M n) :=
    isProbabilityMeasure_latentClusterPiMeasure M n
  let g : M.X × Fin k → ℝ := fun z ↦ D.contEigenfun (f i) z * D.contEigenfun (f j) z
  have hg_meas : Measurable g :=
    (D.measurable_contEigenfun (f i)).mul (D.measurable_contEigenfun (f j))
  have hg_bd : ∀ z : M.X × Fin k, g z ∈ Set.Icc (-(Bi * Bj)) (Bi * Bj) := fun z ↦ by
    refine abs_le.mp ?_; rw [abs_mul]
    exact mul_le_mul (hBi z) (hBj z) (abs_nonneg _) hBi_nn
  have hg_memLp : MemLp g 2 M.latentClusterMeasure :=
    MemLp.of_bound hg_meas.aestronglyMeasurable (Bi * Bj)
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hBi z) (hBj z) (abs_nonneg _) hBi_nn)
  have hvar_g : Var[g; M.latentClusterMeasure] ≤ (Bi * Bj) ^ 2 := by
    have hpop := ProbabilityTheory.variance_le_sq_of_bounded (μ := M.latentClusterMeasure)
      (Filter.Eventually.of_forall hg_bd) hg_meas.aemeasurable
    simpa [show (Bi * Bj - -(Bi * Bj)) / 2 = Bi * Bj by ring] using hpop
  let Y : (Fin n → M.X × Fin k) → ℝ := fun z ↦ (n : ℝ)⁻¹ * ∑ v : Fin n, g (z v)
  have hY_meas : Measurable Y :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun v _ ↦
      hg_meas.comp (measurable_pi_apply v))
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hY_memLp : MemLp Y 2 (latentClusterPiMeasure M n) := by
    refine MemLp.of_bound hY_meas.aestronglyMeasurable (Bi * Bj)
      (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    calc (n : ℝ)⁻¹ * |∑ v : Fin n, g (z v)|
        ≤ (n : ℝ)⁻¹ * ∑ v : Fin n, |g (z v)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
            (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, (Bi * Bj) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun v _ ↦ abs_le.mpr (hg_bd (z v)))
            (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ = Bi * Bj := by simp [hn_pos.ne']
  have hint_g : ∫ z : M.X × Fin k, g z ∂M.latentClusterMeasure =
      (1 : Matrix (Fin r) (Fin r) ℝ) i j := by
    rw [Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simpa only [↓reduceIte] using D.integral_contEigenfun_mul_self (hf i)
    · have hne : f i ≠ f j := fun h ↦ hij (f.injective h)
      simpa only [hij, ↓reduceIte] using D.integral_contEigenfun_mul_ne (hf i) (hf j) hne
  have hint_eval : ∀ v : Fin n,
      ∫ z : Fin n → M.X × Fin k, g (z v) ∂(latentClusterPiMeasure M n) =
        (1 : Matrix (Fin r) (Fin r) ℝ) i j := fun v ↦ by
    have hmp : MeasurePreserving (Function.eval v) (latentClusterPiMeasure M n)
        M.latentClusterMeasure := by
      rw [latentClusterPiMeasure_def]
      exact MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ M.latentClusterMeasure) v
    have hmap := MeasureTheory.integral_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact hg_meas.aestronglyMeasurable)
    rw [hmp.map_eq, hint_g] at hmap; exact hmap.symm
  have hint_Y : (latentClusterPiMeasure M n)[Y] = (1 : Matrix (Fin r) (Fin r) ℝ) i j := by
    have hint_gv : ∀ v : Fin n, Integrable (fun z : Fin n → M.X × Fin k ↦ g (z v))
        (latentClusterPiMeasure M n) := fun v ↦
      Integrable.of_bound ((hg_meas.comp (measurable_pi_apply v)).aestronglyMeasurable)
        (Bi * Bj) (Filter.Eventually.of_forall fun z ↦ abs_le.mpr (hg_bd (z v)))
    change ∫ z, (n : ℝ)⁻¹ * ∑ v : Fin n, g (z v) ∂(latentClusterPiMeasure M n) = _
    rw [integral_const_mul, integral_finsetSum Finset.univ fun v _ ↦ hint_gv v]
    simp_rw [hint_eval]; simp [hn_pos.ne']
  have hvar_Y : Var[Y; latentClusterPiMeasure M n] ≤ (Bi * Bj) ^ 2 / (n : ℝ) := by
    let Sfn : (Fin n → M.X × Fin k) → ℝ := ∑ v : Fin n, fun z ↦ g (z v)
    have hY_eq : Y = fun z ↦ (n : ℝ)⁻¹ * Sfn z := by ext z; simp [Y, Sfn, Finset.sum_apply]
    have hvar_sum : Var[Sfn; latentClusterPiMeasure M n] =
        ∑ _ : Fin n, Var[g; M.latentClusterMeasure] := by
      rw [latentClusterPiMeasure_def]
      exact ProbabilityTheory.variance_sum_pi (μ := fun _ : Fin n ↦ M.latentClusterMeasure)
        (X := fun _ ↦ g) (fun _ ↦ hg_memLp)
    calc Var[Y; latentClusterPiMeasure M n]
        = ((n : ℝ)⁻¹) ^ 2 * Var[Sfn; latentClusterPiMeasure M n] := by
          rw [hY_eq, ProbabilityTheory.variance_const_mul]
      _ = ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * Var[g; M.latentClusterMeasure]) := by
          rw [hvar_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ ≤ ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * (Bi * Bj) ^ 2) := by gcongr
      _ = (Bi * Bj) ^ 2 / (n : ℝ) := by field_simp [hn_pos.ne']
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hY_memLp hε
  rw [hint_Y] at hcheb
  have hev_meas : MeasurableSet
      {z : Fin n → M.X × Fin k | ε ≤ |Y z - (1 : Matrix (Fin r) (Fin r) ℝ) i j|} :=
    (continuous_abs.measurable.comp (hY_meas.sub measurable_const)) measurableSet_Ici
  have hmeas_eq : (Smp.prob n).real
        {ω : Ω n | ε ≤ |Y (Smp.Z n ω) - (1 : Matrix (Fin r) (Fin r) ℝ) i j|} =
      (latentClusterPiMeasure M n).real
        {z | ε ≤ |Y z - (1 : Matrix (Fin r) (Fin r) ℝ) i j|} := by
    rw [measureReal_def, measureReal_def, ← Smp.map_Z_eq n,
      Measure.map_apply (Smp.measurable_Z n) hev_meas]; rfl
  have hreal_cheb : (latentClusterPiMeasure M n).real
        {z | ε ≤ |Y z - (1 : Matrix (Fin r) (Fin r) ℝ) i j|} ≤
      Var[Y; latentClusterPiMeasure M n] / ε ^ 2 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) hcheb
  have hY_gram : ∀ ω : Ω n, Y (Smp.Z n ω) = D.evalGramMat f n (Smp.Z n ω) i j := fun ω ↦ by
    simp [Y, g]
  calc (Smp.prob n).real {ω | ε ≤
          |D.evalGramMat f n (Smp.Z n ω) i j - (1 : Matrix (Fin r) (Fin r) ℝ) i j|}
      = (Smp.prob n).real {ω | ε ≤ |Y (Smp.Z n ω) - (1 : Matrix (Fin r) (Fin r) ℝ) i j|} := by
        simp_rw [← hY_gram]
    _ = (latentClusterPiMeasure M n).real
          {z | ε ≤ |Y z - (1 : Matrix (Fin r) (Fin r) ℝ) i j|} := hmeas_eq
    _ ≤ Var[Y; latentClusterPiMeasure M n] / ε ^ 2 := hreal_cheb
    _ ≤ ((Bi * Bj) ^ 2 / (n : ℝ)) / ε ^ 2 := div_le_div_of_nonneg_right hvar_Y (sq_nonneg ε)
    _ = (Bi * Bj) ^ 2 / ((n : ℝ) * ε ^ 2) := by ring

theorem tendstoInProb_frobeniusNorm_evalGramMat
    {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (Smp : BlockLatentSpaceSample M ρ hρ Ω)
    {r : ℕ} (f : Fin r ↪ Fin k × M.kernelEigenIdx)
    (hf : ∀ j : Fin r, M.kernelEigenvalues (f j).2 ≠ 0) :
    TendstoInProb Smp.prob
      (fun n ω ↦ frobeniusNorm (D.evalGramMat f n (Smp.Z n ω) - 1)) 0 := by
  rw [tendstoInProb_iff]
  intro ε hε
  by_cases hr : r = 0
  · subst hr
    have hzero : ∀ n ω, frobeniusNorm (D.evalGramMat f n (Smp.Z n ω) - 1) = 0 := fun n ω ↦ by
      rw [frobeniusNorm_def, frobeniusNormSq_apply]; simp
    simp_rw [hzero, sub_zero, abs_zero]
    have hset : ∀ n, {ω : Ω n | ε ≤ (0 : ℝ)} = ∅ := fun n ↦ by ext ω; simp [hε]
    simp_rw [hset]; simp
  · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr
    let δ : ℝ := ε / ((r : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    have hpair : ∀ ij : Fin r × Fin r, ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ}, 1 ≤ n →
        (Smp.prob n).real {ω : Ω n | δ ≤
          |D.evalGramMat f n (Smp.Z n ω) ij.1 ij.2 -
            (1 : Matrix (Fin r) (Fin r) ℝ) ij.1 ij.2|} ≤
          C ^ 2 / ((n : ℝ) * δ ^ 2) := fun ⟨i, j⟩ ↦ by
      obtain ⟨C, hC_nn, hC⟩ := D.prob_abs_gramEntry_sub_le Smp f hf i j
      exact ⟨C, hC_nn, fun hn ↦ hC hn hδ⟩
    choose C _ hC using hpair
    let Cmax : ℝ := ∑ ij : Fin r × Fin r, C ij ^ 2
    have hbound_zero : Tendsto (fun n : ℕ ↦ Cmax / ((n : ℝ) * δ ^ 2)) atTop (nhds 0) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (Cmax / δ ^ 2) / (n : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      exact hdiv.congr fun n ↦ by ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_zero
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : IsProbabilityMeasure (Smp.prob n) := Smp.instProb n
    have hsub : {ω : Ω n | ε ≤ |frobeniusNorm (D.evalGramMat f n (Smp.Z n ω) - 1) - 0|} ⊆
        ⋃ ij : Fin r × Fin r, {ω : Ω n | δ ≤
          |D.evalGramMat f n (Smp.Z n ω) ij.1 ij.2 -
            (1 : Matrix (Fin r) (Fin r) ℝ) ij.1 ij.2|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, sub_zero, abs_of_nonneg (frobeniusNorm_nonneg _)] at hω
      by_contra hnot
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
      have hne_fin : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr_pos⟩, Finset.mem_univ _⟩
      have hsq_lt : frobeniusNormSq (D.evalGramMat f n (Smp.Z n ω) - 1) < ε ^ 2 := by
        rw [frobeniusNormSq_apply]
        calc ∑ i : Fin r, ∑ j : Fin r,
              (D.evalGramMat f n (Smp.Z n ω) i j - (1 : Matrix (Fin r) (Fin r) ℝ) i j) ^ 2
            < ∑ _ : Fin r, ∑ _ : Fin r, δ ^ 2 := by
              refine Finset.sum_lt_sum_of_nonempty hne_fin fun i _ ↦
                Finset.sum_lt_sum_of_nonempty hne_fin fun j _ ↦ ?_
              let diff := D.evalGramMat f n (Smp.Z n ω) i j - (1 : Matrix (Fin r) (Fin r) ℝ) i j
              change diff ^ 2 < δ ^ 2
              rw [← sq_abs]
              exact sq_lt_sq' (by linarith [abs_nonneg diff]) (hnot (i, j))
          _ = (r : ℝ) ^ 2 * δ ^ 2 := by simp; ring
          _ ≤ ((r : ℝ) + 1) ^ 2 * δ ^ 2 := by gcongr; linarith
          _ = ε ^ 2 := by simp only [δ]; field_simp [show (r : ℝ) + 1 ≠ 0 by positivity]
      have hlt : frobeniusNorm (D.evalGramMat f n (Smp.Z n ω) - 1) < ε := by
        rw [frobeniusNorm_def, Real.sqrt_lt' hε]; exact hsq_lt
      linarith
    have hunion : (Smp.prob n).real (⋃ ij : Fin r × Fin r, {ω : Ω n | δ ≤
          |D.evalGramMat f n (Smp.Z n ω) ij.1 ij.2 -
            (1 : Matrix (Fin r) (Fin r) ℝ) ij.1 ij.2|}) ≤
        ∑ ij : Fin r × Fin r, (Smp.prob n).real {ω : Ω n | δ ≤
          |D.evalGramMat f n (Smp.Z n ω) ij.1 ij.2 -
            (1 : Matrix (Fin r) (Fin r) ℝ) ij.1 ij.2|} := by
      have h_enn := MeasureTheory.measure_iUnion_fintype_le (Smp.prob n)
        fun ij : Fin r × Fin r ↦ {ω : Ω n | δ ≤
          |D.evalGramMat f n (Smp.Z n ω) ij.1 ij.2 -
            (1 : Matrix (Fin r) (Fin r) ℝ) ij.1 ij.2|}
      rw [measureReal_def]
      calc ((Smp.prob n) (⋃ ij, _)).toReal
          ≤ (∑ ij : Fin r × Fin r, Smp.prob n {ω | δ ≤
              |D.evalGramMat f n (Smp.Z n ω) ij.1 ij.2 -
                (1 : Matrix (Fin r) (Fin r) ℝ) ij.1 ij.2|}).toReal :=
            (ENNReal.toReal_le_toReal (measure_ne_top _ _)
              (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _)).mpr h_enn
        _ = ∑ ij : Fin r × Fin r, (Smp.prob n).real {ω | δ ≤
              |D.evalGramMat f n (Smp.Z n ω) ij.1 ij.2 -
                (1 : Matrix (Fin r) (Fin r) ℝ) ij.1 ij.2|} := by
            rw [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]; rfl
    calc (Smp.prob n).real {ω | ε ≤ |frobeniusNorm (D.evalGramMat f n (Smp.Z n ω) - 1) - 0|}
        ≤ (Smp.prob n).real (⋃ ij : Fin r × Fin r, _) := measureReal_mono hsub
      _ ≤ ∑ ij : Fin r × Fin r, (Smp.prob n).real {ω | δ ≤
            |D.evalGramMat f n (Smp.Z n ω) ij.1 ij.2 -
              (1 : Matrix (Fin r) (Fin r) ℝ) ij.1 ij.2|} := hunion
      _ ≤ ∑ ij : Fin r × Fin r, C ij ^ 2 / ((n : ℝ) * δ ^ 2) :=
          Finset.sum_le_sum fun ij _ ↦ hC ij hn
      _ = Cmax / ((n : ℝ) * δ ^ 2) := by simp only [Cmax, Finset.sum_div]

end GramWLLN

/-! ### 4. Finite Truncation Set and Spectral Approximation Event -/

section SpectralEvent

variable {d k : ℕ} {M : MultiClusterModel d k} (D : BlockEigenData M)

lemma hasEigenvalue_blockKernelOp_eigPair (p : Fin k × M.kernelEigenIdx) :
    Module.End.HasEigenvalue
      (M.blockKernelOp : Module.End ℝ (Lp ℝ 2 M.latentClusterMeasure)) (D.eigPair p) := by
  have hne : D.blockEigenbasis p ≠ 0 := fun h0 ↦ by
    have h1 := D.blockEigenbasis.orthonormal.1 p
    rw [h0, norm_zero] at h1
    norm_num at h1
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr (D.blockKernelOp_blockEigenbasis p), hne⟩

lemma exists_truncFinset {B : Set ℝ} (h0 : (0 : ℝ) ∉ closure B) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (Fin k × M.kernelEigenIdx),
      (∀ p : Fin k × M.kernelEigenIdx, D.eigPair p ∈ B → p ∈ S) ∧
      (∀ p ∈ S, M.kernelEigenvalues p.2 ≠ 0) ∧
      (∑' p : Fin k × M.kernelEigenIdx, (D.eigPair p) ^ 2) -
        ∑ p ∈ S, (D.eigPair p) ^ 2 < ε := by
  classical
  let S₀ := (D.finite_eigPair_mem h0).toFinset
  have hsum : Tendsto (fun T : Finset (Fin k × M.kernelEigenIdx) ↦
      ∑ p ∈ T, (D.eigPair p) ^ 2) atTop
      (nhds (∑' p : Fin k × M.kernelEigenIdx, (D.eigPair p) ^ 2)) :=
    D.summable_sq_eigPair.hasSum
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hsum ε hε
  have hT_self := hT T le_rfl
  let Tnz := T.filter fun p ↦ M.kernelEigenvalues p.2 ≠ 0
  let S := S₀ ∪ Tnz
  have hS_ker : ∀ p ∈ S, M.kernelEigenvalues p.2 ≠ 0 := fun p hp ↦ by
    rcases Finset.mem_union.mp hp with hp0 | hp1
    · have hpB : D.eigPair p ∈ B := by simpa [S₀, Set.Finite.mem_toFinset] using hp0
      intro hker0
      have heig0 : D.eigPair p = 0 := by simp [hker0]
      exact h0 (subset_closure (heig0 ▸ hpB))
    · exact (Finset.mem_filter.mp hp1).2
  have hT_eq : ∑ p ∈ Tnz, (D.eigPair p) ^ 2 = ∑ p ∈ T, (D.eigPair p) ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h : M.kernelEigenvalues p.2 = 0
    · simp [h]
    · simp [h]
  have hS_ge : ∑ p ∈ T, (D.eigPair p) ^ 2 ≤ ∑ p ∈ S, (D.eigPair p) ^ 2 := by
    rw [← hT_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun _ _ _ ↦ sq_nonneg _
  rw [Real.dist_eq, abs_lt] at hT_self
  refine ⟨S, fun p hpB ↦ Finset.mem_union_left _ ?_, hS_ker, by linarith⟩
  simpa [S₀, Set.Finite.mem_toFinset] using hpB

private lemma measurableSet_isSymm {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (Smp : BlockLatentSpaceSample M ρ hρ Ω) (n : ℕ) :
    MeasurableSet {ω : Ω n | (Smp.A n ω).IsSymm} := by
  have hEq : {ω : Ω n | (Smp.A n ω).IsSymm} =
      ⋂ v : Fin n, ⋂ w : Fin n, {ω : Ω n | Smp.A n ω w v = Smp.A n ω v w} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Matrix.IsSymm]
    exact ⟨fun h v w ↦ congrFun (congrFun h v) w, fun h ↦ Matrix.ext h⟩
  rw [hEq]
  refine MeasurableSet.iInter fun v ↦ MeasurableSet.iInter fun w ↦ ?_
  exact measurableSet_eq_fun (Measurable.eval_matrix (Smp.h_meas_A n))
    (Measurable.eval_matrix (Smp.h_meas_A n))

/-- For any positive tolerances `(δ_op, δ_col, η)`, there exists a fixed finite spectral embedding
`f : Fin r ↪ Fin k × M.kernelEigenIdx` covering all limiting eigenvalues in `B` and measurable
high-probability events `G n` (probability `≥ 1 - η` eventually) on which `Smp.A n ω` is symmetric,
the sampled Gram matrix is close to `1`, `symmOrthogonalize` is `δ_col`-close in Frobenius norm to
`D.evalMat f`, and `(n ρ_n)⁻¹ A` is `δ_op`-close in `ℓ²` operator norm to `Q_n diag(λ) Q_nᵀ`. -/
theorem eventually_prob_spectral_approx {ρ : ℕ → ℝ} {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1}
    (h_sparsity : IsSuperLogSparsity ρ) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (Smp : BlockLatentSpaceSample M ρ hρ Ω) {B : Set ℝ} (h0 : (0 : ℝ) ∉ closure B)
    {δ_op δ_col η : ℝ} (hδ_op : 0 < δ_op) (hδ_col : 0 < δ_col) (hη : 0 < η) :
    ∃ (r : ℕ) (f : Fin r ↪ Fin k × M.kernelEigenIdx) (G : ∀ n : ℕ, Set (Ω n)),
      (∀ p : Fin k × M.kernelEigenIdx, D.eigPair p ∈ B → p ∈ Set.range f) ∧
      (∀ j : Fin r, M.kernelEigenvalues (f j).2 ≠ 0) ∧
      (∀ n : ℕ, MeasurableSet (G n)) ∧
      (∀ᶠ n : ℕ in atTop, 1 - η ≤ (Smp.prob n).real (G n)) ∧
      (∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 0 < ρ n ∧ r ≤ n ∧
        ∀ ω ∈ G n,
          (Smp.A n ω).IsSymm ∧
          frobeniusNorm (D.evalGramMat f n (Smp.Z n ω) - 1) ≤ 1 / 2 ∧
          frobeniusNorm (D.evalGramMat f n (Smp.Z n ω) - 1) < δ_col ∧
          frobeniusNorm (symmOrthogonalize (D.evalMat f n (Smp.Z n ω)) -
            D.evalMat f n (Smp.Z n ω)) < δ_col ∧
          ‖((n : ℝ) * ρ n)⁻¹ • Smp.A n ω -
            finiteRankKernelMat (symmOrthogonalize (D.evalMat f n (Smp.Z n ω)))
              (fun j : Fin r ↦ D.eigPair (f j))‖ < δ_op) := by
  have hε_tail : 0 < (η / 3) * (δ_op / 4) ^ 2 / 2 := by positivity
  obtain ⟨S, hS_sub, hS_ker, hS_tail⟩ := D.exists_truncFinset h0 hε_tail
  let r : ℕ := S.card
  let f : Fin r ↪ Fin k × M.kernelEigenIdx :=
    S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hf_map : Finset.univ.map f = S := by
    ext p
    simp only [Finset.mem_map, Finset.mem_univ, true_and, f, Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply, Function.Embedding.coe_subtype]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (S.equivFin.symm j).2,
      fun hp ↦ ⟨S.equivFin ⟨p, hp⟩, by simp⟩⟩
  have hf_range : ∀ p, D.eigPair p ∈ B → p ∈ Set.range f := fun p hpB ↦ by
    have hpS : p ∈ Finset.univ.map f := hf_map.symm ▸ hS_sub p hpB
    simpa only [Finset.mem_map, Finset.mem_univ, true_and, Set.mem_range] using hpS
  have hf_ker : ∀ j : Fin r, M.kernelEigenvalues (f j).2 ≠ 0 := fun j ↦
    hS_ker (f j) (S.equivFin.symm j).2
  obtain ⟨C, _, hC⟩ := D.abs_truncErr_le_bound (Finset.univ.map f)
  let lam : Fin r → ℝ := fun j ↦ D.eigPair (f j)
  let δ_gram : ℝ :=
    min (1 / 2)
      (min δ_col
        (min (δ_col / (Real.sqrt 2 * Real.sqrt (r : ℝ) + 1))
          (δ_op / (4 * ((Real.sqrt 2 + 2) * ‖lam‖ + 1)))))
  have hδ_gram : 0 < δ_gram := by positivity
  let E₁ : ∀ n : ℕ, Set (Ω n) := fun n ↦ {ω : Ω n | (Smp.A n ω).IsSymm}
  let E₂ : ∀ n : ℕ, Set (Ω n) := fun n ↦
    {ω : Ω n | ‖Smp.A n ω - condExpAdj M (ρ n) (Smp.Z n ω)‖ / ((n : ℝ) * ρ n) < δ_op / 4}
  let E₃ : ∀ n : ℕ, Set (Ω n) := fun n ↦
    {ω : Ω n | ‖sampleKernelMat M n (Smp.Z n ω) -
        finiteRankKernelMat (D.evalMat f n (Smp.Z n ω)) lam‖ < δ_op / 4}
  let E₄ : ∀ n : ℕ, Set (Ω n) := fun n ↦
    {ω : Ω n | frobeniusNorm (D.evalGramMat f n (Smp.Z n ω) - 1) < δ_gram}
  let G : ∀ n : ℕ, Set (Ω n) := fun n ↦ E₁ n ∩ E₂ n ∩ E₃ n ∩ E₄ n
  have hE₁_meas : ∀ n, MeasurableSet (E₁ n) := fun n ↦ measurableSet_isSymm Smp n
  have hE₂_meas : ∀ n, MeasurableSet (E₂ n) := fun n ↦
    ((measurable_norm_sub_condExpAdj Smp n).div_const _) measurableSet_Iio
  have hE₃_meas : ∀ n, MeasurableSet (E₃ n) := fun n ↦
    ((measurable_l2OpNorm_matrix n).comp
      (((measurable_sampleKernelMat M n).comp (Smp.measurable_Z n)).sub
        ((D.measurable_finiteRankKernelMat_evalMat f n).comp
          (Smp.measurable_Z n)))) measurableSet_Iio
  have hE₄_meas : ∀ n, MeasurableSet (E₄ n) := fun n ↦
    ((D.measurable_frobeniusNorm_evalGramMat_sub_one f n).comp
      (Smp.measurable_Z n)) measurableSet_Iio
  have hG_meas : ∀ n, MeasurableSet (G n) := fun n ↦
    (((hE₁_meas n).inter (hE₂_meas n)).inter (hE₃_meas n)).inter (hE₄_meas n)
  have hE₁_compl : ∀ n, (Smp.prob n).real (E₁ n)ᶜ = 0 := fun n ↦ by
    have hnull : (Smp.prob n) (E₁ n)ᶜ = 0 := ae_iff.mp (Smp.ae_isSymm_A n)
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
  have hE₂_tend : Tendsto (fun n ↦ (Smp.prob n).real (E₂ n)ᶜ) atTop (nhds 0) := by
    have hbern := (tendstoInProb_iff.mp (lem_matrixBernstein h_sparsity Smp))
      (δ_op / 4) (by positivity)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbern
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
      (Filter.Eventually.of_forall fun n ↦ by
        have := Smp.instProb n
        refine measureReal_mono fun ω hω ↦ ?_
        simp only [E₂, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, sub_zero] at hω ⊢
        rwa [abs_of_nonneg (div_nonneg (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg n) (hρ n).1))])
  have hE₃_ev : ∀ᶠ n : ℕ in atTop, (Smp.prob n).real (E₃ n)ᶜ ≤ η / 3 := by
    have hC_lim : Tendsto (fun n : ℕ ↦ C ^ 2 / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hC_ev := hC_lim.eventually (gt_mem_nhds (by positivity :
      (0 : ℝ) < (η / 3) * (δ_op / 4) ^ 2 / 2))
    filter_upwards [eventually_ge_atTop 1, hC_ev] with n hn hCn
    have := Smp.instProb n
    have hmark := D.prob_norm_sampleKernelMat_sub_finiteRank_le Smp hf_ker hC hn
      (by positivity : 0 < δ_op / 4)
    have hsub : (E₃ n)ᶜ ⊆ {ω : Ω n | δ_op / 4 ≤ ‖sampleKernelMat M n (Smp.Z n ω) -
        finiteRankKernelMat (D.evalMat f n (Smp.Z n ω)) lam‖} := fun ω hω ↦ by
      simpa [E₃] using hω
    calc (Smp.prob n).real (E₃ n)ᶜ
        ≤ (Smp.prob n).real {ω : Ω n | δ_op / 4 ≤ ‖sampleKernelMat M n (Smp.Z n ω) -
            finiteRankKernelMat (D.evalMat f n (Smp.Z n ω)) lam‖} := measureReal_mono hsub
      _ ≤ (((∑' p : Fin k × M.kernelEigenIdx, (D.eigPair p) ^ 2) -
            ∑ p ∈ Finset.univ.map f, (D.eigPair p) ^ 2) + C ^ 2 / (n : ℝ)) / (δ_op / 4) ^ 2 :=
          hmark
      _ ≤ ((η / 3) * (δ_op / 4) ^ 2 / 2 + (η / 3) * (δ_op / 4) ^ 2 / 2) / (δ_op / 4) ^ 2 := by
          rw [hf_map]; gcongr
      _ = η / 3 := by
          have hpos : (δ_op / 4) ^ 2 ≠ 0 := by positivity
          field_simp [hpos]; ring
  have hE₄_tend : Tendsto (fun n ↦ (Smp.prob n).real (E₄ n)ᶜ) atTop (nhds 0) := by
    have hwlln := (tendstoInProb_iff.mp (D.tendstoInProb_frobeniusNorm_evalGramMat Smp f hf_ker))
      δ_gram hδ_gram
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hwlln
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
      (Filter.Eventually.of_forall fun n ↦ by
        have := Smp.instProb n
        refine measureReal_mono fun ω hω ↦ ?_
        simp only [E₄, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, sub_zero] at hω ⊢
        rwa [abs_of_nonneg (frobeniusNorm_nonneg _)])
  have hE₂_ev : ∀ᶠ n : ℕ in atTop, (Smp.prob n).real (E₂ n)ᶜ ≤ η / 3 :=
    hE₂_tend.eventually (ge_mem_nhds (by positivity))
  have hE₄_ev : ∀ᶠ n : ℕ in atTop, (Smp.prob n).real (E₄ n)ᶜ ≤ η / 3 :=
    hE₄_tend.eventually (ge_mem_nhds (by positivity))
  have hG_prob : ∀ᶠ n : ℕ in atTop, 1 - η ≤ (Smp.prob n).real (G n) := by
    filter_upwards [hE₂_ev, hE₃_ev, hE₄_ev] with n h2 h3 h4
    have : IsProbabilityMeasure (Smp.prob n) := Smp.instProb n
    have hcompl : (Smp.prob n).real (G n)ᶜ ≤ η := by
      have hset : (G n)ᶜ = (E₁ n)ᶜ ∪ (E₂ n)ᶜ ∪ (E₃ n)ᶜ ∪ (E₄ n)ᶜ := by
        ext ω; simp [G, or_assoc]
      have hu1 := measureReal_union_le (μ := Smp.prob n) ((E₁ n)ᶜ ∪ (E₂ n)ᶜ ∪ (E₃ n)ᶜ) (E₄ n)ᶜ
      have hu2 := measureReal_union_le (μ := Smp.prob n) ((E₁ n)ᶜ ∪ (E₂ n)ᶜ) (E₃ n)ᶜ
      have hu3 := measureReal_union_le (μ := Smp.prob n) (E₁ n)ᶜ (E₂ n)ᶜ
      rw [hset]
      linarith [hE₁_compl n]
    rw [probReal_compl_eq_one_sub (hG_meas n)] at hcompl
    linarith
  have hn_inv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (nhds 0) := by
    simpa only [one_div] using
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
  have hn_inv_ev := hn_inv.eventually (gt_mem_nhds (by positivity : 0 < δ_op / 4))
  have hgood_ev : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 0 < ρ n ∧ r ≤ n ∧
      ∀ ω ∈ G n,
        (Smp.A n ω).IsSymm ∧
        frobeniusNorm (D.evalGramMat f n (Smp.Z n ω) - 1) ≤ 1 / 2 ∧
        frobeniusNorm (D.evalGramMat f n (Smp.Z n ω) - 1) < δ_col ∧
        frobeniusNorm (symmOrthogonalize (D.evalMat f n (Smp.Z n ω)) -
          D.evalMat f n (Smp.Z n ω)) < δ_col ∧
        ‖((n : ℝ) * ρ n)⁻¹ • Smp.A n ω -
          finiteRankKernelMat (symmOrthogonalize (D.evalMat f n (Smp.Z n ω))) lam‖ < δ_op := by
    filter_upwards [eventually_ge_atTop (max 1 r), h_sparsity.eventually_pos, hn_inv_ev]
      with n hn_card hρn hn_inv_lt
    have hn1 : 1 ≤ n := le_trans (le_max_left 1 r) hn_card
    refine ⟨hn1, hρn, le_trans (le_max_right 1 r) hn_card, fun ω hω ↦ ?_⟩
    rcases hω with ⟨⟨⟨hω1, hω2⟩, hω3⟩, hω4⟩
    simp only [E₁, E₂, E₃, E₄, Set.mem_ofPred_eq] at hω1 hω2 hω3 hω4
    have hfrob_half : frobeniusNorm (D.evalGramMat f n (Smp.Z n ω) - 1) ≤ 1 / 2 :=
      hω4.le.trans (min_le_left _ _)
    have hfrob_col : frobeniusNorm (D.evalGramMat f n (Smp.Z n ω) - 1) < δ_col :=
      lt_of_lt_of_le hω4 ((min_le_right _ _).trans (min_le_left _ _))
    have hop_gram : ‖gramMatrix (D.evalMat f n (Smp.Z n ω)) - 1‖ ≤
        frobeniusNorm (D.evalGramMat f n (Smp.Z n ω) - 1) :=
      l2_opNorm_le_frobeniusNorm _
    have hop_half : ‖gramMatrix (D.evalMat f n (Smp.Z n ω)) - 1‖ ≤ 1 / 2 :=
      hop_gram.trans hfrob_half
    have horth_col : frobeniusNorm (symmOrthogonalize (D.evalMat f n (Smp.Z n ω)) -
        D.evalMat f n (Smp.Z n ω)) < δ_col := by
      have h1 : Real.sqrt 2 * Real.sqrt (r : ℝ) *
          ‖gramMatrix (D.evalMat f n (Smp.Z n ω)) - 1‖ ≤
          Real.sqrt 2 * Real.sqrt (r : ℝ) * δ_gram :=
        mul_le_mul_of_nonneg_left (hop_gram.trans hω4.le) (by positivity)
      have h2 : Real.sqrt 2 * Real.sqrt (r : ℝ) * δ_gram <
          (Real.sqrt 2 * Real.sqrt (r : ℝ) + 1) * δ_gram :=
        mul_lt_mul_of_pos_right (by linarith) hδ_gram
      have h3 : (Real.sqrt 2 * Real.sqrt (r : ℝ) + 1) * δ_gram ≤ δ_col := by
        have hle : δ_gram ≤ δ_col / (Real.sqrt 2 * Real.sqrt (r : ℝ) + 1) :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
        exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq
          (mul_div_cancel₀ _ (by positivity))
      exact ((frobeniusNorm_symmOrthogonalize_sub_le hop_half).trans_eq
        (by simp)).trans_lt (lt_of_le_of_lt h1 (h2.trans_le h3))
    have hterm1 : ‖((n : ℝ) * ρ n)⁻¹ • Smp.A n ω -
        ((n : ℝ) * ρ n)⁻¹ • condExpAdj M (ρ n) (Smp.Z n ω)‖ < δ_op / 4 := by
      have hnr_pos : 0 < (n : ℝ) * ρ n := mul_pos (by exact_mod_cast hn1) hρn
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnr_pos.le), inv_mul_eq_div]
      exact hω2
    have hterm2 : ‖((n : ℝ) * ρ n)⁻¹ • condExpAdj M (ρ n) (Smp.Z n ω) -
        sampleKernelMat M n (Smp.Z n ω)‖ < δ_op / 4 :=
      (l2_opNorm_inv_smul_condExpAdj_sub_sampleKernelMat_le M hn1 hρn (Smp.Z n ω)).trans_lt
        hn_inv_lt
    have hterm4 : ‖finiteRankKernelMat (D.evalMat f n (Smp.Z n ω)) lam -
        finiteRankKernelMat (symmOrthogonalize (D.evalMat f n (Smp.Z n ω))) lam‖ <
        δ_op / 4 := by
      rw [norm_sub_rev, finiteRankKernelMat_def, finiteRankKernelMat_def]
      have h1 : (Real.sqrt 2 + 2) * ‖lam‖ *
          ‖gramMatrix (D.evalMat f n (Smp.Z n ω)) - 1‖ ≤
          (Real.sqrt 2 + 2) * ‖lam‖ * δ_gram :=
        mul_le_mul_of_nonneg_left (hop_gram.trans hω4.le) (by positivity)
      have h2 : (Real.sqrt 2 + 2) * ‖lam‖ * δ_gram <
          ((Real.sqrt 2 + 2) * ‖lam‖ + 1) * δ_gram :=
        mul_lt_mul_of_pos_right (by linarith) hδ_gram
      have h3 : ((Real.sqrt 2 + 2) * ‖lam‖ + 1) * δ_gram ≤ δ_op / 4 := by
        have hle : δ_gram ≤ δ_op / (4 * ((Real.sqrt 2 + 2) * ‖lam‖ + 1)) :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq ?_
        field_simp [show ((Real.sqrt 2 + 2) * ‖lam‖ + 1) ≠ 0 by positivity]
      exact (l2_opNorm_symmOrthogonalize_sandwich_sub_le hop_half lam).trans_lt
        (lt_of_le_of_lt h1 (h2.trans_le h3))
    have h12 : ‖((n : ℝ) * ρ n)⁻¹ • Smp.A n ω - sampleKernelMat M n (Smp.Z n ω)‖ <
        δ_op / 4 + δ_op / 4 := by
      have htri := norm_add_le
        (((n : ℝ) * ρ n)⁻¹ • Smp.A n ω - ((n : ℝ) * ρ n)⁻¹ • condExpAdj M (ρ n) (Smp.Z n ω))
        (((n : ℝ) * ρ n)⁻¹ • condExpAdj M (ρ n) (Smp.Z n ω) - sampleKernelMat M n (Smp.Z n ω))
      rw [sub_add_sub_cancel] at htri; linarith
    have h34 : ‖sampleKernelMat M n (Smp.Z n ω) -
        finiteRankKernelMat (symmOrthogonalize (D.evalMat f n (Smp.Z n ω))) lam‖ <
        δ_op / 4 + δ_op / 4 := by
      have htri := norm_add_le
        (sampleKernelMat M n (Smp.Z n ω) - finiteRankKernelMat (D.evalMat f n (Smp.Z n ω)) lam)
        (finiteRankKernelMat (D.evalMat f n (Smp.Z n ω)) lam -
          finiteRankKernelMat (symmOrthogonalize (D.evalMat f n (Smp.Z n ω))) lam)
      rw [sub_add_sub_cancel] at htri
      have h3 : ‖sampleKernelMat M n (Smp.Z n ω) -
          finiteRankKernelMat (D.evalMat f n (Smp.Z n ω)) lam‖ < δ_op / 4 := hω3
      linarith
    have htot : ‖((n : ℝ) * ρ n)⁻¹ • Smp.A n ω -
        finiteRankKernelMat (symmOrthogonalize (D.evalMat f n (Smp.Z n ω))) lam‖ < δ_op := by
      have htri := norm_add_le
        (((n : ℝ) * ρ n)⁻¹ • Smp.A n ω - sampleKernelMat M n (Smp.Z n ω))
        (sampleKernelMat M n (Smp.Z n ω) -
          finiteRankKernelMat (symmOrthogonalize (D.evalMat f n (Smp.Z n ω))) lam)
      rw [sub_add_sub_cancel] at htri; linarith
    exact ⟨hω1, hfrob_half, hfrob_col, horth_col, htot⟩
  exact ⟨r, f, G, hf_range, hf_ker, hG_meas, hG_prob, hgood_ev⟩

end SpectralEvent

end BlockEigenData

end Papers.arxiv_2608_11321
