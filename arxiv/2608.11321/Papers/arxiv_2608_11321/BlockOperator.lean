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

public import Papers.arxiv_2608_11321.KernelOperator
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weighted Block Matrix `P̃` and Tensor Spectral Decomposition of `𝔸̃`

Symmetrized block matrix `D^{1/2} P D^{1/2}`, `Q`-orthonormal right eigenvectors `ϱ_j` of `P̃`,
uniform compact-ray separation under `HasNonProportionalRows`, and the tensor Hilbert eigenbasis
of `MultiClusterModel.blockKernelOp` (`𝔸̃ = P̃ ⊗ 𝕂`) for Avrachenkov, Sibemberg, and Van Werde,
*Spectral graph clustering with inhomogeneous latent geometry* (`arXiv:2608.11321v1`),
Sections 3 and Appendix A.2.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2608_11321

namespace MultiClusterModel

variable {d k : ℕ} (M : MultiClusterModel d k)

/-- Symmetrized block matrix `S = D^{1/2} P D^{1/2}` with `D = diag(q)`. -/
noncomputable def symmBlockMatrix : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.diagonal (fun i ↦ √(M.q i)) * M.P * Matrix.diagonal (fun i ↦ √(M.q i))

@[simp]
lemma symmBlockMatrix_apply (i j : Fin k) :
    M.symmBlockMatrix i j = √(M.q i) * M.P i j * √(M.q j) := by
  simp [symmBlockMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul]

lemma symmBlockMatrix_isSymm : M.symmBlockMatrix.IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, symmBlockMatrix_apply]
  have hP : M.P j i = M.P i j := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun M.hP_symm i) j
  rw [hP]; ring

lemma symmBlockMatrix_isHermitian : M.symmBlockMatrix.IsHermitian :=
  M.symmBlockMatrix_isSymm

/-- Real eigenvalues `τ_1, ..., τ_k` of `M.tildeP` (equivalently of `M.symmBlockMatrix`). -/
noncomputable def blockEigenvalues : Fin k → ℝ :=
  M.symmBlockMatrix_isHermitian.eigenvalues

lemma blockEigenvalues_apply (j : Fin k) :
    M.blockEigenvalues j = M.symmBlockMatrix_isHermitian.eigenvalues j := by rfl

/-- `Q`-orthonormal right eigenvectors `ϱ_1, ..., ϱ_k` of `M.tildeP`. -/
noncomputable def blockRightEigenvec (j s : Fin k) : ℝ :=
  (√(M.q s))⁻¹ * M.symmBlockMatrix_isHermitian.eigenvectorBasis j s

lemma tildeP_mulVec_blockRightEigenvec (j : Fin k) :
    M.tildeP *ᵥ M.blockRightEigenvec j = M.blockEigenvalues j • M.blockRightEigenvec j := by
  ext s
  have heig := congrFun (M.symmBlockMatrix_isHermitian.mulVec_eigenvectorBasis j) s
  simp only [Matrix.mulVec, dotProduct, tildeP_apply, blockRightEigenvec, Pi.smul_apply,
    smul_eq_mul, symmBlockMatrix_apply] at heig ⊢
  have hqs : 0 < √(M.q s) := Real.sqrt_pos.mpr (M.hq_pos s)
  have hsum : ∑ t : Fin k, M.P s t * M.q t * ((√(M.q t))⁻¹ *
      M.symmBlockMatrix_isHermitian.eigenvectorBasis j t) =
      (√(M.q s))⁻¹ * ∑ t : Fin k, √(M.q s) * M.P s t * √(M.q t) *
        M.symmBlockMatrix_isHermitian.eigenvectorBasis j t := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hqt : 0 < √(M.q t) := Real.sqrt_pos.mpr (M.hq_pos t)
    have hqdiv : M.q t * (√(M.q t))⁻¹ = √(M.q t) := by
      field_simp [hqt.ne']; exact (Real.sq_sqrt (M.q_nonneg t)).symm
    calc M.P s t * M.q t * ((√(M.q t))⁻¹ *
            M.symmBlockMatrix_isHermitian.eigenvectorBasis j t)
        = M.P s t * (M.q t * (√(M.q t))⁻¹) *
            M.symmBlockMatrix_isHermitian.eigenvectorBasis j t := by ring
      _ = M.P s t * √(M.q t) * M.symmBlockMatrix_isHermitian.eigenvectorBasis j t := by rw [hqdiv]
      _ = (√(M.q s))⁻¹ * (√(M.q s) * M.P s t * √(M.q t) *
            M.symmBlockMatrix_isHermitian.eigenvectorBasis j t) := by field_simp [hqs.ne']
  rw [hsum, heig]
  change (√(M.q s))⁻¹ * (M.blockEigenvalues j *
    M.symmBlockMatrix_isHermitian.eigenvectorBasis j s) = _
  ring

lemma blockRightEigenvec_orthonormal (i j : Fin k) :
    ∑ s : Fin k, M.q s * M.blockRightEigenvec i s * M.blockRightEigenvec j s =
      if i = j then 1 else 0 := by
  have horth : ⟪M.symmBlockMatrix_isHermitian.eigenvectorBasis i,
      M.symmBlockMatrix_isHermitian.eigenvectorBasis j⟫_ℝ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp M.symmBlockMatrix_isHermitian.eigenvectorBasis.orthonormal i j
  rw [PiLp.inner_apply] at horth
  rw [← horth]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [blockRightEigenvec, RCLike.inner_apply, conj_trivial]
  have hqs : 0 < √(M.q s) := Real.sqrt_pos.mpr (M.hq_pos s)
  have hsq : M.q s * ((√(M.q s))⁻¹ * (√(M.q s))⁻¹) = 1 := by
    field_simp [hqs.ne']; exact (Real.sq_sqrt (M.q_nonneg s)).symm
  linear_combination
    M.symmBlockMatrix_isHermitian.eigenvectorBasis i s *
      M.symmBlockMatrix_isHermitian.eigenvectorBasis j s * hsq

lemma P_eq_sum_blockEigenvalues (s t : Fin k) :
    M.P s t = ∑ j : Fin k, M.blockEigenvalues j * M.blockRightEigenvec j s *
      M.blockRightEigenvec j t := by
  have hspec := congrFun (congrFun M.symmBlockMatrix_isHermitian.spectral_theorem s) t
  simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, star_trivial, Matrix.diagonal_apply, Function.comp_apply,
    RCLike.ofReal_real_eq_id, id_eq, Matrix.IsHermitian.eigenvectorUnitary_apply,
    symmBlockMatrix_apply] at hspec
  have hspec' : √(M.q s) * M.P s t * √(M.q t) =
      ∑ j : Fin k, M.blockEigenvalues j * M.symmBlockMatrix_isHermitian.eigenvectorBasis j s *
        M.symmBlockMatrix_isHermitian.eigenvectorBasis j t := by
    rw [hspec]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, blockEigenvalues]; ring
    · intro r _ hrj; simp [hrj]
    · intro h; exact (h (Finset.mem_univ j)).elim
  have hqs : 0 < √(M.q s) := Real.sqrt_pos.mpr (M.hq_pos s)
  have hqt : 0 < √(M.q t) := Real.sqrt_pos.mpr (M.hq_pos t)
  have hdiv : M.P s t = (√(M.q s))⁻¹ * (√(M.q t))⁻¹ * (√(M.q s) * M.P s t * √(M.q t)) := by
    field_simp [hqs.ne', hqt.ne']
  rw [hdiv, hspec', Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [blockRightEigenvec]; ring

/-- Sharp ray-separation lemma under non-proportional rows of `M.P`. -/
theorem exists_nonzero_blockEigenvalue_ray_sep
    (hP : ∀ s t : Fin k, s ≠ t → ∀ c : ℝ, 0 < c → M.P s ≠ c • M.P t)
    {s t : Fin k} (hst : s ≠ t) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ j : Fin k, M.blockEigenvalues j ≠ 0 ∧
      α * M.blockRightEigenvec j s ≠ β * M.blockRightEigenvec j t := by
  by_contra hall; push Not at hall
  have hrow : M.P s = (β / α) • M.P t := by
    ext r; simp only [Pi.smul_apply, smul_eq_mul]
    have hmul : α * M.P s r = β * M.P t r := by
      rw [M.P_eq_sum_blockEigenvalues s r, M.P_eq_sum_blockEigenvalues t r,
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hτ : M.blockEigenvalues j = 0
      · simp [hτ]
      · have heq := hall j hτ
        linear_combination M.blockEigenvalues j * M.blockRightEigenvec j r * heq
    field_simp [hα.ne']; linarith
  exact hP s t hst (β / α) (div_pos hβ hα) hrow

/-- Uniform compact-ray separation over `[c, C]` under non-proportional rows of `M.P`. -/
theorem exists_compact_ray_sep
    (hP : ∀ s t : Fin k, s ≠ t → ∀ c : ℝ, 0 < c → M.P s ≠ c • M.P t)
    {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C) :
    ∃ η : ℝ, 0 < η ∧ ∀ s t : Fin k, s ≠ t →
      ∀ α ∈ Set.Icc c C, ∀ β ∈ Set.Icc c C,
        η ≤ √(∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ M.blockEigenvalues j ≠ 0),
          (α * M.blockRightEigenvec j s - β * M.blockRightEigenvec j t) ^ 2) := by
  classical
  let J := Finset.univ.filter (fun j : Fin k ↦ M.blockEigenvalues j ≠ 0)
  have hpair : ∀ p : {p : Fin k × Fin k // p.1 ≠ p.2},
      ∃ η : ℝ, 0 < η ∧ ∀ α ∈ Set.Icc c C, ∀ β ∈ Set.Icc c C,
        η ≤ √(∑ j ∈ J, (α * M.blockRightEigenvec j p.1.1 -
          β * M.blockRightEigenvec j p.1.2) ^ 2) := by
    intro ⟨⟨s, t⟩, hst⟩
    let f : ℝ × ℝ → ℝ := fun q ↦
      √(∑ j ∈ J, (q.1 * M.blockRightEigenvec j s - q.2 * M.blockRightEigenvec j t) ^ 2)
    have hf_cont : Continuous f := by fun_prop
    obtain ⟨⟨α₀, β₀⟩, ⟨hα₀, hβ₀⟩, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
      ⟨(c, c), ⟨le_rfl, hcC⟩, ⟨le_rfl, hcC⟩⟩ hf_cont.continuousOn
    obtain ⟨j₀, hj₀τ, hj₀sep⟩ := M.exists_nonzero_blockEigenvalue_ray_sep hP hst
      (lt_of_lt_of_le hc hα₀.1) (lt_of_lt_of_le hc hβ₀.1)
    have hsum_pos : 0 < ∑ j ∈ J, (α₀ * M.blockRightEigenvec j s -
        β₀ * M.blockRightEigenvec j t) ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr hj₀sep))
        (Finset.single_le_sum
          (f := fun j : Fin k ↦ (α₀ * M.blockRightEigenvec j s -
            β₀ * M.blockRightEigenvec j t) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀τ⟩))
    exact ⟨f (α₀, β₀), Real.sqrt_pos.mpr hsum_pos, fun α hα β hβ ↦
      show f (α₀, β₀) ≤ f (α, β) from hmin ⟨hα, hβ⟩⟩
  choose η hη_pos hη_le using hpair
  have hk := M.hk
  obtain ⟨p₀, -, hp₀⟩ := Finset.exists_min_image Finset.univ η
    ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩, Finset.mem_univ _⟩
  exact ⟨η p₀, hη_pos p₀, fun s t hst α hα β hβ ↦
    (hp₀ ⟨(s, t), hst⟩ (Finset.mem_univ _)).trans (hη_le ⟨(s, t), hst⟩ α hα β hβ)⟩

lemma isCompact_blockKernelOp : IsCompactOperator M.blockKernelOp := by
  have : IsProbabilityMeasure M.latentClusterMeasure := M.isProbabilityMeasure_latentClusterMeasure
  rw [M.blockKernelOp_def]
  exact isCompactOperator_hilbertSchmidtIntegralCLM M.blockKernelLp

lemma isSelfAdjoint_blockKernelOp : IsSelfAdjoint M.blockKernelOp := by
  have : IsProbabilityMeasure M.latentClusterMeasure := M.isProbabilityMeasure_latentClusterMeasure
  rw [M.blockKernelOp_def]
  refine isSelfAdjoint_hilbertSchmidtIntegralCLM_of_adjointKernelL2_eq ?_
  rw [adjointKernelL2_eq_iff]
  have hswap : (fun q : (M.X × Fin k) × (M.X × Fin k) ↦ M.blockKernelLp q.swap) =ᵐ[
      M.latentClusterMeasure.prod M.latentClusterMeasure]
      fun q ↦ Function.uncurry M.blockKernel q.swap :=
    (Measure.measurePreserving_swap (μ := M.latentClusterMeasure)
      (ν := M.latentClusterMeasure)).quasiMeasurePreserving.ae_eq_comp M.coeFn_blockKernelLp
  filter_upwards [hswap, M.coeFn_blockKernelLp] with q h1 h2
  have h1' : M.blockKernelLp q.swap = M.blockKernel q.2 q.1 := h1
  simp only [starRingEnd_apply, star_trivial, h1', h2, Function.uncurry]
  exact M.blockKernel_symm q.2 q.1

lemma isSymmetric_blockKernelOp :
    (M.blockKernelOp : Lp ℝ 2 M.latentClusterMeasure →ₗ[ℝ]
      Lp ℝ 2 M.latentClusterMeasure).IsSymmetric :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp M.isSelfAdjoint_blockKernelOp

private lemma integral_latentClusterMeasure (f : M.X × Fin k → ℝ) :
    ∫ p, f p ∂M.latentClusterMeasure = ∫ p, f p ∂(M.μ.prod M.clusterMeasure) := by
  rw [M.latentClusterMeasure_def]

private lemma ae_latentClusterMeasure_of_fst {p : M.X → Prop} (hp : ∀ᵐ x ∂M.μ, p x) :
    ∀ᵐ z : M.X × Fin k ∂M.latentClusterMeasure, p z.1 := by
  have : IsProbabilityMeasure M.μ := M.hμ_prob
  have : IsProbabilityMeasure M.clusterMeasure := M.isProbabilityMeasure_clusterMeasure
  rw [M.latentClusterMeasure_def]
  exact Measure.quasiMeasurePreserving_fst.ae hp

private lemma memLp_tensor (v : Fin k → ℝ) (f : Lp ℝ 2 M.μ) :
    MemLp (fun p : M.X × Fin k ↦ v p.2 * f p.1) 2 M.latentClusterMeasure := by
  have : IsProbabilityMeasure M.μ := M.hμ_prob
  have : IsProbabilityMeasure M.clusterMeasure := M.isProbabilityMeasure_clusterMeasure
  rw [M.latentClusterMeasure_def]
  have hm : AEStronglyMeasurable (fun p : M.X × Fin k ↦ v p.2 * f p.1)
      (M.μ.prod M.clusterMeasure) :=
    (((measurable_of_finite v).comp measurable_snd).aestronglyMeasurable).mul
      ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) ENNReal.ofNat_ne_top hm]
  simp only [ENNReal.toReal_ofNat]
  rw [lintegral_prod _ ((hm.eNorm).pow_const 2)]
  let C : ℝ≥0∞ := ∑ s : Fin k, ‖v s‖ₑ ^ (2 : ℝ)
  have hCtop : C ≠ ⊤ := ENNReal.sum_ne_top.mpr fun s _ ↦ by simp
  have hf_lt : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂M.μ < ⊤ := by
    simpa only [ENNReal.toReal_ofNat] using
      (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable f)).mp (Lp.memLp f).eLpNorm_lt_top
  calc ∫⁻ x, ∫⁻ s, ‖v s * f x‖ₑ ^ (2 : ℝ) ∂M.clusterMeasure ∂M.μ
      ≤ ∫⁻ x, ∫⁻ _ : Fin k, C * ‖f x‖ₑ ^ (2 : ℝ) ∂M.clusterMeasure ∂M.μ :=
        lintegral_mono fun x ↦ lintegral_mono fun s ↦ by
          rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
          exact mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (f := fun t : Fin k ↦ ‖v t‖ₑ ^ (2 : ℝ))
              (fun _ _ ↦ by positivity) (Finset.mem_univ s)) (by positivity)
    _ = C * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂M.μ := by simp [lintegral_const_mul' C _ hCtop]
    _ < ⊤ := ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hCtop) hf_lt

/-- Tensor product `(x, s) ↦ v s * f x` in `L²(X × Fin k, μ ⊗ Q)`. -/
noncomputable def tensorLp (v : Fin k → ℝ) (f : Lp ℝ 2 M.μ) : Lp ℝ 2 M.latentClusterMeasure :=
  (M.memLp_tensor v f).toLp (fun p ↦ v p.2 * f p.1)

lemma coeFn_tensorLp (v : Fin k → ℝ) (f : Lp ℝ 2 M.μ) :
    (M.tensorLp v f : M.X × Fin k → ℝ) =ᵐ[M.latentClusterMeasure] fun p ↦ v p.2 * f p.1 :=
  (M.memLp_tensor v f).coeFn_toLp

lemma inner_tensorLp (v₁ v₂ : Fin k → ℝ) (f₁ f₂ : Lp ℝ 2 M.μ) :
    ⟪M.tensorLp v₁ f₁, M.tensorLp v₂ f₂⟫_ℝ =
      (∑ s : Fin k, M.q s * v₁ s * v₂ s) * ⟪f₁, f₂⟫_ℝ := by
  have : IsProbabilityMeasure M.μ := M.hμ_prob
  have : IsProbabilityMeasure M.clusterMeasure := M.isProbabilityMeasure_clusterMeasure
  rw [L2.inner_def, L2.inner_def]
  have h1 : ∫ p, ⟪(M.tensorLp v₁ f₁ : M.X × Fin k → ℝ) p,
      (M.tensorLp v₂ f₂ : M.X × Fin k → ℝ) p⟫_ℝ ∂M.latentClusterMeasure =
      ∫ p, (v₁ p.2 * v₂ p.2) * (f₁ p.1 * f₂ p.1) ∂(M.μ.prod M.clusterMeasure) := by
    rw [← M.integral_latentClusterMeasure]
    refine integral_congr_ae ?_
    filter_upwards [M.coeFn_tensorLp v₁ f₁, M.coeFn_tensorLp v₂ f₂] with p h1 h2
    simp only [h1, h2, RCLike.inner_apply, conj_trivial]; ring
  rw [h1, integral_prod]
  · have hinner : ∀ x : M.X, ∫ s : Fin k, (v₁ s * v₂ s) * (f₁ x * f₂ x) ∂M.clusterMeasure =
        (∑ s : Fin k, M.q s * v₁ s * v₂ s) * (f₁ x * f₂ x) := fun x ↦ by
      rw [M.integral_clusterMeasure, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [smul_eq_mul]; ring
    simp_rw [hinner, integral_const_mul]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      simp [RCLike.inner_apply, mul_comm])
  · have hprod : Integrable (fun p : M.X × Fin k ↦
        (M.tensorLp v₁ f₁ : M.X × Fin k → ℝ) p * (M.tensorLp v₂ f₂ : M.X × Fin k → ℝ) p)
        M.latentClusterMeasure :=
      (Lp.memLp (M.tensorLp v₁ f₁)).integrable_mul (Lp.memLp (M.tensorLp v₂ f₂))
    have hprod' : Integrable (fun p : M.X × Fin k ↦ (v₁ p.2 * v₂ p.2) * (f₁ p.1 * f₂ p.1))
        M.latentClusterMeasure := hprod.congr (by
      filter_upwards [M.coeFn_tensorLp v₁ f₁, M.coeFn_tensorLp v₂ f₂] with p h1 h2
      simp only [h1, h2]; ring)
    rwa [M.latentClusterMeasure_def] at hprod'

lemma blockKernelOp_tensorLp (v : Fin k → ℝ) (f : Lp ℝ 2 M.μ) :
    M.blockKernelOp (M.tensorLp v f) = M.tensorLp (M.tildeP *ᵥ v) (M.kernelOp f) := by
  have : IsProbabilityMeasure M.μ := M.hμ_prob
  have : IsProbabilityMeasure M.clusterMeasure := M.isProbabilityMeasure_clusterMeasure
  have : IsProbabilityMeasure M.latentClusterMeasure := M.isProbabilityMeasure_latentClusterMeasure
  apply Lp.ext
  have hL : (M.blockKernelOp (M.tensorLp v f) : M.X × Fin k → ℝ) =ᵐ[M.latentClusterMeasure]
      fun z ↦ ∫ w, M.blockKernelLp (z, w) * (M.tensorLp v f : M.X × Fin k → ℝ) w
        ∂M.latentClusterMeasure := by
    rw [M.blockKernelOp_def]; exact coeFn_hilbertSchmidtIntegralCLM M.blockKernelLp _
  have hKf : ∀ᵐ x ∂M.μ, (M.kernelOp f : M.X → ℝ) x = ∫ y, M.K x y * f y ∂M.μ := by
    have h1 : (M.kernelOp f : M.X → ℝ) =ᵐ[M.μ] fun x ↦ ∫ y, M.kernelLp (x, y) * f y ∂M.μ := by
      rw [M.kernelOp_def]; exact coeFn_hilbertSchmidtIntegralCLM M.kernelLp f
    filter_upwards [h1, Measure.ae_ae_of_ae_prod M.coeFn_kernelLp] with x hx1 hx2
    rw [hx1]; exact integral_congr_ae (by filter_upwards [hx2] with y hy; rw [hy]; rfl)
  filter_upwards [hL, Measure.ae_ae_of_ae_prod M.coeFn_blockKernelLp,
    M.coeFn_tensorLp (M.tildeP *ᵥ v) (M.kernelOp f),
    M.ae_latentClusterMeasure_of_fst hKf] with z hzL hzK hzR hzKf
  rw [hzL, hzR, hzKf]
  have hint : ∫ w, M.blockKernelLp (z, w) * (M.tensorLp v f : M.X × Fin k → ℝ) w
      ∂M.latentClusterMeasure =
      ∫ w, (M.K z.1 w.1 * f w.1) * (M.P z.2 w.2 * v w.2) ∂(M.μ.prod M.clusterMeasure) := by
    rw [← M.integral_latentClusterMeasure]
    refine integral_congr_ae ?_
    filter_upwards [hzK, M.coeFn_tensorLp v f] with w hwK hwT
    rw [hwK, hwT, Function.uncurry, blockKernel_apply]; ring
  rw [hint, integral_prod_mul
    (f := fun x : M.X ↦ M.K z.1 x * (f : M.X → ℝ) x)
    (g := fun s : Fin k ↦ M.P z.2 s * v s), M.integral_clusterMeasure]
  simp only [Matrix.mulVec, dotProduct, tildeP_apply, smul_eq_mul]
  rw [mul_comm]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Tensor eigenfunction `(x, s) ↦ ϱ_j(s) φ_i(x)` of `M.blockKernelOp`. -/
noncomputable def tensorEigenfun (j : Fin k) (i : M.kernelEigenIdx) :
    Lp ℝ 2 M.latentClusterMeasure :=
  M.tensorLp (M.blockRightEigenvec j) (M.kernelEigenbasis i)

/-- Eigenvalue `τ_j κ_i` of `M.blockKernelOp` associated with `(j, i)`. -/
noncomputable def blockEigenvaluePair (p : Fin k × M.kernelEigenIdx) : ℝ :=
  M.blockEigenvalues p.1 * M.kernelEigenvalues p.2

lemma blockEigenvaluePair_apply (p : Fin k × M.kernelEigenIdx) :
    M.blockEigenvaluePair p = M.blockEigenvalues p.1 * M.kernelEigenvalues p.2 := by rfl

lemma blockKernelOp_tensorEigenfun (j : Fin k) (i : M.kernelEigenIdx) :
    M.blockKernelOp (M.tensorEigenfun j i) =
      M.blockEigenvaluePair (j, i) • M.tensorEigenfun j i := by
  have h1 := M.blockKernelOp_tensorLp (M.blockRightEigenvec j) (M.kernelEigenbasis i)
  rw [M.tildeP_mulVec_blockRightEigenvec j, M.kernelOp_kernelEigenbasis i] at h1
  apply Lp.ext
  have h2 : (M.blockKernelOp (M.tensorEigenfun j i) : M.X × Fin k → ℝ) =
      (M.tensorLp (M.blockEigenvalues j • M.blockRightEigenvec j)
        (M.kernelEigenvalues i • M.kernelEigenbasis i) : M.X × Fin k → ℝ) := by
    rw [tensorEigenfun]
    exact congrArg (fun g : Lp ℝ 2 M.latentClusterMeasure ↦ (g : M.X × Fin k → ℝ)) h1
  filter_upwards [M.coeFn_tensorLp (M.blockEigenvalues j • M.blockRightEigenvec j)
      (M.kernelEigenvalues i • M.kernelEigenbasis i),
    Lp.coeFn_smul (M.blockEigenvaluePair (j, i)) (M.tensorEigenfun j i),
    M.coeFn_tensorLp (M.blockRightEigenvec j) (M.kernelEigenbasis i),
    M.ae_latentClusterMeasure_of_fst
      (Lp.coeFn_smul (M.kernelEigenvalues i) (M.kernelEigenbasis i))] with p hp1 hp2 hp3 hp4
  rw [congrFun h2 p, hp1, hp2]
  simp only [Pi.smul_apply, smul_eq_mul, tensorEigenfun]
  rw [hp3, hp4]
  simp only [Pi.smul_apply, smul_eq_mul, blockEigenvaluePair]
  ring

private lemma orthonormal_tensorEigenfun :
    Orthonormal ℝ (fun p : Fin k × M.kernelEigenIdx ↦ M.tensorEigenfun p.1 p.2) := by
  classical
  rw [orthonormal_iff_ite]
  intro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
  rw [tensorEigenfun, tensorEigenfun, M.inner_tensorLp, M.blockRightEigenvec_orthonormal j₁ j₂,
    orthonormal_iff_ite.mp M.kernelEigenbasis.orthonormal i₁ i₂]
  by_cases hj : j₁ = j₂ <;> by_cases hi : i₁ = i₂ <;> simp [hj, hi]

private lemma integrable_latentClusterMeasure_iff {f : M.X × Fin k → ℝ} :
    Integrable f M.latentClusterMeasure ↔ Integrable f (M.μ.prod M.clusterMeasure) := by
  rw [M.latentClusterMeasure_def]

private lemma memLp_slice (g : Lp ℝ 2 M.latentClusterMeasure) (s : Fin k) :
    MemLp (fun x : M.X ↦ (g : M.X × Fin k → ℝ) (x, s)) 2 M.μ := by
  have : IsProbabilityMeasure M.μ := M.hμ_prob
  have : IsProbabilityMeasure M.clusterMeasure := M.isProbabilityMeasure_clusterMeasure
  have hg : MemLp (fun p : M.X × Fin k ↦ (g : M.X × Fin k → ℝ) p) 2
      (M.μ.prod M.clusterMeasure) := by
    let f : M.X × Fin k → ℝ := fun p ↦ (g : M.X × Fin k → ℝ) p
    have hf : MemLp f 2 M.latentClusterMeasure := Lp.memLp g
    rwa [M.latentClusterMeasure_def] at hf
  let g₀ : M.X × Fin k → ℝ := hg.aestronglyMeasurable.mk (fun p ↦ (g : M.X × Fin k → ℝ) p)
  have hmk_meas : StronglyMeasurable g₀ := hg.aestronglyMeasurable.stronglyMeasurable_mk
  have hmk_ae : (fun p ↦ (g : M.X × Fin k → ℝ) p) =ᵐ[M.μ.prod M.clusterMeasure] g₀ :=
    hg.aestronglyMeasurable.ae_eq_mk
  have hswap : ∀ᵐ t ∂M.clusterMeasure, ∀ᵐ x ∂M.μ, (g : M.X × Fin k → ℝ) (x, t) = g₀ (x, t) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := M.clusterMeasure) (ν := M.μ)).quasiMeasurePreserving.ae
        hmk_ae)
  have hslice_ae : (fun x : M.X ↦ (g : M.X × Fin k → ℝ) (x, s)) =ᵐ[M.μ] fun x ↦ g₀ (x, s) := by
    by_contra hnot
    have hzero : M.clusterMeasure {s} = 0 :=
      measure_mono_null (fun t ht ↦ by simp only [Set.mem_singleton_iff] at ht; rwa [ht])
        (ae_iff.mp hswap)
    rw [M.clusterMeasure_singleton s] at hzero
    exact (ENNReal.ofReal_pos.mpr (M.hq_pos s)).ne' hzero
  have hm_slice : AEStronglyMeasurable (fun x : M.X ↦ (g : M.X × Fin k → ℝ) (x, s)) M.μ :=
    (hmk_meas.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable.congr
      hslice_ae.symm
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) ENNReal.ofNat_ne_top
    hm_slice]
  simp only [ENNReal.toReal_ofNat]
  have htot : ∫⁻ p, ‖g₀ p‖ₑ ^ (2 : ℝ) ∂(M.μ.prod M.clusterMeasure) < ⊤ := by
    simpa only [ENNReal.toReal_ofNat] using
      (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) ENNReal.ofNat_ne_top
        hmk_meas.aestronglyMeasurable).mp (hg.ae_eq hmk_ae).eLpNorm_lt_top
  have hm_norm : Measurable fun p : M.X × Fin k ↦ ‖g₀ p‖ₑ ^ (2 : ℝ) :=
    (hmk_meas.measurable.eNorm).pow_const 2
  rw [lintegral_prod _ hm_norm.aemeasurable] at htot
  have hle_prod : ENNReal.ofReal (M.q s) * ∫⁻ x, ‖g₀ (x, s)‖ₑ ^ (2 : ℝ) ∂M.μ < ⊤ := by
    have hmono : ∫⁻ x, ENNReal.ofReal (M.q s) * ‖g₀ (x, s)‖ₑ ^ (2 : ℝ) ∂M.μ ≤
        ∫⁻ x, ∫⁻ t, ‖g₀ (x, t)‖ₑ ^ (2 : ℝ) ∂M.clusterMeasure ∂M.μ := by
      refine lintegral_mono fun x ↦ ?_
      have hsum : ∫⁻ t, ‖g₀ (x, t)‖ₑ ^ (2 : ℝ) ∂M.clusterMeasure =
          ∑ t : Fin k, ENNReal.ofReal (M.q t) * ‖g₀ (x, t)‖ₑ ^ (2 : ℝ) := by
        rw [M.clusterMeasure_def, lintegral_sum_measure, tsum_fintype]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [lintegral_smul_measure, lintegral_dirac' _ (measurable_of_finite _), smul_eq_mul]
      rw [hsum]
      exact Finset.single_le_sum (f := fun t : Fin k ↦
        ENNReal.ofReal (M.q t) * ‖g₀ (x, t)‖ₑ ^ (2 : ℝ)) (fun _ _ ↦ by positivity)
        (Finset.mem_univ s)
    have hm_slice₀ : Measurable fun x : M.X ↦ ‖g₀ (x, s)‖ₑ ^ (2 : ℝ) :=
      (hmk_meas.measurable.comp (measurable_id.prodMk measurable_const)).eNorm.pow_const 2
    rw [lintegral_const_mul (ENNReal.ofReal (M.q s)) hm_slice₀] at hmono
    exact lt_of_le_of_lt hmono htot
  have hfin₀ : ∫⁻ x, ‖g₀ (x, s)‖ₑ ^ (2 : ℝ) ∂M.μ < ⊤ := by
    rcases ENNReal.mul_lt_top_iff.mp hle_prod with ⟨_, h2⟩ | h0 | h0
    · exact h2
    · exact absurd h0 (ENNReal.ofReal_pos.mpr (M.hq_pos s)).ne'
    · rw [h0]; exact ENNReal.zero_lt_top
  have heq_s : ∫⁻ x, ‖(g : M.X × Fin k → ℝ) (x, s)‖ₑ ^ (2 : ℝ) ∂M.μ =
      ∫⁻ x, ‖g₀ (x, s)‖ₑ ^ (2 : ℝ) ∂M.μ :=
    lintegral_congr_ae (hslice_ae.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
  exact heq_s.symm ▸ hfin₀

private lemma orthogonal_span_tensorEigenfun_eq_bot :
    (Submodule.span ℝ (Set.range fun p : Fin k × M.kernelEigenIdx ↦
      M.tensorEigenfun p.1 p.2))ᗮ = ⊥ := by
  have : IsProbabilityMeasure M.μ := M.hμ_prob
  have : IsProbabilityMeasure M.clusterMeasure := M.isProbabilityMeasure_clusterMeasure
  rw [Submodule.eq_bot_iff]
  intro g hg
  let gs : Fin k → Lp ℝ 2 M.μ := fun s ↦
    (M.memLp_slice g s).toLp (fun x ↦ (g : M.X × Fin k → ℝ) (x, s))
  have hgs_zero : ∀ s : Fin k, gs s = 0 := by
    have hcoeff : ∀ i s, ⟪M.kernelEigenbasis i, gs s⟫_ℝ = 0 := by
      intro i
      let w : EuclideanSpace ℝ (Fin k) :=
        WithLp.toLp 2 (fun s ↦ √(M.q s) * ⟪M.kernelEigenbasis i, gs s⟫_ℝ)
      have hw_orth : ∀ j : Fin k, ⟪M.symmBlockMatrix_isHermitian.eigenvectorBasis j, w⟫_ℝ = 0 := by
        intro j
        have h0 : ⟪M.tensorEigenfun j i, g⟫_ℝ = 0 := by
          rw [real_inner_comm]
          exact (Submodule.mem_orthogonal' _ g).mp hg _ (Submodule.subset_span ⟨(j, i), rfl⟩)
        rw [L2.inner_def] at h0
        have hint : Integrable (fun p : M.X × Fin k ↦
            M.blockRightEigenvec j p.2 * (M.kernelEigenbasis i : M.X → ℝ) p.1 *
              (g : M.X × Fin k → ℝ) p) (M.μ.prod M.clusterMeasure) := by
          refine M.integrable_latentClusterMeasure_iff.mp ?_
          refine ((Lp.memLp (M.tensorEigenfun j i)).integrable_mul (Lp.memLp g)).congr ?_
          rw [tensorEigenfun]
          filter_upwards [M.coeFn_tensorLp (M.blockRightEigenvec j) (M.kernelEigenbasis i)]
            with p hp
          simp only [Pi.mul_apply]; rw [hp]
        have hsum : ∫ p, ⟪(M.tensorEigenfun j i : M.X × Fin k → ℝ) p,
            (g : M.X × Fin k → ℝ) p⟫_ℝ ∂M.latentClusterMeasure =
            ∑ s : Fin k, M.q s * M.blockRightEigenvec j s * ⟪M.kernelEigenbasis i, gs s⟫_ℝ := by
          have heq : ∫ p, ⟪(M.tensorEigenfun j i : M.X × Fin k → ℝ) p,
              (g : M.X × Fin k → ℝ) p⟫_ℝ ∂M.latentClusterMeasure =
              ∫ p, M.blockRightEigenvec j p.2 * (M.kernelEigenbasis i : M.X → ℝ) p.1 *
                (g : M.X × Fin k → ℝ) p ∂(M.μ.prod M.clusterMeasure) := by
            rw [← M.integral_latentClusterMeasure]
            refine integral_congr_ae ?_
            rw [tensorEigenfun]
            filter_upwards [M.coeFn_tensorLp (M.blockRightEigenvec j) (M.kernelEigenbasis i)]
              with p hp
            simp only [RCLike.inner_apply, conj_trivial]; rw [hp]; ring
          rw [heq, integral_prod_symm _ hint, M.integral_clusterMeasure]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          simp only [smul_eq_mul, L2.inner_def, mul_assoc, ← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [(M.memLp_slice g s).coeFn_toLp] with x hx
          simp only [gs, hx, RCLike.inner_apply, conj_trivial]; ring
        rw [hsum] at h0
        rw [PiLp.inner_apply, ← h0]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [w, blockRightEigenvec, RCLike.inner_apply, conj_trivial]
        have hqs : 0 < √(M.q s) := Real.sqrt_pos.mpr (M.hq_pos s)
        have hqdiv : M.q s * (√(M.q s))⁻¹ = √(M.q s) := by
          field_simp [hqs.ne']; exact (Real.sq_sqrt (M.q_nonneg s)).symm
        linear_combination
          M.symmBlockMatrix_isHermitian.eigenvectorBasis j s *
            ⟪M.kernelEigenbasis i, gs s⟫_ℝ * hqdiv.symm
      have hw0 : w = 0 := M.symmBlockMatrix_isHermitian.eigenvectorBasis.repr.injective
        (by ext j; simpa [OrthonormalBasis.repr_apply_apply] using hw_orth j)
      intro s
      have hs := congrFun (congrArg WithLp.ofLp hw0) s
      simp only [w] at hs
      exact (mul_eq_zero.mp hs).resolve_left (Real.sqrt_pos.mpr (M.hq_pos s)).ne'
    intro s
    exact M.kernelEigenbasis.repr.injective
      (by ext i; simpa [HilbertBasis.repr_apply_apply] using hcoeff i s)
  have hnorm0 : ‖g‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, M.integral_latentClusterMeasure]
    have hint : Integrable (fun p : M.X × Fin k ↦ ⟪(g : M.X × Fin k → ℝ) p,
        (g : M.X × Fin k → ℝ) p⟫_ℝ) (M.μ.prod M.clusterMeasure) := by
      refine M.integrable_latentClusterMeasure_iff.mp ?_
      exact ((Lp.memLp g).integrable_mul (Lp.memLp g)).congr
        (Filter.Eventually.of_forall fun p ↦ by
          simp only [Pi.mul_apply, RCLike.inner_apply, conj_trivial])
    rw [integral_prod_symm _ hint, M.integral_clusterMeasure]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hgs0 : (fun x : M.X ↦ (g : M.X × Fin k → ℝ) (x, s)) =ᵐ[M.μ] 0 := by
      filter_upwards [(M.memLp_slice g s).coeFn_toLp,
        hgs_zero s ▸ Lp.coeFn_zero ℝ 2 M.μ] with x h1 h2
      exact h1.symm.trans h2
    have hint0 : ∫ x, ⟪(g : M.X × Fin k → ℝ) (x, s), (g : M.X × Fin k → ℝ) (x, s)⟫_ℝ ∂M.μ = 0 := by
      calc _ = ∫ _ : M.X, (0 : ℝ) ∂M.μ :=
            integral_congr_ae (by filter_upwards [hgs0] with x hx; simp [hx])
        _ = 0 := by simp
    rw [hint0, smul_zero]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)

/-- Orthonormal Hilbert basis of tensor eigenfunctions of `M.blockKernelOp`. -/
noncomputable def blockEigenbasis :
    HilbertBasis (Fin k × M.kernelEigenIdx) ℝ (Lp ℝ 2 M.latentClusterMeasure) :=
  HilbertBasis.mkOfOrthogonalEqBot M.orthonormal_tensorEigenfun
    M.orthogonal_span_tensorEigenfun_eq_bot

lemma blockEigenbasis_apply (p : Fin k × M.kernelEigenIdx) :
    M.blockEigenbasis p = M.tensorEigenfun p.1 p.2 :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot M.orthonormal_tensorEigenfun
    M.orthogonal_span_tensorEigenfun_eq_bot) p

lemma blockKernelOp_blockEigenbasis (p : Fin k × M.kernelEigenIdx) :
    M.blockKernelOp (M.blockEigenbasis p) = M.blockEigenvaluePair p • M.blockEigenbasis p := by
  rw [M.blockEigenbasis_apply]; exact M.blockKernelOp_tensorEigenfun p.1 p.2

/-- Continuous-in-`x` representative `(x, s) ↦ ϱ_j(s) contRep(κ_i, φ_i)(x)`. -/
noncomputable def tensorEigenfunCont (j : Fin k) (i : M.kernelEigenIdx) (z : M.X × Fin k) : ℝ :=
  M.blockRightEigenvec j z.2 * M.contRep (M.kernelEigenvalues i) (M.kernelEigenbasis i) z.1

lemma continuous_tensorEigenfunCont_fst (j : Fin k) (i : M.kernelEigenIdx) (s : Fin k) :
    Continuous fun x : M.X ↦ M.tensorEigenfunCont j i (x, s) := by
  change Continuous fun x : M.X ↦
    M.blockRightEigenvec j s * M.contRep (M.kernelEigenvalues i) (M.kernelEigenbasis i) x
  exact continuous_const.mul (M.continuous_contRep _ _)

lemma abs_tensorEigenfunCont_le (j : Fin k) (i : M.kernelEigenIdx) (z : M.X × Fin k) :
    |M.tensorEigenfunCont j i z| ≤ |M.blockRightEigenvec j z.2| * |M.kernelEigenvalues i|⁻¹ := by
  rw [tensorEigenfunCont, abs_mul]
  have h1 := M.abs_contRep_le (M.kernelEigenvalues i) (M.kernelEigenbasis i) z.1
  rw [M.kernelEigenbasis.orthonormal.1 i, mul_one] at h1
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

lemma tensorEigenfunCont_ae_eq {j : Fin k} {i : M.kernelEigenIdx}
    (hi : M.kernelEigenvalues i ≠ 0) :
    M.tensorEigenfunCont j i =ᵐ[M.latentClusterMeasure] M.tensorEigenfun j i := by
  filter_upwards [M.ae_latentClusterMeasure_of_fst
      (M.contRep_ae_eq hi (M.kernelOp_kernelEigenbasis i)),
    M.coeFn_tensorLp (M.blockRightEigenvec j) (M.kernelEigenbasis i)] with z hz1 hz2
  rw [tensorEigenfunCont, hz1, ← hz2]; rfl

end MultiClusterModel

end Papers.arxiv_2608_11321
