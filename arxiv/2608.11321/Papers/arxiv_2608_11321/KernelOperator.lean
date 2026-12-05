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

public import Papers.arxiv_2608_11321.Defs
public import PaperLib.Analysis.IntegralEquation.Compact
public import PaperLib.Analysis.IntegralEquation.HilbertSchmidtNorm
public import TauCeti.Analysis.InnerProductSpace.Spectrum
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Schmidt

/-!
# Spectral Decomposition and Iterated Kernels for `𝕂`

Compactness, self-adjointness, Hilbert–Schmidt eigenbasis, continuous eigenfunction
representatives (`lem: Continuity`), and iterated squared kernels `ℍ^m = 𝕂^{2m}` for
Avrachenkov, Sibemberg, and Van Werde, *Spectral graph clustering with inhomogeneous latent
geometry* (`arXiv:2608.11321v1`), Sections 3 and 5.1.2.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators InnerProductSpace

namespace Papers.arxiv_2608_11321

namespace LatentSpaceModel

variable {d : ℕ} (M : LatentSpaceModel d)

/-! ### 1. Compactness, Self-Adjointness, and Spectral Decomposition of `𝕂` -/

lemma isCompact_kernelOp : IsCompactOperator M.kernelOp := by
  have : IsProbabilityMeasure M.μ := M.hμ_prob
  rw [M.kernelOp_def]
  exact isCompactOperator_hilbertSchmidtIntegralCLM M.kernelLp

lemma isSelfAdjoint_kernelOp : IsSelfAdjoint M.kernelOp := by
  have : IsProbabilityMeasure M.μ := M.hμ_prob
  rw [M.kernelOp_def]
  refine isSelfAdjoint_hilbertSchmidtIntegralCLM_of_adjointKernelL2_eq ?_
  rw [adjointKernelL2_eq_iff]
  have hswap : (fun q : M.X × M.X ↦ M.kernelLp q.swap) =ᵐ[M.μ.prod M.μ]
      fun q ↦ Function.uncurry M.K q.swap :=
    (Measure.measurePreserving_swap (μ := M.μ) (ν := M.μ)).quasiMeasurePreserving.ae_eq_comp
      M.coeFn_kernelLp
  filter_upwards [hswap, M.coeFn_kernelLp] with q h1 h2
  have h1' : M.kernelLp q.swap = M.K q.2 q.1 := h1
  simp only [starRingEnd_apply, star_trivial, h1', h2, Function.uncurry]
  exact M.hK_symm q.2 q.1

lemma isSymmetric_kernelOp : (M.kernelOp : Lp ℝ 2 M.μ →ₗ[ℝ] Lp ℝ 2 M.μ).IsSymmetric :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp M.isSelfAdjoint_kernelOp

lemma separableSpace_L2 : TopologicalSpace.SeparableSpace (Lp ℝ 2 M.μ) := by
  have : IsProbabilityMeasure M.μ := M.hμ_prob
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  infer_instance

lemma hilbertSchmidtNorm_kernelOp : M.kernelOp.hilbertSchmidtNorm = ‖M.kernelLp‖ := by
  have : IsProbabilityMeasure M.μ := M.hμ_prob
  have : TopologicalSpace.SeparableSpace (Lp ℝ 2 M.μ) := M.separableSpace_L2
  rw [M.kernelOp_def]
  exact hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_eq M.kernelLp

private lemma exists_kernel_spectral_data :
    ∃ (ι : Type) (b : HilbertBasis ι ℝ (Lp ℝ 2 M.μ)) (κ : ι → ℝ),
      ∀ i : ι, M.kernelOp (b i) = κ i • b i := by
  obtain ⟨s, b, κ, hcoe, heig⟩ :=
    M.kernelOp.exists_hilbertBasis_forall_hasEigenvector M.isCompact_kernelOp M.isSymmetric_kernelOp
  refine ⟨s, b, κ, fun i ↦ ?_⟩
  have h : M.kernelOp (i : Lp ℝ 2 M.μ) = κ i • (i : Lp ℝ 2 M.μ) := (heig i).apply_eq_smul
  rw [← congrFun hcoe i] at h
  exact h

/-- Index type for a chosen orthonormal eigenbasis of `M.kernelOp`. -/
def kernelEigenIdx : Type := M.exists_kernel_spectral_data.choose

/-- Chosen orthonormal Hilbert basis of eigenfunctions of `M.kernelOp`. -/
noncomputable def kernelEigenbasis : HilbertBasis M.kernelEigenIdx ℝ (Lp ℝ 2 M.μ) :=
  M.exists_kernel_spectral_data.choose_spec.choose

/-- Eigenvalues `κ_i` associated with `M.kernelEigenbasis`. -/
noncomputable def kernelEigenvalues : M.kernelEigenIdx → ℝ :=
  M.exists_kernel_spectral_data.choose_spec.choose_spec.choose

lemma kernelOp_kernelEigenbasis (i : M.kernelEigenIdx) :
    M.kernelOp (M.kernelEigenbasis i) = M.kernelEigenvalues i • M.kernelEigenbasis i :=
  M.exists_kernel_spectral_data.choose_spec.choose_spec.choose_spec i

lemma countable_kernelEigenIdx : Countable M.kernelEigenIdx := by
  have : TopologicalSpace.SeparableSpace (Lp ℝ 2 M.μ) := M.separableSpace_L2
  refine Pairwise.countable_of_isOpen_disjoint
    (s := fun i : M.kernelEigenIdx ↦ Metric.ball (M.kernelEigenbasis i) (1 / 2))
    (fun i j hij ↦ Metric.ball_disjoint_ball ?_) (fun _ ↦ Metric.isOpen_ball)
    (fun _ ↦ Metric.nonempty_ball.2 (by positivity))
  have hsq : ‖M.kernelEigenbasis i - M.kernelEigenbasis j‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, M.kernelEigenbasis.orthonormal.1 i, M.kernelEigenbasis.orthonormal.1 j,
      M.kernelEigenbasis.orthonormal.2 hij]
    ring
  have hnorm : 1 ≤ ‖M.kernelEigenbasis i - M.kernelEigenbasis j‖ :=
    (sq_le_sq₀ zero_le_one (norm_nonneg _)).1 (by linarith)
  rw [dist_eq_norm]; linarith

private lemma hilbertSchmidtEnergy_kernelOp_ne_top :
    M.kernelOp.hilbertSchmidtEnergy M.kernelEigenbasis ≠ ⊤ := by
  have : IsProbabilityMeasure M.μ := M.hμ_prob
  rw [M.kernelOp_def]
  exact hilbertSchmidtEnergy_hilbertSchmidtIntegralCLM_ne_top M.kernelEigenbasis M.kernelLp

lemma summable_sq_kernelEigenvalues : Summable fun i : M.kernelEigenIdx ↦
    (M.kernelEigenvalues i) ^ 2 :=
  (ContinuousLinearMap.sq_hilbertSchmidtNorm_eq_tsum_sq_of_eigenbasis
    M.kernelEigenbasis (lam := M.kernelEigenvalues) M.kernelOp_kernelEigenbasis
    M.hilbertSchmidtEnergy_kernelOp_ne_top).1

lemma tsum_sq_kernelEigenvalues :
    ∑' i : M.kernelEigenIdx, (M.kernelEigenvalues i) ^ 2 = ‖M.kernelLp‖ ^ 2 := by
  have hsq := (ContinuousLinearMap.sq_hilbertSchmidtNorm_eq_tsum_sq_of_eigenbasis
    M.kernelEigenbasis (lam := M.kernelEigenvalues) M.kernelOp_kernelEigenbasis
    M.hilbertSchmidtEnergy_kernelOp_ne_top).2
  rw [← hsq, M.hilbertSchmidtNorm_kernelOp]

/-! ### 2. Kernel Slices in `L²(X, μ)` and Continuity of Eigenfunctions (`lem: Continuity`) -/

private lemma memLp_K_slice (x : M.X) : MemLp (fun y : M.X ↦ M.K x y) 2 M.μ := by
  have : IsProbabilityMeasure M.μ := M.hμ_prob
  exact MemLp.of_bound
    (M.hK_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun y ↦ M.norm_K_le_one x y)

private noncomputable def kernelSliceLp (x : M.X) : Lp ℝ 2 M.μ :=
  (M.memLp_K_slice x).toLp (fun y ↦ M.K x y)

private lemma coeFn_kernelSliceLp (x : M.X) :
    (M.kernelSliceLp x : M.X → ℝ) =ᵐ[M.μ] fun y ↦ M.K x y :=
  (M.memLp_K_slice x).coeFn_toLp

private lemma inner_kernelSliceLp (x : M.X) (φ : Lp ℝ 2 M.μ) :
    ⟪M.kernelSliceLp x, φ⟫_ℝ = ∫ y : M.X, M.K x y * φ y ∂M.μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [M.coeFn_kernelSliceLp x] with y hy
  simp only [RCLike.inner_apply, conj_trivial, hy, mul_comm]

private lemma norm_kernelSliceLp_le_one (x : M.X) : ‖M.kernelSliceLp x‖ ≤ 1 := by
  have : IsProbabilityMeasure M.μ := M.hμ_prob
  have hsq : ‖M.kernelSliceLp x‖ ^ 2 ≤ 1 := by
    rw [← real_inner_self_eq_norm_sq, M.inner_kernelSliceLp]
    have heq : ∫ y : M.X, M.K x y * (M.kernelSliceLp x : M.X → ℝ) y ∂M.μ =
        ∫ y : M.X, (M.K x y) ^ 2 ∂M.μ :=
      integral_congr_ae (by filter_upwards [M.coeFn_kernelSliceLp x] with y hy; rw [hy, sq])
    rw [heq]
    calc ∫ y : M.X, (M.K x y) ^ 2 ∂M.μ
        ≤ ∫ _ : M.X, (1 : ℝ) ∂M.μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
            (integrable_const 1) (Filter.Eventually.of_forall fun y ↦ by
              nlinarith [M.K_nonneg x y, M.K_le_one x y])
      _ = 1 := by simp
  nlinarith [norm_nonneg (M.kernelSliceLp x)]

private lemma continuous_kernelSliceLp : Continuous M.kernelSliceLp := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  rcases Metric.eventually_nhds_iff.mp
    ((Metric.tendsto_nhds.mp (M.hK_cont x)) (ε ^ 2) (sq_pos_of_pos hε)) with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, fun {x'} hx' ↦ ?_⟩
  have hsq : ‖M.kernelSliceLp x - M.kernelSliceLp x'‖ ^ 2 =
      ∫ y : M.X, (M.K x y - M.K x' y) ^ 2 ∂M.μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (M.kernelSliceLp x) (M.kernelSliceLp x'),
      M.coeFn_kernelSliceLp x, M.coeFn_kernelSliceLp x'] with y hsub hx hx'
    simp only [Pi.sub_apply, hsub, hx, hx', RCLike.inner_apply, conj_trivial]
    ring
  have hlt : ‖M.kernelSliceLp x - M.kernelSliceLp x'‖ ^ 2 < ε ^ 2 := by
    rw [hsq]
    have hb := hball hx'
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hb
  rw [dist_eq_norm, norm_sub_rev]
  nlinarith [norm_nonneg (M.kernelSliceLp x - M.kernelSliceLp x')]

/-- Canonical continuous representative of an eigenfunction `φ` for nonzero eigenvalue `κ`. -/
noncomputable def contRep (κ : ℝ) (φ : Lp ℝ 2 M.μ) (x : M.X) : ℝ :=
  κ⁻¹ * ∫ y : M.X, M.K x y * φ y ∂M.μ

@[simp]
lemma contRep_apply (κ : ℝ) (φ : Lp ℝ 2 M.μ) (x : M.X) :
    M.contRep κ φ x = κ⁻¹ * ∫ y : M.X, M.K x y * φ y ∂M.μ := by rfl

lemma continuous_contRep (κ : ℝ) (φ : Lp ℝ 2 M.μ) : Continuous (M.contRep κ φ) := by
  have heq : M.contRep κ φ = fun x ↦ κ⁻¹ * ⟪M.kernelSliceLp x, φ⟫_ℝ := by
    ext x; rw [contRep_apply, M.inner_kernelSliceLp]
  rw [heq]
  exact continuous_const.mul
    (continuous_inner.comp (M.continuous_kernelSliceLp.prodMk continuous_const))

lemma abs_contRep_le (κ : ℝ) (φ : Lp ℝ 2 M.μ) (x : M.X) :
    |M.contRep κ φ x| ≤ |κ|⁻¹ * ‖φ‖ := by
  rw [contRep_apply, ← M.inner_kernelSliceLp, abs_mul, abs_inv]
  have hcs := abs_real_inner_le_norm (M.kernelSliceLp x) φ
  have h1 : ‖M.kernelSliceLp x‖ * ‖φ‖ ≤ ‖φ‖ := by
    simpa using mul_le_mul_of_nonneg_right (M.norm_kernelSliceLp_le_one x) (norm_nonneg φ)
  exact mul_le_mul_of_nonneg_left (hcs.trans h1) (inv_nonneg.mpr (abs_nonneg κ))

lemma contRep_ae_eq {κ : ℝ} {φ : Lp ℝ 2 M.μ} (hκ : κ ≠ 0) (hφ : M.kernelOp φ = κ • φ) :
    M.contRep κ φ =ᵐ[M.μ] φ := by
  have : IsProbabilityMeasure M.μ := M.hμ_prob
  have h1 : (M.kernelOp φ : M.X → ℝ) =ᵐ[M.μ] fun x ↦ ∫ y, M.kernelLp (x, y) * φ y ∂M.μ := by
    rw [M.kernelOp_def]; exact coeFn_hilbertSchmidtIntegralCLM M.kernelLp φ
  have h2 : (M.kernelOp φ : M.X → ℝ) =ᵐ[M.μ] fun x ↦ κ * φ x := by
    rw [hφ]; exact Lp.coeFn_smul κ φ
  filter_upwards [h1, h2, Measure.ae_ae_of_ae_prod M.coeFn_kernelLp] with x hx1 hx2 hx3
  have hint : ∫ y, M.K x y * φ y ∂M.μ = ∫ y, M.kernelLp (x, y) * φ y ∂M.μ :=
    integral_congr_ae (by filter_upwards [hx3] with y hy; rw [hy]; rfl)
  rw [contRep_apply, hint, ← hx1, hx2, inv_mul_cancel_left₀ hκ]

/-- Lemma `lem: Continuity`: every eigenfunction for a nonzero eigenvalue of `𝕂` has a
continuous representative. -/
theorem lem_continuity {κ : ℝ} {φ : Lp ℝ 2 M.μ} (hκ : κ ≠ 0) (hφ : M.kernelOp φ = κ • φ) :
    ∃ g : C(M.X, ℝ), (g : M.X → ℝ) =ᵐ[M.μ] φ :=
  ⟨⟨M.contRep κ φ, M.continuous_contRep κ φ⟩, M.contRep_ae_eq hκ hφ⟩

/-! ### 3. Iterated Kernels -/

/-- Kernel `h(x, y) = ∫ u, K(x, u) K(u, y) dμ(u)` of `ℍ = 𝕂²`. -/
noncomputable def sqKernel (x y : M.X) : ℝ := ∫ u : M.X, M.K x u * M.K u y ∂M.μ

/-- Even iterated kernels `h_m` of `ℍ^{m+1} = 𝕂^{2(m+1)}`: `h_0 = h` and
`h_{m+1}(x, y) = ∫ u, h_m(x, u) h(u, y) dμ(u)`. -/
noncomputable def iteratedSqKernel (M : LatentSpaceModel d) : ℕ → M.X → M.X → ℝ
  | 0, x, y => M.sqKernel x y
  | m + 1, x, y => ∫ u : M.X, M.iteratedSqKernel m x u * M.sqKernel u y ∂M.μ

@[simp]
lemma iteratedSqKernel_zero (x y : M.X) : M.iteratedSqKernel 0 x y = M.sqKernel x y := by rfl

@[simp]
lemma iteratedSqKernel_succ (m : ℕ) (x y : M.X) :
    M.iteratedSqKernel (m + 1) x y =
      ∫ u : M.X, M.iteratedSqKernel m x u * M.sqKernel u y ∂M.μ := by rfl

private lemma sqKernel_eq_inner (x y : M.X) :
    M.sqKernel x y = ⟪M.kernelSliceLp x, M.kernelSliceLp y⟫_ℝ := by
  rw [sqKernel, M.inner_kernelSliceLp]
  refine integral_congr_ae ?_
  filter_upwards [M.coeFn_kernelSliceLp y] with u hu
  rw [hu, M.hK_symm u y]

lemma continuous_sqKernel : Continuous (Function.uncurry M.sqKernel) := by
  have heq : Function.uncurry M.sqKernel =
      fun p : M.X × M.X ↦ ⟪M.kernelSliceLp p.1, M.kernelSliceLp p.2⟫_ℝ := by
    ext ⟨x, y⟩; exact M.sqKernel_eq_inner x y
  rw [heq]
  exact continuous_inner.comp (M.continuous_kernelSliceLp.prodMap M.continuous_kernelSliceLp)

lemma sqKernel_mem (x y : M.X) : M.sqKernel x y ∈ Set.Icc (0 : ℝ) 1 := by
  have : IsProbabilityMeasure M.μ := M.hμ_prob
  refine ⟨integral_nonneg fun u ↦ mul_nonneg (M.K_nonneg x u) (M.K_nonneg u y), ?_⟩
  calc ∫ u : M.X, M.K x u * M.K u y ∂M.μ
      ≤ ∫ _ : M.X, (1 : ℝ) ∂M.μ :=
        integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun u ↦ mul_nonneg (M.K_nonneg x u) (M.K_nonneg u y))
          (integrable_const 1) (Filter.Eventually.of_forall fun u ↦ by
            nlinarith [M.K_nonneg x u, M.K_le_one x u, M.K_nonneg u y, M.K_le_one u y])
    _ = 1 := by simp

lemma sqKernel_diag_pos (x : M.X) : 0 < M.sqKernel x x := by
  have : IsProbabilityMeasure M.μ := M.hμ_prob
  rw [M.sqKernel_eq_inner, real_inner_self_eq_norm_sq]
  have hinner : ∫ y : M.X, M.K x y ∂M.μ = ⟪M.kernelSliceLp x, Lp.const 2 M.μ (1 : ℝ)⟫_ℝ := by
    rw [M.inner_kernelSliceLp]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 M.μ (1 : ℝ)] with y hy
    rw [hy]; simp
  have hone : ‖Lp.const 2 M.μ (1 : ℝ)‖ ≤ 1 := by
    calc ‖Lp.const 2 M.μ (1 : ℝ)‖
        ≤ ‖(1 : ℝ)‖ * M.μ.real Set.univ ^ (1 / (2 : ℝ≥0∞).toReal) := Lp.norm_const_le 2 M.μ 1
      _ = 1 := by simp
  have hle : ∫ y : M.X, M.K x y ∂M.μ ≤ ‖M.kernelSliceLp x‖ := by
    rw [hinner]
    calc ⟪M.kernelSliceLp x, Lp.const 2 M.μ (1 : ℝ)⟫_ℝ
        ≤ |⟪M.kernelSliceLp x, Lp.const 2 M.μ (1 : ℝ)⟫_ℝ| := le_abs_self _
      _ ≤ ‖M.kernelSliceLp x‖ * ‖Lp.const 2 M.μ (1 : ℝ)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖M.kernelSliceLp x‖ * 1 := mul_le_mul_of_nonneg_left hone (norm_nonneg _)
      _ = ‖M.kernelSliceLp x‖ := mul_one _
  exact sq_pos_of_pos (lt_of_lt_of_le (M.hK_pos x) hle)

lemma iteratedSqKernel_mem (m : ℕ) (x y : M.X) :
    M.iteratedSqKernel m x y ∈ Set.Icc (0 : ℝ) 1 := by
  have : IsProbabilityMeasure M.μ := M.hμ_prob
  induction m generalizing x y with
  | zero => exact M.sqKernel_mem x y
  | succ m ih =>
    rw [iteratedSqKernel_succ]
    refine ⟨integral_nonneg fun u ↦ mul_nonneg (ih x u).1 (M.sqKernel_mem u y).1, ?_⟩
    calc ∫ u : M.X, M.iteratedSqKernel m x u * M.sqKernel u y ∂M.μ
        ≤ ∫ _ : M.X, (1 : ℝ) ∂M.μ :=
          integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun u ↦ mul_nonneg (ih x u).1 (M.sqKernel_mem u y).1)
            (integrable_const 1) (Filter.Eventually.of_forall fun u ↦ by
              nlinarith [(ih x u).1, (ih x u).2, (M.sqKernel_mem u y).1, (M.sqKernel_mem u y).2])
      _ = 1 := by simp

lemma continuous_iteratedSqKernel (m : ℕ) :
    Continuous (Function.uncurry (M.iteratedSqKernel m)) := by
  have : IsProbabilityMeasure M.μ := M.hμ_prob
  induction m with
  | zero => exact M.continuous_sqKernel
  | succ m ih =>
    refine MeasureTheory.continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_
      (integrable_const 1) ?_
    · intro p
      exact ((ih.comp (continuous_const.prodMk continuous_id)).mul
        (M.continuous_sqKernel.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
    · intro p
      refine Filter.Eventually.of_forall fun u ↦ ?_
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (M.iteratedSqKernel_mem m p.1 u).1 (M.sqKernel_mem u p.2).1)]
      nlinarith [(M.iteratedSqKernel_mem m p.1 u).1, (M.iteratedSqKernel_mem m p.1 u).2,
        (M.sqKernel_mem u p.2).1, (M.sqKernel_mem u p.2).2]
    · refine Filter.Eventually.of_forall fun u ↦ ?_
      exact (ih.comp (continuous_fst.prodMk continuous_const)).mul
        (M.continuous_sqKernel.comp (continuous_const.prodMk continuous_snd))

lemma integral_pos_of_continuous_nonneg {f : M.X → ℝ} (hf : Continuous f)
    (hnn : ∀ x, 0 ≤ f x) {x₀ : M.X} (hpos : 0 < f x₀) : 0 < ∫ x : M.X, f x ∂M.μ := by
  have : IsProbabilityMeasure M.μ := M.hμ_prob
  have : CompactSpace M.X := M.compactSpace
  have : M.μ.IsOpenPosMeasure := M.hμ_openPos
  rw [integral_pos_iff_support_of_nonneg hnn
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f))]
  exact lt_of_lt_of_le ((isOpen_lt continuous_const hf).measure_pos M.μ ⟨x₀, hpos⟩)
    (measure_mono fun _ hx ↦ ne_of_gt hx)

/-- There exists `m : ℕ` such that the `2(m+1)`-th iterated kernel `iteratedSqKernel m` is
strictly positive everywhere on `M.X × M.X`. -/
theorem exists_iteratedSqKernel_pos :
    ∃ m : ℕ, ∀ x y : M.X, 0 < M.iteratedSqKernel m x y := by
  have : CompactSpace M.X := M.compactSpace
  have : ConnectedSpace M.X := M.connectedSpace
  have : Nonempty M.X := M.nonempty
  have hnbhd : ∀ x : M.X, ∃ U : Set M.X, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, ∀ z ∈ U, 0 < M.sqKernel y z := by
    intro x
    have hopen : IsOpen (Function.uncurry M.sqKernel ⁻¹' Set.Ioi (0 : ℝ)) :=
      isOpen_Ioi.preimage M.continuous_sqKernel
    rcases mem_nhds_prod_iff.mp (hopen.mem_nhds (M.sqKernel_diag_pos x)) with
      ⟨U₁, hU₁, U₂, hU₂, hsub⟩
    rcases mem_nhds_iff.mp (inter_mem hU₁ hU₂) with ⟨U, hUsub, hUopen, hxU⟩
    exact ⟨U, hUopen, hxU, fun y hy z hz ↦ by
      simpa [Function.uncurry] using hsub (Set.mk_mem_prod (hUsub hy).1 (hUsub hz).2)⟩
  choose U hU_open hxU hU_pos using hnbhd
  obtain ⟨S, hScov⟩ := isCompact_univ.elim_finite_subcover U hU_open
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxU x⟩)
  have hS_ne : S.Nonempty := by
    obtain ⟨x₀⟩ := M.nonempty
    obtain ⟨a, haS, _⟩ := Set.mem_iUnion₂.mp (hScov (Set.mem_univ x₀))
    exact ⟨a, haS⟩
  have hstep : ∀ k (x y z : M.X),
      0 < M.iteratedSqKernel k x z → 0 < M.sqKernel z y → 0 < M.iteratedSqKernel (k + 1) x y := by
    intro k x y z hxz hzy
    exact M.integral_pos_of_continuous_nonneg
      (((M.continuous_iteratedSqKernel k).comp (continuous_const.prodMk continuous_id)).mul
        (M.continuous_sqKernel.comp (continuous_id.prodMk continuous_const)))
      (fun u ↦ mul_nonneg (M.iteratedSqKernel_mem k x u).1 (M.sqKernel_mem u y).1)
      (mul_pos hxz hzy)
  refine ⟨S.card, fun x y ↦ ?_⟩
  classical
  let W : ℕ → Set M.X := fun k ↦ {z : M.X | 0 < M.iteratedSqKernel k x z}
  let A : ℕ → Finset M.X := fun k ↦ S.filter fun a ↦ (U a ∩ W k).Nonempty
  have hA_sub : ∀ k, A k ⊆ S := fun k ↦ Finset.filter_subset _ S
  have hA_mono : ∀ k, A k ⊆ A (k + 1) := fun k a ha ↦ by
    rw [Finset.mem_filter] at ha ⊢
    rcases ha.2 with ⟨z, hzU, hzW⟩
    exact ⟨ha.1, z, hzU, hstep k x z z hzW (M.sqKernel_diag_pos z)⟩
  have hA_grow : ∀ k a, a ∈ A k → U a ⊆ W (k + 1) := fun k a ha w hwU ↦ by
    rcases (Finset.mem_filter.mp ha).2 with ⟨z, hzU, hzW⟩
    exact hstep k x w z hzW (hU_pos a z hzU w hwU)
  have hcard : ∀ k, min (k + 1) S.card ≤ (A k).card := by
    intro k
    induction k with
    | zero =>
      obtain ⟨a, haS, hxa⟩ := Set.mem_iUnion₂.mp (hScov (Set.mem_univ x))
      exact le_trans (min_le_left _ _)
        (Finset.one_le_card.mpr ⟨a, Finset.mem_filter.mpr ⟨haS, x, hxa, M.sqKernel_diag_pos x⟩⟩)
    | succ k ih =>
      by_cases hfull : (A k).card = S.card
      · exact le_trans (min_le_right _ _) (hfull ▸ Finset.card_le_card (hA_mono k))
      · have hne : A k ≠ A (k + 1) := by
          intro heq
          let V₁ := ⋃ a ∈ A k, U a
          let V₂ := ⋃ a ∈ S \ A k, U a
          have hcov : Set.univ ⊆ V₁ ∪ V₂ := fun w _ ↦ by
            obtain ⟨a, haS, hwa⟩ := Set.mem_iUnion₂.mp (hScov (Set.mem_univ w))
            by_cases haA : a ∈ A k
            · exact Or.inl (Set.mem_iUnion₂.mpr ⟨a, haA, hwa⟩)
            · exact Or.inr (Set.mem_iUnion₂.mpr ⟨a, Finset.mem_sdiff.mpr ⟨haS, haA⟩, hwa⟩)
          have hdisj : Disjoint V₁ V₂ := Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
            obtain ⟨a, haA, hwa⟩ := Set.mem_iUnion₂.mp hw₁
            obtain ⟨b, hbS, hwb⟩ := Set.mem_iUnion₂.mp hw₂
            have hbA1 : b ∈ A (k + 1) :=
              Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hbS).1, w, hwb, hA_grow k a haA hwa⟩
            exact (Finset.mem_sdiff.mp hbS).2 (heq ▸ hbA1)
          have hV₁ : (Set.univ ∩ V₁).Nonempty := by
            have hSpos : 0 < S.card := Finset.card_pos.mpr hS_ne
            obtain ⟨a, haA⟩ := Finset.card_pos.mp (by omega : 0 < (A k).card)
            exact ⟨a, Set.mem_univ _, Set.mem_iUnion₂.mpr ⟨a, haA, hxU a⟩⟩
          have hV₂ : (Set.univ ∩ V₂).Nonempty := by
            obtain ⟨b, hbS, hbA⟩ := Finset.exists_of_ssubset
              (lt_of_le_of_ne (hA_sub k) fun h ↦ hfull (congrArg Finset.card h))
            exact ⟨b, Set.mem_univ _,
              Set.mem_iUnion₂.mpr ⟨b, Finset.mem_sdiff.mpr ⟨hbS, hbA⟩, hxU b⟩⟩
          rcases isPreconnected_univ V₁ V₂ (isOpen_biUnion fun a _ ↦ hU_open a)
            (isOpen_biUnion fun a _ ↦ hU_open a) hcov hV₁ hV₂ with ⟨w, _, hw₁, hw₂⟩
          exact Set.disjoint_left.mp hdisj hw₁ hw₂
        have hlt := Finset.card_lt_card (lt_of_le_of_ne (hA_mono k) hne)
        omega
  have hSpos : 0 < S.card := Finset.card_pos.mpr hS_ne
  have hA_full : A (S.card - 1) = S :=
    Finset.eq_of_subset_of_card_le (hA_sub _) (by
      have h1 : min (S.card - 1 + 1) S.card = S.card := by omega
      simpa [h1] using hcard (S.card - 1))
  obtain ⟨a, haS, hya⟩ := Set.mem_iUnion₂.mp (hScov (Set.mem_univ y))
  rw [← Nat.sub_add_cancel hSpos]
  exact hA_grow (S.card - 1) a (hA_full.symm ▸ haS) hya

lemma pow_two_mul_contRep_eq_integral {κ : ℝ} {φ : Lp ℝ 2 M.μ} (hκ : κ ≠ 0)
    (hφ : M.kernelOp φ = κ • φ) (m : ℕ) (x : M.X) :
    κ ^ (2 * (m + 1)) * M.contRep κ φ x =
      ∫ y : M.X, M.iteratedSqKernel m x y * M.contRep κ φ y ∂M.μ := by
  have : IsProbabilityMeasure M.μ := M.hμ_prob
  have : CompactSpace M.X := M.compactSpace
  have h1 : ∀ z : M.X, κ * M.contRep κ φ z = ∫ y, M.K z y * M.contRep κ φ y ∂M.μ := fun z ↦ by
    rw [contRep_apply, mul_inv_cancel_left₀ hκ]
    exact integral_congr_ae (by filter_upwards [M.contRep_ae_eq hκ hφ] with y hy; rw [hy])
  have h2 : ∀ z : M.X, κ ^ 2 * M.contRep κ φ z = ∫ y, M.sqKernel z y * M.contRep κ φ y ∂M.μ := by
    intro z
    have hint : Integrable (Function.uncurry fun u y : M.X ↦
        M.K z u * (M.K u y * M.contRep κ φ y)) (M.μ.prod M.μ) := by
      refine Integrable.of_bound ?_ (|κ|⁻¹ * ‖φ‖) (Filter.Eventually.of_forall fun p ↦ ?_)
      · exact ((M.hK_meas.comp (measurable_const.prodMk measurable_fst)).mul
          (M.hK_meas.mul ((M.continuous_contRep κ φ).measurable.comp measurable_snd))
          ).aestronglyMeasurable
      · simp only [Function.uncurry, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (M.K_nonneg _ _)]
        have hle : M.K z p.1 * M.K p.1 p.2 ≤ 1 := by
          nlinarith [M.K_nonneg z p.1, M.K_le_one z p.1, M.K_nonneg p.1 p.2, M.K_le_one p.1 p.2]
        calc M.K z p.1 * (M.K p.1 p.2 * |M.contRep κ φ p.2|)
            = (M.K z p.1 * M.K p.1 p.2) * |M.contRep κ φ p.2| := by ring
          _ ≤ 1 * (|κ|⁻¹ * ‖φ‖) :=
              mul_le_mul hle (M.abs_contRep_le κ φ p.2) (abs_nonneg _) zero_le_one
          _ = |κ|⁻¹ * ‖φ‖ := one_mul _
    calc κ ^ 2 * M.contRep κ φ z = κ * (κ * M.contRep κ φ z) := by ring
      _ = ∫ u, M.K z u * (κ * M.contRep κ φ u) ∂M.μ := by
          rw [h1 z, ← integral_const_mul]
          exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
      _ = ∫ u, ∫ y, M.K z u * (M.K u y * M.contRep κ φ y) ∂M.μ ∂M.μ := by
          simp_rw [h1, ← integral_const_mul]
      _ = ∫ y, ∫ u, M.K z u * (M.K u y * M.contRep κ φ y) ∂M.μ ∂M.μ :=
          MeasureTheory.integral_integral_swap hint
      _ = ∫ y, M.sqKernel z y * M.contRep κ φ y ∂M.μ :=
          integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
            simp_rw [← mul_assoc, integral_mul_const, sqKernel])
  induction m with
  | zero => simpa using h2 x
  | succ m ih =>
    have hc : Continuous (Function.uncurry fun u y : M.X ↦
        M.iteratedSqKernel m x u * (M.sqKernel u y * M.contRep κ φ y)) :=
      ((M.continuous_iteratedSqKernel m).comp (continuous_const.prodMk continuous_fst)).mul
        (M.continuous_sqKernel.mul ((M.continuous_contRep κ φ).comp continuous_snd))
    have hint : Integrable (Function.uncurry fun u y : M.X ↦
        M.iteratedSqKernel m x u * (M.sqKernel u y * M.contRep κ φ y)) (M.μ.prod M.μ) :=
      hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc κ ^ (2 * (m + 2)) * M.contRep κ φ x
        = κ ^ 2 * (κ ^ (2 * (m + 1)) * M.contRep κ φ x) := by ring
      _ = ∫ u, M.iteratedSqKernel m x u * (κ ^ 2 * M.contRep κ φ u) ∂M.μ := by
          rw [ih, ← integral_const_mul]
          exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
      _ = ∫ u, ∫ y, M.iteratedSqKernel m x u * (M.sqKernel u y * M.contRep κ φ y) ∂M.μ ∂M.μ := by
          simp_rw [h2, ← integral_const_mul]
      _ = ∫ y, ∫ u, M.iteratedSqKernel m x u * (M.sqKernel u y * M.contRep κ φ y) ∂M.μ ∂M.μ :=
          MeasureTheory.integral_integral_swap hint
      _ = ∫ y, M.iteratedSqKernel (m + 1) x y * M.contRep κ φ y ∂M.μ :=
          integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
            simp_rw [← mul_assoc, integral_mul_const, iteratedSqKernel_succ])

end LatentSpaceModel

end Papers.arxiv_2608_11321
