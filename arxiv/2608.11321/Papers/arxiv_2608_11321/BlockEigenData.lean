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

public import Papers.arxiv_2608_11321.SpectralMeasure
public import PaperLib.Analysis.IntegralEquation.HilbertSchmidtNorm
public import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.Prod

/-!
# General Block Eigenvector Data and Hilbert–Schmidt Kernel Truncation

Parameterization of `Q`-orthonormal right eigenbases `BlockEigenData` of `tildeP = P diag(q)`
covering both `MultiClusterModel.blockRightEigenvec` and the explicit two-cluster vectors
`(1, 1)` and `(1, -1)` (even when `b = 0`), together with the tensor Hilbert eigenbasis,
multiset eigenvalue matching, and exact `L²` Hilbert–Schmidt truncation error formula.

All results in this module are proved under standard Lean axioms (`arXiv:2608.11321v1`,
Sections 3, 5, and Appendix A.2).
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2608_11321

/-! ### 1. General `Q`-Orthonormal Block Eigenvector Data -/

/-- A `k`-tuple `(v, τ)` of `Q`-orthonormal right eigenvectors and eigenvalues of
`M.tildeP` that diagonalizes `M.P` (`main.tex`, Sections 3 and Appendix A.2). -/
structure BlockEigenData {d k : ℕ} (M : MultiClusterModel d k) where
  /-- Right eigenvectors `v j` of `M.tildeP`. -/
  v : Fin k → Fin k → ℝ
  /-- Associated real eigenvalues `τ j`. -/
  τ : Fin k → ℝ
  /-- Right eigenvector identity `P̃ v_j = τ_j v_j`. -/
  h_eig : ∀ j : Fin k, M.tildeP *ᵥ v j = τ j • v j
  /-- `Q`-orthonormality `∑ s, q_s v_i(s) v_j(s) = δ_{ij}`. -/
  h_orth : ∀ i j : Fin k, ∑ s : Fin k, M.q s * v i s * v j s = if i = j then 1 else 0
  /-- Spectral expansion `P_{st} = ∑ j, τ_j v_j(s) v_j(t)`. -/
  h_decomp : ∀ s t : Fin k, M.P s t = ∑ j : Fin k, τ j * v j s * v j t

namespace MultiClusterModel

variable {d k : ℕ} (M : MultiClusterModel d k)

/-- Canonical `BlockEigenData` constructed from `M.symmBlockMatrix`. -/
noncomputable def blockEigenData : BlockEigenData M where
  v := M.blockRightEigenvec
  τ := M.blockEigenvalues
  h_eig := M.tildeP_mulVec_blockRightEigenvec
  h_orth := M.blockRightEigenvec_orthonormal
  h_decomp := M.P_eq_sum_blockEigenvalues

lemma blockEigenData_v : M.blockEigenData.v = M.blockRightEigenvec := by rfl

lemma blockEigenData_τ : M.blockEigenData.τ = M.blockEigenvalues := by rfl

end MultiClusterModel

namespace TwoClusterModel

variable {d : ℕ} (M : TwoClusterModel d)

/-- Explicit two-cluster `BlockEigenData` with eigenvectors `(1, 1)` and `(1, -1)` and
eigenvalues `(a + b)/2` and `(a - b)/2`, valid unconditionally including `b = 0`. -/
noncomputable def blockEigenData : BlockEigenData M.toMultiCluster where
  v := ![fun _ ↦ (1 : ℝ), ![1, -1]]
  τ := ![(M.a + M.b) / 2, (M.a - M.b) / 2]
  h_eig j := by
    fin_cases j <;> ext s <;> fin_cases s <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  h_orth i j := by
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]; norm_num
  h_decomp s t := by
    fin_cases s <;> fin_cases t <;> simp [Fin.sum_univ_two] <;> ring

@[simp]
lemma blockEigenData_v_zero (s : Fin 2) : M.blockEigenData.v 0 s = 1 := by
  fin_cases s <;> simp [blockEigenData]

@[simp]
lemma blockEigenData_v_one_zero : M.blockEigenData.v 1 0 = 1 := by
  simp [blockEigenData]

@[simp]
lemma blockEigenData_v_one_one : M.blockEigenData.v 1 1 = -1 := by
  simp [blockEigenData]

@[simp]
lemma blockEigenData_τ_zero : M.blockEigenData.τ 0 = (M.a + M.b) / 2 := by
  simp [blockEigenData]

@[simp]
lemma blockEigenData_τ_one : M.blockEigenData.τ 1 = (M.a - M.b) / 2 := by
  simp [blockEigenData]

end TwoClusterModel

namespace BlockEigenData

variable {d k : ℕ} {M : MultiClusterModel d k} (D : BlockEigenData M)

/-- Eigenvalue pair `D.τ j * M.kernelEigenvalues i` for `(j, i) : Fin k × M.kernelEigenIdx`. -/
noncomputable def eigPair (p : Fin k × M.kernelEigenIdx) : ℝ :=
  D.τ p.1 * M.kernelEigenvalues p.2

lemma eigPair_def : D.eigPair = fun p ↦ D.τ p.1 * M.kernelEigenvalues p.2 := by rfl

@[simp]
lemma eigPair_apply (p : Fin k × M.kernelEigenIdx) :
    D.eigPair p = D.τ p.1 * M.kernelEigenvalues p.2 := by rfl

/-- Tensor `L²` eigenfunction `(x, s) ↦ D.v j s * φ_i(x)` of `M.blockKernelOp`. -/
noncomputable def tensorEigenfun (j : Fin k) (i : M.kernelEigenIdx) :
    Lp ℝ 2 M.latentClusterMeasure :=
  M.tensorLp (D.v j) (M.kernelEigenbasis i)

lemma tensorEigenfun_def :
    D.tensorEigenfun = fun j i ↦ M.tensorLp (D.v j) (M.kernelEigenbasis i) := by rfl

@[simp]
lemma tensorEigenfun_apply (j : Fin k) (i : M.kernelEigenIdx) :
    D.tensorEigenfun j i = M.tensorLp (D.v j) (M.kernelEigenbasis i) := by rfl

/-- Continuous-in-`x` representative `(x, s) ↦ D.v j s * contRep(κ_i, φ_i)(x)`. -/
noncomputable def contEigenfun (p : Fin k × M.kernelEigenIdx) (z : M.X × Fin k) : ℝ :=
  D.v p.1 z.2 * M.contRep (M.kernelEigenvalues p.2) (M.kernelEigenbasis p.2) z.1

lemma contEigenfun_def :
    D.contEigenfun = fun p z ↦
      D.v p.1 z.2 * M.contRep (M.kernelEigenvalues p.2) (M.kernelEigenbasis p.2) z.1 := by rfl

@[simp]
lemma contEigenfun_apply (p : Fin k × M.kernelEigenIdx) (z : M.X × Fin k) :
    D.contEigenfun p z =
      D.v p.1 z.2 * M.contRep (M.kernelEigenvalues p.2) (M.kernelEigenbasis p.2) z.1 := by rfl

lemma measurable_contEigenfun (p : Fin k × M.kernelEigenIdx) :
    Measurable (D.contEigenfun p) := by
  have h1 : Measurable (fun z : M.X × Fin k ↦ D.v p.1 z.2) :=
    (measurable_of_finite (D.v p.1)).comp measurable_snd
  have h2 : Measurable (fun z : M.X × Fin k ↦
      M.contRep (M.kernelEigenvalues p.2) (M.kernelEigenbasis p.2) z.1) :=
    (M.continuous_contRep _ _).measurable.comp measurable_fst
  exact h1.mul h2

lemma abs_contEigenfun_le (p : Fin k × M.kernelEigenIdx) (z : M.X × Fin k) :
    |D.contEigenfun p z| ≤ |D.v p.1 z.2| * |M.kernelEigenvalues p.2|⁻¹ := by
  rw [contEigenfun_apply, abs_mul]
  have h1 := M.abs_contRep_le (M.kernelEigenvalues p.2) (M.kernelEigenbasis p.2) z.1
  rw [M.kernelEigenbasis.orthonormal.1 p.2, mul_one] at h1
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

lemma abs_contEigenfun_le_bound (p : Fin k × M.kernelEigenIdx) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : M.X × Fin k, |D.contEigenfun p z| ≤ C := by
  refine ⟨(∑ s : Fin k, |D.v p.1 s|) * |M.kernelEigenvalues p.2|⁻¹, by positivity, fun z ↦ ?_⟩
  refine (D.abs_contEigenfun_le p z).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact Finset.single_le_sum (f := fun s ↦ |D.v p.1 s|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ z.2)

lemma blockKernelOp_tensorEigenfun (j : Fin k) (i : M.kernelEigenIdx) :
    M.blockKernelOp (D.tensorEigenfun j i) =
      D.eigPair (j, i) • D.tensorEigenfun j i := by
  have h1 := M.blockKernelOp_tensorLp (D.v j) (M.kernelEigenbasis i)
  rw [D.h_eig j, M.kernelOp_kernelEigenbasis i] at h1
  apply Lp.ext
  have h2 : (M.blockKernelOp (D.tensorEigenfun j i) : M.X × Fin k → ℝ) =
      (M.tensorLp (D.τ j • D.v j) (M.kernelEigenvalues i • M.kernelEigenbasis i) :
        M.X × Fin k → ℝ) := by
    rw [tensorEigenfun_apply]
    exact congrArg (fun g : Lp ℝ 2 M.latentClusterMeasure ↦ (g : M.X × Fin k → ℝ)) h1
  have hae_fst : ∀ᵐ z : M.X × Fin k ∂M.latentClusterMeasure,
      ((M.kernelEigenvalues i • M.kernelEigenbasis i : Lp ℝ 2 M.μ) : M.X → ℝ) z.1 =
        (M.kernelEigenvalues i • (M.kernelEigenbasis i : M.X → ℝ)) z.1 := by
    have : IsProbabilityMeasure M.μ := M.hμ_prob
    have : IsProbabilityMeasure M.clusterMeasure := M.isProbabilityMeasure_clusterMeasure
    rw [M.latentClusterMeasure_def]
    exact Measure.quasiMeasurePreserving_fst.ae
      (Lp.coeFn_smul (M.kernelEigenvalues i) (M.kernelEigenbasis i))
  filter_upwards [M.coeFn_tensorLp (D.τ j • D.v j) (M.kernelEigenvalues i • M.kernelEigenbasis i),
    Lp.coeFn_smul (D.eigPair (j, i)) (D.tensorEigenfun j i),
    M.coeFn_tensorLp (D.v j) (M.kernelEigenbasis i), hae_fst] with p hp1 hp2 hp3 hp4
  rw [congrFun h2 p, hp1, hp2]
  simp only [Pi.smul_apply, smul_eq_mul, tensorEigenfun_apply]
  rw [hp3, hp4]
  simp only [Pi.smul_apply, smul_eq_mul, eigPair_apply]
  ring

private lemma orthonormal_tensorEigenfun :
    Orthonormal ℝ (fun p : Fin k × M.kernelEigenIdx ↦ D.tensorEigenfun p.1 p.2) := by
  classical
  rw [orthonormal_iff_ite]
  intro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
  rw [tensorEigenfun_apply, tensorEigenfun_apply, M.inner_tensorLp, D.h_orth j₁ j₂,
    orthonormal_iff_ite.mp M.kernelEigenbasis.orthonormal i₁ i₂]
  by_cases hj : j₁ = j₂ <;> by_cases hi : i₁ = i₂ <;> simp [hj, hi]

private noncomputable def clusterVec (j : Fin k) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun s ↦ √(M.q s) * D.v j s)

private lemma orthonormal_clusterVec : Orthonormal ℝ D.clusterVec := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [PiLp.inner_apply, ← D.h_orth i j]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [clusterVec, RCLike.inner_apply, conj_trivial]
  have hsq : √(M.q s) * √(M.q s) = M.q s := Real.mul_self_sqrt (M.q_nonneg s)
  linear_combination D.v i s * D.v j s * hsq

private lemma span_clusterVec_eq_top :
    Submodule.span ℝ (Set.range D.clusterVec) = ⊤ := by
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [finrank_span_eq_card D.orthonormal_clusterVec.linearIndependent,
    finrank_euclideanSpace_fin, Fintype.card_fin]

/-- The `Q`-orthonormal right eigenvectors `D.v` push to an orthonormal eigenbasis of
`M.symmBlockMatrix` on `EuclideanSpace ℝ (Fin k)`. -/
private noncomputable def clusterBasis : OrthonormalBasis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)) :=
  OrthonormalBasis.mk D.orthonormal_clusterVec D.span_clusterVec_eq_top.ge

private lemma clusterBasis_apply (j : Fin k) : D.clusterBasis j = D.clusterVec j := by
  simp [clusterBasis]

private lemma symmBlockMatrix_toEuclideanLin_clusterBasis (j : Fin k) :
    M.symmBlockMatrix.toEuclideanLin (D.clusterBasis j) = D.τ j • D.clusterBasis j := by
  rw [D.clusterBasis_apply]
  apply PiLp.ext
  intro s
  have heig := congrFun (D.h_eig j) s
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    MultiClusterModel.symmBlockMatrix_apply, clusterVec, Pi.smul_apply, smul_eq_mul,
    MultiClusterModel.tildeP_apply] at heig ⊢
  calc ∑ t : Fin k, √(M.q s) * M.P s t * √(M.q t) * (√(M.q t) * D.v j t)
      = √(M.q s) * ∑ t : Fin k, M.P s t * M.q t * D.v j t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hsq : √(M.q t) * √(M.q t) = M.q t := Real.mul_self_sqrt (M.q_nonneg t)
        linear_combination (√(M.q s) * M.P s t * D.v j t) * hsq
    _ = √(M.q s) * (D.τ j * D.v j s) := by rw [heig]
    _ = D.τ j * (√(M.q s) * D.v j s) := by ring

/-- Multiset of eigenvalues `D.τ` equals the multiset of canonical `M.blockEigenvalues`. -/
theorem tau_multiset_eq :
    Finset.univ.val.map D.τ = Finset.univ.val.map M.blockEigenvalues := by
  have hchar_symm : M.symmBlockMatrix.charpoly = M.symmBlockMatrix.toEuclideanLin.charpoly := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    have hto := LinearMap.toMatrix_toLin (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin k) ℝ).toBasis M.symmBlockMatrix
    have hcp := LinearMap.charpoly_toMatrix
      (Matrix.toLin (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin k) ℝ).toBasis M.symmBlockMatrix)
      (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
    rw [hto] at hcp
    exact hcp
  have htoMat : LinearMap.toMatrix D.clusterBasis.toBasis D.clusterBasis.toBasis
      M.symmBlockMatrix.toEuclideanLin = Matrix.diagonal D.τ := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      D.symmBlockMatrix_toEuclideanLin_clusterBasis j, OrthonormalBasis.coe_toBasis_repr_apply,
      map_smul, OrthonormalBasis.repr_self]
    by_cases hij : i = j <;> simp [EuclideanSpace.single, hij]
  have hchar_diag : (Matrix.diagonal D.τ).charpoly = M.symmBlockMatrix.charpoly := by
    rw [← htoMat, LinearMap.charpoly_toMatrix, hchar_symm]
  have hroots_diag : (Matrix.diagonal D.τ).charpoly.roots = Finset.univ.val.map D.τ := by
    rw [Matrix.charpoly_diagonal]
    have hne : (∏ j : Fin k, (Polynomial.X - Polynomial.C (D.τ j))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ Polynomial.X_sub_C_ne_zero _
    rw [Polynomial.roots_prod _ _ hne]
    simp [Polynomial.roots_X_sub_C]
  have hroots_herm := M.symmBlockMatrix_isHermitian.roots_charpoly_eq_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, Function.id_comp,
    ← MultiClusterModel.blockEigenvalues_apply] at hroots_herm
  rw [← hroots_diag, hchar_diag, hroots_herm]

private lemma exists_equiv_of_multiset_map_eq {α : Type*} [LinearOrder α]
    {m : ℕ} {f g : Fin m → α} (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ e : Fin m ≃ Fin m, ∀ j : Fin m, f j = g (e j) := by
  let σ := Tuple.sort f
  let τ := Tuple.sort g
  have hcoe_ofFn : ∀ h' : Fin m → α, (List.ofFn h' : Multiset α) = Finset.univ.val.map h' := by
    intro h'
    rw [List.ofFn_eq_map, Fin.univ_def, Multiset.map_coe]
  have hmap_equiv : ∀ (h' : Fin m → α) (e : Equiv.Perm (Fin m)),
      Finset.univ.val.map (h' ∘ e) = Finset.univ.val.map h' := by
    intro h' e
    rw [← Multiset.map_map, show Finset.univ.val.map (⇑e) = Finset.univ.val from by simp]
  have hperm : (List.ofFn (f ∘ σ)).Perm (List.ofFn (g ∘ τ)) := by
    rw [← Multiset.coe_eq_coe, hcoe_ofFn, hcoe_ofFn, hmap_equiv f σ, hmap_equiv g τ, h]
  have hp1 : List.Pairwise (· ≤ ·) (List.ofFn (f ∘ σ)) :=
    List.pairwise_ofFn.mpr fun _ _ hij ↦ Tuple.monotone_sort f hij.le
  have hp2 : List.Pairwise (· ≤ ·) (List.ofFn (g ∘ τ)) :=
    List.pairwise_ofFn.mpr fun _ _ hij ↦ Tuple.monotone_sort g hij.le
  have heq : List.ofFn (f ∘ σ) = List.ofFn (g ∘ τ) :=
    List.Perm.eq_of_pairwise' hp1 hp2 hperm
  refine ⟨σ.symm.trans τ, fun j ↦ ?_⟩
  have hpt := congrArg (fun l : List α ↦ l[(σ.symm j : ℕ)]?) heq
  simpa [σ, τ] using hpt

lemma exists_equiv_tau_eq :
    ∃ e : Fin k ≃ Fin k, ∀ j : Fin k, D.τ j = M.blockEigenvalues (e j) :=
  exists_equiv_of_multiset_map_eq D.tau_multiset_eq

private lemma integrable_latentClusterMeasure_iff (M : MultiClusterModel d k)
    {f : M.X × Fin k → ℝ} :
    Integrable f M.latentClusterMeasure ↔ Integrable f (M.μ.prod M.clusterMeasure) := by
  rw [M.latentClusterMeasure_def]

private lemma memLp_slice (M : MultiClusterModel d k)
    (g : Lp ℝ 2 M.latentClusterMeasure) (s : Fin k) :
    MemLp (fun x : M.X ↦ (g : M.X × Fin k → ℝ) (x, s)) 2 M.μ := by
  have : IsProbabilityMeasure M.μ := M.hμ_prob
  have : IsProbabilityMeasure M.clusterMeasure := M.isProbabilityMeasure_clusterMeasure
  let gf : M.X × Fin k → ℝ := fun p ↦ (g : M.X × Fin k → ℝ) p
  have hg : MemLp gf 2 (M.μ.prod M.clusterMeasure) := by
    have hf : MemLp gf 2 M.latentClusterMeasure := Lp.memLp g
    rwa [M.latentClusterMeasure_def] at hf
  let g₀ : M.X × Fin k → ℝ := hg.aestronglyMeasurable.mk gf
  have hmk_meas : StronglyMeasurable g₀ := hg.aestronglyMeasurable.stronglyMeasurable_mk
  have hmk_ae : gf =ᵐ[M.μ.prod M.clusterMeasure] g₀ := hg.aestronglyMeasurable.ae_eq_mk
  have hswap : ∀ᵐ t ∂M.clusterMeasure, ∀ᵐ x ∂M.μ, gf (x, t) = g₀ (x, t) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := M.clusterMeasure)
        (ν := M.μ)).quasiMeasurePreserving.ae hmk_ae)
  have hslice_ae : (fun x : M.X ↦ gf (x, s)) =ᵐ[M.μ] fun x ↦ g₀ (x, s) := by
    by_contra hnot
    have hzero : M.clusterMeasure {s} = 0 :=
      measure_mono_null (fun t ht ↦ by simp only [Set.mem_singleton_iff] at ht; rwa [ht])
        (ae_iff.mp hswap)
    rw [M.clusterMeasure_singleton s] at hzero
    exact (ENNReal.ofReal_pos.mpr (M.hq_pos s)).ne' hzero
  have hm_slice : AEStronglyMeasurable (fun x : M.X ↦ gf (x, s)) M.μ :=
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
  have heq_s : ∫⁻ x, ‖gf (x, s)‖ₑ ^ (2 : ℝ) ∂M.μ =
      ∫⁻ x, ‖g₀ (x, s)‖ₑ ^ (2 : ℝ) ∂M.μ :=
    lintegral_congr_ae (hslice_ae.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
  exact heq_s.symm ▸ hfin₀

private lemma orthogonal_span_tensorEigenfun_eq_bot :
    (Submodule.span ℝ (Set.range fun p : Fin k × M.kernelEigenIdx ↦
      D.tensorEigenfun p.1 p.2))ᗮ = ⊥ := by
  have : IsProbabilityMeasure M.μ := M.hμ_prob
  have : IsProbabilityMeasure M.clusterMeasure := M.isProbabilityMeasure_clusterMeasure
  rw [Submodule.eq_bot_iff]
  intro g hg
  let gf : M.X × Fin k → ℝ := fun p ↦ (g : M.X × Fin k → ℝ) p
  let gs : Fin k → Lp ℝ 2 M.μ := fun s ↦
    (memLp_slice M g s).toLp (fun x ↦ gf (x, s))
  have hgs_zero : ∀ s : Fin k, gs s = 0 := by
    have hcoeff : ∀ i s, ⟪M.kernelEigenbasis i, gs s⟫_ℝ = 0 := by
      intro i
      let w : EuclideanSpace ℝ (Fin k) :=
        WithLp.toLp 2 (fun s ↦ √(M.q s) * ⟪M.kernelEigenbasis i, gs s⟫_ℝ)
      have hw_orth : ∀ j : Fin k, ⟪D.clusterBasis j, w⟫_ℝ = 0 := by
        intro j
        have h0 : ⟪D.tensorEigenfun j i, g⟫_ℝ = 0 := by
          rw [real_inner_comm]
          exact (Submodule.mem_orthogonal' _ g).mp hg _ (Submodule.subset_span ⟨(j, i), rfl⟩)
        rw [L2.inner_def] at h0
        have hint : Integrable (fun p : M.X × Fin k ↦
            D.v j p.2 * (M.kernelEigenbasis i : M.X → ℝ) p.1 * gf p)
            (M.μ.prod M.clusterMeasure) := by
          refine (integrable_latentClusterMeasure_iff M).mp ?_
          refine ((Lp.memLp (D.tensorEigenfun j i)).integrable_mul (Lp.memLp g)).congr ?_
          rw [tensorEigenfun_apply]
          filter_upwards [M.coeFn_tensorLp (D.v j) (M.kernelEigenbasis i)] with p hp
          simp only [Pi.mul_apply, gf]; rw [hp]
        have hsum : ∫ p, ⟪(D.tensorEigenfun j i : M.X × Fin k → ℝ) p,
            gf p⟫_ℝ ∂M.latentClusterMeasure =
            ∑ s : Fin k, M.q s * D.v j s * ⟪M.kernelEigenbasis i, gs s⟫_ℝ := by
          have heq1 : ∫ p, ⟪(D.tensorEigenfun j i : M.X × Fin k → ℝ) p,
              gf p⟫_ℝ ∂M.latentClusterMeasure =
              ∫ p, D.v j p.2 * (M.kernelEigenbasis i : M.X → ℝ) p.1 *
                gf p ∂M.latentClusterMeasure := by
            refine integral_congr_ae ?_
            rw [tensorEigenfun_apply]
            filter_upwards [M.coeFn_tensorLp (D.v j) (M.kernelEigenbasis i)] with p hp
            simp only [RCLike.inner_apply, conj_trivial]; rw [hp]; ring
          have heq : ∫ p, D.v j p.2 * (M.kernelEigenbasis i : M.X → ℝ) p.1 *
              gf p ∂M.latentClusterMeasure =
              ∫ p, D.v j p.2 * (M.kernelEigenbasis i : M.X → ℝ) p.1 *
                gf p ∂(M.μ.prod M.clusterMeasure) := by
            rw [M.latentClusterMeasure_def]
          rw [heq1, heq, integral_prod_symm _ hint, M.integral_clusterMeasure]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          simp only [smul_eq_mul, L2.inner_def, mul_assoc, ← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [(memLp_slice M g s).coeFn_toLp] with x hx
          have hx' : (gs s : M.X → ℝ) x = gf (x, s) := hx
          simp only [RCLike.inner_apply, conj_trivial, hx']; ring
        rw [hsum] at h0
        rw [D.clusterBasis_apply, PiLp.inner_apply, ← h0]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [w, clusterVec, RCLike.inner_apply, conj_trivial]
        have hsq : √(M.q s) * √(M.q s) = M.q s := Real.mul_self_sqrt (M.q_nonneg s)
        linear_combination D.v j s * ⟪M.kernelEigenbasis i, gs s⟫_ℝ * hsq
      have hw0 : w = 0 := D.clusterBasis.repr.injective
        (by ext j; simpa [OrthonormalBasis.repr_apply_apply] using hw_orth j)
      intro s
      have hs := congrFun (congrArg WithLp.ofLp hw0) s
      simp only [w] at hs
      exact (mul_eq_zero.mp hs).resolve_left (Real.sqrt_pos.mpr (M.hq_pos s)).ne'
    intro s
    exact M.kernelEigenbasis.repr.injective
      (by ext i; simpa [HilbertBasis.repr_apply_apply] using hcoeff i s)
  have hnorm0 : ‖g‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hint : Integrable (fun p : M.X × Fin k ↦ ⟪gf p, gf p⟫_ℝ) (M.μ.prod M.clusterMeasure) := by
      refine (integrable_latentClusterMeasure_iff M).mp ?_
      exact ((Lp.memLp g).integrable_mul (Lp.memLp g)).congr
        (Filter.Eventually.of_forall fun p ↦ by
          simp only [Pi.mul_apply, RCLike.inner_apply, conj_trivial, gf])
    have heq_int : ∫ p, ⟪(g : M.X × Fin k → ℝ) p, (g : M.X × Fin k → ℝ) p⟫_ℝ
        ∂M.latentClusterMeasure =
        ∫ p, ⟪gf p, gf p⟫_ℝ ∂(M.μ.prod M.clusterMeasure) := by
      change ∫ p, ⟪gf p, gf p⟫_ℝ ∂M.latentClusterMeasure =
        ∫ p, ⟪gf p, gf p⟫_ℝ ∂(M.μ.prod M.clusterMeasure)
      rw [M.latentClusterMeasure_def]
    rw [heq_int, integral_prod_symm _ hint, M.integral_clusterMeasure]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hgs0 : (fun x : M.X ↦ gf (x, s)) =ᵐ[M.μ] 0 := by
      filter_upwards [(memLp_slice M g s).coeFn_toLp,
        hgs_zero s ▸ Lp.coeFn_zero ℝ 2 M.μ] with x h1 h2
      exact h1.symm.trans h2
    have hint0 : ∫ x, ⟪gf (x, s), gf (x, s)⟫_ℝ ∂M.μ = 0 := by
      calc _ = ∫ _ : M.X, (0 : ℝ) ∂M.μ :=
            integral_congr_ae (by filter_upwards [hgs0] with x hx; simp [hx])
        _ = 0 := by simp
    rw [hint0, smul_zero]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)

/-- Orthonormal Hilbert basis of tensor eigenfunctions associated with `D : BlockEigenData M`. -/
noncomputable def blockEigenbasis :
    HilbertBasis (Fin k × M.kernelEigenIdx) ℝ (Lp ℝ 2 M.latentClusterMeasure) :=
  HilbertBasis.mkOfOrthogonalEqBot D.orthonormal_tensorEigenfun
    D.orthogonal_span_tensorEigenfun_eq_bot

lemma blockEigenbasis_apply (p : Fin k × M.kernelEigenIdx) :
    D.blockEigenbasis p = D.tensorEigenfun p.1 p.2 :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot D.orthonormal_tensorEigenfun
    D.orthogonal_span_tensorEigenfun_eq_bot) p

lemma blockKernelOp_blockEigenbasis (p : Fin k × M.kernelEigenIdx) :
    M.blockKernelOp (D.blockEigenbasis p) = D.eigPair p • D.blockEigenbasis p := by
  rw [D.blockEigenbasis_apply]; exact D.blockKernelOp_tensorEigenfun p.1 p.2

lemma contEigenfun_ae_eq {p : Fin k × M.kernelEigenIdx} (hp : M.kernelEigenvalues p.2 ≠ 0) :
    D.contEigenfun p =ᵐ[M.latentClusterMeasure] D.tensorEigenfun p.1 p.2 := by
  have : IsProbabilityMeasure M.μ := M.hμ_prob
  have : IsProbabilityMeasure M.clusterMeasure := M.isProbabilityMeasure_clusterMeasure
  have hae : ∀ᵐ z : M.X × Fin k ∂M.latentClusterMeasure,
      M.contRep (M.kernelEigenvalues p.2) (M.kernelEigenbasis p.2) z.1 =
        (M.kernelEigenbasis p.2 : M.X → ℝ) z.1 := by
    rw [M.latentClusterMeasure_def]
    exact Measure.quasiMeasurePreserving_fst.ae
      (M.contRep_ae_eq hp (M.kernelOp_kernelEigenbasis p.2))
  filter_upwards [hae, M.coeFn_tensorLp (D.v p.1) (M.kernelEigenbasis p.2)] with z hz1 hz2
  rw [contEigenfun_apply, hz1, ← hz2]; rfl

/-! ### 2. Hilbert–Schmidt Norm and Truncated Kernel Energy -/

lemma countable_eigenIdx (M : MultiClusterModel d k) : Countable (Fin k × M.kernelEigenIdx) := by
  have : Countable M.kernelEigenIdx := M.countable_kernelEigenIdx
  infer_instance

lemma separableSpace_L2 (M : MultiClusterModel d k) :
    TopologicalSpace.SeparableSpace (Lp ℝ 2 M.latentClusterMeasure) := by
  have : IsProbabilityMeasure M.latentClusterMeasure := M.isProbabilityMeasure_latentClusterMeasure
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  infer_instance

private lemma hilbertSchmidtEnergy_blockKernelOp_ne_top :
    M.blockKernelOp.hilbertSchmidtEnergy D.blockEigenbasis ≠ ⊤ := by
  have : IsProbabilityMeasure M.latentClusterMeasure := M.isProbabilityMeasure_latentClusterMeasure
  have : Countable (Fin k × M.kernelEigenIdx) := countable_eigenIdx M
  rw [M.blockKernelOp_def,
    hilbertSchmidtEnergy_hilbertSchmidtIntegralCLM_eq D.blockEigenbasis M.blockKernelLp]
  exact ENNReal.ofReal_ne_top

lemma summable_sq_eigPair :
    Summable fun p : Fin k × M.kernelEigenIdx ↦ (D.eigPair p) ^ 2 :=
  (ContinuousLinearMap.sq_hilbertSchmidtNorm_eq_tsum_sq_of_eigenbasis D.blockEigenbasis
    (lam := D.eigPair) D.blockKernelOp_blockEigenbasis
    D.hilbertSchmidtEnergy_blockKernelOp_ne_top).1

lemma tsum_sq_eigPair_eq :
    (∑' p : Fin k × M.kernelEigenIdx, (D.eigPair p) ^ 2) = ‖M.blockKernelLp‖ ^ 2 := by
  have : IsProbabilityMeasure M.latentClusterMeasure := M.isProbabilityMeasure_latentClusterMeasure
  have : TopologicalSpace.SeparableSpace (Lp ℝ 2 M.latentClusterMeasure) := separableSpace_L2 M
  have hsq := (ContinuousLinearMap.sq_hilbertSchmidtNorm_eq_tsum_sq_of_eigenbasis D.blockEigenbasis
    (lam := D.eigPair) D.blockKernelOp_blockEigenbasis
    D.hilbertSchmidtEnergy_blockKernelOp_ne_top).2
  rw [← hsq, M.blockKernelOp_def, hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_eq]

lemma finite_eigPair_mem {B : Set ℝ} (h0 : (0 : ℝ) ∉ closure B) :
    Set.Finite {p : Fin k × M.kernelEigenIdx | D.eigPair p ∈ B} := by
  obtain ⟨e, he⟩ := D.exists_equiv_tau_eq
  let φ : (Fin k × M.kernelEigenIdx) ≃ (Fin k × M.kernelEigenIdx) :=
    Equiv.prodCongr e (Equiv.refl _)
  have hsub : {p : Fin k × M.kernelEigenIdx | D.eigPair p ∈ B} =
      φ ⁻¹' {q | M.blockEigenvaluePair q ∈ B} := by
    ext ⟨j, i⟩
    simp [φ, eigPair_apply, MultiClusterModel.blockEigenvaluePair_apply, he j]
  rw [hsub]
  exact (M.finite_blockEigenvaluePair_mem h0).preimage φ.injective.injOn

lemma card_filter_eigPair_eq_spectralCount {B : Set ℝ} (hB : MeasurableSet B)
    (h0 : (0 : ℝ) ∉ closure B) :
    (D.finite_eigPair_mem h0).toFinset.card = M.spectralCount B := by
  classical
  obtain ⟨e, he⟩ := D.exists_equiv_tau_eq
  let φ : (Fin k × M.kernelEigenIdx) ≃ (Fin k × M.kernelEigenIdx) :=
    Equiv.prodCongr e (Equiv.refl _)
  have hcard : (D.finite_eigPair_mem h0).toFinset.card =
      (M.finite_blockEigenvaluePair_mem h0).toFinset.card := by
    refine Finset.card_bij (fun p _ ↦ φ p) (fun p hp ↦ ?_)
      (fun _ _ _ _ h ↦ φ.injective h) (fun q hq ↦ ⟨φ.symm q, ?_, φ.apply_symm_apply q⟩)
    · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hp ⊢
      simpa [φ, eigPair_apply, MultiClusterModel.blockEigenvaluePair_apply, he p.1] using hp
    · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hq ⊢
      have hq' := hq
      have hfst : (φ (φ.symm q)).1 = q.1 := by simp [φ]
      have hsnd : (φ (φ.symm q)).2 = q.2 := by simp [φ]
      rw [eigPair_apply, he, show e (φ.symm q).1 = q.1 from hfst,
        show (φ.symm q).2 = q.2 from hsnd, ← MultiClusterModel.blockEigenvaluePair_apply]
      exact hq'
  rw [hcard, M.spectralCount_eq_card hB h0]

/-- Finite rank-`|S|` kernel approximation `∑_{p ∈ S} λ_p Ψ_p(z₁) Ψ_p(z₂)`. -/
noncomputable def truncKernel (S : Finset (Fin k × M.kernelEigenIdx))
    (z₁ z₂ : M.X × Fin k) : ℝ :=
  ∑ p ∈ S, D.eigPair p * D.contEigenfun p z₁ * D.contEigenfun p z₂

lemma truncKernel_def (S : Finset (Fin k × M.kernelEigenIdx)) :
    D.truncKernel S = fun z₁ z₂ ↦
      ∑ p ∈ S, D.eigPair p * D.contEigenfun p z₁ * D.contEigenfun p z₂ := by rfl

@[simp]
lemma truncKernel_apply (S : Finset (Fin k × M.kernelEigenIdx)) (z₁ z₂ : M.X × Fin k) :
    D.truncKernel S z₁ z₂ =
      ∑ p ∈ S, D.eigPair p * D.contEigenfun p z₁ * D.contEigenfun p z₂ := by rfl

/-- Residual kernel `𝒜(z₁, z₂) - ∑_{p ∈ S} λ_p Ψ_p(z₁) Ψ_p(z₂)`. -/
noncomputable def truncErr (S : Finset (Fin k × M.kernelEigenIdx))
    (z₁ z₂ : M.X × Fin k) : ℝ :=
  M.blockKernel z₁ z₂ - D.truncKernel S z₁ z₂

lemma truncErr_def (S : Finset (Fin k × M.kernelEigenIdx)) :
    D.truncErr S = fun z₁ z₂ ↦ M.blockKernel z₁ z₂ - D.truncKernel S z₁ z₂ := by rfl

@[simp]
lemma truncErr_apply (S : Finset (Fin k × M.kernelEigenIdx)) (z₁ z₂ : M.X × Fin k) :
    D.truncErr S z₁ z₂ = M.blockKernel z₁ z₂ - D.truncKernel S z₁ z₂ := by rfl

lemma measurable_truncKernel (S : Finset (Fin k × M.kernelEigenIdx)) :
    Measurable (Function.uncurry (D.truncKernel S)) := by
  simp only [truncKernel_def]
  refine Finset.measurable_sum S fun p _ ↦ ?_
  exact (measurable_const.mul ((D.measurable_contEigenfun p).comp measurable_fst)).mul
    ((D.measurable_contEigenfun p).comp measurable_snd)

lemma measurable_truncErr (S : Finset (Fin k × M.kernelEigenIdx)) :
    Measurable (Function.uncurry (D.truncErr S)) :=
  M.measurable_blockKernel.sub (D.measurable_truncKernel S)

lemma abs_truncKernel_le_bound (S : Finset (Fin k × M.kernelEigenIdx)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z₁ z₂ : M.X × Fin k, |D.truncKernel S z₁ z₂| ≤ C := by
  choose B hB_nn hB using fun p : Fin k × M.kernelEigenIdx ↦ D.abs_contEigenfun_le_bound p
  refine ⟨∑ p ∈ S, |D.eigPair p| * (B p * B p),
    Finset.sum_nonneg fun p _ ↦ mul_nonneg (abs_nonneg _) (mul_nonneg (hB_nn p) (hB_nn p)),
    fun z₁ z₂ ↦ ?_⟩
  rw [truncKernel_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  rw [mul_assoc, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hB p z₁) (hB p z₂) (abs_nonneg _) (hB_nn p)) (abs_nonneg _)

lemma abs_truncErr_le_bound (S : Finset (Fin k × M.kernelEigenIdx)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z₁ z₂ : M.X × Fin k, |D.truncErr S z₁ z₂| ≤ C := by
  obtain ⟨C, hC_nn, hC⟩ := D.abs_truncKernel_le_bound S
  refine ⟨1 + C, by positivity, fun z₁ z₂ ↦ ?_⟩
  rw [truncErr_apply]
  calc |M.blockKernel z₁ z₂ - D.truncKernel S z₁ z₂|
      ≤ |M.blockKernel z₁ z₂| + |D.truncKernel S z₁ z₂| := abs_sub _ _
    _ ≤ 1 + C := by
        refine add_le_add ?_ (hC z₁ z₂)
        rw [abs_of_nonneg (M.blockKernel_nonneg _ _)]
        exact M.blockKernel_le_one _ _

/-- Exact `L²((X × Fin k)², (μ ⊗ Q)²)` truncation error identity:
`∫∫ (𝒜(z₁, z₂) - ∑_{p ∈ S} λ_p Ψ_p(z₁) Ψ_p(z₂))² = ∑' p, λ_p² - ∑_{p ∈ S} λ_p²`. -/
theorem integral_truncErr_sq {S : Finset (Fin k × M.kernelEigenIdx)}
    (hS : ∀ p ∈ S, M.kernelEigenvalues p.2 ≠ 0) :
    ∫ z : (M.X × Fin k) × (M.X × Fin k), (D.truncErr S z.1 z.2) ^ 2
        ∂(M.latentClusterMeasure.prod M.latentClusterMeasure) =
      (∑' p : Fin k × M.kernelEigenIdx, (D.eigPair p) ^ 2) - ∑ p ∈ S, (D.eigPair p) ^ 2 := by
  classical
  have : IsProbabilityMeasure M.latentClusterMeasure := M.isProbabilityMeasure_latentClusterMeasure
  have hsq_K : ∫ z : (M.X × Fin k) × (M.X × Fin k), (M.blockKernel z.1 z.2) ^ 2
      ∂(M.latentClusterMeasure.prod M.latentClusterMeasure) =
      ∑' p : Fin k × M.kernelEigenIdx, (D.eigPair p) ^ 2 := by
    rw [D.tsum_sq_eigPair_eq, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [M.coeFn_blockKernelLp] with z hz
    simp only [RCLike.inner_apply, conj_trivial, hz, Function.uncurry, sq]
  have hint_prod : ∀ p : Fin k × M.kernelEigenIdx,
      Integrable (fun z : (M.X × Fin k) × (M.X × Fin k) ↦
        M.blockKernel z.1 z.2 * D.contEigenfun p z.1 * D.contEigenfun p z.2)
        (M.latentClusterMeasure.prod M.latentClusterMeasure) := fun p ↦ by
    obtain ⟨B, hB_nn, hB⟩ := D.abs_contEigenfun_le_bound p
    refine Integrable.of_bound ?_ (B * B) (Filter.Eventually.of_forall fun z ↦ ?_)
    · exact ((M.measurable_blockKernel.mul
        ((D.measurable_contEigenfun p).comp measurable_fst)).mul
        ((D.measurable_contEigenfun p).comp measurable_snd)).aestronglyMeasurable
    · simp only [Real.norm_eq_abs, abs_mul]
      have hK1 : |M.blockKernel z.1 z.2| ≤ 1 := by
        rw [abs_of_nonneg (M.blockKernel_nonneg _ _)]
        exact M.blockKernel_le_one _ _
      calc |M.blockKernel z.1 z.2| * |D.contEigenfun p z.1| * |D.contEigenfun p z.2|
          ≤ 1 * B * B := by
            gcongr
            · exact hB z.1
            · exact hB z.2
        _ = B * B := by ring
  have hcross_p : ∀ p ∈ S,
      ∫ z : (M.X × Fin k) × (M.X × Fin k),
          D.eigPair p * D.contEigenfun p z.1 * D.contEigenfun p z.2 * M.blockKernel z.1 z.2
          ∂(M.latentClusterMeasure.prod M.latentClusterMeasure) = (D.eigPair p) ^ 2 := by
    intro p hp
    let Ψ := D.tensorEigenfun p.1 p.2
    have hmul : (fun z : (M.X × Fin k) × (M.X × Fin k) ↦
          D.eigPair p * D.contEigenfun p z.1 * D.contEigenfun p z.2 * M.blockKernel z.1 z.2) =
        fun z ↦ D.eigPair p *
          (M.blockKernel z.1 z.2 * D.contEigenfun p z.1 * D.contEigenfun p z.2) := by
      ext z; ring
    rw [hmul, integral_const_mul]
    have hae1 : (fun z : (M.X × Fin k) × (M.X × Fin k) ↦
          M.blockKernel z.1 z.2 * D.contEigenfun p z.1 * D.contEigenfun p z.2) =ᵐ[
          M.latentClusterMeasure.prod M.latentClusterMeasure]
        fun z ↦ starRingEnd ℝ (Ψ z.1) * M.blockKernelLp z * Ψ z.2 := by
      filter_upwards [M.coeFn_blockKernelLp,
        Measure.quasiMeasurePreserving_fst.ae_eq_comp (D.contEigenfun_ae_eq (hS p hp)),
        Measure.quasiMeasurePreserving_snd.ae_eq_comp (D.contEigenfun_ae_eq (hS p hp))]
        with z hzK hz1 hz2
      simp only [Function.comp_apply, starRingEnd_apply, star_trivial, Function.uncurry]
        at hzK hz1 hz2 ⊢
      rw [hzK, hz1, hz2]
      ring
    rw [integral_congr_ae hae1, ← inner_hilbertSchmidtIntegralCLM_right, ← M.blockKernelOp_def,
      show M.blockKernelOp Ψ = D.eigPair p • Ψ from D.blockKernelOp_tensorEigenfun p.1 p.2,
      real_inner_smul_right, real_inner_self_eq_norm_sq,
      show ‖Ψ‖ = 1 from D.orthonormal_tensorEigenfun.1 (p.1, p.2), one_pow, mul_one, ← sq]
  have hcross : ∫ z : (M.X × Fin k) × (M.X × Fin k),
      M.blockKernel z.1 z.2 * D.truncKernel S z.1 z.2
      ∂(M.latentClusterMeasure.prod M.latentClusterMeasure) =
      ∑ p ∈ S, (D.eigPair p) ^ 2 := by
    have hfun : (fun z : (M.X × Fin k) × (M.X × Fin k) ↦
          M.blockKernel z.1 z.2 * D.truncKernel S z.1 z.2) =
        fun z ↦ ∑ p ∈ S,
          D.eigPair p * D.contEigenfun p z.1 * D.contEigenfun p z.2 * M.blockKernel z.1 z.2 := by
      ext z
      rw [truncKernel_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfun, integral_finsetSum]
    · exact Finset.sum_congr rfl hcross_p
    · intro p _
      have heq : (fun z : (M.X × Fin k) × (M.X × Fin k) ↦
            D.eigPair p * D.contEigenfun p z.1 * D.contEigenfun p z.2 * M.blockKernel z.1 z.2) =
          fun z ↦ D.eigPair p *
            (M.blockKernel z.1 z.2 * D.contEigenfun p z.1 * D.contEigenfun p z.2) := by
        ext z; ring
      rw [heq]
      exact (hint_prod p).const_mul _
  have hint_pair : ∀ p q : Fin k × M.kernelEigenIdx,
      Integrable (fun z : (M.X × Fin k) × (M.X × Fin k) ↦
        (D.eigPair p * D.eigPair q) *
          ((D.contEigenfun p z.1 * D.contEigenfun q z.1) *
            (D.contEigenfun p z.2 * D.contEigenfun q z.2)))
        (M.latentClusterMeasure.prod M.latentClusterMeasure) := fun p q ↦ by
    obtain ⟨Bp, hBp_nn, hBp⟩ := D.abs_contEigenfun_le_bound p
    obtain ⟨Bq, hBq_nn, hBq⟩ := D.abs_contEigenfun_le_bound q
    refine Integrable.of_bound ?_ (|D.eigPair p * D.eigPair q| * (Bp * Bq * (Bp * Bq)))
      (Filter.Eventually.of_forall fun z ↦ ?_)
    · exact (measurable_const.mul
        ((((D.measurable_contEigenfun p).comp measurable_fst).mul
          ((D.measurable_contEigenfun q).comp measurable_fst)).mul
        (((D.measurable_contEigenfun p).comp measurable_snd).mul
          ((D.measurable_contEigenfun q).comp measurable_snd)))).aestronglyMeasurable
    · simp only [Real.norm_eq_abs, abs_mul]
      gcongr
      · exact hBp z.1
      · exact hBq z.1
      · exact hBp z.2
      · exact hBq z.2
  have hinner_cf : ∀ p ∈ S, ∀ q ∈ S,
      ∫ z : M.X × Fin k, D.contEigenfun p z * D.contEigenfun q z ∂M.latentClusterMeasure =
        if p = q then 1 else 0 := by
    intro p hp q hq
    have heq_inner :
        ∫ z : M.X × Fin k, D.contEigenfun p z * D.contEigenfun q z ∂M.latentClusterMeasure =
          ⟪D.tensorEigenfun p.1 p.2, D.tensorEigenfun q.1 q.2⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [D.contEigenfun_ae_eq (hS p hp),
        D.contEigenfun_ae_eq (hS q hq)] with z hzp hzq
      simp only [RCLike.inner_apply, conj_trivial, hzp, hzq, mul_comm]
    rw [heq_inner]
    exact (orthonormal_iff_ite.mp D.orthonormal_tensorEigenfun) p q
  have hsq_T : ∫ z : (M.X × Fin k) × (M.X × Fin k), (D.truncKernel S z.1 z.2) ^ 2
      ∂(M.latentClusterMeasure.prod M.latentClusterMeasure) =
      ∑ p ∈ S, (D.eigPair p) ^ 2 := by
    have hfun : (fun z : (M.X × Fin k) × (M.X × Fin k) ↦ (D.truncKernel S z.1 z.2) ^ 2) =
        fun z ↦ ∑ p ∈ S, ∑ q ∈ S,
          (D.eigPair p * D.eigPair q) *
            ((D.contEigenfun p z.1 * D.contEigenfun q z.1) *
              (D.contEigenfun p z.2 * D.contEigenfun q z.2)) := by
      ext z
      rw [truncKernel_apply, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hfun, integral_finsetSum]
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [integral_finsetSum]
      · have hinner_sum : ∑ q ∈ S, ∫ z : (M.X × Fin k) × (M.X × Fin k),
            (D.eigPair p * D.eigPair q) *
              ((D.contEigenfun p z.1 * D.contEigenfun q z.1) *
                (D.contEigenfun p z.2 * D.contEigenfun q z.2))
            ∂(M.latentClusterMeasure.prod M.latentClusterMeasure) =
            ∑ q ∈ S, if p = q then (D.eigPair p) ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          rw [integral_const_mul,
            integral_prod_mul (fun z₁ ↦ D.contEigenfun p z₁ * D.contEigenfun q z₁)
              (fun z₂ ↦ D.contEigenfun p z₂ * D.contEigenfun q z₂),
            hinner_cf p hp q hq]
          by_cases hpq : p = q <;> simp [hpq, sq]
        rw [hinner_sum, Finset.sum_ite_eq S p, ite_eq_left_iff.mpr (fun h ↦ (h hp).elim)]
      · intro q _
        exact hint_pair p q
    · intro p _
      exact integrable_finsetSum S fun q _ ↦ hint_pair p q
  have hint_K2 : Integrable (fun z : (M.X × Fin k) × (M.X × Fin k) ↦ (M.blockKernel z.1 z.2) ^ 2)
      (M.latentClusterMeasure.prod M.latentClusterMeasure) :=
    Integrable.of_bound
      ((M.measurable_blockKernel.pow_const 2).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [M.blockKernel_nonneg z.1 z.2, M.blockKernel_le_one z.1 z.2])
  have hint_KT : Integrable (fun z : (M.X × Fin k) × (M.X × Fin k) ↦
        2 * (M.blockKernel z.1 z.2 * D.truncKernel S z.1 z.2))
      (M.latentClusterMeasure.prod M.latentClusterMeasure) := by
    obtain ⟨C, _, hC⟩ := D.abs_truncKernel_le_bound S
    refine Integrable.of_bound
      ((measurable_const.mul (M.measurable_blockKernel.mul
        (D.measurable_truncKernel S))).aestronglyMeasurable)
      (2 * C) (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    have hK1 : |M.blockKernel z.1 z.2| ≤ 1 := by
      rw [abs_of_nonneg (M.blockKernel_nonneg _ _)]
      exact M.blockKernel_le_one _ _
    nlinarith [hC z.1 z.2, abs_nonneg (D.truncKernel S z.1 z.2)]
  have hint_T2 : Integrable (fun z : (M.X × Fin k) × (M.X × Fin k) ↦
        (D.truncKernel S z.1 z.2) ^ 2)
      (M.latentClusterMeasure.prod M.latentClusterMeasure) := by
    obtain ⟨C, _, hC⟩ := D.abs_truncKernel_le_bound S
    refine Integrable.of_bound
      (((D.measurable_truncKernel S).pow_const 2).aestronglyMeasurable) (C ^ 2)
      (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC z.1 z.2) 2
  let f1 : (M.X × Fin k) × (M.X × Fin k) → ℝ := fun z ↦ (M.blockKernel z.1 z.2) ^ 2
  let f2 : (M.X × Fin k) × (M.X × Fin k) → ℝ :=
    fun z ↦ 2 * (M.blockKernel z.1 z.2 * D.truncKernel S z.1 z.2)
  let f3 : (M.X × Fin k) × (M.X × Fin k) → ℝ := fun z ↦ (D.truncKernel S z.1 z.2) ^ 2
  have hint_sub : Integrable (fun z ↦ f1 z - f2 z)
      (M.latentClusterMeasure.prod M.latentClusterMeasure) :=
    hint_K2.sub hint_KT
  have hexp : (fun z : (M.X × Fin k) × (M.X × Fin k) ↦ (D.truncErr S z.1 z.2) ^ 2) =
      fun z ↦ (f1 z - f2 z) + f3 z := by
    ext z; simp only [f1, f2, f3, truncErr_apply]; ring
  rw [hexp, integral_add hint_sub hint_T2, integral_sub hint_K2 hint_KT]
  change (∫ z, (M.blockKernel z.1 z.2) ^ 2
      ∂(M.latentClusterMeasure.prod M.latentClusterMeasure)) -
    (∫ z, 2 * (M.blockKernel z.1 z.2 * D.truncKernel S z.1 z.2)
      ∂(M.latentClusterMeasure.prod M.latentClusterMeasure)) +
    (∫ z, (D.truncKernel S z.1 z.2) ^ 2
      ∂(M.latentClusterMeasure.prod M.latentClusterMeasure)) = _
  rw [integral_const_mul, hsq_K, hcross, hsq_T]
  ring

end BlockEigenData

end Papers.arxiv_2608_11321
