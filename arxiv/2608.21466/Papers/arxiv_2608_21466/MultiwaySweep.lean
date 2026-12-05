module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael C. H. Choi, Youjia Wang, "Spectral
   partitioning for $k$-block averaging kernels of finite Markov chains", arXiv:2608.21466 (v1),
   https://arxiv.org/abs/2608.21466. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21466.SpectralRelaxation
public import TauCeti.Analysis.InnerProductSpace.Projection.FrobeniusSine

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# The $k$-Block Case: Spectral Rounding, Spectral Sandwich, and Multiway Sweep

Section 4 (`\label{sec:k-block}`) of `arXiv:2608.21466v1`, built polymorphically over centered
$\pi$-orthonormal frames and monotone eigenbases so Sections 5 and 6 reuse the same machinery:

1. **Frame geometry & Prop 1 (`\label{prop:kmeans-identity}`)**: `rawEmbeddingOf`,
   `blockCentroidOf`, `bottomProjOf`, `bottomSubspaceOf`, `roundingErrOf`,
   `frame_kmeans_identity_four_way`, and `kmeans_identity_four_way` equating $\delta(\mathcal O)$
   to weighted $k$-means, $\frac{1}{2}\|E_{k-1} - Q_{\mathcal O}\|_{F,\pi}^2$,
   `Submodule.sinThetaFrobenius`, and summed squared `Submodule.principalAngles`.
2. **Eigenbasis sandwich & Thm 2 (`\label{thm:k-sandwich}`)**: `projMassOf`, `mass_balance`,
   `trace_centeredGibbs_mul_sandwich`, `spectralGap`, `spectralWidth`, and `kSandwich`.
3. **Multiway sweep (`\label{alg:multiway-sweep}`, `\label{cor:k-algorithm}`)**:
   `exists_finpartition_card`, `multiwaySweepSelect`, `algorithmic_guarantee_of_sandwich`,
   `kAlgorithm_data_bound`, `kAlgorithm_rho_bound`, `kAlgorithm_exact_minimizer_bound`,
   `kAlgorithm_a_posteriori`, and `kAlgorithm_exact_subspace`.
-/

public section

open scoped BigOperators Matrix RealInnerProductSpace
open Finset Matrix ProbabilityTheory

namespace Papers.arxiv_2608_21466

/-! ### 1. Reusable Frame Geometry and the $k$-Means / Subspace Identity -/

section FrameDefs
variable {X : Type*} {m : ℕ}

/-- Raw spectral embedding $\Phi(x) = (v_1(x), \dots, v_m(x)) \in \mathbb{R}^m$. -/
noncomputable def rawEmbeddingOf (v : Fin m → X → ℝ) (x : X) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun j ↦ v j x)
lemma rawEmbeddingOf_def (v : Fin m → X → ℝ) (x : X) :
    rawEmbeddingOf v x = WithLp.toLp 2 (fun j ↦ v j x) := by rfl
@[simp, grind =] lemma rawEmbeddingOf_apply (v : Fin m → X → ℝ) (x : X) (j : Fin m) :
    rawEmbeddingOf v x j = v j x := by rfl

/-- Weighted block centroid $\mu_A = \frac{1}{\pi(A)} \sum_{x \in A} \pi(x) \Phi(x)$. -/
noncomputable def blockCentroidOf (π : X → ℝ) (v : Fin m → X → ℝ) (A : Finset X) :
    EuclideanSpace ℝ (Fin m) :=
  (∑ x ∈ A, π x)⁻¹ • ∑ x ∈ A, π x • rawEmbeddingOf v x
lemma blockCentroidOf_def (π : X → ℝ) (v : Fin m → X → ℝ) (A : Finset X) :
    blockCentroidOf π v A = (∑ x ∈ A, π x)⁻¹ • ∑ x ∈ A, π x • rawEmbeddingOf v x := by rfl
@[simp, grind =] lemma blockCentroidOf_apply (π : X → ℝ) (v : Fin m → X → ℝ)
    (A : Finset X) (j : Fin m) :
    blockCentroidOf π v A j = (∑ x ∈ A, π x)⁻¹ * ∑ x ∈ A, π x * v j x := by
  rw [blockCentroidOf_def, PiLp.smul_apply, smul_eq_mul]; congr 1
  change ((∑ x ∈ A, π x • rawEmbeddingOf v x).ofLp) j = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  exact sum_congr rfl fun x _ ↦ by rw [PiLp.smul_apply, smul_eq_mul, rawEmbeddingOf_apply]

/-- Spectral projection matrix $E = \sum_{j=1}^m v_j \otimes_\pi v_j$ in $M_X(\mathbb{R})$. -/
def bottomProjOf (π : X → ℝ) (v : Fin m → X → ℝ) : Matrix X X ℝ :=
  ∑ j : Fin m, rankOneOp π (v j) (v j)
lemma bottomProjOf_def (π : X → ℝ) (v : Fin m → X → ℝ) :
    bottomProjOf π v = ∑ j : Fin m, rankOneOp π (v j) (v j) := by rfl
@[simp, grind =] lemma bottomProjOf_apply (π : X → ℝ) (v : Fin m → X → ℝ) (x y : X) :
    bottomProjOf π v x y = ∑ j : Fin m, v j x * (π y * v j y) := by
  simp only [bottomProjOf_def, Matrix.sum_apply, rankOneOp_apply]
lemma isReversibleMeasure_bottomProjOf (π : X → ℝ) (v : Fin m → X → ℝ) :
    IsReversibleMeasure (bottomProjOf π v) π := fun x y ↦ by
  simp only [bottomProjOf_apply, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring

/-- Euclidean spectral subspace $\mathcal U = \mathrm{span}\{\sqrt{\pi} v_j\}$. -/
noncomputable def bottomSubspaceOf (π : X → ℝ) (v : Fin m → X → ℝ) :
    Submodule ℝ (EuclideanSpace ℝ X) :=
  Submodule.span ℝ (Set.range fun j ↦ sqrtMul π (v j))
lemma bottomSubspaceOf_def (π : X → ℝ) (v : Fin m → X → ℝ) :
    bottomSubspaceOf π v = Submodule.span ℝ (Set.range fun j ↦ sqrtMul π (v j)) := by rfl
end FrameDefs

section FrameGeometry
variable {X : Type*} [Fintype X] {m : ℕ}

lemma sum_smul_rawEmbeddingOf_eq_zero {π : X → ℝ} {v : Fin m → X → ℝ}
    (hv_cent : ∀ j, v j ∈ centeredSubspace π) : ∑ x : X, π x • rawEmbeddingOf v x = 0 := by
  ext j; change ((∑ x : X, π x • rawEmbeddingOf v x).ofLp) j = 0
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  have hj := (mem_centeredSubspace_iff π (v j)).mp (hv_cent j)
  rw [l2Inner_def] at hj; simpa [rawEmbeddingOf_apply] using hj

lemma sum_mul_norm_sq_rawEmbeddingOf {π : X → ℝ} {v : Fin m → X → ℝ}
    (hv_norm : ∀ j, l2Inner π (v j) (v j) = 1) :
    ∑ x : X, π x * ‖rawEmbeddingOf v x‖ ^ 2 = m := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, rawEmbeddingOf_apply, mul_sum]
  rw [sum_comm]; trans ∑ j : Fin m, l2Inner π (v j) (v j)
  · exact sum_congr rfl fun j _ ↦ by rw [l2Inner_def]; exact sum_congr rfl fun x _ ↦ by ring
  · simp [hv_norm]

lemma bottomProjOf_mul_self {π : X → ℝ} {v : Fin m → X → ℝ}
    (hv_orth : ∀ i j, l2Inner π (v i) (v j) = if i = j then 1 else 0) :
    bottomProjOf π v * bottomProjOf π v = bottomProjOf π v := by
  ext x y; simp only [Matrix.mul_apply, bottomProjOf_apply]
  trans ∑ i : Fin m, ∑ j : Fin m, l2Inner π (v i) (v j) * (v i x * (π y * v j y))
  · trans ∑ z : X, ∑ i : Fin m, ∑ j : Fin m, (π z * (v i z * v j z)) * (v i x * (π y * v j y))
    · exact sum_congr rfl fun z _ ↦ by
        rw [sum_mul]; exact sum_congr rfl fun i _ ↦ by
          rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
    · rw [sum_comm]; refine sum_congr rfl fun i _ ↦ ?_; rw [sum_comm]
      exact sum_congr rfl fun j _ ↦ by rw [l2Inner_def, sum_mul]
  · refine sum_congr rfl fun i _ ↦ ?_
    trans ∑ j : Fin m, if i = j then v i x * (π y * v j y) else 0
    · exact sum_congr rfl fun j _ ↦ by rw [hv_orth i j]; split_ifs <;> ring
    · rw [Finset.sum_ite_eq]; simp

lemma trace_bottomProjOf {π : X → ℝ} {v : Fin m → X → ℝ}
    (hv_norm : ∀ j, l2Inner π (v j) (v j) = 1) : (bottomProjOf π v).trace = m := by
  simp only [Matrix.trace, Matrix.diag_apply, bottomProjOf_apply]; rw [sum_comm]
  trans ∑ j : Fin m, l2Inner π (v j) (v j)
  · exact sum_congr rfl fun j _ ↦ by rw [l2Inner_def]; exact sum_congr rfl fun x _ ↦ by ring
  · simp [hv_norm]

lemma orthonormal_sqrtMul_frame {π : X → ℝ} (hπ : ∀ x, 0 ≤ π x) {v : Fin m → X → ℝ}
    (hv_orth : ∀ i j, l2Inner π (v i) (v j) = if i = j then 1 else 0) :
    Orthonormal ℝ (fun j : Fin m ↦ sqrtMul π (v j)) :=
  orthonormal_iff_ite.mpr fun i j ↦ by rw [inner_sqrtMul_eq_l2Inner hπ, hv_orth i j]

lemma finrank_bottomSubspaceOf {π : X → ℝ} (hπ : ∀ x, 0 ≤ π x) {v : Fin m → X → ℝ}
    (hv_orth : ∀ i j, l2Inner π (v i) (v j) = if i = j then 1 else 0) :
    Module.finrank ℝ (bottomSubspaceOf π v) = m := by
  rw [bottomSubspaceOf_def,
    finrank_span_eq_card (orthonormal_sqrtMul_frame hπ hv_orth).linearIndependent, Fintype.card_fin]

lemma bottomSubspaceOf_le_meanZeroSubmodule {π : X → ℝ} (hπ : ∀ x, 0 ≤ π x)
    {v : Fin m → X → ℝ} (hv_cent : ∀ j, v j ∈ centeredSubspace π) :
    bottomSubspaceOf π v ≤ meanZeroSubmodule π := by
  rw [bottomSubspaceOf_def, Submodule.span_le]; rintro _ ⟨j, rfl⟩
  exact (sqrtMul_mem_meanZeroSubmodule_iff hπ (v j)).mpr (hv_cent j)

section PartitionFrame
variable [DecidableEq X]

lemma gibbsKernelOfPart_mulVec_eq_blockCentroidOf (π : X → ℝ)
    (O : Finpartition (Finset.univ : Finset X)) (v : Fin m → X → ℝ) (x : X) (j : Fin m) :
    (gibbsKernelOfPart π O *ᵥ v j) x = blockCentroidOf π v (O.part x) j := by
  rw [Matrix.mulVec, blockCentroidOf_apply]; simp only [dotProduct]
  have hpart (y : X) : O.part y = O.part x ↔ y ∈ O.part x :=
    O.part_eq_iff_mem (O.part_mem.mpr (mem_univ x))
  trans ∑ y ∈ univ.filter (fun y ↦ O.part y = O.part x), (∑ z ∈ O.part x, π z)⁻¹ * (π y * v j y)
  · rw [sum_filter]; exact sum_congr rfl fun y _ ↦ by
      rw [gibbsKernelOfPart_apply]; split_ifs <;> ring
  · rw [← mul_sum]; congr 1; exact sum_congr (by ext y; simp [hpart]) fun _ _ ↦ rfl

/-- Spectral rounding error $\delta(\mathcal O) = \sum_{j=1}^m \|(I - G_{\mathcal O}) v_j\|_\pi^2$
for an $m$-frame `v`. -/
noncomputable def roundingErrOf (π : X → ℝ) (v : Fin m → X → ℝ)
    (O : Finpartition (Finset.univ : Finset X)) : ℝ :=
  ∑ j : Fin m, l2Inner π (v j - gibbsKernelOfPart π O *ᵥ v j) (v j - gibbsKernelOfPart π O *ᵥ v j)
lemma roundingErrOf_def (π : X → ℝ) (v : Fin m → X → ℝ)
    (O : Finpartition (Finset.univ : Finset X)) :
    roundingErrOf π v O = ∑ j : Fin m, l2Inner π (v j - gibbsKernelOfPart π O *ᵥ v j)
      (v j - gibbsKernelOfPart π O *ᵥ v j) := by rfl
lemma roundingErrOf_nonneg {π : X → ℝ} (hπ : ∀ x, 0 ≤ π x) (v : Fin m → X → ℝ)
    (O : Finpartition (Finset.univ : Finset X)) : 0 ≤ roundingErrOf π v O :=
  sum_nonneg fun _ _ ↦ l2Inner_self_nonneg hπ _

lemma gibbsKernelOfPart_mulVec_eq_centeredGibbs_of_mem {π : X → ℝ} {f : X → ℝ}
    (hf : f ∈ centeredSubspace π) (O : Finpartition (Finset.univ : Finset X)) :
    gibbsKernelOfPart π O *ᵥ f = centeredGibbs π O *ᵥ f := by
  have h0 : stationaryProj π *ᵥ f = 0 := by
    ext x; simpa [stationaryProj_mulVec, mem_centeredSubspace_iff, l2Inner_def] using hf
  rw [centeredGibbs_def, Matrix.sub_mulVec, h0, sub_zero]

lemma l2Inner_sub_centeredGibbs_self {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) (O : Finpartition (Finset.univ : Finset X)) (f : X → ℝ) :
    l2Inner π (f - centeredGibbs π O *ᵥ f) (f - centeredGibbs π O *ᵥ f) =
      l2Inner π f f - l2Inner π (centeredGibbs π O *ᵥ f) (centeredGibbs π O *ᵥ f) := by
  have hqq : l2Inner π (centeredGibbs π O *ᵥ f) (centeredGibbs π O *ᵥ f) =
      l2Inner π f (centeredGibbs π O *ᵥ f) := by
    rw [← l2Inner_mulVec_eq (isReversibleMeasure_centeredGibbs π O), Matrix.mulVec_mulVec,
      centeredGibbs_mul_self hπ_pos O hπ, l2Inner_comm]
  simp only [l2Inner_def, Pi.sub_apply] at hqq ⊢
  trans (∑ x : X, π x * (f x * f x)) -
      2 * ∑ x : X, π x * (f x * (centeredGibbs π O *ᵥ f) x) +
      ∑ x : X, π x * ((centeredGibbs π O *ᵥ f) x * (centeredGibbs π O *ᵥ f) x)
  · simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun x _ ↦ by ring
  · rw [← hqq]; ring

lemma roundingErrOf_eq_sub_sum_l2Inner_centeredGibbs {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {v : Fin m → X → ℝ}
    (hv_cent : ∀ j, v j ∈ centeredSubspace π) (hv_norm : ∀ j, l2Inner π (v j) (v j) = 1)
    (O : Finpartition (Finset.univ : Finset X)) :
    roundingErrOf π v O =
      ∑ j : Fin m, (1 - l2Inner π (centeredGibbs π O *ᵥ v j) (centeredGibbs π O *ᵥ v j)) := by
  rw [roundingErrOf_def]; exact sum_congr rfl fun j _ ↦ by
    rw [gibbsKernelOfPart_mulVec_eq_centeredGibbs_of_mem (hv_cent j) O,
      l2Inner_sub_centeredGibbs_self hπ hπ_pos O (v j), hv_norm j]

lemma roundingErrOf_eq_weighted_kmeans (π : X → ℝ) (v : Fin m → X → ℝ)
    (O : Finpartition (Finset.univ : Finset X)) : roundingErrOf π v O =
      ∑ A ∈ O.parts, ∑ x ∈ A, π x * ‖rawEmbeddingOf v x - blockCentroidOf π v A‖ ^ 2 := by
  rw [roundingErrOf_def]
  trans ∑ x : X, π x * ‖rawEmbeddingOf v x - blockCentroidOf π v (O.part x)‖ ^ 2
  · trans ∑ j : Fin m, ∑ x : X, π x * (v j x - (gibbsKernelOfPart π O *ᵥ v j) x) ^ 2
    · exact sum_congr rfl fun j _ ↦ by rw [l2Inner_def]; exact sum_congr rfl fun x _ ↦ by simp [sq]
    · rw [sum_comm]; exact sum_congr rfl fun x _ ↦ by
        rw [EuclideanSpace.norm_sq_eq, mul_sum]; exact sum_congr rfl fun j _ ↦ by
          simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, rawEmbeddingOf_apply,
            gibbsKernelOfPart_mulVec_eq_blockCentroidOf]
  · rw [← Finset.sum_fiberwise_of_maps_to (s := (univ : Finset X)) (t := O.parts) (g := O.part)
      (fun x _ ↦ O.part_mem.mpr (mem_univ x))]
    exact sum_congr rfl fun A hA ↦ sum_congr (by ext x; simp [O.part_eq_iff_mem hA])
      fun x hx ↦ by rw [O.part_eq_of_mem hA hx]

lemma roundingErrOf_eq_sub_trace {π : X → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {v : Fin m → X → ℝ} (hv_cent : ∀ j, v j ∈ centeredSubspace π)
    (hv_norm : ∀ j, l2Inner π (v j) (v j) = 1) (O : Finpartition (Finset.univ : Finset X)) :
    roundingErrOf π v O = (m : ℝ) - (bottomProjOf π v * centeredGibbs π O).trace := by
  rw [roundingErrOf_eq_sub_sum_l2Inner_centeredGibbs hπ hπ_pos hv_cent hv_norm O,
    sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    bottomProjOf_def, Matrix.sum_mul, Matrix.trace_sum]
  congr 1; exact sum_congr rfl fun j _ ↦ by
    rw [trace_rankOneOp_mul, ← l2Inner_mulVec_eq (isReversibleMeasure_centeredGibbs π O),
      Matrix.mulVec_mulVec, centeredGibbs_mul_self hπ_pos O hπ, l2Inner_comm]

lemma roundingErrOf_eq_half_frobenius {π : X → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {v : Fin m → X → ℝ} (hv_cent : ∀ j, v j ∈ centeredSubspace π)
    (hv_orth : ∀ i j, l2Inner π (v i) (v j) = if i = j then 1 else 0)
    (O : Finpartition (Finset.univ : Finset X)) (hcard : O.parts.card = m + 1) :
    roundingErrOf π v O =
      (1 / 2 : ℝ) * weightedFrobeniusNormSq π (bottomProjOf π v - centeredGibbs π O) := by
  have hv_norm (j) : l2Inner π (v j) (v j) = 1 := by simpa using hv_orth j j
  have hadj : weightedAdjoint π (bottomProjOf π v - centeredGibbs π O) =
      bottomProjOf π v - centeredGibbs π O :=
    (isReversibleMeasure_iff_weightedAdjoint_eq hπ_pos _).mp fun x y ↦ by
      simp only [Matrix.sub_apply, mul_sub]
      rw [isReversibleMeasure_bottomProjOf π v x y, isReversibleMeasure_centeredGibbs π O x y]
  rw [weightedFrobeniusNormSq_def, weightedFrobeniusInner_eq_trace_weightedAdjoint_mul, hadj,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, bottomProjOf_mul_self hv_orth,
    centeredGibbs_mul_self hπ_pos O hπ, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_mul_comm (centeredGibbs π O) (bottomProjOf π v), trace_bottomProjOf hv_norm,
    trace_centeredGibbs hπ_pos O hπ, hcard, roundingErrOf_eq_sub_trace hπ hπ_pos hv_cent hv_norm O]
  push_cast; ring

lemma roundingErrOf_eq_sq_sinThetaFrobenius {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {v : Fin m → X → ℝ} (hv_cent : ∀ j, v j ∈ centeredSubspace π)
    (hv_orth : ∀ i j, l2Inner π (v i) (v j) = if i = j then 1 else 0)
    (O : Finpartition (Finset.univ : Finset X)) : roundingErrOf π v O =
      ((bottomSubspaceOf π v).sinThetaFrobenius (centeredBlockEuclidSubspace π O)) ^ 2 := by
  rw [Submodule.sq_sinThetaFrobenius_eq_sum_projection_of_orthonormal (bottomSubspaceOf π v)
    (centeredBlockEuclidSubspace π O) (orthonormal_sqrtMul_frame (fun x ↦ (hπ_pos x).le) hv_orth)
    rfl, roundingErrOf_def]
  refine sum_congr rfl fun j _ ↦ ?_
  have hP : (centeredBlockEuclidSubspace π O).starProjection (sqrtMul π (v j)) =
      sqrtMul π (gibbsKernelOfPart π O *ᵥ v j) := by
    simpa [← sqrtMul_mulVec hπ_pos, gibbsKernelOfPart_mulVec_eq_centeredGibbs_of_mem
      (hv_cent j) O] using congrArg (fun L : EuclideanSpace ℝ X →ₗ[ℝ] EuclideanSpace ℝ X ↦
        L (sqrtMul π (v j))) (toEuclideanLin_symmetrizedMarkov_centeredGibbs hπ_pos O hπ).symm
  rw [Submodule.starProjection_orthogonal_val, hP, ← sqrtMulLin_apply π (v j),
    ← sqrtMulLin_apply π (gibbsKernelOfPart π O *ᵥ v j), ← map_sub, sqrtMulLin_apply,
    norm_sq_sqrtMul (fun x ↦ (hπ_pos x).le)]

lemma roundingErrOf_eq_sum_sq_sin_principalAngles {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {v : Fin m → X → ℝ} (hv_cent : ∀ j, v j ∈ centeredSubspace π)
    (hv_orth : ∀ i j, l2Inner π (v i) (v j) = if i = j then 1 else 0)
    (O : Finpartition (Finset.univ : Finset X)) :
    roundingErrOf π v O = ∑ j : Fin m, (Real.sin ((bottomSubspaceOf π v).principalAngles
      (centeredBlockEuclidSubspace π O) j.1)) ^ 2 := by
  rw [roundingErrOf_eq_sq_sinThetaFrobenius hπ hπ_pos hv_cent hv_orth O,
    Submodule.sq_sinThetaFrobenius]
  have hsub : ((bottomSubspaceOf π v).principalSines (centeredBlockEuclidSubspace π O)).support ⊆
      Finset.range m := fun i hi ↦ by
    rw [Finset.mem_range]; by_contra hge
    exact Finsupp.mem_support_iff.mp hi (Submodule.principalSines_of_finrank_le _ _ (by
      rw [finrank_bottomSubspaceOf (fun x ↦ (hπ_pos x).le) hv_orth]; omega))
  rw [Finsupp.sum, Finset.sum_subset hsub (fun i _ hi ↦ by
      rw [Finsupp.notMem_support_iff.mp hi, sq, mul_zero]), ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun j _ ↦ by rw [Submodule.sin_principalAngles]

lemma roundingErrOf_eq_zero_iff_subspace_eq {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {v : Fin m → X → ℝ} (hv_cent : ∀ j, v j ∈ centeredSubspace π)
    (hv_orth : ∀ i j, l2Inner π (v i) (v j) = if i = j then 1 else 0)
    (O : Finpartition (Finset.univ : Finset X)) (hcard : O.parts.card = m + 1) :
    roundingErrOf π v O = 0 ↔ bottomSubspaceOf π v = centeredBlockEuclidSubspace π O := by
  rw [roundingErrOf_eq_sq_sinThetaFrobenius hπ hπ_pos hv_cent hv_orth O, sq_eq_zero_iff,
    Submodule.sinThetaFrobenius_eq_zero_iff]
  exact ⟨fun hle ↦ Submodule.eq_of_le_of_finrank_eq hle (by
    rw [finrank_bottomSubspaceOf (fun x ↦ (hπ_pos x).le) hv_orth,
      finrank_centeredBlockEuclidSubspace hπ_pos O hπ, hcard]; omega), fun heq ↦ heq.le⟩

lemma roundingErrOf_eq_of_bottomSubspaceOf_eq {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {v₁ v₂ : Fin m → X → ℝ}
    (hv₁_cent : ∀ j, v₁ j ∈ centeredSubspace π)
    (hv₁_orth : ∀ i j, l2Inner π (v₁ i) (v₁ j) = if i = j then 1 else 0)
    (hv₂_cent : ∀ j, v₂ j ∈ centeredSubspace π)
    (hv₂_orth : ∀ i j, l2Inner π (v₂ i) (v₂ j) = if i = j then 1 else 0)
    (hsub : bottomSubspaceOf π v₁ = bottomSubspaceOf π v₂)
    (O : Finpartition (Finset.univ : Finset X)) : roundingErrOf π v₁ O = roundingErrOf π v₂ O := by
  rw [roundingErrOf_eq_sq_sinThetaFrobenius hπ hπ_pos hv₁_cent hv₁_orth O,
    roundingErrOf_eq_sq_sinThetaFrobenius hπ hπ_pos hv₂_cent hv₂_orth O, hsub]

/-- General Proposition 1 (`\label{prop:kmeans-identity}`) for any centered $\pi$-orthonormal
$m$-frame `v` and any `(m + 1)`-block partition `O`. -/
theorem frame_kmeans_identity_four_way {π : X → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {v : Fin m → X → ℝ} (hv_cent : ∀ j, v j ∈ centeredSubspace π)
    (hv_orth : ∀ i j, l2Inner π (v i) (v j) = if i = j then 1 else 0)
    (O : Finpartition (Finset.univ : Finset X)) (hcard : O.parts.card = m + 1) :
    roundingErrOf π v O =
        ∑ A ∈ O.parts, ∑ x ∈ A, π x * ‖rawEmbeddingOf v x - blockCentroidOf π v A‖ ^ 2 ∧
      roundingErrOf π v O =
        (1 / 2 : ℝ) * weightedFrobeniusNormSq π (bottomProjOf π v - centeredGibbs π O) ∧
      roundingErrOf π v O =
        ((bottomSubspaceOf π v).sinThetaFrobenius (centeredBlockEuclidSubspace π O)) ^ 2 ∧
      roundingErrOf π v O = ∑ j : Fin m, (Real.sin ((bottomSubspaceOf π v).principalAngles
        (centeredBlockEuclidSubspace π O) j.1)) ^ 2 :=
  ⟨roundingErrOf_eq_weighted_kmeans π v O,
    roundingErrOf_eq_half_frobenius hπ hπ_pos hv_cent hv_orth O hcard,
    roundingErrOf_eq_sq_sinThetaFrobenius hπ hπ_pos hv_cent hv_orth O,
    roundingErrOf_eq_sum_sq_sin_principalAngles hπ hπ_pos hv_cent hv_orth O⟩

end PartitionFrame
end FrameGeometry

/-! ### 2. Canonical Specialization for $k \in \llbracket 2, n - 1 \rrbracket$ -/

section CanonicalKBlock
variable {X : Type*} [Fintype X]

/-- Extract the leading `m` vectors from an eigenbasis indexed by `Fin (Fintype.card X - 1)`. -/
def bottomFrame (u : Fin (Fintype.card X - 1) → X → ℝ) (m : ℕ) : Fin m → X → ℝ :=
  fun j ↦ if h : j.1 < Fintype.card X - 1 then u ⟨j.1, h⟩ else 0
lemma bottomFrame_def (u : Fin (Fintype.card X - 1) → X → ℝ) (m : ℕ) :
    bottomFrame u m = fun j ↦ if h : j.1 < Fintype.card X - 1 then u ⟨j.1, h⟩ else 0 := by rfl
lemma bottomFrame_apply (u : Fin (Fintype.card X - 1) → X → ℝ) {m : ℕ}
    (hm : m ≤ Fintype.card X - 1) (j : Fin m) :
    bottomFrame u m j = u ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩ :=
  by rw [bottomFrame_def]; exact dite_eq_left (Nat.lt_of_lt_of_le j.2 hm)

lemma bottomFrame_mem_centeredSubspace {B : Matrix X X ℝ} {π : X → ℝ}
    {μ : Fin (Fintype.card X - 1) → ℝ} {u : Fin (Fintype.card X - 1) → X → ℝ}
    (hu : IsEigenbasisFor B π μ u) {m : ℕ} (hm : m ≤ Fintype.card X - 1) (j : Fin m) :
    bottomFrame u m j ∈ centeredSubspace π :=
  by rw [bottomFrame_apply u hm j]; exact ((isEigenbasisFor_def B π μ u).mp hu).1 _

lemma l2Inner_bottomFrame {B : Matrix X X ℝ} {π : X → ℝ}
    {μ : Fin (Fintype.card X - 1) → ℝ} {u : Fin (Fintype.card X - 1) → X → ℝ}
    (hu : IsEigenbasisFor B π μ u) {m : ℕ} (hm : m ≤ Fintype.card X - 1) (i j : Fin m) :
    l2Inner π (bottomFrame u m i) (bottomFrame u m j) = if i = j then 1 else 0 := by
  rw [bottomFrame_apply u hm i, bottomFrame_apply u hm j]
  simpa [Fin.ext_iff] using ((isEigenbasisFor_def B π μ u).mp hu).2.1 _ _

/-- Raw spectral embedding `\label{eq:spectral-embedding}`
$\Phi(x) = (\phi_1(x), \dots, \phi_{k-1}(x)) \in \mathbb{R}^{k-1}$. -/
noncomputable def spectralEmbedding (u : Fin (Fintype.card X - 1) → X → ℝ) (k : ℕ) (x : X) :
    EuclideanSpace ℝ (Fin (k - 1)) := rawEmbeddingOf (bottomFrame u (k - 1)) x
lemma spectralEmbedding_def (u : Fin (Fintype.card X - 1) → X → ℝ) (k : ℕ) (x : X) :
    spectralEmbedding u k x = rawEmbeddingOf (bottomFrame u (k - 1)) x := by rfl
@[simp, grind =] lemma spectralEmbedding_apply (u : Fin (Fintype.card X - 1) → X → ℝ)
    (k : ℕ) (x : X) (j : Fin (k - 1)) :
    spectralEmbedding u k x j = bottomFrame u (k - 1) j x := by rfl

/-- Weighted centroid $\mu_A$ of the spectral embedding on block $A$. -/
noncomputable def spectralCentroid (π : X → ℝ) (u : Fin (Fintype.card X - 1) → X → ℝ)
    (k : ℕ) (A : Finset X) : EuclideanSpace ℝ (Fin (k - 1)) :=
  blockCentroidOf π (bottomFrame u (k - 1)) A
lemma spectralCentroid_def (π : X → ℝ) (u : Fin (Fintype.card X - 1) → X → ℝ)
    (k : ℕ) (A : Finset X) :
    spectralCentroid π u k A = blockCentroidOf π (bottomFrame u (k - 1)) A := by rfl
@[simp, grind =] lemma spectralCentroid_apply (π : X → ℝ) (u : Fin (Fintype.card X - 1) → X → ℝ)
    (k : ℕ) (A : Finset X) (j : Fin (k - 1)) : spectralCentroid π u k A j =
      (∑ x ∈ A, π x)⁻¹ * ∑ x ∈ A, π x * bottomFrame u (k - 1) j x := by
  rw [spectralCentroid_def, blockCentroidOf_apply]

/-- Spectral projection matrix $E_{k-1} = \sum_{j=1}^{k-1} \phi_j \otimes_\pi \phi_j$. -/
def spectralProj (π : X → ℝ) (u : Fin (Fintype.card X - 1) → X → ℝ) (k : ℕ) : Matrix X X ℝ :=
  bottomProjOf π (bottomFrame u (k - 1))
lemma spectralProj_def (π : X → ℝ) (u : Fin (Fintype.card X - 1) → X → ℝ) (k : ℕ) :
    spectralProj π u k = bottomProjOf π (bottomFrame u (k - 1)) := by rfl

/-- Bottom spectral subspace $\mathcal U_{k-1} = \mathrm{span}\{\phi_1, \dots, \phi_{k-1}\}$. -/
noncomputable def spectralSubspace (π : X → ℝ) (u : Fin (Fintype.card X - 1) → X → ℝ)
    (k : ℕ) : Submodule ℝ (EuclideanSpace ℝ X) :=
  bottomSubspaceOf π (bottomFrame u (k - 1))
lemma spectralSubspace_def (π : X → ℝ) (u : Fin (Fintype.card X - 1) → X → ℝ) (k : ℕ) :
    spectralSubspace π u k = bottomSubspaceOf π (bottomFrame u (k - 1)) := by rfl

lemma sum_smul_spectralEmbedding_eq_zero {B : Matrix X X ℝ} {π : X → ℝ}
    {μ : Fin (Fintype.card X - 1) → ℝ} {u : Fin (Fintype.card X - 1) → X → ℝ}
    (hu : IsEigenbasisFor B π μ u) {k : ℕ} (hkn : k ≤ Fintype.card X - 1) :
    ∑ x : X, π x • spectralEmbedding u k x = 0 :=
  sum_smul_rawEmbeddingOf_eq_zero (bottomFrame_mem_centeredSubspace hu (by omega))

lemma sum_mul_norm_sq_spectralEmbedding {B : Matrix X X ℝ} {π : X → ℝ}
    {μ : Fin (Fintype.card X - 1) → ℝ} {u : Fin (Fintype.card X - 1) → X → ℝ}
    (hu : IsEigenbasisFor B π μ u) {k : ℕ} (hkn : k ≤ Fintype.card X - 1) :
    ∑ x : X, π x * ‖spectralEmbedding u k x‖ ^ 2 = ((k - 1 : ℕ) : ℝ) :=
  sum_mul_norm_sq_rawEmbeddingOf fun j ↦ by simpa using l2Inner_bottomFrame hu (by omega) j j

section WithDecidableEq
variable [DecidableEq X]

/-- Spectral rounding error `\label{eq:delta-k}`
$\delta(\mathcal O) = \sum_{j=1}^{k-1} \|(I - G_{\mathcal O}) \phi_j\|_\pi^2$. -/
noncomputable def spectralRoundingErr (π : X → ℝ) (u : Fin (Fintype.card X - 1) → X → ℝ)
    (k : ℕ) (O : Finpartition (Finset.univ : Finset X)) : ℝ :=
  roundingErrOf π (bottomFrame u (k - 1)) O
lemma spectralRoundingErr_def (π : X → ℝ) (u : Fin (Fintype.card X - 1) → X → ℝ)
    (k : ℕ) (O : Finpartition (Finset.univ : Finset X)) :
    spectralRoundingErr π u k O = roundingErrOf π (bottomFrame u (k - 1)) O := by rfl
lemma spectralRoundingErr_nonneg {π : X → ℝ} (hπ : ∀ x, 0 ≤ π x)
    (u : Fin (Fintype.card X - 1) → X → ℝ) (k : ℕ)
    (O : Finpartition (Finset.univ : Finset X)) : 0 ≤ spectralRoundingErr π u k O :=
  roundingErrOf_nonneg hπ _ O

/-- Proposition 1 (`\label{prop:kmeans-identity}`, `\label{eq:kmeans-identity}`) for any
`P^2`-eigenbasis `u` and any $k$-block partition $\mathcal O$ ($2 \le k \le n - 1$). -/
theorem kmeans_identity_four_way {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {u : Fin (Fintype.card X - 1) → X → ℝ}
    (hu : IsEigenbasisFor (P ^ 2) π (sqEigVal hP hrev hπ hπ_pos) u)
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card X - 1)
    (O : Finpartition (Finset.univ : Finset X)) (hO : O.parts.card = k) :
    spectralRoundingErr π u k O = ∑ A ∈ O.parts, ∑ x ∈ A,
          π x * ‖spectralEmbedding u k x - spectralCentroid π u k A‖ ^ 2 ∧
      spectralRoundingErr π u k O =
        (1 / 2 : ℝ) * weightedFrobeniusNormSq π (spectralProj π u k - centeredGibbs π O) ∧
      spectralRoundingErr π u k O =
        ((spectralSubspace π u k).sinThetaFrobenius (centeredBlockEuclidSubspace π O)) ^ 2 ∧
      spectralRoundingErr π u k O = ∑ j : Fin (k - 1), (Real.sin
        ((spectralSubspace π u k).principalAngles (centeredBlockEuclidSubspace π O) j.1)) ^ 2 := by
  simpa only [spectralRoundingErr_def, spectralEmbedding_def, spectralCentroid_def,
    spectralProj_def, spectralSubspace_def] using frame_kmeans_identity_four_way hπ hπ_pos
    (bottomFrame_mem_centeredSubspace hu (by omega)) (l2Inner_bottomFrame hu (by omega)) O
    (by omega)

lemma spectralRoundingErr_eq_zero_iff_subspace_eq {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {u : Fin (Fintype.card X - 1) → X → ℝ}
    (hu : IsEigenbasisFor (P ^ 2) π (sqEigVal hP hrev hπ hπ_pos) u)
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card X - 1)
    (O : Finpartition (Finset.univ : Finset X)) (hO : O.parts.card = k) :
    spectralRoundingErr π u k O = 0 ↔ spectralSubspace π u k = centeredBlockEuclidSubspace π O := by
  simpa only [spectralRoundingErr_def, spectralSubspace_def] using
    roundingErrOf_eq_zero_iff_subspace_eq hπ hπ_pos
      (bottomFrame_mem_centeredSubspace hu (by omega)) (l2Inner_bottomFrame hu (by omega)) O
      (by omega)

end WithDecidableEq
end CanonicalKBlock

/-! ### 3. General Eigenbasis Sandwich Engine and Theorem 2 -/

section EigGapWidth
variable {X : Type*} [Fintype X]

/-- Spectral gap $g = \mu_k - \mu_{k-1}$ for a 0-indexed eigenvalue vector $\mu$. -/
def eigGap (μ : Fin (Fintype.card X - 1) → ℝ) (k : ℕ) : ℝ :=
  if h : 2 ≤ k ∧ k ≤ Fintype.card X - 1 then μ ⟨k - 1, by omega⟩ - μ ⟨k - 2, by omega⟩ else 0
lemma eigGap_def (μ : Fin (Fintype.card X - 1) → ℝ) (k : ℕ) : eigGap μ k =
    if h : 2 ≤ k ∧ k ≤ Fintype.card X - 1 then μ ⟨k - 1, by omega⟩ - μ ⟨k - 2, by omega⟩
    else 0 := by rfl
lemma eigGap_eq (μ : Fin (Fintype.card X - 1) → ℝ) {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card X - 1) :
    eigGap μ k = μ ⟨k - 1, by omega⟩ - μ ⟨k - 2, by omega⟩ :=
  by rw [eigGap_def]; exact dite_eq_left ⟨hk2, hkn⟩
lemma eigGap_nonneg {μ : Fin (Fintype.card X - 1) → ℝ} (hmono : Monotone μ)
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card X - 1) : 0 ≤ eigGap μ k :=
  eigGap_eq μ hk2 hkn ▸ sub_nonneg.mpr (hmono (by change k - 2 ≤ k - 1; omega))

/-- Spectral width $W = \mu_{n-1} - \mu_1$ for a 0-indexed eigenvalue vector $\mu$. -/
def eigWidth (μ : Fin (Fintype.card X - 1) → ℝ) : ℝ :=
  if h : 0 < Fintype.card X - 1 then μ ⟨Fintype.card X - 2, by omega⟩ - μ ⟨0, h⟩ else 0
lemma eigWidth_def (μ : Fin (Fintype.card X - 1) → ℝ) : eigWidth μ =
    if h : 0 < Fintype.card X - 1 then μ ⟨Fintype.card X - 2, by omega⟩ - μ ⟨0, h⟩
    else 0 := by rfl
lemma eigWidth_eq (μ : Fin (Fintype.card X - 1) → ℝ) (hpos : 0 < Fintype.card X - 1) :
    eigWidth μ = μ ⟨Fintype.card X - 2, by omega⟩ - μ ⟨0, hpos⟩ :=
  by rw [eigWidth_def]; exact dite_eq_left hpos
lemma eigWidth_nonneg {μ : Fin (Fintype.card X - 1) → ℝ} (hmono : Monotone μ) : 0 ≤ eigWidth μ := by
  rw [eigWidth_def]; split_ifs with hpos
  · exact sub_nonneg.mpr (hmono (by change 0 ≤ Fintype.card X - 2; omega))
  · exact le_rfl

lemma eigGap_le_eigWidth {μ : Fin (Fintype.card X - 1) → ℝ} (hmono : Monotone μ)
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card X - 1) : eigGap μ k ≤ eigWidth μ := by
  have hpos : 0 < Fintype.card X - 1 := by omega
  rw [eigGap_eq μ hk2 hkn, eigWidth_eq μ hpos]
  exact sub_le_sub (hmono (by change k - 1 ≤ Fintype.card X - 2; omega))
    (hmono (by change 0 ≤ k - 2; omega))
end EigGapWidth

section SandwichEngine
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Projection mass `\label{eq:spectral-projection-mass}`
$a_j(\mathcal O) = \|Q_{\mathcal O} u_j\|_\pi^2$. -/
noncomputable def projMassOf (π : X → ℝ) (u : Fin (Fintype.card X - 1) → X → ℝ)
    (O : Finpartition (Finset.univ : Finset X)) (j : Fin (Fintype.card X - 1)) : ℝ :=
  l2Inner π (centeredGibbs π O *ᵥ u j) (centeredGibbs π O *ᵥ u j)
lemma projMassOf_def (π : X → ℝ) (u : Fin (Fintype.card X - 1) → X → ℝ)
    (O : Finpartition (Finset.univ : Finset X)) (j : Fin (Fintype.card X - 1)) :
    projMassOf π u O j = l2Inner π (centeredGibbs π O *ᵥ u j) (centeredGibbs π O *ᵥ u j) := by rfl
lemma projMassOf_nonneg {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    (u : Fin (Fintype.card X - 1) → X → ℝ) (O : Finpartition (Finset.univ : Finset X))
    (j : Fin (Fintype.card X - 1)) : 0 ≤ projMassOf π u O j :=
  l2Inner_centeredGibbs_nonneg hπ_pos O (u j)
lemma projMassOf_le_one {B : Matrix X X ℝ} {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {μ : Fin (Fintype.card X - 1) → ℝ}
    {u : Fin (Fintype.card X - 1) → X → ℝ} (hu : IsEigenbasisFor B π μ u)
    (O : Finpartition (Finset.univ : Finset X)) (j : Fin (Fintype.card X - 1)) :
    projMassOf π u O j ≤ 1 := by
  rw [projMassOf_def]; refine (l2Inner_centeredGibbs_le_self hπ_pos O hπ (u j)).trans_eq ?_
  simpa using ((isEigenbasisFor_def B π μ u).mp hu).2.1 j j
lemma sum_projMassOf {B : Matrix X X ℝ} {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {μ : Fin (Fintype.card X - 1) → ℝ}
    {u : Fin (Fintype.card X - 1) → X → ℝ} (hu : IsEigenbasisFor B π μ u)
    (O : Finpartition (Finset.univ : Finset X)) :
    ∑ j : Fin (Fintype.card X - 1), projMassOf π u O j = (O.parts.card : ℝ) - 1 :=
  sum_l2Inner_centeredGibbs_eq hπ hπ_pos hu O

private lemma sum_filter_lt_eq_fin {n m : ℕ} (hm : m ≤ n) (f : Fin n → ℝ) :
    (∑ j : Fin n, if j.1 < m then f j else 0) =
      ∑ j : Fin m, f ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩ := by
  rw [← sum_filter]
  exact Finset.sum_bij (fun j hj ↦ ⟨j.1, (mem_filter.mp hj).2⟩) (fun _ _ ↦ mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
    (fun i _ ↦ ⟨⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩, mem_filter.mpr ⟨mem_univ _, i.2⟩, rfl⟩)
    fun _ _ ↦ rfl

/-- Mass-balance identity (`\label{eq:mass-balance}`) for any eigenbasis `u`:
$\sum_{j=k}^{n-1} a_j(\mathcal O) = \sum_{j=1}^{k-1} (1 - a_j(\mathcal O)) = \delta(\mathcal O)$. -/
theorem mass_balance {B : Matrix X X ℝ} {π : X → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {μ : Fin (Fintype.card X - 1) → ℝ} {u : Fin (Fintype.card X - 1) → X → ℝ}
    (hu : IsEigenbasisFor B π μ u) {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card X - 1)
    (O : Finpartition (Finset.univ : Finset X)) (hO : O.parts.card = k) :
    (∑ j : Fin (Fintype.card X - 1), if k - 1 ≤ j.1 then projMassOf π u O j else 0) =
        spectralRoundingErr π u k O ∧
      (∑ j : Fin (k - 1), (1 - projMassOf π u O ⟨j.1, by omega⟩)) =
        spectralRoundingErr π u k O := by
  have hk_le : k - 1 ≤ Fintype.card X - 1 := by omega
  have hbot : spectralRoundingErr π u k O =
      ∑ j : Fin (k - 1), (1 - projMassOf π u O ⟨j.1, by omega⟩) := by
    rw [spectralRoundingErr_def, roundingErrOf_eq_sub_sum_l2Inner_centeredGibbs hπ hπ_pos
      (bottomFrame_mem_centeredSubspace hu hk_le)
      (fun j ↦ by simpa using l2Inner_bottomFrame hu hk_le j j) O]
    exact sum_congr rfl fun j _ ↦ by rw [bottomFrame_apply u hk_le j, projMassOf_def]
  have hsum := sum_projMassOf hπ hπ_pos hu O; rw [hO] at hsum
  have hsplit : ∑ j : Fin (Fintype.card X - 1), (if j.1 < k - 1 then projMassOf π u O j else 0) +
      ∑ j : Fin (Fintype.card X - 1), (if k - 1 ≤ j.1 then projMassOf π u O j else 0) =
      (k : ℝ) - 1 := by
    rw [← sum_add_distrib, ← hsum]
    exact sum_congr rfl fun j _ ↦ by split_ifs <;> [omega; ring; ring; omega]
  have hsum_low : ∑ j : Fin (k - 1), (1 - projMassOf π u O ⟨j.1, by omega⟩) = ((k : ℝ) - 1) -
      ∑ j : Fin (k - 1), projMassOf π u O ⟨j.1, by omega⟩ := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  exact ⟨by linarith [sum_filter_lt_eq_fin hk_le (projMassOf π u O)], hbot.symm⟩

/-- General spectral sandwich engine for any monotone eigenbasis `IsEigenbasisFor B π μ u`:
$L_{k-1} + g \delta(\mathcal O) \le \mathrm{Tr}(Q_{\mathcal O} B) \le
L_{k-1} + W \delta(\mathcal O)$. -/
theorem trace_centeredGibbs_mul_sandwich {B : Matrix X X ℝ} {π : X → ℝ}
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) {μ : Fin (Fintype.card X - 1) → ℝ}
    (hmono : Monotone μ) {u : Fin (Fintype.card X - 1) → X → ℝ}
    (hu : IsEigenbasisFor B π μ u) {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card X - 1)
    (O : Finpartition (Finset.univ : Finset X)) (hO : O.parts.card = k) :
    sumBottomEigVals μ (k - 1) + eigGap μ k * spectralRoundingErr π u k O ≤
        (centeredGibbs π O * B).trace ∧ (centeredGibbs π O * B).trace ≤
        sumBottomEigVals μ (k - 1) + eigWidth μ * spectralRoundingErr π u k O := by
  have hpos : 0 < Fintype.card X - 1 := by omega
  have ⟨hhi, hlo⟩ := mass_balance hπ hπ_pos hu hk2 hkn O hO
  have htr : (centeredGibbs π O * B).trace =
      ∑ j : Fin (Fintype.card X - 1), μ j * projMassOf π u O j :=
    (trace_centeredGibbs_mul_eq_sum_eigenbasis hπ hπ_pos hu O).trans
      (sum_congr rfl fun j _ ↦ by rw [projMassOf_def])
  have hlow_sub := sum_filter_lt_eq_fin (by omega : k - 1 ≤ Fintype.card X - 1)
    fun j ↦ μ j * (1 - projMassOf π u O j)
  have hdiff : (centeredGibbs π O * B).trace - sumBottomEigVals μ (k - 1) =
      (∑ j : Fin (Fintype.card X - 1), if k - 1 ≤ j.1 then μ j * projMassOf π u O j else 0) -
      ∑ j : Fin (k - 1), μ ⟨j.1, by omega⟩ * (1 - projMassOf π u O ⟨j.1, by omega⟩) := by
    rw [htr, sumBottomEigVals_def, ← hlow_sub, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ ↦ by split_ifs <;> [omega; ring; ring; omega]
  have ha_nn (j) := projMassOf_nonneg hπ_pos u O j
  have ha_le (j : Fin (Fintype.card X - 1)) := sub_nonneg.mpr (projMassOf_le_one hπ hπ_pos hu O j)
  have h1_lb : μ ⟨k - 1, by omega⟩ * spectralRoundingErr π u k O ≤
      ∑ j : Fin (Fintype.card X - 1), if k - 1 ≤ j.1 then μ j * projMassOf π u O j else 0 := by
    rw [← hhi, mul_sum]; refine sum_le_sum fun j _ ↦ ?_; split_ifs with hj
    · exact mul_le_mul_of_nonneg_right (hmono (Fin.mk_le_mk.mpr hj)) (ha_nn j)
    · rw [mul_zero]
  have h2_ub : (∑ j : Fin (k - 1), μ ⟨j.1, by omega⟩ * (1 - projMassOf π u O ⟨j.1, by omega⟩)) ≤
      μ ⟨k - 2, by omega⟩ * spectralRoundingErr π u k O := by
    rw [← hlo, mul_sum]; exact sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
      (hmono (Fin.mk_le_mk.mpr (by omega : j.1 ≤ k - 2))) (ha_le ⟨j.1, by omega⟩)
  have h1_ub : (∑ j : Fin (Fintype.card X - 1),
        if k - 1 ≤ j.1 then μ j * projMassOf π u O j else 0) ≤
      μ ⟨Fintype.card X - 2, by omega⟩ * spectralRoundingErr π u k O := by
    rw [← hhi, mul_sum]; refine sum_le_sum fun j _ ↦ ?_; split_ifs with hj
    · exact mul_le_mul_of_nonneg_right (hmono (Fin.mk_le_mk.mpr (by omega))) (ha_nn j)
    · rw [mul_zero]
  have h2_lb : μ ⟨0, hpos⟩ * spectralRoundingErr π u k O ≤
      ∑ j : Fin (k - 1), μ ⟨j.1, by omega⟩ * (1 - projMassOf π u O ⟨j.1, by omega⟩) := by
    rw [← hlo, mul_sum]; exact sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
      (hmono (Fin.mk_le_mk.mpr (by omega : 0 ≤ j.1))) (ha_le ⟨j.1, by omega⟩)
  rw [eigGap_eq μ hk2 hkn, eigWidth_eq μ hpos]; constructor <;> linarith

/-- Spectral gap `\label{eq:g-W}` $g = \eta_k - \eta_{k-1}$ of $P^2$ on $\ell^2_0(\pi)$. -/
noncomputable def spectralGap {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    (k : ℕ) : ℝ := eigGap (sqEigVal hP hrev hπ hπ_pos) k
lemma spectralGap_def {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) (k : ℕ) :
    spectralGap hP hrev hπ hπ_pos k = eigGap (sqEigVal hP hrev hπ hπ_pos) k := by rfl
lemma spectralGap_eq {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card X - 1) :
    spectralGap hP hrev hπ hπ_pos k = sqEigVal hP hrev hπ hπ_pos ⟨k - 1, by omega⟩ -
      sqEigVal hP hrev hπ hπ_pos ⟨k - 2, by omega⟩ := eigGap_eq _ hk2 hkn
lemma spectralGap_nonneg {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card X - 1) : 0 ≤ spectralGap hP hrev hπ hπ_pos k :=
  eigGap_nonneg (monotone_sqEigVal hP hrev hπ hπ_pos) hk2 hkn

/-- Spectral width `\label{eq:g-W}` $W = \eta_{n-1} - \eta_1$ of $P^2$ on $\ell^2_0(\pi)$. -/
noncomputable def spectralWidth {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) : ℝ :=
  eigWidth (sqEigVal hP hrev hπ hπ_pos)
lemma spectralWidth_def {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) :
    spectralWidth hP hrev hπ hπ_pos = eigWidth (sqEigVal hP hrev hπ hπ_pos) := by rfl
lemma spectralWidth_eq {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    (hpos : 0 < Fintype.card X - 1) :
    spectralWidth hP hrev hπ hπ_pos = sqEigVal hP hrev hπ hπ_pos ⟨Fintype.card X - 2, by omega⟩ -
      sqEigVal hP hrev hπ hπ_pos ⟨0, hpos⟩ := eigWidth_eq _ hpos
lemma spectralWidth_nonneg {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) :
    0 ≤ spectralWidth hP hrev hπ hπ_pos := eigWidth_nonneg (monotone_sqEigVal hP hrev hπ hπ_pos)
lemma spectralGap_le_spectralWidth {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card X - 1) :
    spectralGap hP hrev hπ hπ_pos k ≤ spectralWidth hP hrev hπ hπ_pos :=
  eigGap_le_eigWidth (monotone_sqEigVal hP hrev hπ hπ_pos) hk2 hkn

/-- Theorem 2 (`\label{thm:k-sandwich}`, `\label{eq:k-sandwich}`):
$L_{k-1} + g\,\delta(\mathcal O) \le F(\mathcal O) \le L_{k-1} + W\,\delta(\mathcal O)$. -/
theorem kSandwich {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {u : Fin (Fintype.card X - 1) → X → ℝ}
    (hu : IsEigenbasisFor (P ^ 2) π (sqEigVal hP hrev hπ hπ_pos) u)
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card X - 1)
    (O : Finpartition (Finset.univ : Finset X)) (hO : O.parts.card = k) :
    relaxedLowerBound hP hrev hπ hπ_pos k +
        spectralGap hP hrev hπ hπ_pos k * spectralRoundingErr π u k O ≤ frobeniusObj P π O ∧
      frobeniusObj P π O ≤ relaxedLowerBound hP hrev hπ hπ_pos k +
        spectralWidth hP hrev hπ hπ_pos * spectralRoundingErr π u k O := by
  rw [frobeniusObj_eq_trace hP hrev hπ hπ_pos O, relaxedLowerBound_def, spectralGap_def,
    spectralWidth_def]
  exact trace_centeredGibbs_mul_sandwich hπ hπ_pos (monotone_sqEigVal hP hrev hπ hπ_pos) hu
    hk2 hkn O hO

end SandwichEngine

/-! ### 4. Multiway Spectral Sweep and Algorithmic Guarantees -/

section MultiwayAlgorithm
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Existence of a $k$-block partition of `Finset.univ` whenever $1 \le k \le |X|$. -/
lemma exists_finpartition_card {k : ℕ} (hk1 : 1 ≤ k) (hkX : k ≤ Fintype.card X) :
    ∃ O : Finpartition (Finset.univ : Finset X), O.parts.card = k := by
  let b : X → Fin k := fun x ↦ ⟨min (Fintype.equivFin X x).1 (k - 1), by omega⟩
  have hb : Function.Surjective b := fun i ↦ ⟨(Fintype.equivFin X).symm ⟨i.1, by omega⟩,
    Fin.ext (by simp only [b, Equiv.apply_symm_apply]; omega)⟩
  let fiber (i : Fin k) : Finset X := univ.filter (fun x ↦ b x = i)
  have hne (i : Fin k) : (fiber i).Nonempty :=
    let ⟨x, hx⟩ := hb i; ⟨x, mem_filter.mpr ⟨mem_univ x, hx⟩⟩
  have hinj : Function.Injective fiber := fun i j hij ↦ by
    obtain ⟨x, hx⟩ := hne i; have hx' : x ∈ fiber j := hij ▸ hx
    exact (mem_filter.mp hx).2.symm.trans (mem_filter.mp hx').2
  refine ⟨⟨univ.image fiber, Finset.supIndep_iff_pairwiseDisjoint.mpr fun A hA B hB hAB ↦ ?_,
    eq_univ_iff_forall.mpr fun x ↦ Finset.mem_sup.mpr ⟨fiber (b x),
      mem_image_of_mem _ (mem_univ _), mem_filter.mpr ⟨mem_univ x, rfl⟩⟩, fun hm ↦ ?_⟩, ?_⟩
  · obtain ⟨i, _, rfl⟩ := mem_image.mp hA; obtain ⟨j, _, rfl⟩ := mem_image.mp hB
    exact Finset.disjoint_left.mpr fun x hi hj ↦
      hAB (congrArg fiber ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2))
  · obtain ⟨i, _, hi⟩ := mem_image.mp hm; obtain ⟨x, hx⟩ := hne i
    rw [Finset.bot_eq_empty] at hi; rw [hi] at hx; exact Finset.notMem_empty x hx
  · exact (Finset.card_image_of_injective _ hinj).trans (by rw [card_univ, Fintype.card_fin])

/-- Index of a candidate partition minimizing `obj` (`\label{alg:multiway-sweep}`). -/
noncomputable def multiwaySweepSelectIdx {ℓ : ℕ}
    (cands : Fin ℓ → Finpartition (Finset.univ : Finset X)) (hℓ : 0 < ℓ)
    (obj : Finpartition (Finset.univ : Finset X) → ℝ) : Fin ℓ :=
  Classical.choose (Finset.exists_min_image univ (fun s ↦ obj (cands s)) ⟨⟨0, hℓ⟩, mem_univ _⟩)

/-- Rescoring step of Algorithm 2 (`\label{alg:multiway-sweep}`): selects a candidate partition
attaining minimum `obj`. -/
noncomputable def multiwaySweepSelect {ℓ : ℕ}
    (cands : Fin ℓ → Finpartition (Finset.univ : Finset X)) (hℓ : 0 < ℓ)
    (obj : Finpartition (Finset.univ : Finset X) → ℝ) : Finpartition (Finset.univ : Finset X) :=
  cands (multiwaySweepSelectIdx cands hℓ obj)
lemma multiwaySweepSelect_def {ℓ : ℕ} (cands : Fin ℓ → Finpartition (Finset.univ : Finset X))
    (hℓ : 0 < ℓ) (obj : Finpartition (Finset.univ : Finset X) → ℝ) :
    multiwaySweepSelect cands hℓ obj = cands (multiwaySweepSelectIdx cands hℓ obj) := by rfl
lemma multiwaySweepSelect_mem {ℓ : ℕ} (cands : Fin ℓ → Finpartition (Finset.univ : Finset X))
    (hℓ : 0 < ℓ) (obj : Finpartition (Finset.univ : Finset X) → ℝ) :
    ∃ s : Fin ℓ, multiwaySweepSelect cands hℓ obj = cands s := ⟨_, rfl⟩
lemma multiwaySweepSelect_card {ℓ k : ℕ} (cands : Fin ℓ → Finpartition (Finset.univ : Finset X))
    (hℓ : 0 < ℓ) (hcands : ∀ s : Fin ℓ, (cands s).parts.card = k)
    (obj : Finpartition (Finset.univ : Finset X) → ℝ) :
    (multiwaySweepSelect cands hℓ obj).parts.card = k := hcands _
lemma multiwaySweepSelect_le {ℓ : ℕ} (cands : Fin ℓ → Finpartition (Finset.univ : Finset X))
    (hℓ : 0 < ℓ) (obj : Finpartition (Finset.univ : Finset X) → ℝ) (s : Fin ℓ) :
    obj (multiwaySweepSelect cands hℓ obj) ≤ obj (cands s) :=
  (Classical.choose_spec (Finset.exists_min_image univ (fun t ↦ obj (cands t))
    ⟨⟨0, hℓ⟩, mem_univ _⟩)).2 s (mem_univ s)

/-- Minimum value $\overline{f}_\ell = \min_{s \in \llbracket \ell \rrbracket} f(\mathcal O^{(s)})$
across candidates. -/
noncomputable def minCandidateVal {ℓ : ℕ} (cands : Fin ℓ → Finpartition (Finset.univ : Finset X))
    (hℓ : 0 < ℓ) (f : Finpartition (Finset.univ : Finset X) → ℝ) : ℝ :=
  univ.inf' ⟨⟨0, hℓ⟩, mem_univ _⟩ (fun s ↦ f (cands s))
lemma minCandidateVal_def {ℓ : ℕ} (cands : Fin ℓ → Finpartition (Finset.univ : Finset X))
    (hℓ : 0 < ℓ) (f : Finpartition (Finset.univ : Finset X) → ℝ) : minCandidateVal cands hℓ f =
      univ.inf' ⟨⟨0, hℓ⟩, mem_univ _⟩ (fun s ↦ f (cands s)) := by rfl
lemma exists_minCandidateVal {ℓ : ℕ} (cands : Fin ℓ → Finpartition (Finset.univ : Finset X))
    (hℓ : 0 < ℓ) (f : Finpartition (Finset.univ : Finset X) → ℝ) :
    ∃ s : Fin ℓ, f (cands s) = minCandidateVal cands hℓ f :=
  let ⟨s, _, hs⟩ := exists_mem_eq_inf' ⟨⟨0, hℓ⟩, mem_univ _⟩ (fun s ↦ f (cands s)); ⟨s, hs.symm⟩
lemma minCandidateVal_le {ℓ : ℕ} (cands : Fin ℓ → Finpartition (Finset.univ : Finset X))
    (hℓ : 0 < ℓ) (f : Finpartition (Finset.univ : Finset X) → ℝ) (s : Fin ℓ) :
    minCandidateVal cands hℓ f ≤ f (cands s) := inf'_le _ (mem_univ s)

/-- Optimal value $f_k^* = \min_{|\mathcal O| = k} f(\mathcal O)$ over all $k$-block
partitions. -/
noncomputable def optPartitionObj (f : Finpartition (Finset.univ : Finset X) → ℝ) (k : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ O : Finpartition (Finset.univ : Finset X), O.parts.card = k ∧ r = f O}
lemma optPartitionObj_def (f : Finpartition (Finset.univ : Finset X) → ℝ) (k : ℕ) :
    optPartitionObj f k = sInf {r : ℝ | ∃ O : Finpartition (Finset.univ : Finset X),
      O.parts.card = k ∧ r = f O} := by rfl

private lemma finite_optPartitionSet (f : Finpartition (Finset.univ : Finset X) → ℝ) (k : ℕ) :
    ({r : ℝ | ∃ O : Finpartition (Finset.univ : Finset X),
      O.parts.card = k ∧ r = f O} : Set ℝ).Finite := by
  have : Finite (Finpartition (Finset.univ : Finset X)) :=
    Finite.of_injective (fun O ↦ O.parts) (fun _ _ h ↦ Finpartition.ext h)
  exact ((Set.toFinite {O : Finpartition (Finset.univ : Finset X) |
    O.parts.card = k}).image f).subset fun r ⟨O, hO, hr⟩ ↦ ⟨O, hO, hr.symm⟩

lemma exists_optPartitionObj (f : Finpartition (Finset.univ : Finset X) → ℝ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkX : k ≤ Fintype.card X) :
    ∃ O : Finpartition (Finset.univ : Finset X), O.parts.card = k ∧ f O = optPartitionObj f k :=
  have hne : ({r : ℝ | ∃ O : Finpartition (Finset.univ : Finset X),
      O.parts.card = k ∧ r = f O} : Set ℝ).Nonempty :=
    let ⟨O₀, hO₀⟩ := exists_finpartition_card hk1 hkX; ⟨f O₀, O₀, hO₀, rfl⟩
  let ⟨O, hO, hmin⟩ := hne.csInf_mem (finite_optPartitionSet f k); ⟨O, hO, hmin.symm⟩

lemma optPartitionObj_le (f : Finpartition (Finset.univ : Finset X) → ℝ)
    {O : Finpartition (Finset.univ : Finset X)} {k : ℕ} (hO : O.parts.card = k) :
    optPartitionObj f k ≤ f O := csInf_le (finite_optPartitionSet f k).bddBelow ⟨O, hO, rfl⟩

lemma optPartitionObj_nonneg {f : Finpartition (Finset.univ : Finset X) → ℝ} {k : ℕ}
    (hk1 : 1 ≤ k) (hkX : k ≤ Fintype.card X)
    (hf : ∀ O : Finpartition (Finset.univ : Finset X), O.parts.card = k → 0 ≤ f O) :
    0 ≤ optPartitionObj f k :=
  let ⟨O, hO, hmin⟩ := exists_optPartitionObj f hk1 hkX; hmin ▸ hf O hO

private lemma optPartitionObj_lb_of_sandwich
    (obj surr : Finpartition (Finset.univ : Finset X) → ℝ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkX : k ≤ Fintype.card X) {L g_eff W_eff : ℝ} (hg : 0 ≤ g_eff)
    (hsand : ∀ O : Finpartition (Finset.univ : Finset X), O.parts.card = k →
      L + g_eff * surr O ≤ obj O ∧ obj O ≤ L + W_eff * surr O) :
    L + g_eff * optPartitionObj surr k ≤ optPartitionObj obj k := by
  obtain ⟨Ostar, hOstar, _⟩ := exists_optPartitionObj obj hk1 hkX
  linarith [(hsand Ostar hOstar).1, mul_le_mul_of_nonneg_left (optPartitionObj_le surr hOstar) hg]

/-- Polymorphic algorithmic guarantee derived from any sandwich inequality
`L + g_eff * surr O ≤ obj O ≤ L + W_eff * surr O`. -/
theorem algorithmic_guarantee_of_sandwich (obj surr : Finpartition (Finset.univ : Finset X) → ℝ)
    {k ℓ : ℕ} (hk1 : 1 ≤ k) (hkX : k ≤ Fintype.card X) (hℓ : 0 < ℓ)
    (cands : Fin ℓ → Finpartition (Finset.univ : Finset X))
    (hcands : ∀ s : Fin ℓ, (cands s).parts.card = k) {L g_eff W_eff : ℝ} (hg : 0 ≤ g_eff)
    (hsand : ∀ O : Finpartition (Finset.univ : Finset X), O.parts.card = k →
      L + g_eff * surr O ≤ obj O ∧ obj O ≤ L + W_eff * surr O) :
    0 ≤ obj (multiwaySweepSelect cands hℓ obj) - optPartitionObj obj k ∧
      obj (multiwaySweepSelect cands hℓ obj) - optPartitionObj obj k ≤
        W_eff * minCandidateVal cands hℓ surr - g_eff * optPartitionObj surr k := by
  obtain ⟨smin, hsmin⟩ := exists_minCandidateVal cands hℓ surr
  have h2 := (hsand (cands smin) (hcands smin)).2; rw [hsmin] at h2
  exact ⟨sub_nonneg.mpr (optPartitionObj_le obj (multiwaySweepSelect_card cands hℓ hcands obj)),
    by linarith [optPartitionObj_lb_of_sandwich obj surr hk1 hkX hg hsand,
      multiwaySweepSelect_le cands hℓ obj smin]⟩

lemma rho_bound_of_sandwich (obj surr : Finpartition (Finset.univ : Finset X) → ℝ)
    {k ℓ : ℕ} (hk1 : 1 ≤ k) (hkX : k ≤ Fintype.card X) (hℓ : 0 < ℓ)
    (cands : Fin ℓ → Finpartition (Finset.univ : Finset X))
    (hcands : ∀ s : Fin ℓ, (cands s).parts.card = k) {L g_eff W_eff ρ : ℝ} (hg : 0 ≤ g_eff)
    (hW : 0 ≤ W_eff) (hsand : ∀ O : Finpartition (Finset.univ : Finset X), O.parts.card = k →
      L + g_eff * surr O ≤ obj O ∧ obj O ≤ L + W_eff * surr O)
    (hrho : minCandidateVal cands hℓ surr ≤ ρ * optPartitionObj surr k) :
    obj (multiwaySweepSelect cands hℓ obj) - optPartitionObj obj k ≤
      (ρ * W_eff - g_eff) * optPartitionObj surr k := by
  linarith [(algorithmic_guarantee_of_sandwich obj surr hk1 hkX hℓ cands hcands hg hsand).2,
    mul_le_mul_of_nonneg_left hrho hW]

lemma exact_minimizer_of_sandwich (obj surr : Finpartition (Finset.univ : Finset X) → ℝ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkX : k ≤ Fintype.card X) {L g_eff W_eff : ℝ} (hg : 0 ≤ g_eff)
    (hsand : ∀ O : Finpartition (Finset.univ : Finset X), O.parts.card = k →
      L + g_eff * surr O ≤ obj O ∧ obj O ≤ L + W_eff * surr O)
    (O : Finpartition (Finset.univ : Finset X)) (hO : O.parts.card = k)
    (hmin : surr O = optPartitionObj surr k) : 0 ≤ obj O - optPartitionObj obj k ∧
      obj O - optPartitionObj obj k ≤ (W_eff - g_eff) * optPartitionObj surr k := by
  have hO_ub := (hsand O hO).2; rw [hmin] at hO_ub
  exact ⟨sub_nonneg.mpr (optPartitionObj_le obj hO),
    by linarith [optPartitionObj_lb_of_sandwich obj surr hk1 hkX hg hsand]⟩

lemma a_posteriori_of_sandwich (obj surr : Finpartition (Finset.univ : Finset X) → ℝ)
    {k ℓ : ℕ} (hk1 : 1 ≤ k) (hkX : k ≤ Fintype.card X) (hℓ : 0 < ℓ)
    (cands : Fin ℓ → Finpartition (Finset.univ : Finset X)) {L g_eff W_eff : ℝ} (hg : 0 ≤ g_eff)
    (hsurr_nn : ∀ O : Finpartition (Finset.univ : Finset X), O.parts.card = k → 0 ≤ surr O)
    (hsand : ∀ O : Finpartition (Finset.univ : Finset X), O.parts.card = k →
      L + g_eff * surr O ≤ obj O ∧ obj O ≤ L + W_eff * surr O) :
    obj (multiwaySweepSelect cands hℓ obj) - optPartitionObj obj k ≤
      obj (multiwaySweepSelect cands hℓ obj) - L := by
  linarith [optPartitionObj_lb_of_sandwich obj surr hk1 hkX hg hsand,
    mul_nonneg hg (optPartitionObj_nonneg hk1 hkX hsurr_nn)]

lemma exact_subspace_of_sandwich (obj surr : Finpartition (Finset.univ : Finset X) → ℝ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkX : k ≤ Fintype.card X) {L g_eff W_eff : ℝ} (hg : 0 ≤ g_eff)
    (hsand : ∀ O : Finpartition (Finset.univ : Finset X), O.parts.card = k →
      L + g_eff * surr O ≤ obj O ∧ obj O ≤ L + W_eff * surr O)
    (hzero : optPartitionObj surr k = 0) : optPartitionObj obj k = L ∧
      ∃ O : Finpartition (Finset.univ : Finset X), O.parts.card = k ∧ surr O = 0 ∧ obj O = L := by
  obtain ⟨Os, hOs_card, hOs_val⟩ := exists_optPartitionObj surr hk1 hkX
  have hOs0 : surr Os = 0 := hOs_val.trans hzero
  have hOs_sand := hsand Os hOs_card; simp only [hOs0, mul_zero, add_zero] at hOs_sand
  have hOs_obj : obj Os = L := le_antisymm hOs_sand.2 hOs_sand.1
  have hopt_lb : L ≤ optPartitionObj obj k := by
    simpa [hzero] using optPartitionObj_lb_of_sandwich obj surr hk1 hkX hg hsand
  exact ⟨le_antisymm (hOs_obj ▸ optPartitionObj_le obj hOs_card) hopt_lb,
    Os, hOs_card, hOs0, hOs_obj⟩

/-- Corollary 2 (`\label{cor:k-algorithm}`, `\label{eq:k-data-bound}`): data-dependent suboptimality
bound for Algorithm 2 (`multiwaySweepSelect`) on `frobeniusObj`. -/
theorem kAlgorithm_data_bound {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {u : Fin (Fintype.card X - 1) → X → ℝ}
    (hu : IsEigenbasisFor (P ^ 2) π (sqEigVal hP hrev hπ hπ_pos) u)
    {k ℓ : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card X - 1) (hℓ : 0 < ℓ)
    (cands : Fin ℓ → Finpartition (Finset.univ : Finset X))
    (hcands : ∀ s : Fin ℓ, (cands s).parts.card = k) :
    0 ≤ frobeniusObj P π (multiwaySweepSelect cands hℓ (frobeniusObj P π)) -
        optPartitionObj (frobeniusObj P π) k ∧
      frobeniusObj P π (multiwaySweepSelect cands hℓ (frobeniusObj P π)) -
          optPartitionObj (frobeniusObj P π) k ≤
        spectralWidth hP hrev hπ hπ_pos * minCandidateVal cands hℓ (spectralRoundingErr π u k) -
          spectralGap hP hrev hπ hπ_pos k * optPartitionObj (spectralRoundingErr π u k) k :=
  algorithmic_guarantee_of_sandwich (frobeniusObj P π) (spectralRoundingErr π u k) (by omega)
    (by omega) hℓ cands hcands (spectralGap_nonneg hP hrev hπ hπ_pos hk2 hkn)
    (kSandwich hP hrev hπ hπ_pos hu hk2 hkn)

/-- Corollary 2 (`eq:k-rho-bound`): $\rho$-approximation bound for weighted $k$-means
candidates. -/
theorem kAlgorithm_rho_bound {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {u : Fin (Fintype.card X - 1) → X → ℝ}
    (hu : IsEigenbasisFor (P ^ 2) π (sqEigVal hP hrev hπ hπ_pos) u)
    {k ℓ : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card X - 1) (hℓ : 0 < ℓ)
    (cands : Fin ℓ → Finpartition (Finset.univ : Finset X))
    (hcands : ∀ s : Fin ℓ, (cands s).parts.card = k) {ρ : ℝ}
    (hrho : minCandidateVal cands hℓ (spectralRoundingErr π u k) ≤
      ρ * optPartitionObj (spectralRoundingErr π u k) k) :
    frobeniusObj P π (multiwaySweepSelect cands hℓ (frobeniusObj P π)) -
        optPartitionObj (frobeniusObj P π) k ≤
      (ρ * spectralWidth hP hrev hπ hπ_pos - spectralGap hP hrev hπ hπ_pos k) *
        optPartitionObj (spectralRoundingErr π u k) k :=
  rho_bound_of_sandwich (frobeniusObj P π) (spectralRoundingErr π u k) (by omega) (by omega) hℓ
    cands hcands (spectralGap_nonneg hP hrev hπ hπ_pos hk2 hkn)
    (spectralWidth_nonneg hP hrev hπ hπ_pos) (kSandwich hP hrev hπ hπ_pos hu hk2 hkn) hrho

/-- Corollary 2 (`eq:k-exact-delta`): every exact minimizer of $\delta$ satisfies
$0 \le F(\mathcal O) - F_k^* \le (W - g)\delta_k^*$. -/
theorem kAlgorithm_exact_minimizer_bound {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {u : Fin (Fintype.card X - 1) → X → ℝ}
    (hu : IsEigenbasisFor (P ^ 2) π (sqEigVal hP hrev hπ hπ_pos) u)
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card X - 1)
    (O : Finpartition (Finset.univ : Finset X)) (hO : O.parts.card = k)
    (hmin : spectralRoundingErr π u k O = optPartitionObj (spectralRoundingErr π u k) k) :
    0 ≤ frobeniusObj P π O - optPartitionObj (frobeniusObj P π) k ∧
      frobeniusObj P π O - optPartitionObj (frobeniusObj P π) k ≤
        (spectralWidth hP hrev hπ hπ_pos - spectralGap hP hrev hπ hπ_pos k) *
          optPartitionObj (spectralRoundingErr π u k) k :=
  exact_minimizer_of_sandwich (frobeniusObj P π) (spectralRoundingErr π u k) (by omega)
    (by omega) (spectralGap_nonneg hP hrev hπ hπ_pos hk2 hkn)
    (kSandwich hP hrev hπ hπ_pos hu hk2 hkn) O hO hmin

/-- Computable a posteriori suboptimality certificate (`eq:a-posteriori`):
$F(\widehat{\mathcal O}_F) - F_k^* \le F(\widehat{\mathcal O}_F) - L_{k-1}$. -/
theorem kAlgorithm_a_posteriori {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {k ℓ : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card X - 1) (hℓ : 0 < ℓ)
    (cands : Fin ℓ → Finpartition (Finset.univ : Finset X)) :
    frobeniusObj P π (multiwaySweepSelect cands hℓ (frobeniusObj P π)) -
        optPartitionObj (frobeniusObj P π) k ≤
      frobeniusObj P π (multiwaySweepSelect cands hℓ (frobeniusObj P π)) -
        relaxedLowerBound hP hrev hπ hπ_pos k :=
  a_posteriori_of_sandwich (frobeniusObj P π) (spectralRoundingErr π (sqEigFun hP hrev hπ hπ_pos) k)
    (by omega) (by omega) hℓ cands (spectralGap_nonneg hP hrev hπ hπ_pos hk2 hkn)
    (fun O _ ↦ spectralRoundingErr_nonneg (fun x ↦ (hπ_pos x).le) _ k O)
    (kSandwich hP hrev hπ hπ_pos (isEigenbasisFor_sqEigFun hP hrev hπ hπ_pos) hk2 hkn)

/-- Exactness when $\delta_k^* = 0$: the spectral subspace $\mathcal U_{k-1}$ equals
$\mathcal V_{\mathcal O}$ for some $k$-block partition $\mathcal O$, and both attain $L_{k-1}$. -/
theorem kAlgorithm_exact_subspace {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {u : Fin (Fintype.card X - 1) → X → ℝ}
    (hu : IsEigenbasisFor (P ^ 2) π (sqEigVal hP hrev hπ hπ_pos) u)
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card X - 1)
    (hzero : optPartitionObj (spectralRoundingErr π u k) k = 0) :
    optPartitionObj (frobeniusObj P π) k = relaxedLowerBound hP hrev hπ hπ_pos k ∧
      ∃ O : Finpartition (Finset.univ : Finset X), O.parts.card = k ∧
        spectralRoundingErr π u k O = 0 ∧
        spectralSubspace π u k = centeredBlockEuclidSubspace π O ∧
        frobeniusObj P π O = relaxedLowerBound hP hrev hπ hπ_pos k :=
  have ⟨hopt, O, hO, hO0, hO_obj⟩ := exact_subspace_of_sandwich (frobeniusObj P π)
    (spectralRoundingErr π u k) (by omega) (by omega)
    (spectralGap_nonneg hP hrev hπ hπ_pos hk2 hkn) (kSandwich hP hrev hπ hπ_pos hu hk2 hkn) hzero
  ⟨hopt, O, hO, hO0,
    (spectralRoundingErr_eq_zero_iff_subspace_eq hP hrev hπ hπ_pos hu hk2 hkn O hO).mp hO0, hO_obj⟩

end MultiwayAlgorithm

end Papers.arxiv_2608_21466
