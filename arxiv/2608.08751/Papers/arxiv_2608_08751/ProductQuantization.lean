module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuemeng Xu, Zongxi Liu, Junyu Long, Yiming
   Huang, Jiarui Guo, Yangyujia Wang, Jiachen Xu, Dongyuan Yu, Zongwei Lv, Tong Yang,
   "InSituANN: Revisiting IVF for PCIe-Efficient Billion-Scale Vector Search", arXiv:2608.08751,
   https://arxiv.org/abs/2608.08751. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08751.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Product Quantization, Asymmetric Distance Computation, and Residual-PQ

This module formalizes the mathematical properties of Product Quantization (PQ), Asymmetric
Distance Computation (ADC), and Residual-PQ candidate scoring used in InSituANN-PQ
(`arXiv:2608.08751`, §2.2 `main.tex:365-408` and §4.3 `main.tex:610-644`):

- Orthogonal subspace Pythagorean decomposition (`norm_sq_eq_sum_subvec`,
  `norm_sub_sq_eq_sum_subvec`).
- Existence and exact global product-codebook optimality of subspace-wise PQ encoding
  (Equation (3), `PQCodebook.exists_isPQCode`, `PQCodebook.isPQCode_iff_global_optimal`).
- Exact ADC reconstruction identity and triangle-inequality distortion bound
  (Equations (4)-(5), `PQCodebook.adcDist_eq_sq_dist_decode`, `PQCodebook.adc_dist_error_le`).
- Residual-PQ exact reconstruction identity and distortion bound
  (`PQCodebook.residualADCDist_eq_sq_dist`, `PQCodebook.residualPQ_dist_error_le`,
  `PQCodebook.isPQCode_residual_global_optimal`).
- Cluster centroid variance decomposition (`cluster_sq_dist_decomp`) and residual energy
  reduction (`residual_energy_le_raw_energy`, `residual_energy_lt_raw_energy_of_mean_ne_zero`).
-/

namespace Papers.arxiv_2608_08751

public section

/-! ### Orthogonal Subspace Decomposition (§2.2) -/

/-- Orthogonal subspace Pythagorean identity: the squared L2 norm of `x ∈ ℝ^{M * s}` equals the
sum of the squared L2 norms of its `M` disjoint `s`-dimensional sub-vectors (`main.tex:375-378`).
-/
theorem norm_sq_eq_sum_subvec {M s : ℕ} (x : EuclideanSpace ℝ (Fin (M * s))) :
    ‖x‖ ^ 2 = ∑ m : Fin M, ‖subvec x m‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  calc
    ∑ p : Fin (M * s), ‖x p‖ ^ 2
        = ∑ q : Fin M × Fin s, ‖x (finProdFinEquiv q)‖ ^ 2 :=
          (Equiv.sum_comp finProdFinEquiv fun p ↦ ‖x p‖ ^ 2).symm
    _ = ∑ m : Fin M, ∑ j : Fin s, ‖x (finProdFinEquiv (m, j))‖ ^ 2 :=
          Fintype.sum_prod_type _
    _ = ∑ m : Fin M, ‖subvec x m‖ ^ 2 := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [subvec_apply]

/-- Squared L2 distance decomposes additively across the `M` disjoint PQ subspaces. -/
theorem norm_sub_sq_eq_sum_subvec {M s : ℕ} (x y : EuclideanSpace ℝ (Fin (M * s))) :
    ‖x - y‖ ^ 2 = ∑ m : Fin M, ‖subvec x m - subvec y m‖ ^ 2 := by
  rw [norm_sq_eq_sum_subvec (x - y)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [subvec_sub]

/-! ### Product Quantization Encoding and ADC (Equations (3)-(5), §2.2) -/

namespace PQCodebook

variable {M s K : ℕ}

/-- Every vector `x ∈ ℝ^{M * s}` admits an optimal PQ encoding whenever each subspace codebook is
nonempty (`0 < K`, Equation (3), `main.tex:382-386`). -/
theorem exists_isPQCode (cb : PQCodebook M s K) (hK : 0 < K)
    (x : EuclideanSpace ℝ (Fin (M * s))) :
    ∃ code : Fin M → Fin K, cb.IsPQCode x code := by
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  have hsub : ∀ m : Fin M, ∃ j : Fin K, ∀ j' : Fin K,
      ‖subvec x m - cb.codeword m j‖ ^ 2 ≤ ‖subvec x m - cb.codeword m j'‖ ^ 2 := by
    intro m
    obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ
      (fun j' : Fin K ↦ ‖subvec x m - cb.codeword m j'‖ ^ 2) hne
    exact ⟨j, fun j' ↦ hj j' (Finset.mem_univ j')⟩
  choose code hcode using hsub
  exact ⟨code, (cb.isPQCode_iff x code).mpr hcode⟩

/-- Independent subspace quantization (Equation (3)) is globally optimal over all `K^M` product
codewords if and only if each subspace codeword minimizes subspace squared L2 error. -/
theorem isPQCode_iff_global_optimal (cb : PQCodebook M s K)
    (x : EuclideanSpace ℝ (Fin (M * s))) (code : Fin M → Fin K) :
    cb.IsPQCode x code ↔
      ∀ other : Fin M → Fin K, ‖x - cb.decode code‖ ^ 2 ≤ ‖x - cb.decode other‖ ^ 2 := by
  classical
  constructor
  · intro hcode other
    rw [norm_sub_sq_eq_sum_subvec, norm_sub_sq_eq_sum_subvec]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [subvec_decode, subvec_decode]
    exact (cb.isPQCode_iff x code).mp hcode m (other m)
  · intro hglob
    rw [isPQCode_iff]
    intro m j
    let other : Fin M → Fin K := Function.update code m j
    have hle := hglob other
    rw [norm_sub_sq_eq_sum_subvec, norm_sub_sq_eq_sum_subvec] at hle
    have hsplit_left :
        ∑ m' : Fin M, ‖subvec x m' - subvec (cb.decode code) m'‖ ^ 2 =
          ‖subvec x m - cb.codeword m (code m)‖ ^ 2 +
            ∑ m' ∈ Finset.univ.erase m, ‖subvec x m' - cb.codeword m' (code m')‖ ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
      simp [subvec_decode]
    have hsplit_right :
        ∑ m' : Fin M, ‖subvec x m' - subvec (cb.decode other) m'‖ ^ 2 =
          ‖subvec x m - cb.codeword m j‖ ^ 2 +
            ∑ m' ∈ Finset.univ.erase m, ‖subvec x m' - cb.codeword m' (code m')‖ ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
      congr 1
      · simp [other, subvec_decode]
      · refine Finset.sum_congr rfl fun m' hm' ↦ ?_
        have hne : m' ≠ m := (Finset.mem_erase.mp hm').1
        simp [other, hne, subvec_decode]
    rw [hsplit_left, hsplit_right] at hle
    linarith

/-- Exact ADC reconstruction identity (Equations (4)-(5), `main.tex:393-402`): summing the `M`
subspace lookup table entries equals the exact squared L2 distance from `q` to the decoded
codeword `cb.decode code`. -/
theorem adcDist_eq_sq_dist_decode (cb : PQCodebook M s K)
    (q : EuclideanSpace ℝ (Fin (M * s))) (code : Fin M → Fin K) :
    cb.adcDist q code = ‖q - cb.decode code‖ ^ 2 := by
  rw [adcDist_eq_sum, norm_sub_sq_eq_sum_subvec]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [adcLUT_apply, subvec_decode]

/-- Square root of the ADC distance estimate equals the exact Euclidean distance from `q` to the
PQ-reconstructed vector `cb.decode code`. -/
theorem sqrt_adcDist_eq_dist_decode (cb : PQCodebook M s K)
    (q : EuclideanSpace ℝ (Fin (M * s))) (code : Fin M → Fin K) :
    Real.sqrt (cb.adcDist q code) = dist q (cb.decode code) := by
  rw [adcDist_eq_sq_dist_decode, Real.sqrt_sq (norm_nonneg _), dist_eq_norm]

/-- Triangle-inequality ADC approximation error bound: the difference between true Euclidean
distance `dist q x` and the ADC estimate `√(adcDist q code)` is bounded by the quantization
reconstruction error `dist x (cb.decode code)`. -/
theorem adc_dist_error_le (cb : PQCodebook M s K) (q x : EuclideanSpace ℝ (Fin (M * s)))
    (code : Fin M → Fin K) :
    |dist q x - Real.sqrt (cb.adcDist q code)| ≤ dist x (cb.decode code) := by
  rw [sqrt_adcDist_eq_dist_decode, abs_sub_le_iff]
  constructor
  · have h := dist_triangle q (cb.decode code) x
    rw [dist_comm (cb.decode code) x] at h
    linarith
  · have h := dist_triangle q x (cb.decode code)
    linarith

/-- Zero reconstruction error makes ADC exact. -/
theorem adcDist_exact_of_decode_eq (cb : PQCodebook M s K)
    (q x : EuclideanSpace ℝ (Fin (M * s))) (code : Fin M → Fin K)
    (hdec : cb.decode code = x) : cb.adcDist q code = ‖q - x‖ ^ 2 := by
  rw [adcDist_eq_sq_dist_decode, hdec]

/-! ### Residual-PQ Exact Identity and Distortion Bound (§4.3) -/

/-- Exact Residual-PQ identity (`main.tex:630-640`): summing the residual lookup table entries for
query residual `r_q = q - c` equals the exact squared L2 distance from `q` to the reconstructed
vector `c + r̂ = cb.decodeResidual c code`. -/
theorem residualADCDist_eq_sq_dist (cb : PQCodebook M s K)
    (q c : EuclideanSpace ℝ (Fin (M * s))) (code : Fin M → Fin K) :
    cb.residualADCDist q c code = ‖q - cb.decodeResidual c code‖ ^ 2 := by
  rw [residualADCDist_eq_adcDist, adcDist_eq_sq_dist_decode, decodeResidual_eq, sub_sub]

/-- Square root of the Residual-PQ distance estimate equals the exact Euclidean distance from `q`
to the reconstructed vector `c + r̂`. -/
theorem sqrt_residualADCDist_eq_dist (cb : PQCodebook M s K)
    (q c : EuclideanSpace ℝ (Fin (M * s))) (code : Fin M → Fin K) :
    Real.sqrt (cb.residualADCDist q c code) = dist q (cb.decodeResidual c code) := by
  rw [residualADCDist_eq_sq_dist, Real.sqrt_sq (norm_nonneg _), dist_eq_norm]

/-- Residual-PQ approximation error bound: the error between true Euclidean distance `dist q x` and
the Residual-PQ estimate `√(residualADCDist q c code)` is bounded by the residual quantization
error `dist (x - c) (cb.decode code)`. -/
theorem residualPQ_dist_error_le (cb : PQCodebook M s K)
    (q x c : EuclideanSpace ℝ (Fin (M * s))) (code : Fin M → Fin K) :
    |dist q x - Real.sqrt (cb.residualADCDist q c code)| ≤ dist (x - c) (cb.decode code) := by
  have hdist : dist x (cb.decodeResidual c code) = dist (x - c) (cb.decode code) := by
    rw [decodeResidual_eq, dist_eq_norm, dist_eq_norm, sub_add_eq_sub_sub]
  rw [← hdist, sqrt_residualADCDist_eq_dist, abs_sub_le_iff]
  constructor
  · have h := dist_triangle q (cb.decodeResidual c code) x
    rw [dist_comm (cb.decodeResidual c code) x] at h
    linarith
  · have h := dist_triangle q x (cb.decodeResidual c code)
    linarith

/-- Optimal PQ encoding of the residual `x - c` globally minimizes full-space squared
reconstruction error `‖x - (c + r̂)‖₂²` over all `K^M` residual codewords. -/
theorem isPQCode_residual_global_optimal (cb : PQCodebook M s K)
    {x c : EuclideanSpace ℝ (Fin (M * s))} {code : Fin M → Fin K}
    (hcode : cb.IsPQCode (x - c) code) (other : Fin M → Fin K) :
    ‖x - cb.decodeResidual c code‖ ^ 2 ≤ ‖x - cb.decodeResidual c other‖ ^ 2 := by
  rw [decodeResidual_eq, decodeResidual_eq, ← sub_sub, ← sub_sub]
  exact (cb.isPQCode_iff_global_optimal (x - c) code).mp hcode other

end PQCodebook

/-! ### Lloyd Centroid Variance Decomposition and Residual Energy Reduction (§4.3) -/

/-- Exact Pythagorean cluster variance decomposition (`main.tex:618-622`): for any nonempty finite
cluster `L` in a real inner product space with empirical mean `μ = |L|⁻¹ ∑_{k ∈ L} v_k`, the
total squared distance to any reference point `y` splits into within-cluster residual energy plus
`|L| · ‖μ - y‖²`. -/
theorem cluster_sq_dist_decomp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α : Type*} (L : Finset α) (hL : L.Nonempty) (v : α → E) (y : E) :
    ∑ k ∈ L, ‖v k - y‖ ^ 2 =
      ∑ k ∈ L, ‖v k - ((L.card : ℝ)⁻¹ • ∑ j ∈ L, v j)‖ ^ 2 +
        (L.card : ℝ) * ‖((L.card : ℝ)⁻¹ • ∑ j ∈ L, v j) - y‖ ^ 2 := by
  set μ : E := (L.card : ℝ)⁻¹ • ∑ j ∈ L, v j
  have hcard_ne : (L.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hL)
  have hsum_zero : ∑ k ∈ L, (v k - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ hcard_ne, one_smul, sub_self]
  have hexpand : ∀ k ∈ L,
      ‖v k - y‖ ^ 2 = ‖v k - μ‖ ^ 2 + 2 * inner ℝ (v k - μ) (μ - y) + ‖μ - y‖ ^ 2 := by
    intro k _
    have hsplit : v k - y = (v k - μ) + (μ - y) := by abel
    rw [hsplit, norm_add_sq_real]
  calc
    ∑ k ∈ L, ‖v k - y‖ ^ 2
        = ∑ k ∈ L, (‖v k - μ‖ ^ 2 + 2 * inner ℝ (v k - μ) (μ - y) + ‖μ - y‖ ^ 2) :=
          Finset.sum_congr rfl hexpand
    _ = (∑ k ∈ L, ‖v k - μ‖ ^ 2) +
          2 * inner ℝ (∑ k ∈ L, (v k - μ)) (μ - y) +
          ∑ _k ∈ L, ‖μ - y‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner]
    _ = (∑ k ∈ L, ‖v k - μ‖ ^ 2) + (L.card : ℝ) * ‖μ - y‖ ^ 2 := by
          rw [hsum_zero, inner_zero_left, mul_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

/-- The empirical cluster mean `μ` minimizes total squared within-cluster residual energy over
all candidate centroids `y`. -/
theorem cluster_centroid_minimizes_sq_dist {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {α : Type*} (L : Finset α) (hL : L.Nonempty) (v : α → E) (y : E) :
    ∑ k ∈ L, ‖v k - ((L.card : ℝ)⁻¹ • ∑ j ∈ L, v j)‖ ^ 2 ≤ ∑ k ∈ L, ‖v k - y‖ ^ 2 := by
  rw [cluster_sq_dist_decomp L hL v y]
  have hnonneg : 0 ≤ (L.card : ℝ) * ‖((L.card : ℝ)⁻¹ • ∑ j ∈ L, v j) - y‖ ^ 2 := by positivity
  linarith

/-- Residual energy reduction (`main.tex:618-622`): subtracting the cluster centroid `μ` never
increases total squared energy compared to global (uncentered) vectors `v k`. -/
theorem residual_energy_le_raw_energy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α : Type*} (L : Finset α) (hL : L.Nonempty) (v : α → E) :
    ∑ k ∈ L, ‖v k - ((L.card : ℝ)⁻¹ • ∑ j ∈ L, v j)‖ ^ 2 ≤ ∑ k ∈ L, ‖v k‖ ^ 2 := by
  simpa using cluster_centroid_minimizes_sq_dist L hL v 0

/-- Strict residual energy reduction whenever the cluster mean `μ` is nonzero. -/
theorem residual_energy_lt_raw_energy_of_mean_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {α : Type*} (L : Finset α) (hL : L.Nonempty) (v : α → E)
    (hμ : ((L.card : ℝ)⁻¹ • ∑ j ∈ L, v j) ≠ 0) :
    ∑ k ∈ L, ‖v k - ((L.card : ℝ)⁻¹ • ∑ j ∈ L, v j)‖ ^ 2 < ∑ k ∈ L, ‖v k‖ ^ 2 := by
  have hdecomp := cluster_sq_dist_decomp L hL v 0
  simp only [sub_zero] at hdecomp
  have hcard_pos : (0 : ℝ) < (L.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hL)
  have hnorm_pos : 0 < ‖((L.card : ℝ)⁻¹ • ∑ j ∈ L, v j)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hμ)
  have hterm_pos : 0 < (L.card : ℝ) * ‖((L.card : ℝ)⁻¹ • ∑ j ∈ L, v j)‖ ^ 2 :=
    mul_pos hcard_pos hnorm_pos
  linarith

end

end Papers.arxiv_2608_08751
