module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Dimitrios G. Patsatzis, Alessandro Della Pia,
Lucia Russo, and Constantinos Siettos, "RANDSMAPs: Random-Feature/multi-Scale Neural Decoders
with Mass Preservation", arXiv:2601.14794 (v1), https://arxiv.org/abs/2601.14794. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2601_14794.Randsmap

/-!
# Truncated SVD Conservation Bound and Discrete Mass-Conservation Benchmarks

Formalizes Corollary `\label{cor:cons_err_bound}` in Section 4.3 (`template.tex`, lines 937–961)
and the discrete mass-conservation invariants of the three physical and imaging benchmarks in
Section 5 (`\label{sec:numerics}`, lines 1052–1180) of Dimitrios G. Patsatzis, Alessandro Della
Pia, Lucia Russo, and Constantinos Siettos, *RANDSMAPs: Random-Feature/multi-Scale Neural Decoders
with Mass Preservation* (`arXiv:2601.14794v1`), all placed in `namespace Papers.arxiv_2601_14794`
and connecting both truncated and full-rank RANDSMAP reconstructions directly to the benchmark
snapshot matrices:

1. **Truncated SVD conservation error bound (`\label{cor:cons_err_bound}`,
   `section TruncatedSVDBound`)**: truncated left singular projector `truncatedLeftProj`,
   truncation residual `truncationMassResidual`, general preimage norm bound
   `norm_truncationMassResidual_le_of_mulVec_eq`, unit-bias RANDSMAP bound
   `norm_truncationMassResidual_le_randsmap`, truncated RANDSMAP coefficients
   `randsmapTruncCoeffs`, exact squared conservation-error identity
   `sum_sq_massConservationError_randsmapTruncCoeffs_eq`, bias-free `Fin 2` sharpness witness at
   `0 < tr = 1 < 2` (`exists_not_norm_truncationMassResidual_le_without_bias`), and positive
   `3 × 3` bias-augmented witness (`exists_norm_truncationMassResidual_lt_randsmap`).
2. **Mass normalization and snapshot matrices (`section NormalizationAndSnapshots`)**: vector
   sum-to-one normalization `normalizeMassVec`, nonnegativity preservation after clipping negative
   noise, columnwise snapshot matrix assembly `snapshotMatrix`, and equivalence between columnwise
   `IsVecMassPreserving` and `IsMassPreserving`.
3. **Case Study 1 — Lighthill–Whitham–Richards 1D traffic model (`\label{sb:LWR}`,
   `section LWRTrafficModel`)**: physical LWR flux `lwrFlux` (`lwrFlux_nonneg`), periodic
   conservative finite-volume update `lwrPeriodicFvmStep`, exact discrete mass conservation
   `sum_lwrPeriodicFvmStep` and `isVecMassPreserving_lwrPeriodicFvmStep`, multi-step trajectory
   `lwrPeriodicFvmTraj` for arbitrary numerical interface flux operators
   (`sum_lwrPeriodicFvmTraj`, `isVecMassPreserving_lwrPeriodicFvmTraj`), and instantiation at
   the benchmark resolution `M = 400` on Gaussian-bump initial profiles.
4. **Case Study 2 — 2D rotated MRI images (`\label{sb:MRI}`, `section MRIBenchmark`)**: 2D image
   flattening `mriFlattenImage`, total-intensity normalization `mriNormalizeImage`, exact sum-to-one
   invariance `isVecMassPreserving_mriNormalizeImage`, and instantiation at the benchmark resolution
   `128 × 128` (`M = 16384`).
5. **Case Study 3 — Hughes 2D pedestrian crowd dynamics (`\label{sb:Hughes}`,
   `section HughesPedestrianModel`)**: linear density-speed relation `hughesSpeed`
   (`hughesSpeed_nonneg`), conservative 2D finite-volume update `hughesFvmStep` on active fluid
   cells `fluid : Finset (Fin nx × Fin ny)` with periodic horizontal wrap-around and homogeneous
   Neumann (zero-flux) top/bottom corridor and interior obstacle boundaries, obstacle cell
   invariance `hughesFvmStep_of_not_mem_fluid`, exact discrete mass conservation over `fluid`
   (`sum_hughesFvmStep`) and over the full grid (`sum_univ_hughesFvmStep`), flattened trajectory
   `hughesFvmTraj`, and instantiation on the `200 × 50` (`M = 10000`) corridor-with-obstacle grid
   with width `w_x = w_y = √3 ∈ [1.6, 2)` (`hughesBenchmarkWidth_mem_Ico`).
6. **End-to-end RANDSMAP benchmark conservation (`section RandsmapBenchmarkBridge`)**: exact
   in-sample and out-of-sample mass preservation and zero `massConservationError` for any snapshot
   matrix assembled from normalized LWR, MRI, or Hughes states
   (`isMassPreserving_randsmapRecon_benchmark`,
   `massConservationError_randsmapRecon_benchmark_eq_zero`,
   `isMassPreserving_randsmapRecon_benchmark_outOfSample`,
   `isMassPreserving_randsmapRecon_pinv_benchmark`), together with concrete end-to-end witnesses at
   `M = 400`, `128 × 128`, and `200 × 50`.

## Main declarations

- `Papers.arxiv_2601_14794.truncatedLeftProj`,
  `Papers.arxiv_2601_14794.truncationMassResidual`,
  `Papers.arxiv_2601_14794.norm_truncationMassResidual_le_of_mulVec_eq`,
  `Papers.arxiv_2601_14794.norm_truncationMassResidual_le_randsmap`,
  `Papers.arxiv_2601_14794.randsmapTruncCoeffs`,
  `Papers.arxiv_2601_14794.vecMul_onesVec_randsmapRecon_truncCoeffs_sub`,
  `Papers.arxiv_2601_14794.sum_sq_massConservationError_randsmapTruncCoeffs_eq`,
  `Papers.arxiv_2601_14794.sum_sq_massConservationError_randsmapTruncCoeffs_le`,
  `Papers.arxiv_2601_14794.exists_not_norm_truncationMassResidual_le_without_bias`,
  `Papers.arxiv_2601_14794.exists_norm_truncationMassResidual_lt_randsmap`.
- `Papers.arxiv_2601_14794.normalizeMassVec`,
  `Papers.arxiv_2601_14794.isVecMassPreserving_normalizeMassVec`,
  `Papers.arxiv_2601_14794.snapshotMatrix`,
  `Papers.arxiv_2601_14794.isMassPreserving_snapshotMatrix_iff`.
- `Papers.arxiv_2601_14794.lwrFlux`, `Papers.arxiv_2601_14794.lwrFlux_nonneg`,
  `Papers.arxiv_2601_14794.lwrPeriodicFvmStep`,
  `Papers.arxiv_2601_14794.sum_lwrPeriodicFvmStep`,
  `Papers.arxiv_2601_14794.isVecMassPreserving_lwrPeriodicFvmStep`,
  `Papers.arxiv_2601_14794.lwrPeriodicFvmTraj`,
  `Papers.arxiv_2601_14794.sum_lwrPeriodicFvmTraj`,
  `Papers.arxiv_2601_14794.isVecMassPreserving_lwrPeriodicFvmTraj`.
- `Papers.arxiv_2601_14794.mriFlattenImage`, `Papers.arxiv_2601_14794.mriNormalizeImage`,
  `Papers.arxiv_2601_14794.isVecMassPreserving_mriNormalizeImage`.
- `Papers.arxiv_2601_14794.hughesSpeed`, `Papers.arxiv_2601_14794.hughesSpeed_nonneg`,
  `Papers.arxiv_2601_14794.hughesHorizFaceFlux`,
  `Papers.arxiv_2601_14794.hughesVertFace`, `Papers.arxiv_2601_14794.hughesVertBotFlux`,
  `Papers.arxiv_2601_14794.hughesVertTopFlux`, `Papers.arxiv_2601_14794.hughesFvmStep`,
  `Papers.arxiv_2601_14794.hughesFvmStep_of_not_mem_fluid`,
  `Papers.arxiv_2601_14794.sum_hughesFvmStep`,
  `Papers.arxiv_2601_14794.sum_univ_hughesFvmStep`,
  `Papers.arxiv_2601_14794.hughesFlattenState`, `Papers.arxiv_2601_14794.hughesFvmTraj`,
  `Papers.arxiv_2601_14794.sum_hughesFvmTraj`,
  `Papers.arxiv_2601_14794.isVecMassPreserving_hughesFlattenState_traj`,
  `Papers.arxiv_2601_14794.hughesBenchmarkFluid`,
  `Papers.arxiv_2601_14794.hughesBenchmarkWidth_mem_Ico`,
  `Papers.arxiv_2601_14794.hughesBenchmarkRaw`,
  `Papers.arxiv_2601_14794.hughesBenchmarkRaw_of_not_obstacle`,
  `Papers.arxiv_2601_14794.hughesBenchmarkInit`,
  `Papers.arxiv_2601_14794.hughesBenchmarkInit_of_not_mem_fluid`,
  `Papers.arxiv_2601_14794.isVecMassPreserving_hughesBenchmarkInit`.
- `Papers.arxiv_2601_14794.isMassPreserving_randsmapRecon_benchmark`,
  `Papers.arxiv_2601_14794.massConservationError_randsmapRecon_benchmark_eq_zero`,
  `Papers.arxiv_2601_14794.isMassPreserving_randsmapRecon_benchmark_outOfSample`,
  `Papers.arxiv_2601_14794.isMassPreserving_randsmapRecon_pinv_benchmark`,
  `Papers.arxiv_2601_14794.exists_lwr_mri_hughes_randsmap_conservation`.

## Source correspondence

- Section 4.3 (`template.tex`, lines 937–961):
  `truncatedLeftProj`, `truncationMassResidual`,
  `norm_truncationMassResidual_le_of_mulVec_eq`, `norm_truncationMassResidual_le_randsmap`,
  `randsmapTruncCoeffs`, `vecMul_onesVec_randsmapRecon_truncCoeffs_sub`,
  `sum_sq_massConservationError_randsmapTruncCoeffs_eq`,
  `sum_sq_massConservationError_randsmapTruncCoeffs_le`,
  `exists_not_norm_truncationMassResidual_le_without_bias`,
  `exists_norm_truncationMassResidual_lt_randsmap`.
- Section 5 (`template.tex`, lines 1052–1180):
  - `\label{sb:LWR}` (lines 1052–1100): `normalizeMassVec`, `lwrFlux`, `lwrFlux_nonneg`,
    `lwrPeriodicFvmStep`, `sum_lwrPeriodicFvmStep`, `lwrPeriodicFvmTraj`,
    `sum_lwrPeriodicFvmTraj`, `isVecMassPreserving_lwrPeriodicFvmTraj`.
  - `\label{sb:MRI}` (lines 1101–1135): `mriFlattenImage`, `mriNormalizeImage`,
    `isVecMassPreserving_mriNormalizeImage`.
  - `\label{sb:Hughes}` (lines 1136–1180): `hughesSpeed`, `hughesSpeed_nonneg`,
    `hughesFvmStep`, `hughesFvmStep_of_not_mem_fluid`, `sum_hughesFvmStep`,
    `hughesFlattenState`, `hughesFvmTraj`, `isVecMassPreserving_hughesFlattenState_traj`,
    `hughesBenchmarkFluid`, `hughesBenchmarkWidth_mem_Ico`, `hughesBenchmarkRaw`,
    `hughesBenchmarkInit`, `isVecMassPreserving_hughesBenchmarkInit`.
  - Connection to Proposition `\label{prp:RANDSMAP}` and `\label{eq:recon_errors}`:
    `snapshotMatrix`, `isMassPreserving_randsmapRecon_benchmark`,
    `massConservationError_randsmapRecon_benchmark_eq_zero`,
    `isMassPreserving_randsmapRecon_benchmark_outOfSample`,
    `isMassPreserving_randsmapRecon_pinv_benchmark`,
    `exists_lwr_mri_hughes_randsmap_conservation`.

## Formalization notes

- Section 4.3 (`template.tex`, lines 937–942, `arXiv:2601.14794v1`): the statement of
  `\label{cor:cons_err_bound}` assumes `1_n \in \mathcal{R}(\Phi_S)` for a general matrix `\Phi_S`
  and concludes `\|e\|_2 \le \sigma_{tr+1}`, while the proof uses a standard basis vector `e_j`
  satisfying `\Phi_S e_j = 1_n` (present via the output bias column of `rfnnFeatureMatrix`). For a
  general matrix without a unit-norm preimage of `1_n`, such as `\Phi_S = \mathrm{diag}(1, 1 / 2)`
  at `tr = 1 < 2`, one has `1_2 = \Phi_S [1, 2]^\top \in \mathcal{R}(\Phi_S)` yet
  `\|e\|_2 = 1 > \frac{1}{2} = \sigma_2` (`exists_not_norm_truncationMassResidual_le_without_bias`).
  In general, `\Phi_S w = 1_n` implies `\|e\|_2 \le \sigma_{tr+1} \|w\|_2`
  (`norm_truncationMassResidual_le_of_mulVec_eq`), which specializes to `\|e\|_2 \le \sigma_{tr+1}`
  whenever `\Phi_S = rfnnFeatureMatrix \widetilde{\Phi}_S`
  (`norm_truncationMassResidual_le_randsmap`, witnessed at `0 < tr = 1 < 2 = r` by
  `exists_norm_truncationMassResidual_lt_randsmap`).
-/

public section

noncomputable section

namespace Papers.arxiv_2601_14794

open Matrix
open scoped InnerProductSpace Matrix

/-! ## Section 1: Truncated SVD Conservation Error Bound -/

section TruncatedSVDBound

/-- Truncated left singular-vector projector `U_tr * U_trᵀ : Matrix (Fin n) (Fin n) ℝ` retaining
the leading `tr ≤ r` columns of `U`. -/
@[expose] def truncatedLeftProj {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) (tr : ℕ)
    (htr : tr ≤ r) : Matrix (Fin n) (Fin n) ℝ :=
  let U_tr := U.submatrix id (Fin.castLE htr)
  U_tr * U_trᵀ

/-- Definitional formula for `Papers.arxiv_2601_14794.truncatedLeftProj`. -/
theorem truncatedLeftProj_def {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) (tr : ℕ) (htr : tr ≤ r) :
    truncatedLeftProj U tr htr =
      (U.submatrix id (Fin.castLE htr)) * (U.submatrix id (Fin.castLE htr))ᵀ := rfl

@[simp, grind =] theorem truncatedLeftProj_apply {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ)
    (tr : ℕ) (htr : tr ≤ r) (i j : Fin n) :
    truncatedLeftProj U tr htr i j =
      ∑ k : Fin tr, U i (Fin.castLE htr k) * U j (Fin.castLE htr k) := by
  simp [truncatedLeftProj_def, Matrix.mul_apply]

/-- Truncated SVD mass-conservation residual `e = (1 - U_tr * U_trᵀ) *ᵥ onesVec n`. -/
@[expose] def truncationMassResidual {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) (tr : ℕ)
    (htr : tr ≤ r) : Fin n → ℝ :=
  (1 - truncatedLeftProj U tr htr) *ᵥ onesVec n

/-- Definitional formula for `Papers.arxiv_2601_14794.truncationMassResidual`. -/
theorem truncationMassResidual_def {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) (tr : ℕ)
    (htr : tr ≤ r) :
    truncationMassResidual U tr htr = (1 - truncatedLeftProj U tr htr) *ᵥ onesVec n := rfl

@[simp, grind =] theorem truncationMassResidual_apply {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ)
    (tr : ℕ) (htr : tr ≤ r) (i : Fin n) :
    truncationMassResidual U tr htr i =
      1 - (truncatedLeftProj U tr htr *ᵥ onesVec n) i := by
  simp [truncationMassResidual_def, sub_mulVec]

private lemma norm_toLp_mulVec_sq_of_orth {n r : ℕ} {U : Matrix (Fin n) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (z : Fin r → ℝ) :
    ‖WithLp.toLp 2 (U *ᵥ z)‖ ^ 2 = ∑ i : Fin r, z i ^ 2 := by
  have hdot : (U *ᵥ z) ⬝ᵥ (U *ᵥ z) = z ⬝ᵥ z := by
    calc (U *ᵥ z) ⬝ᵥ (U *ᵥ z) = vecMul (U *ᵥ z) U ⬝ᵥ z := dotProduct_mulVec (U *ᵥ z) U z
      _ = (Uᵀ *ᵥ (U *ᵥ z)) ⬝ᵥ z := by rw [mulVec_transpose]
      _ = ((Uᵀ * U) *ᵥ z) ⬝ᵥ z := by rw [mulVec_mulVec]
      _ = z ⬝ᵥ z := by rw [hU, one_mulVec]
  rw [EuclideanSpace.norm_sq_eq]
  simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hdot

private lemma truncatedLeftProj_mulVec_orth {n r : ℕ} {U : Matrix (Fin n) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (tr : ℕ) (htr : tr ≤ r) (z : Fin r → ℝ) :
    (1 - truncatedLeftProj U tr htr) *ᵥ (U *ᵥ z) =
      U *ᵥ fun i : Fin r ↦ if (i : ℕ) < tr then 0 else z i := by
  let U_tr := U.submatrix id (Fin.castLE htr)
  have hUtrU : U_trᵀ * U = Matrix.of fun (k : Fin tr) (i : Fin r) ↦
      if Fin.castLE htr k = i then (1 : ℝ) else 0 := by
    ext k i
    have hki := congrFun (congrFun hU (Fin.castLE htr k)) i
    simpa [U_tr, Matrix.mul_apply, Matrix.one_apply] using hki
  have hproj : truncatedLeftProj U tr htr *ᵥ (U *ᵥ z) =
      U *ᵥ fun i : Fin r ↦ if (i : ℕ) < tr then z i else 0 := by
    rw [truncatedLeftProj_def, show U.submatrix id (Fin.castLE htr) = U_tr from rfl,
      mulVec_mulVec, Matrix.mul_assoc, hUtrU, ← mulVec_mulVec]
    have hinner : (Matrix.of fun (k : Fin tr) (i : Fin r) ↦
        if Fin.castLE htr k = i then (1 : ℝ) else 0) *ᵥ z =
        fun k : Fin tr ↦ z (Fin.castLE htr k) := by
      ext k; simp [mulVec, dotProduct]
    rw [hinner]
    ext a
    simp only [U_tr, mulVec, dotProduct, submatrix_apply, id_eq, mul_ite, mul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE htr)))]
    · rw [Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective htr h]
      exact Finset.sum_congr rfl fun k _ ↦ by simp
    · intro i _ hi
      have hnotlt : ¬ (i : ℕ) < tr := fun hlt ↦
        hi (Finset.mem_image.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [hnotlt]
  rw [sub_mulVec, one_mulVec, hproj, ← mulVec_sub]
  congr 1; ext i; by_cases hi : (i : ℕ) < tr <;> simp [hi]

/-- **General truncated SVD residual bound.** If `IsCompactSVD Φ_S U σ V`, `tr < r`, and
`Φ_S *ᵥ w = onesVec n`, then the Euclidean norm of `truncationMassResidual U tr htr.le` is bounded
by `σ ⟨tr, htr⟩ * ‖w‖_2`. -/
theorem norm_truncationMassResidual_le_of_mulVec_eq {n Q r : ℕ} {Φ_S : Matrix (Fin n) (Fin Q) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ} {V : Matrix (Fin Q) (Fin r) ℝ}
    (hsvd : IsCompactSVD Φ_S U σ V) {tr : ℕ} (htr : tr < r)
    {w : Fin Q → ℝ} (hw : Φ_S *ᵥ w = onesVec n) :
    ‖WithLp.toLp 2 (truncationMassResidual U tr htr.le)‖ ≤
      σ ⟨tr, htr⟩ * ‖WithLp.toLp 2 w‖ := by
  let c : Fin r → ℝ := Vᵀ *ᵥ w
  let z : Fin r → ℝ := fun i ↦ σ i * c i
  have hones : onesVec n = U *ᵥ z := by
    rw [← hw, hsvd.eq_mul, ← mulVec_mulVec, ← mulVec_mulVec]
    congr 1
    ext i; simp [z, c, mulVec_diagonal]
  have hres : truncationMassResidual U tr htr.le =
      U *ᵥ fun i : Fin r ↦ if (i : ℕ) < tr then 0 else z i := by
    rw [truncationMassResidual_def, hones]
    exact truncatedLeftProj_mulVec_orth hsvd.left_orth tr htr.le z
  have hσ_nonneg : 0 ≤ σ ⟨tr, htr⟩ := (hsvd.pos_sv ⟨tr, htr⟩).le
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hσ_nonneg (norm_nonneg _))).mp ?_
  rw [hres, norm_toLp_mulVec_sq_of_orth hsvd.left_orth]
  have hterm_le : ∀ i : Fin r,
      (if (i : ℕ) < tr then (0 : ℝ) else z i) ^ 2 ≤ σ ⟨tr, htr⟩ ^ 2 * c i ^ 2 := fun i ↦ by
    by_cases hi : (i : ℕ) < tr
    · simp only [hi, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    · simp only [hi, ↓reduceIte, z, mul_pow]
      have hle_idx : (⟨tr, htr⟩ : Fin r) ≤ i := Nat.le_of_not_lt hi
      have hσ_le : σ i ≤ σ ⟨tr, htr⟩ := hsvd.antitone_sv hle_idx
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hsvd.pos_sv i).le hσ_le 2) (sq_nonneg _)
  have hw_sq : ∑ j : Fin Q, w j ^ 2 = ‖WithLp.toLp 2 w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  calc ∑ i : Fin r, (if (i : ℕ) < tr then (0 : ℝ) else z i) ^ 2
      ≤ ∑ i : Fin r, σ ⟨tr, htr⟩ ^ 2 * c i ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm_le i
    _ = σ ⟨tr, htr⟩ ^ 2 * ∑ i : Fin r, c i ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ σ ⟨tr, htr⟩ ^ 2 * ∑ j : Fin Q, w j ^ 2 :=
        mul_le_mul_of_nonneg_left (hsvd.sum_sq_transpose_mulVec_le w) (sq_nonneg _)
    _ = (σ ⟨tr, htr⟩ * ‖WithLp.toLp 2 w‖) ^ 2 := by rw [hw_sq, mul_pow]

/-- **Truncated SVD conservation error bound for RANDSMAP.** For any bias-augmented feature matrix
`Φ_S = rfnnFeatureMatrix ΦTilde` with compact SVD `(U, σ, V)` and truncation rank `tr < r`, the
Euclidean norm of `truncationMassResidual U tr htr.le` satisfies `‖e‖_2 ≤ σ ⟨tr, htr⟩`. -/
theorem norm_truncationMassResidual_le_randsmap {n P r : ℕ}
    (ΦTilde : Matrix (Fin n) (Fin P) ℝ) {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ}
    {V : Matrix (Fin (P + 1)) (Fin r) ℝ} (hsvd : IsCompactSVD (rfnnFeatureMatrix ΦTilde) U σ V)
    {tr : ℕ} (htr : tr < r) :
    ‖WithLp.toLp 2 (truncationMassResidual U tr htr.le)‖ ≤ σ ⟨tr, htr⟩ := by
  simpa only [norm_toLp_randsmapBiasVec, mul_one] using
    norm_truncationMassResidual_le_of_mulVec_eq hsvd htr
      (rfnnFeatureMatrix_mulVec_randsmapBiasVec ΦTilde)

/-- Truncated RANDSMAP coefficient matrix retaining only the leading `tr ≤ r` singular modes
`(U_tr, σ_tr, V_tr)` of `Φ_S`. -/
@[expose] def randsmapTruncCoeffs {n M Q r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) (σ : Fin r → ℝ)
    (V : Matrix (Fin Q) (Fin r) ℝ) (tr : ℕ) (htr : tr ≤ r)
    (X_S : Matrix (Fin M) (Fin n) ℝ) (lam : ℝ) : Matrix (Fin Q) (Fin M) ℝ :=
  randsmapCoeffs (U.submatrix id (Fin.castLE htr)) (fun k ↦ σ (Fin.castLE htr k))
    (V.submatrix id (Fin.castLE htr)) X_S lam

/-- Definitional formula for `Papers.arxiv_2601_14794.randsmapTruncCoeffs`. -/
theorem randsmapTruncCoeffs_def {n M Q r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) (σ : Fin r → ℝ)
    (V : Matrix (Fin Q) (Fin r) ℝ) (tr : ℕ) (htr : tr ≤ r)
    (X_S : Matrix (Fin M) (Fin n) ℝ) (lam : ℝ) :
    randsmapTruncCoeffs U σ V tr htr X_S lam =
      randsmapCoeffs (U.submatrix id (Fin.castLE htr)) (fun k ↦ σ (Fin.castLE htr k))
        (V.submatrix id (Fin.castLE htr)) X_S lam := rfl

private lemma isCompactSVD_submatrix_castLE {n Q r : ℕ} {Φ_S : Matrix (Fin n) (Fin Q) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ} {V : Matrix (Fin Q) (Fin r) ℝ}
    (hsvd : IsCompactSVD Φ_S U σ V) {tr : ℕ} (htr : tr ≤ r) :
    let U_tr := U.submatrix id (Fin.castLE htr)
    let σ_tr := fun k : Fin tr ↦ σ (Fin.castLE htr k)
    let V_tr := V.submatrix id (Fin.castLE htr)
    IsCompactSVD (U_tr * diagonal σ_tr * V_trᵀ) U_tr σ_tr V_tr := by
  intro U_tr σ_tr V_tr
  have horth : ∀ {p : ℕ} {W : Matrix (Fin p) (Fin r) ℝ}, Wᵀ * W = 1 →
      (W.submatrix id (Fin.castLE htr))ᵀ * W.submatrix id (Fin.castLE htr) = 1 :=
    fun {p} {W} hW ↦ by
      ext a b
      have hab := congrFun (congrFun hW (Fin.castLE htr a)) (Fin.castLE htr b)
      simpa [Matrix.mul_apply, Matrix.one_apply, Fin.castLE_inj] using hab
  exact ⟨rfl, horth hsvd.left_orth, horth hsvd.right_orth,
    fun k ↦ hsvd.pos_sv (Fin.castLE htr k),
    fun a b hab ↦ hsvd.antitone_sv (by simpa using hab)⟩

/-- **Exact mass-defect identity for truncated RANDSMAP.** For `0 < M`, `0 < lam`, mass-preserving
`X_S`, `IsCompactSVD Φ_S U σ V`, and `htr : tr ≤ r`,
`vecMul (onesVec M) (randsmapRecon (randsmapTruncCoeffs U σ V tr htr X_S lam) Φ_S) - onesVec n =
  - truncationMassResidual U tr htr`. -/
theorem vecMul_onesVec_randsmapRecon_truncCoeffs_sub {n M Q r : ℕ}
    {Φ_S : Matrix (Fin n) (Fin Q) ℝ} {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ}
    {V : Matrix (Fin Q) (Fin r) ℝ} (hM : 0 < M) (hsvd : IsCompactSVD Φ_S U σ V)
    (tr : ℕ) (htr : tr ≤ r) {X_S : Matrix (Fin M) (Fin n) ℝ} (hX : IsMassPreserving X_S)
    {lam : ℝ} (hlam : 0 < lam) :
    vecMul (onesVec M) (randsmapRecon (randsmapTruncCoeffs U σ V tr htr X_S lam) Φ_S) -
        onesVec n =
      - truncationMassResidual U tr htr := by
  let U_tr := U.submatrix id (Fin.castLE htr)
  let σ_tr : Fin tr → ℝ := fun k ↦ σ (Fin.castLE htr k)
  let V_tr := V.submatrix id (Fin.castLE htr)
  have hsvd_tr := isCompactSVD_submatrix_castLE hsvd htr
  have hA_ones : randsmapTruncCoeffs U σ V tr htr X_S lam *ᵥ onesVec M =
      (V_tr * diagonal (fun k ↦ (σ_tr k)⁻¹) * U_trᵀ) *ᵥ onesVec n := by
    rw [randsmapTruncCoeffs_def, randsmapCoeffs_mulVec_onesVec hM hsvd_tr hX hlam,
      ← hsvd_tr.pinv_eq]
  have hVV : Vᵀ * V_tr = Matrix.of fun (i : Fin r) (k : Fin tr) ↦
      if i = Fin.castLE htr k then (1 : ℝ) else 0 := by
    ext i k
    have hik := congrFun (congrFun hsvd.right_orth i) (Fin.castLE htr k)
    simpa [V_tr, Matrix.mul_apply, Matrix.one_apply] using hik
  have hcancel : Φ_S * (V_tr * diagonal (fun k ↦ (σ_tr k)⁻¹) * U_trᵀ) =
      truncatedLeftProj U tr htr := by
    have hmid : diagonal σ * (Vᵀ * V_tr) * diagonal (fun k ↦ (σ_tr k)⁻¹) =
        Matrix.of fun (i : Fin r) (k : Fin tr) ↦
          if i = Fin.castLE htr k then (1 : ℝ) else 0 := by
      rw [hVV]
      ext i k
      by_cases hik : i = Fin.castLE htr k
      · subst hik
        simp [σ_tr, mul_diagonal, diagonal_mul, (hsvd.pos_sv (Fin.castLE htr k)).ne']
      · simp [mul_diagonal, diagonal_mul, hik]
    have hUmid : U * (Matrix.of fun (i : Fin r) (k : Fin tr) ↦
        if i = Fin.castLE htr k then (1 : ℝ) else 0) = U_tr := by
      ext a k; simp [U_tr, Matrix.mul_apply]
    calc Φ_S * (V_tr * diagonal (fun k ↦ (σ_tr k)⁻¹) * U_trᵀ)
        = U * (diagonal σ * (Vᵀ * V_tr) * diagonal (fun k ↦ (σ_tr k)⁻¹)) * U_trᵀ := by
            rw [hsvd.eq_mul]; simp only [Matrix.mul_assoc]
      _ = U_tr * U_trᵀ := by rw [hmid, hUmid]
      _ = truncatedLeftProj U tr htr := rfl
  have hvec : vecMul (onesVec M) (randsmapRecon (randsmapTruncCoeffs U σ V tr htr X_S lam) Φ_S) =
      truncatedLeftProj U tr htr *ᵥ onesVec n := by
    rw [← mulVec_transpose, randsmapRecon_def, transpose_mul, transpose_transpose,
      transpose_transpose, ← mulVec_mulVec, hA_ones, mulVec_mulVec, hcancel]
  rw [hvec, truncationMassResidual_def, sub_mulVec, one_mulVec, neg_sub]

/-- **Exact squared conservation-error identity for truncated RANDSMAP.** Summing the squared
columnwise `massConservationError` of `randsmapRecon (randsmapTruncCoeffs ...) Φ_S` yields
`‖truncationMassResidual U tr htr‖_2 ^ 2`. -/
theorem sum_sq_massConservationError_randsmapTruncCoeffs_eq {n M Q r : ℕ}
    {Φ_S : Matrix (Fin n) (Fin Q) ℝ} {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ}
    {V : Matrix (Fin Q) (Fin r) ℝ} (hM : 0 < M) (hsvd : IsCompactSVD Φ_S U σ V)
    (tr : ℕ) (htr : tr ≤ r) {X_S : Matrix (Fin M) (Fin n) ℝ} (hX : IsMassPreserving X_S)
    {lam : ℝ} (hlam : 0 < lam) :
    let XHat := randsmapRecon (randsmapTruncCoeffs U σ V tr htr X_S lam) Φ_S
    ∑ i : Fin n, massConservationError (fun j ↦ XHat j i) ^ 2 =
      ‖WithLp.toLp 2 (truncationMassResidual U tr htr)‖ ^ 2 := by
  intro XHat
  have hdef := congrFun
    (vecMul_onesVec_randsmapRecon_truncCoeffs_sub hM hsvd tr htr hX hlam)
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : onesVec M ⬝ᵥ (fun j ↦ XHat j i) - 1 = - truncationMassResidual U tr htr i := by
    simpa [XHat, vecMul, dotProduct] using hdef i
  rw [massConservationError_def, hi, sq_abs, neg_sq, Real.norm_eq_abs, sq_abs]

/-- **Squared conservation-error bound for truncated RANDSMAP.** For
`Φ_S = rfnnFeatureMatrix ΦTilde` and `tr < r`, the sum of squared columnwise
`massConservationError`s of the `tr`-truncated RANDSMAP reconstruction is bounded by
`σ ⟨tr, htr⟩ ^ 2`. -/
theorem sum_sq_massConservationError_randsmapTruncCoeffs_le {n M P r : ℕ}
    (ΦTilde : Matrix (Fin n) (Fin P) ℝ) {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ}
    {V : Matrix (Fin (P + 1)) (Fin r) ℝ} (hM : 0 < M)
    (hsvd : IsCompactSVD (rfnnFeatureMatrix ΦTilde) U σ V) {tr : ℕ} (htr : tr < r)
    {X_S : Matrix (Fin M) (Fin n) ℝ} (hX : IsMassPreserving X_S) {lam : ℝ} (hlam : 0 < lam) :
    let XHat := randsmapRecon (randsmapTruncCoeffs U σ V tr htr.le X_S lam)
      (rfnnFeatureMatrix ΦTilde)
    ∑ i : Fin n, massConservationError (fun j ↦ XHat j i) ^ 2 ≤ σ ⟨tr, htr⟩ ^ 2 := by
  intro XHat
  rw [sum_sq_massConservationError_randsmapTruncCoeffs_eq hM hsvd tr htr.le hX hlam]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_truncationMassResidual_le_randsmap ΦTilde hsvd htr) 2

/-- **Sharpness of the unit-norm preimage / bias assumption in the truncated SVD bound
(`0 < tr < r`).** On `Fin 2`, `Φ_S = diagonal ![1, 1 / 2]` has compact SVD
`(1, ![1, 1 / 2], 1)` of rank `2` and satisfies `1_2 = Φ_S *ᵥ ![1, 2] ∈ \mathcal{R}(Φ_S)`, yet
at `tr = 1` (`0 < 1 < 2`) one has `‖truncationMassResidual U 1 _‖_2 = 1 > 1 / 2 = σ ⟨1, _⟩`. -/
theorem exists_not_norm_truncationMassResidual_le_without_bias :
    ∃ (Φ_S U V : Matrix (Fin 2) (Fin 2) ℝ) (σ : Fin 2 → ℝ),
      IsCompactSVD Φ_S U σ V ∧
      (∃ w : Fin 2 → ℝ, Φ_S *ᵥ w = onesVec 2) ∧
      ‖WithLp.toLp 2 (truncationMassResidual U 1 (Nat.le_succ 1))‖ = 1 ∧
      σ ⟨1, Nat.one_lt_two⟩ = 1 / 2 ∧
      ¬ (‖WithLp.toLp 2 (truncationMassResidual U 1 (Nat.le_succ 1))‖ ≤
          σ ⟨1, Nat.one_lt_two⟩) := by
  let σ : Fin 2 → ℝ := ![1, 1 / 2]
  let U : Matrix (Fin 2) (Fin 2) ℝ := 1
  let V : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Φ_S : Matrix (Fin 2) (Fin 2) ℝ := diagonal σ
  have hsvd : IsCompactSVD Φ_S U σ V := by
    rw [isCompactSVD_iff]
    refine ⟨?_, by simp [U], by simp [V], ?_, ?_⟩
    · simp [Φ_S, U, V]
    · intro i; fin_cases i <;> norm_num [σ]
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [σ]; norm_num
  have h10 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (Fin.castLE (Nat.le_succ 1) 0) = 1 := rfl
  have h11 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (Fin.castLE (Nat.le_succ 1) 0) = 0 := rfl
  have hres : truncationMassResidual U 1 (Nat.le_succ 1) = ![0, 1] := by
    ext i
    fin_cases i <;> simp [U, mulVec, dotProduct, h10, h11]
  have hnorm_sq : ‖WithLp.toLp 2 (truncationMassResidual U 1 (Nat.le_succ 1))‖ ^ 2 = 1 := by
    rw [hres, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    norm_num [Real.norm_eq_abs]
  have hnorm : ‖WithLp.toLp 2 (truncationMassResidual U 1 (Nat.le_succ 1))‖ = 1 := by
    nlinarith [norm_nonneg (WithLp.toLp 2 (truncationMassResidual U 1 (Nat.le_succ 1)))]
  have hw_ones : Φ_S *ᵥ ![1, 2] = onesVec 2 := by
    ext i; fin_cases i <;> simp [Φ_S, σ, mulVec, dotProduct]
  have hσ1 : σ ⟨1, Nat.one_lt_two⟩ = 1 / 2 := rfl
  refine ⟨Φ_S, U, V, σ, hsvd, ⟨![1, 2], hw_ones⟩, hnorm, hσ1, ?_⟩
  rw [hnorm, hσ1]
  norm_num

/-- **Positive non-vacuity witness for the truncated SVD conservation bound at `0 < tr < r`.** On
`Fin 3 × Fin 2`, the bias-augmented feature matrix `Φ_S = rfnnFeatureMatrix ΦTilde` for
`ΦTilde = Matrix.of ![![1, 0], ![1, 0], ![-1, 0]]` has rank `r = 2` with compact SVD `(U, σ, V)`
where `σ = ![2, √2]`, and at truncation rank `tr = 1` (`0 < 1 < 2`) one has
`0 < ‖truncationMassResidual U 1 _‖_2 = 1 < √2 = σ ⟨1, _⟩`. -/
theorem exists_norm_truncationMassResidual_lt_randsmap :
    ∃ (ΦTilde : Matrix (Fin 3) (Fin 2) ℝ) (U : Matrix (Fin 3) (Fin 2) ℝ)
      (σ : Fin 2 → ℝ) (V : Matrix (Fin 3) (Fin 2) ℝ),
      IsCompactSVD (rfnnFeatureMatrix ΦTilde) U σ V ∧
      (rfnnFeatureMatrix ΦTilde).rank = 2 ∧
      0 < ‖WithLp.toLp 2 (truncationMassResidual U 1 (Nat.le_succ 1))‖ ∧
      ‖WithLp.toLp 2 (truncationMassResidual U 1 (Nat.le_succ 1))‖ < σ ⟨1, Nat.one_lt_two⟩ ∧
      ‖WithLp.toLp 2 (truncationMassResidual U 1 (Nat.le_succ 1))‖ ≤ σ ⟨1, Nat.one_lt_two⟩ := by
  let ΦTilde : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 0], ![-1, 0]]
  let s : ℝ := 1 / Real.sqrt 2
  let U : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![s, 0], ![s, 0], ![0, 1]]
  let σ : Fin 2 → ℝ := ![2, Real.sqrt 2]
  let V : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![s, s], ![s, -s], ![0, 0]]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hs_pow : s ^ 2 = 1 / 2 := by
    dsimp [s]
    rw [div_pow, one_pow, hsq2]
  have hs_mul_sqrt : Real.sqrt 2 * s = 1 := by
    dsimp [s]
    exact mul_one_div_cancel (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsvd : IsCompactSVD (rfnnFeatureMatrix ΦTilde) U σ V := by
    rw [isCompactSVD_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext i j
      refine Fin.cases ?_ ?_ j
      · rw [rfnnFeatureMatrix_apply_zero]
        fin_cases i <;>
          simp [U, σ, V, Matrix.mul_apply, vecMul_diagonal, Fin.sum_univ_two] <;>
          ring_nf <;> simp [hs_pow, hs_mul_sqrt]
      · intro k
        rw [rfnnFeatureMatrix_apply_succ]
        fin_cases i <;> fin_cases k <;>
          simp [ΦTilde, U, σ, V, Matrix.mul_apply, vecMul_diagonal, Fin.sum_univ_two] <;>
          ring_nf <;> simp [hs_pow, hs_mul_sqrt]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [U, Matrix.mul_apply, Fin.sum_univ_three]
      ring_nf
      simp [hs_pow]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [V, Matrix.mul_apply, Fin.sum_univ_three] <;>
        ring_nf <;> simp [hs_pow]
    · intro i
      fin_cases i
      · norm_num [σ]
      · exact Real.sqrt_pos.mpr zero_lt_two
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [σ]
  have hrank : (rfnnFeatureMatrix ΦTilde).rank = 2 := hsvd.rank_eq
  have hcast : ∀ h : 1 ≤ 2, Fin.castLE h 0 = (0 : Fin 2) := fun _ ↦ rfl
  have hres : truncationMassResidual U 1 (Nat.le_succ 1) = ![0, 0, 1] := by
    ext i
    fin_cases i <;>
      simp [U, mulVec, dotProduct, Fin.sum_univ_three, hcast] <;>
      ring_nf <;> simp [hs_pow]
  have hnorm_sq : ‖WithLp.toLp 2 (truncationMassResidual U 1 (Nat.le_succ 1))‖ ^ 2 = 1 := by
    rw [hres, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    norm_num [Real.norm_eq_abs]
  have hnorm : ‖WithLp.toLp 2 (truncationMassResidual U 1 (Nat.le_succ 1))‖ = 1 := by
    nlinarith [norm_nonneg (WithLp.toLp 2 (truncationMassResidual U 1 (Nat.le_succ 1)))]
  have hlt : (1 : ℝ) < Real.sqrt 2 :=
    (sq_lt_sq₀ zero_le_one (Real.sqrt_nonneg 2)).mp (by norm_num)
  refine ⟨ΦTilde, U, σ, V, hsvd, hrank, ?_, ?_, ?_⟩
  · rw [hnorm]; exact zero_lt_one
  · rw [hnorm]; exact hlt
  · rw [hnorm]; exact hlt.le

end TruncatedSVDBound

/-! ## Section 2: Mass Normalization and Snapshot Matrix Assembly -/

section NormalizationAndSnapshots

/-- Normalizes a discrete density or pixel-intensity vector `x : Fin M → ℝ` by its total sum
`(∑ j, x j)⁻¹ • x`. -/
@[expose] def normalizeMassVec {M : ℕ} (x : Fin M → ℝ) : Fin M → ℝ :=
  (∑ j : Fin M, x j)⁻¹ • x

/-- Definitional formula for `Papers.arxiv_2601_14794.normalizeMassVec`. -/
theorem normalizeMassVec_def {M : ℕ} (x : Fin M → ℝ) :
    normalizeMassVec x = (∑ j : Fin M, x j)⁻¹ • x := rfl

@[simp, grind =] theorem normalizeMassVec_apply {M : ℕ} (x : Fin M → ℝ) (i : Fin M) :
    normalizeMassVec x i = (∑ j : Fin M, x j)⁻¹ * x i := rfl

/-- Whenever `∑ j, x j ≠ 0`, `normalizeMassVec x` satisfies the sum-to-one invariant
`IsVecMassPreserving`. -/
theorem isVecMassPreserving_normalizeMassVec {M : ℕ} {x : Fin M → ℝ}
    (hx : ∑ j : Fin M, x j ≠ 0) : IsVecMassPreserving (normalizeMassVec x) := by
  rw [isVecMassPreserving_iff]
  simp only [normalizeMassVec_apply, ← Finset.mul_sum]
  exact inv_mul_cancel₀ hx

/-- If `x` has nonnegative entries, `normalizeMassVec x` also has nonnegative entries. -/
theorem normalizeMassVec_nonneg {M : ℕ} {x : Fin M → ℝ} (hx : ∀ j : Fin M, 0 ≤ x j)
    (i : Fin M) : 0 ≤ normalizeMassVec x i :=
  mul_nonneg (inv_nonneg.mpr (Finset.sum_nonneg fun j _ ↦ hx j)) (hx i)

/-- Assembles `n` ambient state snapshots `cols : Fin n → Fin M → ℝ` as the columns of an
`M × n` data matrix. -/
@[expose] def snapshotMatrix {M n : ℕ} (cols : Fin n → Fin M → ℝ) : Matrix (Fin M) (Fin n) ℝ :=
  Matrix.of fun j i ↦ cols i j

/-- Definitional formula for `Papers.arxiv_2601_14794.snapshotMatrix`. -/
theorem snapshotMatrix_def {M n : ℕ} (cols : Fin n → Fin M → ℝ) :
    snapshotMatrix cols = Matrix.of fun j i ↦ cols i j := rfl

@[simp, grind =] theorem snapshotMatrix_apply {M n : ℕ} (cols : Fin n → Fin M → ℝ)
    (j : Fin M) (i : Fin n) : snapshotMatrix cols j i = cols i j := rfl

/-- `snapshotMatrix cols` is mass-preserving if and only if every snapshot `cols i` satisfies
`IsVecMassPreserving`. -/
@[grind =] theorem isMassPreserving_snapshotMatrix_iff {M n : ℕ}
    {cols : Fin n → Fin M → ℝ} :
    IsMassPreserving (snapshotMatrix cols) ↔ ∀ i : Fin n, IsVecMassPreserving (cols i) := by
  rw [isMassPreserving_iff_col_sum]
  exact forall_congr' fun i ↦ by simp [isVecMassPreserving_iff]

end NormalizationAndSnapshots

/-! ## Section 3: Case Study 1 — Lighthill–Whitham–Richards 1D Traffic Model -/

section LWRTrafficModel

/-- Periodic cyclic successor `(j + 1) mod M` on `Fin M` (`0 < M`) as a bijection `Fin M ≃ Fin M`.
-/
@[expose] def periodicShiftEquiv {M : ℕ} (hM : 0 < M) : Fin M ≃ Fin M where
  toFun j := ⟨(j.1 + 1) % M, Nat.mod_lt _ hM⟩
  invFun j := if h0 : j.1 = 0 then ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩
    else ⟨j.1 - 1, by omega⟩
  left_inv j := by
    ext
    by_cases hlt : j.1 + 1 < M
    · have hmod : (j.1 + 1) % M = j.1 + 1 := Nat.mod_eq_of_lt hlt
      simp [hmod]
    · have heq : j.1 + 1 = M := by omega
      simp [heq]
      omega
  right_inv j := by
    ext
    by_cases h0 : j.1 = 0
    · simp [h0, Nat.sub_add_cancel hM]
    · have hsub : j.1 - 1 + 1 = j.1 := by omega
      simp [h0, hsub, Nat.mod_eq_of_lt j.isLt]

/-- Definitional formula for forward periodic index `(j + 1) mod M`. -/
@[simp, grind =] theorem periodicShiftEquiv_apply_val {M : ℕ} (hM : 0 < M) (j : Fin M) :
    (periodicShiftEquiv hM j).1 = (j.1 + 1) % M := rfl

/-- Physical Lighthill–Whitham–Richards traffic flux `vMax * rho * (1 - rho / rhoMax)`. -/
@[expose] def lwrFlux (vMax rhoMax rho : ℝ) : ℝ :=
  vMax * rho * (1 - rho / rhoMax)

/-- Definitional formula for `Papers.arxiv_2601_14794.lwrFlux`. -/
theorem lwrFlux_def (vMax rhoMax rho : ℝ) :
    lwrFlux vMax rhoMax rho = vMax * rho * (1 - rho / rhoMax) := rfl

@[simp, grind =] theorem lwrFlux_zero_density (vMax rhoMax : ℝ) :
    lwrFlux vMax rhoMax 0 = 0 := by
  simp [lwrFlux_def]

@[simp, grind =] theorem lwrFlux_jam_density (vMax : ℝ) {rhoMax : ℝ} (h : rhoMax ≠ 0) :
    lwrFlux vMax rhoMax rhoMax = 0 := by
  simp [lwrFlux_def, div_self h]

/-- For physical densities `0 ≤ rho ≤ rhoMax` (`0 < rhoMax`) and `0 ≤ vMax`, `lwrFlux` is
nonnegative. -/
theorem lwrFlux_nonneg {vMax rhoMax rho : ℝ} (hv : 0 ≤ vMax) (hrm : 0 < rhoMax)
    (h0 : 0 ≤ rho) (hr : rho ≤ rhoMax) : 0 ≤ lwrFlux vMax rhoMax rho := by
  rw [lwrFlux_def]
  exact mul_nonneg (mul_nonneg hv h0) (sub_nonneg.mpr ((div_le_one hrm).mpr hr))

/-- Conservative 1D finite-volume time-step update on a periodic grid of `M` uniform cells:
`u_j^{n+1} = u_j^n - (dt / dx) * (flux ((j + 1) mod M) - flux j)`. -/
@[expose] def lwrPeriodicFvmStep {M : ℕ} (hM : 0 < M) (dt dx : ℝ) (flux : Fin M → ℝ)
    (u : Fin M → ℝ) : Fin M → ℝ :=
  fun j ↦ u j - (dt / dx) * (flux ⟨(j.1 + 1) % M, Nat.mod_lt _ hM⟩ - flux j)

/-- Definitional formula for `Papers.arxiv_2601_14794.lwrPeriodicFvmStep`. -/
theorem lwrPeriodicFvmStep_def {M : ℕ} (hM : 0 < M) (dt dx : ℝ) (flux : Fin M → ℝ)
    (u : Fin M → ℝ) :
    lwrPeriodicFvmStep hM dt dx flux u =
      fun j ↦ u j - (dt / dx) * (flux ⟨(j.1 + 1) % M, Nat.mod_lt _ hM⟩ - flux j) := rfl

@[simp, grind =] theorem lwrPeriodicFvmStep_apply {M : ℕ} (hM : 0 < M) (dt dx : ℝ)
    (flux : Fin M → ℝ) (u : Fin M → ℝ) (j : Fin M) :
    lwrPeriodicFvmStep hM dt dx flux u j =
      u j - (dt / dx) * (flux ⟨(j.1 + 1) % M, Nat.mod_lt _ hM⟩ - flux j) := rfl

/-- **Exact discrete mass conservation of the periodic 1D finite-volume step.** For any numerical
interface flux vector `flux : Fin M → ℝ` (including Godunov with Roe solver and van Leer flux
limiter), `∑ j, lwrPeriodicFvmStep hM dt dx flux u j = ∑ j, u j`. -/
@[grind =] theorem sum_lwrPeriodicFvmStep {M : ℕ} (hM : 0 < M) (dt dx : ℝ)
    (flux : Fin M → ℝ) (u : Fin M → ℝ) :
    ∑ j : Fin M, lwrPeriodicFvmStep hM dt dx flux u j = ∑ j : Fin M, u j := by
  have hshift : ∑ j : Fin M, flux ⟨(j.1 + 1) % M, Nat.mod_lt _ hM⟩ = ∑ j : Fin M, flux j :=
    Equiv.sum_comp (periodicShiftEquiv hM) flux
  simp only [lwrPeriodicFvmStep_apply, Finset.sum_sub_distrib, ← Finset.mul_sum, hshift, sub_self,
    mul_zero, sub_zero]

/-- `lwrPeriodicFvmStep` preserves the sum-to-one invariant `IsVecMassPreserving`. -/
theorem isVecMassPreserving_lwrPeriodicFvmStep {M : ℕ} (hM : 0 < M) (dt dx : ℝ)
    (flux : Fin M → ℝ) {u : Fin M → ℝ} (hu : IsVecMassPreserving u) :
    IsVecMassPreserving (lwrPeriodicFvmStep hM dt dx flux u) := by
  rw [isVecMassPreserving_iff, sum_lwrPeriodicFvmStep]
  exact isVecMassPreserving_iff.mp hu

/-- Multi-step conservative finite-volume trajectory `ℕ → Fin M → ℝ` generated by any
state-dependent numerical interface flux operator `fluxOp : (Fin M → ℝ) → Fin M → ℝ`. -/
@[expose] def lwrPeriodicFvmTraj {M : ℕ} (hM : 0 < M) (dt dx : ℝ)
    (fluxOp : (Fin M → ℝ) → Fin M → ℝ) (u0 : Fin M → ℝ) : ℕ → Fin M → ℝ
  | 0 => u0
  | k + 1 =>
      let uk := lwrPeriodicFvmTraj hM dt dx fluxOp u0 k
      lwrPeriodicFvmStep hM dt dx (fluxOp uk) uk

/-- Initial state of `Papers.arxiv_2601_14794.lwrPeriodicFvmTraj`. -/
@[simp, grind =] theorem lwrPeriodicFvmTraj_zero {M : ℕ} (hM : 0 < M) (dt dx : ℝ)
    (fluxOp : (Fin M → ℝ) → Fin M → ℝ) (u0 : Fin M → ℝ) :
    lwrPeriodicFvmTraj hM dt dx fluxOp u0 0 = u0 := rfl

/-- Step recurrence of `Papers.arxiv_2601_14794.lwrPeriodicFvmTraj`. -/
@[simp, grind =] theorem lwrPeriodicFvmTraj_succ {M : ℕ} (hM : 0 < M) (dt dx : ℝ)
    (fluxOp : (Fin M → ℝ) → Fin M → ℝ) (u0 : Fin M → ℝ) (k : ℕ) :
    lwrPeriodicFvmTraj hM dt dx fluxOp u0 (k + 1) =
      lwrPeriodicFvmStep hM dt dx (fluxOp (lwrPeriodicFvmTraj hM dt dx fluxOp u0 k))
        (lwrPeriodicFvmTraj hM dt dx fluxOp u0 k) := rfl

/-- Total discrete mass is conserved across all time steps `k : ℕ` of `lwrPeriodicFvmTraj`. -/
@[simp, grind =] theorem sum_lwrPeriodicFvmTraj {M : ℕ} (hM : 0 < M) (dt dx : ℝ)
    (fluxOp : (Fin M → ℝ) → Fin M → ℝ) (u0 : Fin M → ℝ) (k : ℕ) :
    ∑ j : Fin M, lwrPeriodicFvmTraj hM dt dx fluxOp u0 k j = ∑ j : Fin M, u0 j := by
  induction k with
  | zero => rfl
  | succ k ih => rw [lwrPeriodicFvmTraj_succ, sum_lwrPeriodicFvmStep, ih]

/-- If `u0` satisfies `IsVecMassPreserving`, then every snapshot along `lwrPeriodicFvmTraj`
satisfies `IsVecMassPreserving`. -/
theorem isVecMassPreserving_lwrPeriodicFvmTraj {M : ℕ} (hM : 0 < M) (dt dx : ℝ)
    (fluxOp : (Fin M → ℝ) → Fin M → ℝ) {u0 : Fin M → ℝ} (hu0 : IsVecMassPreserving u0)
    (k : ℕ) : IsVecMassPreserving (lwrPeriodicFvmTraj hM dt dx fluxOp u0 k) := by
  rw [isVecMassPreserving_iff, sum_lwrPeriodicFvmTraj]
  exact isVecMassPreserving_iff.mp hu0

end LWRTrafficModel

/-! ## Section 4: Case Study 2 — 2D Rotated MRI Images -/

section MRIBenchmark

/-- Flattens an `H × W` gray-scale image `img : Matrix (Fin H) (Fin W) ℝ` into a vector in
`Fin (H * W) → ℝ` via `finProdFinEquiv`. -/
@[expose] def mriFlattenImage {H W : ℕ} (img : Matrix (Fin H) (Fin W) ℝ) : Fin (H * W) → ℝ :=
  fun idx ↦
    let p := finProdFinEquiv.symm idx
    img p.1 p.2

/-- Definitional formula for `Papers.arxiv_2601_14794.mriFlattenImage`. -/
theorem mriFlattenImage_def {H W : ℕ} (img : Matrix (Fin H) (Fin W) ℝ) :
    mriFlattenImage img = fun idx ↦ img (finProdFinEquiv.symm idx).1
      (finProdFinEquiv.symm idx).2 := rfl

@[simp, grind =] theorem mriFlattenImage_apply {H W : ℕ} (img : Matrix (Fin H) (Fin W) ℝ)
    (idx : Fin (H * W)) :
    mriFlattenImage img idx = img (finProdFinEquiv.symm idx).1
      (finProdFinEquiv.symm idx).2 := rfl

/-- Total pixel intensity of `mriFlattenImage img` equals the double sum `∑ r, ∑ c, img r c`. -/
@[grind =] theorem sum_mriFlattenImage {H W : ℕ} (img : Matrix (Fin H) (Fin W) ℝ) :
    ∑ idx : Fin (H * W), mriFlattenImage img idx = ∑ r : Fin H, ∑ c : Fin W, img r c := by
  calc ∑ idx : Fin (H * W), img (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
      = ∑ p : Fin H × Fin W, img p.1 p.2 :=
          Equiv.sum_comp finProdFinEquiv.symm (fun p : Fin H × Fin W ↦ img p.1 p.2)
    _ = ∑ r : Fin H, ∑ c : Fin W, img r c := Fintype.sum_prod_type _

/-- Flattens and normalizes an `H × W` gray-scale MRI image so that its total pixel intensity sums
to unity. -/
@[expose] def mriNormalizeImage {H W : ℕ} (img : Matrix (Fin H) (Fin W) ℝ) : Fin (H * W) → ℝ :=
  normalizeMassVec (mriFlattenImage img)

/-- Definitional formula for `Papers.arxiv_2601_14794.mriNormalizeImage`. -/
theorem mriNormalizeImage_def {H W : ℕ} (img : Matrix (Fin H) (Fin W) ℝ) :
    mriNormalizeImage img = normalizeMassVec (mriFlattenImage img) := rfl

@[simp, grind =] theorem mriNormalizeImage_apply {H W : ℕ} (img : Matrix (Fin H) (Fin W) ℝ)
    (idx : Fin (H * W)) :
    mriNormalizeImage img idx =
      (∑ r : Fin H, ∑ c : Fin W, img r c)⁻¹ * mriFlattenImage img idx := by
  rw [mriNormalizeImage_def, normalizeMassVec_apply, sum_mriFlattenImage]

/-- Any `H × W` image (in particular `128 × 128`) with nonzero total pixel intensity normalizes via
`mriNormalizeImage` to a vector satisfying `IsVecMassPreserving`. -/
theorem isVecMassPreserving_mriNormalizeImage {H W : ℕ} {img : Matrix (Fin H) (Fin W) ℝ}
    (hsum : ∑ r : Fin H, ∑ c : Fin W, img r c ≠ 0) :
    IsVecMassPreserving (mriNormalizeImage img) := by
  rw [mriNormalizeImage_def]
  exact isVecMassPreserving_normalizeMassVec (by rwa [sum_mriFlattenImage])

end MRIBenchmark

/-! ## Section 5: Case Study 3 — Hughes 2D Pedestrian Model -/

section HughesPedestrianModel

/-- Linear density-speed relation `f(rho) = vMax * (1 - rho / rhoMax)` in Hughes's pedestrian crowd
dynamics model. -/
@[expose] def hughesSpeed (vMax rhoMax rho : ℝ) : ℝ :=
  vMax * (1 - rho / rhoMax)

/-- Definitional formula for `Papers.arxiv_2601_14794.hughesSpeed`. -/
theorem hughesSpeed_def (vMax rhoMax rho : ℝ) :
    hughesSpeed vMax rhoMax rho = vMax * (1 - rho / rhoMax) := rfl

@[simp, grind =] theorem hughesSpeed_zero_density (vMax rhoMax : ℝ) :
    hughesSpeed vMax rhoMax 0 = vMax := by
  simp [hughesSpeed_def]

@[simp, grind =] theorem hughesSpeed_jam_density (vMax : ℝ) {rhoMax : ℝ} (h : rhoMax ≠ 0) :
    hughesSpeed vMax rhoMax rhoMax = 0 := by
  simp [hughesSpeed_def, div_self h]

/-- For physical densities `rho ≤ rhoMax` (`0 < rhoMax`) and `0 ≤ vMax`, `hughesSpeed` is
nonnegative. -/
theorem hughesSpeed_nonneg {vMax rhoMax rho : ℝ} (hv : 0 ≤ vMax) (hrm : 0 < rhoMax)
    (hr : rho ≤ rhoMax) : 0 ≤ hughesSpeed vMax rhoMax rho := by
  rw [hughesSpeed_def]
  exact mul_nonneg hv (sub_nonneg.mpr ((div_le_one hrm).mpr hr))

/-- Effective horizontal flux across the left face of cell `p = (i, j)` on `Fin nx × Fin ny`,
wrapping periodically in `i` (`0 < nx`) and enforcing homogeneous Neumann (zero-flux) conditions
whenever either adjacent cell lies outside the active fluid domain `fluid` (inside an obstacle). -/
@[expose] def hughesHorizFaceFlux {nx ny : ℕ} (hnx : 0 < nx) (fluid : Finset (Fin nx × Fin ny))
    (fx : Fin nx × Fin ny → ℝ) (p : Fin nx × Fin ny) : ℝ :=
  if ((periodicShiftEquiv hnx).symm p.1, p.2) ∈ fluid ∧ p ∈ fluid then fx p else 0

/-- Definitional formula for `Papers.arxiv_2601_14794.hughesHorizFaceFlux`. -/
theorem hughesHorizFaceFlux_def {nx ny : ℕ} (hnx : 0 < nx) (fluid : Finset (Fin nx × Fin ny))
    (fx : Fin nx × Fin ny → ℝ) (p : Fin nx × Fin ny) :
    hughesHorizFaceFlux hnx fluid fx p =
      if ((periodicShiftEquiv hnx).symm p.1, p.2) ∈ fluid ∧ p ∈ fluid then fx p else 0 := rfl

/-- Effective vertical flux across horizontal face `k` (`0 ≤ k ≤ ny`) in column `i : Fin nx`,
enforcing homogeneous Neumann (zero-flux) conditions on the corridor walls (`k = 0`, `k ≥ ny`) and
across any interior obstacle boundary (`∉ fluid`). -/
@[expose] def hughesVertFace {nx ny : ℕ} (fluid : Finset (Fin nx × Fin ny))
    (fy : Fin nx × Fin ny → ℝ) (i : Fin nx) (k : ℕ) : ℝ :=
  if hk : 0 < k ∧ k < ny then
    if (i, ⟨k - 1, by omega⟩) ∈ fluid ∧ (i, ⟨k, hk.2⟩) ∈ fluid then fy (i, ⟨k, hk.2⟩) else 0
  else 0

/-- Definitional formula for `Papers.arxiv_2601_14794.hughesVertFace`. -/
theorem hughesVertFace_def {nx ny : ℕ} (fluid : Finset (Fin nx × Fin ny))
    (fy : Fin nx × Fin ny → ℝ) (i : Fin nx) (k : ℕ) :
    hughesVertFace fluid fy i k =
      if hk : 0 < k ∧ k < ny then
        if (i, ⟨k - 1, by omega⟩) ∈ fluid ∧ (i, ⟨k, hk.2⟩) ∈ fluid then fy (i, ⟨k, hk.2⟩) else 0
      else 0 := rfl

/-- Effective vertical flux across the bottom face of cell `p = (i, j)`, enforcing zero flux on the
bottom corridor wall (`j = 0`) and on any obstacle boundary (`∉ fluid`). -/
@[expose] def hughesVertBotFlux {nx ny : ℕ} (fluid : Finset (Fin nx × Fin ny))
    (fy : Fin nx × Fin ny → ℝ) (p : Fin nx × Fin ny) : ℝ :=
  hughesVertFace fluid fy p.1 p.2.1

/-- Definitional formula for `Papers.arxiv_2601_14794.hughesVertBotFlux`. -/
theorem hughesVertBotFlux_def {nx ny : ℕ} (fluid : Finset (Fin nx × Fin ny))
    (fy : Fin nx × Fin ny → ℝ) (p : Fin nx × Fin ny) :
    hughesVertBotFlux fluid fy p =
      if hk : 0 < p.2.1 ∧ p.2.1 < ny then
        if (p.1, ⟨p.2.1 - 1, by omega⟩) ∈ fluid ∧ (p.1, ⟨p.2.1, hk.2⟩) ∈ fluid then
          fy (p.1, ⟨p.2.1, hk.2⟩)
        else 0
      else 0 := rfl

/-- Effective vertical flux across the top face of cell `p = (i, j)`, enforcing zero flux on the
top corridor wall (`j + 1 = ny`) and on any obstacle boundary (`∉ fluid`). -/
@[expose] def hughesVertTopFlux {nx ny : ℕ} (fluid : Finset (Fin nx × Fin ny))
    (fy : Fin nx × Fin ny → ℝ) (p : Fin nx × Fin ny) : ℝ :=
  hughesVertFace fluid fy p.1 (p.2.1 + 1)

/-- Definitional formula for `Papers.arxiv_2601_14794.hughesVertTopFlux`. -/
theorem hughesVertTopFlux_def {nx ny : ℕ} (fluid : Finset (Fin nx × Fin ny))
    (fy : Fin nx × Fin ny → ℝ) (p : Fin nx × Fin ny) :
    hughesVertTopFlux fluid fy p =
      if hk : 0 < p.2.1 + 1 ∧ p.2.1 + 1 < ny then
        if (p.1, ⟨p.2.1, by omega⟩) ∈ fluid ∧ (p.1, ⟨p.2.1 + 1, hk.2⟩) ∈ fluid then
          fy (p.1, ⟨p.2.1 + 1, hk.2⟩)
        else 0
      else 0 := rfl

/-- Conservative 2D finite-volume time-step update on `Fin nx × Fin ny` for Hughes's pedestrian
model with periodic horizontal boundaries and zero-flux vertical wall and obstacle boundaries. -/
@[expose] def hughesFvmStep {nx ny : ℕ} (hnx : 0 < nx) (dt dx dy : ℝ)
    (fluid : Finset (Fin nx × Fin ny)) (fx fy : Fin nx × Fin ny → ℝ)
    (u : Fin nx × Fin ny → ℝ) : Fin nx × Fin ny → ℝ :=
  fun p ↦
    u p - (dt / dx) *
        (hughesHorizFaceFlux hnx fluid fx (periodicShiftEquiv hnx p.1, p.2) -
          hughesHorizFaceFlux hnx fluid fx p) -
      (dt / dy) * (hughesVertTopFlux fluid fy p - hughesVertBotFlux fluid fy p)

/-- Definitional formula for `Papers.arxiv_2601_14794.hughesFvmStep`. -/
theorem hughesFvmStep_def {nx ny : ℕ} (hnx : 0 < nx) (dt dx dy : ℝ)
    (fluid : Finset (Fin nx × Fin ny)) (fx fy : Fin nx × Fin ny → ℝ)
    (u : Fin nx × Fin ny → ℝ) :
    hughesFvmStep hnx dt dx dy fluid fx fy u =
      fun p ↦
        u p - (dt / dx) *
            (hughesHorizFaceFlux hnx fluid fx (periodicShiftEquiv hnx p.1, p.2) -
              hughesHorizFaceFlux hnx fluid fx p) -
          (dt / dy) * (hughesVertTopFlux fluid fy p - hughesVertBotFlux fluid fy p) := rfl

@[simp, grind =] theorem hughesFvmStep_apply {nx ny : ℕ} (hnx : 0 < nx) (dt dx dy : ℝ)
    (fluid : Finset (Fin nx × Fin ny)) (fx fy : Fin nx × Fin ny → ℝ)
    (u : Fin nx × Fin ny → ℝ) (p : Fin nx × Fin ny) :
    hughesFvmStep hnx dt dx dy fluid fx fy u p =
      u p - (dt / dx) *
          (hughesHorizFaceFlux hnx fluid fx (periodicShiftEquiv hnx p.1, p.2) -
            hughesHorizFaceFlux hnx fluid fx p) -
        (dt / dy) * (hughesVertTopFlux fluid fy p - hughesVertBotFlux fluid fy p) := rfl

/-- Every inactive (obstacle) cell `p ∉ fluid` experiences zero net flux across all four faces, so
`hughesFvmStep` leaves `u p` unchanged. -/
theorem hughesFvmStep_of_not_mem_fluid {nx ny : ℕ} (hnx : 0 < nx) (dt dx dy : ℝ)
    (fluid : Finset (Fin nx × Fin ny)) (fx fy : Fin nx × Fin ny → ℝ)
    (u : Fin nx × Fin ny → ℝ) {p : Fin nx × Fin ny} (hp : p ∉ fluid) :
    hughesFvmStep hnx dt dx dy fluid fx fy u p = u p := by
  rcases p with ⟨i, j⟩
  have hhL : hughesHorizFaceFlux hnx fluid fx (i, j) = 0 := by
    simp [hughesHorizFaceFlux_def, hp]
  have hhR : hughesHorizFaceFlux hnx fluid fx (periodicShiftEquiv hnx i, j) = 0 := by
    simp [hughesHorizFaceFlux_def, hp]
  have hvB : hughesVertBotFlux fluid fy (i, j) = 0 := by
    rw [hughesVertBotFlux_def]
    split_ifs with hk hmem
    · exact False.elim (hp hmem.2)
    · rfl
    · rfl
  have hvT : hughesVertTopFlux fluid fy (i, j) = 0 := by
    rw [hughesVertTopFlux_def]
    split_ifs with hk hmem
    · exact False.elim (hp hmem.1)
    · rfl
    · rfl
  rw [hughesFvmStep_apply, hhL, hhR, hvB, hvT]
  ring

/-- Exact discrete mass conservation of `hughesFvmStep` summed over the full 2D grid
`Fin nx × Fin ny`. -/
@[grind =] theorem sum_univ_hughesFvmStep {nx ny : ℕ} (hnx : 0 < nx) (dt dx dy : ℝ)
    (fluid : Finset (Fin nx × Fin ny)) (fx fy : Fin nx × Fin ny → ℝ)
    (u : Fin nx × Fin ny → ℝ) :
    ∑ p : Fin nx × Fin ny, hughesFvmStep hnx dt dx dy fluid fx fy u p =
      ∑ p : Fin nx × Fin ny, u p := by
  have hhoriz : ∀ j : Fin ny,
      ∑ i : Fin nx,
        (hughesHorizFaceFlux hnx fluid fx (periodicShiftEquiv hnx i, j) -
          hughesHorizFaceFlux hnx fluid fx (i, j)) = 0 := fun j ↦ by
    rw [Finset.sum_sub_distrib,
      Equiv.sum_comp (periodicShiftEquiv hnx) (fun i ↦ hughesHorizFaceFlux hnx fluid fx (i, j)),
      sub_self]
  have hvert : ∀ i : Fin nx,
      ∑ j : Fin ny,
        (hughesVertTopFlux fluid fy (i, j) - hughesVertBotFlux fluid fy (i, j)) = 0 := fun i ↦ by
    change ∑ j : Fin ny, (hughesVertFace fluid fy i (j.1 + 1) - hughesVertFace fluid fy i j.1) = 0
    rw [Fin.sum_univ_eq_sum_range
        (fun k ↦ hughesVertFace fluid fy i (k + 1) - hughesVertFace fluid fy i k),
      Finset.sum_range_sub (fun k ↦ hughesVertFace fluid fy i k) ny]
    simp [hughesVertFace]
  have hsum_h : ∑ p : Fin nx × Fin ny,
      (hughesHorizFaceFlux hnx fluid fx (periodicShiftEquiv hnx p.1, p.2) -
        hughesHorizFaceFlux hnx fluid fx p) = 0 := by
    rw [Fintype.sum_prod_type_right]
    simp [hhoriz]
  have hsum_v : ∑ p : Fin nx × Fin ny,
      (hughesVertTopFlux fluid fy p - hughesVertBotFlux fluid fy p) = 0 := by
    rw [Fintype.sum_prod_type]
    simp [hvert]
  simp only [hughesFvmStep_apply, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_h, hsum_v,
    mul_zero, sub_zero]

/-- **Exact discrete mass conservation of `hughesFvmStep` over active fluid cells `fluid`.** -/
@[grind =] theorem sum_hughesFvmStep {nx ny : ℕ} (hnx : 0 < nx) (dt dx dy : ℝ)
    (fluid : Finset (Fin nx × Fin ny)) (fx fy : Fin nx × Fin ny → ℝ)
    (u : Fin nx × Fin ny → ℝ) :
    ∑ p ∈ fluid, hughesFvmStep hnx dt dx dy fluid fx fy u p = ∑ p ∈ fluid, u p := by
  have huniv := sum_univ_hughesFvmStep hnx dt dx dy fluid fx fy u
  rw [← Finset.sum_sdiff (Finset.subset_univ fluid),
    ← Finset.sum_sdiff (s₁ := fluid) (s₂ := Finset.univ) (Finset.subset_univ fluid)] at huniv
  have hcompl : ∑ p ∈ Finset.univ \ fluid, hughesFvmStep hnx dt dx dy fluid fx fy u p =
      ∑ p ∈ Finset.univ \ fluid, u p :=
    Finset.sum_congr rfl fun p hp ↦
      hughesFvmStep_of_not_mem_fluid hnx dt dx dy fluid fx fy u (Finset.mem_sdiff.mp hp).2
  linarith

/-- Flattens a 2D pedestrian density field `u : Fin nx × Fin ny → ℝ` into `Fin (nx * ny) → ℝ` via
`finProdFinEquiv`. -/
@[expose] def hughesFlattenState {nx ny : ℕ} (u : Fin nx × Fin ny → ℝ) : Fin (nx * ny) → ℝ :=
  fun idx ↦ u (finProdFinEquiv.symm idx)

/-- Definitional formula for `Papers.arxiv_2601_14794.hughesFlattenState`. -/
theorem hughesFlattenState_def {nx ny : ℕ} (u : Fin nx × Fin ny → ℝ) :
    hughesFlattenState u = fun idx ↦ u (finProdFinEquiv.symm idx) := rfl

@[simp, grind =] theorem hughesFlattenState_apply {nx ny : ℕ} (u : Fin nx × Fin ny → ℝ)
    (idx : Fin (nx * ny)) :
    hughesFlattenState u idx = u (finProdFinEquiv.symm idx) := rfl

/-- Total mass of `hughesFlattenState u` equals the 2D grid sum `∑ p, u p`. -/
@[grind =] theorem sum_hughesFlattenState {nx ny : ℕ} (u : Fin nx × Fin ny → ℝ) :
    ∑ idx : Fin (nx * ny), hughesFlattenState u idx = ∑ p : Fin nx × Fin ny, u p :=
  Equiv.sum_comp finProdFinEquiv.symm u

/-- Multi-step 2D conservative finite-volume trajectory `ℕ → Fin nx × Fin ny → ℝ` for Hughes's
pedestrian model under arbitrary state-dependent horizontal and vertical flux operators (such as
upwind Godunov coupled to the Fast Sweeping Method Eikonal potential). -/
@[expose] def hughesFvmTraj {nx ny : ℕ} (hnx : 0 < nx) (dt dx dy : ℝ)
    (fluid : Finset (Fin nx × Fin ny))
    (fluxOp : (Fin nx × Fin ny → ℝ) → (Fin nx × Fin ny → ℝ) × (Fin nx × Fin ny → ℝ))
    (u0 : Fin nx × Fin ny → ℝ) : ℕ → Fin nx × Fin ny → ℝ
  | 0 => u0
  | k + 1 =>
      let uk := hughesFvmTraj hnx dt dx dy fluid fluxOp u0 k
      let f := fluxOp uk
      hughesFvmStep hnx dt dx dy fluid f.1 f.2 uk

/-- Initial state of `Papers.arxiv_2601_14794.hughesFvmTraj`. -/
@[simp, grind =] theorem hughesFvmTraj_zero {nx ny : ℕ} (hnx : 0 < nx) (dt dx dy : ℝ)
    (fluid : Finset (Fin nx × Fin ny))
    (fluxOp : (Fin nx × Fin ny → ℝ) → (Fin nx × Fin ny → ℝ) × (Fin nx × Fin ny → ℝ))
    (u0 : Fin nx × Fin ny → ℝ) :
    hughesFvmTraj hnx dt dx dy fluid fluxOp u0 0 = u0 := rfl

/-- Step recurrence of `Papers.arxiv_2601_14794.hughesFvmTraj`. -/
@[simp, grind =] theorem hughesFvmTraj_succ {nx ny : ℕ} (hnx : 0 < nx) (dt dx dy : ℝ)
    (fluid : Finset (Fin nx × Fin ny))
    (fluxOp : (Fin nx × Fin ny → ℝ) → (Fin nx × Fin ny → ℝ) × (Fin nx × Fin ny → ℝ))
    (u0 : Fin nx × Fin ny → ℝ) (k : ℕ) :
    hughesFvmTraj hnx dt dx dy fluid fluxOp u0 (k + 1) =
      let uk := hughesFvmTraj hnx dt dx dy fluid fluxOp u0 k
      hughesFvmStep hnx dt dx dy fluid (fluxOp uk).1 (fluxOp uk).2 uk := rfl

/-- Exact discrete mass conservation over `fluid` across all steps `k : ℕ` of `hughesFvmTraj`. -/
@[simp, grind =] theorem sum_hughesFvmTraj {nx ny : ℕ} (hnx : 0 < nx) (dt dx dy : ℝ)
    (fluid : Finset (Fin nx × Fin ny))
    (fluxOp : (Fin nx × Fin ny → ℝ) → (Fin nx × Fin ny → ℝ) × (Fin nx × Fin ny → ℝ))
    (u0 : Fin nx × Fin ny → ℝ) (k : ℕ) :
    ∑ p ∈ fluid, hughesFvmTraj hnx dt dx dy fluid fluxOp u0 k p = ∑ p ∈ fluid, u0 p := by
  induction k with
  | zero => rfl
  | succ k ih => rw [hughesFvmTraj_succ, sum_hughesFvmStep, ih]

/-- If `hughesFlattenState u0` satisfies `IsVecMassPreserving`, then every flattened snapshot along
`hughesFvmTraj` satisfies `IsVecMassPreserving`. -/
theorem isVecMassPreserving_hughesFlattenState_traj {nx ny : ℕ} (hnx : 0 < nx) (dt dx dy : ℝ)
    (fluid : Finset (Fin nx × Fin ny))
    (fluxOp : (Fin nx × Fin ny → ℝ) → (Fin nx × Fin ny → ℝ) × (Fin nx × Fin ny → ℝ))
    {u0 : Fin nx × Fin ny → ℝ} (hu0 : IsVecMassPreserving (hughesFlattenState u0)) (k : ℕ) :
    IsVecMassPreserving (hughesFlattenState (hughesFvmTraj hnx dt dx dy fluid fluxOp u0 k)) := by
  rw [isVecMassPreserving_iff, sum_hughesFlattenState]
  have hsum : ∀ m : ℕ,
      ∑ p : Fin nx × Fin ny, hughesFvmTraj hnx dt dx dy fluid fluxOp u0 m p =
        ∑ p : Fin nx × Fin ny, u0 p := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ihm => rw [hughesFvmTraj_succ, sum_univ_hughesFvmStep, ihm]
  rw [hsum k, ← sum_hughesFlattenState]
  exact isVecMassPreserving_iff.mp hu0

end HughesPedestrianModel

/-! ## Section 6: End-to-End RANDSMAP Mass Preservation Across Benchmarks -/

section RandsmapBenchmarkBridge

/-- **In-sample RANDSMAP conservation on conservative benchmark snapshots (`λ > 0`).** For any
collection of `n` mass-preserving snapshots `cols : Fin n → Fin M → ℝ` (`0 < M`, e.g. from
`lwrPeriodicFvmTraj`, `mriNormalizeImage`, or `hughesFvmTraj`), any augmented feature matrix
`rfnnFeatureMatrix ΦTilde` with compact SVD `(U, σ, V)`, and `0 < lam`, the RANDSMAP reconstruction
`randsmapRecon (randsmapCoeffs U σ V (snapshotMatrix cols) lam) (rfnnFeatureMatrix ΦTilde)`
preserves exact discrete total mass. -/
theorem isMassPreserving_randsmapRecon_benchmark {M n P r : ℕ} (hM : 0 < M)
    {cols : Fin n → Fin M → ℝ} (hcols : ∀ i : Fin n, IsVecMassPreserving (cols i))
    (ΦTilde : Matrix (Fin n) (Fin P) ℝ) {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ}
    {V : Matrix (Fin (P + 1)) (Fin r) ℝ}
    (hsvd : IsCompactSVD (rfnnFeatureMatrix ΦTilde) U σ V) {lam : ℝ} (hlam : 0 < lam) :
    IsMassPreserving (randsmapRecon (randsmapCoeffs U σ V (snapshotMatrix cols) lam)
      (rfnnFeatureMatrix ΦTilde)) :=
  isMassPreserving_randsmapRecon_rfnnFeatureMatrix ΦTilde hM hsvd
    (isMassPreserving_snapshotMatrix_iff.mpr hcols) hlam

/-- Pointwise `massConservationError` vanishes identically for every reconstructed training column
in `isMassPreserving_randsmapRecon_benchmark`. -/
theorem massConservationError_randsmapRecon_benchmark_eq_zero {M n P r : ℕ} (hM : 0 < M)
    {cols : Fin n → Fin M → ℝ} (hcols : ∀ i : Fin n, IsVecMassPreserving (cols i))
    (ΦTilde : Matrix (Fin n) (Fin P) ℝ) {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ}
    {V : Matrix (Fin (P + 1)) (Fin r) ℝ}
    (hsvd : IsCompactSVD (rfnnFeatureMatrix ΦTilde) U σ V) {lam : ℝ} (hlam : 0 < lam)
    (i : Fin n) :
    let XHat := randsmapRecon (randsmapCoeffs U σ V (snapshotMatrix cols) lam)
      (rfnnFeatureMatrix ΦTilde)
    massConservationError (fun j ↦ XHat j i) = 0 := by
  intro XHat
  rw [massConservationError_eq_zero_iff]
  exact (isMassPreserving_randsmapRecon_benchmark hM hcols ΦTilde hsvd hlam).col_isVecMassPreserving
    i

/-- **Out-of-sample RANDSMAP conservation on conservative benchmark snapshots (`λ > 0`).** Under
`¬ ∃ v, ΦTilde *ᵥ v = onesVec n`, unseen test reconstructions `randsmapRecon ... (rfnnFeatureMatrix
ΦTildeStar)` preserve exact discrete total mass and have zero pointwise `massConservationError`. -/
theorem isMassPreserving_randsmapRecon_benchmark_outOfSample {M n L P r : ℕ} (hM : 0 < M)
    {cols : Fin n → Fin M → ℝ} (hcols : ∀ i : Fin n, IsVecMassPreserving (cols i))
    {ΦTilde : Matrix (Fin n) (Fin P) ℝ} (ΦTildeStar : Matrix (Fin L) (Fin P) ℝ)
    {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ} {V : Matrix (Fin (P + 1)) (Fin r) ℝ}
    (hsvd : IsCompactSVD (rfnnFeatureMatrix ΦTilde) U σ V)
    (hnot : ¬ ∃ v : Fin P → ℝ, ΦTilde *ᵥ v = onesVec n) {lam : ℝ} (hlam : 0 < lam) :
    IsMassPreserving (randsmapRecon (randsmapCoeffs U σ V (snapshotMatrix cols) lam)
      (rfnnFeatureMatrix ΦTildeStar)) ∧
      ∀ l : Fin L, massConservationError (fun j ↦
        randsmapRecon (randsmapCoeffs U σ V (snapshotMatrix cols) lam)
          (rfnnFeatureMatrix ΦTildeStar) j l) = 0 := by
  have hmp := isMassPreserving_randsmapRecon_outOfSample ΦTildeStar hM hsvd
    (isMassPreserving_snapshotMatrix_iff.mpr hcols) hnot hlam
  exact ⟨hmp, fun l ↦ massConservationError_eq_zero_iff.mpr (hmp.col_isVecMassPreserving l)⟩

/-- **Vanishing-regularization (`λ = 0`) RANDSMAP conservation on conservative benchmark
snapshots.** -/
theorem isMassPreserving_randsmapRecon_pinv_benchmark {M n P : ℕ}
    {cols : Fin n → Fin M → ℝ} (hcols : ∀ i : Fin n, IsVecMassPreserving (cols i))
    (ΦTilde : Matrix (Fin n) (Fin P) ℝ) :
    IsMassPreserving (randsmapRecon ((rfnnFeatureMatrix ΦTilde).pinv * (snapshotMatrix cols)ᵀ)
      (rfnnFeatureMatrix ΦTilde)) :=
  isMassPreserving_randsmapRecon_pinv_rfnnFeatureMatrix ΦTilde
    (isMassPreserving_snapshotMatrix_iff.mpr hcols)

/-- Active corridor cells for the `200 × 50` Hughes pedestrian benchmark (`[0, 20] × [0, 5]` with
interior obstacle `[10, 11] × [2, 3]`, corresponding to cell indices `[100, 110) × [20, 30)`). -/
@[expose] def hughesBenchmarkFluid : Finset (Fin 200 × Fin 50) :=
  Finset.univ.filter fun p ↦ ¬ (100 ≤ p.1.1 ∧ p.1.1 < 110 ∧ 20 ≤ p.2.1 ∧ p.2.1 < 30)

/-- Definitional formula for `Papers.arxiv_2601_14794.hughesBenchmarkFluid`. -/
theorem hughesBenchmarkFluid_def :
    hughesBenchmarkFluid =
      Finset.univ.filter fun p ↦ ¬ (100 ≤ p.1.1 ∧ p.1.1 < 110 ∧ 20 ≤ p.2.1 ∧ p.2.1 < 30) := rfl

@[simp, grind =] theorem mem_hughesBenchmarkFluid_iff {p : Fin 200 × Fin 50} :
    p ∈ hughesBenchmarkFluid ↔ ¬ (100 ≤ p.1.1 ∧ p.1.1 < 110 ∧ 20 ≤ p.2.1 ∧ p.2.1 < 30) := by
  simp [hughesBenchmarkFluid_def]

/-- The Gaussian width parameter `w_x = w_y = √3` used in `hughesBenchmarkRaw` lies in the
benchmark sampling interval `[1.6, 2)`. -/
theorem hughesBenchmarkWidth_mem_Ico : Real.sqrt 3 ∈ Set.Ico (1.6 : ℝ) 2 := by
  rw [Set.mem_Ico]
  refine ⟨?_, ?_⟩
  · exact (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg 3)).mp (by
      rw [Real.sq_sqrt (by norm_num)]; norm_num)
  · exact (sq_lt_sq₀ (Real.sqrt_nonneg 3) zero_le_two).mp (by
      rw [Real.sq_sqrt (by norm_num)]; norm_num)

/-- Unnormalized 2D Gaussian initial pedestrian density on `Fin 200 × Fin 50` with physical
coordinates `(x, y) = (i * 20 / 200, j * 5 / 50)`, center `(x_c, y_c) = (2.5, 2.5) ∈ [1.5, 3.5)²`,
and width `w_x = w_y = √3 ∈ [1.6, 2)`, vanishing inside the interior obstacle
`[100, 110) × [20, 30)`. -/
@[expose] def hughesBenchmarkRaw : Fin 200 × Fin 50 → ℝ := fun p ↦
  if 100 ≤ p.1.1 ∧ p.1.1 < 110 ∧ 20 ≤ p.2.1 ∧ p.2.1 < 30 then 0
  else
    let x : ℝ := (p.1.1 : ℝ) * (20 / 200)
    let y : ℝ := (p.2.1 : ℝ) * (5 / 50)
    Real.exp (-((x - 5 / 2) ^ 2 / (2 * (Real.sqrt 3) ^ 2) +
      (y - 5 / 2) ^ 2 / (2 * (Real.sqrt 3) ^ 2)))

/-- Definitional formula for `Papers.arxiv_2601_14794.hughesBenchmarkRaw`. -/
theorem hughesBenchmarkRaw_def (p : Fin 200 × Fin 50) :
    hughesBenchmarkRaw p =
      if 100 ≤ p.1.1 ∧ p.1.1 < 110 ∧ 20 ≤ p.2.1 ∧ p.2.1 < 30 then 0
      else
        let x : ℝ := (p.1.1 : ℝ) * (20 / 200)
        let y : ℝ := (p.2.1 : ℝ) * (5 / 50)
        Real.exp (-((x - 5 / 2) ^ 2 / (2 * (Real.sqrt 3) ^ 2) +
          (y - 5 / 2) ^ 2 / (2 * (Real.sqrt 3) ^ 2))) := rfl

private lemma hughes_gauss_exponent_eq (i j : ℕ) :
    -(((i : ℝ) * (20 / 200) - 5 / 2) ^ 2 / (2 * (Real.sqrt 3) ^ 2) +
      ((j : ℝ) * (5 / 50) - 5 / 2) ^ 2 / (2 * (Real.sqrt 3) ^ 2)) =
      -(((i : ℝ) - 25) ^ 2 + ((j : ℝ) - 25) ^ 2) / 600 := by
  rw [Real.sq_sqrt (by norm_num)]
  ring

/-- Outside the interior obstacle `[100, 110) × [20, 30)`, `hughesBenchmarkRaw p` simplifies in grid
indices to `Real.exp (-(((p.1.1 : ℝ) - 25) ^ 2 + ((p.2.1 : ℝ) - 25) ^ 2) / 600)`. -/
theorem hughesBenchmarkRaw_of_not_obstacle {p : Fin 200 × Fin 50}
    (hp : ¬ (100 ≤ p.1.1 ∧ p.1.1 < 110 ∧ 20 ≤ p.2.1 ∧ p.2.1 < 30)) :
    hughesBenchmarkRaw p =
      Real.exp (-(((p.1.1 : ℝ) - 25) ^ 2 + ((p.2.1 : ℝ) - 25) ^ 2) / 600) := by
  rw [hughesBenchmarkRaw_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hp h)]
  exact congrArg Real.exp (hughes_gauss_exponent_eq p.1.1 p.2.1)

/-- Normalized 2D Gaussian initial pedestrian density on `Fin 200 × Fin 50` supported on
`hughesBenchmarkFluid`. -/
@[expose] def hughesBenchmarkInit : Fin 200 × Fin 50 → ℝ :=
  fun p ↦ (∑ idx : Fin (200 * 50), hughesFlattenState hughesBenchmarkRaw idx)⁻¹ *
    hughesBenchmarkRaw p

/-- Definitional formula for `Papers.arxiv_2601_14794.hughesBenchmarkInit`. -/
theorem hughesBenchmarkInit_def (p : Fin 200 × Fin 50) :
    hughesBenchmarkInit p =
      (∑ idx : Fin (200 * 50), hughesFlattenState hughesBenchmarkRaw idx)⁻¹ *
        hughesBenchmarkRaw p := rfl

/-- `hughesBenchmarkInit` vanishes on all inactive obstacle cells `p ∉ hughesBenchmarkFluid`. -/
theorem hughesBenchmarkInit_of_not_mem_fluid {p : Fin 200 × Fin 50}
    (hp : p ∉ hughesBenchmarkFluid) : hughesBenchmarkInit p = 0 := by
  rw [mem_hughesBenchmarkFluid_iff, not_not] at hp
  rw [hughesBenchmarkInit_def, hughesBenchmarkRaw_def,
    ite_eq_left_iff.mpr fun h ↦ False.elim (h hp), mul_zero]

/-- `hughesFlattenState hughesBenchmarkInit` satisfies the normalized sum-to-one invariant
`IsVecMassPreserving`. -/
theorem isVecMassPreserving_hughesBenchmarkInit :
    IsVecMassPreserving (hughesFlattenState hughesBenchmarkInit) := by
  have h200 : 0 < 200 := by norm_num
  have h50 : 0 < 50 := by norm_num
  let i0 : Fin 200 := ⟨0, h200⟩
  let j0 : Fin 50 := ⟨0, h50⟩
  have hnonneg : ∀ (i : Fin 200) (j : Fin 50), 0 ≤ hughesBenchmarkRaw (i, j) := fun i j ↦ by
    rw [hughesBenchmarkRaw_def]
    split_ifs
    · exact le_rfl
    · exact (Real.exp_pos _).le
  have hp0_pos : 0 < hughesBenchmarkRaw (i0, j0) := by
    have hcond : ¬ (100 ≤ i0.1 ∧ i0.1 < 110 ∧ 20 ≤ j0.1 ∧ j0.1 < 30) := by
      dsimp [i0, j0]; norm_num
    rw [hughesBenchmarkRaw_def]
    simp only [hcond, ↓reduceIte]
    exact Real.exp_pos _
  have hrow0 : 0 < ∑ j : Fin 50, hughesBenchmarkRaw (i0, j) :=
    lt_of_lt_of_le hp0_pos
      (Finset.single_le_sum (fun j _ ↦ hnonneg i0 j) (Finset.mem_univ j0))
  have hsum_pos : 0 < ∑ idx : Fin (200 * 50), hughesFlattenState hughesBenchmarkRaw idx := by
    rw [sum_hughesFlattenState, Fintype.sum_prod_type]
    exact lt_of_lt_of_le hrow0
      (Finset.single_le_sum
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hnonneg i j) (Finset.mem_univ i0))
  have heq : hughesFlattenState hughesBenchmarkInit =
      normalizeMassVec (hughesFlattenState hughesBenchmarkRaw) := by
    ext idx; rfl
  rw [heq]
  exact isVecMassPreserving_normalizeMassVec hsum_pos.ne'

/-- **End-to-end concrete benchmark witness at actual paper resolutions (`M = 400`, `128 × 128`,
and `200 × 50`).** Instantiates:
1. a normalized Gaussian density bump evolved along `lwrPeriodicFvmTraj` on `Fin 400`,
2. a normalized `128 × 128` positive-intensity image via `mriNormalizeImage` (`Fin (128 * 128)`),
3. `hughesBenchmarkInit` evolved along `hughesFvmTraj` on `Fin 200 × Fin 50` around
   `hughesBenchmarkFluid`,
and verifies exact out-of-sample RANDSMAP mass preservation for all three datasets at
`lam = 10⁻³`. -/
theorem exists_lwr_mri_hughes_randsmap_conservation :
    let w : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![1]]
    let b : Fin 1 → ℝ := ![0]
    let y : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![Real.pi / 2]]
    let yStar : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 ![Real.pi / 4], WithLp.toLp 2 ![Real.pi]]
    let ΦTilde : Matrix (Fin 2) (Fin 1) ℝ := rffFeatureMatrix w b y
    let ΦTildeStar : Matrix (Fin 2) (Fin 1) ℝ := rffFeatureMatrix w b yStar
    let Φ_S : Matrix (Fin 2) (Fin 2) ℝ := rfnnFeatureMatrix ΦTilde
    let ΦStar : Matrix (Fin 2) (Fin 2) ℝ := rfnnFeatureMatrix ΦTildeStar
    let lam : ℝ := (1 / 1000 : ℝ)
    let h400 : 0 < 400 := by norm_num
    let rho0_lwr : Fin 400 → ℝ := normalizeMassVec fun j ↦
      Real.exp (-((-5 + (j.1 : ℝ) * (10 / 400)) ^ 2) / (2 * (1 / 2 : ℝ) ^ 2))
    let lwrCols : Fin 2 → Fin 400 → ℝ := fun i ↦
      lwrPeriodicFvmTraj h400 (5 / 1000) (10 / 400)
        (fun u j ↦ lwrFlux 2 1 (u j)) rho0_lwr i.1
    let mriCols : Fin 2 → Fin (128 * 128) → ℝ := fun i ↦
      mriNormalizeImage (Matrix.of fun (r : Fin 128) (c : Fin 128) ↦
        Real.exp (-(((r.1 : ℝ) - 64) ^ 2 + ((c.1 : ℝ) - 64) ^ 2 + (i.1 : ℝ)) / 1000))
    let h200 : 0 < 200 := by norm_num
    let hughesCols : Fin 2 → Fin (200 * 50) → ℝ := fun i ↦
      hughesFlattenState (hughesFvmTraj h200 (25 / 1000) (20 / 200) (5 / 50) hughesBenchmarkFluid
        (fun u ↦ (fun p ↦ u p * hughesSpeed 1 5 (u p), fun _ ↦ 0)) hughesBenchmarkInit i.1)
    IsMassPreserving (randsmapRecon
      (randsmapCoeffs (compactSVDU Φ_S) (compactSVDSigma Φ_S) (compactSVDV Φ_S)
        (snapshotMatrix lwrCols) lam) ΦStar) ∧
    IsMassPreserving (randsmapRecon
      (randsmapCoeffs (compactSVDU Φ_S) (compactSVDSigma Φ_S) (compactSVDV Φ_S)
        (snapshotMatrix mriCols) lam) ΦStar) ∧
    IsMassPreserving (randsmapRecon
      (randsmapCoeffs (compactSVDU Φ_S) (compactSVDSigma Φ_S) (compactSVDV Φ_S)
        (snapshotMatrix hughesCols) lam) ΦStar) := by
  intro w b y yStar ΦTilde ΦTildeStar Φ_S ΦStar lam h400 rho0_lwr lwrCols mriCols h200 hughesCols
  have hlam : 0 < lam := by norm_num [lam]
  have hsvd : IsCompactSVD Φ_S (compactSVDU Φ_S) (compactSVDSigma Φ_S) (compactSVDV Φ_S) :=
    isCompactSVD_compactSVD Φ_S
  have hnot : ¬ ∃ v : Fin 1 → ℝ, ΦTilde *ᵥ v = onesVec 2 := by
    rintro ⟨v, hv⟩
    have hinner : ⟪w 0, y 1⟫_ℝ + b 0 = Real.pi / 2 := by simp [w, b, y, PiLp.inner_apply]
    have hΦ1 : ΦTilde 1 0 = 0 := by
      rw [show ΦTilde 1 0 = rffFeature 1 (w 0) (b 0) (y 1) from rffFeatureMatrix_apply w b y 1 0,
        rffFeature_def, hinner, Real.cos_pi_div_two, mul_zero]
    have h1 := congrFun hv 1
    simp [mulVec, dotProduct, hΦ1] at h1
  have hlwr_sum : ∑ j : Fin 400,
      Real.exp (-((-5 + (j.1 : ℝ) * (10 / 400)) ^ 2) / (2 * (1 / 2 : ℝ) ^ 2)) ≠ 0 :=
    (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨⟨0, h400⟩, Finset.mem_univ _⟩).ne'
  have hlwr_cols : ∀ i : Fin 2, IsVecMassPreserving (lwrCols i) := fun i ↦
    isVecMassPreserving_lwrPeriodicFvmTraj h400 _ _ _
      (isVecMassPreserving_normalizeMassVec hlwr_sum) i.1
  have h128 : 0 < 128 := by norm_num
  have hmri_cols : ∀ i : Fin 2, IsVecMassPreserving (mriCols i) := fun i ↦
    isVecMassPreserving_mriNormalizeImage
      (Finset.sum_pos (fun _ _ ↦ Finset.sum_pos (fun _ _ ↦ Real.exp_pos _)
        ⟨⟨0, h128⟩, Finset.mem_univ _⟩) ⟨⟨0, h128⟩, Finset.mem_univ _⟩).ne'
  have h50 : 0 < 50 := by norm_num
  have hhughes_cols : ∀ i : Fin 2, IsVecMassPreserving (hughesCols i) := fun i ↦
    isVecMassPreserving_hughesFlattenState_traj h200 _ _ _ hughesBenchmarkFluid _
      isVecMassPreserving_hughesBenchmarkInit i.1
  exact ⟨(isMassPreserving_randsmapRecon_benchmark_outOfSample h400 hlwr_cols ΦTildeStar
      hsvd hnot hlam).1,
    (isMassPreserving_randsmapRecon_benchmark_outOfSample (Nat.mul_pos h128 h128) hmri_cols
      ΦTildeStar hsvd hnot hlam).1,
    (isMassPreserving_randsmapRecon_benchmark_outOfSample (Nat.mul_pos h200 h50) hhughes_cols
      ΦTildeStar hsvd hnot hlam).1⟩

end RandsmapBenchmarkBridge

end Papers.arxiv_2601_14794
