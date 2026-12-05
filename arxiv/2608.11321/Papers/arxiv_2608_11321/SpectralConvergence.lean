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

public import Papers.arxiv_2608_11321.SpectralEmbedding
public import TauCeti.Analysis.InnerProductSpace.YuWangSamworth.Alignment

/-!
# Spectral Convergence of Eigenvalues and Eigenvectors

Convergence in probability of rescaled adjacency eigenvalue counts and Frobenius Procrustes
alignment of spectral embeddings for Avrachenkov, Sibemberg, and Van Werde, *Spectral graph
clustering with inhomogeneous latent geometry* (`arXiv:2608.11321v1`), Propositions
`prop: EigenvaluesMatch`, `prop: EigenvectorsMatch`, `prop: EigenvaluesMatch2`, and
`prop: EigenvectorsMatch2` (eqs. `eq:Procruste`, `eq:GiddyWisp`, `eq:Procruste2`):

* `BlockEigenData.deterministic_eigCountIn_eq`, `BlockEigenData.deterministic_procrustes_le`:
  deterministic eigenvalue-count preservation and orthogonal Procrustes alignment bounds under
  spectral gap and matrix operator/Gram perturbation hypotheses.
* `prop_eigenvaluesMatch2`, `prop_eigenvaluesMatch`: convergence in probability and `a.a.s.`
  equality of the empirical eigenvalue counts of `(n ρ_n)⁻¹ A` in `B` to `ν̃(B)` and `ν(B)`.
* `prop_eigenvectorsMatch2`, `prop_eigenvectorsMatch`: `a.a.s.` dimension matching and Procrustes
  convergence in probability `min_{O ∈ O(ν(B))} ‖Ψ̂_B O - Ψ_B‖_F → 0`.

All results in this module are proved under standard Lean axioms.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2608_11321

/-! ### 1. Deterministic Spectral Gap and Procrustes Alignment Bridges -/

namespace BlockEigenData

section Deterministic

variable {d k : ℕ} {M : MultiClusterModel d k} (D : BlockEigenData M)

private lemma hasEigenvalue_or_zero_of_finiteRank {r n : ℕ}
    (f : Fin r ↪ Fin k × M.kernelEigenIdx) {Q : Matrix (Fin n) (Fin r) ℝ}
    (hQ : Qᵀ * Q = 1) (j : Fin n) :
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (finiteRankKernelMat_isHermitian Q (fun i ↦ D.eigPair (f i)))).eigenvalues
        finrank_euclideanSpace_fin j = 0 ∨
      Module.End.HasEigenvalue
        (M.blockKernelOp : Module.End ℝ (Lp ℝ 2 M.latentClusterMeasure))
        ((Matrix.isSymmetric_toEuclideanLin_iff.mpr
          (finiteRankKernelMat_isHermitian Q (fun i ↦ D.eigPair (f i)))).eigenvalues
            finrank_euclideanSpace_fin j) := by
  obtain ⟨eTot, heTot⟩ :=
    exists_antitone_eigen_equiv_of_orthonormal_cols hQ (fun i ↦ D.eigPair (f i))
  rw [heTot, Function.comp_apply]
  cases eTot j with
  | inl i => exact Or.inr (D.hasEigenvalue_blockKernelOp_eigPair (f i))
  | inr _ => exact Or.inl rfl

private lemma mem_B_iff_finiteRank_of_norm_lt {r n : ℕ}
    (f : Fin r ↪ Fin k × M.kernelEigenIdx) {B : Set ℝ} {Δ : ℝ}
    (hgap : ∀ lam : ℝ, (lam = 0 ∨
        Module.End.HasEigenvalue
          (M.blockKernelOp : Module.End ℝ (Lp ℝ 2 M.latentClusterMeasure)) lam) →
      (lam ∈ B → Metric.ball lam (2 * Δ) ⊆ B) ∧
      (lam ∉ B → Disjoint (Metric.ball lam (2 * Δ)) B))
    {Q : Matrix (Fin n) (Fin r) ℝ} (hQ : Qᵀ * Q = 1)
    {A_sc : Matrix (Fin n) (Fin n) ℝ} (hA_sc : A_sc.IsSymm)
    (h_op : ‖A_sc - finiteRankKernelMat Q (fun i ↦ D.eigPair (f i))‖ < Δ) (j : Fin n) :
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (Matrix.isHermitian_iff_isSymm.mpr hA_sc)).eigenvalues
        finrank_euclideanSpace_fin j ∈ B ↔
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (finiteRankKernelMat_isHermitian Q (fun i ↦ D.eigPair (f i)))).eigenvalues
        finrank_euclideanSpace_fin j ∈ B := by
  let hA_H := Matrix.isHermitian_iff_isSymm.mpr hA_sc
  let hK_H := finiteRankKernelMat_isHermitian Q (fun i ↦ D.eigPair (f i))
  have hweyl := abs_eigenvalues_fin_sub_le_norm hA_H hK_H j
  have hball : (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA_H).eigenvalues
        finrank_euclideanSpace_fin j ∈
      Metric.ball ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hK_H).eigenvalues
        finrank_euclideanSpace_fin j) (2 * Δ) := by
    rw [Metric.mem_ball, Real.dist_eq]
    have hΔ : 0 < Δ := lt_of_le_of_lt (norm_nonneg _) h_op
    linarith [hweyl.trans_lt h_op]
  obtain ⟨h_in, h_out⟩ := hgap _ (D.hasEigenvalue_or_zero_of_finiteRank f hQ j)
  exact ⟨fun hA_mem ↦ by
    by_contra hK_not; exact Set.disjoint_left.mp (h_out hK_not) hball hA_mem,
    fun hK_mem ↦ h_in hK_mem hball⟩

private lemma card_filter_eigPair_comp_eq {r : ℕ}
    (f : Fin r ↪ Fin k × M.kernelEigenIdx) {B : Set ℝ} (hB : MeasurableSet B)
    (h0 : (0 : ℝ) ∉ closure B)
    (hf_range : ∀ p : Fin k × M.kernelEigenIdx, D.eigPair p ∈ B → p ∈ Set.range f)
    [DecidablePred (· ∈ B)] :
    (Finset.univ.filter fun j : Fin r ↦ D.eigPair (f j) ∈ B).card = M.spectralCount B := by
  classical
  rw [← D.card_filter_eigPair_eq_spectralCount hB h0]
  refine Finset.card_bij (fun j _ ↦ f j) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ f.injective h)
    (fun p hp ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact (D.finite_eigPair_mem h0).mem_toFinset.mpr hj
  · have hpB : D.eigPair p ∈ B := (D.finite_eigPair_mem h0).mem_toFinset.mp hp
    rcases hf_range p hpB with ⟨j, hj⟩
    exact ⟨j, by simpa [hj] using hpB, hj⟩

lemma deterministic_eigCountIn_eq {r n : ℕ}
    (f : Fin r ↪ Fin k × M.kernelEigenIdx) {B : Set ℝ} (hB : MeasurableSet B)
    (h0 : (0 : ℝ) ∉ closure B)
    (hf_range : ∀ p : Fin k × M.kernelEigenIdx, D.eigPair p ∈ B → p ∈ Set.range f)
    {Δ : ℝ} (hgap : ∀ lam : ℝ, (lam = 0 ∨
        Module.End.HasEigenvalue
          (M.blockKernelOp : Module.End ℝ (Lp ℝ 2 M.latentClusterMeasure)) lam) →
      (lam ∈ B → Metric.ball lam (2 * Δ) ⊆ B) ∧
      (lam ∉ B → Disjoint (Metric.ball lam (2 * Δ)) B))
    (z : Fin n → M.X × Fin k) {A_sc : Matrix (Fin n) (Fin n) ℝ} (hA_sc : A_sc.IsSymm)
    (hgram : ‖gramMatrix (D.evalMat f n z) - 1‖ ≤ 1 / 2)
    (h_op : ‖A_sc - finiteRankKernelMat (symmOrthogonalize (D.evalMat f n z))
      (fun i ↦ D.eigPair (f i))‖ < Δ) :
    eigCountIn A_sc B = M.spectralCount B := by
  classical
  let Q := symmOrthogonalize (D.evalMat f n z)
  let lam : Fin r → ℝ := fun i ↦ D.eigPair (f i)
  have hQ : Qᵀ * Q = 1 := transpose_symmOrthogonalize_mul_symmOrthogonalize hgram
  have h0B : (0 : ℝ) ∉ B := fun h ↦ h0 (subset_closure h)
  rw [eigCountIn_of_isSymm hA_sc]
  have hcard_eq : (Finset.univ.filter fun j : Fin n ↦
        (Matrix.isHermitian_iff_isSymm.mpr hA_sc).eigenvalues j ∈ B).card =
      (Finset.univ.filter fun j : Fin n ↦
        (finiteRankKernelMat_isHermitian Q lam).eigenvalues j ∈ B).card := by
    refine Finset.card_bij (fun j _ ↦ j) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ h)
      (fun j hj ↦ ⟨j, ?_, rfl⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rw [eigenvalues_eq_eigenvalues_fin_equiv _ j] at hj ⊢
      exact (D.mem_B_iff_finiteRank_of_norm_lt f hgap hQ hA_sc h_op _).mp hj
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rw [eigenvalues_eq_eigenvalues_fin_equiv _ j] at hj ⊢
      exact (D.mem_B_iff_finiteRank_of_norm_lt f hgap hQ hA_sc h_op _).mpr hj
  rw [hcard_eq, card_eigenvalues_mem_of_orthonormal_cols hQ lam h0B]
  exact D.card_filter_eigPair_comp_eq f hB h0 hf_range

lemma deterministic_procrustes_le {r n : ℕ} (hn : 1 ≤ n)
    (f : Fin r ↪ Fin k × M.kernelEigenIdx) {B : Set ℝ} (hB : MeasurableSet B)
    (h0 : (0 : ℝ) ∉ closure B)
    (hf_range : ∀ p : Fin k × M.kernelEigenIdx, D.eigPair p ∈ B → p ∈ Set.range f)
    {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ lam : ℝ, (lam = 0 ∨
        Module.End.HasEigenvalue
          (M.blockKernelOp : Module.End ℝ (Lp ℝ 2 M.latentClusterMeasure)) lam) →
      (lam ∈ B → Metric.ball lam (2 * Δ) ⊆ B) ∧
      (lam ∉ B → Disjoint (Metric.ball lam (2 * Δ)) B))
    (z : Fin n → M.X × Fin k) {A_sc : Matrix (Fin n) (Fin n) ℝ} (hA_sc : A_sc.IsSymm)
    (hgram : ‖gramMatrix (D.evalMat f n z) - 1‖ ≤ 1 / 2)
    (h_op : ‖A_sc - finiteRankKernelMat (symmOrthogonalize (D.evalMat f n z))
      (fun i ↦ D.eigPair (f i))‖ < Δ)
    {e_sample : Fin (M.spectralCount B) ↪ Fin n}
    {u_sample : Fin (M.spectralCount B) → EuclideanSpace ℝ (Fin n)}
    (he_range : Set.range e_sample =
      {j : Fin n | (Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (Matrix.isHermitian_iff_isSymm.mpr hA_sc)).eigenvalues
          finrank_euclideanSpace_fin j ∈ B})
    (hu_frame : LinearMap.IsSymmetric.IsOrderedEigenframe
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hA_sc))
      finrank_euclideanSpace_fin e_sample u_sample) :
    procrustesDist (matOfCols u_sample) (D.sampleEigenMat hB h0 n z) ≤
      (Real.sqrt 2 * Real.sqrt (M.spectralCount B : ℝ) / Δ) *
        ‖A_sc - finiteRankKernelMat (symmOrthogonalize (D.evalMat f n z))
          (fun i ↦ D.eigPair (f i))‖ +
      frobeniusNorm (symmOrthogonalize (D.evalMat f n z) - D.evalMat f n z) +
      frobeniusNorm (D.evalGramMat f n z - 1) := by
  classical
  let m := M.spectralCount B
  let U := D.evalMat f n z
  let Q := symmOrthogonalize U
  let lam : Fin r → ℝ := fun i ↦ D.eigPair (f i)
  let K := finiteRankKernelMat Q lam
  have hQ : Qᵀ * Q = 1 := transpose_symmOrthogonalize_mul_symmOrthogonalize hgram
  have h0B : (0 : ℝ) ∉ B := fun h ↦ h0 (subset_closure h)
  have hpre : ∀ i : Fin m, ∃ j : Fin r, f j = (D.eigPairIdx hB h0 i).1 :=
    fun i ↦ hf_range _ (D.eigPairIdx_mem hB h0 i)
  choose idx_fn hidx_fn using hpre
  have hidx_inj : Function.Injective idx_fn := fun i₁ i₂ h ↦
    (D.eigPairIdx hB h0).injective (Subtype.ext (by rw [← hidx_fn i₁, ← hidx_fn i₂, h]))
  have hidx_mem : ∀ i : Fin m, lam (idx_fn i) ∈ B := fun i ↦ by
    change D.eigPair (f (idx_fn i)) ∈ B; rw [hidx_fn i]; exact D.eigPairIdx_mem hB h0 i
  have hidx_surj : ∀ j : {j : Fin r // lam j ∈ B}, ∃ i : Fin m, idx_fn i = j.1 := by
    rintro ⟨j, hj⟩
    let i := (D.eigPairIdx hB h0).symm ⟨f j, hj⟩
    refine ⟨i, f.injective ?_⟩
    rw [hidx_fn i]; simp [i]
  let idx : Fin m ≃ {j : Fin r // lam j ∈ B} :=
    Equiv.ofBijective (fun i ↦ ⟨idx_fn i, hidx_mem i⟩)
      ⟨fun i₁ i₂ h ↦ hidx_inj (congrArg Subtype.val h),
        fun j ↦ let ⟨i, hi⟩ := hidx_surj j; ⟨i, Subtype.ext hi⟩⟩
  obtain ⟨e_pop, he_pop_range, hpop_frame⟩ :=
    exists_isOrderedEigenframe_of_orthonormal_cols hQ lam h0B idx
  let hA_H := Matrix.isHermitian_iff_isSymm.mpr hA_sc
  let hK_H := finiteRankKernelMat_isHermitian Q lam
  let hA_symm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA_H
  let hK_symm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hK_H
  have hrange_eq : Set.range e_sample = Set.range e_pop := by
    rw [he_range, he_pop_range]; ext j; simp only [Set.mem_ofPred_eq]
    exact D.mem_B_iff_finiteRank_of_norm_lt f hgap hQ hA_sc h_op j
  let φ : Fin m ≃ Fin m :=
    (Equiv.ofInjective (e_pop : Fin m → Fin n) e_pop.injective).trans
      ((Set.equivOfEq hrange_eq.symm).trans
        (Equiv.ofInjective (e_sample : Fin m → Fin n) e_sample.injective).symm)
  have hφ : ∀ i : Fin m, e_sample (φ i) = e_pop i := fun i ↦ by
    simp only [φ, Equiv.trans_apply, Equiv.apply_ofInjective_symm,
      Set.equivOfEq_apply, Equiv.ofInjective_apply]
  have hu_reidx : LinearMap.IsSymmetric.IsOrderedEigenframe hA_symm
      finrank_euclideanSpace_fin e_pop (u_sample ∘ φ) :=
    hu_frame.reindex φ.toEmbedding hφ
  have hgap_K : ∀ (i : Fin m) (j : Fin n), j ∉ Set.range e_pop →
      2 * Δ ≤ |hK_symm.eigenvalues finrank_euclideanSpace_fin (e_pop i) -
        hK_symm.eigenvalues finrank_euclideanSpace_fin j| := by
    intro i j hj
    have hiB : hK_symm.eigenvalues finrank_euclideanSpace_fin (e_pop i) ∈ B := by
      have : e_pop i ∈ Set.range e_pop := ⟨i, rfl⟩
      rwa [he_pop_range] at this
    have hjB : hK_symm.eigenvalues finrank_euclideanSpace_fin j ∉ B := by
      rwa [he_pop_range] at hj
    have hball := (hgap _ (D.hasEigenvalue_or_zero_of_finiteRank f hQ (e_pop i))).1 hiB
    by_contra hlt
    exact hjB (hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm]; exact not_le.mp hlt))
  obtain ⟨w, hw_orth, hw_span, hw_bound⟩ :=
    LinearMap.IsSymmetric.exists_orthonormal_span_eq_sqrt_sum_norm_sub_sq_le_of_orderedEigenframe
      hpop_frame hu_reidx (by positivity : 0 < 2 * Δ) hgap_K
  have hw_span' : Submodule.span ℝ (Set.range w) = Submodule.span ℝ (Set.range u_sample) := by
    rwa [EquivLike.range_comp] at hw_span
  have hu_orth : Orthonormal ℝ u_sample :=
    (LinearMap.IsSymmetric.isOrderedEigenframe_iff.mp hu_frame).orthonormal
  obtain ⟨O, hO_mem, hO_mul⟩ := exists_orthogonal_mul_eq_of_span_eq hu_orth hw_orth hw_span'
  let u_pop : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦ colVec Q (idx i).1
  let Q_B : Matrix (Fin n) (Fin m) ℝ := matOfCols u_pop
  let U_B : Matrix (Fin n) (Fin m) ℝ := matOfCols fun i ↦ colVec U (idx i).1
  let Ψ_B := D.sampleEigenMat hB h0 n z
  have hop_eq : ‖(A_sc.toEuclideanLin - K.toEuclideanLin).toContinuousLinearMap‖ =
      ‖A_sc - K‖ := by rw [Matrix.l2_opNorm_def]; simp [map_sub]
  have h1 : frobeniusNorm (matOfCols w - Q_B) ≤
      (Real.sqrt 2 * Real.sqrt (m : ℝ) / Δ) * ‖A_sc - K‖ := by
    rw [frobeniusNorm_matOfCols_sub]
    refine hw_bound.trans ?_
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) (by positivity)).trans_eq ?_
    rw [Fintype.card_fin, hop_eq]; ring
  let idxEmb : Fin m ↪ Fin r :=
    ⟨fun i ↦ (idx i).1, fun i₁ i₂ h ↦ idx.injective (Subtype.ext h)⟩
  have h2 : frobeniusNorm (Q_B - U_B) ≤ frobeniusNorm (Q - U) := by
    have hsub : Q_B - U_B = (Q - U).submatrix id idxEmb := by
      ext v i
      simp only [Matrix.sub_apply, Q_B, U_B, u_pop, matOfCols_apply, colVec_apply,
        Matrix.submatrix_apply, id_eq, idxEmb]
      rfl
    rw [hsub]
    exact frobeniusNorm_submatrix_col_le (Q - U) idxEmb
  have h3 : frobeniusNorm (U_B - Ψ_B) ≤ frobeniusNorm (D.evalGramMat f n z - 1) := by
    rw [frobeniusNorm_def, frobeniusNorm_def]
    refine Real.sqrt_le_sqrt ?_
    dsimp only [Ψ_B]
    rw [D.sampleEigenMat_def hB h0 n z, frobeniusNormSq_matOfCols_sub]
    have hcol_norm : ∀ i : Fin m,
        ‖colVec U (idx i).1 - D.sampleEigenCol (D.eigPairIdx hB h0 i).1 n z‖ ^ 2 ≤
          (D.evalGramMat f n z (idx i).1 (idx i).1 - 1) ^ 2 := fun i ↦ by
      have heq : D.sampleEigenCol (D.eigPairIdx hB h0 i).1 n z =
          unitNormCol (colVec U (idx i).1) := by
        rw [← hidx_fn i]
        exact D.sampleEigenCol_eq_unitNormCol_evalMat hn f (idx i).1 z
      have hsq : ‖colVec U (idx i).1‖ ^ 2 = D.evalGramMat f n z (idx i).1 (idx i).1 := by
        rw [EuclideanSpace.norm_sq_eq, evalGramMat_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        dsimp only [U]
        rw [Real.norm_eq_abs, sq_abs, colVec_apply, evalMat_apply, mul_pow,
          Real.sq_sqrt (inv_nonneg.mpr (Nat.cast_nonneg n)), sq]
      rw [heq]
      have hle := (norm_sub_unitNormCol_le (colVec U (idx i).1)).trans_eq (by rw [hsq])
      exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (sq_abs _)
    calc ∑ i : Fin m, ‖colVec U (idx i).1 -
            D.sampleEigenCol (D.eigPairIdx hB h0 i).1 n z‖ ^ 2
        ≤ ∑ i : Fin m, (D.evalGramMat f n z (idx i).1 (idx i).1 - 1) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hcol_norm i
      _ = ∑ j ∈ Finset.univ.map idxEmb, (D.evalGramMat f n z j j - 1) ^ 2 := by
          rw [Finset.sum_map]; rfl
      _ ≤ ∑ j : Fin r, (D.evalGramMat f n z j j - 1) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
      _ ≤ frobeniusNormSq (D.evalGramMat f n z - 1) := by
          rw [frobeniusNormSq_apply]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          simpa using Finset.single_le_sum (f := fun l : Fin r ↦
              (D.evalGramMat f n z j l - (1 : Matrix (Fin r) (Fin r) ℝ) j l) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have htri : frobeniusNorm (matOfCols u_sample * O - Ψ_B) ≤
      frobeniusNorm (matOfCols w - Q_B) + frobeniusNorm (Q_B - U_B) +
        frobeniusNorm (U_B - Ψ_B) := by
    rw [show matOfCols u_sample * O - Ψ_B =
      ((matOfCols w - Q_B) + (Q_B - U_B)) + (U_B - Ψ_B) by rw [hO_mul]; abel]
    calc frobeniusNorm (((matOfCols w - Q_B) + (Q_B - U_B)) + (U_B - Ψ_B))
        ≤ frobeniusNorm ((matOfCols w - Q_B) + (Q_B - U_B)) + frobeniusNorm (U_B - Ψ_B) :=
          frobeniusNorm_add_le _ _
      _ ≤ (frobeniusNorm (matOfCols w - Q_B) + frobeniusNorm (Q_B - U_B)) +
            frobeniusNorm (U_B - Ψ_B) := by gcongr; exact frobeniusNorm_add_le _ _
  exact (procrustesDist_le hO_mem).trans (htri.trans (add_le_add (add_le_add h1 h2) h3))

end Deterministic

/-! ### 2. Asymptotic Eigenvalue Matching and Procrustes Alignment -/

section Asymptotic

private lemma aas_of_goodEvent {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} (hP : ∀ n, IsProbabilityMeasure (P n)) (E : ∀ n, Set (Ω n))
    (h_ex : ∀ η : ℝ, 0 < η → ∃ G : ∀ n, Set (Ω n),
      (∀ᶠ n in atTop, 1 - η ≤ (P n).real (G n)) ∧ (∀ᶠ n in atTop, G n ⊆ E n)) :
    Aas P E := by
  rw [aas_iff, Metric.tendsto_atTop]
  intro η hη
  obtain ⟨G, hG_prob, hG_sub⟩ := h_ex (η / 2) (half_pos hη)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hG_prob.and hG_sub)
  refine ⟨N, fun n hn ↦ ?_⟩
  have := hP n
  have hle1 : (P n).real (E n) ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hge : 1 - η / 2 ≤ (P n).real (E n) :=
    (hN n hn).1.trans (measureReal_mono (hN n hn).2)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma tendstoInProb_of_goodEvent {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} (hP : ∀ n, IsProbabilityMeasure (P n))
    (f : ∀ n, Ω n → ℝ) (c : ℝ)
    (h_ex : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ G : ∀ n, Set (Ω n),
      (∀ n, MeasurableSet (G n)) ∧ (∀ᶠ n in atTop, 1 - η ≤ (P n).real (G n)) ∧
      (∀ᶠ n in atTop, ∀ ω ∈ G n, |f n ω - c| < ε)) :
    TendstoInProb P f c := by
  rw [tendstoInProb_iff]
  intro ε hε
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨G, hG_meas, hG_prob, hG_ev⟩ := h_ex ε (η / 2) hε (half_pos hη)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hG_prob.and hG_ev)
  refine ⟨N, fun n hn ↦ ?_⟩
  have := hP n
  obtain ⟨hprob, hωG⟩ := hN n hn
  have hsub : {ω : Ω n | ε ≤ |f n ω - c|} ⊆ (G n)ᶜ := fun ω hω hmem ↦
    not_lt_of_ge hω (hωG ω hmem)
  have hcompl : (P n).real (G n)ᶜ = 1 - (P n).real (G n) :=
    probReal_compl_eq_one_sub (hG_meas n)
  have hle : (P n).real {ω : Ω n | ε ≤ |f n ω - c|} ≤ η / 2 := by
    have hm := measureReal_mono hsub (measure_ne_top (P n) _)
    rw [hcompl] at hm
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith

variable {d k : ℕ} {M : MultiClusterModel d k} (D : BlockEigenData M)

private lemma exists_goodEvent_procrustes {B : Set ℝ} (hB : MeasurableSet B)
    (h0 : (0 : ℝ) ∉ closure B) (hfront : M.spectralMeasure (frontier B) = 0) {ρ : ℕ → ℝ}
    {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} (h_sparsity : IsSuperLogSparsity ρ)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (S : BlockLatentSpaceSample M ρ hρ Ω) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ G : ∀ n : ℕ, Set (Ω n),
      (∀ n : ℕ, MeasurableSet (G n)) ∧
      (∀ᶠ n : ℕ in atTop, 1 - η ≤ (S.prob n).real (G n)) ∧
      (∀ᶠ n : ℕ in atTop, ∀ ω ∈ G n,
        ∃ hA : (S.A n ω).IsSymm,
          eigCountIn (((n : ℝ) * ρ n)⁻¹ • S.A n ω) B = M.spectralCount B ∧
          eigCountIn (S.A n ω) (scaleSet ((n : ℝ) * ρ n) B) = M.spectralCount B ∧
          ∀ V_hat : Fin n → EuclideanSpace ℝ (Fin (M.spectralCount B)),
            IsSpectralEmbedding (S.A n ω) hA (scaleSet ((n : ℝ) * ρ n) B)
              (M.spectralCount B) V_hat →
            procrustesDist (hatPsiMat V_hat) (D.sampleEigenMat hB h0 n (S.Z n ω)) < ε) := by
  obtain ⟨Δ, hΔ, _, hgap⟩ := M.exists_spectral_gap h0 hfront
  let C_op : ℝ := Real.sqrt 2 * Real.sqrt (M.spectralCount B : ℝ) / Δ + 1
  have hC_op : 0 < C_op := by positivity
  let δ_op : ℝ := min Δ (ε / (3 * C_op))
  let δ_col : ℝ := ε / 3
  obtain ⟨r, f, G, hf_range, _, hG_meas, hG_prob, hgood_ev⟩ :=
    D.eventually_prob_spectral_approx h_sparsity S h0 (by positivity : 0 < δ_op)
      (by positivity : 0 < δ_col) hη
  refine ⟨G, hG_meas, hG_prob, ?_⟩
  filter_upwards [hgood_ev] with n ⟨hn1, hρn, _, hωG⟩
  intro ω hω
  obtain ⟨hAs, hfrob_half, hfrob_col, horth_col, hop⟩ := hωG ω hω
  have hnr_pos : 0 < (n : ℝ) * ρ n := mul_pos (by exact_mod_cast hn1) hρn
  have hsc_symm : (((n : ℝ) * ρ n)⁻¹ • S.A n ω).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp
      ((Matrix.isHermitian_iff_isSymm.mpr hAs).smul (IsSelfAdjoint.all ((n : ℝ) * ρ n)⁻¹))
  have hgram : ‖gramMatrix (D.evalMat f n (S.Z n ω)) - 1‖ ≤ 1 / 2 := by
    rw [← evalGramMat_def]
    exact (l2_opNorm_le_frobeniusNorm _).trans hfrob_half
  have hop_Δ : ‖((n : ℝ) * ρ n)⁻¹ • S.A n ω -
      finiteRankKernelMat (symmOrthogonalize (D.evalMat f n (S.Z n ω)))
        (fun i ↦ D.eigPair (f i))‖ < Δ :=
    lt_of_lt_of_le hop (min_le_left _ _)
  have hcnt := D.deterministic_eigCountIn_eq f hB h0 hf_range hgap (S.Z n ω) hsc_symm hgram hop_Δ
  refine ⟨hAs, hcnt, (eigCountIn_smul_inv_eq_scaleSet hAs hnr_pos B).symm.trans hcnt,
    fun V_hat hV ↦ ?_⟩
  obtain ⟨_, _, hmat, hrange, hframe⟩ := isSpectralEmbedding_to_orderedEigenframe hnr_pos hV
  have hdist := D.deterministic_procrustes_le hn1 f hB h0 hf_range hΔ hgap (S.Z n ω)
    hsc_symm hgram hop_Δ hrange hframe
  have hterm1 : (Real.sqrt 2 * Real.sqrt (M.spectralCount B : ℝ) / Δ) *
      ‖((n : ℝ) * ρ n)⁻¹ • S.A n ω -
        finiteRankKernelMat (symmOrthogonalize (D.evalMat f n (S.Z n ω)))
          (fun i ↦ D.eigPair (f i))‖ < ε / 3 := by
    have h1 : Real.sqrt 2 * Real.sqrt (M.spectralCount B : ℝ) / Δ ≤ C_op := by simp [C_op]
    have h2 : ‖((n : ℝ) * ρ n)⁻¹ • S.A n ω -
          finiteRankKernelMat (symmOrthogonalize (D.evalMat f n (S.Z n ω)))
            (fun i ↦ D.eigPair (f i))‖ < ε / (3 * C_op) :=
      lt_of_lt_of_le hop (min_le_right _ _)
    calc _ ≤ C_op * ‖((n : ℝ) * ρ n)⁻¹ • S.A n ω -
            finiteRankKernelMat (symmOrthogonalize (D.evalMat f n (S.Z n ω)))
              (fun i ↦ D.eigPair (f i))‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ < C_op * (ε / (3 * C_op)) := mul_lt_mul_of_pos_left h2 hC_op
      _ = ε / 3 := by field_simp [hC_op.ne']
  rw [hmat]
  have hcol1 : frobeniusNorm (D.evalGramMat f n (S.Z n ω) - 1) < ε / 3 := hfrob_col
  have hcol2 : frobeniusNorm (symmOrthogonalize (D.evalMat f n (S.Z n ω)) -
      D.evalMat f n (S.Z n ω)) < ε / 3 := horth_col
  linarith

lemma eigenvectorsMatch_aas {B : Set ℝ} (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    (hfront : M.spectralMeasure (frontier B) = 0) {ρ : ℕ → ℝ}
    {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} (h_sparsity : IsSuperLogSparsity ρ)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (S : BlockLatentSpaceSample M ρ hρ Ω) {ε : ℝ} (hε : 0 < ε) :
    Aas S.prob fun n ↦ {ω : Ω n | ∃ hA : (S.A n ω).IsSymm,
      eigCountIn (S.A n ω) (scaleSet ((n : ℝ) * ρ n) B) = M.spectralCount B ∧
      ∀ V_hat : Fin n → EuclideanSpace ℝ (Fin (M.spectralCount B)),
        IsSpectralEmbedding (S.A n ω) hA (scaleSet ((n : ℝ) * ρ n) B)
          (M.spectralCount B) V_hat →
          ∃ O ∈ Matrix.orthogonalGroup (Fin (M.spectralCount B)) ℝ,
            frobeniusNorm (hatPsiMat V_hat * O - D.sampleEigenMat hB h0 n (S.Z n ω)) < ε} := by
  refine aas_of_goodEvent S.instProb _ fun η hη ↦ ?_
  obtain ⟨G, _, hG_prob, hG_ev⟩ :=
    D.exists_goodEvent_procrustes hB h0 hfront h_sparsity S hε hη
  refine ⟨G, hG_prob, ?_⟩
  filter_upwards [hG_ev] with n hωG ω hω
  rcases hωG ω hω with ⟨hA, _, hc, hV⟩
  exact ⟨hA, hc, fun V_hat hVH ↦ procrustesDist_lt_iff.mp (hV V_hat hVH)⟩

lemma eigenvectorsMatch_tendstoInProb {B : Set ℝ} (hB : MeasurableSet B)
    (h0 : (0 : ℝ) ∉ closure B) (hfront : M.spectralMeasure (frontier B) = 0) {ρ : ℕ → ℝ}
    {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} (h_sparsity : IsSuperLogSparsity ρ)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (S : BlockLatentSpaceSample M ρ hρ Ω)
    (V_hat : ∀ n, Ω n → Fin n → EuclideanSpace ℝ (Fin (M.spectralCount B)))
    (hV_hat : ∀ n ω (hA : (S.A n ω).IsSymm),
      eigCountIn (S.A n ω) (scaleSet ((n : ℝ) * ρ n) B) = M.spectralCount B →
        IsSpectralEmbedding (S.A n ω) hA (scaleSet ((n : ℝ) * ρ n) B)
          (M.spectralCount B) (V_hat n ω)) :
    TendstoInProb S.prob
      (fun n ω ↦ procrustesDist (hatPsiMat (V_hat n ω)) (D.sampleEigenMat hB h0 n (S.Z n ω)))
      0 := by
  refine tendstoInProb_of_goodEvent S.instProb _ 0 fun ε η hε hη ↦ ?_
  obtain ⟨G, hG_meas, hG_prob, hG_ev⟩ :=
    D.exists_goodEvent_procrustes hB h0 hfront h_sparsity S hε hη
  refine ⟨G, hG_meas, hG_prob, ?_⟩
  filter_upwards [hG_ev] with n hωG ω hω
  rcases hωG ω hω with ⟨hA, _, hc, hV⟩
  rw [sub_zero, abs_of_nonneg (procrustesDist_nonneg _ _)]
  exact hV (V_hat n ω) (hV_hat n ω hA hc)

end Asymptotic

end BlockEigenData

/-! ### 3. Main Spectral Convergence Propositions -/

section MainPropositions

/-- Multi-cluster eigenvalue count convergence (`main.tex`, Proposition `prop: EigenvaluesMatch2`):
under `ρ_n = ω(ln(n)/n)`, `# {j : λ̂_j ∈ B} → ν̃(B)` in probability. -/
theorem prop_eigenvaluesMatch2 {d k : ℕ} (M : MultiClusterModel d k) {B : Set ℝ}
    (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    (hfront : M.spectralMeasure (frontier B) = 0) {ρ : ℕ → ℝ}
    {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} (h_sparsity : IsSuperLogSparsity ρ)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (S : BlockLatentSpaceSample M ρ hρ Ω) :
    TendstoInProb S.prob
      (fun n ω ↦ (eigCountIn (((n : ℝ) * ρ n)⁻¹ • S.A n ω) B : ℝ))
      (M.spectralMeasure B).toReal := by
  rw [M.spectralMeasure_toReal_eq_spectralCount hB h0]
  refine BlockEigenData.tendstoInProb_of_goodEvent S.instProb _ _ fun ε η hε hη ↦ ?_
  obtain ⟨G, hG_meas, hG_prob, hG_ev⟩ :=
    M.blockEigenData.exists_goodEvent_procrustes hB h0 hfront h_sparsity S one_pos hη
  refine ⟨G, hG_meas, hG_prob, ?_⟩
  filter_upwards [hG_ev] with n hωG ω hω
  rcases hωG ω hω with ⟨_, hcnt, _⟩
  simpa only [hcnt, sub_self, abs_zero] using hε

/-- Asymptotically almost sure integer eigenvalue count matching for `MultiClusterModel`. -/
theorem prop_eigenvaluesMatch2_aas {d k : ℕ} (M : MultiClusterModel d k) {B : Set ℝ}
    (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    (hfront : M.spectralMeasure (frontier B) = 0) {ρ : ℕ → ℝ}
    {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} (h_sparsity : IsSuperLogSparsity ρ)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (S : BlockLatentSpaceSample M ρ hρ Ω) :
    Aas S.prob fun n ↦ {ω : Ω n | (S.A n ω).IsSymm ∧
      eigCountIn (((n : ℝ) * ρ n)⁻¹ • S.A n ω) B = M.spectralCount B ∧
      eigCountIn (S.A n ω) (scaleSet ((n : ℝ) * ρ n) B) = M.spectralCount B} := by
  refine BlockEigenData.aas_of_goodEvent S.instProb _ fun η hη ↦ ?_
  obtain ⟨G, _, hG_prob, hG_ev⟩ :=
    M.blockEigenData.exists_goodEvent_procrustes hB h0 hfront h_sparsity S one_pos hη
  refine ⟨G, hG_prob, ?_⟩
  filter_upwards [hG_ev] with n hωG ω hω
  rcases hωG ω hω with ⟨hA, h1, h2, _⟩
  exact ⟨hA, h1, h2⟩

/-- Two-cluster eigenvalue count convergence (`main.tex`, Proposition `prop: EigenvaluesMatch`):
under `ρ_n = ω(ln(n)/n)`, `# {j : λ̂_j ∈ B} → ν(B)` in probability, where
`ν = ∑_i (δ_{(a+b)/2 · κ_i} + δ_{(a-b)/2 · κ_i})` (`TwoClusterModel.spectralMeasure_eq`). -/
theorem prop_eigenvaluesMatch {d : ℕ} (M : TwoClusterModel d) {B : Set ℝ}
    (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    (hfront : M.toMultiCluster.spectralMeasure (frontier B) = 0) {ρ : ℕ → ℝ}
    {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} (h_sparsity : IsSuperLogSparsity ρ)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (S : BlockLatentSpaceSample M.toMultiCluster ρ hρ Ω) :
    TendstoInProb S.prob
      (fun n ω ↦ (eigCountIn (((n : ℝ) * ρ n)⁻¹ • S.A n ω) B : ℝ))
      (M.toMultiCluster.spectralMeasure B).toReal :=
  prop_eigenvaluesMatch2 M.toMultiCluster hB h0 hfront h_sparsity S

/-- Asymptotically almost sure integer eigenvalue count matching for `TwoClusterModel`. -/
theorem prop_eigenvaluesMatch_aas {d : ℕ} (M : TwoClusterModel d) {B : Set ℝ}
    (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    (hfront : M.toMultiCluster.spectralMeasure (frontier B) = 0) {ρ : ℕ → ℝ}
    {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} (h_sparsity : IsSuperLogSparsity ρ)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (S : BlockLatentSpaceSample M.toMultiCluster ρ hρ Ω) :
    Aas S.prob fun n ↦ {ω : Ω n | (S.A n ω).IsSymm ∧
      eigCountIn (((n : ℝ) * ρ n)⁻¹ • S.A n ω) B = M.toMultiCluster.spectralCount B ∧
      eigCountIn (S.A n ω) (scaleSet ((n : ℝ) * ρ n) B) = M.toMultiCluster.spectralCount B} :=
  prop_eigenvaluesMatch2_aas M.toMultiCluster hB h0 hfront h_sparsity S

/-- Multi-cluster eigenvector Procrustes alignment (`main.tex`,
Proposition `prop: EigenvectorsMatch2`, eq. `eq:Procruste2`): `a.a.s.` `Ψ̂_B` is `n × ν̃(B)`, and
for every `ε > 0`, `a.a.s.` every spectral embedding `V_hat` aligns to `M.sampleEigenMat` (`Ψ̃_B`)
within `ε` in Frobenius norm after an orthogonal matrix `O ∈ O(ν̃(B))`. -/
theorem prop_eigenvectorsMatch2 {d k : ℕ} (M : MultiClusterModel d k) {B : Set ℝ}
    (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    (hfront : M.spectralMeasure (frontier B) = 0) {ρ : ℕ → ℝ}
    {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} (h_sparsity : IsSuperLogSparsity ρ)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (S : BlockLatentSpaceSample M ρ hρ Ω) :
    (Aas S.prob fun n ↦ {ω : Ω n | (S.A n ω).IsSymm ∧
      eigCountIn (S.A n ω) (scaleSet ((n : ℝ) * ρ n) B) = M.spectralCount B}) ∧
    (∀ ε : ℝ, 0 < ε → Aas S.prob fun n ↦ {ω : Ω n | ∃ hA : (S.A n ω).IsSymm,
      ∀ V_hat : Fin n → EuclideanSpace ℝ (Fin (M.spectralCount B)),
        IsSpectralEmbedding (S.A n ω) hA (scaleSet ((n : ℝ) * ρ n) B)
          (M.spectralCount B) V_hat →
          ∃ O ∈ Matrix.orthogonalGroup (Fin (M.spectralCount B)) ℝ,
            frobeniusNorm (hatPsiMat V_hat * O - M.sampleEigenMat hB h0 n (S.Z n ω)) < ε}) := by
  have := S.instProb
  refine ⟨Aas.mono (prop_eigenvaluesMatch2_aas M hB h0 hfront h_sparsity S)
    (Filter.Eventually.of_forall fun _ _ ⟨hA, _, hc⟩ ↦ ⟨hA, hc⟩), fun ε hε ↦ ?_⟩
  simp_rw [MultiClusterModel.sampleEigenMat_def]
  exact Aas.mono (M.blockEigenData.eigenvectorsMatch_aas hB h0 hfront h_sparsity S hε)
    (Filter.Eventually.of_forall fun _ _ ⟨hA, _, hV⟩ ↦ ⟨hA, hV⟩)

/-- Convergence in probability of the orthogonal Procrustes distance `min_O ‖Ψ̂_B O - Ψ̃_B‖_F → 0`
for any valid choice of sample spectral embeddings `V_hat` (`eq:Procruste2`). -/
theorem prop_eigenvectorsMatch2_tendstoInProb {d k : ℕ} (M : MultiClusterModel d k) {B : Set ℝ}
    (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    (hfront : M.spectralMeasure (frontier B) = 0) {ρ : ℕ → ℝ}
    {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} (h_sparsity : IsSuperLogSparsity ρ)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (S : BlockLatentSpaceSample M ρ hρ Ω)
    (V_hat : ∀ n, Ω n → Fin n → EuclideanSpace ℝ (Fin (M.spectralCount B)))
    (hV_hat : ∀ n ω (hA : (S.A n ω).IsSymm),
      eigCountIn (S.A n ω) (scaleSet ((n : ℝ) * ρ n) B) = M.spectralCount B →
        IsSpectralEmbedding (S.A n ω) hA (scaleSet ((n : ℝ) * ρ n) B)
          (M.spectralCount B) (V_hat n ω)) :
    TendstoInProb S.prob
      (fun n ω ↦ procrustesDist (hatPsiMat (V_hat n ω)) (M.sampleEigenMat hB h0 n (S.Z n ω)))
      0 := by
  simpa only [MultiClusterModel.sampleEigenMat_def] using
    M.blockEigenData.eigenvectorsMatch_tendstoInProb hB h0 hfront h_sparsity S V_hat hV_hat

/-- Two-cluster eigenvector Procrustes alignment (`main.tex`, Proposition `prop: EigenvectorsMatch`
and eq. `eq:Procruste`): `a.a.s.` `Ψ̂_B` is `n × ν(B)`, and for every `ε > 0`, `a.a.s.` every
spectral embedding `V_hat` aligns to `M.sampleEigenMat` (`Ψ_B` with columns `ψ_i^±`) within `ε`
in Frobenius norm after an orthogonal matrix `O ∈ O(ν(B))`. -/
theorem prop_eigenvectorsMatch {d : ℕ} (M : TwoClusterModel d) {B : Set ℝ}
    (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    (hfront : M.toMultiCluster.spectralMeasure (frontier B) = 0) {ρ : ℕ → ℝ}
    {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} (h_sparsity : IsSuperLogSparsity ρ)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (S : BlockLatentSpaceSample M.toMultiCluster ρ hρ Ω) :
    (Aas S.prob fun n ↦ {ω : Ω n | (S.A n ω).IsSymm ∧
      eigCountIn (S.A n ω) (scaleSet ((n : ℝ) * ρ n) B) =
        M.toMultiCluster.spectralCount B}) ∧
    (∀ ε : ℝ, 0 < ε → Aas S.prob fun n ↦ {ω : Ω n | ∃ hA : (S.A n ω).IsSymm,
      ∀ V_hat : Fin n → EuclideanSpace ℝ (Fin (M.toMultiCluster.spectralCount B)),
        IsSpectralEmbedding (S.A n ω) hA (scaleSet ((n : ℝ) * ρ n) B)
          (M.toMultiCluster.spectralCount B) V_hat →
          ∃ O ∈ Matrix.orthogonalGroup (Fin (M.toMultiCluster.spectralCount B)) ℝ,
            frobeniusNorm (hatPsiMat V_hat * O - M.sampleEigenMat hB h0 n (S.Z n ω)) < ε}) := by
  have := S.instProb
  refine ⟨Aas.mono (prop_eigenvaluesMatch_aas M hB h0 hfront h_sparsity S)
    (Filter.Eventually.of_forall fun _ _ ⟨hA, _, hc⟩ ↦ ⟨hA, hc⟩), fun ε hε ↦ ?_⟩
  simp_rw [TwoClusterModel.sampleEigenMat_def]
  exact Aas.mono (M.blockEigenData.eigenvectorsMatch_aas hB h0 hfront h_sparsity S hε)
    (Filter.Eventually.of_forall fun _ _ ⟨hA, _, hV⟩ ↦ ⟨hA, hV⟩)

/-- Convergence in probability of the orthogonal Procrustes distance `min_O ‖Ψ̂_B O - Ψ_B‖_F → 0`
for any valid choice of sample spectral embeddings `V_hat` in `TwoClusterModel` (`eq:Procruste`). -/
theorem prop_eigenvectorsMatch_tendstoInProb {d : ℕ} (M : TwoClusterModel d) {B : Set ℝ}
    (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    (hfront : M.toMultiCluster.spectralMeasure (frontier B) = 0) {ρ : ℕ → ℝ}
    {hρ : ∀ n, ρ n ∈ Set.Icc (0 : ℝ) 1} (h_sparsity : IsSuperLogSparsity ρ)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (S : BlockLatentSpaceSample M.toMultiCluster ρ hρ Ω)
    (V_hat : ∀ n, Ω n → Fin n → EuclideanSpace ℝ (Fin (M.toMultiCluster.spectralCount B)))
    (hV_hat : ∀ n ω (hA : (S.A n ω).IsSymm),
      eigCountIn (S.A n ω) (scaleSet ((n : ℝ) * ρ n) B) = M.toMultiCluster.spectralCount B →
        IsSpectralEmbedding (S.A n ω) hA (scaleSet ((n : ℝ) * ρ n) B)
          (M.toMultiCluster.spectralCount B) (V_hat n ω)) :
    TendstoInProb S.prob
      (fun n ω ↦ procrustesDist (hatPsiMat (V_hat n ω)) (M.sampleEigenMat hB h0 n (S.Z n ω)))
      0 := by
  simpa only [TwoClusterModel.sampleEigenMat_def] using
    M.blockEigenData.eigenvectorsMatch_tendstoInProb hB h0 hfront h_sparsity S V_hat hV_hat

end MainPropositions

end Papers.arxiv_2608_11321
