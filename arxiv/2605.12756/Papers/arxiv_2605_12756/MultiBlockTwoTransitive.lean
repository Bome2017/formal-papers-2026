module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhehang Du, Hangfeng He, Weijie Su,
   "Uncovering Symmetry Transfer in Large Language Models via Layer-Peeled Optimization",
   arXiv:2605.12756 (v1), https://arxiv.org/abs/2605.12756. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12756.SharedSVD
public import Papers.arxiv_2605_12756.SimplexETF
public import Papers.arxiv_2605_12756.TwoTransitiveAlpha
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Optimal Embeddings and Structure for Multi-Block Two-Transitive Group Actions

Global minimizers `(W^*, H^*)` and Gram/logit products for constrained layer-peeled optimization
on multi-block $2$-transitive group-orbit target matrices under standard Lean axioms.

## Main declarations
- `isGeneralSimplexETF_smul_mul_transpose`, `layerPeeledObj_ge_trace_sub_entropy`,
  `layerPeeledObj_eq_trace_sub_entropy_iff`, `zeroSum_and_proj_of_svd_multiBlock_diff`,
  `exists_compatible_svd_multiBlock_diff`, `phiMulti_le_layerPeeledObj`,
  `isGlobalMinimizer_of_orth_factor_multiBlock`,
  `isGlobalMinimizer_iff_exists_orth_factor_multiBlock`,
  `products_and_kkt_of_isGlobalMinimizer_multiBlock`,
  `optimal_embeddings_multi_block_two_transitive`, `multiBlockTwoTransitive_fin3_witness`.

## Source correspondence
`main.tex` (`arXiv:2605.12756`):
`\label{thm:2_transitive_multiblock}`, `\label{eq:alpha_system_2trans}`,
`\label{eq:opt_products_2trans}`, `\label{pf:2_transitive_multiblock}`, `\label{eq:K1}`,
`\label{eq:K2}`.

## Formalization notes
Assuming `IsNonRealizable` rules out exact realization at $\sqrt{E_W E_H} = \|Z_0\|_*$ when all
$y_{b,i} > 0$, ensuring $\boldsymbol{\alpha}^* \neq \boldsymbol{y}$ and $\gamma > 0$.
-/

@[expose] public section

namespace Papers.arxiv_2605_12756

open Matrix
open scoped Matrix InnerProductSpace Matrix.Norms.Frobenius

private lemma sub_one_pos_of_two_le {m : ℕ} (hm : 2 ≤ m) : (0 : ℝ) < (m : ℝ) - 1 := by
  linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm]
private lemma sqrt_div_mul_sqrt_div_same {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Real.sqrt (a / c) * Real.sqrt (b / c) = Real.sqrt (a * b) / c := by
  rw [← Real.sqrt_mul (div_pos ha hc).le, div_mul_div_comm, ← sq,
    Real.sqrt_div (mul_pos ha hb).le, Real.sqrt_sq hc.le]
private lemma sqrt_div_mul_sqrt_div_cancel {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a / b) * Real.sqrt (b / c) = Real.sqrt (a / c) := by
  rw [← Real.sqrt_mul (div_pos ha hb).le, div_mul_div_cancel₀ hb.ne']
private lemma smul_mul_smul_eq {α β γ : Type*} [Fintype β] (a b : ℝ) (A : Matrix α β ℝ)
    (B : Matrix β γ ℝ) : (a • A) * (b • B) = (a * b) • (A * B) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
private lemma smul_mul_transpose_self {α β γ : Type*} [Fintype β] [DecidableEq β] [Fintype γ]
    (s : ℝ) (A : Matrix α β ℝ) {Q : Matrix γ β ℝ} (hQ : Qᵀ * Q = 1) :
    (s • (A * Qᵀ)) * (s • (A * Qᵀ))ᵀ = (s ^ 2) • (A * Aᵀ) := by
  rw [transpose_smul, transpose_mul, transpose_transpose, smul_mul_smul_eq, ← sq,
    Matrix.mul_assoc A Qᵀ (Q * Aᵀ), ← Matrix.mul_assoc Qᵀ Q Aᵀ, hQ, Matrix.one_mul]
private lemma orth_mul {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq β] [DecidableEq γ]
    {U : Matrix α β ℝ} {O : Matrix β γ ℝ} (hU : Uᵀ * U = 1) (hO : Oᵀ * O = 1) :
    (U * O)ᵀ * (U * O) = 1 := by
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U O, hU, Matrix.one_mul, hO]
private lemma frobenius_sq_smul_mul_transpose {m d r : ℕ} (s : ℝ) {U : Matrix (Fin m) (Fin r) ℝ}
    {Q : Matrix (Fin d) (Fin r) ℝ} (hU : Uᵀ * U = 1) (hQ : Qᵀ * Q = 1) :
    ‖s • (U * Qᵀ)‖ ^ 2 = s ^ 2 * (r : ℝ) := by
  rw [← frobeniusBilin_self_eq_norm_sq, frobeniusBilin_eq_trace_mul_transpose,
    smul_mul_transpose_self s U hQ, trace_smul, smul_eq_mul, trace_mul_comm, hU]; simp
private lemma norm_mul_le_sqrt_of_isFeasiblePair {m d n : ℕ} {E_W E_H : ℝ}
    {W : Matrix (Fin m) (Fin d) ℝ} {H : Matrix (Fin d) (Fin n) ℝ}
    (hfeas : IsFeasiblePair E_W E_H W H) : ‖W‖ * ‖H‖ ≤ Real.sqrt (E_W * E_H) := by
  simpa only [Real.sqrt_sq (mul_nonneg (norm_nonneg W) (norm_nonneg H))] using
    Real.sqrt_le_sqrt <| (mul_pow ‖W‖ ‖H‖ 2).trans_le
      (mul_le_mul hfeas.1 hfeas.2 (sq_nonneg _) ((sq_nonneg ‖W‖).trans hfeas.1))

/-- Any `√(E_W / (m - 1)) • (U * Qᵀ)` with orthonormal zero-sum `U` and `Qᵀ * Q = 1` is an ETF. -/
theorem isGeneralSimplexETF_smul_mul_transpose {m d : ℕ} (hm : 2 ≤ m) (hmd : m ≤ d) {E_W : ℝ}
    (hEW : 0 < E_W) {U : Matrix (Fin m) (Fin (m - 1)) ℝ} (hU : Uᵀ * U = 1)
    (hUsum : ∀ k : Fin (m - 1), ∑ i : Fin m, U i k = 0) {Q : Matrix (Fin d) (Fin (m - 1)) ℝ}
    (hQ : Qᵀ * Q = 1) : IsGeneralSimplexETF (Real.sqrt (E_W / ((m : ℝ) - 1)) • (U * Qᵀ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  obtain ⟨U_full, hU_full, hU_sub⟩ := exists_orthogonal_extension (by omega : m - 1 ≤ m) hU
  obtain ⟨Q_ext, hQ_ext, hQ_sub⟩ := exists_orthogonal_extension (by omega : m - 1 ≤ d) hQ
  let Q_m : Matrix (Fin d) (Fin m) ℝ := Q_ext.submatrix id (Fin.castLE hmd)
  have hQ_m : Q_mᵀ * Q_m = 1 := Matrix.ext fun a b ↦ by
    simpa only [Q_m, Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq, Matrix.one_apply,
      Fin.castLE_inj] using congrFun (congrFun hQ_ext (Fin.castLE hmd a)) (Fin.castLE hmd b)
  have hproj : Uᵀ * (U_full * Q_mᵀ) = Qᵀ := by
    rw [← Matrix.mul_assoc, ← hU_sub, ← hQ_sub]; ext j r
    have hrow (k : Fin m) : ((U_full.submatrix id (Fin.castLE (by omega)))ᵀ * U_full) j k =
        if Fin.castLE (by omega) j = k then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply] using
        congrFun (congrFun hU_full (Fin.castLE (by omega) j)) k
    rw [Matrix.mul_apply]; simp_rw [hrow]; simp [Q_m, Fin.castLE]
  refine ⟨Real.sqrt (E_W / (m : ℝ)), Q_m * U_fullᵀ, Real.sqrt_pos.mpr (div_pos hEW hm_pos),
    orth_mul hQ_m (by simpa only [transpose_transpose] using mul_eq_one_comm.mp hU_full), ?_⟩
  simp only [stdSimplexETF_def, ← mul_transpose_eq_sub_inv_allOnesMatrix (by omega : 1 ≤ m)
    hU hUsum, transpose_mul, transpose_transpose, smul_smul, Matrix.smul_mul,
    sqrt_div_mul_sqrt_div_cancel hEW hm_pos, Matrix.mul_assoc, hproj]

section JensenLowerBound
variable {nBlk m d : ℕ} (G : Fin nBlk → Type*) [∀ b, Group (G b)] [∀ b, Fintype (G b)]
  [∀ b, MulAction (G b) (Fin m)] (enum : ∀ b : Fin nBlk, Fin (Fintype.card (G b)) ≃ G b)
private lemma col_multiBlock_isSimplex {p : Fin nBlk → Fin m → ℝ}
    (hp : ∀ b, Finset.univ.IsSimplexWeightOn (p b)) (k : Fin (∑ b, Fintype.card (G b))) :
    Finset.univ.IsSimplexWeightOn (fun i ↦ multiBlockOrbitMatrixFin G enum p i k) := by
  obtain ⟨⟨b, j⟩, rfl⟩ := finSigmaFinEquiv.surjective k; simpa only [multiBlockOrbitMatrixFin_apply]
    using (isSimplexWeightOn_permActionVec (enum b j) (p b)).mpr (hp b)
private lemma col_multiBlock_isSimplex_of_mem {α : Fin nBlk → Fin m → ℝ}
    (hα : α ∈ simplexProd nBlk m) (k : Fin (∑ b, Fintype.card (G b))) :
    Finset.univ.IsSimplexWeightOn (fun i ↦ multiBlockOrbitMatrixFin G enum α i k) :=
  col_multiBlock_isSimplex G enum
    (fun b ↦ Finset.isSimplexWeightOn_iff.mpr ⟨fun i _ ↦ (hα b).1 i, (hα b).2⟩) k
private lemma layerPeeledObj_sub_trace_sub_entropy_eq {y α : Fin nBlk → Fin m → ℝ}
    (hy : ∀ b, Finset.univ.IsSimplexWeightOn (y b)) (hα : α ∈ simplexProd nBlk m)
    (W : Matrix (Fin m) (Fin d) ℝ) (H : Matrix (Fin d) (Fin (∑ b, Fintype.card (G b))) ℝ) :
    let A := multiBlockOrbitMatrixFin G enum α; let Y := multiBlockOrbitMatrixFin G enum y
    layerPeeledObj Y W H - (((A - Y)ᵀ * (W * H)).trace -
        ∑ b, (Fintype.card (G b) : ℝ) * ∑ i, α b i * Real.log (α b i)) =
      ∑ k, (crossEntropyLoss (Finset.univ.softmax fun i ↦ (W * H) i k) (fun i ↦ A i k) -
        (-∑ i, A i k * Real.log (A i k))) := by
  intro A Y; have hY_col := col_multiBlock_isSimplex G enum hy
  have hA_col := col_multiBlock_isSimplex_of_mem G enum hα
  have hsum_ce : ∑ k, (crossEntropyLoss (Finset.univ.softmax fun i ↦ (W * H) i k) (fun i ↦ Y i k) -
      crossEntropyLoss (Finset.univ.softmax fun i ↦ (W * H) i k) (fun i ↦ A i k)) =
      ((A - Y)ᵀ * (W * H)).trace := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, transpose_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [crossEntropyLoss_softmax_eq (hY_col k), crossEntropyLoss_softmax_eq (hA_col k)]
    simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]; ring
  have hent : ∑ k, ∑ i, A i k * Real.log (A i k) =
      ∑ b, (Fintype.card (G b) : ℝ) * ∑ i, α b i * Real.log (α b i) := by
    rw [← finSigmaFinEquiv.sum_comp, Fintype.sum_sigma]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hcol (j : Fin (Fintype.card (G b))) :
        ∑ i, A i (finSigmaFinEquiv ⟨b, j⟩) * Real.log (A i (finSigmaFinEquiv ⟨b, j⟩)) =
          ∑ i, α b i * Real.log (α b i) := by
      simp only [A, multiBlockOrbitMatrixFin_apply, permActionVec_apply]
      exact Equiv.sum_comp (MulAction.toPerm (enum b j)⁻¹) fun i ↦ α b i * Real.log (α b i)
    simp_rw [hcol, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [Finset.sum_sub_distrib] at hsum_ce
  rw [show layerPeeledObj Y W H = ∑ k, crossEntropyLoss (Finset.univ.softmax fun i ↦ (W * H) i k)
    (fun i ↦ Y i k) from rfl, Finset.sum_sub_distrib, Finset.sum_neg_distrib, hent]; linarith

/-- Columnwise and multi-block Gibbs/Jensen lower bound for `α ∈ simplexProd nBlk m`. -/
theorem layerPeeledObj_ge_trace_sub_entropy {y α : Fin nBlk → Fin m → ℝ}
    (hy : ∀ b, Finset.univ.IsSimplexWeightOn (y b)) (hα : α ∈ simplexProd nBlk m)
    (W : Matrix (Fin m) (Fin d) ℝ) (H : Matrix (Fin d) (Fin (∑ b, Fintype.card (G b))) ℝ) :
    let A := multiBlockOrbitMatrixFin G enum α; let Y := multiBlockOrbitMatrixFin G enum y
    ((A - Y)ᵀ * (W * H)).trace -
      ∑ b, (Fintype.card (G b) : ℝ) * ∑ i, α b i * Real.log (α b i) ≤ layerPeeledObj Y W H := by
  intro A Y; have hdiff := layerPeeledObj_sub_trace_sub_entropy_eq G enum hy hα W H
  dsimp only at hdiff; linarith [Finset.sum_nonneg (s := Finset.univ) fun k _ ↦ sub_nonneg.mpr
    (entropy_le_crossEntropyLoss_softmax (col_multiBlock_isSimplex_of_mem G enum hα k)
      (fun i ↦ (W * H) i k))]

/-- Equality in `layerPeeledObj_ge_trace_sub_entropy` holds iff `softmaxCols (W * H) = A`. -/
theorem layerPeeledObj_eq_trace_sub_entropy_iff {y α : Fin nBlk → Fin m → ℝ}
    (hy : ∀ b, Finset.univ.IsSimplexWeightOn (y b)) (hα : α ∈ simplexProd nBlk m)
    (W : Matrix (Fin m) (Fin d) ℝ) (H : Matrix (Fin d) (Fin (∑ b, Fintype.card (G b))) ℝ) :
    let A := multiBlockOrbitMatrixFin G enum α; let Y := multiBlockOrbitMatrixFin G enum y
    layerPeeledObj Y W H = ((A - Y)ᵀ * (W * H)).trace -
      ∑ b, (Fintype.card (G b) : ℝ) * ∑ i, α b i * Real.log (α b i) ↔ softmaxCols (W * H) = A := by
  intro A Y; have hA_col := col_multiBlock_isSimplex_of_mem G enum hα
  have hdiff := layerPeeledObj_sub_trace_sub_entropy_eq G enum hy hα W H; dsimp only at hdiff
  refine ⟨fun heq ↦ Matrix.ext fun i k ↦ ?_, fun hsm ↦ ?_⟩
  · have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) fun k _ ↦ sub_nonneg.mpr
      (entropy_le_crossEntropyLoss_softmax (hA_col k) (fun i ↦ (W * H) i k))).mp (by linarith)
    exact (congrFun ((crossEntropyLoss_softmax_eq_entropy_iff (hA_col k)
      (fun r ↦ (W * H) r k)).mp (sub_eq_zero.mp (hall0 k (Finset.mem_univ k)))) i).symm
  · linarith [Finset.sum_eq_zero (s := Finset.univ) fun k _ ↦ sub_eq_zero.mpr
      ((crossEntropyLoss_softmax_eq_entropy_iff (hA_col k) (fun r ↦ (W * H) r k)).mpr
        (funext fun i ↦ (congrFun (congrFun hsm i) k).symm))]
end JensenLowerBound

private lemma rank_eq_sub_one_of_zeroSum_proj_gram {m n : ℕ} (hm : 2 ≤ m)
    {M : Matrix (Fin m) (Fin n) ℝ} {γ : ℝ} (hγ : 0 < γ) {U : Matrix (Fin m) (Fin (m - 1)) ℝ}
    (hU : Uᵀ * U = 1) (hUsum : ∀ k : Fin (m - 1), ∑ i : Fin m, U i k = 0)
    (hgram : M * Mᵀ = (γ ^ 2) • (1 - (m : ℝ)⁻¹ • allOnesMatrix (Fin m) (Fin m))) :
    M.rank = m - 1 := by
  have hsv := singularValues_of_zeroSum_proj_gram (by omega) hγ.le hU hUsum hgram
  refine le_antisymm ?_ ?_
  · rw [rank_eq_finrank_range_toEuclideanLin,
      ← LinearMap.singularValues_eq_zero_iff_le_finrank_range]; simpa using hsv (m - 1)
  · by_contra hlt; have h0 : (toEuclideanLin M).singularValues (m - 2) = 0 := by
      rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
        ← rank_eq_finrank_range_toEuclideanLin]; omega
    linarith [show (toEuclideanLin M).singularValues (m - 2) = γ by
      simpa [show m - 2 < m - 1 by omega] using hsv (m - 2)]
private lemma trace_ge_neg_gamma_mul_nuclearNorm_and_rank_le {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    (C X : Matrix (Fin m) (Fin n) ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hsv : ∀ i : ℕ, (toEuclideanLin C).singularValues i = if i < m - 1 then γ else 0) :
    -γ * nuclearNorm X ≤ (Cᵀ * X).trace ∧
      ((Cᵀ * X).trace = -γ * nuclearNorm X → X.rank ≤ m - 1) := by
  have hnn_eq : nuclearNorm X = ∑ i : Fin (min m n), (toEuclideanLin X).singularValues i := by
    simp_rw [nuclearNorm_eq_sum_singularValues, Fin.sum_univ_eq_sum_range, Fintype.card_fin]
    refine (Finset.sum_subset (Finset.range_mono (min_le_right m n)) fun k _ hnot ↦ ?_).symm
    rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
      ← rank_eq_finrank_range_toEuclideanLin]
    exact (show X.rank ≤ m by simpa using X.rank_le_card_height).trans
      (by simp only [Finset.mem_range, not_lt, min_eq_left hmn] at hnot; exact hnot)
  have hterm_le (i : Fin (min m n)) : (toEuclideanLin C).singularValues i *
      (toEuclideanLin X).singularValues i ≤ γ * (toEuclideanLin X).singularValues i := by
    rw [hsv i]; split_ifs; · exact le_rfl
    · simpa using mul_nonneg hγ.le ((toEuclideanLin X).singularValues_nonneg i)
  have hvn := vonNeumann_abs_trace_le C X; have hsum_le : ∑ i : Fin (min m n),
      (toEuclideanLin C).singularValues i * (toEuclideanLin X).singularValues i ≤
        γ * nuclearNorm X := by
    rw [hnn_eq, Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hterm_le i
  refine ⟨by linarith [(abs_le.mp (hvn.trans hsum_le)).1], fun heq ↦ ?_⟩
  have hge : γ * nuclearNorm X ≤ |(Cᵀ * X).trace| := by
    rw [heq, neg_mul, abs_neg, abs_of_nonneg (mul_nonneg hγ.le (nuclearNorm_nonneg X))]
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) fun i _ ↦
    sub_nonneg.mpr (hterm_le i)).mp (by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hnn_eq]; linarith)
  have hlast := hall0 ⟨m - 1, by omega⟩ (Finset.mem_univ _)
  rw [show (toEuclideanLin C).singularValues (m - 1) = 0 by simp [hsv], zero_mul, sub_zero] at hlast
  simpa only [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
    ← rank_eq_finrank_range_toEuclideanLin] using (mul_eq_zero.mp hlast).resolve_left hγ.ne'
private lemma eq_of_chain_multiBlock {γ tr nn p s ent obj : ℝ} (hγ : 0 < γ) (h1 : p ≤ s)
    (h2 : nn ≤ p) (h3 : -γ * nn ≤ tr) (h4 : tr - ent ≤ obj) (heq : obj = -s * γ - ent) :
    obj = tr - ent ∧ tr = -γ * nn ∧ nn = p ∧ p = s := by refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
private lemma eq_of_sq_le_and_mul_eq {a b E_W E_H : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha : a ≤ E_W) (hb : b ≤ E_H) (hEW : 0 < E_W) (hEH : 0 < E_H) (hmul : a * b = E_W * E_H) :
    a = E_W ∧ b = E_H := by refine ⟨?_, ?_⟩ <;> nlinarith
private lemma exists_compactSVD_of_rank_eq {m d n r : ℕ} {W : Matrix (Fin m) (Fin d) ℝ}
    {H : Matrix (Fin d) (Fin n) ℝ} (hW : W ≠ 0) (hH : H ≠ 0)
    (hnn : nuclearNorm (W * H) = ‖W‖ * ‖H‖) (hr : (W * H).rank = r) :
    ∃ (U₀ : Matrix (Fin m) (Fin r) ℝ) (V₀ : Matrix (Fin n) (Fin r) ℝ)
      (Q₀ : Matrix (Fin d) (Fin r) ℝ) (σW σH : Fin r → ℝ) (η : ℝ),
      0 < η ∧ U₀ᵀ * U₀ = 1 ∧ V₀ᵀ * V₀ = 1 ∧ Q₀ᵀ * Q₀ = 1 ∧ (∀ i, 0 < σH i) ∧
      (∀ i, σW i = η * σH i) ∧ W = U₀ * diagonal σW * Q₀ᵀ ∧ H = Q₀ * diagonal σH * V₀ᵀ ∧
      W * H = U₀ * diagonal (fun i ↦ σW i * σH i) * V₀ᵀ := by
  subst hr; exact exists_compactSVD_of_nuclearNorm_mul_eq_frobenius hW hH hnn
private lemma align_svd_factors_of_mul_eq_neg_smul {m d n r : ℕ} {W : Matrix (Fin m) (Fin d) ℝ}
    {H : Matrix (Fin d) (Fin n) ℝ} {U : Matrix (Fin m) (Fin r) ℝ} {V : Matrix (Fin n) (Fin r) ℝ}
    {E_W E_H : ℝ} (hr_pos : 0 < (r : ℝ)) (hEW : 0 < E_W) (hEH : 0 < E_H)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hW_sq : ‖W‖ ^ 2 = E_W) (hH_sq : ‖H‖ ^ 2 = E_H)
    (hnn : nuclearNorm (W * H) = ‖W‖ * ‖H‖)
    (hWH : W * H = -(Real.sqrt (E_W * E_H) / (r : ℝ)) • (U * Vᵀ)) (hrank : (W * H).rank = r) :
    ∃ Q : Matrix (Fin d) (Fin r) ℝ, Qᵀ * Q = 1 ∧
      W = Real.sqrt (E_W / (r : ℝ)) • (U * Qᵀ) ∧ H = -Real.sqrt (E_H / (r : ℝ)) • (Q * Vᵀ) := by
  let s₀ : ℝ := Real.sqrt (E_W * E_H) / (r : ℝ)
  have hs₀_pos : 0 < s₀ := div_pos (Real.sqrt_pos.mpr (mul_pos hEW hEH)) hr_pos
  have hW_ne : W ≠ 0 := fun h ↦ by rw [h, norm_zero, zero_pow two_ne_zero] at hW_sq; linarith
  have hH_ne : H ≠ 0 := fun h ↦ by rw [h, norm_zero, zero_pow two_ne_zero] at hH_sq; linarith
  obtain ⟨U₀, V₀, Q₀, σW, σH, η, hη, hU₀, hV₀, hQ₀, hσH, hσW, hW₀, hH₀, hWH₀⟩ :=
    exists_compactSVD_of_rank_eq hW_ne hH_ne hnn hrank
  let μ : Fin r → ℝ := fun i ↦ σW i * σH i
  have hσW_pos (i : Fin r) : 0 < σW i := by rw [hσW]; exact mul_pos hη (hσH i)
  have hμ_pos (i : Fin r) : 0 < μ i := mul_pos (hσW_pos i) (hσH i)
  have hU₀_rec : U₀ = (W * H) * V₀ * diagonal (fun i ↦ (μ i)⁻¹) := by
    rw [hWH₀, Matrix.mul_assoc (U₀ * diagonal μ) V₀ᵀ V₀, hV₀, Matrix.mul_one, Matrix.mul_assoc,
      diagonal_mul_diagonal, show (fun i : Fin r ↦ μ i * (μ i)⁻¹) = fun _ ↦ 1 from
        funext fun i ↦ mul_inv_cancel₀ (hμ_pos i).ne', diagonal_one, Matrix.mul_one]
  let S : Matrix (Fin r) (Fin r) ℝ := Uᵀ * U₀; have hproj : (U * Uᵀ) * (W * H) = W * H := by
    rw [hWH, Matrix.mul_smul, ← Matrix.mul_assoc (U * Uᵀ) U Vᵀ, Matrix.mul_assoc U Uᵀ U, hU,
      Matrix.mul_one]
  have hUS : U * S = U₀ := by
    dsimp only [S]; rw [← Matrix.mul_assoc U Uᵀ U₀, hU₀_rec, ← Matrix.mul_assoc (U * Uᵀ),
      ← Matrix.mul_assoc (U * Uᵀ), hproj, ← hU₀_rec]
  have hS : Sᵀ * S = 1 := by
    rw [← hU₀, ← hUS]; simp only [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U S, hU,
      Matrix.one_mul]
  have hVμ : V₀ * diagonal μ = -s₀ • (V * S) := by
    calc V₀ * diagonal μ = (W * H)ᵀ * U₀ := by
          rw [hWH₀]; simp only [transpose_mul, transpose_transpose, diagonal_transpose,
            Matrix.mul_assoc]; rw [hU₀, Matrix.mul_one]
      _ = -s₀ • (V * S) := by
          rw [hWH, ← hUS, transpose_smul, transpose_mul, transpose_transpose, Matrix.smul_mul,
            Matrix.mul_assoc V Uᵀ (U * S), ← Matrix.mul_assoc Uᵀ U S, hU, Matrix.one_mul]
  have hμ_eq (i : Fin r) : μ i = s₀ := by
    have h1 := congrArg (fun M ↦ Mᵀ * M) hVμ
    simp only [transpose_mul, diagonal_transpose, transpose_smul, smul_mul_smul_eq, ← sq, neg_sq,
      Matrix.mul_assoc] at h1
    rw [← Matrix.mul_assoc V₀ᵀ V₀, hV₀, Matrix.one_mul, diagonal_mul_diagonal,
      ← Matrix.mul_assoc Vᵀ V S, hV, Matrix.one_mul, hS] at h1
    have hii := congrFun (congrFun h1 i) i
    simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, ← sq] at hii; exact (sq_eq_sq₀ (hμ_pos i).le hs₀_pos.le).mp hii
  have hσW_c : σW = fun _ ↦ Real.sqrt (η * s₀) := funext fun i ↦
    (sq_eq_sq₀ (hσW_pos i).le (Real.sqrt_nonneg _)).mp <| by
      rw [Real.sq_sqrt (mul_pos hη hs₀_pos).le, sq, ← hμ_eq i]; dsimp only [μ]; rw [hσW i]; ring
  have hW_c : W = Real.sqrt (η * s₀) • (U₀ * Q₀ᵀ) := by rw [hW₀, hσW_c,
    ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have hηs₀ : η * s₀ = E_W / (r : ℝ) := (eq_div_iff hr_pos.ne').mpr <| by
    have h := hW_sq; rw [hW_c, frobenius_sq_smul_mul_transpose _ hU₀ hQ₀,
      Real.sq_sqrt (mul_pos hη hs₀_pos).le] at h; linarith
  have hσH_val (i : Fin r) : σH i = Real.sqrt (E_H / (r : ℝ)) :=
    mul_left_cancel₀ (hσW_pos i).ne' <| by change μ i = _; rw [hμ_eq i, congrFun hσW_c i, hηs₀,
      sqrt_div_mul_sqrt_div_same hEW hEH hr_pos]
  have hV₀_val : V₀ = -(V * S) := smul_right_injective (Matrix (Fin n) (Fin r) ℝ) hs₀_pos.ne' <| by
    have h := hVμ; rw [funext hμ_eq, ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul,
      Matrix.mul_one, neg_smul, ← smul_neg] at h; exact h
  refine ⟨Q₀ * Sᵀ, orth_mul hQ₀ (by simpa only [transpose_transpose] using mul_eq_one_comm.mp hS),
    by rw [hW_c, hηs₀, ← hUS]; simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc], ?_⟩
  rw [hH₀, hV₀_val, transpose_neg, transpose_mul, funext hσH_val, ← Matrix.smul_one_eq_diagonal]
  simp only [Matrix.mul_neg, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, neg_smul,
    Matrix.mul_assoc]

/-- Any rank-`(m - 1)` SVD `C = U * (γ • 1) * Vᵀ` (`0 < γ`, zero column sums on `C`) has zero-sum
columns on `U` and `U * Uᵀ = 1 - m⁻¹ • allOnesMatrix`. -/
theorem zeroSum_and_proj_of_svd_multiBlock_diff {m n : ℕ} (hm : 1 ≤ m)
    {C : Matrix (Fin m) (Fin n) ℝ} (hcol : ∀ j : Fin n, ∑ i : Fin m, C i j = 0) {γ : ℝ}
    (hγ : 0 < γ) {U : Matrix (Fin m) (Fin (m - 1)) ℝ} {V : Matrix (Fin n) (Fin (m - 1)) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hC : C = U * (γ • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ)) * Vᵀ) :
    (∀ k : Fin (m - 1), ∑ i : Fin m, U i k = 0) ∧
      U * Uᵀ = 1 - (m : ℝ)⁻¹ • allOnesMatrix (Fin m) (Fin m) := by
  let J : Matrix (Fin m) (Fin m) ℝ := allOnesMatrix (Fin m) (Fin m)
  have hallU_smul : γ • (J * U) = 0 := by
    calc γ • (J * U) = (J * C) * V := by
          rw [hC]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc, hV]
      _ = 0 := by rw [allOnesMatrix_mul_eq_zero_of_colSum C hcol, Matrix.zero_mul]
  have hallU := (smul_eq_zero.mp hallU_smul).resolve_left hγ.ne'
  have hUsum (k : Fin (m - 1)) : ∑ i : Fin m, U i k = 0 := by
    simpa only [J, Matrix.mul_apply, Matrix.allOnesMatrix_apply, one_mul, Matrix.zero_apply] using
      congrFun (congrFun hallU ⟨0, hm⟩) k
  exact ⟨hUsum, mul_transpose_eq_sub_inv_allOnesMatrix hm hU hUsum⟩

section MultiBlockTwoTransitive
variable {nBlk m d : ℕ} (G : Fin nBlk → Type*) [∀ b, Group (G b)] [∀ b, Fintype (G b)]
  [∀ b, MulAction (G b) (Fin m)] [∀ b, MulAction.IsMultiplyPretransitive (G b) (Fin m) 2]
  (enum : ∀ b : Fin nBlk, Fin (Fintype.card (G b)) ≃ G b)

/-- Compatible rank-`(m - 1)` SVD and spectral invariants of `C = A - Y` for `α ≠ y`. -/
theorem exists_compatible_svd_multiBlock_diff (hm : 2 ≤ m) {y α : Fin nBlk → Fin m → ℝ}
    (hy : ∀ b, Finset.univ.IsSimplexWeightOn (y b)) (hα : α ∈ simplexProd nBlk m) (hne : α ≠ y) :
    let n := ∑ b : Fin nBlk, Fintype.card (G b)
    let C := multiBlockOrbitMatrixFin G enum α - multiBlockOrbitMatrixFin G enum y
    let γ := gammaMulti (fun b ↦ (Fintype.card (G b) : ℝ)) y α
    0 < γ ∧ C * Cᵀ = (γ ^ 2) • (1 - (m : ℝ)⁻¹ • allOnesMatrix (Fin m) (Fin m)) ∧
      (∀ k : Fin n, ∑ i : Fin m, C i k = 0) ∧
      (∀ i : ℕ, (toEuclideanLin C).singularValues i = if i < m - 1 then γ else 0) ∧
      nuclearNorm C = ((m : ℝ) - 1) * γ ∧ C.rank = m - 1 ∧
      ∃ (U : Matrix (Fin m) (Fin (m - 1)) ℝ) (V : Matrix (Fin n) (Fin (m - 1)) ℝ),
        Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ (∀ k : Fin (m - 1), ∑ i : Fin m, U i k = 0) ∧
        U * Uᵀ = 1 - (m : ℝ)⁻¹ • allOnesMatrix (Fin m) (Fin m) ∧
        C = U * (γ • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ)) * Vᵀ := by
  intro n C γ; have hm1_pos := sub_one_pos_of_two_le hm
  have hγ_pos : 0 < γ := gammaMulti_pos_of_ne hm (fun b ↦ Nat.cast_pos.mpr
    (lt_of_lt_of_le (by omega) (le_card_of_two_pretransitive hm))) hne
  have hcol (k : Fin n) : ∑ i : Fin m, C i k = 0 := by
    obtain ⟨⟨b, j⟩, rfl⟩ := finSigmaFinEquiv.surjective k
    simp only [C, Matrix.sub_apply, multiBlockOrbitMatrixFin_apply, Finset.sum_sub_distrib,
      sum_permActionVec, (hα b).2, (hy b).2, sub_self]
  let v : Fin nBlk → Fin m → ℝ := fun b i ↦ α b i - y b i
  have hv_sum (b : Fin nBlk) : ∑ i : Fin m, v b i = 0 := by
    simp [v, Finset.sum_sub_distrib, (hα b).2, (hy b).2]
  have hgram : C * Cᵀ = (γ ^ 2) • (1 - (m : ℝ)⁻¹ • allOnesMatrix (Fin m) (Fin m)) := by
    have hdecomp : C * Cᵀ = ∑ b, orbitMat (G := G b) (v b) * (orbitMat (G := G b) (v b))ᵀ :=
      Matrix.ext fun i₁ i₂ ↦ by
        rw [Matrix.sum_apply, Matrix.mul_apply, ← finSigmaFinEquiv.sum_comp, Fintype.sum_sigma]
        exact Finset.sum_congr rfl fun b _ ↦ Fintype.sum_equiv (enum b) _ _ fun j ↦ by
          simp [C, v, transpose_apply, multiBlockOrbitMatrixFin_apply, orbitMat_apply,
            permActionVec_apply]
    rw [hdecomp]; simp_rw [gram_orbitMat_real_eq hm (hv_sum _)]; rw [← Finset.sum_smul]; congr 1
    dsimp only [γ, gammaMulti_def]; rw [Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun b _ ↦
      mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)) hm1_pos.le),
      Finset.sum_div]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [show v b ⬝ᵥ v b = ∑ i : Fin m, (α b i - y b i) ^ 2 from
      Finset.sum_congr rfl fun i _ ↦ (sq _).symm]; ring
  obtain ⟨U, hU, hUsum, hUU⟩ := exists_zeroSum_orthonormal_cols (m := m) (by omega)
  let V : Matrix (Fin n) (Fin (m - 1)) ℝ := γ⁻¹ • (Cᵀ * U)
  have hV : Vᵀ * V = 1 := by
    dsimp only [V]; rw [transpose_smul, transpose_mul, transpose_transpose, smul_mul_smul_eq,
      Matrix.mul_assoc Uᵀ C (Cᵀ * U), ← Matrix.mul_assoc C Cᵀ U, hgram, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, show γ⁻¹ * γ⁻¹ * γ ^ 2 = 1 by field_simp [hγ_pos.ne'],
      one_smul, ← hUU, Matrix.mul_assoc U Uᵀ U, hU, Matrix.mul_one, hU]
  have hC_eq : C = U * (γ • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ)) * Vᵀ := by
    dsimp only [V]; rw [Matrix.mul_smul, Matrix.mul_one, transpose_smul, transpose_mul,
      transpose_transpose, smul_mul_smul_eq, mul_inv_cancel₀ hγ_pos.ne', one_smul,
      ← Matrix.mul_assoc, hUU, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
      allOnesMatrix_mul_eq_zero_of_colSum C hcol, smul_zero, sub_zero]
  have hnn : nuclearNorm C = ((m : ℝ) - 1) * γ := by
    rw [hC_eq, Matrix.smul_one_eq_diagonal, nuclearNorm_of_svd hU hV fun _ ↦ hγ_pos.le]
    simp [Nat.cast_sub (by omega : 1 ≤ m)]
  exact ⟨hγ_pos, hgram, hcol, singularValues_of_zeroSum_proj_gram (by omega) hγ_pos.le hU hUsum
    hgram, hnn, rank_eq_sub_one_of_zeroSum_proj_gram hm hγ_pos hU hUsum hgram, U, V, hU, hV,
    hUsum, hUU, hC_eq⟩

/-- Universal variational lower bound `phiMulti E_W E_H w y α ≤ layerPeeledObj Y W H`. -/
theorem phiMulti_le_layerPeeledObj (hm : 2 ≤ m) {E_W E_H : ℝ} {y α : Fin nBlk → Fin m → ℝ}
    (hy : ∀ b, Finset.univ.IsSimplexWeightOn (y b)) (hα : α ∈ simplexProd nBlk m)
    {W : Matrix (Fin m) (Fin d) ℝ} {H : Matrix (Fin d) (Fin (∑ b, Fintype.card (G b))) ℝ}
    (hfeas : IsFeasiblePair E_W E_H W H) :
    phiMulti E_W E_H (fun b ↦ (Fintype.card (G b) : ℝ)) y α ≤
      layerPeeledObj (multiBlockOrbitMatrixFin G enum y) W H := by
  have hjensen := layerPeeledObj_ge_trace_sub_entropy G enum hy hα W H; dsimp only at hjensen
  by_cases hne : α = y
  · subst hne; simp only [phiMulti_def, gammaMulti_def, sub_self, zero_pow two_ne_zero,
      Finset.sum_const_zero, mul_zero, zero_div, Real.sqrt_zero]
    linarith [show ((multiBlockOrbitMatrixFin G enum α - multiBlockOrbitMatrixFin G enum α)ᵀ *
      (W * H)).trace = 0 by simp]
  · obtain ⟨b₀, _⟩ := Function.ne_iff.mp hne
    have hmn : m ≤ ∑ b, Fintype.card (G b) := (le_card_of_two_pretransitive (G := G b₀) hm).trans
      (Finset.single_le_sum (f := fun b ↦ Fintype.card (G b)) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ b₀))
    obtain ⟨hγ_pos, _, _, hsv, _, _, _⟩ :=
      exists_compatible_svd_multiBlock_diff G enum hm hy hα hne
    have htr_ge := (trace_ge_neg_gamma_mul_nuclearNorm_and_rank_le hm hmn _ (W * H) hγ_pos hsv).1
    have hnn_le :=
      (nuclearNorm_mul_le_frobenius W H).trans (norm_mul_le_sqrt_of_isFeasiblePair hfeas)
    rw [phiMulti_def]; nlinarith [hγ_pos]
private lemma alphaSol_setup {y α : Fin nBlk → Fin m → ℝ} {E_W E_H : ℝ} {b₀ : Fin nBlk}
    (hb₀ : IsNonuniformDist (y b₀))
    (hsol : IsAlphaSystemSol E_W E_H (fun b ↦ (Fintype.card (G b) : ℝ)) y α) :
    2 ≤ m ∧ 0 < (m : ℝ) - 1 ∧ ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 ∧
      m ≤ ∑ b, Fintype.card (G b) ∧ α ∈ simplexProd nBlk m ∧ α b₀ ≠ y b₀ ∧ α ≠ y ∧
      0 < gammaMulti (fun b ↦ (Fintype.card (G b) : ℝ)) y α := by
  have hm := two_le_of_isNonuniformDist hb₀
  have ⟨hne_b₀, hne⟩ := ne_of_isNonuniformDist_of_isAlphaSystemSol hsol hb₀
  refine ⟨hm, sub_one_pos_of_two_le hm, by rw [Nat.cast_sub (by omega), Nat.cast_one],
    (le_card_of_two_pretransitive (G := G b₀) hm).trans (Finset.single_le_sum
      (f := fun b ↦ Fintype.card (G b)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b₀)),
    fun b ↦ ⟨fun i ↦ ((hsol.1 b).1 i).le, (hsol.1 b).2⟩, hne_b₀, hne,
    gammaMulti_pos_of_ne hm (fun b ↦ Nat.cast_pos.mpr
      (lt_of_lt_of_le (by omega) (le_card_of_two_pretransitive hm))) hne⟩

/-- Sufficiency of the orthogonal-factor parametrization for global minimizers. -/
theorem isGlobalMinimizer_of_orth_factor_multiBlock {y α : Fin nBlk → Fin m → ℝ}
    (hy_simp : ∀ b, Finset.univ.IsSimplexWeightOn (y b))
    (hy_nonunif : ∃ b, IsNonuniformDist (y b)) {E_W E_H : ℝ} (hEW : 0 < E_W) (hEH : 0 < E_H)
    (hsol : IsAlphaSystemSol E_W E_H (fun b ↦ (Fintype.card (G b) : ℝ)) y α)
    {U : Matrix (Fin m) (Fin (m - 1)) ℝ}
    {V : Matrix (Fin (∑ b, Fintype.card (G b))) (Fin (m - 1)) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hC : multiBlockOrbitMatrixFin G enum α - multiBlockOrbitMatrixFin G enum y =
      U * (gammaMulti (fun b ↦ (Fintype.card (G b) : ℝ)) y α •
        (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ)) * Vᵀ)
    {Q : Matrix (Fin d) (Fin (m - 1)) ℝ} (hQ : Qᵀ * Q = 1) :
    let w : Fin nBlk → ℝ := fun b ↦ (Fintype.card (G b) : ℝ)
    let A := multiBlockOrbitMatrixFin G enum α; let Y := multiBlockOrbitMatrixFin G enum y
    let C := A - Y; let γ := gammaMulti w y α
    let k := Real.sqrt (E_W * E_H) / (((m : ℝ) - 1) * γ)
    let WStar := Real.sqrt (E_W / ((m : ℝ) - 1)) • (U * Qᵀ)
    let HStar := -Real.sqrt (E_H / ((m : ℝ) - 1)) • (Q * Vᵀ)
    ‖WStar‖ ^ 2 = E_W ∧ ‖HStar‖ ^ 2 = E_H ∧ WStar * HStar = -k • C ∧
      softmaxCols (WStar * HStar) = A ∧ layerPeeledObj Y WStar HStar = phiMulti E_W E_H w y α ∧
      IsGlobalMinimizer Y E_W E_H WStar HStar := by
  intro w A Y C γ k WStar HStar; obtain ⟨b₀, hb₀⟩ := hy_nonunif
  obtain ⟨hm, hm1_pos, hm1_cast, _, hα_mem, _, _, hγ_pos⟩ := alphaSol_setup G hb₀ hsol
  have hC_uv : C = γ • (U * Vᵀ) := by
    dsimp only [C, A, Y, γ, w]; rw [hC, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have hW_sq : ‖WStar‖ ^ 2 = E_W := by rw [frobenius_sq_smul_mul_transpose _ hU hQ,
    Real.sq_sqrt (div_pos hEW hm1_pos).le, hm1_cast, div_mul_cancel₀ _ hm1_pos.ne']
  have hH_sq : ‖HStar‖ ^ 2 = E_H := by rw [frobenius_sq_smul_mul_transpose _ hQ hV, neg_sq,
    Real.sq_sqrt (div_pos hEH hm1_pos).le, hm1_cast, div_mul_cancel₀ _ hm1_pos.ne']
  have hWH_uv : WStar * HStar = -(Real.sqrt (E_W * E_H) / ((m : ℝ) - 1)) • (U * Vᵀ) := by
    dsimp only [WStar, HStar]; rw [smul_mul_smul_eq, mul_neg,
      sqrt_div_mul_sqrt_div_same hEW hEH hm1_pos, Matrix.mul_assoc U Qᵀ (Q * Vᵀ),
      ← Matrix.mul_assoc Qᵀ Q Vᵀ, hQ, Matrix.one_mul]
  have hWH_C : WStar * HStar = -k • C := by
    rw [hWH_uv, hC_uv, smul_smul]; congr 1; dsimp only [k]
    field_simp [hm1_pos.ne', show γ ≠ 0 from hγ_pos.ne']
  have hsm : softmaxCols (WStar * HStar) = A := Matrix.ext fun i col ↦ by
    obtain ⟨⟨b, j⟩, rfl⟩ := finSigmaFinEquiv.surjective col
    rw [softmaxCols_apply, show A i (finSigmaFinEquiv ⟨b, j⟩) = α b ((enum b j)⁻¹ • i) by
      simp [A, multiBlockOrbitMatrixFin_apply]]
    have hcol_eq : (fun r : Fin m ↦ (WStar * HStar) r (finSigmaFinEquiv ⟨b, j⟩)) =
        fun r ↦ Real.log (α b ((enum b j)⁻¹ • r)) + (-((m : ℝ)⁻¹ * ∑ s, Real.log (α b s))) := by
      ext r; have heq_sys := hsol.2 b ((enum b j)⁻¹ • r)
      rw [hWH_C, Matrix.smul_apply, smul_eq_mul,
        show C r (finSigmaFinEquiv ⟨b, j⟩) = α b ((enum b j)⁻¹ • r) - y b ((enum b j)⁻¹ • r) by
          simp [C, A, Y, multiBlockOrbitMatrixFin_apply, permActionVec_apply]]
      change (-k) * (α b ((enum b j)⁻¹ • r) - y b ((enum b j)⁻¹ • r)) = _; linarith
    rw [hcol_eq, Finset.softmax_add_const, Finset.softmax_apply]
    simp_rw [Real.exp_log ((hsol.1 b).1 _)]; rw [show ∑ r : Fin m, α b ((enum b j)⁻¹ • r) = 1 by
      simpa only [permActionVec_apply] using
        (sum_permActionVec (enum b j) (α b)).trans (hsol.1 b).2, div_one]
  have htr : (Cᵀ * (WStar * HStar)).trace = -Real.sqrt (E_W * E_H) * γ := by
    rw [hC_uv, hWH_uv, transpose_smul, transpose_mul, transpose_transpose, smul_mul_smul_eq,
      trace_smul, smul_eq_mul, Matrix.mul_assoc V Uᵀ (U * Vᵀ), ← Matrix.mul_assoc Uᵀ U Vᵀ, hU,
      Matrix.one_mul, trace_mul_comm, hV, trace_one, Fintype.card_fin, hm1_cast]
    field_simp [hm1_pos.ne']
  have hobj : layerPeeledObj Y WStar HStar = phiMulti E_W E_H w y α := by
    rw [(layerPeeledObj_eq_trace_sub_entropy_iff G enum hy_simp hα_mem WStar HStar).mpr hsm, htr,
      phiMulti_def]
  exact ⟨hW_sq, hH_sq, hWH_C, hsm, hobj, ⟨hW_sq.le, hH_sq.le⟩, fun W' H' hfeas' ↦
    hobj.trans_le (phiMulti_le_layerPeeledObj G enum hm hy_simp hα_mem hfeas')⟩

/-- Exact characterization of global minimizers up to a partial orthogonal `Q` (`Qᵀ * Q = 1`). -/
theorem isGlobalMinimizer_iff_exists_orth_factor_multiBlock {y α : Fin nBlk → Fin m → ℝ}
    (hy_simp : ∀ b, Finset.univ.IsSimplexWeightOn (y b))
    (hy_nonunif : ∃ b, IsNonuniformDist (y b)) (hmd : m ≤ d) {E_W E_H : ℝ} (hEW : 0 < E_W)
    (hEH : 0 < E_H) (hsol : IsAlphaSystemSol E_W E_H (fun b ↦ (Fintype.card (G b) : ℝ)) y α)
    {U : Matrix (Fin m) (Fin (m - 1)) ℝ}
    {V : Matrix (Fin (∑ b, Fintype.card (G b))) (Fin (m - 1)) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hC : multiBlockOrbitMatrixFin G enum α - multiBlockOrbitMatrixFin G enum y =
      U * (gammaMulti (fun b ↦ (Fintype.card (G b) : ℝ)) y α •
        (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ)) * Vᵀ)
    (WStar : Matrix (Fin m) (Fin d) ℝ)
    (HStar : Matrix (Fin d) (Fin (∑ b, Fintype.card (G b))) ℝ) :
    IsGlobalMinimizer (multiBlockOrbitMatrixFin G enum y) E_W E_H WStar HStar ↔
      ∃ Q : Matrix (Fin d) (Fin (m - 1)) ℝ, Qᵀ * Q = 1 ∧
        WStar = Real.sqrt (E_W / ((m : ℝ) - 1)) • (U * Qᵀ) ∧
        HStar = -Real.sqrt (E_H / ((m : ℝ) - 1)) • (Q * Vᵀ) := by
  refine ⟨fun hmin ↦ ?_, fun ⟨Q, hQ, hW, hH⟩ ↦ hW ▸ hH ▸
    (isGlobalMinimizer_of_orth_factor_multiBlock G enum hy_simp hy_nonunif hEW hEH hsol hU hV hC
      hQ).2.2.2.2.2⟩
  obtain ⟨b₀, hb₀⟩ := hy_nonunif
  obtain ⟨hm, hm1_pos, hm1_cast, hmn, hα_mem, hne_b₀, hne, hγ_pos⟩ := alphaSol_setup G hb₀ hsol
  obtain ⟨_, _, hcol_C, hsv_C, _, _, _⟩ :=
    exists_compatible_svd_multiBlock_diff G enum hm hy_simp hα_mem hne
  obtain ⟨hUsum, hUU⟩ := zeroSum_and_proj_of_svd_multiBlock_diff (by omega) hcol_C hγ_pos hU hV hC
  obtain ⟨_, _, _, _, hobj_ref, hmin_ref⟩ :=
    isGlobalMinimizer_of_orth_factor_multiBlock G enum hy_simp ⟨b₀, hb₀⟩ hEW hEH hsol hU hV hC
      (submatrix_one_transpose_mul_self (by omega : m - 1 ≤ d))
  have hobj_eq : layerPeeledObj (multiBlockOrbitMatrixFin G enum y) WStar HStar =
      phiMulti E_W E_H (fun b ↦ (Fintype.card (G b) : ℝ)) y α :=
    le_antisymm ((hmin.2 _ _ hmin_ref.1).trans_eq hobj_ref)
      (phiMulti_le_layerPeeledObj G enum hm hy_simp hα_mem hmin.1)
  obtain ⟨htr_ge, hrank_of_eq⟩ :=
    trace_ge_neg_gamma_mul_nuclearNorm_and_rank_le hm hmn _ (WStar * HStar) hγ_pos hsv_C
  obtain ⟨hce_eq, htr_eq, hnn_eq_prod, hprod_eq_sqrt⟩ := eq_of_chain_multiBlock hγ_pos
    (norm_mul_le_sqrt_of_isFeasiblePair hmin.1) (nuclearNorm_mul_le_frobenius WStar HStar) htr_ge
    (layerPeeledObj_ge_trace_sub_entropy G enum hy_simp hα_mem WStar HStar)
    (by rw [← phiMulti_def]; exact hobj_eq)
  have hsm := (layerPeeledObj_eq_trace_sub_entropy_iff G enum hy_simp hα_mem _ _).mp hce_eq
  have ⟨hW_sq, hH_sq⟩ := eq_of_sq_le_and_mul_eq (sq_nonneg _) (sq_nonneg _) hmin.1.1 hmin.1.2 hEW
    hEH (by rw [← mul_pow, hprod_eq_sqrt, Real.sq_sqrt (mul_pos hEW hEH).le])
  obtain ⟨O, sigmaX, hO, hsigma_nn, _, hC_rot, hX_rot⟩ :=
    exists_shared_svd_of_trace_eq_neg_gamma_mul_nuclearNorm hγ_pos hU hV hC htr_eq
      (hrank_of_eq htr_eq)
  let U' := U * O; let V' := V * O; have hU' := orth_mul hU hO; have hV' := orth_mul hV hO
  obtain ⟨hU'sum, _⟩ :=
    zeroSum_and_proj_of_svd_multiBlock_diff (by omega) hcol_C hγ_pos hU' hV' hC_rot
  let colIdx : G b₀ → Fin (∑ b, Fintype.card (G b)) :=
    fun g ↦ finSigmaFinEquiv ⟨b₀, (enum b₀).symm g⟩
  let Vᵢ : Matrix (G b₀) (Fin (m - 1)) ℝ := V'.submatrix colIdx id
  have hC_blk : gammaMulti (fun b ↦ (Fintype.card (G b) : ℝ)) y α • (U' * Vᵢᵀ) =
      orbitMat (G := G b₀) (α b₀ - y b₀) := by
    have hC_rot' : multiBlockOrbitMatrixFin G enum α - multiBlockOrbitMatrixFin G enum y =
        gammaMulti (fun b ↦ (Fintype.card (G b) : ℝ)) y α • (U' * V'ᵀ) := by
      simpa only [U', V', Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] using hC_rot
    ext i g; simpa [Vᵢ, colIdx, Matrix.mul_apply, multiBlockOrbitMatrixFin_apply,
      permActionVec_apply, orbitMat_apply] using (congrFun (congrFun hC_rot' i) (colIdx g)).symm
  have hX_neg : WStar * HStar = U' * diagonal (fun r ↦ -sigmaX r) * V'ᵀ := by
    dsimp only [U', V']; rw [hX_rot, ← Matrix.diagonal_neg, Matrix.mul_neg, Matrix.neg_mul]
  obtain ⟨c₀, hc₀⟩ := eq_const_of_orbit_softmax_factor hm hU' hU'sum hγ_pos
    (sub_ne_zero.mpr hne_b₀) (by simp [Finset.sum_sub_distrib, (hsol.1 b₀).2, hb₀.1.2])
    hC_blk (fun r ↦ -sigmaX r) ⟨α b₀, fun i g ↦ by
      have hcol_X : (fun r : Fin m ↦ (U' * diagonal (fun s ↦ -sigmaX s) * Vᵢᵀ) r g) =
          fun r ↦ (WStar * HStar) r (colIdx g) := funext fun r ↦ by
        simpa [Vᵢ, Matrix.mul_apply] using (congrFun (congrFun hX_neg r) (colIdx g)).symm
      rw [softmaxCols_apply, hcol_X, ← softmaxCols_apply (WStar * HStar) i (colIdx g), hsm]
      simp [colIdx, multiBlockOrbitMatrixFin_apply, permActionVec_apply]⟩
  let s₀ : ℝ := Real.sqrt (E_W * E_H) / ((m : ℝ) - 1)
  have hs₀_pos : 0 < s₀ := div_pos (Real.sqrt_pos.mpr (mul_pos hEW hEH)) hm1_pos
  have hsigma_const : sigmaX = fun _ ↦ -c₀ := funext fun r ↦ by
    have hr : -sigmaX r = c₀ := congrFun hc₀ r; linarith
  have hs₀_eq : -c₀ = s₀ := (eq_div_iff hm1_pos.ne').mpr <| by
    have hnn1 : nuclearNorm (WStar * HStar) = ((m : ℝ) - 1) * (-c₀) := by
      rw [hX_rot, nuclearNorm_neg, nuclearNorm_of_svd hU' hV' hsigma_nn, hsigma_const,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hm1_cast]
    linarith [hnn_eq_prod.trans hprod_eq_sqrt]
  have hX_uv : WStar * HStar = -s₀ • (U * Vᵀ) := by
    rw [hX_rot, hsigma_const, hs₀_eq, ← Matrix.smul_one_eq_diagonal]
    calc -((U * O) * (s₀ • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ)) * (V * O)ᵀ)
        = -(s₀ • (U * (O * Oᵀ) * Vᵀ)) := by simp only [transpose_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = -s₀ • (U * Vᵀ) := by rw [mul_eq_one_comm.mp hO, Matrix.mul_one, neg_smul]
  have hgram_X : (WStar * HStar) * (WStar * HStar)ᵀ =
      (s₀ ^ 2) • (1 - (m : ℝ)⁻¹ • allOnesMatrix (Fin m) (Fin m)) := by
    rw [hX_uv, smul_mul_transpose_self (-s₀) U hV, neg_sq, hUU]
  simpa only [hm1_cast] using align_svd_factors_of_mul_eq_neg_smul (hm1_cast ▸ hm1_pos)
    hEW hEH hU hV hW_sq hH_sq hnn_eq_prod (by simpa only [hm1_cast] using hX_uv)
    (rank_eq_sub_one_of_zeroSum_proj_gram hm hs₀_pos hU hUsum hgram_X)

/-- Gram products, logit residual, simplex ETF, and KKT stationarity for global minimizers. -/
theorem products_and_kkt_of_isGlobalMinimizer_multiBlock {y α : Fin nBlk → Fin m → ℝ}
    (hy_simp : ∀ b, Finset.univ.IsSimplexWeightOn (y b))
    (hy_nonunif : ∃ b, IsNonuniformDist (y b)) (hmd : m ≤ d) {E_W E_H : ℝ} (hEW : 0 < E_W)
    (hEH : 0 < E_H) (hsol : IsAlphaSystemSol E_W E_H (fun b ↦ (Fintype.card (G b) : ℝ)) y α)
    {WStar : Matrix (Fin m) (Fin d) ℝ} {HStar : Matrix (Fin d) (Fin (∑ b, Fintype.card (G b))) ℝ}
    (hmin : IsGlobalMinimizer (multiBlockOrbitMatrixFin G enum y) E_W E_H WStar HStar) :
    let w : Fin nBlk → ℝ := fun b ↦ (Fintype.card (G b) : ℝ)
    let C := multiBlockOrbitMatrixFin G enum α - multiBlockOrbitMatrixFin G enum y
    let γ := gammaMulti w y α; let k := Real.sqrt (E_W * E_H) / (((m : ℝ) - 1) * γ)
    WStar * WStarᵀ = (E_W / ((m : ℝ) - 1)) • (1 - (m : ℝ)⁻¹ • allOnesMatrix (Fin m) (Fin m)) ∧
      HStarᵀ * HStar = (E_H / (((m : ℝ) - 1) * γ ^ 2)) • (Cᵀ * C) ∧
      WStar * HStar = -k • C ∧ IsGeneralSimplexETF WStar ∧
      C * HStarᵀ + (γ * Real.sqrt (E_H / E_W)) • WStar = 0 ∧
      WStarᵀ * C + (γ * Real.sqrt (E_W / E_H)) • HStar = 0 := by
  intro w C γ k; obtain ⟨b₀, hb₀⟩ := hy_nonunif
  obtain ⟨hm, hm1_pos, _, _, hα_mem, _, hne, hγ_pos⟩ := alphaSol_setup G hb₀ hsol
  obtain ⟨_, _, _, _, _, _, U, V, hU, hV, hUsum, hUU, hC⟩ :=
    exists_compatible_svd_multiBlock_diff G enum hm hy_simp hα_mem hne
  obtain ⟨Q, hQ, rfl, rfl⟩ :=
    (isGlobalMinimizer_iff_exists_orth_factor_multiBlock G enum hy_simp ⟨b₀, hb₀⟩ hmd hEW hEH
      hsol hU hV hC WStar HStar).mp hmin
  obtain ⟨_, _, hWH, _, _, _⟩ :=
    isGlobalMinimizer_of_orth_factor_multiBlock G enum hy_simp ⟨b₀, hb₀⟩ hEW hEH hsol hU hV hC hQ
  have hC_uv : C = γ • (U * Vᵀ) := by
    dsimp only [C, γ, w]; rw [hC, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  refine ⟨by rw [smul_mul_transpose_self _ U hQ, Real.sq_sqrt (div_pos hEW hm1_pos).le, hUU], ?_,
    hWH, isGeneralSimplexETF_smul_mul_transpose hm hmd hEW hU hUsum hQ, ?_, ?_⟩
  · have hCtC : Cᵀ * C = (γ ^ 2) • (V * Vᵀ) := by
      rw [hC_uv, transpose_smul, transpose_mul, transpose_transpose, smul_mul_smul_eq, ← sq,
        Matrix.mul_assoc V Uᵀ (U * Vᵀ), ← Matrix.mul_assoc Uᵀ U Vᵀ, hU, Matrix.one_mul]
    rw [transpose_smul, transpose_mul, transpose_transpose, smul_mul_smul_eq, ← sq, neg_sq,
      Real.sq_sqrt (div_pos hEH hm1_pos).le, Matrix.mul_assoc V Qᵀ (Q * Vᵀ),
      ← Matrix.mul_assoc Qᵀ Q Vᵀ, hQ, Matrix.one_mul, hCtC, smul_smul,
      show E_H / (((m : ℝ) - 1) * γ ^ 2) * γ ^ 2 = E_H / ((m : ℝ) - 1) by
        field_simp [hm1_pos.ne', show γ ≠ 0 from hγ_pos.ne']]
  · rw [hC_uv, transpose_smul, transpose_mul, transpose_transpose, smul_mul_smul_eq, smul_smul,
      Matrix.mul_assoc U Vᵀ (V * Qᵀ), ← Matrix.mul_assoc Vᵀ V Qᵀ, hV, Matrix.one_mul,
      mul_assoc γ, mul_neg, sqrt_div_mul_sqrt_div_cancel hEH hEW, neg_smul, neg_add_cancel]
  · rw [hC_uv, transpose_smul, transpose_mul, transpose_transpose, smul_mul_smul_eq, smul_smul,
      Matrix.mul_assoc Q Uᵀ (U * Vᵀ), ← Matrix.mul_assoc Uᵀ U Vᵀ, hU, Matrix.one_mul,
      mul_assoc γ, mul_neg, sqrt_div_mul_sqrt_div_cancel hEW hEH, mul_neg, neg_smul,
      mul_comm _ γ, add_neg_cancel]

/-- Optimal embeddings and structure for multi-block $2$-transitive group actions: unique
`IsAlphaSystemSol`, rank-`(m - 1)` SVD of `C = A - Y`, orthogonal-factor characterization of
global minimizers, Gram/logit products, and general simplex ETF structure. -/
theorem optimal_embeddings_multi_block_two_transitive {y : Fin nBlk → Fin m → ℝ}
    (hy_simp : ∀ b, Finset.univ.IsSimplexWeightOn (y b))
    (hy_nonunif : ∃ b, IsNonuniformDist (y b)) (hmd : m ≤ d) {E_W E_H : ℝ} (hEW : 0 < E_W)
    (hEH : 0 < E_H) (hnr : IsNonRealizable (multiBlockOrbitMatrixFin G enum y) E_W E_H d) :
    let w : Fin nBlk → ℝ := fun b ↦ (Fintype.card (G b) : ℝ)
    let n : ℕ := ∑ b : Fin nBlk, Fintype.card (G b); let Y := multiBlockOrbitMatrixFin G enum y
    (∃! α : Fin nBlk → Fin m → ℝ, IsAlphaSystemSol E_W E_H w y α) ∧
    ∀ α : Fin nBlk → Fin m → ℝ, IsAlphaSystemSol E_W E_H w y α →
      let C : Matrix (Fin m) (Fin n) ℝ := multiBlockOrbitMatrixFin G enum α - Y
      let γ : ℝ := gammaMulti w y α; let k : ℝ := Real.sqrt (E_W * E_H) / (((m : ℝ) - 1) * γ)
      0 < γ ∧ C.rank = m - 1 ∧
      (∃ (U : Matrix (Fin m) (Fin (m - 1)) ℝ) (V : Matrix (Fin n) (Fin (m - 1)) ℝ),
        Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧
        C = U * (γ • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ)) * Vᵀ) ∧
      (∀ (U : Matrix (Fin m) (Fin (m - 1)) ℝ) (V : Matrix (Fin n) (Fin (m - 1)) ℝ),
        Uᵀ * U = 1 → Vᵀ * V = 1 → C = U * (γ • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ)) * Vᵀ →
        ∀ (WStar : Matrix (Fin m) (Fin d) ℝ) (HStar : Matrix (Fin d) (Fin n) ℝ),
          IsGlobalMinimizer Y E_W E_H WStar HStar ↔ ∃ Q : Matrix (Fin d) (Fin (m - 1)) ℝ,
            Qᵀ * Q = 1 ∧ WStar = Real.sqrt (E_W / ((m : ℝ) - 1)) • (U * Qᵀ) ∧
              HStar = -Real.sqrt (E_H / ((m : ℝ) - 1)) • (Q * Vᵀ)) ∧
      (∀ (WStar : Matrix (Fin m) (Fin d) ℝ) (HStar : Matrix (Fin d) (Fin n) ℝ),
        IsGlobalMinimizer Y E_W E_H WStar HStar →
          WStar * WStarᵀ =
            (E_W / ((m : ℝ) - 1)) • (1 - (m : ℝ)⁻¹ • allOnesMatrix (Fin m) (Fin m)) ∧
          HStarᵀ * HStar = (E_H / (((m : ℝ) - 1) * γ ^ 2)) • (Cᵀ * C) ∧
          WStar * HStar = -k • C ∧ IsGeneralSimplexETF WStar) := by
  intro w n Y; obtain ⟨b₀, hb₀⟩ := hy_nonunif; have hm := two_le_of_isNonuniformDist hb₀
  have hw (b) : 0 < w b :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) (le_card_of_two_pretransitive hm))
  obtain ⟨αStar, ⟨hsolStar, _⟩, _⟩ :=
    exists_unique_isAlphaSystemSol_of_isNonRealizable G enum b₀.pos hm hmd hEW hEH hy_simp hnr
  refine ⟨⟨αStar, hsolStar, fun α hsol ↦ eq_of_isAlphaSystemSol hm hw hsol hsolStar⟩,
    fun α hsol ↦ ?_⟩
  obtain ⟨_, _, _, _, hα_mem, _, hne, hγ_pos⟩ := alphaSol_setup G hb₀ hsol
  obtain ⟨_, _, _, _, _, hrank, U, V, hU, hV, _, _, hC⟩ :=
    exists_compatible_svd_multiBlock_diff G enum hm hy_simp hα_mem hne
  refine ⟨hγ_pos, hrank, ⟨U, V, hU, hV, hC⟩, fun U' V' hU' hV' hC' WStar HStar ↦
    isGlobalMinimizer_iff_exists_orth_factor_multiBlock G enum hy_simp ⟨b₀, hb₀⟩ hmd hEW hEH
      hsol hU' hV' hC' WStar HStar, fun WStar HStar hmin ↦ ?_⟩
  obtain ⟨hWW, hHH, hWH, hetf, _, _⟩ := products_and_kkt_of_isGlobalMinimizer_multiBlock G enum
    hy_simp ⟨b₀, hb₀⟩ hmd hEW hEH hsol hmin
  exact ⟨hWW, hHH, hWH, hetf⟩
end MultiBlockTwoTransitive

/-- Concrete two-block `m = 3, d = 3` non-vacuity witness on `Equiv.Perm (Fin 3)` combining an
active nonuniform block `![2/3, 1/3, 0]` and a passive uniform block `![1/3, 1/3, 1/3]`. -/
theorem multiBlockTwoTransitive_fin3_witness :
    let G : Fin 2 → Type := fun _ ↦ Equiv.Perm (Fin 3)
    let enum : ∀ b : Fin 2, Fin (Fintype.card (G b)) ≃ G b :=
      fun _ ↦ (Fintype.equivFin (Equiv.Perm (Fin 3))).symm
    let y : Fin 2 → Fin 3 → ℝ := ![ ![(2 : ℝ) / 3, 1 / 3, 0], ![(1 : ℝ) / 3, 1 / 3, 1 / 3] ]
    let w : Fin 2 → ℝ := fun b ↦ (Fintype.card (G b) : ℝ)
    let n : ℕ := ∑ b : Fin 2, Fintype.card (G b); let Y := multiBlockOrbitMatrixFin G enum y
    (∀ b : Fin 2, Finset.univ.IsSimplexWeightOn (y b)) ∧
      (∃ b : Fin 2, IsNonuniformDist (y b)) ∧ IsNonRealizable Y 1 1 3 ∧
      ∃ (α : Fin 2 → Fin 3 → ℝ) (WStar : Matrix (Fin 3) (Fin 3) ℝ)
        (HStar : Matrix (Fin 3) (Fin n) ℝ),
        IsAlphaSystemSol 1 1 w y α ∧ IsGlobalMinimizer Y 1 1 WStar HStar ∧
        IsGeneralSimplexETF WStar ∧
        WStar * WStarᵀ = ((1 : ℝ) / ((3 : ℝ) - 1)) •
          (1 - (3 : ℝ)⁻¹ • allOnesMatrix (Fin 3) (Fin 3)) ∧
        WStar * HStar = -(Real.sqrt (1 * 1) / (((3 : ℝ) - 1) * gammaMulti w y α)) •
          (multiBlockOrbitMatrixFin G enum α - Y) := by
  intro G enum y w n Y
  have hy_simp : ∀ b : Fin 2, Finset.univ.IsSimplexWeightOn (y b) := fun b ↦ by
    fin_cases b <;>
      exact ⟨fun i _ ↦ by fin_cases i <;> norm_num [y], by norm_num [y, Fin.sum_univ_three]⟩
  have hy_nonunif : ∃ b : Fin 2, IsNonuniformDist (y b) := ⟨0, hy_simp 0, 0, 2, by norm_num [y]⟩
  have hnr : IsNonRealizable Y 1 1 3 := by
    refine isNonRealizable_of_exists_entry_le_zero ⟨2, finSigmaFinEquiv ⟨0, (enum 0).symm 1⟩, ?_⟩
      1 1 3; simp [Y, multiBlockOrbitMatrixFin_apply, permActionVec_apply, y]
  obtain ⟨⟨α, hsol, _⟩, hmain⟩ := @optimal_embeddings_multi_block_two_transitive 2 3 3 G _ _ _
    (fun _ ↦ Equiv.Perm.isMultiplyPretransitive (Fin 3) 2) enum y hy_simp hy_nonunif le_rfl 1 1
    zero_lt_one zero_lt_one hnr
  obtain ⟨_, _, ⟨U, V, hU, hV, hC⟩, hiff, hprod⟩ := hmain α hsol
  let Q := (1 : Matrix (Fin 3) (Fin 3) ℝ).submatrix id (Fin.castLE (by decide : 2 ≤ 3))
  let WStar := Real.sqrt (1 / ((3 : ℝ) - 1)) • (U * Qᵀ)
  let HStar := -Real.sqrt (1 / ((3 : ℝ) - 1)) • (Q * Vᵀ)
  have hmin := (hiff U V hU hV hC WStar HStar).mpr
    ⟨Q, submatrix_one_transpose_mul_self (by decide : 2 ≤ 3), rfl, rfl⟩
  obtain ⟨hWW, _, hWH, hetf⟩ := hprod WStar HStar hmin
  exact ⟨hy_simp, hy_nonunif, hnr, α, WStar, HStar, hsol, hmin, hetf, hWW, hWH⟩

end Papers.arxiv_2605_12756
