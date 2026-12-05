module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianchao Xiu, Shenghao Sun, Xinrong Li,
   Jiyuan Tao, "Heaviside Low-Rank Support Matrix Machine", arXiv:2603.00491 (v1),
   https://arxiv.org/abs/2603.00491. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BestApproximation
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Papers.arxiv_2603_00491.Defs
import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
import TauCeti.LinearAlgebra.Matrix.Rank.Closed

/-!
# Rank-Constrained Frobenius Metric Projection for HL-SMM (`arXiv:2603.00491v1`)

Lemma 1 (`\label{sec2}`, lines 329–343) of Xiu, Sun, Li, and Tao (`arXiv:2603.00491v1`):
Mirsky–Eckart–Young characterization, SVD truncation image, and uniqueness on $\mathcal{R}$.

## Main declarations

- `Papers.«arxiv-2603.00491».rankConstraintProjSet_eq_metricProjSet`,
  `Papers.«arxiv-2603.00491».mem_rankConstraintProjSet_iff_rank_le_and_matrixFrobNorm_sq_eq`.
- `Papers.«arxiv-2603.00491».svdTruncate_eval_mem_rankConstraintProjSet`,
  `Papers.«arxiv-2603.00491».truncatedSVD_mem_rankConstraintProjSet`,
  `Papers.«arxiv-2603.00491».bestRankApprox_mem_rankConstraintProjSet`,
  `Papers.«arxiv-2603.00491».rankConstraintProjSet_nonempty`,
  `Papers.«arxiv-2603.00491».rankConstraintProjSet_eq_image_svdTruncate`.
- `Papers.«arxiv-2603.00491».rankConstraintProjSet_eq_singleton_self_of_rthSingularValue_eq_zero`,
  `Papers.«arxiv-2603.00491».subsingleton_rankConstraintProjSet_of_rthSingularValue_eq_zero`,
  `Papers.«arxiv-2603.00491».subsingleton_rankConstraintProjSet_of_rthSingularValue_lt`,
  `Papers.«arxiv-2603.00491».existsUnique_mem_rankConstraintProjSet_of_rthSingularValue_lt`,
  `Papers.«arxiv-2603.00491».existsUnique_mem_rankConstraintProjSet_of_rthSingularValue_eq_zero`.
-/

@[expose] public section
namespace Papers.arxiv_2603_00491
open Set
open scoped InnerProductSpace Matrix
/-! ### Projection onto the Rank Constraint Set $\mathcal{R}$ (Lemma 1) -/
section RankProjection
/-- Bridge from `rankConstraintProjSet` to `NormedSpace.metricProjSet`. -/
theorem rankConstraintProjSet_eq_metricProjSet {p q : ℕ} (r : ℕ) (W : Matrix (Fin p) (Fin q) ℝ) :
    rankConstraintProjSet r W = (open scoped Matrix.Norms.Frobenius in
      NormedSpace.metricProjSet (rankConstraintSet p q r) W) := by
  open scoped Matrix.Norms.Frobenius in
  ext Y; have hne : (rankConstraintSet p q r).Nonempty := ⟨0, zero_mem_rankConstraintSet p q r⟩
  rw [mem_rankConstraintProjSet_iff, NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le hne]
  refine and_congr_right fun _ ↦ forall₂_congr fun Z _ ↦ ?_
  rw [Matrix.matrixFrobNorm_eq_frobenius_norm, Matrix.matrixFrobNorm_eq_frobenius_norm,
    ← norm_sub_rev W Y, ← norm_sub_rev W Z]
/-- For `D.IsFullSVD W`, `svdTruncate r D` is a full SVD of `(svdTruncate r D).eval`. -/
theorem isFullSVD_svdTruncate_eval {p q : ℕ} (r : ℕ) {D : Matrix.FullSVD p q}
    {W : Matrix (Fin p) (Fin q) ℝ} (hD : D.IsFullSVD W) :
    (svdTruncate r D).IsFullSVD (svdTruncate r D).eval := by
  rw [Matrix.FullSVD.isFullSVD_def] at hD ⊢; rcases hD with ⟨hU, hV, hs, hanti, -⟩
  refine ⟨hU, hV, fun i ↦ by rw [svdTruncate_s]; by_cases hi : (i : ℕ) < r <;> simp [hi, hs i],
    fun i j hij ↦ ?_, rfl⟩; rw [svdTruncate_s, svdTruncate_s]; split_ifs with hjr hir
  · exact hanti hij
  · exact absurd (lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hij) hjr) hir
  · exact hs i
  · exact le_rfl
/-- For `D.IsFullSVD W`, `(svdTruncate r D).eval` has rank at most $r$. -/
theorem rank_svdTruncate_eval_le {p q : ℕ} (r : ℕ) {D : Matrix.FullSVD p q}
    {W : Matrix (Fin p) (Fin q) ℝ} (hD : D.IsFullSVD W) : ((svdTruncate r D).eval).rank ≤ r := by
  rw [← (isFullSVD_svdTruncate_eval r hD).toOrderedThinSVD.card_pos_eq_rank]
  refine ((Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩).trans_eq
    Fin.card_filter_val_lt).trans (min_le_right _ _)
  by_contra hge; exact (Finset.mem_filter.mp hi).2.ne'
    (by rw [Matrix.FullSVD.toThin_s, svdTruncate_s, ite_eq_right hge])
private lemma matrixFrobNorm_fullSVD_mask_sub_sq {p q : ℕ} {D : Matrix.FullSVD p q}
    (hU : D.U ∈ Matrix.orthogonalGroup (Fin p) ℝ) (hV : D.V ∈ Matrix.orthogonalGroup (Fin q) ℝ)
    (hs : ∀ k, 0 ≤ D.s k) (sel : Fin (min p q) → Prop) [DecidablePred sel] :
    Matrix.matrixFrobNorm
        ((⟨D.U, fun k ↦ if sel k then D.s k else 0, D.V⟩ : Matrix.FullSVD p q).eval - D.eval) ^ 2 =
      ∑ k : Fin (min p q), (if sel k then 0 else D.s k) ^ 2 := by
  have hD0 : (⟨D.U, fun _ ↦ 0, D.V⟩ : Matrix.FullSVD p q).IsFullSVD
      (⟨D.U, fun _ ↦ 0, D.V⟩ : Matrix.FullSVD p q).eval :=
    ⟨hU, hV, fun _ ↦ le_rfl, antitone_const, rfl⟩
  let Dtail : Matrix.CompactSVD p q (min p q) :=
    ⟨D.toThin.U, fun k ↦ if sel k then 0 else D.s k, D.toThin.V⟩
  have htail : Dtail.IsCompactSVD
      (D.eval - (⟨D.U, fun k ↦ if sel k then D.s k else 0, D.V⟩ : Matrix.FullSVD p q).eval) := by
    refine ⟨hD0.toOrderedThinSVD.1.1, hD0.toOrderedThinSVD.1.2.1,
      fun k ↦ by dsimp [Dtail]; by_cases hk : sel k <;> simp [hk, hs k], ?_⟩
    rw [← Matrix.FullSVD.toThin_eval D,
      ← Matrix.FullSVD.toThin_eval ⟨D.U, fun k ↦ if sel k then D.s k else 0, D.V⟩]
    ext i j; simp only [Matrix.sub_apply, Matrix.CompactSVD.eval_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp [Dtail]; by_cases hk : sel k <;> simp [hk]
  rw [← neg_sub D.eval _, Matrix.matrixFrobNorm_neg, Matrix.matrixFrobNorm_sq]
  simp_rw [Real.norm_eq_abs, sq_abs]; exact htail.sum_sq_eq_sum_sq_entries.symm
/-- Squared Frobenius error of `(svdTruncate r D).eval` is $\sum_{j \ge r} \sigma_j(W)^2$. -/
theorem matrixFrobNorm_svdTruncate_eval_sub_sq {p q : ℕ} (r : ℕ) {D : Matrix.FullSVD p q}
    {W : Matrix (Fin p) (Fin q) ℝ} (hD : D.IsFullSVD W) :
    Matrix.matrixFrobNorm ((svdTruncate r D).eval - W) ^ 2 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (min q p) ↦ r ≤ (j : ℕ)),
        (W.toEuclideanLin.singularValues j) ^ 2 := by
  rcases (Matrix.FullSVD.isFullSVD_def D W).mp hD with ⟨hU, hV, hs, -, hWeval⟩
  conv_lhs => rw [hWeval]
  rw [svdTruncate_def,
    matrixFrobNorm_fullSVD_mask_sub_sq hU hV hs (fun k ↦ (k : ℕ) < r), Finset.sum_filter]
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans
    (Finset.sum_equiv (finCongr (min_comm p q)) (fun _ ↦ by simp) (fun _ _ ↦ rfl))
  rw [hD.singularValues_eq k]; by_cases hk : (k : ℕ) < r <;> simp [hk, not_le.mpr, not_lt.mp]
private lemma sum_filter_singularValues_card_fin {p q r : ℕ} (W : Matrix (Fin p) (Fin q) ℝ) :
    ∑ j ∈ Finset.univ.filter
        (fun j : Fin (min (Fintype.card (Fin q)) (Fintype.card (Fin p))) ↦ r ≤ (j : ℕ)),
        (W.toEuclideanLin.singularValues j) ^ 2 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (min q p) ↦ r ≤ (j : ℕ)),
        (W.toEuclideanLin.singularValues j) ^ 2 :=
  Finset.sum_equiv (finCongr (by rw [Fintype.card_fin, Fintype.card_fin]))
    (fun _ ↦ by simp) (fun _ _ ↦ rfl)
/-- Mirsky–Eckart–Young optimality characterization of `rankConstraintProjSet r W`. -/
theorem mem_rankConstraintProjSet_iff_rank_le_and_matrixFrobNorm_sq_eq {p q : ℕ} (r : ℕ)
    (W Y : Matrix (Fin p) (Fin q) ℝ) :
    Y ∈ rankConstraintProjSet r W ↔ Y.rank ≤ r ∧ Matrix.matrixFrobNorm (Y - W) ^ 2 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (min q p) ↦ r ≤ (j : ℕ)),
        (W.toEuclideanLin.singularValues j) ^ 2 := by
  have hD := Matrix.isFullSVD_canonicalFullSVD W
  have hlower (Z : Matrix (Fin p) (Fin q) ℝ) (hZ : Z.rank ≤ r) :
      ∑ j ∈ Finset.univ.filter (fun j : Fin (min q p) ↦ r ≤ (j : ℕ)),
        (W.toEuclideanLin.singularValues j) ^ 2 ≤ Matrix.matrixFrobNorm (Z - W) ^ 2 := by
    open scoped Matrix.Norms.Frobenius in
    rw [← sum_filter_singularValues_card_fin, ← neg_sub W Z, Matrix.matrixFrobNorm_neg,
      Matrix.matrixFrobNorm_eq_frobenius_norm]
    exact W.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le hZ
  rw [mem_rankConstraintProjSet_iff, mem_rankConstraintSet_iff]
  refine ⟨fun ⟨hYrk, hmin⟩ ↦ ⟨hYrk, le_antisymm ?_ (hlower Y hYrk)⟩, fun ⟨hYrk, hYsq⟩ ↦ ⟨hYrk,
    fun Z hZ ↦ (sq_le_sq₀ (Matrix.matrixFrobNorm_nonneg _) (Matrix.matrixFrobNorm_nonneg _)).mp
      (hYsq ▸ hlower Z hZ)⟩⟩
  rw [← matrixFrobNorm_svdTruncate_eval_sub_sq r hD]
  exact pow_le_pow_left₀ (Matrix.matrixFrobNorm_nonneg _)
    (hmin _ (rank_svdTruncate_eval_le r hD)) 2
/-- `(svdTruncate r D).eval` belongs to `rankConstraintProjSet r W` whenever `D.IsFullSVD W`. -/
theorem svdTruncate_eval_mem_rankConstraintProjSet {p q : ℕ} (r : ℕ) {D : Matrix.FullSVD p q}
    {W : Matrix (Fin p) (Fin q) ℝ} (hD : D.IsFullSVD W) :
    (svdTruncate r D).eval ∈ rankConstraintProjSet r W :=
  (mem_rankConstraintProjSet_iff_rank_le_and_matrixFrobNorm_sq_eq r W _).mpr
    ⟨rank_svdTruncate_eval_le r hD, matrixFrobNorm_svdTruncate_eval_sub_sq r hD⟩
/-- `W.truncatedSVD r` belongs to `rankConstraintProjSet r W`. -/
theorem truncatedSVD_mem_rankConstraintProjSet {p q : ℕ} (r : ℕ) (W : Matrix (Fin p) (Fin q) ℝ) :
    W.truncatedSVD r ∈ rankConstraintProjSet r W := by
  open scoped Matrix.Norms.Frobenius in
  rw [mem_rankConstraintProjSet_iff_rank_le_and_matrixFrobNorm_sq_eq,
    ← sum_filter_singularValues_card_fin, ← neg_sub W (W.truncatedSVD r),
    Matrix.matrixFrobNorm_neg, Matrix.matrixFrobNorm_eq_frobenius_norm]
  exact ⟨W.rank_truncatedSVD_le r, W.frobenius_norm_sub_truncatedSVD_sq r⟩
/-- `Matrix.bestRankApprox r W` belongs to `rankConstraintProjSet r W`. -/
theorem bestRankApprox_mem_rankConstraintProjSet {p q : ℕ} (r : ℕ) (W : Matrix (Fin p) (Fin q) ℝ) :
    Matrix.bestRankApprox r W ∈ rankConstraintProjSet r W :=
  (mem_rankConstraintProjSet_iff_rank_le_and_matrixFrobNorm_sq_eq r W _).mpr
    ⟨Matrix.rank_bestRankApprox_le r W,
      (sum_filter_singularValues_card_fin W).symm ▸ Matrix.matrixFrobNorm_bestRankApprox_sub_sq r W⟩
/-- The Frobenius metric projection set `rankConstraintProjSet r W` is always nonempty. -/
theorem rankConstraintProjSet_nonempty {p q : ℕ} (r : ℕ) (W : Matrix (Fin p) (Fin q) ℝ) :
    (rankConstraintProjSet r W).Nonempty :=
  ⟨(svdTruncate r (Matrix.canonicalFullSVD W)).eval,
    svdTruncate_eval_mem_rankConstraintProjSet r (Matrix.isFullSVD_canonicalFullSVD W)⟩
private def truncDiag (n r : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n ↦ if (i : ℕ) < r then 1 else 0
private lemma truncDiag_transpose (n r : ℕ) : (truncDiag n r)ᵀ = truncDiag n r :=
  Matrix.diagonal_transpose _
private lemma truncDiag_mul_self (n r : ℕ) : truncDiag n r * truncDiag n r = truncDiag n r := by
  rw [truncDiag, Matrix.diagonal_mul_diagonal]; congr 1; ext i; split_ifs <;> ring
private lemma rank_truncDiag_le (n r : ℕ) : (truncDiag n r).rank ≤ r := by
  let L : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun i k ↦ if i.1 = k.1 then 1 else 0
  let R : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun k j ↦ if k.1 = j.1 then 1 else 0
  have hLR : truncDiag n r = L * R := by
    ext i j; simp only [truncDiag, Matrix.diagonal_apply, L, R, Matrix.mul_apply, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; by_cases hi : (i : ℕ) < r
      · rw [ite_eq_left rfl, ite_eq_left hi, Fintype.sum_eq_single ⟨i.1, hi⟩
          (fun k hk ↦ by simp [show i.1 ≠ k.1 from fun h ↦ hk (Fin.ext h.symm)])]; simp
      · rw [ite_eq_left rfl, ite_eq_right hi]
        exact (Finset.sum_eq_zero fun (k : Fin r) _ ↦ by simp [show i.1 ≠ k.1 by omega]).symm
    · rw [ite_eq_right hij]; exact (Finset.sum_eq_zero fun (k : Fin r) _ ↦ by
        by_cases hik : i.1 = k.1 <;> simp_all [Fin.ext_iff]).symm
  rw [hLR]; exact (Matrix.rank_mul_le_left L R).trans
    ((Matrix.rank_le_card_width (A := L)).trans_eq (Fintype.card_fin r))
private lemma fullSVD_s_eq_zero_iff_rank_le {p q : ℕ} {D : Matrix.FullSVD p q}
    {W : Matrix (Fin p) (Fin q) ℝ} (hD : D.IsFullSVD W) (k : Fin (min p q)) :
    D.s k = 0 ↔ W.rank ≤ (k : ℕ) := by
  have hnonneg : 0 ≤ D.s k := ((Matrix.FullSVD.isFullSVD_def D W).mp hD).2.2.1 k
  rw [← not_lt, ← hD.toOrderedThinSVD.singularValues_pos_iff_lt_rank k, Matrix.FullSVD.toThin_s]
  exact ⟨fun h0 ↦ by rw [h0]; exact lt_irrefl 0, fun hnot ↦ le_antisymm (not_lt.mp hnot) hnonneg⟩
private lemma svdTruncate_eq_self_of_rank_le {p q r : ℕ} {D : Matrix.FullSVD p q}
    {W : Matrix (Fin p) (Fin q) ℝ} (hD : D.IsFullSVD W) (hW : W.rank ≤ r) :
    svdTruncate r D = D := by
  ext i j
  · rfl
  · rw [svdTruncate_s]; exact ite_eq_left_iff.mpr fun hge ↦
      ((fullSVD_s_eq_zero_iff_rank_le hD i).mpr (hW.trans (not_lt.mp hge))).symm
  · rfl
private lemma svdTruncate_sigmaMatrix_eq_truncDiag_mul {p q : ℕ} (r : ℕ) (D : Matrix.FullSVD p q) :
    (svdTruncate r D).sigmaMatrix = truncDiag p r * D.sigmaMatrix := by
  ext i j; simp only [truncDiag, Matrix.diagonal_mul, Matrix.FullSVD.sigmaMatrix_apply,
    svdTruncate_s]; by_cases hij : i.1 = j.1 <;> by_cases hr : (i : ℕ) < r <;> simp_all
private lemma svdTruncate_sigmaMatrix_eq_mul_truncDiag {p q : ℕ} (r : ℕ) (D : Matrix.FullSVD p q) :
    (svdTruncate r D).sigmaMatrix = D.sigmaMatrix * truncDiag q r := by
  ext i j; simp only [truncDiag, Matrix.mul_diagonal, Matrix.FullSVD.sigmaMatrix_apply,
    svdTruncate_s]; by_cases hij : i.1 = j.1 <;> by_cases hr : (j : ℕ) < r <;> simp_all
private lemma rank_single_le_one {p q : ℕ} (i : Fin p) (j : Fin q) (c : ℝ) :
    (Matrix.single i j c).rank ≤ 1 := by
  have hLR : Matrix.single i j c = (Matrix.of fun a (_ : Fin 1) ↦ if i = a then c else 0) *
      Matrix.of fun (_ : Fin 1) b ↦ if j = b then (1 : ℝ) else 0 := by
    ext a b; rw [Matrix.single, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_one]
    by_cases ha : i = a <;> by_cases hb : j = b <;> simp [ha, hb]
  rw [hLR]; exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_le_card_width (A := _)).trans_eq (Fintype.card_fin 1))
open scoped Matrix.Norms.Frobenius in
private lemma frobenius_inner_eq_zero_of_mem_innerFrechetNormalCone {p q r : ℕ}
    {W G E : Matrix (Fin p) (Fin q) ℝ}
    (hG : G ∈ VariationalAnalysis.innerFrechetNormalCone (rankConstraintSet p q r) W)
    (hE : ∀ t : ℝ, (W + t • E).rank ≤ r) : ⟪G, E⟫_ℝ = 0 := by
  have hsmul (c : ℝ) : ⟪G, c • E⟫_ℝ = c * ⟪G, E⟫_ℝ := by
    simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum, mul_left_comm]
  rcases eq_or_ne E 0 with rfl | hE0
  · exact inner_zero_right G
  · have hEnorm : 0 < ‖E‖ := norm_pos_iff.mpr hE0
    rcases VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos.mp hG with ⟨_, hball⟩
    refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _))
    rw [zero_add]
    obtain ⟨δ, hδ, hδ_ineq⟩ := hball (ε / ‖E‖) (div_pos hε hEnorm); let t : ℝ := δ / (2 * ‖E‖)
    have ht : 0 < t := div_pos hδ (by positivity)
    have htnorm : ‖t • E‖ < δ := (show ‖t • E‖ = δ / 2 by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]; dsimp [t]; field_simp [hEnorm.ne']) ▸
      half_lt_self hδ
    have hpos := hδ_ineq (W + t • E) (hE t) (by simpa only [add_sub_cancel_left] using htnorm)
    have hneg := hδ_ineq (W + (-t) • E) (hE (-t))
      (by simpa only [add_sub_cancel_left, neg_smul, norm_neg] using htnorm)
    rw [add_sub_cancel_left, hsmul, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hpos
    rw [add_sub_cancel_left, hsmul, norm_smul, Real.norm_eq_abs,
      abs_of_neg (neg_lt_zero.mpr ht), neg_neg] at hneg
    rw [show (ε / ‖E‖) * (t * ‖E‖) = t * ε by field_simp [hEnorm.ne']] at hpos hneg
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
open scoped Matrix.Norms.Frobenius in
private lemma eq_zero_of_mem_innerFrechetNormalCone_of_rank_lt {p q r : ℕ}
    {W G : Matrix (Fin p) (Fin q) ℝ} (hW : W.rank < r)
    (hG : G ∈ VariationalAnalysis.innerFrechetNormalCone (rankConstraintSet p q r) W) : G = 0 := by
  ext i j; have hinner := frobenius_inner_eq_zero_of_mem_innerFrechetNormalCone hG
      (E := Matrix.single i j (1 : ℝ)) fun t ↦ by
    have hsingle : t • Matrix.single i j (1 : ℝ) = Matrix.single i j t := by
      ext a b; simp [Matrix.single]
    exact (Matrix.rank_add_le _ _).trans
      ((Nat.add_le_add_left (hsingle ▸ rank_single_le_one i j t) _).trans hW)
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Fintype.sum_eq_single i (fun a ha ↦
    Finset.sum_eq_zero fun b _ ↦ by simp [Matrix.single, Ne.symm ha]), Fintype.sum_eq_single j
    (fun b hb ↦ by simp [Matrix.single, Ne.symm hb])] at hinner; simpa [Matrix.single] using hinner
open scoped Matrix.Norms.Frobenius in
private lemma mul_eq_zero_of_mem_innerFrechetNormalCone_of_rank_le {p q r : ℕ}
    {D : Matrix.FullSVD p q} {W G : Matrix (Fin p) (Fin q) ℝ} (hD : D.IsFullSVD W)
    (hW : W.rank ≤ r)
    (hG : G ∈ VariationalAnalysis.innerFrechetNormalCone (rankConstraintSet p q r) W)
    (i : Fin p) (j : Fin q) (hij : (i : ℕ) < r ∨ (j : ℕ) < r) : (D.Uᵀ * G * D.V) i j = 0 := by
  have hWeval : W = D.eval := ((Matrix.FullSVD.isFullSVD_def D W).mp hD).2.2.2.2
  let E : Matrix (Fin p) (Fin q) ℝ := D.U * Matrix.single i j (1 : ℝ) * D.Vᵀ
  have hinner := frobenius_inner_eq_zero_of_mem_innerFrechetNormalCone hG (E := E) fun t ↦ ?_
  · have htr : ⟪G, E⟫_ℝ = (D.Uᵀ * G * D.V) i j := by
      rw [Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [Matrix.mul_apply, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hEab : E a b = D.U a i * D.V b j := by
        dsimp [E]; rw [Matrix.mul_apply, Fintype.sum_eq_single j]
        · rw [Matrix.transpose_apply, Matrix.mul_apply, Fintype.sum_eq_single i]
          · simp [Matrix.single]
          · intro x hx; simp [Matrix.single, Ne.symm hx]
        · intro y hy; rw [Matrix.mul_apply]; exact mul_eq_zero_of_left
            (Finset.sum_eq_zero fun x _ ↦ by simp [Matrix.single, Ne.symm hy]) _
      rw [hEab, Matrix.transpose_apply]; ring
    exact htr ▸ hinner
  · let S : Matrix (Fin p) (Fin q) ℝ := D.sigmaMatrix + t • Matrix.single i j (1 : ℝ)
    rw [show W + t • E = D.U * S * D.Vᵀ by dsimp [E, S]; rw [hWeval, Matrix.FullSVD.eval_def,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]]
    refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans ?_)
    rcases hij with hi | hj
    · have hS : truncDiag p r * S = S := by
        dsimp [S]; rw [Matrix.mul_add, ← svdTruncate_sigmaMatrix_eq_truncDiag_mul,
          svdTruncate_eq_self_of_rank_le hD hW, Matrix.mul_smul]; congr 2; ext a b
        rw [truncDiag, Matrix.diagonal_mul, Matrix.single, Matrix.of_apply]
        by_cases hab : i = a ∧ j = b
        · rcases hab with ⟨rfl, rfl⟩; simp [hi]
        · simp [hab]
      exact hS ▸ (Matrix.rank_mul_le_left _ _).trans (rank_truncDiag_le p r)
    · have hS : S * truncDiag q r = S := by
        dsimp [S]; rw [Matrix.add_mul, ← svdTruncate_sigmaMatrix_eq_mul_truncDiag,
          svdTruncate_eq_self_of_rank_le hD hW, Matrix.smul_mul]; congr 2; ext a b
        rw [truncDiag, Matrix.mul_diagonal, Matrix.single, Matrix.of_apply]
        by_cases hab : i = a ∧ j = b
        · rcases hab with ⟨rfl, rfl⟩; simp [hj]
        · simp [hab]
      exact hS ▸ (Matrix.rank_mul_le_right _ _).trans (rank_truncDiag_le q r)
private def blockEmbed {p q r : ℕ} (M : Matrix (Fin (p - r)) (Fin (q - r)) ℝ) :
    Matrix (Fin p) (Fin q) ℝ :=
  Matrix.of fun i j ↦ if hi : (i : ℕ) < r then 0 else if hj : (j : ℕ) < r then 0
    else M ⟨(i : ℕ) - r, by omega⟩ ⟨(j : ℕ) - r, by omega⟩
private lemma blockEmbed_transpose {p q r : ℕ} (M : Matrix (Fin (p - r)) (Fin (q - r)) ℝ) :
    (blockEmbed M)ᵀ = blockEmbed Mᵀ := by
  ext i j; simp only [blockEmbed, Matrix.transpose_apply, Matrix.of_apply]
  by_cases hi : (i : ℕ) < r <;> by_cases hj : (j : ℕ) < r <;> simp [hi, hj]
private lemma truncDiag_mul_blockEmbed {p q r : ℕ} (M : Matrix (Fin (p - r)) (Fin (q - r)) ℝ) :
    truncDiag p r * blockEmbed M = 0 := by
  ext i j; rw [truncDiag, Matrix.diagonal_mul]; by_cases hi : (i : ℕ) < r <;> simp [blockEmbed, hi]
private lemma blockEmbed_mul_truncDiag {p q r : ℕ} (M : Matrix (Fin (p - r)) (Fin (q - r)) ℝ) :
    blockEmbed M * truncDiag q r = 0 := by
  rw [← Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_zero, truncDiag_transpose,
    blockEmbed_transpose, truncDiag_mul_blockEmbed]
private lemma blockEmbed_mul {m n k r : ℕ} (hr : r ≤ n)
    (A : Matrix (Fin (m - r)) (Fin (n - r)) ℝ) (B : Matrix (Fin (n - r)) (Fin (k - r)) ℝ) :
    blockEmbed A * blockEmbed B = blockEmbed (A * B) := by
  ext i j; rw [Matrix.mul_apply]; by_cases hi : (i : ℕ) < r; · simp [blockEmbed, hi]
  · by_cases hj : (j : ℕ) < r
    · simp only [blockEmbed, Matrix.of_apply, dite_eq_right hi, dite_eq_left hj]
      exact Finset.sum_eq_zero fun l _ ↦ by by_cases hl : (l : ℕ) < r <;> simp [hl]
    · simp only [blockEmbed, Matrix.of_apply, dite_eq_right hi, dite_eq_right hj, Matrix.mul_apply]
      let f : Fin (n - r) ↪ Fin n :=
        ⟨fun l ↦ ⟨r + l.1, by omega⟩, fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map f))]
      · rw [Finset.sum_map]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hf : ((f l : Fin n) : ℕ) = r + l.1 := rfl
        have hnl : ¬ ((f l : Fin n) : ℕ) < r := by omega
        rw [dite_eq_right hnl, dite_eq_right hnl, show
          (⟨((f l : Fin n) : ℕ) - r, by omega⟩ : Fin (n - r)) = l from Fin.ext (by dsimp; omega)]
      · intro l _ hl; have hlr : (l : ℕ) < r := by
          by_contra hge; exact hl (Finset.mem_map.mpr ⟨⟨(l : ℕ) - r, by omega⟩, Finset.mem_univ _,
            Fin.ext (show r + ((l : ℕ) - r) = (l : ℕ) by omega)⟩)
        rw [dite_eq_left hlr, zero_mul]
private def blockDiagOrth {n r : ℕ} (Q : Matrix (Fin (n - r)) (Fin (n - r)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := truncDiag n r + blockEmbed Q
private lemma blockDiagOrth_mem_orthogonalGroup {n r : ℕ} (hr : r ≤ n)
    {Q : Matrix (Fin (n - r)) (Fin (n - r)) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n - r)) ℝ) :
    blockDiagOrth Q ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff'] at hQ ⊢
  have htr : (blockDiagOrth Q)ᵀ = blockDiagOrth Qᵀ := by
    rw [blockDiagOrth, blockDiagOrth, Matrix.transpose_add, truncDiag_transpose,
      blockEmbed_transpose]
  have hmul : blockDiagOrth Qᵀ * blockDiagOrth Q = blockDiagOrth (Qᵀ * Q) := by
    rw [blockDiagOrth, blockDiagOrth, blockDiagOrth, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, truncDiag_mul_self, truncDiag_mul_blockEmbed, blockEmbed_mul_truncDiag,
      blockEmbed_mul hr, add_zero, zero_add]
  rw [htr, hmul, hQ]; ext i j; simp only [blockDiagOrth, truncDiag, blockEmbed, Matrix.add_apply,
    Matrix.diagonal_apply, Matrix.of_apply, Matrix.one_apply]; by_cases hij : i = j
  · subst hij; by_cases hi : (i : ℕ) < r <;> simp [hi]
  · by_cases hi : (i : ℕ) < r
    · simp [hi, hij]
    · by_cases hj : (j : ℕ) < r
      · simp [hi, hj, hij]
      · simp [hi, hj, hij, show (i : ℕ) - r ≠ (j : ℕ) - r by have := Fin.ext_iff.not.mp hij; omega]
private lemma blockDiagOrth_mul_truncDiag {n r : ℕ} (Q : Matrix (Fin (n - r)) (Fin (n - r)) ℝ) :
    blockDiagOrth Q * truncDiag n r = truncDiag n r := by
  rw [blockDiagOrth, Matrix.add_mul, truncDiag_mul_self, blockEmbed_mul_truncDiag, add_zero]
private lemma svd_swap_boundary_le {p q r : ℕ} {D : Matrix.FullSVD p q}
    {W Y : Matrix (Fin p) (Fin q) ℝ} (hDU : D.U ∈ Matrix.orthogonalGroup (Fin p) ℝ)
    (hDV : D.V ∈ Matrix.orthogonalGroup (Fin q) ℝ) (hDs : ∀ k, 0 ≤ D.s k) (hWeval : W = D.eval)
    (hY_trunc : Y = (svdTruncate r D).eval)
    (hmin : ∀ Z ∈ rankConstraintSet p q r,
      Matrix.matrixFrobNorm (Y - W) ≤ Matrix.matrixFrobNorm (Z - W))
    (h1 : 1 ≤ r) (hr : r < min p q) : D.s ⟨r, hr⟩ ≤ D.s ⟨r - 1, by omega⟩ := by
  let k₀ : Fin (min p q) := ⟨r - 1, by omega⟩; let k₁ : Fin (min p q) := ⟨r, hr⟩
  let sel' : Fin (min p q) → Prop := fun k ↦ (k : ℕ) < r - 1 ∨ (k : ℕ) = r
  let Dswap : Matrix.FullSVD p q := ⟨D.U, fun k ↦ if sel' k then D.s k else 0, D.V⟩
  let ir : Fin p := ⟨r, hr.trans_le (min_le_left p q)⟩
  let jr : Fin q := ⟨r, hr.trans_le (min_le_right p q)⟩
  have hDswap_split : Dswap.eval =
      (svdTruncate (r - 1) D).eval + D.U * Matrix.single ir jr (D.s k₁) * D.Vᵀ := by
    rw [Matrix.FullSVD.eval_def, Matrix.FullSVD.eval_def, svdTruncate_U, svdTruncate_V,
      ← Matrix.add_mul, ← Matrix.mul_add]; congr 2; ext a b
    simp only [Matrix.add_apply, Matrix.FullSVD.sigmaMatrix_apply, svdTruncate_s, Matrix.single,
      Matrix.of_apply, Dswap, sel']
    by_cases hab : a.1 = b.1
    · rw [dite_eq_left hab, dite_eq_left hab]; by_cases ha : ir = a
      · subst ha; simp [ir, k₁, show ¬ (r : ℕ) < r - 1 by omega, (Fin.ext hab : jr = b)]
      · have hne : (a : ℕ) ≠ r := fun h ↦ ha (Fin.ext h.symm)
        by_cases hlt : (a : ℕ) < r - 1 <;> simp [hlt, hne, ha]
    · simp [hab, show ¬ (ir = a ∧ jr = b) from fun h ↦ hab (by rw [← h.1, ← h.2])]
  have hDswap_rk : Dswap.eval.rank ≤ r := by
    rw [hDswap_split]; refine (Matrix.rank_add_le _ _).trans ?_
    have hr1 : ((svdTruncate (r - 1) D).eval).rank ≤ r - 1 := by
      rw [Matrix.FullSVD.eval_def, svdTruncate_sigmaMatrix_eq_truncDiag_mul]
      exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans
        ((Matrix.rank_mul_le_left _ _).trans (rank_truncDiag_le p (r - 1))))
    exact (Nat.add_le_add hr1 ((Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_mul_le_right _ _).trans (rank_single_le_one ir jr (D.s k₁))))).trans_eq
      (Nat.sub_add_cancel h1)
  have hmin_sq := pow_le_pow_left₀ (Matrix.matrixFrobNorm_nonneg _)
    (hmin Dswap.eval (mem_rankConstraintSet_iff.mpr hDswap_rk)) 2
  rw [hY_trunc, hWeval, svdTruncate_def,
    matrixFrobNorm_fullSVD_mask_sub_sq hDU hDV hDs (fun k ↦ (k : ℕ) < r),
    matrixFrobNorm_fullSVD_mask_sub_sq hDU hDV hDs sel'] at hmin_sq
  have hsum_diff : (∑ k : Fin (min p q), (if (k : ℕ) < r then 0 else D.s k) ^ 2) + D.s k₀ ^ 2 =
      (∑ k : Fin (min p q), (if sel' k then 0 else D.s k) ^ 2) + D.s k₁ ^ 2 := by
    rw [← Fintype.sum_ite_eq' k₀ (fun k ↦ D.s k ^ 2), ← Fintype.sum_ite_eq' k₁ (fun k ↦ D.s k ^ 2),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp [sel']
    by_cases hk0 : k = k₀
    · subst hk0; have hne : k₀ ≠ k₁ := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp [k₀, k₁] at hv; omega
      simp [k₀, hne, show (k₀ : ℕ) < r by dsimp [k₀]; omega, show r - 1 ≠ r by omega]
    · by_cases hk1 : k = k₁
      · subst hk1; simp [k₁, hk0]
      · have hne0 : (k : ℕ) ≠ r - 1 := fun h ↦ hk0 (Fin.ext h)
        have hne1 : (k : ℕ) ≠ r := fun h ↦ hk1 (Fin.ext h)
        by_cases hlt : (k : ℕ) < r <;>
          simp [hk0, hk1, hlt, hne1, show (k : ℕ) < r - 1 ↔ (k : ℕ) < r by omega]
  exact (sq_le_sq₀ (hDs k₁) (hDs k₀)).mp (by linarith)
/-- **Lemma 1 (Full SVD)**: $\Pi_{\mathcal{R}}(W)$ is the image of `(svdTruncate r D).eval`. -/
theorem rankConstraintProjSet_eq_image_svdTruncate {p q : ℕ} (r : ℕ)
    (W : Matrix (Fin p) (Fin q) ℝ) :
    rankConstraintProjSet r W =
      {Y | ∃ D : Matrix.FullSVD p q, D.IsFullSVD W ∧ Y = (svdTruncate r D).eval} := by
  ext Y
  refine ⟨fun hY ↦ ?_, fun ⟨D, hD, hY⟩ ↦ hY ▸ svdTruncate_eval_mem_rankConstraintProjSet r hD⟩
  have hWY_norm : (open scoped Matrix.Norms.Frobenius in
      W - Y ∈ VariationalAnalysis.innerFrechetNormalCone (rankConstraintSet p q r) Y) := by
    open scoped Matrix.Norms.Frobenius in
    refine VariationalAnalysis.sub_mem_innerFrechetNormalCone_of_isMinOn_norm hY.1 fun Z hZ ↦ ?_
    rw [norm_sub_rev W Y, norm_sub_rev W Z, ← Matrix.matrixFrobNorm_eq_frobenius_norm,
      ← Matrix.matrixFrobNorm_eq_frobenius_norm]; exact hY.2 Z hZ
  rcases lt_or_eq_of_le (mem_rankConstraintSet_iff.mp hY.1) with hYlt | hYeq
  · have hWY : W = Y := sub_eq_zero.mp
      (eq_zero_of_mem_innerFrechetNormalCone_of_rank_lt hYlt hWY_norm); subst hWY
    have hD := Matrix.isFullSVD_canonicalFullSVD W; refine ⟨Matrix.canonicalFullSVD W, hD, ?_⟩
    rw [svdTruncate_eq_self_of_rank_le hD hYlt.le]
    exact ((Matrix.FullSVD.isFullSVD_def _ W).mp hD).2.2.2.2
  · have hr_le : r ≤ min p q := hYeq ▸ le_min (by simpa using Y.rank_le_card_height)
      (by simpa using Y.rank_le_card_width)
    have hrp : r ≤ p := hr_le.trans (min_le_left p q)
    have hrq : r ≤ q := hr_le.trans (min_le_right p q)
    let DY := Matrix.canonicalFullSVD Y
    have hDY : DY.IsFullSVD Y := Matrix.isFullSVD_canonicalFullSVD Y
    rcases (Matrix.FullSVD.isFullSVD_def DY Y).mp hDY with ⟨hUY, hVY, hsY, hantiY, hYeval⟩
    have hzero := mul_eq_zero_of_mem_innerFrechetNormalCone_of_rank_le hDY hYeq.le hWY_norm
    let B : Matrix (Fin (p - r)) (Fin (q - r)) ℝ :=
      Matrix.of fun i j ↦ (DY.Uᵀ * (W - Y) * DY.V) ⟨r + i.1, by omega⟩ ⟨r + j.1, by omega⟩
    let DB := Matrix.canonicalFullSVD B
    have hDB : DB.IsFullSVD B := Matrix.isFullSVD_canonicalFullSVD B
    rcases (Matrix.FullSVD.isFullSVD_def DB B).mp hDB with ⟨hUB, hVB, hsB, hantiB, hBeval⟩
    let D : Matrix.FullSVD p q := ⟨DY.U * blockDiagOrth DB.U,
      fun k ↦ if hk : (k : ℕ) < r then DY.s k else DB.s ⟨(k : ℕ) - r, by omega⟩,
      DY.V * blockDiagOrth DB.V⟩
    have hDU : D.U ∈ Matrix.orthogonalGroup (Fin p) ℝ :=
      Submonoid.mul_mem _ hUY (blockDiagOrth_mem_orthogonalGroup hrp hUB)
    have hDV : D.V ∈ Matrix.orthogonalGroup (Fin q) ℝ :=
      Submonoid.mul_mem _ hVY (blockDiagOrth_mem_orthogonalGroup hrq hVB)
    have hDs : ∀ k, 0 ≤ D.s k := fun k ↦ by
      dsimp [D]; by_cases hk : (k : ℕ) < r <;> simp [hk, hsY k, hsB]
    have htrunc_sigma : (svdTruncate r D).sigmaMatrix = DY.sigmaMatrix := by
      rw [← svdTruncate_eq_self_of_rank_le hDY hYeq.le]; ext i j
      simp only [Matrix.FullSVD.sigmaMatrix_apply, svdTruncate_s, D]
      by_cases hij : i.1 = j.1 <;> by_cases hr : (i : ℕ) < r <;> simp_all
    have hY_conj :
        blockDiagOrth DB.U * DY.sigmaMatrix * (blockDiagOrth DB.V)ᵀ = DY.sigmaMatrix := by
      have htr := congrArg Matrix.transpose (blockDiagOrth_mul_truncDiag DB.V)
      rw [Matrix.transpose_mul, truncDiag_transpose] at htr
      conv_lhs => rw [← svdTruncate_eq_self_of_rank_le hDY hYeq.le,
        svdTruncate_sigmaMatrix_eq_truncDiag_mul, ← Matrix.mul_assoc, blockDiagOrth_mul_truncDiag,
        ← svdTruncate_sigmaMatrix_eq_truncDiag_mul, svdTruncate_sigmaMatrix_eq_mul_truncDiag,
        Matrix.mul_assoc, htr, ← svdTruncate_sigmaMatrix_eq_mul_truncDiag,
        svdTruncate_eq_self_of_rank_le hDY hYeq.le]
    have hY_trunc : Y = (svdTruncate r D).eval := by
      rw [hYeval, Matrix.FullSVD.eval_def, ← hY_conj, Matrix.FullSVD.eval_def, svdTruncate_U,
        svdTruncate_V, htrunc_sigma]; dsimp [D]; rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
    have hD_sigma_split : D.sigmaMatrix = DY.sigmaMatrix + blockEmbed DB.sigmaMatrix := by
      ext i j; simp only [Matrix.add_apply, Matrix.FullSVD.sigmaMatrix_apply, blockEmbed,
        Matrix.of_apply, D]; by_cases hi : (i : ℕ) < r
      · rw [dite_eq_left hi]; by_cases hij : i.1 = j.1
        · rw [dite_eq_left hij, dite_eq_left hij, dite_eq_left hi, add_zero]
        · rw [dite_eq_right hij, dite_eq_right hij, add_zero]
      · rw [dite_eq_right hi]; by_cases hj : (j : ℕ) < r
        · rw [dite_eq_left hj, add_zero]; by_cases hij : i.1 = j.1
          · exact absurd (hij ▸ hj) hi
          · rw [dite_eq_right hij, dite_eq_right hij]
        · rw [dite_eq_right hj]; by_cases hij : i.1 = j.1
          · have hDY0 : DY.s ⟨i.1, Nat.lt_min.2 ⟨i.2, hij ▸ j.2⟩⟩ = 0 :=
              (fullSVD_s_eq_zero_iff_rank_le hDY _).mpr (by dsimp; omega)
            rw [dite_eq_left hij, dite_eq_left hij, dite_eq_right hi, hDY0, zero_add, dite_eq_left
              (show (⟨(i : ℕ) - r, by omega⟩ : Fin (p - r)).1 =
                (⟨(j : ℕ) - r, by omega⟩ : Fin (q - r)).1 by dsimp; omega)]
          · rw [dite_eq_right hij, dite_eq_right hij, zero_add, dite_eq_right
              (show (⟨(i : ℕ) - r, by omega⟩ : Fin (p - r)).1 ≠
                (⟨(j : ℕ) - r, by omega⟩ : Fin (q - r)).1 by dsimp; omega)]
    have hB_embed : blockEmbed B = DY.Uᵀ * (W - Y) * DY.V := by
      ext i j; simp only [blockEmbed, Matrix.of_apply]; by_cases hi : (i : ℕ) < r
      · rw [dite_eq_left hi, hzero i j (Or.inl hi)]
      · rw [dite_eq_right hi]; by_cases hj : (j : ℕ) < r
        · rw [dite_eq_left hj, hzero i j (Or.inr hj)]
        · rw [dite_eq_right hj]; dsimp [B]
          simp [show (⟨r + ((i : ℕ) - r), by omega⟩ : Fin p) = i by ext; dsimp; omega,
            show (⟨r + ((j : ℕ) - r), by omega⟩ : Fin q) = j by ext; dsimp; omega]
    have hWeval : W = D.eval := by
      have hUUt : DY.U * DY.Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hUY
      have hVVt : DY.V * DY.Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin q) ℝ).mp hVY
      have hL_emb : blockDiagOrth DB.U * blockEmbed DB.sigmaMatrix =
          blockEmbed (DB.U * DB.sigmaMatrix) := by
        rw [blockDiagOrth, Matrix.add_mul, truncDiag_mul_blockEmbed, blockEmbed_mul hrp, zero_add]
      have hR_emb : blockEmbed (DB.U * DB.sigmaMatrix) * (blockDiagOrth DB.V)ᵀ =
          blockEmbed DB.eval := by
        rw [← Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_transpose,
          blockEmbed_transpose, blockDiagOrth, Matrix.add_mul, truncDiag_mul_blockEmbed,
          blockEmbed_mul hrq, zero_add, blockEmbed_transpose, Matrix.FullSVD.eval_def]
        simp [Matrix.transpose_mul, Matrix.mul_assoc]
      have hmid : blockDiagOrth DB.U * (DY.sigmaMatrix + blockEmbed DB.sigmaMatrix) *
          (blockDiagOrth DB.V)ᵀ = DY.sigmaMatrix + DY.Uᵀ * (W - Y) * DY.V := by
        rw [Matrix.mul_add, Matrix.add_mul, hY_conj, hL_emb, hR_emb, ← hBeval, hB_embed]
      calc W = Y + (W - Y) := (add_sub_cancel Y W).symm
        _ = DY.U * (DY.sigmaMatrix + DY.Uᵀ * (W - Y) * DY.V) * DY.Vᵀ := by
            rw [hYeval, Matrix.FullSVD.eval_def, Matrix.mul_add, Matrix.add_mul]
            simp only [Matrix.mul_assoc, hVVt, Matrix.mul_one]
            rw [← Matrix.mul_assoc DY.U DY.Uᵀ, hUUt, Matrix.one_mul]
        _ = D.eval := by
            rw [← hmid, Matrix.FullSVD.eval_def]; dsimp [D]; rw [Matrix.transpose_mul,
              hD_sigma_split]; simp only [Matrix.mul_assoc]
    have hboundary := svd_swap_boundary_le hDU hDV hDs hWeval hY_trunc hY.2
    have hDanti : Antitone D.s := fun i j hij ↦ by
      have hij_val : (i : ℕ) ≤ (j : ℕ) := Fin.le_iff_val_le_val.mp hij; by_cases hj : (j : ℕ) < r
      · dsimp [D]; rw [dite_eq_left (lt_of_le_of_lt hij_val hj), dite_eq_left hj]; exact hantiY hij
      · by_cases hi : (i : ℕ) < r
        · have hr_min : r < min p q := lt_of_le_of_lt (not_lt.mp hj) j.2
          have h1 : D.s j ≤ D.s ⟨r, hr_min⟩ := by
            dsimp [D]; rw [dite_eq_right hj, dite_eq_right (Nat.lt_irrefl r)]
            exact hantiB (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
          have h2 : D.s ⟨r - 1, by omega⟩ ≤ D.s i := by
            dsimp [D]; rw [dite_eq_left (by omega : (r - 1 : ℕ) < r), dite_eq_left hi]
            exact hantiY (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
          exact h1.trans ((hboundary (by omega) hr_min).trans h2)
        · dsimp [D]; rw [dite_eq_right hi, dite_eq_right hj]
          exact hantiB (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
    exact ⟨D, ⟨hDU, hDV, hDs, hDanti, hWeval⟩, hY_trunc⟩
/-- When $1 \le r$ and $\sigma_r(W) = 0$, $\Pi_{\mathcal{R}}(W) = \{W\}$ (Lemma 1). -/
theorem rankConstraintProjSet_eq_singleton_self_of_rthSingularValue_eq_zero {p q r : ℕ}
    {W : Matrix (Fin p) (Fin q) ℝ} (hr : 1 ≤ r) (hσ : Matrix.rthSingularValue r W = 0) :
    rankConstraintProjSet r W = {W} := by
  have htail : ∑ j ∈ Finset.univ.filter (fun j : Fin (min q p) ↦ r ≤ (j : ℕ)),
      (W.toEuclideanLin.singularValues j) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hanti := W.toEuclideanLin.singularValues_antitone
      (show r - 1 ≤ (j : ℕ) by have := (Finset.mem_filter.mp hj).2; omega)
    rw [← Matrix.rthSingularValue_of_one_le hr, hσ] at hanti
    rw [le_antisymm hanti (W.toEuclideanLin.singularValues_nonneg j), sq, mul_zero]
  have heqW (Y : Matrix (Fin p) (Fin q) ℝ) (hY : Y ∈ rankConstraintProjSet r W) : Y = W := by
    have hsq := ((mem_rankConstraintProjSet_iff_rank_le_and_matrixFrobNorm_sq_eq r W Y).mp hY).2
    exact sub_eq_zero.mp (Matrix.matrixFrobNorm_eq_zero_iff.mp (sq_eq_zero_iff.mp (htail ▸ hsq)))
  obtain ⟨Y₀, hY₀⟩ := rankConstraintProjSet_nonempty r W
  have hW_mem : W ∈ rankConstraintProjSet r W := heqW Y₀ hY₀ ▸ hY₀
  ext Y; rw [mem_singleton_iff]; exact ⟨heqW Y, fun h ↦ h ▸ hW_mem⟩
/-- Single-valuedness of $\Pi_{\mathcal{R}}(W)$ when $\sigma_r(W) = 0$ (Lemma 1). -/
theorem subsingleton_rankConstraintProjSet_of_rthSingularValue_eq_zero {p q r : ℕ}
    {W : Matrix (Fin p) (Fin q) ℝ} (hσ : Matrix.rthSingularValue r W = 0) :
    (rankConstraintProjSet r W).Subsingleton := by
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · intro Y₁ hY₁ Y₂ hY₂
    have hzero (Y : Matrix (Fin p) (Fin q) ℝ) (hY : Y ∈ rankConstraintProjSet 0 W) : Y = 0 :=
      Matrix.matrixFrobNorm_eq_zero_iff.mp <| le_antisymm
        (by simpa [Nat.eq_zero_of_le_zero (mem_rankConstraintSet_iff.mp hY.1)] using
          Matrix.matrixFrobNorm_le_sqrt_rank_mul_l2_opNorm Y) (Matrix.matrixFrobNorm_nonneg Y)
    rw [hzero Y₁ hY₁, hzero Y₂ hY₂]
  · rw [rankConstraintProjSet_eq_singleton_self_of_rthSingularValue_eq_zero hrpos hσ]
    exact subsingleton_singleton
private lemma fullSVD_transpose_mul_self {p q : ℕ} {D : Matrix.FullSVD p q}
    {W : Matrix (Fin p) (Fin q) ℝ} (hD : D.IsFullSVD W) :
    Wᵀ * W = D.V * (Matrix.diagonal fun j : Fin q ↦
      if (j : ℕ) < min p q then (W.toEuclideanLin.singularValues j) ^ 2 else 0) * D.Vᵀ := by
  rcases (Matrix.FullSVD.isFullSVD_def D W).mp hD with ⟨hU, -, -, -, hWeval⟩
  have hS : D.sigmaMatrixᵀ * D.sigmaMatrix = Matrix.diagonal fun j : Fin q ↦
      if (j : ℕ) < min p q then (W.toEuclideanLin.singularValues j) ^ 2 else 0 := by
    ext j l; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.FullSVD.sigmaMatrix_apply,
      Matrix.diagonal_apply]; by_cases hjl : j = l
    · subst hjl; by_cases hj : (j : ℕ) < min p q
      · rw [ite_eq_left rfl, ite_eq_left hj,
          Fintype.sum_eq_single ⟨j.1, hj.trans_le (min_le_left p q)⟩]
        · simp [sq, hD.singularValues_eq ⟨j.1, hj⟩]
        · intro i hi; simp [show i.1 ≠ j.1 from fun h ↦ hi (Fin.ext h)]
      · rw [ite_eq_left rfl, ite_eq_right hj]; exact Finset.sum_eq_zero fun i _ ↦ by
          simp [show i.1 ≠ j.1 from fun h ↦ hj (Nat.lt_min.mpr ⟨h ▸ i.2, j.2⟩)]
    · rw [ite_eq_right hjl]; exact Finset.sum_eq_zero fun i _ ↦ by
        by_cases hij : i.1 = j.1 <;> simp_all [Fin.ext_iff]
  conv_lhs => rw [hWeval, Matrix.FullSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc D.Uᵀ,
    (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hU, Matrix.one_mul,
    ← Matrix.mul_assoc D.sigmaMatrixᵀ, hS, ← Matrix.mul_assoc D.V]
/-- Single-valuedness of $\Pi_{\mathcal{R}}(W)$ when $\sigma_{r+1}(W) < \sigma_r(W)$ (Lemma 1). -/
theorem subsingleton_rankConstraintProjSet_of_rthSingularValue_lt {p q r : ℕ}
    {W : Matrix (Fin p) (Fin q) ℝ}
    (hσ : Matrix.rthSingularValue (r + 1) W < Matrix.rthSingularValue r W) :
    (rankConstraintProjSet r W).Subsingleton := by
  intro Y₁ hY₁ Y₂ hY₂; rw [rankConstraintProjSet_eq_image_svdTruncate] at hY₁ hY₂
  rcases hY₁ with ⟨D₁, hD₁, rfl⟩; rcases hY₂ with ⟨D₂, hD₂, rfl⟩
  by_cases hr_min : min p q ≤ r
  · have hrank : W.rank ≤ r := (le_min (by simpa using W.rank_le_card_height)
      (by simpa using W.rank_le_card_width)).trans hr_min
    rw [svdTruncate_eq_self_of_rank_le hD₁ hrank, svdTruncate_eq_self_of_rank_le hD₂ hrank,
      ← ((Matrix.FullSVD.isFullSVD_def D₁ W).mp hD₁).2.2.2.2,
      ← ((Matrix.FullSVD.isFullSVD_def D₂ W).mp hD₂).2.2.2.2]
  · push Not at hr_min
    have hr : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr fun r0 ↦ by
      subst r0; have h0 : Matrix.rthSingularValue 0 W = 0 := rfl
      have h1 := W.toEuclideanLin.singularValues_nonneg 0
      rw [← Matrix.rthSingularValue_of_one_le le_rfl] at h1; linarith
    let k₀ : Fin (min p q) := ⟨r - 1, by omega⟩; let k₁ : Fin (min p q) := ⟨r, hr_min⟩
    have hgap : D₁.s k₁ < D₁.s k₀ := by
      have h1 : Matrix.rthSingularValue (r + 1) W = D₁.s k₁ := by
        rw [Matrix.rthSingularValue_of_one_le (by omega : 1 ≤ r + 1), Nat.add_sub_cancel,
          hD₁.singularValues_eq k₁]
      have h0 : Matrix.rthSingularValue r W = D₁.s k₀ := by
        rw [Matrix.rthSingularValue_of_one_le hr, hD₁.singularValues_eq k₀]
      rwa [h1, h0] at hσ
    let Λ : Matrix (Fin q) (Fin q) ℝ := Matrix.diagonal fun j : Fin q ↦
      if (j : ℕ) < min p q then (W.toEuclideanLin.singularValues j) ^ 2 else 0
    rcases (Matrix.FullSVD.isFullSVD_def D₁ W).mp hD₁ with ⟨-, hV₁, hs₁, hanti₁, -⟩
    rcases (Matrix.FullSVD.isFullSVD_def D₂ W).mp hD₂ with ⟨-, hV₂, -, -, -⟩
    have hcomm_Λ : Λ * (D₁.Vᵀ * D₂.V) = (D₁.Vᵀ * D₂.V) * Λ := by
      conv_lhs => rw [← Matrix.one_mul Λ, ← (Matrix.mem_orthogonalGroup_iff' (Fin q) ℝ).mp hV₁]
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc D₁.V Λ,
        ← Matrix.mul_assoc (D₁.V * Λ) D₁.Vᵀ,
        (fullSVD_transpose_mul_self hD₁).symm.trans (fullSVD_transpose_mul_self hD₂)]
      simp only [Matrix.mul_assoc]
      rw [(Matrix.mem_orthogonalGroup_iff' (Fin q) ℝ).mp hV₂, Matrix.mul_one]
    have hΛ_lt (j l : Fin q) (hj : (j : ℕ) < r) (hl : r ≤ (l : ℕ)) :
        (if (l : ℕ) < min p q then (W.toEuclideanLin.singularValues l) ^ 2 else 0) <
          (if (j : ℕ) < min p q then (W.toEuclideanLin.singularValues j) ^ 2 else 0) := by
      have hj_min : (j : ℕ) < min p q := hj.trans hr_min
      rw [ite_eq_left hj_min, ← hD₁.singularValues_eq ⟨j.1, hj_min⟩]
      have hsq_gap : D₁.s k₁ ^ 2 < D₁.s ⟨j.1, hj_min⟩ ^ 2 := sq_lt_sq.mpr (by
        rw [abs_of_nonneg (hs₁ k₁), abs_of_nonneg (hs₁ _)]
        exact hgap.trans_le (hanti₁ (Fin.le_iff_val_le_val.mpr (by dsimp [k₀]; omega))))
      by_cases hl_min : (l : ℕ) < min p q
      · rw [ite_eq_left hl_min, ← hD₁.singularValues_eq ⟨l.1, hl_min⟩]
        exact (pow_le_pow_left₀ (hs₁ _)
          (hanti₁ (Fin.le_iff_val_le_val.mpr hl)) 2).trans_lt hsq_gap
      · rw [ite_eq_right hl_min]; exact (sq_nonneg (D₁.s k₁)).trans_lt hsq_gap
    have hcomm_trunc : truncDiag q r * (D₁.Vᵀ * D₂.V) = (D₁.Vᵀ * D₂.V) * truncDiag q r := by
      ext j l; rw [truncDiag, Matrix.diagonal_mul, Matrix.mul_diagonal]
      have hentry := congrFun (congrFun hcomm_Λ j) l; dsimp [Λ] at hentry
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at hentry
      by_cases hj : (j : ℕ) < r <;> by_cases hl : (l : ℕ) < r <;>
        simp only [hj, hl, ↓reduceIte, one_mul, mul_one, zero_mul, mul_zero]
      · nlinarith [hΛ_lt j l hj (not_lt.mp hl)]
      · nlinarith [hΛ_lt l j hl (not_lt.mp hj)]
    have hproj_eq : D₁.V * truncDiag q r * D₁.Vᵀ = D₂.V * truncDiag q r * D₂.Vᵀ := by
      conv_lhs => rw [← Matrix.mul_one (D₁.V * truncDiag q r * D₁.Vᵀ),
        ← (Matrix.mem_orthogonalGroup_iff (Fin q) ℝ).mp hV₂]
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc D₁.Vᵀ D₂.V D₂.Vᵀ,
        ← Matrix.mul_assoc (truncDiag q r) (D₁.Vᵀ * D₂.V) D₂.Vᵀ, hcomm_trunc]
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc D₁.V D₁.Vᵀ,
        (Matrix.mem_orthogonalGroup_iff (Fin q) ℝ).mp hV₁, Matrix.one_mul]
    have htrunc_factor (D : Matrix.FullSVD p q) (hD : D.IsFullSVD W) :
        (svdTruncate r D).eval = W * (D.V * truncDiag q r * D.Vᵀ) := by
      rcases (Matrix.FullSVD.isFullSVD_def D W).mp hD with ⟨-, hV, -, -, hWeval⟩
      rw [Matrix.FullSVD.eval_def, svdTruncate_U, svdTruncate_V,
        svdTruncate_sigmaMatrix_eq_mul_truncDiag, hWeval, Matrix.FullSVD.eval_def]
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc D.Vᵀ,
        (Matrix.mem_orthogonalGroup_iff' (Fin q) ℝ).mp hV, Matrix.one_mul]
    rw [htrunc_factor D₁ hD₁, htrunc_factor D₂ hD₂, hproj_eq]
/-- Unique existence of $\Pi_{\mathcal{R}}(W)$ when $\sigma_{r+1}(W) < \sigma_r(W)$ (Lemma 1). -/
theorem existsUnique_mem_rankConstraintProjSet_of_rthSingularValue_lt {p q r : ℕ}
    {W : Matrix (Fin p) (Fin q) ℝ}
    (hσ : Matrix.rthSingularValue (r + 1) W < Matrix.rthSingularValue r W) :
    ∃! Y : Matrix (Fin p) (Fin q) ℝ, Y ∈ rankConstraintProjSet r W :=
  let ⟨Y, hY⟩ := rankConstraintProjSet_nonempty r W
  ⟨Y, hY, fun _ hZ ↦ subsingleton_rankConstraintProjSet_of_rthSingularValue_lt hσ hZ hY⟩
/-- Unique existence of $\Pi_{\mathcal{R}}(W)$ when $\sigma_r(W) = 0$ (Lemma 1). -/
theorem existsUnique_mem_rankConstraintProjSet_of_rthSingularValue_eq_zero {p q r : ℕ}
    {W : Matrix (Fin p) (Fin q) ℝ} (hσ : Matrix.rthSingularValue r W = 0) :
    ∃! Y : Matrix (Fin p) (Fin q) ℝ, Y ∈ rankConstraintProjSet r W :=
  let ⟨Y, hY⟩ := rankConstraintProjSet_nonempty r W
  ⟨Y, hY, fun _ hZ ↦ subsingleton_rankConstraintProjSet_of_rthSingularValue_eq_zero hσ hZ hY⟩
end RankProjection
end Papers.arxiv_2603_00491
