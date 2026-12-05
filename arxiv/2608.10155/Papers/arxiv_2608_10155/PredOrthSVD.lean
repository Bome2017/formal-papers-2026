module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Kania, Abhinav Chakraborty, Edward
   Kennedy, Larry Wasserman, Sivaraman Balakrishnan, "Optimal Inference with Black-box
   Predictions", arXiv:2608.10155, https://arxiv.org/abs/2608.10155. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic
public import Papers.arxiv_2608_10155.PredGeometry

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Orthogonal Prediction Reductions and Singular-Value Intrinsic Bounds (`arXiv:2608.10155`)

This module establishes the orthonormal-prediction reductions ($\mathrm{rank}\,\hat{U} = m$,
$\gamma_*(\epsilon, r) = \|A_+(\epsilon, r)\|_2$, $\mathrm{Int}\,\Sigma^2 = m$,
$\|\Pi^{\mathrm{Int}}_{\hat{U}} x\|_2^2 = \|\Pi_{\hat{U}} x\|_2^2$) and the compact-SVD
singular-value moment and intrinsic-dimension inequalities from Sections 4–5 and Appendices D–E of
`arXiv:2608.10155`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_10155.finrank_predSpan_eq_of_orthogonal`,
  `Papers.arxiv_2608_10155.minProjNorm_eq_norm_coordLowerPosVec`,
  `Papers.arxiv_2608_10155.predIntrinsicDim_and_proj_eq_of_orthogonal`: orthogonal-prediction
  identities.
* `Papers.arxiv_2608_10155.canonicalThinSVD_predDirMatrix_sums`,
  `Papers.arxiv_2608_10155.predIntrinsicDim_le_finrank_predSpan`,
  `Papers.arxiv_2608_10155.intrinsicProjNormSq_le_norm_predProj_sq`: singular-value moment and
  intrinsic-dimension / intrinsic-projection inequalities.

## Source correspondence

* `guess.tex`: `\label{eq:intrinsic_dimension}`, `guess.tex:486,564,744,1222,1400-1402`.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_10155

open MeasureTheory ProbabilityTheory Metric Submodule
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Orthogonal-Prediction Identities -/

/-- When predictions are nonzero and pairwise orthogonal, their unit directions $\hat{u}_1, \dots,
\hat{u}_m$ form an orthonormal family in $\mathbb{R}^d$. -/
theorem orthonormal_predDir {d m : ℕ} {θHat : Fin m → EuclideanSpace ℝ (Fin d)}
    (hNz : IsNonzeroPredictions θHat) (hOrth : AreOrthogonalPredictions θHat) :
    Orthonormal ℝ (predDir θHat) := by
  refine ⟨fun i ↦ norm_predDir hNz i, ?_⟩
  intro i j hij
  change ⟪predDir θHat i, predDir θHat j⟫ = 0
  rw [predDir_apply, predDir_apply, inner_smul_left, inner_smul_right,
    areOrthogonalPredictions_iff.mp hOrth hij]
  simp

private lemma norm_sum_smul_sq_of_orthonormal {d m : ℕ}
    {u : Fin m → EuclideanSpace ℝ (Fin d)} (hON : Orthonormal ℝ u) (c : Fin m → ℝ) :
    ‖∑ i : Fin m, c i • u i‖ ^ 2 = ∑ i : Fin m, c i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  calc
    (∑ j : Fin m, ⟪c i • u i, c j • u j⟫) = ⟪c i • u i, c i • u i⟫ := by
      refine Finset.sum_eq_single i (fun j _ hij ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
      rw [inner_smul_left, inner_smul_right, hON.2 hij.symm, mul_zero, mul_zero]
    _ = c i ^ 2 := by
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        hON.1 i, one_pow, mul_one, sq]

/-- For nonzero orthogonal predictions, $\mathrm{rank}\,\hat{U} = m$. -/
theorem finrank_predSpan_eq_of_orthogonal {d m : ℕ} {θHat : Fin m → EuclideanSpace ℝ (Fin d)}
    (hNz : IsNonzeroPredictions θHat) (hOrth : AreOrthogonalPredictions θHat) :
    Module.finrank ℝ (predSpan θHat) = m := by
  rw [predSpan_def, finrank_span_eq_card (orthonormal_predDir hNz hOrth).linearIndependent,
    Fintype.card_fin]

/-- Parseval projection identity for nonzero orthogonal predictions:
$\|\Pi_{\hat{U}} x\|_2^2 = \sum_{i=1}^m \langle x, \hat{u}_i \rangle^2$. -/
theorem norm_predProj_sq_eq_of_orthogonal {d m : ℕ} {θHat : Fin m → EuclideanSpace ℝ (Fin d)}
    (hNz : IsNonzeroPredictions θHat) (hOrth : AreOrthogonalPredictions θHat)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖predProj θHat x‖ ^ 2 = ∑ i : Fin m, ⟪x, predDir θHat i⟫ ^ 2 := by
  have hON := orthonormal_predDir hNz hOrth
  set v : EuclideanSpace ℝ (Fin d) := ∑ i : Fin m, ⟪x, predDir θHat i⟫ • predDir θHat i
  have hv_mem : v ∈ predSpan θHat :=
    (predSpan θHat).sum_mem fun i _ ↦ (predSpan θHat).smul_mem _ (predDir_mem_predSpan θHat i)
  have hInnerDir : ∀ i : Fin m, ⟪predDir θHat i, x - v⟫ = 0 := by
    intro i
    rw [inner_sub_right, inner_sum]
    have hSum : (∑ j : Fin m, ⟪predDir θHat i, ⟪x, predDir θHat j⟫ • predDir θHat j⟫) =
        ⟪x, predDir θHat i⟫ := by
      rw [Finset.sum_eq_single i]
      · rw [inner_smul_right, real_inner_self_eq_norm_sq, hON.1 i, one_pow, mul_one]
      · intro j _ hij
        rw [inner_smul_right, hON.2 hij.symm, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hSum, real_inner_comm x (predDir θHat i), sub_self]
  have hx_sub_orth : x - v ∈ (predSpan θHat)ᗮ := by
    rw [Submodule.mem_orthogonal', predSpan_def]
    intro w hw
    rw [Submodule.mem_span_range_iff_exists_fun] at hw
    rcases hw with ⟨c, rfl⟩
    rw [real_inner_comm, sum_inner]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real, hInnerDir i, mul_zero]
  have hProjEq : predProj θHat x = v := by
    have hDecomp : x = v + (x - v) := by abel
    conv_lhs => rw [hDecomp]
    rw [map_add, predProj_eq_zero_of_mem_orthogonal hx_sub_orth, add_zero, predProj_apply,
      Submodule.starProjection_eq_self_iff.mpr hv_mem]
  rw [hProjEq]
  exact norm_sum_smul_sq_of_orthonormal hON _

/-- For nonzero orthogonal predictions with $m < d$ and $S_\epsilon \cap B_r \neq \emptyset$,
$\gamma_*(\epsilon, r) = \|A_+(\epsilon, r)\|_2$ (`guess.tex:564,1222`). -/
theorem minProjNorm_eq_norm_coordLowerPosVec {d m : ℕ}
    {θHat : Fin m → EuclideanSpace ℝ (Fin d)}
    (hNz : IsNonzeroPredictions θHat) (hOrth : AreOrthogonalPredictions θHat)
    (hm : m < d) {ε : ℝ} {r : Fin m → ℝ≥0}
    (hNe : (sepSphere d ε ∩ predBall θHat r).Nonempty) :
    minProjNorm θHat ε r = ‖coordLowerPosVec θHat ε r‖ := by
  have hRank : Module.finrank ℝ (predSpan θHat) < d := by
    rwa [finrank_predSpan_eq_of_orthogonal hNz hOrth]
  obtain ⟨hSetEq, _, _, _, _⟩ := lemma_Astar hRank hNe
  obtain ⟨θ₀, hS₀, hB₀⟩ := hNe
  have hε_nonneg : 0 ≤ ε := by rw [← mem_sepSphere_iff.mp hS₀]; exact norm_nonneg θ₀
  have hON := orthonormal_predDir hNz hOrth
  have hPointwiseLower : ∀ θ ∈ sepSphere d ε ∩ predBall θHat r,
      ‖coordLowerPosVec θHat ε r‖ ≤ ‖predProj θHat θ‖ := by
    intro θ ⟨hS, hB⟩
    have hAlt : θ ∈ altParamSet θHat ε r :=
      mem_altParamSet_iff.mpr ⟨(mem_sepSphere_iff.mp hS).ge, hB⟩
    have hSq : ‖coordLowerPosVec θHat ε r‖ ^ 2 ≤ ‖predProj θHat θ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, norm_predProj_sq_eq_of_orthogonal hNz hOrth θ]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [coordLowerPosVec_apply, Real.norm_eq_abs, sq_abs]
      have hRem := (remark_A_plus_definition hNz hε_nonneg hAlt i).1
      rw [coordLowerBoundPos_def]
      rcases le_total (coordLowerBound θHat ε r i) 0 with hle | hge
      · rw [max_eq_left hle, zero_pow two_ne_zero]; exact sq_nonneg _
      · rw [max_eq_right hge]; exact sq_le_sq' (by linarith) hRem
    exact le_of_sq_le_sq hSq (norm_nonneg _)
  apply le_antisymm
  · set w : EuclideanSpace ℝ (Fin d) :=
      ∑ i : Fin m, coordLowerBoundPos θHat ε r i • predDir θHat i
    have hw_norm : ‖w‖ = ‖coordLowerPosVec θHat ε r‖ := by
      have hSq : ‖w‖ ^ 2 = ‖coordLowerPosVec θHat ε r‖ ^ 2 := by
        rw [norm_sum_smul_sq_of_orthonormal hON, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [coordLowerPosVec_apply, Real.norm_eq_abs, sq_abs]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq
    have hw_le_eps : ‖w‖ ≤ ε := by
      rw [hw_norm]
      have hProjLe : ‖predProj θHat θ₀‖ ≤ ‖θ₀‖ := by
        rw [predProj_apply]
        exact Submodule.norm_starProjection_apply_le _ θ₀
      exact (hPointwiseLower θ₀ ⟨hS₀, hB₀⟩).trans (hProjLe.trans (mem_sepSphere_iff.mp hS₀).le)
    have hw_mem : w ∈ (predProj θHat) '' (sepSphere d ε ∩ predBall θHat r) := by
      rw [hSetEq]
      refine ⟨mem_projHalfspaceSet_iff.mpr ⟨(predSpan θHat).sum_mem fun i _ ↦
          (predSpan θHat).smul_mem _ (predDir_mem_predSpan θHat i), fun i ↦ ?_⟩,
        by simpa using hw_le_eps⟩
      dsimp only [w]
      rw [sum_inner]
      have hSum :
          (∑ j : Fin m, ⟪coordLowerBoundPos θHat ε r j • predDir θHat j, predDir θHat i⟫) =
            coordLowerBoundPos θHat ε r i := by
        rw [Finset.sum_eq_single i]
        · rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hON.1 i,
            one_pow, mul_one]
        · intro j _ hij
          rw [inner_smul_left, RCLike.conj_to_real, hON.2 hij, mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hSum, coordLowerBoundPos_def]
      exact le_max_right 0 _
    rw [minProjNorm_def, ← hw_norm]
    obtain ⟨θ, hθ, hw_eq⟩ := hw_mem
    rw [← hw_eq]
    exact csInf_le ⟨0, by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg _⟩ ⟨θ, hθ, rfl⟩
  · rw [minProjNorm_def]
    have hImgNe : ((fun θ ↦ ‖predProj θHat θ‖) '' (sepSphere d ε ∩ predBall θHat r)).Nonempty :=
      Set.Nonempty.image _ ⟨θ₀, hS₀, hB₀⟩
    exact le_csInf hImgNe (by rintro _ ⟨θ, hθ, rfl⟩; exact hPointwiseLower θ hθ)

/-- Equivalence `(sepSphere d ε ∩ predBall θHat r).Nonempty ↔ 0 ≤ ε ∧ ‖coordLowerPosVec‖ ≤ ε` for
nonzero orthogonal predictions when $m < d$. -/
theorem sepSphere_inter_predBall_nonempty_iff_of_orthogonal {d m : ℕ}
    {θHat : Fin m → EuclideanSpace ℝ (Fin d)}
    (hNz : IsNonzeroPredictions θHat) (hOrth : AreOrthogonalPredictions θHat)
    (hm : m < d) {ε : ℝ} {r : Fin m → ℝ≥0} :
    (sepSphere d ε ∩ predBall θHat r).Nonempty ↔ 0 ≤ ε ∧ ‖coordLowerPosVec θHat ε r‖ ≤ ε := by
  constructor
  · intro hNe
    have ⟨θ₀, hS₀, _⟩ := hNe
    have hε : 0 ≤ ε := by rw [← mem_sepSphere_iff.mp hS₀]; exact norm_nonneg θ₀
    have hRank : Module.finrank ℝ (predSpan θHat) < d := by
      rwa [finrank_predSpan_eq_of_orthogonal hNz hOrth]
    rw [← minProjNorm_eq_norm_coordLowerPosVec hNz hOrth hm hNe]
    exact ⟨hε, (lemma_Astar hRank hNe).2.2.2.1⟩
  · rintro ⟨hε, hLe⟩
    have hON := orthonormal_predDir hNz hOrth
    have hOrthRank : 0 < Module.finrank ℝ (predSpan θHat)ᗮ := by
      rw [finrank_predSpan_orth_eq, finrank_predSpan_eq_of_orthogonal hNz hOrth]
      omega
    have : Nontrivial (predSpan θHat)ᗮ := Module.nontrivial_of_finrank_pos hOrthRank
    obtain ⟨⟨z₀, hz₀_mem⟩, hz₀_ne⟩ := exists_ne (0 : (predSpan θHat)ᗮ)
    have hz₀_val_ne : z₀ ≠ 0 := fun h ↦ hz₀_ne (Subtype.ext h)
    set z : EuclideanSpace ℝ (Fin d) := (‖z₀‖)⁻¹ • z₀
    have hz_mem : z ∈ (predSpan θHat)ᗮ := (predSpan θHat)ᗮ.smul_mem _ hz₀_mem
    have hz_norm : ‖z‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hz₀_val_ne)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz₀_val_ne)]
    set w : EuclideanSpace ℝ (Fin d) :=
      ∑ i : Fin m, coordLowerBoundPos θHat ε r i • predDir θHat i
    have hw_span : w ∈ predSpan θHat :=
      (predSpan θHat).sum_mem fun i _ ↦
        (predSpan θHat).smul_mem _ (predDir_mem_predSpan θHat i)
    have hw_norm : ‖w‖ = ‖coordLowerPosVec θHat ε r‖ := by
      have hSq : ‖w‖ ^ 2 = ‖coordLowerPosVec θHat ε r‖ ^ 2 := by
        rw [norm_sum_smul_sq_of_orthonormal hON, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [coordLowerPosVec_apply, Real.norm_eq_abs, sq_abs]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq
    have hDiffNonneg : 0 ≤ ε ^ 2 - ‖w‖ ^ 2 := by
      rw [hw_norm]
      exact sub_nonneg.mpr (sq_le_sq' (by linarith [norm_nonneg (coordLowerPosVec θHat ε r)]) hLe)
    set θ := w + Real.sqrt (ε ^ 2 - ‖w‖ ^ 2) • z
    have hOrthWZ : ⟪w, Real.sqrt (ε ^ 2 - ‖w‖ ^ 2) • z⟫ = 0 := by
      rw [inner_smul_right, real_inner_comm z w,
        (Submodule.mem_orthogonal' _ z).mp hz_mem w hw_span, mul_zero]
    have hNormθ : ‖θ‖ = ε := by
      have hSq : ‖θ‖ ^ 2 = ε ^ 2 := by
        rw [norm_add_sq_real, hOrthWZ, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, hz_norm,
          mul_one, sq_abs, Real.sq_sqrt hDiffNonneg, add_sub_cancel]
      have h := congrArg Real.sqrt hSq
      rwa [Real.sqrt_sq (norm_nonneg θ), Real.sqrt_sq hε] at h
    refine ⟨θ, mem_sepSphere_iff.mpr hNormθ, (mem_predBall_iff_inner_ge_of_norm_eq hNz hNormθ).mpr
      fun i ↦ ?_⟩
    dsimp only [θ, w]
    rw [inner_add_left, inner_smul_left, inner_predDir_of_mem_orthogonal hz_mem i, mul_zero,
      add_zero, sum_inner]
    have hSum :
        (∑ j : Fin m, ⟪coordLowerBoundPos θHat ε r j • predDir θHat j, predDir θHat i⟫) =
          coordLowerBoundPos θHat ε r i := by
      rw [Finset.sum_eq_single i]
      · rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hON.1 i,
          one_pow, mul_one]
      · intro j _ hij
        rw [inner_smul_left, RCLike.conj_to_real, hON.2 hij, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hSum, coordLowerBoundPos_def]
    exact le_max_right 0 _

/-- For nonzero orthogonal predictions, $\Sigma = \hat{U}^T \hat{U} = I_m$. -/
theorem predCosineMatrix_eq_one_of_orthogonal {d m : ℕ}
    {θHat : Fin m → EuclideanSpace ℝ (Fin d)}
    (hNz : IsNonzeroPredictions θHat) (hOrth : AreOrthogonalPredictions θHat) :
    predCosineMatrix θHat = 1 := by
  have hON := orthonormal_predDir hNz hOrth
  ext i j
  rw [predCosineMatrix_def, Matrix.mul_apply, Matrix.one_apply]
  have hInner : (∑ k : Fin d, ((predDirMatrix θHat)ᵀ i k) * predDirMatrix θHat k j) =
      ⟪predDir θHat i, predDir θHat j⟫ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Matrix.transpose_apply, predDirMatrix_apply, mul_comm]
  rw [hInner]
  split_ifs with hij
  · subst hij
    rw [real_inner_self_eq_norm_sq, hON.1 i, one_pow]
  · exact hON.2 hij

/-- For nonzero orthogonal predictions with $m > 0$, $\|\hat{U}\|_{\mathrm{op}} = 1$,
$\mathrm{Int}\,\Sigma^2 = m$, and
$\|\Pi^{\mathrm{Int}}_{\hat{U}} x\|_2^2 = \|\Pi_{\hat{U}} x\|_2^2$. -/
theorem predIntrinsicDim_and_proj_eq_of_orthogonal {d m : ℕ}
    {θHat : Fin m → EuclideanSpace ℝ (Fin d)}
    (hNz : IsNonzeroPredictions θHat) (hOrth : AreOrthogonalPredictions θHat) (hm : 0 < m) :
    ‖predDirMatrix θHat‖ = 1 ∧
      predIntrinsicDim θHat = m ∧
      ∀ x : EuclideanSpace ℝ (Fin d), intrinsicProjNormSq θHat x = ‖predProj θHat x‖ ^ 2 := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hCos := predCosineMatrix_eq_one_of_orthogonal hNz hOrth
  have hNormSq : ‖predDirMatrix θHat‖ ^ 2 = 1 := by
    have h1 : ‖(predDirMatrix θHat)ᵀ * predDirMatrix θHat‖ = ‖predDirMatrix θHat‖ ^ 2 := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial, sq] using
        Matrix.l2_opNorm_conjTranspose_mul_self (predDirMatrix θHat)
    rw [← h1, ← predCosineMatrix_def, hCos]
    simp
  have hNorm : ‖predDirMatrix θHat‖ = 1 := by
    have h := congrArg Real.sqrt hNormSq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] at h
  have hInt : predIntrinsicDim θHat = m := by
    rw [predIntrinsicDim_def, hCos, one_mul, Matrix.intrinsicDim_one, Fintype.card_fin]
  refine ⟨hNorm, hInt, fun x ↦ ?_⟩
  rw [intrinsicProjNormSq_def, hNorm, one_pow, div_one, EuclideanSpace.norm_sq_eq,
    norm_predProj_sq_eq_of_orthogonal hNz hOrth x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [predDirMatrix_transpose_toEuclideanLin_apply, Real.norm_eq_abs, sq_abs]

/-! ### 2. Singular-Value Moment Identities and Intrinsic-Dimension Bounds -/

/-- Singular-value moment identities for `Matrix.canonicalThinSVD (predDirMatrix θHat)`:
$\sum_k \lambda_k^2 = \mathrm{Tr}\,\Sigma$ ($= m$ when predictions are nonzero) and
$\sum_k \lambda_k^4 = \mathrm{Tr}\,\Sigma^2 =
(\mathrm{Int}\,\Sigma^2) \|\hat{U}\|_{\mathrm{op}}^4$. -/
theorem canonicalThinSVD_predDirMatrix_sums {d m : ℕ}
    (θHat : Fin m → EuclideanSpace ℝ (Fin d)) :
    (∑ k : Fin (min d m), (Matrix.canonicalThinSVD (predDirMatrix θHat)).s k ^ 2 =
        (predCosineMatrix θHat).trace) ∧
      (IsNonzeroPredictions θHat → (predCosineMatrix θHat).trace = m) ∧
      (∑ k : Fin (min d m), (Matrix.canonicalThinSVD (predDirMatrix θHat)).s k ^ 4 =
        (predCosineMatrix θHat * predCosineMatrix θHat).trace) ∧
      ((predCosineMatrix θHat * predCosineMatrix θHat).trace =
        predIntrinsicDim θHat * ‖predDirMatrix θHat‖ ^ 4) := by
  set U := predDirMatrix θHat
  set D := Matrix.canonicalThinSVD U
  have hOrd := Matrix.isOrderedThinSVD_canonicalThinSVD U
  have hComp := hOrd.1
  have hSumSq : ∑ k : Fin (min d m), D.s k ^ 2 = (predCosineMatrix θHat).trace := by
    rw [predCosineMatrix_def]
    exact hComp.sum_sq_eq_trace_transpose_mul_self
  have hTrM : IsNonzeroPredictions θHat → (predCosineMatrix θHat).trace = m := by
    intro hNz
    rw [predCosineMatrix_def, Matrix.trace]
    have hDiag : ∀ i : Fin m, ((Uᵀ * U).diag i) = 1 := by
      intro i
      rw [Matrix.diag_apply, Matrix.mul_apply]
      have hInner : (∑ k : Fin d, Uᵀ i k * U k i) = ‖predDir θHat i‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [U]
        rw [Matrix.transpose_apply, predDirMatrix_apply, Real.norm_eq_abs, sq_abs, sq]
      rw [hInner, norm_predDir hNz i, one_pow]
    have hSum1 : (∑ i : Fin m, ((predDirMatrix θHat)ᵀ * predDirMatrix θHat).diag i) =
        ∑ _ : Fin m, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ hDiag i
    rw [hSum1]
    simp
  let D₂ : Matrix.CompactSVD m m (min d m) := ⟨D.V, fun k ↦ D.s k ^ 2, D.V⟩
  have hD₂ : D₂.IsCompactSVD (predCosineMatrix θHat) := by
    rw [Matrix.CompactSVD.isCompactSVD_iff] at hComp ⊢
    obtain ⟨hU_orth, hV_orth, _, hEval⟩ := hComp
    refine ⟨hV_orth, hV_orth, fun i ↦ sq_nonneg _, ?_⟩
    rw [predCosineMatrix_def]
    change Uᵀ * U = D.V * Matrix.diagonal (fun k ↦ D.s k ^ 2) * D.Vᵀ
    rw [hEval, Matrix.CompactSVD.eval_def]
    have hTrans : (D.U * Matrix.diagonal D.s * D.Vᵀ)ᵀ = D.V * Matrix.diagonal D.s * D.Uᵀ := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hTrans]
    calc
      (D.V * Matrix.diagonal D.s * D.Uᵀ) * (D.U * Matrix.diagonal D.s * D.Vᵀ)
        = (D.V * Matrix.diagonal D.s) * (D.Uᵀ * D.U) * (Matrix.diagonal D.s * D.Vᵀ) := by
            simp only [Matrix.mul_assoc]
      _ = D.V * (Matrix.diagonal D.s * Matrix.diagonal D.s) * D.Vᵀ := by
            rw [hU_orth, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = D.V * Matrix.diagonal (fun k ↦ D.s k ^ 2) * D.Vᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            simp [sq]
  have hSumPow4 : ∑ k : Fin (min d m), D.s k ^ 4 =
      (predCosineMatrix θHat * predCosineMatrix θHat).trace := by
    have h := hD₂.sum_sq_eq_trace_transpose_mul_self
    have hSymm : (predCosineMatrix θHat)ᵀ = predCosineMatrix θHat := by
      simp [predCosineMatrix_def, Matrix.transpose_mul]
    rw [hSymm] at h
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [D₂]
    ring
  have hTrInt : (predCosineMatrix θHat * predCosineMatrix θHat).trace =
      predIntrinsicDim θHat * ‖U‖ ^ 4 := by
    have hSig_herm : (predCosineMatrix θHat).IsHermitian := by
      rw [predCosineMatrix_def]
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_conjTranspose_mul_self U
    have hNormSig : ‖predCosineMatrix θHat‖ = ‖U‖ ^ 2 := by
      rw [predCosineMatrix_def]
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial, sq] using
        Matrix.l2_opNorm_conjTranspose_mul_self U
    have hNormSig2 : ‖predCosineMatrix θHat * predCosineMatrix θHat‖ = ‖U‖ ^ 4 := by
      have hConj : (predCosineMatrix θHat)ᴴ * predCosineMatrix θHat =
          predCosineMatrix θHat * predCosineMatrix θHat := by rw [hSig_herm.eq]
      rw [← hConj, Matrix.l2_opNorm_conjTranspose_mul_self, hNormSig]
      ring
    rw [predIntrinsicDim_def, Matrix.intrinsicDim_def, hNormSig2]
    by_cases hU0 : ‖U‖ = 0
    · have h0 : predDirMatrix θHat = 0 := norm_eq_zero.mp hU0
      simp [predCosineMatrix_def, U, h0]
    · exact (div_mul_cancel₀ _ (pow_ne_zero 4 hU0)).symm
  exact ⟨hSumSq, hTrM, hSumPow4, hTrInt⟩

/-- General upper bound $\mathrm{Int}\,\Sigma^2 \le \mathrm{rank}\,\hat{U}$
(`guess.tex:486,744`). -/
theorem predIntrinsicDim_le_finrank_predSpan {d m : ℕ}
    (θHat : Fin m → EuclideanSpace ℝ (Fin d)) :
    predIntrinsicDim θHat ≤ Module.finrank ℝ (predSpan θHat) := by
  set U := predDirMatrix θHat
  by_cases hU0 : ‖U‖ = 0
  · have h0 : predDirMatrix θHat = 0 := norm_eq_zero.mp hU0
    simp [predIntrinsicDim_def, predCosineMatrix_def, h0]
  · have hNormPos : 0 < ‖U‖ := lt_of_le_of_ne (norm_nonneg U) (Ne.symm hU0)
    have hMinPos : 0 < min d m := by
      by_contra hMin0
      have hEq0 : d = 0 ∨ m = 0 := by omega
      rcases hEq0 with rfl | rfl
      · have : Subsingleton (Matrix (Fin 0) (Fin m) ℝ) := inferInstance
        exact hU0 (by simp [Subsingleton.elim U 0])
      · have : Subsingleton (Matrix (Fin d) (Fin 0) ℝ) := inferInstance
        exact hU0 (by simp [Subsingleton.elim U 0])
    have : NeZero (min d m) := ⟨hMinPos.ne'⟩
    set D := Matrix.canonicalThinSVD U
    have hOrd := Matrix.isOrderedThinSVD_canonicalThinSVD U
    obtain ⟨_, _, hSumPow4, hTrInt⟩ := canonicalThinSVD_predDirMatrix_sums θHat
    have hs0_eq : D.s ⟨0, hMinPos⟩ = ‖U‖ := by
      rw [hOrd.singularValues_zero_eq_l2_opNorm hMinPos, Matrix.l2_opNorm_def]
      rfl
    set P := Finset.univ.filter fun i : Fin (min d m) ↦ 0 < D.s i
    have hCard : P.card = Module.finrank ℝ (predSpan θHat) := by
      rw [← rank_predDirMatrix_eq_finrank_predSpan]
      exact hOrd.card_pos_eq_rank
    have hSumFilter : ∑ i : Fin (min d m), D.s i ^ 4 = ∑ i ∈ P, D.s i ^ 4 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (min d m) ↦ 0 < D.s i)]
      have hZero : ∑ i ∈ Finset.univ.filter (fun i : Fin (min d m) ↦ ¬ 0 < D.s i), D.s i ^ 4 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hle : D.s i ≤ 0 := not_lt.mp (Finset.mem_filter.mp hi).2
          have hge : 0 ≤ D.s i := hOrd.1.2.2.1 i
          rw [le_antisymm hle hge, zero_pow (by norm_num)]
      rw [hZero, add_zero]
    have hSumLe : ∑ i ∈ P, D.s i ^ 4 ≤ (P.card : ℝ) * ‖U‖ ^ 4 := by
      calc
        ∑ i ∈ P, D.s i ^ 4 ≤ ∑ _ ∈ P, ‖U‖ ^ 4 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hle : D.s i ≤ ‖U‖ := by
            rw [← hs0_eq]
            exact hOrd.2 (Fin.zero_le i)
          exact pow_le_pow_left₀ (hOrd.1.2.2.1 i) hle 4
        _ = (P.card : ℝ) * ‖U‖ ^ 4 := by simp
    have hMulLe : predIntrinsicDim θHat * ‖U‖ ^ 4 ≤
        (Module.finrank ℝ (predSpan θHat) : ℝ) * ‖U‖ ^ 4 := by
      rw [← hTrInt, ← hSumPow4, hSumFilter, ← hCard]
      exact hSumLe
    exact le_of_mul_le_mul_right hMulLe (pow_pos hNormPos 4)

/-- General upper bound $\|\Pi^{\mathrm{Int}}_{\hat{U}} x\|_2^2 \le \|\Pi_{\hat{U}} x\|_2^2$
(`guess.tex:744`). -/
theorem intrinsicProjNormSq_le_norm_predProj_sq {d m : ℕ}
    (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    intrinsicProjNormSq θHat x ≤ ‖predProj θHat x‖ ^ 2 := by
  rw [intrinsicProjNormSq_def, ← predDirMatrix_transpose_toEuclideanLin_predProj]
  by_cases hU0 : ‖predDirMatrix θHat‖ = 0
  · rw [hU0, zero_pow two_ne_zero, div_zero]
    exact sq_nonneg _
  · have hPos : 0 < ‖predDirMatrix θHat‖ ^ 2 := sq_pos_of_ne_zero hU0
    rw [div_le_iff₀ hPos]
    have hNormT : ‖(predDirMatrix θHat)ᵀ‖ = ‖predDirMatrix θHat‖ := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.l2_opNorm_conjTranspose (predDirMatrix θHat)
    have hOp : ‖(predDirMatrix θHat)ᵀ.toEuclideanLin (predProj θHat x)‖ ≤
        ‖predDirMatrix θHat‖ * ‖predProj θHat x‖ := by
      rw [← hNormT, Matrix.l2_opNorm_def]
      exact ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) (n := Fin d)).trans
        LinearMap.toContinuousLinearMap (predDirMatrix θHat)ᵀ).le_opNorm (predProj θHat x)
    have hSq : ‖(predDirMatrix θHat)ᵀ.toEuclideanLin (predProj θHat x)‖ ^ 2 ≤
        (‖predDirMatrix θHat‖ * ‖predProj θHat x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hOp 2
    rwa [mul_pow, mul_comm] at hSq

end Papers.arxiv_2608_10155
