module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohit Sinha, "Finite-Precision Symmetric Krylov Methods: Exact Rounding Examples, Block Paige
Identities, and a Variable-Block Lanczos Model", arXiv:2609.08066,
https://arxiv.org/abs/2609.08066. Original paper copyright (c) 2026 Mohit Sinha, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2609_08066.BlockSymmetrisation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.Projection.Gap
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Block Lanczos Rank Selection, Projector Perturbation, and Coefficient Growth Envelope

Formalizes numerical rank selection and its singular-value sandwich bounds under orthogonal
decomposition into genuinely new and previously explored directions, the explicit Householder QR
and SVD rank-decision perturbation bound, and the affine coupling coefficient growth envelope with
cumulative-product exponential accumulation bounds from `arXiv:2609.08066`.

## Main declarations
- `numericalRank`, `numericalRank_QPerp_mul_eq`, `block_residual_decomp_of_proj`,
  `block_residual_decomp`, `block_residual_decomp_blocks`, `singularValue_sandwich_of_orth`,
  `rank_selection_singular_bounds`, `rank_selection_bracket`, `deflation_crossing_of_rank_lt`,
  `prop_rank_selection`.
- `orthProj_sub_qr_norm_le`, `rank_decision_error_bound`,
  `rank_decision_bracket_of_blockStepOrthogonalization`.
- `blockEnvAlpha`, `blockEnvBeta`, `coefficient_envelope_one_step`, `coefficient_envelope_of_norms`,
  `coefficient_envelope`, `blockCumulativeProd`, `blockEnvAlphaSup`,
  `coefficient_envelope_growth_bound`, `blockCumulativeProd_le_exp_of_sum_log`,
  `blockCumulativeProd_le_exp_of_uniform_bound`, `block_rank_selection_envelope_witness`.

## Source correspondence
- `main.tex` (`arXiv:2609.08066`), Section 6.2
  (`\label{prop:rank-selection}`, `\label{eq:rank-decision-error}`,
  `\label{lem:coefficient-envelope}`, and accumulation remark).
-/

public section

namespace Papers.arxiv_2609_08066

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

section NumericalRank
/-- Numerical rank `Set.ncard {j | j < min m k ∧ tau < σ_j(M)}` of `M` at threshold `tau`. -/
noncomputable def numericalRank {m k : ℕ} (tau : ℝ) (M : Matrix (Fin m) (Fin k) ℝ) : ℕ :=
  {j : ℕ | j < min m k ∧ tau < M.singularValue j}.ncard
/-- Definitional expansion of `numericalRank`. -/
theorem numericalRank_def {m k : ℕ} (tau : ℝ) (M : Matrix (Fin m) (Fin k) ℝ) :
    numericalRank tau M = {j : ℕ | j < min m k ∧ tau < M.singularValue j}.ncard := by rfl
private lemma numericalRank_eq_filter_card {m k : ℕ} (tau : ℝ) (M : Matrix (Fin m) (Fin k) ℝ)
    [DecidablePred fun j ↦ tau < M.singularValue j] : numericalRank tau M =
      ((Finset.range (min m k)).filter fun j ↦ tau < M.singularValue j).card := by
  have hs : ({j : ℕ | j < min m k ∧ tau < M.singularValue j} : Set ℕ) =
      ↑((Finset.range (min m k)).filter fun j ↦ tau < M.singularValue j) := by
    ext j; simp [Finset.mem_range]
  rw [numericalRank_def, hs, Set.ncard_coe_finset]
/-- `numericalRank tau M` never exceeds `min m k`. -/
theorem numericalRank_le_min {m k : ℕ} (tau : ℝ) (M : Matrix (Fin m) (Fin k) ℝ) :
    numericalRank tau M ≤ min m k := by
  classical
  rw [numericalRank_eq_filter_card]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
/-- `numericalRank` is antitone in the threshold `tau`. -/
theorem numericalRank_antitone_tau {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) :
    Antitone fun tau ↦ numericalRank tau M := by
  intro tau₁ tau₂ htau
  classical
  change numericalRank tau₂ M ≤ numericalRank tau₁ M
  rw [numericalRank_eq_filter_card, numericalRank_eq_filter_card]
  exact Finset.card_le_card fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; exact ⟨hj.1, lt_of_le_of_lt htau hj.2⟩
/-- If `tau < 0`, every singular value in `Finset.range (min m k)` exceeds `tau`. -/
theorem numericalRank_eq_min_of_neg {m k : ℕ} {tau : ℝ} (htau : tau < 0)
    (M : Matrix (Fin m) (Fin k) ℝ) : numericalRank tau M = min m k := by
  classical
  rw [numericalRank_eq_filter_card, Finset.filter_true_of_mem, Finset.card_range]
  exact fun j _ ↦ lt_of_lt_of_le htau (Matrix.singularValue_nonneg M j)
/-- Monotonicity of `numericalRank` under singular-value shifts `σ_j(M₁) ≤ σ_j(M₂) + c`. -/
theorem numericalRank_add_le_of_le {m₁ k₁ m₂ k₂ : ℕ} {M₁ : Matrix (Fin m₁) (Fin k₁) ℝ}
    {M₂ : Matrix (Fin m₂) (Fin k₂) ℝ} {tau c : ℝ} (hdim : min m₁ k₁ ≤ min m₂ k₂)
    (hle : ∀ j < min m₁ k₁, M₁.singularValue j ≤ M₂.singularValue j + c) :
    numericalRank (tau + c) M₁ ≤ numericalRank tau M₂ := by
  classical
  rw [numericalRank_eq_filter_card, numericalRank_eq_filter_card]
  refine Finset.card_le_card fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
  exact ⟨lt_of_lt_of_le hj.1 hdim, by linarith [hle j hj.1]⟩
/-- Left multiplication by orthonormal-column `QPerp` preserves `numericalRank` when `0 ≤ tau`. -/
theorem numericalRank_QPerp_mul_eq {n s rCur : ℕ} {tau : ℝ} (htau : 0 ≤ tau)
    {QPerp : Matrix (Fin n) (Fin s) ℝ} (hQ : QPerp.IsOrthonormalCols)
    (M : Matrix (Fin s) (Fin rCur) ℝ) : numericalRank tau (QPerp * M) = numericalRank tau M := by
  classical
  rw [numericalRank_eq_filter_card, numericalRank_eq_filter_card]
  refine Finset.card_bij (fun j _ ↦ j) ?_ (fun _ _ _ _ h ↦ h) ?_
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    have hlt := (Matrix.singularValue_pos_iff M j).mp
      (by rw [← hQ.singularValue_mul_left M j]; exact lt_of_le_of_lt htau hj.2)
    exact ⟨lt_min (lt_of_lt_of_le hlt (by simpa using M.rank_le_card_height))
      (lt_of_lt_of_le hlt (by simpa using M.rank_le_card_width)),
      by simpa [hQ.singularValue_mul_left] using hj.2⟩
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    have hlt := (Matrix.singularValue_pos_iff (QPerp * M) j).mp
      (by rw [hQ.singularValue_mul_left]; exact lt_of_le_of_lt htau hj.2)
    exact ⟨j, ⟨lt_min (lt_of_lt_of_le hlt (by simpa using (QPerp * M).rank_le_card_height))
      (lt_of_lt_of_le hlt (by simpa using (QPerp * M).rank_le_card_width)),
      by simpa [hQ.singularValue_mul_left] using hj.2⟩, rfl⟩
end NumericalRank

section RankSelectionProposition
/-- Exact orthogonal decomposition of `(1 - PCur) * R` for abstract projectors satisfying
`PAllᵀ = PAll`, `PAll * PAll = PAll`, and `PAll * PCur = PCur`
(`\label{eq:new-old-orthogonal}` and `\label{eq:new-old-gram}`). -/
theorem block_residual_decomp_of_proj {n rCur : ℕ} {PCur PAll : Matrix (Fin n) (Fin n) ℝ}
    (hPAll_sym : PAllᵀ = PAll) (hPAll_idem : PAll * PAll = PAll)
    (hAbsorb : PAll * PCur = PCur) (R : Matrix (Fin n) (Fin rCur) ℝ) :
    let RBar := (1 - PCur) * R; let N := (1 - PAll) * R; let COld := (PAll - PCur) * R
    RBar = N + COld ∧ Nᵀ * COld = 0 ∧ RBarᵀ * RBar = Nᵀ * N + COldᵀ * COld := by
  intro RBar N COld
  have hsum : RBar = N + COld := by simp only [RBar, N, COld, ← Matrix.add_mul]; congr 1; abel
  have hP_orth : (1 - PAll) * (PAll - PCur) = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, hPAll_idem, hAbsorb]; abel
  have horth : Nᵀ * COld = 0 := by
    simp only [N, COld, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, hPAll_sym]
    rw [Matrix.mul_assoc Rᵀ, ← Matrix.mul_assoc (1 - PAll), hP_orth, Matrix.zero_mul,
      Matrix.mul_zero]
  have horth_rev : COldᵀ * N = 0 := by
    have htr := congrArg Matrix.transpose horth
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at htr
  refine ⟨hsum, horth, ?_⟩
  rw [hsum, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, horth, horth_rev,
    add_zero, zero_add]
/-- Orthogonal decomposition of `(1 - orthProj VCur) * R` into `N = (1 - orthProj VAll) * R` and
`COld = (orthProj VAll - orthProj VCur) * R` under `range VCur.mulVecLin ≤ range VAll.mulVecLin`. -/
theorem block_residual_decomp {n rCur kAll : ℕ} {VCur : Matrix (Fin n) (Fin rCur) ℝ}
    {VAll : Matrix (Fin n) (Fin kAll) ℝ}
    (hsub : LinearMap.range VCur.mulVecLin ≤ LinearMap.range VAll.mulVecLin)
    (R : Matrix (Fin n) (Fin rCur) ℝ) :
    let PCur := orthProj VCur; let PAll := orthProj VAll
    let RBar := (1 - PCur) * R; let N := (1 - PAll) * R; let COld := (PAll - PCur) * R
    RBar = N + COld ∧ Nᵀ * COld = 0 ∧ RBarᵀ * RBar = Nᵀ * N + COldᵀ * COld :=
  block_residual_decomp_of_proj (orthProj_transpose VAll) (orthProj_mul_self VAll)
    (orthProj_mul_orthProj_of_range_le hsub).1 R
/-- Block-concatenation instantiation of `block_residual_decomp` onto `S = range [V_0 ... V_k]`. -/
theorem block_residual_decomp_blocks {n c : ℕ} {r : Fin c → ℕ}
    (VBlocks : ∀ l : Fin c, Matrix (Fin n) (Fin (r l)) ℝ) (j : Fin c)
    (R : Matrix (Fin n) (Fin (r j)) ℝ) :
    let VAll : Matrix (Fin n) ((l : Fin c) × Fin (r l)) ℝ :=
      Matrix.of fun a p ↦ VBlocks p.1 a p.2
    let PCur := orthProj (VBlocks j); let PAll := orthProj VAll
    let RBar := (1 - PCur) * R; let N := (1 - PAll) * R; let COld := (PAll - PCur) * R
    RBar = N + COld ∧ Nᵀ * COld = 0 ∧ RBarᵀ * RBar = Nᵀ * N + COldᵀ * COld := by
  intro VAll PCur PAll RBar N COld
  exact block_residual_decomp_of_proj (orthProj_transpose VAll) (orthProj_mul_self VAll)
    (orthProj_blockConcat_mul_orthProj VBlocks j).2.1 R
private lemma mul_toEuclideanLin_eq {l m k : ℕ} (M : Matrix (Fin l) (Fin m) ℝ)
    (N : Matrix (Fin m) (Fin k) ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    (M * N).toEuclideanLin x = M.toEuclideanLin (N.toEuclideanLin x) :=
  WithLp.ofLp_injective 2 (Matrix.mulVec_mulVec x.ofLp M N).symm
private lemma inner_toEuclideanLin_transpose {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin k)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪M.toEuclideanLin x, y⟫_ℝ = ⟪x, Mᵀ.toEuclideanLin y⟫_ℝ := by
  have hconj : Mᵀ = Mᴴ := (Matrix.conjTranspose_eq_transpose_of_trivial M).symm
  rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
/-- Singular-value sandwich for an orthogonal sum `RBar = N + COld` with `Nᵀ * COld = 0`:
`σ_j(N) ≤ σ_j(RBar) ≤ √(σ_j(N)^2 + ‖COld‖_2^2)` for all `j : ℕ`. -/
theorem singularValue_sandwich_of_orth {n rCur : ℕ} {RBar N COld : Matrix (Fin n) (Fin rCur) ℝ}
    (hsum : RBar = N + COld) (horth : Nᵀ * COld = 0) (j : ℕ) :
    N.singularValue j ≤ RBar.singularValue j ∧
      RBar.singularValue j ≤ Real.sqrt (N.singularValue j ^ 2 + Matrix.spectralNorm COld ^ 2) := by
  have hpyth : ∀ x : EuclideanSpace ℝ (Fin rCur),
      ‖RBar.toEuclideanLin x‖ ^ 2 =
        ‖N.toEuclideanLin x‖ ^ 2 + ‖COld.toEuclideanLin x‖ ^ 2 := fun x ↦ by
    have hin : ⟪N.toEuclideanLin x, COld.toEuclideanLin x⟫_ℝ = 0 := by
      rw [inner_toEuclideanLin_transpose, ← mul_toEuclideanLin_eq, horth]; simp
    rw [hsum, map_add, LinearMap.add_apply, norm_add_sq_real, hin]; ring
  have hlo : N.singularValue j ≤ RBar.singularValue j := by
    have hnorm : ∀ x : EuclideanSpace ℝ (Fin rCur), ‖N.toEuclideanLin x‖ ≤
        1 * ‖RBar.toEuclideanLin x‖ := fun x ↦ by
      rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [hpyth x]; exact le_add_of_nonneg_right (sq_nonneg _)
    simpa only [Matrix.singularValue_def, one_mul] using
      LinearMap.singularValues_le_mul_of_norm_apply_le hnorm j
  refine ⟨hlo, (sq_le_sq₀ (Matrix.singularValue_nonneg RBar j) (Real.sqrt_nonneg _)).mp ?_⟩
  rw [Real.sq_sqrt (by positivity)]
  rcases le_or_gt (RBar.singularValue j) (Matrix.spectralNorm COld) with hle | hlt
  · nlinarith [Matrix.singularValue_nonneg RBar j, Matrix.spectralNorm_nonneg COld,
      sq_nonneg (N.singularValue j)]
  · let TR := LinearMap.toContinuousLinearMap RBar.toEuclideanLin
    let TN := LinearMap.toContinuousLinearMap N.toEuclideanLin
    have hTR_sv : (TR.singularValue j : ℝ) = RBar.singularValue j := by
      rw [ContinuousLinearMap.singularValue_eq_linearMap_singularValues]; rfl
    have hTN_sv : (TN.singularValue j : ℝ) = N.singularValue j := by
      rw [ContinuousLinearMap.singularValue_eq_linearMap_singularValues]; rfl
    have hdiff_nn : 0 ≤ RBar.singularValue j ^ 2 - Matrix.spectralNorm COld ^ 2 := by
      nlinarith [Matrix.spectralNorm_nonneg COld]
    let s : NNReal := ⟨Real.sqrt (RBar.singularValue j ^ 2 - Matrix.spectralNorm COld ^ 2),
      Real.sqrt_nonneg _⟩
    have hs_le : s ≤ TN.singularValue j := by
      rw [ContinuousLinearMap.singularValue_eq_iInf_nnnorm_comp_orthogonal]
      let _ : Nonempty {V : Submodule ℝ (EuclideanSpace ℝ (Fin rCur)) // Module.rank ℝ V ≤ j} :=
        ⟨⟨⊥, by simp⟩⟩
      refine le_ciInf fun V ↦ ?_
      change Real.sqrt (RBar.singularValue j ^ 2 - Matrix.spectralNorm COld ^ 2) ≤
        ‖TN ∘L V.1ᗮ.subtypeL‖
      refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
      have hTR_le : RBar.singularValue j ≤ ‖TR ∘L V.1ᗮ.subtypeL‖ := by
        rw [← hTR_sv]; exact ContinuousLinearMap.singularValue_le_nnnorm_comp_orthogonal TR V.2
      have hcomp_le : ‖TR ∘L V.1ᗮ.subtypeL‖ ^ 2 ≤
          ‖TN ∘L V.1ᗮ.subtypeL‖ ^ 2 + Matrix.spectralNorm COld ^ 2 := by
        rw [← Real.sq_sqrt (by positivity : 0 ≤ ‖TN ∘L V.1ᗮ.subtypeL‖ ^ 2 +
            Matrix.spectralNorm COld ^ 2)]
        refine pow_le_pow_left₀ (norm_nonneg _)
          ((ContinuousLinearMap.opNorm_le_iff (Real.sqrt_nonneg _)).mpr fun y ↦ ?_) 2
        refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        change ‖RBar.toEuclideanLin (y : EuclideanSpace ℝ (Fin rCur))‖ ^ 2 ≤ _
        rw [hpyth (y : EuclideanSpace ℝ (Fin rCur))]
        have hy1 := pow_le_pow_left₀ (norm_nonneg _) ((TN ∘L V.1ᗮ.subtypeL).le_opNorm y) 2
        have hy2 : ‖COld.toEuclideanLin (y : EuclideanSpace ℝ (Fin rCur))‖ ^ 2 ≤
            Matrix.spectralNorm COld ^ 2 * ‖y‖ ^ 2 := by
          simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
            (Matrix.norm_toEuclideanLin_le_spectralNorm COld (y : EuclideanSpace ℝ (Fin rCur))) 2
        rw [mul_pow] at hy1
        change ‖(TN ∘L V.1ᗮ.subtypeL) y‖ ^ 2 +
          ‖COld.toEuclideanLin (y : EuclideanSpace ℝ (Fin rCur))‖ ^ 2 ≤ _
        linarith
      linarith [pow_le_pow_left₀ (Matrix.singularValue_nonneg RBar j) hTR_le 2]
    have hs_sq := pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (show (s : ℝ) ≤ N.singularValue j by rw [← hTN_sv]; exact NNReal.coe_le_coe.mpr hs_le) 2
    rw [Real.sq_sqrt hdiff_nn] at hs_sq; linarith
/-- Singular-value sandwich bounds (`\label{eq:rank-selection-singular-bounds}`):
`σ_j(N) - eps ≤ σ_j(RHat) ≤ √(σ_j(N)^2 + ‖COld‖_2^2) + eps` for every `j`. -/
theorem rank_selection_singular_bounds {n rCur : ℕ}
    {RBar N COld RHat E : Matrix (Fin n) (Fin rCur) ℝ} {eps : ℝ}
    (hsum : RBar = N + COld) (horth : Nᵀ * COld = 0)
    (hRHat : RHat = RBar + E) (hE : Matrix.spectralNorm E ≤ eps) (j : ℕ) :
    N.singularValue j - eps ≤ RHat.singularValue j ∧
      RHat.singularValue j ≤
        Real.sqrt (N.singularValue j ^ 2 + Matrix.spectralNorm COld ^ 2) + eps := by
  have hweyl : |RHat.singularValue j - RBar.singularValue j| ≤ eps := by
    have h := Matrix.abs_singularValue_sub_le RHat RBar j
    rw [show RHat - RBar = E by rw [hRHat]; abel] at h; exact h.trans hE
  obtain ⟨hlo, hhi⟩ := singularValue_sandwich_of_orth hsum horth j
  obtain ⟨h1, h2⟩ := abs_sub_le_iff.mp hweyl; exact ⟨by linarith, by linarith⟩
/-- Threshold count bracket (`\label{eq:rank-selection-bracket}`):
`numericalRank (tau + eps) N ≤ numericalRank tau RHat ≤
numericalRank (tau - (‖COld‖_2 + eps)) N`. -/
theorem rank_selection_bracket {n rCur : ℕ}
    {RBar N COld RHat E : Matrix (Fin n) (Fin rCur) ℝ} {eps : ℝ}
    (hsum : RBar = N + COld) (horth : Nᵀ * COld = 0)
    (hRHat : RHat = RBar + E) (hE : Matrix.spectralNorm E ≤ eps) (tau : ℝ) :
    numericalRank (tau + eps) N ≤ numericalRank tau RHat ∧
      numericalRank tau RHat ≤ numericalRank (tau - (Matrix.spectralNorm COld + eps)) N := by
  have hsqrt_le : ∀ j : ℕ, Real.sqrt (N.singularValue j ^ 2 + Matrix.spectralNorm COld ^ 2) ≤
      N.singularValue j + Matrix.spectralNorm COld := fun j ↦ by
    refine (sq_le_sq₀ (Real.sqrt_nonneg _)
      (add_nonneg (Matrix.singularValue_nonneg N j) (Matrix.spectralNorm_nonneg COld))).mp ?_
    rw [Real.sq_sqrt (by positivity)]
    nlinarith [Matrix.singularValue_nonneg N j, Matrix.spectralNorm_nonneg COld]
  refine ⟨numericalRank_add_le_of_le le_rfl fun j _ ↦ by
      linarith [(rank_selection_singular_bounds hsum horth hRHat hE j).1], ?_⟩
  have hle : numericalRank
      ((tau - (Matrix.spectralNorm COld + eps)) + (Matrix.spectralNorm COld + eps)) RHat ≤
      numericalRank (tau - (Matrix.spectralNorm COld + eps)) N :=
    numericalRank_add_le_of_le le_rfl fun j _ ↦ by
      linarith [(rank_selection_singular_bounds hsum horth hRHat hE j).2, hsqrt_le j]
  simpa [sub_add_cancel] using hle
/-- Rank deflation crossing (`\label{eq:old-component-crosses-threshold}`):
retaining more than `N.rank` directions in `RHat` requires `tau < ‖COld‖_2 + eps`. -/
theorem deflation_crossing_of_rank_lt {n rCur : ℕ}
    {RBar N COld RHat E : Matrix (Fin n) (Fin rCur) ℝ} {eps : ℝ}
    (hsum : RBar = N + COld) (horth : Nᵀ * COld = 0)
    (hRHat : RHat = RBar + E) (hE : Matrix.spectralNorm E ≤ eps) {tau : ℝ}
    (hlt : N.rank < numericalRank tau RHat) : tau < Matrix.spectralNorm COld + eps := by
  classical
  rw [numericalRank_eq_filter_card] at hlt
  obtain ⟨j, hj, hrj⟩ : ∃ j ∈ (Finset.range (min n rCur)).filter
      fun j ↦ tau < RHat.singularValue j, N.rank ≤ j := by
    by_contra hall; push Not at hall
    have hle := (Finset.card_le_card fun j hj ↦ Finset.mem_range.mpr (hall j hj)).trans_eq
      (Finset.card_range N.rank); omega
  simp only [Finset.mem_filter, Finset.mem_range] at hj
  have hhi := (rank_selection_singular_bounds hsum horth hRHat hE j).2
  rw [Matrix.singularValue_eq_zero_of_rank_le hrj, zero_pow (by omega), zero_add,
    Real.sqrt_sq (Matrix.spectralNorm_nonneg _)] at hhi; linarith [hj.2]
/-- Combined statement of Proposition `\label{prop:rank-selection}` for canonical range projectors
`orthProj VCur` and `orthProj VAll` under `range VCur.mulVecLin ≤ range VAll.mulVecLin`. -/
theorem prop_rank_selection {n rCur kAll : ℕ} {VCur : Matrix (Fin n) (Fin rCur) ℝ}
    {VAll : Matrix (Fin n) (Fin kAll) ℝ}
    (hsub : LinearMap.range VCur.mulVecLin ≤ LinearMap.range VAll.mulVecLin)
    {R RHat E : Matrix (Fin n) (Fin rCur) ℝ} {eps : ℝ}
    (hRHat : RHat = (1 - orthProj VCur) * R + E) (hE : Matrix.spectralNorm E ≤ eps) (tau : ℝ) :
    let RBar := (1 - orthProj VCur) * R; let N := (1 - orthProj VAll) * R
    let COld := (orthProj VAll - orthProj VCur) * R
    RBar = N + COld ∧ Nᵀ * COld = 0 ∧ RBarᵀ * RBar = Nᵀ * N + COldᵀ * COld ∧
      (∀ j : ℕ, N.singularValue j - eps ≤ RHat.singularValue j ∧
        RHat.singularValue j ≤
          Real.sqrt (N.singularValue j ^ 2 + Matrix.spectralNorm COld ^ 2) + eps) ∧
      numericalRank (tau + eps) N ≤ numericalRank tau RHat ∧
      numericalRank tau RHat ≤ numericalRank (tau - (Matrix.spectralNorm COld + eps)) N ∧
      (N.rank < numericalRank tau RHat → tau < Matrix.spectralNorm COld + eps) := by
  intro RBar N COld
  obtain ⟨hsum, horth, hgram⟩ := block_residual_decomp hsub R
  obtain ⟨hlo, hhi⟩ := rank_selection_bracket hsum horth hRHat hE tau
  exact ⟨hsum, horth, hgram, fun j ↦ rank_selection_singular_bounds hsum horth hRHat hE j,
    hlo, hhi, fun hlt ↦ deflation_crossing_of_rank_lt hsum horth hRHat hE hlt⟩
end RankSelectionProposition

section HouseholderRankDecisionError
/-- Householder QR subspace-projector perturbation bound (`main.tex:2874-2879`):
when `δ_i = blockGramDefect VCur < 1`,
`‖orthProj VCur - Q_i Q_iᵀ‖_2 ≤ a_i^V √((1 + δ_i) / (1 - δ_i))`. -/
theorem orthProj_sub_qr_norm_le {n rCur rNext : ℕ} {VCur R : Matrix (Fin n) (Fin rCur) ℝ}
    {VNext : Matrix (Fin n) (Fin rNext) ℝ} {BNext : Matrix (Fin rNext) (Fin rCur) ℝ}
    {tau aV aH aSv aS aM aU aUD aZD : ℝ}
    (hOrth : BlockStepOrthogonalization VCur R VNext BNext tau aV aH aSv aS aM aU aUD aZD)
    (hδ : blockGramDefect VCur < 1) :
    Matrix.spectralNorm (orthProj VCur - hOrth.Q * hOrth.Qᵀ) ≤
      aV * Real.sqrt ((1 + blockGramDefect VCur) / (1 - blockGramDefect VCur)) := by
  let S := LinearMap.range VCur.toEuclideanLin; let SQ := LinearMap.range hOrth.Q.toEuclideanLin
  have hV_inj : Function.Injective VCur.toEuclideanLin :=
    (injective_iff_map_eq_zero _).mpr fun x hx ↦ norm_eq_zero.mp (le_antisymm
      (nonpos_of_mul_nonpos_right (by simpa [hx] using sqrt_one_sub_gramDefect_mul_norm_le hδ.le x)
        (Real.sqrt_pos.mpr (sub_pos.mpr hδ))) (norm_nonneg x))
  have hfin : Module.finrank ℝ S = Module.finrank ℝ SQ := by
    have h1 : Module.finrank ℝ S = rCur := by
      simpa [S, finrank_euclideanSpace_fin] using LinearMap.finrank_range_of_inj hV_inj
    have h2 : Module.finrank ℝ SQ = rCur := by
      rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, hOrth.hQ.rank_eq_card, Fintype.card_fin]
    exact h1.trans h2.symm
  rw [Matrix.spectralNorm_def, map_sub, map_sub, orthProj_toEuclideanLin_eq_starProjection VCur,
    hOrth.hQ.toEuclideanLin_mul_transpose_eq_starProjection, ← Submodule.projectionGap_def,
    Submodule.projectionGap_eq_directedProjectionGap_of_finrank_eq S SQ hfin]
  refine (Submodule.directedProjectionGap_le_iff S SQ
    (mul_nonneg hOrth.haV_nonneg (Real.sqrt_nonneg _))).mpr ?_
  rintro u ⟨x, rfl⟩; rw [← hOrth.hQ.toEuclideanLin_one_sub_mul_transpose_eq_starProjection]
  change ‖(1 - hOrth.Q * hOrth.Qᵀ).toEuclideanLin (VCur.toEuclideanLin x)‖ ≤ _
  have hkill : (1 - hOrth.Q * hOrth.Qᵀ) * hOrth.Q = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.isOrthonormalCols_iff.mp hOrth.hQ, Matrix.mul_one, sub_self]
  have hEV_id : (1 - hOrth.Q * hOrth.Qᵀ) * VCur = -((1 - hOrth.Q * hOrth.Qᵀ) * hOrth.EV) := by
    have hmul := congrArg ((1 - hOrth.Q * hOrth.Qᵀ) * ·) hOrth.hQR
    rw [Matrix.mul_add, ← Matrix.mul_assoc, hkill, Matrix.zero_mul] at hmul
    exact eq_neg_of_add_eq_zero_left hmul
  rw [← mul_toEuclideanLin_eq, hEV_id, map_neg, LinearMap.neg_apply, norm_neg,
    mul_toEuclideanLin_eq]
  have h1 : ‖(1 - hOrth.Q * hOrth.Qᵀ).toEuclideanLin (hOrth.EV.toEuclideanLin x)‖ ≤
      ‖hOrth.EV.toEuclideanLin x‖ := (Matrix.norm_toEuclideanLin_le_spectralNorm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _)
      hOrth.hQ.spectralNorm_one_sub_mul_transpose_self_le_one)
  have h2 : ‖hOrth.EV.toEuclideanLin x‖ ≤ aV * Real.sqrt (1 + blockGramDefect VCur) * ‖x‖ :=
    (Matrix.norm_toEuclideanLin_le_spectralNorm _ _).trans <|
      (mul_le_mul_of_nonneg_right (hOrth.hEV_le.trans (mul_le_mul_of_nonneg_left
        (spectralNorm_le_sqrt_one_add_of_gram (le_of_eq (blockGramDefect_def VCur).symm))
        hOrth.haV_nonneg)) (norm_nonneg _)).trans_eq (by ring)
  have hx_le : ‖x‖ ≤ ‖VCur.toEuclideanLin x‖ / Real.sqrt (1 - blockGramDefect VCur) :=
    (le_div_iff₀ (Real.sqrt_pos.mpr (sub_pos.mpr hδ))).mpr
      (by linarith [sqrt_one_sub_gramDefect_mul_norm_le hδ.le x])
  refine h1.trans (h2.trans ((mul_le_mul_of_nonneg_left hx_le
    (mul_nonneg hOrth.haV_nonneg (Real.sqrt_nonneg _))).trans_eq ?_))
  rw [Real.sqrt_div (by linarith [blockGramDefect_nonneg VCur])]; ring
/-- Explicit Householder QR + SVD perturbation bound (`\label{eq:rank-decision-error}`):
on `RHat = Q_{i,⊥} * (G_i + E_i^{sv})`, `RHat` and `G_i + E_i^{sv}` have identical singular values
and numerical rank at `tau ≥ 0`, and `‖RHat - (1 - orthProj VCur) * R‖_2 ≤ eps`. -/
theorem rank_decision_error_bound {n rCur rNext : ℕ} {VCur R : Matrix (Fin n) (Fin rCur) ℝ}
    {VNext : Matrix (Fin n) (Fin rNext) ℝ} {BNext : Matrix (Fin rNext) (Fin rCur) ℝ}
    {tau aV aH aSv aS aM aU aUD aZD : ℝ}
    (hOrth : BlockStepOrthogonalization VCur R VNext BNext tau aV aH aSv aS aM aU aUD aZD)
    (hδ : blockGramDefect VCur < 1) :
    let RHat := hOrth.QPerp * (hOrth.G + hOrth.ESv)
    let eps := (aV * Real.sqrt ((1 + blockGramDefect VCur) / (1 - blockGramDefect VCur)) +
      aH + aSv * (1 + aH)) * Matrix.spectralNorm R
    (∀ j : ℕ, RHat.singularValue j = (hOrth.G + hOrth.ESv).singularValue j) ∧
      numericalRank tau RHat = numericalRank tau (hOrth.G + hOrth.ESv) ∧
      Matrix.spectralNorm (RHat - (1 - orthProj VCur) * R) ≤ eps := by
  intro RHat eps
  refine ⟨fun j ↦ hOrth.hQPerp.singularValue_mul_left _ j,
    numericalRank_QPerp_mul_eq hOrth.htau_nonneg hOrth.hQPerp _, ?_⟩
  set E1 := (orthProj VCur - hOrth.Q * hOrth.Qᵀ) * R
  set E2 := (1 - hOrth.Q * hOrth.Qᵀ) * hOrth.EH; set E3 := hOrth.QPerp * hOrth.ESv
  have hid : RHat - (1 - orthProj VCur) * R = E1 + E2 + E3 := by
    have hQG : hOrth.QPerp * hOrth.G = (1 - hOrth.Q * hOrth.Qᵀ) * (R + hOrth.EH) := by
      rw [hOrth.hG_eq, ← Matrix.mul_assoc, eq_sub_of_add_eq' hOrth.hQ_compl]
    simp only [RHat, Matrix.mul_add, hQG, E1, E2, E3, Matrix.sub_mul, Matrix.one_mul]; abel
  have h1 : Matrix.spectralNorm E1 ≤
      aV * Real.sqrt ((1 + blockGramDefect VCur) / (1 - blockGramDefect VCur)) *
        Matrix.spectralNorm R := (Matrix.spectralNorm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (orthProj_sub_qr_norm_le hOrth hδ) (Matrix.spectralNorm_nonneg _))
  have h2 : Matrix.spectralNorm E2 ≤ aH * Matrix.spectralNorm R :=
    (Matrix.spectralNorm_mul_le _ _).trans <|
      (mul_le_mul hOrth.hQ.spectralNorm_one_sub_mul_transpose_self_le_one hOrth.hEH_le
        (Matrix.spectralNorm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h3 : Matrix.spectralNorm E3 ≤ aSv * (1 + aH) * Matrix.spectralNorm R := by
    dsimp only [E3]; rw [hOrth.hQPerp.spectralNorm_mul_left]
    exact hOrth.hESv_le.trans <| by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hOrth.spectralNorm_G_le hOrth.haSv_nonneg
  rw [hid]; dsimp only [eps]
  linarith [Matrix.spectralNorm_add_le (E1 + E2) E3, Matrix.spectralNorm_add_le E1 E2]
/-- Full Householder QR + SVD rank-selection bound under `δ_i < 1` and `0 < ℓ_i^{qr}`:
combines Proposition `\label{prop:rank-selection}` with `\label{eq:rank-decision-error}`. -/
theorem rank_decision_bracket_of_blockStepOrthogonalization {n rCur rNext kAll : ℕ}
    {VCur R : Matrix (Fin n) (Fin rCur) ℝ} {VAll : Matrix (Fin n) (Fin kAll) ℝ}
    {VNext : Matrix (Fin n) (Fin rNext) ℝ} {BNext : Matrix (Fin rNext) (Fin rCur) ℝ}
    {tau aV aH aSv aS aM aU aUD aZD : ℝ}
    (hsub : LinearMap.range VCur.mulVecLin ≤ LinearMap.range VAll.mulVecLin)
    (hOrth : BlockStepOrthogonalization VCur R VNext BNext tau aV aH aSv aS aM aU aUD aZD)
    (hδ : blockGramDefect VCur < 1) (hℓ : 0 < blockQrLowerBound VCur aV) :
    let eps := (aV * Real.sqrt ((1 + blockGramDefect VCur) / (1 - blockGramDefect VCur)) +
      aH + aSv * (1 + aH)) * Matrix.spectralNorm R
    let N := (1 - orthProj VAll) * R; let COld := (orthProj VAll - orthProj VCur) * R
    aV * Real.sqrt ((1 + blockGramDefect VCur) / (1 - blockGramDefect VCur)) < 1 ∧
      (∀ j : ℕ, N.singularValue j - eps ≤ (hOrth.G + hOrth.ESv).singularValue j ∧
        (hOrth.G + hOrth.ESv).singularValue j ≤
          Real.sqrt (N.singularValue j ^ 2 + Matrix.spectralNorm COld ^ 2) + eps) ∧
      numericalRank (tau + eps) N ≤ numericalRank tau (hOrth.G + hOrth.ESv) ∧
      numericalRank tau (hOrth.G + hOrth.ESv) ≤
        numericalRank (tau - (Matrix.spectralNorm COld + eps)) N ∧
      (N.rank < numericalRank tau (hOrth.G + hOrth.ESv) →
        tau < Matrix.spectralNorm COld + eps) := by
  intro eps N COld
  have hproj_lt : aV * Real.sqrt ((1 + blockGramDefect VCur) / (1 - blockGramDefect VCur)) < 1 := by
    rw [Real.sqrt_div (by linarith [blockGramDefect_nonneg VCur]), ← mul_div_assoc,
      div_lt_one (Real.sqrt_pos.mpr (sub_pos.mpr hδ))]
    rw [blockQrLowerBound_def] at hℓ; linarith
  obtain ⟨hsv, hrk, hE⟩ := rank_decision_error_bound hOrth hδ
  have hRHat : hOrth.QPerp * (hOrth.G + hOrth.ESv) = (1 - orthProj VCur) * R +
      (hOrth.QPerp * (hOrth.G + hOrth.ESv) - (1 - orthProj VCur) * R) := by abel
  obtain ⟨_, _, _, hs_bds, hbr1, hbr2, hcross⟩ := prop_rank_selection hsub hRHat hE tau
  exact ⟨hproj_lt, fun j ↦ by simpa only [hsv j] using hs_bds j, by simpa only [hrk] using hbr1,
    by simpa only [hrk] using hbr2, fun hlt ↦ hcross (by simpa only [hrk] using hlt)⟩
end HouseholderRankDecisionError

section CoefficientEnvelopeAndAccumulation
/-- Affine constant-term factor `α_i^{env}` in `\label{eq:alpha-beta-envelope}`. -/
noncomputable def blockEnvAlpha (delta aS aH aAlpha rA : ℝ) : ℝ :=
  (1 + aS) * (1 + aH) *
    (Real.sqrt (1 + delta) * (2 + delta) + Real.sqrt (1 + delta) * aAlpha + rA)
theorem blockEnvAlpha_def (delta aS aH aAlpha rA : ℝ) :
    blockEnvAlpha delta aS aH aAlpha rA = (1 + aS) * (1 + aH) *
      (Real.sqrt (1 + delta) * (2 + delta) + Real.sqrt (1 + delta) * aAlpha + rA) := by rfl
theorem blockEnvAlpha_nonneg {delta aS aH aAlpha rA : ℝ} (hδ : 0 ≤ delta) (haS : 0 ≤ aS)
    (haH : 0 ≤ aH) (haAlpha : 0 ≤ aAlpha) (hrA : 0 ≤ rA) :
    0 ≤ blockEnvAlpha delta aS aH aAlpha rA := by rw [blockEnvAlpha_def]; positivity
/-- Affine recurrence factor `β_i^{env} = (1 + a_i^S) (1 + a_i^H) (s_{i-1} + r_i^B)`. -/
def blockEnvBeta (sPrev aS aH rB : ℝ) : ℝ := (1 + aS) * (1 + aH) * (sPrev + rB)
theorem blockEnvBeta_def (sPrev aS aH rB : ℝ) :
    blockEnvBeta sPrev aS aH rB = (1 + aS) * (1 + aH) * (sPrev + rB) := by rfl
theorem blockEnvBeta_nonneg {sPrev aS aH rB : ℝ} (hsPrev : 0 ≤ sPrev) (haS : 0 ≤ aS)
    (haH : 0 ≤ aH) (hrB : 0 ≤ rB) : 0 ≤ blockEnvBeta sPrev aS aH rB := by
  rw [blockEnvBeta_def]; positivity
/-- One-step affine coupling bound in Lemma `\label{lem:coefficient-envelope}`:
`b_{i+1} ≤ α_i^{env} ‖A‖_2 + β_i^{env} b_i`. -/
theorem coefficient_envelope_one_step {delta aS aH aAlpha rA rB sPrev normA bCur bNext : ℝ}
    {epsAlpha epsR normACur normR : ℝ} (haS : 0 ≤ aS) (haH : 0 ≤ aH)
    (hACur : normACur ≤ (1 + delta) * normA + epsAlpha)
    (hR : normR ≤ Real.sqrt (1 + delta) * normA + sPrev * bCur +
      Real.sqrt (1 + delta) * normACur + epsR)
    (hBNext : bNext ≤ (1 + aS) * (1 + aH) * normR)
    (hEpsA : epsAlpha ≤ aAlpha * normA) (hEpsR : epsR ≤ rA * normA + rB * bCur) :
    bNext ≤ blockEnvAlpha delta aS aH aAlpha rA * normA + blockEnvBeta sPrev aS aH rB * bCur := by
  have hmul := mul_le_mul_of_nonneg_left
    (hACur.trans (add_le_add_right hEpsA ((1 + delta) * normA))) (Real.sqrt_nonneg (1 + delta))
  have hR_le : normR ≤ (Real.sqrt (1 + delta) * (2 + delta) + Real.sqrt (1 + delta) * aAlpha + rA) *
      normA + (sPrev + rB) * bCur := by linarith
  calc bNext ≤ (1 + aS) * (1 + aH) * normR := hBNext
    _ ≤ (1 + aS) * (1 + aH) * ((Real.sqrt (1 + delta) * (2 + delta) +
          Real.sqrt (1 + delta) * aAlpha + rA) * normA + (sPrev + rB) * bCur) :=
        mul_le_mul_of_nonneg_left hR_le (by positivity)
    _ = blockEnvAlpha delta aS aH aAlpha rA * normA + blockEnvBeta sPrev aS aH rB * bCur := by
        rw [blockEnvAlpha_def, blockEnvBeta_def]; ring
/-- Lemma `\label{lem:coefficient-envelope}` (`\label{eq:affine-envelope}`) for norm sequences
indexed by `0 ≤ i < k` (`b 0 = 0`, `sPrev 0 = 0`). -/
theorem coefficient_envelope_of_norms {k : ℕ} {normA : ℝ}
    {b delta aS aH aAlpha rA rB epsAlpha epsR normACur normR : ℕ → ℝ}
    (hb0 : b 0 = 0) (hδ : ∀ i < k, 0 ≤ delta i)
    (haS : ∀ i < k, 0 ≤ aS i) (haH : ∀ i < k, 0 ≤ aH i)
    (haAlpha : ∀ i < k, 0 ≤ aAlpha i) (hrA : ∀ i < k, 0 ≤ rA i) (hrB : ∀ i < k, 0 ≤ rB i)
    (hACur : ∀ i < k, normACur i ≤ (1 + delta i) * normA + epsAlpha i)
    (hR : ∀ i < k, normR i ≤ Real.sqrt (1 + delta i) * normA +
      (if i = 0 then 0 else Real.sqrt (1 + delta (i - 1))) * b i +
      Real.sqrt (1 + delta i) * normACur i + epsR i)
    (hBNext : ∀ i < k, b (i + 1) ≤ (1 + aS i) * (1 + aH i) * normR i)
    (hEpsA : ∀ i < k, epsAlpha i ≤ aAlpha i * normA)
    (hEpsR : ∀ i < k, epsR i ≤ rA i * normA + rB i * b i) :
    let alpha := fun i ↦ blockEnvAlpha (delta i) (aS i) (aH i) (aAlpha i) (rA i)
    let beta := fun i ↦
      blockEnvBeta (if i = 0 then 0 else Real.sqrt (1 + delta (i - 1))) (aS i) (aH i) (rB i)
    ∀ i < k, 0 ≤ alpha i ∧ 0 ≤ beta i ∧ b (i + 1) ≤ alpha i * normA + beta i * b i ∧
      b (i + 1) ≤ normA * ∑ j ∈ Finset.range (i + 1),
        alpha j * ∏ ℓ ∈ Finset.Ico (j + 1) (i + 1), beta ℓ := by
  intro alpha beta
  have halpha_nn : ∀ i < k, 0 ≤ alpha i := fun i hi ↦
    blockEnvAlpha_nonneg (hδ i hi) (haS i hi) (haH i hi) (haAlpha i hi) (hrA i hi)
  have hbeta_nn : ∀ i < k, 0 ≤ beta i := fun i hi ↦
    blockEnvBeta_nonneg (by split_ifs <;> positivity) (haS i hi) (haH i hi) (hrB i hi)
  have hstep : ∀ i < k, b (i + 1) ≤ alpha i * normA + beta i * b i := fun i hi ↦
    coefficient_envelope_one_step (haS i hi) (haH i hi) (hACur i hi) (hR i hi)
      (hBNext i hi) (hEpsA i hi) (hEpsR i hi)
  refine fun i hi ↦ ⟨halpha_nn i hi, hbeta_nn i hi, hstep i hi, ?_⟩
  induction i with
  | zero =>
    simp only [Nat.reduceAdd, Finset.range_one, Finset.sum_singleton, Finset.Ico_self,
      Finset.prod_empty, mul_one]
    have h0 := hstep 0 hi; rw [hb0, mul_zero, add_zero] at h0; linarith
  | succ i ih =>
    have h2 := mul_le_mul_of_nonneg_left (ih (Nat.lt_of_succ_lt hi)) (hbeta_nn (i + 1) hi)
    have h3 : beta (i + 1) * (normA * ∑ j ∈ Finset.range (i + 1),
        alpha j * ∏ ℓ ∈ Finset.Ico (j + 1) (i + 1), beta ℓ) =
        normA * ∑ j ∈ Finset.range (i + 1),
          alpha j * ∏ ℓ ∈ Finset.Ico (j + 1) (i + 2), beta ℓ := by
      rw [← mul_assoc, mul_comm (beta (i + 1)) normA, mul_assoc, Finset.mul_sum]
      refine congrArg (normA * ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
      rw [mul_comm (beta (i + 1)), mul_assoc, ← Finset.prod_Ico_succ_top (Finset.mem_range.mp hj)]
    rw [Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty, mul_one, mul_add]
    linarith [hstep (i + 1) hi]
/-- Matrix-sequence instantiation of Lemma `\label{lem:coefficient-envelope}`
(`\label{eq:affine-envelope}`) for block Lanczos matrices `A`, `V i`, `B i`, `ACur i`, `R i`. -/
theorem coefficient_envelope {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {r : ℕ → ℕ}
    (V : ∀ i : ℕ, Matrix (Fin n) (Fin (r i)) ℝ)
    (B : ∀ i : ℕ, Matrix (Fin (r (i + 1))) (Fin (r i)) ℝ)
    (ACur : ∀ i : ℕ, Matrix (Fin (r i)) (Fin (r i)) ℝ)
    (R : ∀ i : ℕ, Matrix (Fin n) (Fin (r i)) ℝ)
    {aS aH aAlpha rA rB epsAlpha epsR : ℕ → ℝ}
    (haS : ∀ i < k, 0 ≤ aS i) (haH : ∀ i < k, 0 ≤ aH i)
    (haAlpha : ∀ i < k, 0 ≤ aAlpha i) (hrA : ∀ i < k, 0 ≤ rA i) (hrB : ∀ i < k, 0 ≤ rB i)
    (hACur : ∀ i < k, Matrix.spectralNorm (ACur i) ≤
      (1 + blockGramDefect (V i)) * Matrix.spectralNorm A + epsAlpha i)
    (hR : ∀ i < k, Matrix.spectralNorm (R i) ≤
      Real.sqrt (1 + blockGramDefect (V i)) * Matrix.spectralNorm A +
      (if i = 0 then 0 else Real.sqrt (1 + blockGramDefect (V (i - 1)))) *
        (Nat.rec 0 (fun j _ ↦ Matrix.spectralNorm (B j)) i) +
      Real.sqrt (1 + blockGramDefect (V i)) * Matrix.spectralNorm (ACur i) + epsR i)
    (hBNext : ∀ i < k, Matrix.spectralNorm (B i) ≤
      (1 + aS i) * (1 + aH i) * Matrix.spectralNorm (R i))
    (hEpsA : ∀ i < k, epsAlpha i ≤ aAlpha i * Matrix.spectralNorm A)
    (hEpsR : ∀ i < k, epsR i ≤ rA i * Matrix.spectralNorm A +
      rB i * (Nat.rec 0 (fun j _ ↦ Matrix.spectralNorm (B j)) i)) :
    let b : ℕ → ℝ := Nat.rec 0 fun j _ ↦ Matrix.spectralNorm (B j)
    let alpha := fun i ↦ blockEnvAlpha (blockGramDefect (V i)) (aS i) (aH i) (aAlpha i) (rA i)
    let beta := fun i ↦ blockEnvBeta
      (if i = 0 then 0 else Real.sqrt (1 + blockGramDefect (V (i - 1)))) (aS i) (aH i) (rB i)
    ∀ i < k, 0 ≤ alpha i ∧ 0 ≤ beta i ∧
      b (i + 1) ≤ alpha i * Matrix.spectralNorm A + beta i * b i ∧
      b (i + 1) ≤ Matrix.spectralNorm A * ∑ j ∈ Finset.range (i + 1),
        alpha j * ∏ ℓ ∈ Finset.Ico (j + 1) (i + 1), beta ℓ := by
  intro b alpha beta
  exact coefficient_envelope_of_norms rfl
    (fun i _ ↦ blockGramDefect_nonneg (V i)) haS haH haAlpha hrA hrB hACur hR hBNext hEpsA hEpsR
/-- Cumulative growth product `Π_k = max_{0 ≤ j ≤ i < k} ∏_{ℓ=j}^i max(1, β_ℓ^{env})`
(`1` when `k = 0`) from the accumulation remark (`main.tex:2955`). -/
noncomputable def blockCumulativeProd (beta : ℕ → ℝ) (k : ℕ) : ℝ :=
  if hk : 0 < k then
    let S := ((Finset.range k) ×ˢ (Finset.range k)).filter fun p : ℕ × ℕ ↦ p.1 ≤ p.2
    have hne : S.Nonempty := ⟨(0, 0), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk, Finset.mem_range.mpr hk⟩, le_rfl⟩⟩
    S.sup' hne fun p ↦ ∏ ℓ ∈ Finset.Icc p.1 p.2, max 1 (beta ℓ)
  else 1
/-- Uniform supremum `max_{i < k} α_i^{env}` (`0` when `k = 0`). -/
noncomputable def blockEnvAlphaSup (alpha : ℕ → ℝ) (k : ℕ) : ℝ :=
  if hk : 0 < k then (Finset.range k).sup' (Finset.nonempty_range_iff.mpr hk.ne') alpha else 0
private lemma prod_le_prod_of_subset_one_le {s t : Finset ℕ} {f : ℕ → ℝ} (hst : s ⊆ t)
    (hf : ∀ x ∈ t, 1 ≤ f x) : ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  classical
  rw [← Finset.prod_sdiff hst]
  have h1 : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg fun x hx ↦ le_trans zero_le_one (hf x (hst hx))
  have h2 : ∀ u : Finset ℕ, u ⊆ t → 1 ≤ ∏ x ∈ u, f x := fun u hu ↦ by
    induction u using Finset.induction_on with
    | empty => simp
    | @insert a u ha ih =>
      rw [Finset.prod_insert ha]
      exact one_le_mul_of_one_le_of_one_le (hf a (hu (Finset.mem_insert_self _ _)))
        (ih fun x hx ↦ hu (Finset.mem_insert_of_mem hx))
  exact le_mul_of_one_le_left h1 (h2 (t \ s) Finset.sdiff_subset)
private lemma prod_le_prod_of_nonneg {s : Finset ℕ} {f g : ℕ → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hle a (Finset.mem_insert_self _ _))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hle i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self _ _)).trans (hle a (Finset.mem_insert_self _ _)))
theorem one_le_blockCumulativeProd (beta : ℕ → ℝ) (k : ℕ) : 1 ≤ blockCumulativeProd beta k := by
  by_cases hk : 0 < k
  · rw [blockCumulativeProd]; split_ifs
    have h00 : (0, 0) ∈ ((Finset.range k) ×ˢ (Finset.range k)).filter fun p : ℕ × ℕ ↦ p.1 ≤ p.2 :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr hk, Finset.mem_range.mpr hk⟩, le_rfl⟩
    have hle := Finset.le_sup' (fun p : ℕ × ℕ ↦ ∏ ℓ ∈ Finset.Icc p.1 p.2, max 1 (beta ℓ)) h00
    simp only [Finset.Icc_self, Finset.prod_singleton] at hle
    exact (le_max_left 1 (beta 0)).trans hle
  · simp [blockCumulativeProd, hk]
theorem prod_Icc_le_blockCumulativeProd (beta : ℕ → ℝ) {k j i : ℕ} (hji : j ≤ i) (hik : i < k) :
    (∏ ℓ ∈ Finset.Icc j i, max 1 (beta ℓ)) ≤ blockCumulativeProd beta k := by
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) hik; rw [blockCumulativeProd]; split_ifs
  have hmem : (j, i) ∈ ((Finset.range k) ×ˢ (Finset.range k)).filter fun p : ℕ × ℕ ↦ p.1 ≤ p.2 :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (lt_of_le_of_lt hji hik), Finset.mem_range.mpr hik⟩, hji⟩
  exact Finset.le_sup' (fun p : ℕ × ℕ ↦ ∏ ℓ ∈ Finset.Icc p.1 p.2, max 1 (beta ℓ)) hmem
theorem blockCumulativeProd_eq_prod_range (beta : ℕ → ℝ) {k : ℕ} (hk : 0 < k) :
    blockCumulativeProd beta k = ∏ ℓ ∈ Finset.range k, max 1 (beta ℓ) := by
  refine le_antisymm ?_ ?_
  · rw [blockCumulativeProd]; split_ifs; refine Finset.sup'_le _ _ fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    exact prod_le_prod_of_subset_one_le (fun ℓ hℓ ↦ Finset.mem_range.mpr
      (lt_of_le_of_lt (Finset.mem_Icc.mp hℓ).2 hp.1.2)) fun ℓ _ ↦ le_max_left 1 (beta ℓ)
  · have hsub : Finset.range k ⊆ Finset.Icc 0 (k - 1) := fun ℓ hℓ ↦
      Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_pred_of_lt (Finset.mem_range.mp hℓ)⟩
    exact (prod_le_prod_of_subset_one_le hsub fun ℓ _ ↦ le_max_left 1 (beta ℓ)).trans
      (prod_Icc_le_blockCumulativeProd beta (Nat.zero_le _) (Nat.sub_lt hk Nat.one_pos))
/-- Polynomial/linear growth consequence of Lemma `\label{lem:coefficient-envelope}`
(`main.tex:2958`): `b (i + 1) ≤ ‖A‖_2 * (i + 1) * (max_{j < k} α_j^{env}) * Π_k`. -/
theorem coefficient_envelope_growth_bound {k : ℕ} {normA : ℝ} {b alpha beta : ℕ → ℝ}
    (hnormA : 0 ≤ normA) (halpha : ∀ j < k, 0 ≤ alpha j) (hbeta : ∀ j < k, 0 ≤ beta j)
    (henv : ∀ i < k, b (i + 1) ≤ normA * ∑ j ∈ Finset.range (i + 1),
      alpha j * ∏ ℓ ∈ Finset.Ico (j + 1) (i + 1), beta ℓ) :
    ∀ i < k, b (i + 1) ≤
      normA * ((i + 1 : ℕ) : ℝ) * blockEnvAlphaSup alpha k * blockCumulativeProd beta k := by
  intro i hi
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) hi
  have hterm : ∀ j ∈ Finset.range (i + 1), alpha j * (∏ ℓ ∈ Finset.Ico (j + 1) (i + 1), beta ℓ) ≤
      blockEnvAlphaSup alpha k * blockCumulativeProd beta k := fun j hj ↦ by
    have hj_lt : j < k := lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.succ_le_of_lt hi)
    have ha_le : alpha j ≤ blockEnvAlphaSup alpha k := by
      rw [blockEnvAlphaSup]; split_ifs; exact Finset.le_sup' alpha (Finset.mem_range.mpr hj_lt)
    have hp_le : (∏ ℓ ∈ Finset.Ico (j + 1) (i + 1), beta ℓ) ≤ blockCumulativeProd beta k := by
      rcases le_or_gt (i + 1) (j + 1) with hle | hlt
      · rw [Finset.Ico_eq_empty_of_le hle, Finset.prod_empty]; exact one_le_blockCumulativeProd _ _
      · have hprod1 := prod_le_prod_of_nonneg (s := Finset.Ico (j + 1) (i + 1)) (fun ℓ hℓ ↦
          hbeta ℓ (lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_Ico.mp hℓ).2) hi))
          (fun ℓ _ ↦ le_max_right 1 (beta ℓ))
        rw [show Finset.Ico (j + 1) (i + 1) = Finset.Icc (j + 1) i by
          ext ℓ; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega] at hprod1
        exact hprod1.trans (prod_Icc_le_blockCumulativeProd beta (Nat.lt_succ_iff.mp hlt) hi)
    have hp_nn : 0 ≤ ∏ ℓ ∈ Finset.Ico (j + 1) (i + 1), beta ℓ := Finset.prod_nonneg fun ℓ hℓ ↦
      hbeta ℓ (lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_Ico.mp hℓ).2) hi)
    exact mul_le_mul ha_le hp_le hp_nn ((halpha j hj_lt).trans ha_le)
  have hsum_le : (∑ j ∈ Finset.range (i + 1),
      alpha j * ∏ ℓ ∈ Finset.Ico (j + 1) (i + 1), beta ℓ) ≤
      ((i + 1 : ℕ) : ℝ) * (blockEnvAlphaSup alpha k * blockCumulativeProd beta k) := by
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using Finset.sum_le_sum hterm
  exact (henv i hi).trans <| (mul_le_mul_of_nonneg_left hsum_le hnormA).trans_eq (by ring)
/-- Log-sum sufficient condition for exponential bound on `Π_k` (`main.tex:2963`):
if `∑ ℓ < k, log (max 1 (beta ℓ)) ≤ C0`, then `blockCumulativeProd beta k ≤ exp C0`. -/
theorem blockCumulativeProd_le_exp_of_sum_log (beta : ℕ → ℝ) {k : ℕ} {C0 : ℝ}
    (hC0 : 0 ≤ C0) (hlog : ∑ ℓ ∈ Finset.range k, Real.log (max 1 (beta ℓ)) ≤ C0) :
    blockCumulativeProd beta k ≤ Real.exp C0 := by
  by_cases hk : 0 < k
  · rw [blockCumulativeProd_eq_prod_range beta hk]
    have hprod : ∏ ℓ ∈ Finset.range k, max 1 (beta ℓ) =
        Real.exp (∑ ℓ ∈ Finset.range k, Real.log (max 1 (beta ℓ))) := by
      rw [Real.exp_sum]; exact Finset.prod_congr rfl fun ℓ _ ↦
        (Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 (beta ℓ)))).symm
    rw [hprod]; exact Real.exp_le_exp.mpr hlog
  · rw [show blockCumulativeProd beta k = 1 by simp [blockCumulativeProd, hk]]
    exact Real.one_le_exp hC0
/-- Uniform perturbation bound (`main.tex:2965-2967`):
if `beta ℓ ≤ 1 + c * epsStar` for all `ℓ < k` and `c * k * epsStar ≤ C0` (`0 ≤ c, epsStar`),
then `blockCumulativeProd beta k ≤ exp C0`. -/
theorem blockCumulativeProd_le_exp_of_uniform_bound (beta : ℕ → ℝ) {k : ℕ} {c epsStar C0 : ℝ}
    (hc : 0 ≤ c) (heps : 0 ≤ epsStar) (hbeta : ∀ ℓ < k, beta ℓ ≤ 1 + c * epsStar)
    (hC0 : c * (k : ℝ) * epsStar ≤ C0) : blockCumulativeProd beta k ≤ Real.exp C0 := by
  refine blockCumulativeProd_le_exp_of_sum_log beta (le_trans (by positivity) hC0) ?_
  have hsum := Finset.sum_le_sum fun ℓ (hℓ : ℓ ∈ Finset.range k) ↦
    (Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 (beta ℓ)))).trans <|
      sub_le_iff_le_add.mpr (max_le (by linarith [mul_nonneg hc heps])
        (hbeta ℓ (Finset.mem_range.mp hℓ)) |>.trans_eq (add_comm _ _))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum; linarith
end CoefficientEnvelopeAndAccumulation

section Witness
private lemma isOrthonormalCols_of_fin4 {k : ℕ} {M : Matrix (Fin 4) (Fin k) ℝ}
    (h : Mᵀ * M = 1) : M.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr h
private lemma orthProj_of_isOrthonormalCols {m k : ℕ} {M : Matrix (Fin m) (Fin k) ℝ}
    (hM : M.IsOrthonormalCols) : orthProj M = M * Mᵀ := by
  have hinj : Function.Injective M.mulVec := fun x y hxy ↦ by
    have h0 := congrArg (Mᵀ *ᵥ ·) hxy
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.isOrthonormalCols_iff.mp hM,
      Matrix.one_mulVec, Matrix.one_mulVec] at h0
  rw [orthProj_def, Matrix.pinv_eq_of_mulVec_injective hinj,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.isOrthonormalCols_iff.mp hM, inv_one,
    Matrix.one_mul]
private lemma one_lt_numericalRank_two {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) {tau : ℝ}
    (M : Matrix (Fin m) (Fin k) ℝ) (h0 : tau < M.singularValue 0)
    (h1 : tau < M.singularValue 1) : 1 < numericalRank tau M := by
  classical
  rw [numericalRank_eq_filter_card]
  have hsub : ({0, 1} : Finset ℕ) ⊆ (Finset.range (min m k)).filter
      fun j ↦ tau < M.singularValue j := fun j hj ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_range] at hj ⊢
    rcases hj with rfl | rfl <;> exact ⟨by omega, by assumption⟩
  have hcard := (by decide : 2 ≤ ({0, 1} : Finset ℕ).card).trans (Finset.card_le_card hsub)
  omega
/-- Concrete non-vacuity witness instantiating Proposition `\label{prop:symmetrisation}`
(re-projected bound on `orthProj VCur`), Proposition `\label{prop:rank-selection}` and
`\label{eq:rank-decision-error}` with rank deflation `N.rank ≤ 1 < numericalRank (1/4) RHat`
and `COld ≠ 0`, and Lemma `\label{lem:coefficient-envelope}` with accumulation remark (`k = 2`). -/
theorem block_rank_selection_envelope_witness :
    let VPrev : Matrix (Fin 4) (Fin 1) ℝ := !![0; 0; 0; 1]
    let VCur : Matrix (Fin 4) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0; 0, 0]
    let VAll : Matrix (Fin 4) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 1; 0, 0, 0; 1, 0, 0]
    let R : Matrix (Fin 4) (Fin 2) ℝ := !![0, 0; 0, 0; 1, 0; 0, 1 / 2]
    let VNext : Matrix (Fin 4) (Fin 2) ℝ := !![0, 0; 0, 0; 1, 0; 0, 1]
    let BNext : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1 / 2]
    let tau : ℝ := 1 / 4; let a : ℝ := 1 / 16
    let N := (1 - orthProj VAll) * R; let COld := (orthProj VAll - orthProj VCur) * R
    let alpha := fun _ : ℕ ↦ blockEnvAlpha 0 (1 / 32) (1 / 32) (1 / 32) (1 / 32)
    let beta := fun i : ℕ ↦
      blockEnvBeta (if i = 0 then 0 else Real.sqrt (1 + 0)) (1 / 32) (1 / 32) (1 / 32)
    (VCurᵀ * VNext * BNext = 0 ∧ Matrix.spectralNorm VPrev = 1) ∧
      COld ≠ 0 ∧ N.rank ≤ 1 ∧ 1 < numericalRank tau R ∧
      (∃ _ : BlockStepOrthogonalization VCur R VNext BNext tau a a a a a a a a,
        blockGramDefect VCur < 1 ∧ 0 < blockQrLowerBound VCur a ∧
        tau < Matrix.spectralNorm COld +
          (a * Real.sqrt ((1 + blockGramDefect VCur) / (1 - blockGramDefect VCur)) +
            a + a * (1 + a)) * Matrix.spectralNorm R) ∧
      blockCumulativeProd beta 2 ≤ Real.exp (1 / 2) ∧
      (∀ b : ℕ → ℝ, b 0 = 0 → (∀ i < 2, b (i + 1) ≤ alpha i * 3 + beta i * b i) →
        b 2 ≤ 3 * 2 * blockEnvAlphaSup alpha 2 * blockCumulativeProd beta 2) := by
  intro VPrev VCur VAll R VNext BNext tau a N COld alpha beta
  have hVPrev_orth := isOrthonormalCols_of_fin4 (k := 1) (M := VPrev) <| by
    ext i j; fin_cases i; fin_cases j; simp [VPrev, Matrix.mul_apply, Fin.sum_univ_four]
  have hVPrev_norm : Matrix.spectralNorm VPrev = 1 := le_antisymm hVPrev_orth.spectralNorm_le_one
    (by simpa [hVPrev_orth.norm_toEuclideanLin] using
      Matrix.norm_toEuclideanLin_le_spectralNorm VPrev (EuclideanSpace.single 0 1))
  have hVCur_orth := isOrthonormalCols_of_fin4 (k := 2) (M := VCur) <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [VCur, Matrix.mul_apply, Fin.sum_univ_four]
  have hVNext_orth := isOrthonormalCols_of_fin4 (k := 2) (M := VNext) <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [VNext, Matrix.mul_apply, Fin.sum_univ_four]
  have hVAll_orth := isOrthonormalCols_of_fin4 (k := 3) (M := VAll) <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [VAll, Matrix.mul_apply, Fin.sum_univ_four]
  have hPCur_eq := orthProj_of_isOrthonormalCols hVCur_orth
  have hPAll_eq := orthProj_of_isOrthonormalCols hVAll_orth
  have hCOld_ne : COld ≠ 0 := fun h0 ↦ by
    have h31 := congrFun (congrFun h0 3) 1
    simp only [COld, hPAll_eq, hPCur_eq, Matrix.sub_mul, Matrix.mul_assoc, Matrix.sub_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, Fin.sum_univ_four,
      Fin.sum_univ_three, Fin.sum_univ_two] at h31
    norm_num [VAll, VCur, R] at h31
  have hN_rank : N.rank ≤ 1 := by
    have hfac : N = (!![0; 0; 1; 0] : Matrix (Fin 4) (Fin 1) ℝ) *
        (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) := by
      ext i j; simp only [N, hPAll_eq, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
        Matrix.transpose_apply, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_one]
      fin_cases i <;> fin_cases j <;> norm_num [VAll, R]
    rw [hfac]; exact (Matrix.rank_mul_le_left _ _).trans
      (by simpa using (!![0; 0; 1; 0] : Matrix (Fin 4) (Fin 1) ℝ).rank_le_card_width)
  have hR_eq_mul : R = VNext * BNext := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [R, VNext, BNext, Matrix.mul_apply, Fin.sum_univ_two]
  have hBNext_sv1 : (1 / 2 : ℝ) ≤ BNext.singularValue 1 := by
    have hlo : ∀ x : EuclideanSpace ℝ (Fin 2), (1 / 2 : ℝ) * ‖x‖ ≤ ‖BNext.toEuclideanLin x‖ :=
      fun x ↦ (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp <| by
        rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
          Fin.sum_univ_two]
        have h0 : (BNext.toEuclideanLin x).ofLp 0 = x.ofLp 0 := by
          change (BNext *ᵥ x.ofLp) 0 = _; simp [BNext, Matrix.mulVec, dotProduct]
        have h1 : (BNext.toEuclideanLin x).ofLp 1 = (1 / 2 : ℝ) * x.ofLp 1 := by
          change (BNext *ᵥ x.ofLp) 1 = _; simp [BNext, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rw [h0, h1]; simp only [Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
    have hmin := hlo (BNext.toEuclideanLin.rightSingularBasis ⟨1, by simp⟩)
    rwa [BNext.toEuclideanLin.rightSingularBasis.orthonormal.1 ⟨1, by simp⟩, mul_one,
      BNext.toEuclideanLin.norm_apply_rightSingularBasis ⟨1, by simp⟩, ← Matrix.singularValue_def]
      at hmin
  have hlt1 := lt_of_lt_of_le (by norm_num : (1 / 4 : ℝ) < 1 / 2) hBNext_sv1
  have hlt0 := lt_of_lt_of_le (by norm_num : (1 / 4 : ℝ) < 1 / 2)
    (hBNext_sv1.trans (BNext.singularValue_antitone (by omega : 0 ≤ 1)))
  have hR_nrank : 1 < numericalRank tau R := one_lt_numericalRank_two (by omega) (by omega) R
    (by simpa [hR_eq_mul, hVNext_orth.singularValue_mul_left, tau] using hlt0)
    (by simpa [hR_eq_mul, hVNext_orth.singularValue_mul_left, tau] using hlt1)
  have hsub : LinearMap.range VCur.mulVecLin ≤ LinearMap.range VAll.mulVecLin := by
    rintro _ ⟨v, rfl⟩; refine ⟨![0, v 0, v 1], ?_⟩
    ext i; fin_cases i <;> simp [VAll, VCur, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Fin.sum_univ_two]
  have ha_nn : 0 ≤ a := by norm_num [a]
  have hz0 : ∀ {l k : ℕ} (M : Matrix (Fin l) (Fin k) ℝ),
      Matrix.spectralNorm (0 : Matrix (Fin l) (Fin k) ℝ) ≤ a * Matrix.spectralNorm M := fun M ↦ by
    rw [Matrix.spectralNorm_zero]; exact mul_nonneg ha_nn (Matrix.spectralNorm_nonneg M)
  have h00_20 : (0 : Matrix (Fin 2) (Fin 0) ℝ)ᵀ * (0 : Matrix (Fin 2) (Fin 0) ℝ) - 1 = 0 := by
    ext i; exact i.elim0
  let hOrth : BlockStepOrthogonalization VCur R VNext BNext tau a a a a a a a a :=
    { hrCur_pos := by omega, hrCur_le := by omega, d := 0, Q := VCur, QPerp := VNext, R11 := 1
      C := 0, G := BNext, EV := 0, EH := 0, ESv := 0, UJ := 1, UD := 0, SigmaD := 0, ZD := 0
      ES := 0, EM := 0, hQ := hVCur_orth, hQPerp := hVNext_orth
      hQ_orth := by ext i j; fin_cases i <;> fin_cases j <;>
        simp [VCur, VNext, Matrix.mul_apply, Fin.sum_univ_four]
      hQ_compl := by ext i j; fin_cases i <;> fin_cases j <;>
        (simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two];
         norm_num [VCur, VNext, Matrix.one_apply])
      hR11_tri := Matrix.blockTriangular_one, hQR := by simp, hEV_le := hz0 _
      hC_eq := by ext i j; fin_cases i <;> fin_cases j <;>
        simp [VCur, R, Matrix.mul_apply, Fin.sum_univ_four]
      hG_eq := by ext i j; fin_cases i <;> fin_cases j <;>
        simp [BNext, VNext, R, Matrix.mul_apply, Fin.sum_univ_four]
      hEH_le := hz0 _, hESv_le := hz0 _, hSigmaD_diag := Matrix.isDiag_zero
      hSigmaD_nonneg := fun k ↦ k.elim0, hSigmaD_le_tau := fun k ↦ k.elim0
      hG_svd := by simp, hES_le := hz0 _, hVNext := by simp, hEM_le := by simpa using ha_nn
      hBNext_rank := fun _ ↦ le_antisymm (by simpa using BNext.rank_le_card_height) <| by
        have hmul : BNext * (!![1, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [BNext, Matrix.mul_apply, Fin.sum_univ_two]
        simpa [hmul] using Matrix.rank_mul_le_left BNext (!![1, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ)
      hBNext_le := fun _ ↦
        le_mul_of_one_le_left (Matrix.spectralNorm_nonneg BNext) (by norm_num [a])
      hUJ_gram := by simp [Matrix.spectralNorm_zero, ha_nn]
      hUD_gram := by rw [h00_20, Matrix.spectralNorm_zero]; exact ha_nn
      hZD_gram := by rw [h00_20, Matrix.spectralNorm_zero]; exact ha_nn
      htau_nonneg := by norm_num [tau], haV_nonneg := ha_nn, haH_nonneg := ha_nn
      haSv_nonneg := ha_nn, haS_nonneg := ha_nn, haM_nonneg := ha_nn, haU_nonneg := ha_nn
      haUD_nonneg := ha_nn, haZD_nonneg := ha_nn }
  have hδ0 : blockGramDefect VCur = 0 := by
    rw [blockGramDefect_def, Matrix.isOrthonormalCols_iff.mp hVCur_orth, sub_self,
      Matrix.spectralNorm_zero]
  have hδ_lt : blockGramDefect VCur < 1 := by rw [hδ0]; norm_num
  have hℓ_pos : 0 < blockQrLowerBound VCur a := by rw [blockQrLowerBound_def, hδ0]; norm_num [a]
  obtain ⟨_, _, _, _, hcross⟩ :=
    rank_decision_bracket_of_blockStepOrthogonalization hsub hOrth hδ_lt hℓ_pos
  have hBNext_nrank : 1 < numericalRank tau (hOrth.G + hOrth.ESv) := by
    rw [show hOrth.G + hOrth.ESv = BNext by change BNext + 0 = BNext; simp]
    exact one_lt_numericalRank_two (by decide) (by decide) BNext hlt0 hlt1
  have hcum : blockCumulativeProd beta 2 ≤ Real.exp (1 / 2) :=
    blockCumulativeProd_le_exp_of_uniform_bound beta (c := 4) (epsStar := 1 / 32)
      (by norm_num) (by norm_num) (fun _ _ ↦ by
        dsimp [beta]; rw [blockEnvBeta_def]; split_ifs <;> norm_num) (by norm_num)
  have hVCurTR : VCurᵀ * R = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [VCur, R, Matrix.mul_apply, Fin.sum_univ_four]
  have hRep : (1 - orthProj VCur) * R + 0 = VNext * BNext + 0 := by
    rw [add_zero, add_zero, Matrix.sub_mul, Matrix.one_mul, hPCur_eq, Matrix.mul_assoc,
      hVCurTR, Matrix.mul_zero, sub_zero, hR_eq_mul]
  have hVCVNext : VCurᵀ * VNext * BNext = 0 := by
    have hnorm0 := block_symmetrisation_reprojected_bound hRep
    simp only [Matrix.spectralNorm_zero, add_zero, mul_zero] at hnorm0
    exact (Matrix.spectralNorm_eq_zero_iff _).mp
      (le_antisymm hnorm0 (Matrix.spectralNorm_nonneg _))
  refine ⟨⟨hVCVNext, hVPrev_norm⟩, hCOld_ne, hN_rank, hR_nrank,
    ⟨hOrth, hδ_lt, hℓ_pos, hcross (lt_of_le_of_lt hN_rank hBNext_nrank)⟩, hcum, ?_⟩
  intro b hb0 hbstep
  have hstep1 := hbstep 0 (by omega); rw [hb0, mul_zero, add_zero] at hstep1
  have hβ1_nn : 0 ≤ beta 1 := by dsimp [beta]; rw [blockEnvBeta_def]; positivity
  have halpha_nn : ∀ j < 2, 0 ≤ alpha j := fun _ _ ↦
    blockEnvAlpha_nonneg le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbeta_nn : ∀ j < 2, 0 ≤ beta j := fun j _ ↦ by
    dsimp [beta]; rw [blockEnvBeta_def]; split_ifs <;> positivity
  have henv : ∀ i < 2, b (i + 1) ≤ (3 : ℝ) * ∑ j ∈ Finset.range (i + 1),
      alpha j * ∏ ℓ ∈ Finset.Ico (j + 1) (i + 1), beta ℓ := fun i hi ↦ by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simp only [Nat.reduceAdd, Finset.range_one, Finset.sum_singleton, Finset.Ico_self,
        Finset.prod_empty, mul_one]; exact hstep1.trans_eq (mul_comm _ _)
    · simp only [Nat.reduceAdd, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
        Finset.Ico_self, Finset.prod_empty, mul_one, show Finset.Ico 1 2 = {1} by decide,
        Finset.prod_singleton]
      calc b 2 ≤ alpha 1 * 3 + beta 1 * b 1 := hbstep 1 (by omega)
        _ ≤ alpha 1 * 3 + beta 1 * (alpha 0 * 3) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hstep1 hβ1_nn)
        _ = 3 * (alpha 0 * beta 1 + alpha 1) := by ring
  simpa using coefficient_envelope_growth_bound (by norm_num : (0 : ℝ) ≤ 3)
    halpha_nn hbeta_nn henv 1 (by omega)
end Witness

end Papers.arxiv_2609_08066
