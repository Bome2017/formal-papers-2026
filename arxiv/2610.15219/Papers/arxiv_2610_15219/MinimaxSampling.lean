module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Padovan, "Non-Intrusive Balancing
   for Data-Driven Model Reduction with Oblique Projections", arXiv:2610.15219 (v1),
   https://arxiv.org/abs/2610.15219. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2610_15219.LinearGramians

import PaperLib.Analysis.Matrix.RayleighBound
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Minimax Initial-Condition Sampling, Empirical Gramians, and Checkpointing

Formalizes Theorem 2 (`L492–508`), nonlinear empirical Gramians with linear/full-state recoveries
(`§2.1.2`, `L514–545`), and quadrature/checkpointing factorizations with linear FOM exactness and
nonlinear FOM non-invariance (`§2.1.3`, `L548–644`) of Padovan (2026, `arXiv:2610.15219v1`) under
standard Lean axioms.

-/

public section

namespace Papers.arxiv_2610_15219

open MeasureTheory
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

private lemma mul_toEuclideanLin_apply' {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private lemma one_toEuclideanLin_apply' {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x = x := by
  ext i; exact congrFun (Matrix.one_mulVec x.ofLp) i

private lemma inner_toEuclideanLin_transpose' {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  have hconj : Aᵀ = Aᴴ := by rw [← Matrix.ext_iff]; intro i j; simp [Matrix.conjTranspose_apply]
  rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

private lemma toEuclideanLin_orthProjRange_eq_zero {n l : ℕ} (M : Matrix (Fin n) (Fin l) ℝ)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ (LinearMap.range M.toEuclideanLin)ᗮ) :
    (orthProjRange M).toEuclideanLin v = 0 := by
  have hmem : (orthProjRange M).toEuclideanLin v ∈ LinearMap.range M.toEuclideanLin :=
    ⟨M.pinv.toEuclideanLin v, by rw [← mul_toEuclideanLin_apply', ← orthProjRange_def]⟩
  have h0 : ⟪(orthProjRange M).toEuclideanLin v, (orthProjRange M).toEuclideanLin v⟫_ℝ = 0 := by
    rw [inner_toEuclideanLin_transpose', (isSymm_orthProjRange M).eq, ← mul_toEuclideanLin_apply',
      orthProjRange_mul_self]; exact inner_eq_zero_symm.mp (hv _ hmem)
  exact inner_self_eq_zero.mp h0

private lemma mem_orth_span_castLE {n m : ℕ} (hm : m ≤ n)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) {k : Fin n} (hk : m ≤ (k : ℕ)) :
    u k ∈ (Submodule.span ℝ (Set.range fun i : Fin m ↦ u (Fin.castLE hm i)))ᗮ := by
  rw [Submodule.mem_orthogonal]; intro w hw
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
    (fun c _ _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hw
  rintro _ ⟨i, rfl⟩
  exact u.orthonormal.2 fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega

private lemma eigenvalues₀_cast_antitone {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsHermitian) :
    Antitone fun k : Fin n ↦ hW.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm k) :=
  fun _ _ hab ↦ hW.eigenvalues₀_antitone <| by
    rw [Fin.le_iff_val_le_val, Fin.val_cast, Fin.val_cast]; exact Fin.le_iff_val_le_val.mp hab

private lemma spectralNorm_one_sub_orthProjRange_le_one {n l : ℕ}
    (M : Matrix (Fin n) (Fin l) ℝ) : Matrix.spectralNorm (1 - orthProjRange M) ≤ 1 := by
  refine (Matrix.spectralNorm_le_iff zero_le_one).mpr fun x ↦ ?_
  set P := 1 - orthProjRange M
  by_cases hx : ‖P.toEuclideanLin x‖ = 0
  · rw [hx]; exact mul_nonneg zero_le_one (norm_nonneg x)
  · have hpos : 0 < ‖P.toEuclideanLin x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
    have hsq : ‖P.toEuclideanLin x‖ ^ 2 ≤ ‖x‖ * ‖P.toEuclideanLin x‖ := by
      rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_transpose',
        (isSymm_one_sub_orthProjRange M).eq, ← mul_toEuclideanLin_apply',
        one_sub_orthProjRange_mul_self]; exact real_inner_le_norm _ _
    exact le_of_mul_le_mul_right (by simpa only [sq, one_mul] using hsq) hpos

private lemma hankelProjError_bound_of_psd_and_norm {n qR l : ℕ}
    (X : Matrix (Fin n) (Fin qR) ℝ) (X₀ : Matrix (Fin n) (Fin l) ℝ)
    {W_O : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ} (hWO : W_O.PosSemidef)
    (hγ : Matrix.spectralNorm W_O ≤ γ) :
    Real.sqrt
        (Matrix.spectralNorm (Xᵀ * (1 - orthProjRange X₀) * W_O * (1 - orthProjRange X₀) * X)) ≤
      Real.sqrt γ * Real.sqrt
        (Matrix.spectralNorm ((1 - orthProjRange X₀) * (X * Xᵀ) * (1 - orthProjRange X₀))) := by
  set P := 1 - orthProjRange X₀; set S := Matrix.posSemidefRpow (1 / 2 : ℝ) W_O
  have hPs : Pᵀ = P := (isSymm_one_sub_orthProjRange X₀).eq
  have hSs : Sᵀ = S := (Matrix.isSymm_posSemidefRpow _ _).eq
  have hSsq : S * S = W_O := by
    rw [Matrix.posSemidefRpow_mul_posSemidefRpow hWO, add_halves,
      Matrix.posSemidefRpow_one hWO.isHermitian]
  have hLHS : Xᵀ * P * W_O * P * X = (S * P * X)ᵀ * (S * P * X) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hPs, hSs, ← hSsq]; simp only [Matrix.mul_assoc]
  have hDO : P * W_O * P = (S * P)ᵀ * (S * P) := by
    rw [Matrix.transpose_mul, hPs, hSs, ← hSsq]; simp only [Matrix.mul_assoc]
  have hDR : P * (X * Xᵀ) * P = (P * X) * (P * X)ᵀ := by
    rw [Matrix.transpose_mul, hPs]; simp only [Matrix.mul_assoc]
  have hP : Matrix.spectralNorm P ≤ 1 := spectralNorm_one_sub_orthProjRange_le_one X₀
  have hPW : Matrix.spectralNorm (P * W_O) ≤ Matrix.spectralNorm W_O :=
    (Matrix.spectralNorm_mul_le P W_O).trans
      ((mul_le_mul_of_nonneg_right hP (Matrix.spectralNorm_nonneg W_O)).trans_eq (one_mul _))
  have hPW_le : Matrix.spectralNorm (P * W_O * P) ≤ γ :=
    (Matrix.spectralNorm_mul_le _ P).trans <|
      ((mul_le_mul_of_nonneg_left hP (Matrix.spectralNorm_nonneg _)).trans_eq
        (mul_one _)).trans (hPW.trans hγ)
  have hprod : S * P * X = (S * P) * (P * X) := by
    calc S * P * X = S * (P * P) * X := by rw [one_sub_orthProjRange_mul_self]
      _ = (S * P) * (P * X) := by simp only [Matrix.mul_assoc]
  have hstep : Matrix.spectralNorm (S * P * X) ≤
      Real.sqrt (Matrix.spectralNorm (P * W_O * P)) *
        Real.sqrt (Matrix.spectralNorm (P * (X * Xᵀ) * P)) := by
    rw [hDO, hDR, Matrix.spectralNorm_transpose_mul_self, Matrix.spectralNorm_mul_transpose_self,
      Real.sqrt_sq (Matrix.spectralNorm_nonneg _), Real.sqrt_sq (Matrix.spectralNorm_nonneg _),
      hprod]; exact Matrix.spectralNorm_mul_le _ _
  rw [hLHS, Matrix.spectralNorm_transpose_mul_self, Real.sqrt_sq (Matrix.spectralNorm_nonneg _)]
  exact hstep.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hPW_le) (Real.sqrt_nonneg _))

private lemma mul_col {l m : ℕ} (A : Matrix (Fin l) (Fin m) ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    A * Matrix.of (fun r (_ : Fin 1) ↦ u.ofLp r) =
      Matrix.of fun i (_ : Fin 1) ↦ (A.toEuclideanLin u).ofLp i := by
  rw [← Matrix.ext_iff]; intro i c; rcases Subsingleton.elim c 0 with rfl
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

private lemma spectralNorm_col {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    Matrix.spectralNorm (Matrix.of fun r (_ : Fin 1) ↦ u.ofLp r) = ‖u‖ := by
  set C : Matrix (Fin m) (Fin 1) ℝ := Matrix.of fun r _ ↦ u.ofLp r
  have h1 : ∀ z : EuclideanSpace ℝ (Fin 1), |z.ofLp 0| = ‖z‖ := fun z ↦ by
    have hsq : ‖z‖ ^ 2 = z.ofLp 0 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Real.norm_eq_abs, sq_abs]
    rw [← Real.sqrt_sq_eq_abs, ← hsq, Real.sqrt_sq (norm_nonneg z)]
  have happ : ∀ z : EuclideanSpace ℝ (Fin 1), ‖C.toEuclideanLin z‖ = ‖u‖ * ‖z‖ := fun z ↦ by
    have hz : C.toEuclideanLin z = z.ofLp 0 • u := by
      ext r; simp only [C, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hz, norm_smul, Real.norm_eq_abs, h1 z, mul_comm]
  refine le_antisymm ((Matrix.spectralNorm_le_iff (norm_nonneg u)).mpr fun z ↦ (happ z).le) ?_
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hle := Matrix.norm_toEuclideanLin_le_spectralNorm C e0
  rwa [happ e0, show ‖e0‖ = 1 by simp [e0], mul_one, mul_one] at hle

private lemma rankOne_observability_eval {n qR l : ℕ} (X : Matrix (Fin n) (Fin qR) ℝ)
    (X₀ : Matrix (Fin n) (Fin l) ℝ) {γ : ℝ} (hγ : 0 ≤ γ) {v : EuclideanSpace ℝ (Fin n)}
    (hv_norm : ‖v‖ = 1) (hv_ker : (orthProjRange X₀).toEuclideanLin v = 0) :
    let W_O : Matrix (Fin n) (Fin n) ℝ := γ • Matrix.vecMulVec v.ofLp v.ofLp
    W_O.PosSemidef ∧ Matrix.spectralNorm W_O ≤ γ ∧
      orthProjRange X₀ * W_O * orthProjRange X₀ = 0 ∧
      Real.sqrt
        (Matrix.spectralNorm (Xᵀ * (1 - orthProjRange X₀) * W_O * (1 - orthProjRange X₀) * X)) =
        Real.sqrt γ * Real.sqrt ⟪v, (X * Xᵀ).toEuclideanLin v⟫_ℝ := by
  intro W_O; let Y : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun r _ ↦ (Real.sqrt γ • v).ofLp r
  have hYY : Y * Yᵀ = W_O := by
    rw [← Matrix.ext_iff]; intro i j
    simp only [Y, W_O, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PiLp.smul_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    rw [show (Real.sqrt γ * v.ofLp i) * (Real.sqrt γ * v.ofLp j) =
      Real.sqrt γ ^ 2 * (v.ofLp i * v.ofLp j) by ring, Real.sq_sqrt hγ]
  have hWO_psd : W_O.PosSemidef := by
    rw [← hYY]
    simpa only [Matrix.transpose_transpose] using Matrix.posSemidef_transpose_mul_self Yᵀ
  have hWO_norm : Matrix.spectralNorm W_O ≤ γ := by
    rw [← hYY, Matrix.spectralNorm_mul_transpose_self, spectralNorm_col, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg γ), hv_norm, mul_one, Real.sq_sqrt hγ]
  have hPY : orthProjRange X₀ * Y = 0 := by
    rw [mul_col, map_smul, hv_ker, smul_zero, ← Matrix.ext_iff]; intro _ _; rfl
  have hPWO : orthProjRange X₀ * W_O * orthProjRange X₀ = 0 := by
    rw [← hYY, show orthProjRange X₀ * (Y * Yᵀ) * orthProjRange X₀ =
      (orthProjRange X₀ * Y) * (orthProjRange X₀ * Y)ᵀ by
        rw [Matrix.transpose_mul, (isSymm_orthProjRange X₀).eq]; simp only [Matrix.mul_assoc],
      hPY, Matrix.zero_mul]
  have hPperpY : (1 - orthProjRange X₀) * Y = Y := by
    rw [Matrix.sub_mul, Matrix.one_mul, hPY, sub_zero]
  have hmat : Xᵀ * (1 - orthProjRange X₀) * W_O * (1 - orthProjRange X₀) * X =
      (Xᵀ * Y) * (Xᵀ * Y)ᵀ := by
    calc Xᵀ * (1 - orthProjRange X₀) * W_O * (1 - orthProjRange X₀) * X
        = Xᵀ * ((1 - orthProjRange X₀) * Y) * (((1 - orthProjRange X₀) * Y)ᵀ * X) := by
          rw [← hYY, Matrix.transpose_mul, (isSymm_one_sub_orthProjRange X₀).eq]
          simp only [Matrix.mul_assoc]
      _ = (Xᵀ * Y) * (Xᵀ * Y)ᵀ := by rw [hPperpY, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hnorm_sq : ‖Xᵀ.toEuclideanLin v‖ = Real.sqrt ⟪v, (X * Xᵀ).toEuclideanLin v⟫_ℝ := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      mul_toEuclideanLin_apply' X Xᵀ v, inner_toEuclideanLin_transpose',
      Matrix.transpose_transpose, real_inner_comm]
  refine ⟨hWO_psd, hWO_norm, hPWO, ?_⟩
  rw [hmat, Matrix.spectralNorm_mul_transpose_self, Real.sqrt_sq (Matrix.spectralNorm_nonneg _),
    mul_col, map_smul, spectralNorm_col, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg γ), hnorm_sq]

/-- Spectral-norm ball `{W_O ⪰ 0 : ‖W_O‖ ≤ γ}` of positive semidefinite observability Gramians. -/
def observabilityBall (n : ℕ) (γ : ℝ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {W_O | W_O.PosSemidef ∧ Matrix.spectralNorm W_O ≤ γ}
theorem observabilityBall_def (n : ℕ) (γ : ℝ) :
    observabilityBall n γ = {W_O | W_O.PosSemidef ∧ Matrix.spectralNorm W_O ≤ γ} := by rfl
@[simp, grind =] theorem mem_observabilityBall_iff {n : ℕ} {γ : ℝ}
    {W_O : Matrix (Fin n) (Fin n) ℝ} :
    W_O ∈ observabilityBall n γ ↔ W_O.PosSemidef ∧ Matrix.spectralNorm W_O ≤ γ := by rfl

/-- Spectral-norm Hankel projection error `√‖Xᵀ (I - ℙ_{X₀}) W_O (I - ℙ_{X₀}) X‖`. -/
noncomputable def hankelProjError {n qR l : ℕ} (X : Matrix (Fin n) (Fin qR) ℝ)
    (X₀ : Matrix (Fin n) (Fin l) ℝ) (W_O : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.sqrt (Matrix.spectralNorm (Xᵀ * (1 - orthProjRange X₀) * W_O * (1 - orthProjRange X₀) * X))
theorem hankelProjError_def {n qR l : ℕ} (X : Matrix (Fin n) (Fin qR) ℝ)
    (X₀ : Matrix (Fin n) (Fin l) ℝ) (W_O : Matrix (Fin n) (Fin n) ℝ) :
    hankelProjError X X₀ W_O = Real.sqrt
      (Matrix.spectralNorm (Xᵀ * (1 - orthProjRange X₀) * W_O * (1 - orthProjRange X₀) * X)) := by
  rfl

/-- For any factor `Y` with `Y * Yᵀ = W_O`, `‖Yᵀ X - (ℙ_{X₀} Y)ᵀ X‖ = hankelProjError X X₀ W_O`. -/
theorem spectralNorm_hankel_sub_eq_hankelProjError {n qR qO l : ℕ}
    (X : Matrix (Fin n) (Fin qR) ℝ) (X₀ : Matrix (Fin n) (Fin l) ℝ)
    {Y : Matrix (Fin n) (Fin qO) ℝ} {W_O : Matrix (Fin n) (Fin n) ℝ} (hY : Y * Yᵀ = W_O) :
    Matrix.spectralNorm (Yᵀ * X - (orthProjRange X₀ * Y)ᵀ * X) = hankelProjError X X₀ W_O := by
  have hPs : (1 - orthProjRange X₀)ᵀ = 1 - orthProjRange X₀ :=
    (isSymm_one_sub_orthProjRange X₀).eq
  have hdiff : Yᵀ * X - (orthProjRange X₀ * Y)ᵀ * X = ((1 - orthProjRange X₀) * Y)ᵀ * X := by
    symm; rw [Matrix.transpose_mul, hPs, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
      Matrix.transpose_mul, (isSymm_orthProjRange X₀).eq]
  have hgram : (((1 - orthProjRange X₀) * Y)ᵀ * X)ᵀ * (((1 - orthProjRange X₀) * Y)ᵀ * X) =
      Xᵀ * (1 - orthProjRange X₀) * W_O * (1 - orthProjRange X₀) * X := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul, hPs, ← hY]
    simp only [Matrix.mul_assoc]
  rw [hdiff, hankelProjError_def, ← hgram, Matrix.spectralNorm_transpose_mul_self,
    Real.sqrt_sq (Matrix.spectralNorm_nonneg _)]

/-- Worst-case Hankel projection error `sup_{W_O ∈ 𝒪_γ} ‖H - H̃‖` over `observabilityBall n γ`. -/
noncomputable def worstCaseHankelError {n qR l : ℕ} (X : Matrix (Fin n) (Fin qR) ℝ)
    (X₀ : Matrix (Fin n) (Fin l) ℝ) (γ : ℝ) : ℝ :=
  sSup (hankelProjError X X₀ '' observabilityBall n γ)
theorem worstCaseHankelError_def {n qR l : ℕ} (X : Matrix (Fin n) (Fin qR) ℝ)
    (X₀ : Matrix (Fin n) (Fin l) ℝ) (γ : ℝ) :
    worstCaseHankelError X X₀ γ = sSup (hankelProjError X X₀ '' observabilityBall n γ) := by rfl

/-- Orthonormal eigenbasis of a real symmetric `n × n` matrix ordered by `eigenvalues₀`. -/
noncomputable def sortedEigenvectorBasis {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsHermitian) : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hW).eigenvectorBasis
    (finrank_euclideanSpace.trans (Fintype.card_fin n))
theorem sortedEigenvectorBasis_def {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian) :
    sortedEigenvectorBasis hW = (Matrix.isSymmetric_toEuclideanLin_iff.mpr hW).eigenvectorBasis
      (finrank_euclideanSpace.trans (Fintype.card_fin n)) := by rfl

/-- Each `sortedEigenvectorBasis hW k` has eigenvalue `hW.eigenvalues₀` at cast index `k`. -/
theorem toEuclideanLin_sortedEigenvectorBasis {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsHermitian) (k : Fin n) :
    W.toEuclideanLin (sortedEigenvectorBasis hW k) =
      hW.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm k) • sortedEigenvectorBasis hW k := by
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n :=
    finrank_euclideanSpace.trans (Fintype.card_fin n)
  set hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hW
  rw [sortedEigenvectorBasis_def, hT.apply_eigenvectorBasis hn k,
    hT.eigenvalues_cast hn finrank_euclideanSpace (Fintype.card_fin n).symm k]; rfl

/-- **Dominant-eigenspace Hankel error evaluation**: when `range X₀` spans the leading `ℓ`
eigenvectors of `W_R = X Xᵀ`, `‖(I - ℙ_{X₀}) W_R (I - ℙ_{X₀})‖ = λ_{ℓ+1}` and
`worstCaseHankelError X X₀ γ = √γ √λ_{ℓ+1}`. -/
theorem worstCaseHankelError_dominant_eigenspace {n qR l ℓ : ℕ}
    {X : Matrix (Fin n) (Fin qR) ℝ} (hWR_pd : (X * Xᵀ).PosDef) (hℓ : ℓ < n) {γ : ℝ} (hγ : 0 ≤ γ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (hu : ∀ k : Fin n, (X * Xᵀ).toEuclideanLin (u k) =
      hWR_pd.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm k) • u k)
    {X₀ : Matrix (Fin n) (Fin l) ℝ}
    (hX₀ : LinearMap.range X₀.toEuclideanLin =
      Submodule.span ℝ (Set.range fun i : Fin ℓ ↦ u (Fin.castLE hℓ.le i))) :
    let idxℓ : Fin (Fintype.card (Fin n)) := Fin.cast (Fintype.card_fin n).symm ⟨ℓ, hℓ⟩
    Matrix.spectralNorm ((1 - orthProjRange X₀) * (X * Xᵀ) * (1 - orthProjRange X₀)) =
        hWR_pd.isHermitian.eigenvalues₀ idxℓ ∧
      (∀ W_O ∈ observabilityBall n γ,
        hankelProjError X X₀ W_O ≤ Real.sqrt γ * Real.sqrt (hWR_pd.isHermitian.eigenvalues₀ idxℓ)) ∧
      worstCaseHankelError X X₀ γ =
        Real.sqrt γ * Real.sqrt (hWR_pd.isHermitian.eigenvalues₀ idxℓ) := by
  classical
  intro idxℓ; set hWR := hWR_pd.isHermitian
  set lam : Fin n → ℝ := fun k ↦ hWR.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm k)
  have hlam_nn : ∀ k : Fin n, 0 ≤ lam k := fun _ ↦ hWR_pd.posSemidef.eigenvalues₀_nonneg _
  let Pperp := 1 - orthProjRange X₀; let M := Pperp * (X * Xᵀ) * Pperp
  let μ : Fin n → ℝ := fun k ↦ if (k : ℕ) < ℓ then 0 else lam k
  have hP_ge : ∀ k : Fin n, ℓ ≤ (k : ℕ) → (orthProjRange X₀).toEuclideanLin (u k) = 0 :=
    fun k hk ↦ toEuclideanLin_orthProjRange_eq_zero X₀ (hX₀ ▸ mem_orth_span_castLE hℓ.le u hk)
  have hPperp_ge : ∀ k : Fin n, ℓ ≤ (k : ℕ) → Pperp.toEuclideanLin (u k) = u k := fun k hk ↦ by
    change (1 - orthProjRange X₀).toEuclideanLin (u k) = u k
    rw [map_sub, LinearMap.sub_apply, one_toEuclideanLin_apply', hP_ge k hk, sub_zero]
  have hM_eig : ∀ k : Fin n, M.toEuclideanLin (u k) = μ k • u k := fun k ↦ by
    change (Pperp * (X * Xᵀ) * Pperp).toEuclideanLin (u k) = μ k • u k
    rw [mul_toEuclideanLin_apply' (Pperp * (X * Xᵀ)) Pperp,
      mul_toEuclideanLin_apply' Pperp (X * Xᵀ)]
    by_cases hk : (k : ℕ) < ℓ
    · have hmem : u k ∈ LinearMap.range X₀.toEuclideanLin :=
        hX₀ ▸ Submodule.subset_span ⟨⟨k.1, hk⟩, rfl⟩
      rcases hmem with ⟨z, hz⟩
      have h0 : Pperp.toEuclideanLin (u k) = 0 := by
        rw [← hz, ← mul_toEuclideanLin_apply', one_sub_orthProjRange_mul_eq_zero]; simp
      simp [μ, hk, h0]
    · have hge := Nat.le_of_not_lt hk
      rw [hPperp_ge k hge, hu k, map_smul, hPperp_ge k hge]; simp [μ, hk, lam]
  have hμ_bd : ∀ k : Fin n, 0 ≤ μ k ∧ μ k ≤ lam ⟨ℓ, hℓ⟩ := fun k ↦ by
    by_cases hk : (k : ℕ) < ℓ
    · simp [μ, hk, hlam_nn ⟨ℓ, hℓ⟩]
    · exact ⟨by simp [μ, hk, hlam_nn k], by
        simpa [μ, hk] using eigenvalues₀_cast_antitone hWR
          (Fin.le_iff_val_le_val.mpr (Nat.le_of_not_lt hk))⟩
  have hspec_M : Matrix.spectralNorm M = lam ⟨ℓ, hℓ⟩ := by
    refine le_antisymm ((Matrix.spectralNorm_le_iff (hlam_nn ⟨ℓ, hℓ⟩)).mpr fun x ↦ ?_) ?_
    · refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hlam_nn ⟨ℓ, hℓ⟩) (norm_nonneg x))).mp ?_
      rw [LinearMap.sq_norm_apply_eq_sum_of_eigenbasis M.toEuclideanLin u hM_eig x, mul_pow]
      have hp : ∑ k : Fin n, ‖u.repr x k‖ ^ 2 = ‖x‖ ^ 2 := by
        simpa only [u.repr_apply_apply] using u.sum_sq_norm_inner_right x
      rw [← hp, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [Real.norm_eq_abs, sq_abs]; exact pow_le_pow_left₀ (hμ_bd k).1 (hμ_bd k).2 2
    · have hle := Matrix.norm_toEuclideanLin_le_spectralNorm M (u ⟨ℓ, hℓ⟩)
      rwa [hM_eig ⟨ℓ, hℓ⟩, show μ ⟨ℓ, hℓ⟩ = lam ⟨ℓ, hℓ⟩ by simp [μ], norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (hlam_nn ⟨ℓ, hℓ⟩), u.orthonormal.1 ⟨ℓ, hℓ⟩, mul_one, mul_one] at hle
  have hupper : ∀ W_O ∈ observabilityBall n γ,
      hankelProjError X X₀ W_O ≤ Real.sqrt γ * Real.sqrt (lam ⟨ℓ, hℓ⟩) := by
    rintro W_O ⟨hWO_psd, hWO_norm⟩; rw [hankelProjError_def, ← hspec_M]
    exact hankelProjError_bound_of_psd_and_norm X X₀ hWO_psd hWO_norm
  have hwit := rankOne_observability_eval X X₀ hγ (u.orthonormal.1 ⟨ℓ, hℓ⟩) (hP_ge ⟨ℓ, hℓ⟩ le_rfl)
  have hu_quad : ⟪u ⟨ℓ, hℓ⟩, (X * Xᵀ).toEuclideanLin (u ⟨ℓ, hℓ⟩)⟫_ℝ = lam ⟨ℓ, hℓ⟩ := by
    rw [hu ⟨ℓ, hℓ⟩, inner_smul_right, real_inner_self_eq_norm_sq, u.orthonormal.1 ⟨ℓ, hℓ⟩,
      one_pow, mul_one]
  refine ⟨hspec_M, hupper, ?_⟩; rw [worstCaseHankelError_def]
  let W_wit := γ • Matrix.vecMulVec (u ⟨ℓ, hℓ⟩).ofLp (u ⟨ℓ, hℓ⟩).ofLp
  have hmem_wit : W_wit ∈ observabilityBall n γ := ⟨hwit.1, hwit.2.1⟩
  refine le_antisymm (csSup_le ⟨_, ⟨W_wit, hmem_wit, rfl⟩⟩ fun _ ⟨W_O, hWO, h⟩ ↦ h ▸ hupper W_O hWO)
    ?_
  have hval : hankelProjError X X₀ W_wit = Real.sqrt γ * Real.sqrt (lam ⟨ℓ, hℓ⟩) := by
    simpa only [hankelProjError_def, hu_quad] using hwit.2.2.2
  rw [← hval]
  exact le_csSup ⟨_, fun _ ⟨W_O, hWO, h⟩ ↦ h ▸ hupper W_O hWO⟩ ⟨W_wit, hmem_wit, rfl⟩

/-- **Subspace-intersection minimax lower bound**: for any `X₀` with `X₀.rank ≤ ℓ < n`, some
rank-one `W_O = γ v vᵀ ∈ 𝒪_γ` satisfies `ℙ_{X₀} W_O ℙ_{X₀} = 0` and
`√γ √λ_{ℓ+1} ≤ hankelProjError X X₀ W_O ≤ worstCaseHankelError X X₀ γ`. -/
theorem le_worstCaseHankelError_of_rank_le {n qR l ℓ : ℕ}
    {X : Matrix (Fin n) (Fin qR) ℝ} (hWR_pd : (X * Xᵀ).PosDef) (hℓ : ℓ < n)
    {γ : ℝ} (hγ : 0 ≤ γ) {X₀ : Matrix (Fin n) (Fin l) ℝ} (hrank : X₀.rank ≤ ℓ) :
    let idxℓ : Fin (Fintype.card (Fin n)) := Fin.cast (Fintype.card_fin n).symm ⟨ℓ, hℓ⟩
    (∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 ∧ (orthProjRange X₀).toEuclideanLin v = 0 ∧
      γ • Matrix.vecMulVec v.ofLp v.ofLp ∈ observabilityBall n γ ∧
      orthProjRange X₀ * (γ • Matrix.vecMulVec v.ofLp v.ofLp) * orthProjRange X₀ = 0 ∧
      Real.sqrt γ * Real.sqrt (hWR_pd.isHermitian.eigenvalues₀ idxℓ) ≤
        hankelProjError X X₀ (γ • Matrix.vecMulVec v.ofLp v.ofLp)) ∧
    Real.sqrt γ * Real.sqrt (hWR_pd.isHermitian.eigenvalues₀ idxℓ) ≤
      worstCaseHankelError X X₀ γ := by
  classical
  intro idxℓ; set hWR := hWR_pd.isHermitian; set u := sortedEigenvectorBasis hWR
  set lam : Fin n → ℝ := fun k ↦ hWR.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm k)
  have hu := toEuclideanLin_sortedEigenvectorBasis hWR
  let K := LinearMap.range X₀.toEuclideanLin
  let V := Submodule.span ℝ (Set.range fun i : Fin (ℓ + 1) ↦ u (Fin.castLE hℓ i))
  have hf_orth : Orthonormal ℝ (fun i : Fin (ℓ + 1) ↦ u (Fin.castLE hℓ i)) :=
    u.orthonormal.comp _ (Fin.castLE_injective hℓ)
  have hdim_E : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n :=
    finrank_euclideanSpace.trans (Fintype.card_fin n)
  have hdim_K : Module.finrank ℝ K ≤ ℓ := by rwa [← Matrix.rank_eq_finrank_range_toEuclideanLin]
  have hdim_V : Module.finrank ℝ V = ℓ + 1 := by
    simpa only [V, Fintype.card_fin] using finrank_span_eq_card hf_orth.linearIndependent
  have hdim_inf : 0 < Module.finrank ℝ (↥(Kᗮ ⊓ V)) := by
    have horth := Submodule.finrank_add_finrank_orthogonal K
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq Kᗮ V
    have hsup_le : Module.finrank ℝ (↥(Kᗮ ⊔ V)) ≤ n := by
      simpa only [hdim_E] using Submodule.finrank_le (Kᗮ ⊔ V)
    omega
  obtain ⟨wSub, hwSub_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hdim_inf
  have hw_ne : ‖(wSub : EuclideanSpace ℝ (Fin n))‖ ≠ 0 :=
    norm_ne_zero_iff.mpr fun h ↦ hwSub_ne (Subtype.ext h)
  let v : EuclideanSpace ℝ (Fin n) := (‖(wSub : EuclideanSpace ℝ (Fin n))‖⁻¹ : ℝ) • wSub.1
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hw_ne]
  have hv_proj : (orthProjRange X₀).toEuclideanLin v = 0 :=
    toEuclideanLin_orthProjRange_eq_zero X₀ (Submodule.smul_mem Kᗮ _ wSub.2.1)
  have hv_rayleigh : lam ⟨ℓ, hℓ⟩ ≤ ⟪v, (X * Xᵀ).toEuclideanLin v⟫_ℝ := by
    have hcz : ∀ k : Fin n, ℓ + 1 ≤ (k : ℕ) → u.repr v k = 0 := fun k hk ↦ by
      rw [u.repr_apply_apply]
      exact inner_eq_zero_symm.mp (mem_orth_span_castLE hℓ u hk v (Submodule.smul_mem V _ wSub.2.2))
    have hdiag : ⟪v, (X * Xᵀ).toEuclideanLin v⟫_ℝ = ∑ k : Fin n, lam k * ‖u.repr v k‖ ^ 2 := by
      rw [real_inner_comm]
      simpa only [RCLike.re_to_real] using LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis
        (𝕜 := ℝ) (X * Xᵀ).toEuclideanLin u (μ := lam) hu v
    have hp : ∑ k : Fin n, ‖u.repr v k‖ ^ 2 = 1 := by
      simpa only [u.repr_apply_apply, hv_norm, one_pow] using u.sum_sq_norm_inner_right v
    rw [hdiag, ← mul_one (lam ⟨ℓ, hℓ⟩), ← hp, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    by_cases hk : (k : ℕ) < ℓ + 1
    · exact mul_le_mul_of_nonneg_right
        (eigenvalues₀_cast_antitone hWR (by rw [Fin.le_iff_val_le_val]; dsimp; omega)) (sq_nonneg _)
    · rw [hcz k (Nat.le_of_not_lt hk)]; simp
  have hwit := rankOne_observability_eval X X₀ hγ hv_norm hv_proj
  let W_wit := γ • Matrix.vecMulVec v.ofLp v.ofLp
  have herr_ge : Real.sqrt γ * Real.sqrt (lam ⟨ℓ, hℓ⟩) ≤ hankelProjError X X₀ W_wit := by
    rw [hankelProjError_def, hwit.2.2.2]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv_rayleigh) (Real.sqrt_nonneg γ)
  have hbdd : BddAbove (hankelProjError X X₀ '' observabilityBall n γ) :=
    ⟨Real.sqrt γ * Real.sqrt
        (Matrix.spectralNorm ((1 - orthProjRange X₀) * (X * Xᵀ) * (1 - orthProjRange X₀))),
      by rintro _ ⟨W_O, ⟨hWO_psd, hWO_norm⟩, rfl⟩
         exact hankelProjError_bound_of_psd_and_norm X X₀ hWO_psd hWO_norm⟩
  refine ⟨⟨v, hv_norm, hv_proj, ⟨hwit.1, hwit.2.1⟩, hwit.2.2.1, herr_ge⟩, ?_⟩
  rw [worstCaseHankelError_def]
  exact herr_ge.trans (le_csSup hbdd ⟨W_wit, ⟨hwit.1, hwit.2.1⟩, rfl⟩)

/-- **Minimax-optimal initial condition subspace**: for positive definite `W_R = X Xᵀ`, `ℓ < n`,
and `0 ≤ γ`, `√γ √λ_{ℓ+1}` is the least `worstCaseHankelError X X₀ γ` over `X₀.rank ≤ ℓ`. -/
theorem minimax_hankel_error {n qR ℓ : ℕ} {X : Matrix (Fin n) (Fin qR) ℝ}
    (hWR_pd : (X * Xᵀ).PosDef) (hℓ : ℓ < n) {γ : ℝ} (hγ : 0 ≤ γ) :
    let idxℓ : Fin (Fintype.card (Fin n)) := Fin.cast (Fintype.card_fin n).symm ⟨ℓ, hℓ⟩
    IsLeast
      ((fun X₀ : Matrix (Fin n) (Fin n) ℝ ↦ worstCaseHankelError X X₀ γ) '' {X₀ | X₀.rank ≤ ℓ})
      (Real.sqrt γ * Real.sqrt (hWR_pd.isHermitian.eigenvalues₀ idxℓ)) := by
  classical
  intro idxℓ; let u := sortedEigenvectorBasis hWR_pd.isHermitian
  have hu := toEuclideanLin_sortedEigenvectorBasis hWR_pd.isHermitian
  let X₀_opt : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun r j ↦ if (j : ℕ) < ℓ then (u j).ofLp r else 0
  have hcol : ∀ j : Fin n, X₀_opt.toEuclideanLin (EuclideanSpace.single j 1) =
      if (j : ℕ) < ℓ then u j else 0 := fun j ↦ by
    ext r; simp [X₀_opt, Matrix.mulVec, dotProduct, Pi.single_apply]; split_ifs <;> rfl
  have hrange_opt : LinearMap.range X₀_opt.toEuclideanLin =
      Submodule.span ℝ (Set.range fun i : Fin ℓ ↦ u (Fin.castLE hℓ.le i)) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨y, rfl⟩
      have hy : y = ∑ j : Fin n, y.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      rw [hy, map_sum]; refine Submodule.sum_mem _ fun j _ ↦ ?_
      rw [map_smul, hcol j]; split_ifs with hj
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j.1, hj⟩, rfl⟩)
      · rw [smul_zero]; exact Submodule.zero_mem _
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      exact ⟨EuclideanSpace.single (Fin.castLE hℓ.le i) 1,
        (hcol _).trans (ite_eq_left_iff.mpr fun h ↦ absurd i.2 h)⟩
  have hrank_opt : X₀_opt.rank ≤ ℓ := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin, hrange_opt]
    have hf_orth : Orthonormal ℝ (fun i : Fin ℓ ↦ u (Fin.castLE hℓ.le i)) :=
      u.orthonormal.comp _ (Fin.castLE_injective hℓ.le)
    rw [finrank_span_eq_card hf_orth.linearIndependent, Fintype.card_fin]
  exact ⟨⟨X₀_opt, hrank_opt,
      (worstCaseHankelError_dominant_eigenspace hWR_pd hℓ hγ u hu hrange_opt).2.2⟩,
    fun _ ⟨_, hX₀_rank, h⟩ ↦ h ▸ (le_worstCaseHankelError_of_rank_le hWR_pd hℓ hγ hX₀_rank).2⟩

/-- Partial empirical reachability Gramian `W_R^{(k)} = α_k⁻² ∑_j ∫₀^∞ x^{(j,k)} x^{(j,k)ᵀ} dt`. -/
noncomputable def partialEmpiricalReachabilityGramian {s m n : ℕ} (α : Fin s → ℝ)
    (x : Fin s → Fin m → ℝ → Fin n → ℝ) (k : Fin s) : Matrix (Fin n) (Fin n) ℝ :=
  (α k ^ 2)⁻¹ • ∑ j : Fin m, ∫ t in Set.Ici (0 : ℝ), Matrix.vecMulVec (x k j t) (x k j t)
theorem partialEmpiricalReachabilityGramian_def {s m n : ℕ} (α : Fin s → ℝ)
    (x : Fin s → Fin m → ℝ → Fin n → ℝ) (k : Fin s) :
    partialEmpiricalReachabilityGramian α x k = (α k ^ 2)⁻¹ • ∑ j : Fin m,
      ∫ t in Set.Ici (0 : ℝ), Matrix.vecMulVec (x k j t) (x k j t) := by rfl

/-- Empirical reachability Gramian `W_R = s⁻¹ ∑_{k=1}^s W_R^{(k)}`. -/
noncomputable def empiricalReachabilityGramian {s m n : ℕ} (α : Fin s → ℝ)
    (x : Fin s → Fin m → ℝ → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (s : ℝ)⁻¹ • ∑ k : Fin s, partialEmpiricalReachabilityGramian α x k
theorem empiricalReachabilityGramian_def {s m n : ℕ} (α : Fin s → ℝ)
    (x : Fin s → Fin m → ℝ → Fin n → ℝ) : empiricalReachabilityGramian α x =
      (s : ℝ)⁻¹ • ∑ k : Fin s, partialEmpiricalReachabilityGramian α x k := by rfl

/-- **Linear reachability Gramian recovery**: for Hurwitz-stable `A`, `0 < s`, and `α_k ≠ 0`,
`partialEmpiricalReachabilityGramian` and `empiricalReachabilityGramian` recover `W_R`. -/
theorem empiricalReachabilityGramian_linear_recovery {s m n : ℕ} (hs : 0 < s)
    {α : Fin s → ℝ} (hα : ∀ k : Fin s, α k ≠ 0)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHurwitzStable) (B : Matrix (Fin n) (Fin m) ℝ)
    {x : Fin s → Fin m → ℝ → Fin n → ℝ}
    (hx : ∀ (k : Fin s) (j : Fin m) (t : ℝ),
      x k j t = NormedSpace.exp (t • A) *ᵥ (α k • fun r ↦ B r j)) :
    (∀ k : Fin s, partialEmpiricalReachabilityGramian α x k = linearReachabilityGramian A B) ∧
      empiricalReachabilityGramian α x = linearReachabilityGramian A B := by
  have hpart : ∀ k : Fin s,
      partialEmpiricalReachabilityGramian α x k = linearReachabilityGramian A B := fun k ↦ by
    have hvec : ∀ (j : Fin m) (t : ℝ), Matrix.vecMulVec (x k j t) (x k j t) =
        (α k ^ 2) • Matrix.vecMulVec (NormedSpace.exp (t • A) *ᵥ fun r ↦ B r j)
          (NormedSpace.exp (t • A) *ᵥ fun r ↦ B r j) := fun j t ↦ by
      rw [hx k j t, Matrix.mulVec_smul, ← Matrix.ext_iff]; intro a b
      simp only [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]; ring
    rw [partialEmpiricalReachabilityGramian_def,
      linearReachabilityGramian_eq_sum_integral_vecMulVec hA B]
    have hsum : (∑ j : Fin m, ∫ t in Set.Ici (0 : ℝ), Matrix.vecMulVec (x k j t) (x k j t)) =
        (α k ^ 2) • ∑ j : Fin m, ∫ t in Set.Ici (0 : ℝ),
          Matrix.vecMulVec (NormedSpace.exp (t • A) *ᵥ fun r ↦ B r j)
            (NormedSpace.exp (t • A) *ᵥ fun r ↦ B r j) := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [hvec j]; exact integral_smul (α k ^ 2) _
    rw [hsum, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 (hα k)), one_smul]
  refine ⟨hpart, ?_⟩; rw [empiricalReachabilityGramian_def]; simp_rw [hpart]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hs.ne'), one_smul]

/-- Empirical output Gram matrix `G^{(k)}_{i,j} = β_k⁻² ∫₀^∞ y^{(i,k)}(t)ᵀ y^{(j,k)}(t) dt`. -/
noncomputable def empiricalOutputGramMatrix {q l p : ℕ} (β : Fin q → ℝ)
    (y : Fin q → Fin l → ℝ → Fin p → ℝ) (k : Fin q) : Matrix (Fin l) (Fin l) ℝ :=
  Matrix.of fun i j ↦ (β k ^ 2)⁻¹ * ∫ t in Set.Ici (0 : ℝ), y k i t ⬝ᵥ y k j t
theorem empiricalOutputGramMatrix_def {q l p : ℕ} (β : Fin q → ℝ)
    (y : Fin q → Fin l → ℝ → Fin p → ℝ) (k : Fin q) : empiricalOutputGramMatrix β y k =
      Matrix.of fun i j ↦ (β k ^ 2)⁻¹ * ∫ t in Set.Ici (0 : ℝ), y k i t ⬝ᵥ y k j t := by rfl
@[simp, grind =] theorem empiricalOutputGramMatrix_apply {q l p : ℕ} (β : Fin q → ℝ)
    (y : Fin q → Fin l → ℝ → Fin p → ℝ) (k : Fin q) (i j : Fin l) :
    empiricalOutputGramMatrix β y k i j =
      (β k ^ 2)⁻¹ * ∫ t in Set.Ici (0 : ℝ), y k i t ⬝ᵥ y k j t := by rfl

/-- Projected empirical observability Gramian
`W̃_O = q⁻¹ ∑_k X₀^{(k)} (X₀^{(k)ᵀ} X₀^{(k)})⁻¹ G^{(k)} (X₀^{(k)ᵀ} X₀^{(k)})⁻¹ X₀^{(k)ᵀ}`. -/
noncomputable def empiricalProjObservabilityGramian {q l p n : ℕ} (β : Fin q → ℝ)
    (X₀ : Fin q → Matrix (Fin n) (Fin l) ℝ) (y : Fin q → Fin l → ℝ → Fin p → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (q : ℝ)⁻¹ • ∑ k : Fin q,
    X₀ k * ((X₀ k)ᵀ * X₀ k)⁻¹ * empiricalOutputGramMatrix β y k * ((X₀ k)ᵀ * X₀ k)⁻¹ * (X₀ k)ᵀ
theorem empiricalProjObservabilityGramian_def {q l p n : ℕ} (β : Fin q → ℝ)
    (X₀ : Fin q → Matrix (Fin n) (Fin l) ℝ) (y : Fin q → Fin l → ℝ → Fin p → ℝ) :
    empiricalProjObservabilityGramian β X₀ y = (q : ℝ)⁻¹ • ∑ k : Fin q,
      X₀ k * ((X₀ k)ᵀ * X₀ k)⁻¹ * empiricalOutputGramMatrix β y k *
        ((X₀ k)ᵀ * X₀ k)⁻¹ * (X₀ k)ᵀ := by rfl

/-- **Linear projected observability Gramian recovery**: for Hurwitz-stable `A`, `0 < q`, `β_k ≠ 0`,
and constant full-column-rank `X₀ k = X₀₀`, recovers `projObservabilityGramian A C X₀₀`. -/
theorem empiricalProjObservabilityGramian_linear_recovery {q l p n : ℕ} (hq : 0 < q)
    {β : Fin q → ℝ} (hβ : ∀ k : Fin q, β k ≠ 0)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHurwitzStable) (C : Matrix (Fin p) (Fin n) ℝ)
    {X₀₀ : Matrix (Fin n) (Fin l) ℝ} (hX₀₀ : Function.Injective X₀₀.mulVec)
    {X₀ : Fin q → Matrix (Fin n) (Fin l) ℝ} (hX₀ : ∀ k : Fin q, X₀ k = X₀₀)
    {y : Fin q → Fin l → ℝ → Fin p → ℝ}
    (hy : ∀ (k : Fin q) (j : Fin l) (t : ℝ),
      y k j t = C *ᵥ (NormedSpace.exp (t • A) *ᵥ (β k • fun r ↦ X₀₀ r j))) :
    empiricalProjObservabilityGramian β X₀ y = projObservabilityGramian A C X₀₀ ∧
      empiricalProjObservabilityGramian β X₀ y =
        orthProjRange X₀₀ * linearObservabilityGramian A C * orthProjRange X₀₀ := by
  have hG : ∀ k : Fin q, empiricalOutputGramMatrix β y k = outputGramian A C X₀₀ := fun k ↦ by
    rw [← Matrix.ext_iff]; intro i j
    rw [empiricalOutputGramMatrix_apply, outputGramian_def, Matrix.of_apply]
    have hdot : ∀ t : ℝ, y k i t ⬝ᵥ y k j t =
        (β k ^ 2) * ((C *ᵥ (NormedSpace.exp (t • A) *ᵥ fun r ↦ X₀₀ r i)) ⬝ᵥ
          (C *ᵥ (NormedSpace.exp (t • A) *ᵥ fun r ↦ X₀₀ r j))) := fun t ↦ by
      rw [hy k i t, hy k j t, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
    simp_rw [hdot]
    rw [integral_const_mul, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 (hβ k)), one_mul]
  have heq : empiricalProjObservabilityGramian β X₀ y = projObservabilityGramian A C X₀₀ := by
    rw [empiricalProjObservabilityGramian_def, projObservabilityGramian_def]; simp_rw [hX₀, hG]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hq.ne'), one_smul]
  exact ⟨heq, heq.trans (projObservabilityGramian_eq_orthProj hA C hX₀₀)⟩

/-- **Full-state identity recovery**: when `X₀^{(k)} = I_n`, reduces to `q⁻¹ ∑_k G^{(k)}`. -/
theorem empiricalProjObservabilityGramian_id_recovery {q p n : ℕ} (β : Fin q → ℝ)
    (y : Fin q → Fin n → ℝ → Fin p → ℝ) :
    empiricalProjObservabilityGramian β (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) y =
      (q : ℝ)⁻¹ • ∑ k : Fin q, empiricalOutputGramMatrix β y k := by
  rw [empiricalProjObservabilityGramian_def]
  simp only [Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul, inv_one]

/-- Quadrature reachability factor `X ∈ ℝ^{n × (s m N)}` assembling weighted discrete snapshots. -/
noncomputable def quadratureReachabilityFactor {s m N n : ℕ} (α : Fin s → ℝ) (γ : Fin N → ℝ)
    (x : Fin s → Fin m → Fin N → Fin n → ℝ) : Matrix (Fin n) (Fin (s * m * N)) ℝ :=
  Matrix.of fun r col ↦
    let kji := finProdFinEquiv.symm col; let kj := finProdFinEquiv.symm kji.1
    (Real.sqrt (s : ℝ))⁻¹ * (α kj.1)⁻¹ * Real.sqrt (γ kji.2) * x kj.1 kj.2 kji.2 r
theorem quadratureReachabilityFactor_def {s m N n : ℕ} (α : Fin s → ℝ) (γ : Fin N → ℝ)
    (x : Fin s → Fin m → Fin N → Fin n → ℝ) : quadratureReachabilityFactor α γ x =
      Matrix.of fun r col ↦
        let kji := finProdFinEquiv.symm col; let kj := finProdFinEquiv.symm kji.1
        (Real.sqrt (s : ℝ))⁻¹ * (α kj.1)⁻¹ * Real.sqrt (γ kji.2) * x kj.1 kj.2 kji.2 r := by rfl
@[simp, grind =] theorem quadratureReachabilityFactor_apply_finProdFinEquiv {s m N n : ℕ}
    (α : Fin s → ℝ) (γ : Fin N → ℝ) (x : Fin s → Fin m → Fin N → Fin n → ℝ)
    (r : Fin n) (k : Fin s) (j : Fin m) (i : Fin N) :
    quadratureReachabilityFactor α γ x r (finProdFinEquiv (finProdFinEquiv (k, j), i)) =
      (Real.sqrt (s : ℝ))⁻¹ * (α k)⁻¹ * Real.sqrt (γ i) * x k j i r := by
  rw [quadratureReachabilityFactor_def, Matrix.of_apply]; dsimp only
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- **Quadrature factorization of the empirical reachability Gramian** (`0 ≤ γ_i`). -/
theorem quadratureReachabilityFactor_mul_transpose {s m N n : ℕ} (α : Fin s → ℝ)
    {γ : Fin N → ℝ} (hγ : ∀ i : Fin N, 0 ≤ γ i) (x : Fin s → Fin m → Fin N → Fin n → ℝ) :
    quadratureReachabilityFactor α γ x * (quadratureReachabilityFactor α γ x)ᵀ =
      (s : ℝ)⁻¹ • ∑ k : Fin s, (α k ^ 2)⁻¹ • ∑ j : Fin m, ∑ i : Fin N,
        γ i • Matrix.vecMulVec (x k j i) (x k j i) := by
  rw [← Matrix.ext_iff]; intro r₁ r₂
  let e : (Fin s × Fin m) × Fin N ≃ Fin (s * m * N) :=
    (Equiv.prodCongrLeft fun _ ↦ finProdFinEquiv).trans finProdFinEquiv
  rw [Matrix.mul_apply, ← e.sum_comp]
  simp only [e, Equiv.trans_apply, Equiv.prodCongrLeft_apply, Matrix.transpose_apply,
    quadratureReachabilityFactor_apply_finProdFinEquiv, Fintype.sum_prod_type,
    Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show ((Real.sqrt (s : ℝ))⁻¹ * (α k)⁻¹ * Real.sqrt (γ i) * x k j i r₁) *
      ((Real.sqrt (s : ℝ))⁻¹ * (α k)⁻¹ * Real.sqrt (γ i) * x k j i r₂) =
      (Real.sqrt (s : ℝ) ^ 2)⁻¹ * (α k ^ 2)⁻¹ * (Real.sqrt (γ i) ^ 2) *
        (x k j i r₁ * x k j i r₂) by ring,
    Real.sq_sqrt (Nat.cast_nonneg s), Real.sq_sqrt (hγ i)]; ring

/-- Checkpointed initial-condition matrix `X₀^{(k)} ∈ ℝ^{n × (m N_c)}` of unit snapshots. -/
noncomputable def checkpointInitMatrix {m s n : ℕ} (Nc : ℕ) (Δτ : ℝ)
    (x : Fin m → Fin s → ℝ → Fin n → ℝ) (k : Fin s) : Matrix (Fin n) (Fin (m * Nc)) ℝ :=
  Matrix.of fun r col ↦ let jc := finProdFinEquiv.symm col
    x jc.1 k ((jc.2 : ℕ) * Δτ) r / ‖WithLp.toLp 2 (x jc.1 k ((jc.2 : ℕ) * Δτ))‖
theorem checkpointInitMatrix_def {m s n : ℕ} (Nc : ℕ) (Δτ : ℝ)
    (x : Fin m → Fin s → ℝ → Fin n → ℝ) (k : Fin s) : checkpointInitMatrix Nc Δτ x k =
      Matrix.of fun r col ↦ let jc := finProdFinEquiv.symm col
        x jc.1 k ((jc.2 : ℕ) * Δτ) r / ‖WithLp.toLp 2 (x jc.1 k ((jc.2 : ℕ) * Δτ))‖ := by rfl
@[simp, grind =] theorem checkpointInitMatrix_apply_finProdFinEquiv {m s n : ℕ} (Nc : ℕ) (Δτ : ℝ)
    (x : Fin m → Fin s → ℝ → Fin n → ℝ) (k : Fin s) (r : Fin n) (j : Fin m) (c : Fin Nc) :
    checkpointInitMatrix Nc Δτ x k r (finProdFinEquiv (j, c)) =
      x j k ((c : ℕ) * Δτ) r / ‖WithLp.toLp 2 (x j k ((c : ℕ) * Δτ))‖ := by
  rw [checkpointInitMatrix_def, Matrix.of_apply]; dsimp only; rw [Equiv.symm_apply_apply]

/-- Windowed and rescaled subtrajectory `(α_k / ‖x^{(j,k)}(c Δτ)‖₂) • x^{(j,k)}(t + c Δτ)`. -/
noncomputable def windowedTrajectory {m s n Nc : ℕ} (α : Fin s → ℝ) (Δτ : ℝ)
    (x : Fin m → Fin s → ℝ → Fin n → ℝ) (j : Fin m) (k : Fin s) (c : Fin Nc) (t : ℝ) :
    Fin n → ℝ :=
  (α k / ‖WithLp.toLp 2 (x j k ((c : ℕ) * Δτ))‖) • x j k (t + (c : ℕ) * Δτ)
theorem windowedTrajectory_def {m s n Nc : ℕ} (α : Fin s → ℝ) (Δτ : ℝ)
    (x : Fin m → Fin s → ℝ → Fin n → ℝ) (j : Fin m) (k : Fin s) (c : Fin Nc) (t : ℝ) :
    windowedTrajectory α Δτ x j k c t =
      (α k / ‖WithLp.toLp 2 (x j k ((c : ℕ) * Δτ))‖) • x j k (t + (c : ℕ) * Δτ) := by rfl
@[simp, grind =] theorem windowedTrajectory_apply {m s n Nc : ℕ} (α : Fin s → ℝ) (Δτ : ℝ)
    (x : Fin m → Fin s → ℝ → Fin n → ℝ) (j : Fin m) (k : Fin s) (c : Fin Nc) (t : ℝ) (r : Fin n) :
    windowedTrajectory α Δτ x j k c t r =
      (α k / ‖WithLp.toLp 2 (x j k ((c : ℕ) * Δτ))‖) * x j k (t + (c : ℕ) * Δτ) r := by rfl

/-- Checkpointed output Gram matrix `G^{(k)}_{\hat{i},\hat{j}}` over `t ∈ [0, ΔT]`. -/
noncomputable def checkpointGramMatrix {m s Nc p : ℕ} (α : Fin s → ℝ) (ΔT : ℝ)
    (y : Fin m → Fin s → Fin Nc → ℝ → Fin p → ℝ) (k : Fin s) :
    Matrix (Fin (m * Nc)) (Fin (m * Nc)) ℝ :=
  Matrix.of fun ihat jhat ↦
    let ic := finProdFinEquiv.symm ihat; let jc := finProdFinEquiv.symm jhat
    (α k ^ 2)⁻¹ * ∫ t in Set.Icc (0 : ℝ) ΔT, y ic.1 k ic.2 t ⬝ᵥ y jc.1 k jc.2 t
theorem checkpointGramMatrix_def {m s Nc p : ℕ} (α : Fin s → ℝ) (ΔT : ℝ)
    (y : Fin m → Fin s → Fin Nc → ℝ → Fin p → ℝ) (k : Fin s) : checkpointGramMatrix α ΔT y k =
      Matrix.of fun ihat jhat ↦
        let ic := finProdFinEquiv.symm ihat; let jc := finProdFinEquiv.symm jhat
        (α k ^ 2)⁻¹ * ∫ t in Set.Icc (0 : ℝ) ΔT, y ic.1 k ic.2 t ⬝ᵥ y jc.1 k jc.2 t := by rfl
@[simp, grind =] theorem checkpointGramMatrix_apply_finProdFinEquiv {m s Nc p : ℕ} (α : Fin s → ℝ)
    (ΔT : ℝ) (y : Fin m → Fin s → Fin Nc → ℝ → Fin p → ℝ) (k : Fin s)
    (j₁ : Fin m) (c₁ : Fin Nc) (j₂ : Fin m) (c₂ : Fin Nc) :
    checkpointGramMatrix α ΔT y k (finProdFinEquiv (j₁, c₁)) (finProdFinEquiv (j₂, c₂)) =
      (α k ^ 2)⁻¹ * ∫ t in Set.Icc (0 : ℝ) ΔT, y j₁ k c₁ t ⬝ᵥ y j₂ k c₂ t := by
  rw [checkpointGramMatrix_def, Matrix.of_apply]; dsimp only
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- Block observability factor `Ỹ = s⁻¹/² [Y^{(1)} ⋯ Y^{(s)}]`. -/
noncomputable def checkpointObservabilityFactor {s n l : ℕ}
    (X₀ : Fin s → Matrix (Fin n) (Fin l) ℝ) (L : Fin s → Matrix (Fin l) (Fin l) ℝ) :
    Matrix (Fin n) (Fin (s * l)) ℝ :=
  Matrix.of fun r col ↦ let kj := finProdFinEquiv.symm col
    (Real.sqrt (s : ℝ))⁻¹ * (X₀ kj.1 * ((X₀ kj.1)ᵀ * X₀ kj.1)⁻¹ * L kj.1) r kj.2
theorem checkpointObservabilityFactor_def {s n l : ℕ}
    (X₀ : Fin s → Matrix (Fin n) (Fin l) ℝ) (L : Fin s → Matrix (Fin l) (Fin l) ℝ) :
    checkpointObservabilityFactor X₀ L = Matrix.of fun r col ↦ let kj := finProdFinEquiv.symm col
      (Real.sqrt (s : ℝ))⁻¹ * (X₀ kj.1 * ((X₀ kj.1)ᵀ * X₀ kj.1)⁻¹ * L kj.1) r kj.2 := by rfl
@[simp, grind =] theorem checkpointObservabilityFactor_apply_finProdFinEquiv {s n l : ℕ}
    (X₀ : Fin s → Matrix (Fin n) (Fin l) ℝ) (L : Fin s → Matrix (Fin l) (Fin l) ℝ)
    (r : Fin n) (k : Fin s) (j : Fin l) :
    checkpointObservabilityFactor X₀ L r (finProdFinEquiv (k, j)) =
      (Real.sqrt (s : ℝ))⁻¹ * (X₀ k * ((X₀ k)ᵀ * X₀ k)⁻¹ * L k) r j := by
  rw [checkpointObservabilityFactor_def, Matrix.of_apply]; dsimp only; rw [Equiv.symm_apply_apply]

/-- **Cholesky block factorization of the projected empirical observability Gramian**. -/
theorem checkpointObservabilityFactor_mul_transpose {s n l : ℕ}
    (X₀ : Fin s → Matrix (Fin n) (Fin l) ℝ) (L G : Fin s → Matrix (Fin l) (Fin l) ℝ)
    (hG : ∀ k : Fin s, G k = L k * (L k)ᵀ) :
    checkpointObservabilityFactor X₀ L * (checkpointObservabilityFactor X₀ L)ᵀ =
      (s : ℝ)⁻¹ • ∑ k : Fin s,
        X₀ k * ((X₀ k)ᵀ * X₀ k)⁻¹ * G k * ((X₀ k)ᵀ * X₀ k)⁻¹ * (X₀ k)ᵀ := by
  have hblock : ∀ k : Fin s,
      (X₀ k * ((X₀ k)ᵀ * X₀ k)⁻¹ * L k) * (X₀ k * ((X₀ k)ᵀ * X₀ k)⁻¹ * L k)ᵀ =
        X₀ k * ((X₀ k)ᵀ * X₀ k)⁻¹ * G k * ((X₀ k)ᵀ * X₀ k)⁻¹ * (X₀ k)ᵀ := fun k ↦ by
    have hsymm : (((X₀ k)ᵀ * X₀ k)⁻¹)ᵀ = ((X₀ k)ᵀ * X₀ k)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hsymm]
    calc X₀ k * ((X₀ k)ᵀ * X₀ k)⁻¹ * L k * ((L k)ᵀ * (((X₀ k)ᵀ * X₀ k)⁻¹ * (X₀ k)ᵀ))
        = X₀ k * ((X₀ k)ᵀ * X₀ k)⁻¹ * (L k * (L k)ᵀ) * ((X₀ k)ᵀ * X₀ k)⁻¹ * (X₀ k)ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = X₀ k * ((X₀ k)ᵀ * X₀ k)⁻¹ * G k * ((X₀ k)ᵀ * X₀ k)⁻¹ * (X₀ k)ᵀ := by rw [← hG k]
  rw [← Matrix.ext_iff]; intro r₁ r₂; rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp]
  simp only [Matrix.transpose_apply, checkpointObservabilityFactor_apply_finProdFinEquiv,
    Fintype.sum_prod_type, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← hblock k, Matrix.mul_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.transpose_apply]
  rw [show ((Real.sqrt (s : ℝ))⁻¹ * (X₀ k * ((X₀ k)ᵀ * X₀ k)⁻¹ * L k) r₁ j) *
      ((Real.sqrt (s : ℝ))⁻¹ * (X₀ k * ((X₀ k)ᵀ * X₀ k)⁻¹ * L k) r₂ j) =
      (Real.sqrt (s : ℝ) ^ 2)⁻¹ * ((X₀ k * ((X₀ k)ᵀ * X₀ k)⁻¹ * L k) r₁ j *
        (X₀ k * ((X₀ k)ᵀ * X₀ k)⁻¹ * L k) r₂ j) by ring, Real.sq_sqrt (Nat.cast_nonneg s)]

/-- **Exactness of checkpoint windowing for linear FOMs** (`x' = A x`). -/
theorem windowedTrajectory_linear_fom_exact {m s n Nc : ℕ} (α : Fin s → ℝ) (Δτ : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) {x : Fin m → Fin s → ℝ → Fin n → ℝ}
    (j : Fin m) (k : Fin s) (c : Fin Nc)
    (hODE : ∀ t : ℝ, HasDerivAt (x j k) (A *ᵥ x j k t) t)
    (hckpt : ‖WithLp.toLp 2 (x j k ((c : ℕ) * Δτ))‖ ≠ 0) :
    windowedTrajectory α Δτ x j k c 0 =
        α k • (fun r ↦ checkpointInitMatrix Nc Δτ x k r (finProdFinEquiv (j, c))) ∧
      ‖WithLp.toLp 2 (windowedTrajectory α Δτ x j k c 0)‖ = |α k| ∧
      ∀ t : ℝ, HasDerivAt (windowedTrajectory α Δτ x j k c)
        (A *ᵥ windowedTrajectory α Δτ x j k c t) t := by
  set τ₀ : ℝ := (c : ℕ) * Δτ; set N₀ : ℝ := ‖WithLp.toLp 2 (x j k τ₀)‖
  have hinit : windowedTrajectory α Δτ x j k c 0 =
      α k • (fun r ↦ checkpointInitMatrix Nc Δτ x k r (finProdFinEquiv (j, c))) := by
    ext r; simp only [windowedTrajectory_apply, zero_add, Pi.smul_apply, smul_eq_mul,
      checkpointInitMatrix_apply_finProdFinEquiv]; ring
  have hnorm : ‖WithLp.toLp 2 (windowedTrajectory α Δτ x j k c 0)‖ = |α k| := by
    have hlp : WithLp.toLp 2 (windowedTrajectory α Δτ x j k c 0) =
        (α k / N₀) • WithLp.toLp 2 (x j k τ₀) := by ext r; simp [windowedTrajectory_apply, τ₀, N₀]
    rw [hlp, norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (norm_nonneg _),
      div_mul_cancel₀ _ hckpt]
  refine ⟨hinit, hnorm, fun t ↦ hasDerivAt_pi.mpr fun r ↦ ?_⟩
  have hcomp : HasDerivAt (fun u : ℝ ↦ x j k (u + τ₀) r) ((A *ᵥ x j k (t + τ₀)) r) t := by
    simpa only [Function.comp_def, mul_one] using
      (hasDerivAt_pi.mp (hODE (t + τ₀)) r).comp t ((hasDerivAt_id' t).add_const τ₀)
  have hrhs : (α k / N₀) * (A *ᵥ x j k (t + τ₀)) r =
      (A *ᵥ windowedTrajectory α Δτ x j k c t) r := by
    change (α k / N₀) * (A *ᵥ x j k (t + τ₀)) r = (A *ᵥ ((α k / N₀) • x j k (t + τ₀))) r
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  exact hrhs ▸ hcomp.const_mul (α k / N₀)

/-- **Non-invariance of checkpoint windowing for nonlinear FOMs**: exact solution `x = (1+2t)⁻¹/²`
of `x' = -x³` fails to satisfy `w' = -w³` after checkpoint rescaling at `c = 1` (`Δτ = 1`). -/
theorem windowedTrajectory_nonlinear_not_solution :
    let g : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun v _ ↦ -(v 0 ^ 3)
    let x : Fin 1 → Fin 1 → ℝ → Fin 1 → ℝ := fun _ _ t _ ↦ (Real.sqrt (1 + 2 * t))⁻¹
    let α : Fin 1 → ℝ := fun _ ↦ 1
    (x 0 0 0 = fun _ ↦ 1) ∧
      (∀ t : ℝ, 0 ≤ t → HasDerivAt (x 0 0) (g (x 0 0 t)) t) ∧
      ‖WithLp.toLp 2 (x 0 0 (((1 : Fin 2) : ℕ) * (1 : ℝ)))‖ ≠ 0 ∧
      ¬ HasDerivAt (windowedTrajectory α 1 x 0 0 (1 : Fin 2))
        (g (windowedTrajectory α 1 x 0 0 (1 : Fin 2) 0)) 0 := by
  intro g x α
  have hderiv_u : ∀ t : ℝ, -1 / 2 < t → HasDerivAt (fun u : ℝ ↦ (Real.sqrt (1 + 2 * u))⁻¹)
      (-((Real.sqrt (1 + 2 * t))⁻¹ ^ 3)) t := fun t ht ↦ by
    have hpos : 0 < 1 + 2 * t := by linarith
    have hlin : HasDerivAt (fun u : ℝ ↦ 1 + 2 * u) 2 t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (2 : ℝ)).const_add (1 : ℝ)
    have hr_ne : Real.sqrt (1 + 2 * t) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    exact ((hlin.sqrt hpos.ne').inv hr_ne).congr_deriv (by field_simp [hr_ne])
  have ht1 : (((1 : Fin 2) : ℕ) : ℝ) * (1 : ℝ) = 1 := by norm_num
  have hnorm1 : ‖WithLp.toLp 2 (x 0 0 1)‖ = (Real.sqrt 3)⁻¹ := by
    have h3pos : 0 < (Real.sqrt 3)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
    have hsq : ‖WithLp.toLp 2 (x 0 0 1)‖ ^ 2 = ((Real.sqrt 3)⁻¹) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      simp only [x, Real.norm_eq_abs, sq_abs]; norm_num
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq h3pos.le]
  refine ⟨by ext i; simp [x], fun t ht ↦ hasDerivAt_pi.mpr fun _ ↦ hderiv_u t (by linarith),
    by rw [ht1, hnorm1]; exact inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne', fun hbad ↦ ?_⟩
  have hbad0 := hasDerivAt_pi.mp hbad 0
  have hfun : (fun u : ℝ ↦ windowedTrajectory α 1 x 0 0 (1 : Fin 2) u 0) =
      fun u : ℝ ↦ Real.sqrt 3 * (Real.sqrt (1 + 2 * (u + 1)))⁻¹ := by
    funext u; rw [windowedTrajectory_apply, ht1, hnorm1]; simp only [α, x, one_div, inv_inv]
  have h3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hw0 : windowedTrajectory α 1 x 0 0 (1 : Fin 2) 0 0 = 1 := by
    rw [congrFun hfun 0, show (1 : ℝ) + 2 * (0 + 1) = 3 by norm_num, mul_inv_cancel₀ h3ne]
  have hgw0 : g (windowedTrajectory α 1 x 0 0 (1 : Fin 2) 0) 0 = -1 := by
    change -(windowedTrajectory α 1 x 0 0 (1 : Fin 2) 0 0 ^ 3) = -1; rw [hw0]; norm_num
  rw [hgw0] at hbad0
  have htrue : HasDerivAt (fun u : ℝ ↦ windowedTrajectory α 1 x 0 0 (1 : Fin 2) u 0)
      (-(1 / 3 : ℝ)) 0 := by
    rw [hfun]
    have hmul := ((hderiv_u (0 + 1) (by norm_num)).comp (0 : ℝ)
      ((hasDerivAt_id' (0 : ℝ)).add_const 1)).const_mul (Real.sqrt 3)
    refine hmul.congr_deriv ?_
    have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [show (1 : ℝ) + 2 * (0 + 1) = 3 by norm_num]; field_simp [h3ne]; linarith
  have heq := htrue.unique hbad0; norm_num at heq

end Papers.arxiv_2610_15219
