module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zavier Li, "Optimization Geometrodynamics:
   Variational Reduction and Interaction Curvature", arXiv:2607.06723,
   https://arxiv.org/abs/2607.06723. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_06723.ActionSolver
public import Papers.arxiv_2607_06723.ActiveReduction

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Matrix.Exponential.Block
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Rpow
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Active Canonical Solver and Conditional Inexact Residual Solver

Formalizes Section 6.2 and Section 6.3
(,
–), with Appendix F.3
of `arXiv:2607.06723` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2607_06723.ActiveAdaptedFrame`,
  `Papers.arxiv_2607_06723.exists_activeAdaptedFrame`,
  `Papers.arxiv_2607_06723.ActiveAdaptedFrame.toActionFrame`: adapted frame $(U, V_a, Z)$.
* `Papers.arxiv_2607_06723.activeHiddenState`, `Papers.arxiv_2607_06723.activeWhitenedWa`,
  `Papers.arxiv_2607_06723.activeWhitenedWc`,
  `Papers.arxiv_2607_06723.active_residual_splitting`: residual splitting and trace balance.
* `Papers.arxiv_2607_06723.activeSigmaASeq`, `Papers.arxiv_2607_06723.activeBetaSeq`,
  `Papers.arxiv_2607_06723.canonicalController_eq_of_active_s_zero`,
  `Papers.arxiv_2607_06723.active_core_solver`: active realization, matvec, complexity, $s=0$.
* `Papers.arxiv_2607_06723.inexactLhat₀`, `Papers.arxiv_2607_06723.inexactCDelta`,
  `Papers.arxiv_2607_06723.inexactQhat`, `Papers.arxiv_2607_06723.inexactEta`,
  `Papers.arxiv_2607_06723.inexactActionSolverSeq`,
  `Papers.arxiv_2607_06723.inexact_action_solver`: conditional inexact rates & certificates.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function Matrix Metric Set Topology
open Matrix (PosDefMatrix)
open NormedSpace (exp)
open scoped ContDiff InnerProductSpace Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace
open scoped Topology

namespace Papers.arxiv_2607_06723

open Matrix.PosDefMatrix (frobNorm frobNormSq)

/-! ### Private matrix, block-diagonal, reindexing, and Frobenius helpers -/

section Helpers

private lemma isHermitian_transpose_eq {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    Mᵀ = M := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hM.eq
private lemma isHermitian_of_transpose_eq {ι : Type*} {M : Matrix ι ι ℝ} (hM : Mᵀ = M) :
    M.IsHermitian := by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hM]
private lemma isHermitian_smul_real {ι : Type*} {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (c : ℝ) : (c • H).IsHermitian := by rw [IsHermitian, conjTranspose_smul, star_trivial, hH.eq]
private lemma isHermitian_cfc_log {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    (cfc Real.log M).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log M)

private lemma posDef_fromBlocks_diag {ι κ : Type*} [Finite ι] [Finite κ]
    {A : Matrix ι ι ℝ} {D : Matrix κ κ ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    (fromBlocks A 0 0 D).PosDef := by
  classical
  have := Fintype.ofFinite ι; have := Fintype.ofFinite κ
  let : NormedAlgebra ℚ (Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) := TauCeti.normedAlgebraRatOfReal
  rw [← hA.exp_cfc_log, ← hD.exp_cfc_log, ← Matrix.exp_fromBlocks_diagonal]
  exact (Matrix.IsHermitian.fromBlocks (isHermitian_cfc_log A) (by simp)
    (isHermitian_cfc_log D)).posDef_exp
private lemma cfc_log_fromBlocks_diag {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {A : Matrix ι ι ℝ} {D : Matrix κ κ ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    cfc Real.log (fromBlocks A 0 0 D) = fromBlocks (cfc Real.log A) 0 0 (cfc Real.log D) := by
  let : NormedAlgebra ℚ (Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) := TauCeti.normedAlgebraRatOfReal
  have hh : (fromBlocks (cfc Real.log A) 0 0 (cfc Real.log D)).IsHermitian :=
    Matrix.IsHermitian.fromBlocks (isHermitian_cfc_log A) (by simp) (isHermitian_cfc_log D)
  rw [← show exp (fromBlocks (cfc Real.log A) 0 0 (cfc Real.log D)) = fromBlocks A 0 0 D by
    rw [Matrix.exp_fromBlocks_diagonal, hA.exp_cfc_log, hD.exp_cfc_log], hh.cfc_log_exp]
private lemma rpow_fromBlocks_diag {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {A : Matrix ι ι ℝ} {D : Matrix κ κ ℝ} (hA : A.PosDef) (hD : D.PosDef)
    (s : ℝ) : (fromBlocks A 0 0 D) ^ s = fromBlocks (A ^ s) 0 0 (D ^ s) := by
  let : NormedAlgebra ℚ (Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) := TauCeti.normedAlgebraRatOfReal
  rw [(posDef_fromBlocks_diag hA hD).rpow_eq_exp_smul_cfc_log, cfc_log_fromBlocks_diag hA hD,
    show s • fromBlocks (cfc Real.log A) 0 0 (cfc Real.log D) =
      fromBlocks (s • cfc Real.log A) 0 0 (s • cfc Real.log D) by ext (i | i) (j | j) <;> simp,
    Matrix.exp_fromBlocks_diagonal, ← hA.rpow_eq_exp_smul_cfc_log, ← hD.rpow_eq_exp_smul_cfc_log]
private lemma cfc_log_pos_smul_one {n : ℕ} {c : ℝ} (hc : 0 < c) :
    cfc Real.log (c • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      Real.log c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [← show exp (Real.log c • (1 : Matrix (Fin n) (Fin n) ℝ)) = c • 1 by
    rw [NormedSpace.exp_real_smul_one, Real.exp_log hc]]
  exact (isHermitian_smul_real isHermitian_one (Real.log c)).cfc_log_exp
private lemma rpow_pos_smul_one {n : ℕ} {c : ℝ} (hc : 0 < c) (s : ℝ) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ)) ^ s = (c ^ s) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  let : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := TauCeti.normedAlgebraRatOfReal
  rw [(Matrix.PosDef.one.smul hc).rpow_eq_exp_smul_cfc_log, cfc_log_pos_smul_one hc, smul_smul,
    NormedSpace.exp_real_smul_one, mul_comm s (Real.log c), ← Real.rpow_def_of_pos hc]
private lemma invSqrt_mul_invSqrt_eq_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : PosDefMatrix ι) : (P.invSqrt : Matrix ι ι ℝ) * P.invSqrt = (P : Matrix ι ι ℝ)⁻¹ :=
  (Matrix.inv_eq_left_inv <| by
    rw [← P.sqrt_mul_sqrt, show (P.invSqrt.val * P.invSqrt.val) * (P.sqrt.val * P.sqrt.val) =
      P.invSqrt.val * (P.invSqrt.val * P.sqrt.val) * P.sqrt.val by simp only [Matrix.mul_assoc],
      P.invSqrt_mul_sqrt, Matrix.mul_one, P.invSqrt_mul_sqrt]).symm
private lemma posDef_conj_invSqrt {ι : Type*} [Fintype ι] [DecidableEq ι] (P R : PosDefMatrix ι) :
    ((P.invSqrt : Matrix ι ι ℝ) * (R : Matrix ι ι ℝ) * P.invSqrt).PosDef := by
  have hnh := P.invSqrt.prop
  simpa only [← conjTranspose_eq_transpose_of_trivial, hnh.1.eq] using
    R.prop.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hnh.isUnit)
private lemma submatrix_equiv_mul {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (A B : Matrix β β ℝ) : (A * B).submatrix e e = A.submatrix e e * B.submatrix e e := by
  ext i j; simpa [Matrix.submatrix_apply, Matrix.mul_apply] using
    (e.sum_comp fun k ↦ A (e i) k * B k (e j)).symm
private lemma posDef_submatrix_equiv_iff {α β : Type*} (e : α ≃ β) (A : Matrix β β ℝ) :
    (A.submatrix e e).PosDef ↔ A.PosDef :=
  ⟨fun h ↦ by simpa [Matrix.submatrix_submatrix] using h.submatrix e.symm.injective,
    fun h ↦ h.submatrix e.injective⟩
private def submatrixAlgEquiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) : Matrix β β ℝ ≃ₐ[ℝ] Matrix α α ℝ where
  toFun A := A.submatrix e e; invFun B := B.submatrix e.symm e.symm
  left_inv A := by ext i j; simp
  right_inv B := by ext i j; simp
  map_mul' := submatrix_equiv_mul e; map_add' _ _ := rfl
  commutes' r := by
    ext i j; simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, e.injective.eq_iff]
private lemma exp_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (A : Matrix β β ℝ) :
    (exp A).submatrix e e = exp (A.submatrix e e) :=
  let f : Matrix β β ℝ →A[ℝ] Matrix α α ℝ :=
    { (submatrixAlgEquiv e).toAlgHom with
      cont := (submatrixAlgEquiv e).toLinearEquiv.toContinuousLinearEquiv.continuous }
  NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) f f.continuous A
    (by rw [Metric.mem_eball, NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)
private lemma cfc_log_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) {A : Matrix β β ℝ} (hA : A.PosDef) :
    (cfc Real.log A).submatrix e e = cfc Real.log (A.submatrix e e) := by
  have hh : ((cfc Real.log A).submatrix e e).IsHermitian := isHermitian_of_transpose_eq <| by
    ext i j
    simpa using congrFun (congrFun (isHermitian_transpose_eq (isHermitian_cfc_log A)) (e i)) (e j)
  conv_rhs => rw [← hA.exp_cfc_log, exp_submatrix_equiv e]
  exact hh.cfc_log_exp.symm
private lemma rpow_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) {A : Matrix β β ℝ} (hA : A.PosDef) (s : ℝ) :
    (A ^ s).submatrix e e = (A.submatrix e e) ^ s := by
  have hAe : (A.submatrix e e).PosDef := (posDef_submatrix_equiv_iff e A).mpr hA
  rw [hA.rpow_eq_exp_smul_cfc_log, hAe.rpow_eq_exp_smul_cfc_log, exp_submatrix_equiv e]
  exact congrArg exp <| by rw [← cfc_log_submatrix_equiv e hA]; rfl
private lemma trace_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (A : Matrix β β ℝ) : (A.submatrix e e).trace = A.trace := by
  simpa [Matrix.trace] using e.sum_comp (fun b ↦ A b b)
private lemma frobNorm_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (A : Matrix β β ℝ) : frobNorm (A.submatrix e e) = frobNorm A := by
  rw [PosDefMatrix.frobNorm_def, PosDefMatrix.frobNorm_def, PosDefMatrix.frobNormSq_def,
    PosDefMatrix.frobNormSq_def]; congr 1
  rw [← e.sum_comp fun a ↦ ∑ b, A a b ^ 2]
  exact Finset.sum_congr rfl fun i _ ↦ e.sum_comp fun b ↦ A (e i) b ^ 2
private lemma frobNorm_sq_fromBlocks_diag {r q : ℕ} (H : Matrix (Fin r) (Fin r) ℝ)
    (C : Matrix (Fin q) (Fin q) ℝ) :
    frobNorm (fromBlocks H 0 0 C) ^ 2 = frobNorm H ^ 2 + frobNorm C ^ 2 := by
  rw [PosDefMatrix.frobNorm_sq, PosDefMatrix.frobNorm_sq, PosDefMatrix.frobNorm_sq,
    PosDefMatrix.frobNormSq_def, PosDefMatrix.frobNormSq_def, PosDefMatrix.frobNormSq_def,
    Fintype.sum_sum_type]; simp [Fintype.sum_sum_type]
private lemma frobNorm_smul_one_sq {q : ℕ} (c : ℝ) :
    frobNorm (c • (1 : Matrix (Fin q) (Fin q) ℝ)) ^ 2 = (q : ℝ) * c ^ 2 := by
  rw [PosDefMatrix.frobNorm_sq, PosDefMatrix.frobNormSq_eq_trace_transpose_mul,
    transpose_smul, transpose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul, smul_eq_mul]; ring
private def toMatEuc {ι : Type*} (M : Matrix ι ι ℝ) : EuclideanSpace ℝ (ι × ι) :=
  (WithLp.equiv 2 (ι × ι → ℝ)).symm fun p ↦ M p.1 p.2
private lemma frobNorm_eq_norm_toMatEuc {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    frobNorm M = ‖toMatEuc M‖ := by
  rw [PosDefMatrix.frobNorm_def, PosDefMatrix.frobNormSq_def,
    EuclideanSpace.norm_eq (toMatEuc M), Fintype.sum_prod_type]
  simp [toMatEuc, Real.norm_eq_abs, sq_abs]
private lemma frobNorm_add_le {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  rw [frobNorm_eq_norm_toMatEuc, frobNorm_eq_norm_toMatEuc, frobNorm_eq_norm_toMatEuc]
  exact norm_add_le (toMatEuc A) (toMatEuc B)
private lemma frobNorm_sub_le {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) :
    frobNorm (A - B) ≤ frobNorm A + frobNorm B := by
  rw [sub_eq_add_neg, ← PosDefMatrix.frobNorm_neg B]; exact frobNorm_add_le A (-B)
private lemma abs_trace_transpose_mul_le {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) :
    |(Aᵀ * B).trace| ≤ frobNorm A * frobNorm B := by
  have htr : (Aᵀ * B).trace = inner ℝ (toMatEuc A) (toMatEuc B) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
    simp only [toMatEuc, WithLp.equiv_symm_apply, Pi.star_apply, star_trivial, Matrix.trace,
      Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [htr, frobNorm_eq_norm_toMatEuc A, frobNorm_eq_norm_toMatEuc B]
  exact abs_real_inner_le_norm (toMatEuc A) (toMatEuc B)
private lemma sq_le_mul_pow_imp_le_sqrt_rpow {a b q : ℝ} {k : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) (h : a ^ 2 ≤ b * q ^ k) :
    a ≤ Real.sqrt b * q ^ ((k : ℝ) / 2) := by
  have hsqrt := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq ha, Real.sqrt_mul hb, Real.sqrt_eq_rpow (q ^ k),
    ← Real.rpow_natCast, ← Real.rpow_mul hq] at hsqrt
  simpa [div_eq_mul_inv] using hsqrt
private lemma castAdd_ne_natAdd {s q : ℕ} (a : Fin s) (b : Fin q) :
    Fin.castAdd q a ≠ Fin.natAdd s b := by intro h; have := congrArg Fin.val h; simp at this; omega
private lemma inner_sum_mul_eq {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, x.ofLp i * y.ofLp i = inner ℝ x y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]
private lemma mat_cols_transpose_mul {d n₁ n₂ : ℕ}
    (f₁ : Fin n₁ → EuclideanSpace ℝ (Fin d)) (f₂ : Fin n₂ → EuclideanSpace ℝ (Fin d)) :
    (Matrix.of fun i j ↦ (f₁ j).ofLp i)ᵀ * (Matrix.of fun i k ↦ (f₂ k).ofLp i) =
      Matrix.of fun j k ↦ inner ℝ (f₁ j) (f₂ k) := by
  ext j k; simpa [Matrix.mul_apply] using inner_sum_mul_eq (f₁ j) (f₂ k)
private lemma sumElim_orth {d n₁ n₂ : ℕ} (P : Matrix (Fin d) (Fin n₁) ℝ)
    (Q : Matrix (Fin d) (Fin n₂) ℝ) (hPP : Pᵀ * P = 1) (hPQ : Pᵀ * Q = 0) (hQP : Qᵀ * P = 0)
    (hQQ : Qᵀ * Q = 1) :
    let X := (Matrix.of fun i ↦ Sum.elim (P i) (Q i)).submatrix id finSumFinEquiv.symm
    Xᵀ * X = 1 := by
  intro X; ext j₁ j₂; obtain ⟨p₁, rfl⟩ := finSumFinEquiv.surjective j₁
  obtain ⟨p₂, rfl⟩ := finSumFinEquiv.surjective j₂
  simp only [Matrix.one_apply, finSumFinEquiv.injective.eq_iff]
  rcases p₁ with a₁ | b₁ <;> rcases p₂ with a₂ | b₂
  · simpa [X, Matrix.mul_apply, transpose_apply, Function.swap_def, Matrix.one_apply] using
      congrFun (congrFun hPP a₁) a₂
  · simpa [X, Matrix.mul_apply, transpose_apply, Function.swap_def] using
      congrFun (congrFun hPQ a₁) b₂
  · simpa [X, Matrix.mul_apply, transpose_apply, Function.swap_def] using
      congrFun (congrFun hQP b₁) a₂
  · simpa [X, Matrix.mul_apply, transpose_apply, Function.swap_def, Matrix.one_apply] using
      congrFun (congrFun hQQ b₁) b₂
private lemma sumElim_orth_right {d n₁ n₂ k : ℕ} (P : Matrix (Fin d) (Fin n₁) ℝ)
    (Q : Matrix (Fin d) (Fin n₂) ℝ) (R : Matrix (Fin d) (Fin k) ℝ)
    (hPR : Pᵀ * R = 0) (hQR : Qᵀ * R = 0) :
    let X := (Matrix.of fun i ↦ Sum.elim (P i) (Q i)).submatrix id finSumFinEquiv.symm
    Xᵀ * R = 0 := by
  intro X; ext j l; obtain ⟨p, rfl⟩ := finSumFinEquiv.surjective j; rcases p with a | b
  · simpa [X, Matrix.mul_apply, transpose_apply, Function.swap_def] using
      congrFun (congrFun hPR a) l
  · simpa [X, Matrix.mul_apply, transpose_apply, Function.swap_def] using
      congrFun (congrFun hQR b) l
private lemma sumElim_mul_transpose {d n₁ n₂ : ℕ} (P : Matrix (Fin d) (Fin n₁) ℝ)
    (Q : Matrix (Fin d) (Fin n₂) ℝ) :
    let X := (Matrix.of fun i ↦ Sum.elim (P i) (Q i)).submatrix id finSumFinEquiv.symm
    X * Xᵀ = P * Pᵀ + Q * Qᵀ := by
  intro X; ext i₁ i₂; simp only [Matrix.mul_apply, Matrix.add_apply, transpose_apply]
  rw [← finSumFinEquiv.sum_comp (fun k ↦ X i₁ k * X i₂ k), Fintype.sum_sum_type]; simp [X]
private lemma sumElim_proj_eq_one {d n₁ n₂ : ℕ} (hdim : n₁ + n₂ = d)
    (P : Matrix (Fin d) (Fin n₁) ℝ) (Q : Matrix (Fin d) (Fin n₂) ℝ)
    (hPP : Pᵀ * P = 1) (hPQ : Pᵀ * Q = 0) (hQP : Qᵀ * P = 0) (hQQ : Qᵀ * Q = 1) :
    P * Pᵀ + Q * Qᵀ = 1 := by
  let X0 := (Matrix.of fun i ↦ Sum.elim (P i) (Q i)).submatrix id finSumFinEquiv.symm
  let X : Matrix (Fin d) (Fin d) ℝ := X0.submatrix id (finCongr hdim).symm
  have hXtX : Xᵀ * X = 1 := by
    have h0 := sumElim_orth P Q hPP hPQ hQP hQQ; dsimp only at h0
    ext j₁ j₂; simpa [X, X0, Matrix.mul_apply, Matrix.one_apply,
      (finCongr hdim).symm.injective.eq_iff] using
      congrFun (congrFun h0 ((finCongr hdim).symm j₁)) ((finCongr hdim).symm j₂)
  have hXeq : X * Xᵀ = X0 * X0ᵀ := by
    ext i₁ i₂; simp only [X, Matrix.mul_apply, submatrix_apply, id_eq, transpose_apply]
    exact (finCongr hdim).symm.sum_comp fun k ↦ X0 i₁ k * X0 i₂ k
  rw [← sumElim_mul_transpose P Q, ← hXeq, mul_eq_one_comm.mp hXtX]

end Helpers

/-! ### Part 1: Active Canonical Solver (, Appendix F.3) -/

section ActiveCoreSolver

/-- An active-adapted orthonormal frame $(U, V_a, Z)$ for `A` and `B : ActionBase A`,
splitting $\mathbb{R}^d = \mathrm{col}(A) \oplus (\mathrm{col}(A)^\perp \cap \mathcal{W}_A)
\oplus \mathcal{W}_A^\perp$ with dimensions $m$, $s = r - m$, and $q = d - r$. -/
structure ActiveAdaptedFrame {d m s q : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) (B : ActionBase A) where
  /-- Ambient dimension decomposition $m + (s + q) = d$. -/
  dim_add : m + (s + q) = d
  /-- Nonempty hidden complement dimension $s + q > 0$. -/
  hn_pos : 0 < s + q
  /-- Orthonormal visible column frame $U \in \mathbb{R}^{d \times m}$. -/
  U : Matrix (Fin d) (Fin m) ℝ
  /-- Orthonormal active-hidden frame $V_a \in \mathbb{R}^{d \times s}$. -/
  V_a : Matrix (Fin d) (Fin s) ℝ
  /-- Orthonormal inactive complement frame $Z \in \mathbb{R}^{d \times q}$. -/
  Z : Matrix (Fin d) (Fin q) ℝ
  /-- Invertible visible coordinate factor $C \in \mathrm{GL}_m(\mathbb{R})$. -/
  C : Matrix (Fin m) (Fin m) ℝ
  /-- Invertibility of $C$. -/
  isUnit_C : IsUnit C
  /-- Thin factorization $U C = A$. -/
  fac_A : U * C = A
  /-- Orthonormality $U^\top U = I_m$. -/
  orth_U : Uᵀ * U = 1
  /-- Orthonormality $V_a^\top V_a = I_s$. -/
  orth_Va : V_aᵀ * V_a = 1
  /-- Orthonormality $Z^\top Z = I_q$. -/
  orth_Z : Zᵀ * Z = 1
  /-- Mutual orthogonality $U^\top V_a = 0$. -/
  orth_UVa : Uᵀ * V_a = 0
  /-- Mutual orthogonality $U^\top Z = 0$. -/
  orth_UZ : Uᵀ * Z = 0
  /-- Mutual orthogonality $V_a^\top Z = 0$. -/
  orth_VaZ : V_aᵀ * Z = 0
  /-- Resolution of the identity $U U^\top + V_a V_a^\top + Z Z^\top = I_d$. -/
  proj_sum : U * Uᵀ + V_a * V_aᵀ + Z * Zᵀ = 1
  /-- Inactive orthogonality $Z^\top B = 0$. -/
  Z_mul_B : Zᵀ * (B : Matrix (Fin d) (Fin m) ℝ) = 0
  /-- Every column of $V_a$ lies in `activeSubspace A B.1`. -/
  col_Va_mem : ∀ j : Fin s,
    (WithLp.toLp 2 fun i ↦ V_a i j : EuclideanSpace ℝ (Fin d)) ∈
      activeSubspace A (B : Matrix (Fin d) (Fin m) ℝ)

/-- Unconditional existence of an `ActiveAdaptedFrame` for any full-column-rank `A` with
$m < d$ and $B \in \mathcal{B}_A$. -/
theorem exists_activeAdaptedFrame {d m : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    (hA : Function.Injective A.mulVec) (hlt : m < d) (B : ActionBase A) :
    let r := Module.finrank ℝ (activeSubspace A (B : Matrix (Fin d) (Fin m) ℝ))
    let s := r - m; let q := d - r
    Nonempty (ActiveAdaptedFrame (s := s) (q := q) A B) := by
  intro r s q; let W := activeSubspace A (B : Matrix (Fin d) (Fin m) ℝ)
  have hm_le_r := le_finrank_activeSubspace hA (B : Matrix (Fin d) (Fin m) ℝ)
  have hr_le_d := finrank_activeSubspace_le_dim A (B : Matrix (Fin d) (Fin m) ℝ)
  have hdim_add : m + (s + q) = d := by omega
  have hn_pos : 0 < s + q := by omega
  let f : (Fin m → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.comp (Matrix.mulVecLin A)
  have hf_inj : Function.Injective f := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.injective.comp hA
  let W_A : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := LinearMap.range f
  have hWA_le_W : W_A ≤ W := by
    rintro _ ⟨x, rfl⟩
    rw [show f x = ∑ j : Fin m, x j • (WithLp.toLp 2 fun i ↦ A i j : EuclideanSpace ℝ (Fin d)) by
      ext i; simp [f, Matrix.mulVec, dotProduct, mul_comm]]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (col_A_mem_activeSubspace A (B : Matrix (Fin d) (Fin m) ℝ) j)
  have hm_eq : Module.finrank ℝ W_A = m := by
    rw [LinearEquiv.finrank_eq (LinearEquiv.ofInjective f hf_inj).symm, Module.finrank_fin_fun]
  let W_A_sub : Submodule ℝ W := W_A.comap W.subtype
  have hsub_fin : Module.finrank ℝ W_A_sub = m := by
    have hmap : W_A_sub.map W.subtype = W_A := by
      rw [Submodule.map_comap_eq, W.range_subtype, inf_eq_right.mpr hWA_le_W]
    rw [← hmap, Submodule.finrank_map_subtype_eq] at hm_eq; exact hm_eq
  let W_a_sub : Submodule ℝ W := W_A_subᗮ
  have hs_eq : Module.finrank ℝ W_a_sub = s := by
    have h := W_A_sub.finrank_add_finrank_orthogonal; rw [hsub_fin] at h
    change m + Module.finrank ℝ W_a_sub = r at h; omega
  have hq_eq : Module.finrank ℝ (Wᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) = q := by
    have h := W.finrank_add_finrank_orthogonal; rw [finrank_euclideanSpace_fin] at h
    change r + Module.finrank ℝ (Wᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) = d at h; omega
  let bU := (stdOrthonormalBasis ℝ W_A).reindex (finCongr hm_eq)
  let bVa := (stdOrthonormalBasis ℝ W_a_sub).reindex (finCongr hs_eq)
  let bZ := (stdOrthonormalBasis ℝ Wᗮ).reindex (finCongr hq_eq)
  let U : Matrix (Fin d) (Fin m) ℝ := Matrix.of fun i j ↦ ((bU j : EuclideanSpace ℝ (Fin d))).ofLp i
  let V_a : Matrix (Fin d) (Fin s) ℝ :=
    Matrix.of fun i k ↦ (((bVa k : W) : EuclideanSpace ℝ (Fin d))).ofLp i
  let Z : Matrix (Fin d) (Fin q) ℝ := Matrix.of fun i l ↦ ((bZ l : EuclideanSpace ℝ (Fin d))).ofLp i
  have hUU : Uᵀ * U = 1 := by
    rw [mat_cols_transpose_mul]; ext j₁ j₂
    simp only [of_apply, Matrix.one_apply, ← Submodule.coe_inner W_A]
    exact orthonormal_iff_ite.mp bU.orthonormal j₁ j₂
  have hVaVa : V_aᵀ * V_a = 1 := by
    rw [mat_cols_transpose_mul]; ext k₁ k₂
    simp only [of_apply, Matrix.one_apply, ← Submodule.coe_inner W, ← Submodule.coe_inner W_a_sub]
    exact orthonormal_iff_ite.mp bVa.orthonormal k₁ k₂
  have hZZ : Zᵀ * Z = 1 := by
    rw [mat_cols_transpose_mul]; ext l₁ l₂
    simp only [of_apply, Matrix.one_apply, ← Submodule.coe_inner Wᗮ]
    exact orthonormal_iff_ite.mp bZ.orthonormal l₁ l₂
  have hUVa : Uᵀ * V_a = 0 := by
    rw [mat_cols_transpose_mul]; ext j k
    rw [of_apply, ← Submodule.coe_inner W ⟨_, hWA_le_W (bU j).2⟩ (bVa k).1]
    exact (Submodule.mem_orthogonal W_A_sub _).mp (bVa k).2 ⟨_, hWA_le_W (bU j).2⟩ (bU j).2
  have hUZ : Uᵀ * Z = 0 := by
    rw [mat_cols_transpose_mul]; ext j l
    exact Submodule.inner_right_of_mem_orthogonal (hWA_le_W (bU j).2) (bZ l).2
  have hVaZ : V_aᵀ * Z = 0 := by
    rw [mat_cols_transpose_mul]; ext k l
    exact Submodule.inner_right_of_mem_orthogonal (bVa k).1.2 (bZ l).2
  have hVaU : V_aᵀ * U = 0 := by rw [← transpose_zero, ← hUVa, transpose_mul, transpose_transpose]
  have hZU : Zᵀ * U = 0 := by rw [← transpose_zero, ← hUZ, transpose_mul, transpose_transpose]
  have hZVa : Zᵀ * V_a = 0 := by rw [← transpose_zero, ← hVaZ, transpose_mul, transpose_transpose]
  let V := (Matrix.of fun i ↦ Sum.elim (V_a i) (Z i)).submatrix id finSumFinEquiv.symm
  have hVV : Vᵀ * V = 1 := sumElim_orth V_a Z hVaVa hVaZ hZVa hZZ
  have hVU : Vᵀ * U = 0 := sumElim_orth_right V_a Z U hVaU hZU
  have hUV : Uᵀ * V = 0 := by rw [← transpose_zero, ← hVU, transpose_mul, transpose_transpose]
  have hproj : U * Uᵀ + V_a * V_aᵀ + Z * Zᵀ = 1 := by
    rw [add_assoc, ← sumElim_mul_transpose V_a Z]
    exact sumElim_proj_eq_one hdim_add U V hUU hUV hVU hVV
  have hZ_mat (M : Matrix (Fin d) (Fin m) ℝ)
      (hM : ∀ j, (WithLp.toLp 2 fun i ↦ M i j : EuclideanSpace ℝ (Fin d)) ∈ W) : Zᵀ * M = 0 := by
    ext l j; change (∑ i, ((bZ l : EuclideanSpace ℝ (Fin d))).ofLp i *
      (WithLp.toLp 2 fun i ↦ M i j : EuclideanSpace ℝ (Fin d)).ofLp i) = 0
    rw [inner_sum_mul_eq]; exact Submodule.inner_left_of_mem_orthogonal (hM j) (bZ l).2
  have hZA := hZ_mat A (col_A_mem_activeSubspace A B.1)
  have hZB := hZ_mat B.1 (col_B_mem_activeSubspace A B.1)
  have hVaA : V_aᵀ * A = 0 := by
    rw [show A = Matrix.of fun i j ↦
        (WithLp.toLp 2 (fun i ↦ A i j) : EuclideanSpace ℝ (Fin d)).ofLp i from rfl,
      mat_cols_transpose_mul]
    ext k j; have hj : (WithLp.toLp 2 (fun i ↦ A i j) : EuclideanSpace ℝ (Fin d)) ∈ W_A :=
      ⟨Pi.single j 1, by ext i; simp [f, Matrix.mulVec_single]⟩
    rw [of_apply, ← Submodule.coe_inner W (bVa k).1 ⟨_, hWA_le_W hj⟩, real_inner_comm]
    exact (Submodule.mem_orthogonal W_A_sub _).mp (bVa k).2 ⟨_, hWA_le_W hj⟩ hj
  let C : Matrix (Fin m) (Fin m) ℝ := Uᵀ * A
  have hUC : U * C = A := by
    simpa [Matrix.add_mul, Matrix.mul_assoc, hVaA, hZA] using
      show (U * Uᵀ + V_a * V_aᵀ + Z * Zᵀ) * A = A by rw [hproj, Matrix.one_mul]
  have hC_unit : IsUnit C := Matrix.mulVec_injective_iff_isUnit.mp fun x y hxy ↦ hA <| by
    rw [← hUC, ← mulVec_mulVec, hxy, mulVec_mulVec]
  exact ⟨⟨hdim_add, hn_pos, U, V_a, Z, C, hC_unit, hUC, hUU, hVaVa, hZZ, hUVa, hUZ, hVaZ,
    hproj, hZB, fun j ↦ (show (WithLp.toLp 2 fun i ↦ V_a i j : EuclideanSpace ℝ (Fin d)) =
      ((bVa j : W) : EuclideanSpace ℝ (Fin d)) from by ext i; rfl) ▸ (bVa j).1.2⟩⟩

namespace ActiveAdaptedFrame
variable {d m s q : ℕ} {A : Matrix (Fin d) (Fin m) ℝ} {B : ActionBase A}
/-- Associative ambient dimension sum $m + s + q = d$. -/
theorem hs_add (AF : ActiveAdaptedFrame (s := s) (q := q) A B) : m + s + q = d := by
  rw [add_assoc, AF.dim_add]
section FrameOperations
variable (AF : ActiveAdaptedFrame (s := s) (q := q) A B)
/-- Mutual orthogonality $V_a^\top U = 0$. -/
theorem orth_VaU : AF.V_aᵀ * AF.U = 0 := by
  rw [← transpose_zero, ← AF.orth_UVa, transpose_mul, transpose_transpose]
/-- Mutual orthogonality $Z^\top U = 0$. -/
theorem orth_ZU : AF.Zᵀ * AF.U = 0 := by
  rw [← transpose_zero, ← AF.orth_UZ, transpose_mul, transpose_transpose]
/-- Mutual orthogonality $Z^\top V_a = 0$. -/
theorem orth_ZVa : AF.Zᵀ * AF.V_a = 0 := by
  rw [← transpose_zero, ← AF.orth_VaZ, transpose_mul, transpose_transpose]
/-- Inactive orthogonality $Z^\top A = 0$. -/
theorem Z_mul_A : AF.Zᵀ * A = 0 := by
  rw [show AF.Zᵀ * A = (AF.Zᵀ * AF.U) * AF.C from
      (congrArg (AF.Zᵀ * ·) AF.fac_A.symm).trans (Matrix.mul_assoc _ _ _).symm,
    AF.orth_ZU, Matrix.zero_mul]
/-- The packed hidden complement basis $V = [V_a, Z] \in \mathbb{R}^{d \times (s + q)}$. -/
def V : Matrix (Fin d) (Fin (s + q)) ℝ :=
  (Matrix.of fun i ↦ Sum.elim (AF.V_a i) (AF.Z i)).submatrix id finSumFinEquiv.symm
/-- Definitional equality for `ActiveAdaptedFrame.V`. -/
theorem V_def : AF.V = (Matrix.of fun i ↦ Sum.elim (AF.V_a i) (AF.Z i)).submatrix id
    finSumFinEquiv.symm := by rfl
/-- Evaluation of `AF.V` at `finSumFinEquiv (Sum.inl k)`. -/
theorem V_apply_inl (i : Fin d) (k : Fin s) :
    AF.V i (finSumFinEquiv (Sum.inl k)) = AF.V_a i k := by simp [V]
/-- Evaluation of `AF.V` at `finSumFinEquiv (Sum.inr l)`. -/
theorem V_apply_inr (i : Fin d) (l : Fin q) :
    AF.V i (finSumFinEquiv (Sum.inr l)) = AF.Z i l := by simp [V]
/-- Evaluation of `AF.V` at `Fin.castAdd q k`. -/
@[simp] theorem V_apply_castAdd (i : Fin d) (k : Fin s) :
    AF.V i (Fin.castAdd q k) = AF.V_a i k := by
  simpa [finSumFinEquiv_apply_left] using AF.V_apply_inl i k
/-- Evaluation of `AF.V` at `Fin.natAdd s l`. -/
@[simp] theorem V_apply_natAdd (i : Fin d) (l : Fin q) :
    AF.V i (Fin.natAdd s l) = AF.Z i l := by
  simpa [finSumFinEquiv_apply_right] using AF.V_apply_inr i l
/-- Packing `ActiveAdaptedFrame` into an `ActionFrame` of hidden dimension $n = s + q$. -/
def toActionFrame : ActionFrame (n := s + q) A where
  dim_add := AF.dim_add; hn_pos := AF.hn_pos; U := AF.U; V := AF.V; C := AF.C
  isUnit_C := AF.isUnit_C; fac_A := AF.fac_A; orth_U := AF.orth_U
  orth_V := sumElim_orth AF.V_a AF.Z AF.orth_Va AF.orth_VaZ AF.orth_ZVa AF.orth_Z
  orth_UV := by
    rw [← transpose_zero, ← show AF.Vᵀ * AF.U = 0 from
      sumElim_orth_right AF.V_a AF.Z AF.U AF.orth_VaU AF.orth_ZU, transpose_mul,
      transpose_transpose]
  proj_sum := by rw [V, sumElim_mul_transpose, ← add_assoc]; exact AF.proj_sum
/-- Definitional field equalities for `ActiveAdaptedFrame.toActionFrame`. -/
theorem toActionFrame_def :
    AF.toActionFrame.U = AF.U ∧ AF.toActionFrame.V = AF.V ∧ AF.toActionFrame.C = AF.C := by
  exact ⟨rfl, rfl, rfl⟩
/-- The orthonormal active-subspace basis $E = [U, V_a] \in \mathbb{R}^{d \times (m + s)}$. -/
def E : Matrix (Fin d) (Fin (m + s)) ℝ :=
  (Matrix.of fun i ↦ Sum.elim (AF.U i) (AF.V_a i)).submatrix id finSumFinEquiv.symm
/-- Definitional equality for `ActiveAdaptedFrame.E`. -/
theorem E_def : AF.E = (Matrix.of fun i ↦ Sum.elim (AF.U i) (AF.V_a i)).submatrix id
    finSumFinEquiv.symm := by rfl
/-- Evaluation of `AF.E` at `finSumFinEquiv (Sum.inl j)`. -/
theorem E_apply_inl (i : Fin d) (j : Fin m) :
    AF.E i (finSumFinEquiv (Sum.inl j)) = AF.U i j := by simp [E]
/-- Evaluation of `AF.E` at `finSumFinEquiv (Sum.inr k)`. -/
theorem E_apply_inr (i : Fin d) (k : Fin s) :
    AF.E i (finSumFinEquiv (Sum.inr k)) = AF.V_a i k := by simp [E]
/-- Evaluation of `AF.E` at `Fin.castAdd s j`. -/
@[simp] theorem E_apply_castAdd (i : Fin d) (j : Fin m) :
    AF.E i (Fin.castAdd s j) = AF.U i j := by
  simpa [finSumFinEquiv_apply_left] using AF.E_apply_inl i j
/-- Evaluation of `AF.E` at `Fin.natAdd m k`. -/
@[simp] theorem E_apply_natAdd (i : Fin d) (k : Fin s) :
    AF.E i (Fin.natAdd m k) = AF.V_a i k := by
  simpa [finSumFinEquiv_apply_right] using AF.E_apply_inr i k
/-- Orthonormality $E^\top E = I_{m + s}$. -/
theorem orth_E : AF.Eᵀ * AF.E = 1 :=
  sumElim_orth AF.U AF.V_a AF.orth_U AF.orth_UVa AF.orth_VaU AF.orth_Va
/-- Mutual orthogonality $E^\top Z = 0$. -/
theorem orth_EZ : AF.Eᵀ * AF.Z = 0 :=
  sumElim_orth_right AF.U AF.V_a AF.Z AF.orth_UZ AF.orth_VaZ
/-- Resolution of the identity $E E^\top + Z Z^\top = I_d$. -/
theorem proj_sum_EZ : AF.E * AF.Eᵀ + AF.Z * AF.Zᵀ = 1 := by
  rw [E, sumElim_mul_transpose]; exact AF.proj_sum
/-- Every column of `AF.E` lies in `activeSubspace A B.1`. -/
theorem col_E_mem (j : Fin (m + s)) :
    (WithLp.toLp 2 fun i ↦ AF.E i j : EuclideanSpace ℝ (Fin d)) ∈
      activeSubspace A (B : Matrix (Fin d) (Fin m) ℝ) := by
  obtain ⟨p, rfl⟩ := finSumFinEquiv.surjective j; rcases p with a | b
  · have hU : AF.U = A * AF.C⁻¹ := by
      rw [show AF.U = AF.U * (AF.C * AF.C⁻¹) by
          rw [mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp AF.isUnit_C), Matrix.mul_one],
        ← Matrix.mul_assoc, AF.fac_A]
    have hcol : (WithLp.toLp 2 fun i ↦ AF.E i (finSumFinEquiv (Sum.inl a)) :
        EuclideanSpace ℝ (Fin d)) = ∑ c : Fin m, AF.C⁻¹ c a •
          (WithLp.toLp 2 fun i ↦ A i c : EuclideanSpace ℝ (Fin d)) := by
      ext i; simpa [E_apply_inl, Matrix.mul_apply, mul_comm] using congrFun (congrFun hU i) a
    rw [hcol]; exact Submodule.sum_mem _ fun c _ ↦
      Submodule.smul_mem _ _ (col_A_mem_activeSubspace A (B : Matrix (Fin d) (Fin m) ℝ) c)
  · simpa [E_apply_inr] using AF.col_Va_mem b
/-- Packing `ActiveAdaptedFrame` into an `ActiveDecomposition` of active dimension $r = m + s$. -/
def toActiveDecomposition :
    ActiveDecomposition (r := m + s) (q := q) A (B : Matrix (Fin d) (Fin m) ℝ) where
  dim_add := AF.hs_add; E := AF.E; Z := AF.Z; orth_E := AF.orth_E; orth_Z := AF.orth_Z
  orth_EZ := AF.orth_EZ; proj_sum := AF.proj_sum_EZ; Z_mul_A := AF.Z_mul_A
  Z_mul_B := AF.Z_mul_B; col_E_mem := AF.col_E_mem
/-- Definitional field equalities for `ActiveAdaptedFrame.toActiveDecomposition`. -/
theorem toActiveDecomposition_def :
    AF.toActiveDecomposition.E = AF.E ∧ AF.toActiveDecomposition.Z = AF.Z := by exact ⟨rfl, rfl⟩
end FrameOperations
/-- Active-subspace dimension bound $r = m + s \le 2m$. -/
theorem active_dim_le {d m s q : ℕ} {A : Matrix (Fin d) (Fin m) ℝ} {B : ActionBase A}
    (AF : ActiveAdaptedFrame (s := s) (q := q) A B) : m + s ≤ 2 * m := by
  rw [← AF.toActiveDecomposition.finrank_activeSubspace_eq]
  exact finrank_activeSubspace_le A (B : Matrix (Fin d) (Fin m) ℝ)
end ActiveAdaptedFrame

/-! ### 2. Active residual splitting and split iteration -/

/-- Canonical index equivalence `(Fin m ⊕ Fin s) ⊕ Fin q ≃ Fin m ⊕ Fin (s + q)`. -/
def activeSplitEquiv (m s q : ℕ) : (Fin m ⊕ Fin s) ⊕ Fin q ≃ Fin m ⊕ Fin (s + q) :=
  (Equiv.sumAssoc (Fin m) (Fin s) (Fin q)).trans ((Equiv.refl (Fin m)).sumCongr finSumFinEquiv)
/-- Definitional equality for `activeSplitEquiv`. -/
theorem activeSplitEquiv_def (m s q : ℕ) : activeSplitEquiv m s q =
    (Equiv.sumAssoc (Fin m) (Fin s) (Fin q)).trans
      ((Equiv.refl (Fin m)).sumCongr finSumFinEquiv) := by rfl

/-- Embedded hidden state $\Sigma = \Sigma_a \oplus \beta I_q \in \mathscr{P}_{s + q}$ from
$\Sigma_a \in \mathrm{SPD}^s$ and $\beta > 0$ with $\det(\Sigma_a)\, \beta^q = 1$. -/
def activeHiddenState {s q : ℕ} (Sigma_a : PosDefMatrix (Fin s)) (β : ℝ) (hβ : 0 < β)
    (hdet : (Sigma_a : Matrix (Fin s) (Fin s) ℝ).det * β ^ q = 1) : DetOneSPD (s + q) :=
  ⟨⟨(fromBlocks (Sigma_a : Matrix (Fin s) (Fin s) ℝ) 0 0
      (β • (1 : Matrix (Fin q) (Fin q) ℝ))).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm,
    (posDef_submatrix_equiv_iff finSumFinEquiv.symm _).mpr
      (posDef_fromBlocks_diag Sigma_a.prop (Matrix.PosDef.one.smul hβ))⟩, by
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul,
      Fintype.card_fin, Matrix.det_one, mul_one, hdet]⟩
/-- Definitional matrix equality for `activeHiddenState`. -/
theorem activeHiddenState_def {s q : ℕ} (Sigma_a : PosDefMatrix (Fin s)) (β : ℝ) (hβ : 0 < β)
    (hdet : (Sigma_a : Matrix (Fin s) (Fin s) ℝ).det * β ^ q = 1) :
    ((activeHiddenState Sigma_a β hβ hdet : DetOneSPD (s + q)) :
        Matrix (Fin (s + q)) (Fin (s + q)) ℝ) =
      (fromBlocks (Sigma_a : Matrix (Fin s) (Fin s) ℝ) 0 0
        (β • (1 : Matrix (Fin q) (Fin q) ℝ))).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by rfl
/-- Reindexing `activeHiddenState` by `finSumFinEquiv` yields `fromBlocks Sigma_a 0 0 (β • 1)`. -/
@[simp] theorem submatrix_activeHiddenState {s q : ℕ} (Sigma_a : PosDefMatrix (Fin s)) (β : ℝ)
    (hβ : 0 < β) (hdet : (Sigma_a : Matrix (Fin s) (Fin s) ℝ).det * β ^ q = 1) :
    ((activeHiddenState Sigma_a β hβ hdet : DetOneSPD (s + q)) :
        Matrix (Fin (s + q)) (Fin (s + q)) ℝ).submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks (Sigma_a : Matrix (Fin s) (Fin s) ℝ) 0 0
        (β • (1 : Matrix (Fin q) (Fin q) ℝ)) := by
  rw [activeHiddenState_def]; ext (i | i) (j | j) <;> simp
/-- `activeHiddenState 1 1` equals `1 : DetOneSPD (s + q)`. -/
@[simp] theorem activeHiddenState_one {s q : ℕ} :
    activeHiddenState (s := s) (q := q) (1 : PosDefMatrix (Fin s)) 1 zero_lt_one (by simp) = 1 := by
  apply DetOneSPD.ext; ext : 1
  rw [activeHiddenState_def, PosDefMatrix.coe_one, one_smul, fromBlocks_one,
    DetOneSPD.coe_one, PosDefMatrix.coe_one]
  ext i j; simp [Matrix.one_apply, finSumFinEquiv.symm.injective.eq_iff]

section ActiveCoordinates
variable {d m s q : ℕ} {A : Matrix (Fin d) (Fin m) ℝ} {B : ActionBase A}
  (AF : ActiveAdaptedFrame (s := s) (q := q) A B)
/-- Visible coordinate block $M(B) = C^{-\top}(A^\top B) C^{-1} \in \mathrm{SPD}^m$. -/
def activeCoordM : PosDefMatrix (Fin m) := coordM AF.toActionFrame B
/-- Definitional equality for `activeCoordM`. -/
theorem activeCoordM_def : activeCoordM AF = coordM AF.toActionFrame B := by rfl
/-- Active off-diagonal coordinate $N_a = V_a^\top B C^{-1} \in \mathbb{R}^{s \times m}$. -/
def activeCoordNa : Matrix (Fin s) (Fin m) ℝ :=
  AF.V_aᵀ * (B : Matrix (Fin d) (Fin m) ℝ) * AF.C⁻¹
/-- Definitional equality for `activeCoordNa`. -/
theorem activeCoordNa_def :
    activeCoordNa AF = AF.V_aᵀ * (B : Matrix (Fin d) (Fin m) ℝ) * AF.C⁻¹ := by rfl
/-- Active shear block $T_a = N_a M^{-1} \in \mathbb{R}^{s \times m}$. -/
def activeCoordTa : Matrix (Fin s) (Fin m) ℝ :=
  activeCoordNa AF * ((activeCoordM AF : PosDefMatrix (Fin m)) : Matrix (Fin m) (Fin m) ℝ)⁻¹
/-- Definitional equality for `activeCoordTa`. -/
theorem activeCoordTa_def : activeCoordTa AF = activeCoordNa AF *
    ((activeCoordM AF : PosDefMatrix (Fin m)) : Matrix (Fin m) (Fin m) ℝ)⁻¹ := by rfl
/-- Active lower unitriangular block shear $L_a = \mathrm{blockLowerShear}(T_a)$. -/
def activeCoordLa : Matrix (Fin m ⊕ Fin s) (Fin m ⊕ Fin s) ℝ :=
  Matrix.blockLowerShear (activeCoordTa AF)
/-- Definitional equality for `activeCoordLa`. -/
theorem activeCoordLa_def :
    activeCoordLa AF = Matrix.blockLowerShear (activeCoordTa AF) := by rfl
/-- Invertibility of the transpose of the inverse active shear $L_a^{-\top}$. -/
theorem isUnit_transpose_inv_activeCoordLa :
    IsUnit (Matrix.blockLowerShear (-activeCoordTa AF))ᵀ :=
  (Matrix.isUnit_iff_isUnit_det _).mpr <| by
    rw [Matrix.det_transpose, Matrix.det_blockLowerShear]; exact isUnit_one
/-- Active reference SPD matrix $R_{0,a} = L_a^{-1} L_a^{-\top} \in \mathrm{SPD}^{m+s}$. -/
def activeCoordR₀a : PosDefMatrix (Fin m ⊕ Fin s) :=
  PosDefMatrix.congr (Matrix.blockLowerShear (-activeCoordTa AF))ᵀ
    (isUnit_transpose_inv_activeCoordLa AF) 1
/-- Definitional equality for `activeCoordR₀a`. -/
theorem activeCoordR₀a_def : activeCoordR₀a AF = PosDefMatrix.congr
    (Matrix.blockLowerShear (-activeCoordTa AF))ᵀ
    (isUnit_transpose_inv_activeCoordLa AF) 1 := by rfl
/-- Active block-diagonal matrix $\mathcal{Q}_a(\Sigma_a) = \mathrm{diag}(M, \rho \Sigma_a)$. -/
def activeCoordQa (Sigma_a : PosDefMatrix (Fin s)) : PosDefMatrix (Fin m ⊕ Fin s) :=
  ⟨fromBlocks (activeCoordM AF : Matrix (Fin m) (Fin m) ℝ) 0 0
      (coordRho AF.toActionFrame B • (Sigma_a : Matrix (Fin s) (Fin s) ℝ)),
    posDef_fromBlocks_diag (activeCoordM AF).prop
      (Sigma_a.prop.smul (coordRho_pos AF.toActionFrame B))⟩
/-- Definitional equality for `activeCoordQa`. -/
theorem activeCoordQa_def (Sigma_a : PosDefMatrix (Fin s)) :
    (activeCoordQa AF Sigma_a : Matrix (Fin m ⊕ Fin s) (Fin m ⊕ Fin s) ℝ) =
      fromBlocks (activeCoordM AF : Matrix (Fin m) (Fin m) ℝ) 0 0
        (coordRho AF.toActionFrame B • (Sigma_a : Matrix (Fin s) (Fin s) ℝ)) := by rfl
/-- Active block residual $\mathcal{R}_a(\Sigma_a) =
\log(\mathcal{Q}_a(\Sigma_a)^{-1/2} R_{0,a} \mathcal{Q}_a(\Sigma_a)^{-1/2})$. -/
def activeResidualCore (Sigma_a : PosDefMatrix (Fin s)) :
    Matrix (Fin m ⊕ Fin s) (Fin m ⊕ Fin s) ℝ :=
  let Qa := activeCoordQa AF Sigma_a
  cfc Real.log ((Qa.invSqrt : Matrix (Fin m ⊕ Fin s) (Fin m ⊕ Fin s) ℝ) *
    (activeCoordR₀a AF : Matrix (Fin m ⊕ Fin s) (Fin m ⊕ Fin s) ℝ) * Qa.invSqrt)
/-- Definitional equality for `activeResidualCore`. -/
theorem activeResidualCore_def (Sigma_a : PosDefMatrix (Fin s)) :
    activeResidualCore AF Sigma_a = let Qa := activeCoordQa AF Sigma_a
      cfc Real.log ((Qa.invSqrt : Matrix (Fin m ⊕ Fin s) (Fin m ⊕ Fin s) ℝ) *
        (activeCoordR₀a AF : Matrix (Fin m ⊕ Fin s) (Fin m ⊕ Fin s) ℝ) * Qa.invSqrt) := by rfl
/-- Inactive scalar residual $r_c(\beta) = -\log(\rho \beta)$. -/
def activeScalarResidual (β : ℝ) : ℝ := -Real.log (coordRho AF.toActionFrame B * β)
/-- Definitional equality for `activeScalarResidual`. -/
theorem activeScalarResidual_def (β : ℝ) :
    activeScalarResidual AF β = -Real.log (coordRho AF.toActionFrame B * β) := by rfl
/-- Common trace mean $\tau = (\mathrm{tr}\,\mathcal{R}_{22}^a + q r_c) / (s + q)$. -/
def activeCommonMean (Sigma_a : PosDefMatrix (Fin s)) (β : ℝ) : ℝ :=
  ((activeResidualCore AF Sigma_a).toBlocks₂₂.trace +
    (q : ℝ) * activeScalarResidual AF β) / ((s + q : ℕ) : ℝ)
/-- Definitional equality for `activeCommonMean`. -/
theorem activeCommonMean_def (Sigma_a : PosDefMatrix (Fin s)) (β : ℝ) :
    activeCommonMean AF Sigma_a β = ((activeResidualCore AF Sigma_a).toBlocks₂₂.trace +
      (q : ℝ) * activeScalarResidual AF β) / ((s + q : ℕ) : ℝ) := by rfl
/-- Active whitened step $W_a(\Sigma_a, \beta) = \mathcal{R}_{22}^a(\Sigma_a) - \tau I_s$. -/
def activeWhitenedWa (Sigma_a : PosDefMatrix (Fin s)) (β : ℝ) : Matrix (Fin s) (Fin s) ℝ :=
  (activeResidualCore AF Sigma_a).toBlocks₂₂ -
    activeCommonMean AF Sigma_a β • (1 : Matrix (Fin s) (Fin s) ℝ)
/-- Definitional equality for `activeWhitenedWa`. -/
theorem activeWhitenedWa_def (Sigma_a : PosDefMatrix (Fin s)) (β : ℝ) :
    activeWhitenedWa AF Sigma_a β = (activeResidualCore AF Sigma_a).toBlocks₂₂ -
      activeCommonMean AF Sigma_a β • (1 : Matrix (Fin s) (Fin s) ℝ) := by rfl
/-- Symmetry of `activeWhitenedWa AF Sigma_a β`. -/
theorem isHermitian_activeWhitenedWa (Sigma_a : PosDefMatrix (Fin s)) (β : ℝ) :
    (activeWhitenedWa AF Sigma_a β).IsHermitian := by
  rw [activeWhitenedWa_def]
  have hR := activeResidualCore_def AF Sigma_a ▸ isHermitian_transpose_eq (isHermitian_cfc_log _)
  exact (isHermitian_of_transpose_eq <| by
    ext i j; simpa [Matrix.toBlocks₂₂] using congrFun (congrFun hR (Sum.inr i)) (Sum.inr j)).sub
      (isHermitian_smul_real isHermitian_one _)
/-- Inactive scalar whitened step $w_c(\Sigma_a, \beta) = r_c - \tau$. -/
def activeWhitenedWc (Sigma_a : PosDefMatrix (Fin s)) (β : ℝ) : ℝ :=
  activeScalarResidual AF β - activeCommonMean AF Sigma_a β
/-- Definitional equality for `activeWhitenedWc`. -/
theorem activeWhitenedWc_def (Sigma_a : PosDefMatrix (Fin s)) (β : ℝ) :
    activeWhitenedWc AF Sigma_a β =
      activeScalarResidual AF β - activeCommonMean AF Sigma_a β := by rfl
/-- Trace balance $\mathrm{tr}(W_a) + q w_c = 0$. -/
theorem activeWhitened_trace_balance (Sigma_a : PosDefMatrix (Fin s)) (β : ℝ) :
    (activeWhitenedWa AF Sigma_a β).trace + (q : ℝ) * activeWhitenedWc AF Sigma_a β = 0 := by
  rw [activeWhitenedWa_def, activeWhitenedWc_def, activeCommonMean_def,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  have hsq : ((s + q : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr AF.hn_pos.ne'
  push_cast at hsq ⊢; field_simp [hsq]; ring

private lemma submatrix_coordN_eq :
    (coordN AF.toActionFrame B).submatrix finSumFinEquiv id =
      Matrix.fromRows (activeCoordNa AF) (0 : Matrix (Fin q) (Fin m) ℝ) := by
  ext (a | b) j
  · simp [coordN_def, activeCoordNa_def, Matrix.mul_apply, AF.toActionFrame_def]
  · have hZB : AF.Zᵀ * (B : Matrix (Fin d) (Fin m) ℝ) * AF.C⁻¹ = 0 := by
      rw [AF.Z_mul_B, Matrix.zero_mul]
    simpa [coordN_def, Matrix.mul_apply, AF.toActionFrame_def] using congrFun (congrFun hZB b) j
private lemma submatrix_coordT_eq :
    (coordT AF.toActionFrame B).submatrix finSumFinEquiv id =
      Matrix.fromRows (activeCoordTa AF) (0 : Matrix (Fin q) (Fin m) ℝ) := by
  have hsub : (coordT AF.toActionFrame B).submatrix finSumFinEquiv id =
      (coordN AF.toActionFrame B).submatrix finSumFinEquiv id *
        ((coordM AF.toActionFrame B : PosDefMatrix (Fin m)) : Matrix (Fin m) (Fin m) ℝ)⁻¹ := by
    ext i j; simp [coordT_def, Matrix.mul_apply]
  rw [hsub, submatrix_coordN_eq AF, fromRows_mul, Matrix.zero_mul]; rfl
private lemma submatrix_blockLowerShear_neg_coordT :
    (Matrix.blockLowerShear (-coordT AF.toActionFrame B)).submatrix
        (activeSplitEquiv m s q) (activeSplitEquiv m s q) =
      fromBlocks (Matrix.blockLowerShear (-activeCoordTa AF)) 0 0
        (1 : Matrix (Fin q) (Fin q) ℝ) := by
  have hT := submatrix_coordT_eq AF
  ext ((i | a) | b) ((j | a') | b') <;>
    simp [activeSplitEquiv_def, Matrix.blockLowerShear_def, Matrix.one_apply,
      castAdd_ne_natAdd, (castAdd_ne_natAdd _ _).symm]
  · simpa [finSumFinEquiv_apply_left] using congrFun (congrFun hT (Sum.inl a)) j
  · simpa [finSumFinEquiv_apply_right] using congrFun (congrFun hT (Sum.inr b)) j
private lemma submatrix_coordR₀_eq :
    ((coordR₀ AF.toActionFrame B : PosDefMatrix (Fin m ⊕ Fin (s + q))) :
        Matrix (Fin m ⊕ Fin (s + q)) (Fin m ⊕ Fin (s + q)) ℝ).submatrix
        (activeSplitEquiv m s q) (activeSplitEquiv m s q) =
      fromBlocks (activeCoordR₀a AF : Matrix (Fin m ⊕ Fin s) (Fin m ⊕ Fin s) ℝ) 0 0
        (1 : Matrix (Fin q) (Fin q) ℝ) := by
  rw [coe_coordR₀, submatrix_equiv_mul (activeSplitEquiv m s q)]
  change _ * ((Matrix.blockLowerShear (-coordT AF.toActionFrame B)).submatrix _ _)ᵀ = _
  rw [submatrix_blockLowerShear_neg_coordT, fromBlocks_transpose, fromBlocks_multiply]
  simp only [transpose_zero, transpose_one, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, zero_add]
  congr 1; rw [activeCoordR₀a_def, PosDefMatrix.coe_congr, transpose_transpose,
    PosDefMatrix.coe_one, Matrix.mul_one]
private lemma submatrix_blockDiagSPD_activeHiddenState (Sigma_a : PosDefMatrix (Fin s)) (β : ℝ)
    (hβ : 0 < β) (hdet : (Sigma_a : Matrix (Fin s) (Fin s) ℝ).det * β ^ q = 1) :
    ((blockDiagSPD (coordM AF.toActionFrame B) (coordRho AF.toActionFrame B)
        (coordRho_pos AF.toActionFrame B) (activeHiddenState Sigma_a β hβ hdet) :
        PosDefMatrix (Fin m ⊕ Fin (s + q))) :
        Matrix (Fin m ⊕ Fin (s + q)) (Fin m ⊕ Fin (s + q)) ℝ).submatrix
        (activeSplitEquiv m s q) (activeSplitEquiv m s q) =
      fromBlocks (activeCoordQa AF Sigma_a : Matrix (Fin m ⊕ Fin s) (Fin m ⊕ Fin s) ℝ) 0 0
        ((coordRho AF.toActionFrame B * β) • (1 : Matrix (Fin q) (Fin q) ℝ)) := by
  rw [coe_blockDiagSPD, activeCoordQa_def, activeCoordM_def]
  ext ((i | a) | b) ((j | a') | b') <;>
    simp [activeSplitEquiv_def, activeHiddenState_def, Matrix.one_apply, smul_eq_mul]
private lemma submatrix_actionResidual_eq (Sigma_a : PosDefMatrix (Fin s)) (β : ℝ) (hβ : 0 < β)
    (hdet : (Sigma_a : Matrix (Fin s) (Fin s) ℝ).det * β ^ q = 1) :
    (actionResidual AF.toActionFrame B (activeHiddenState Sigma_a β hβ hdet)).submatrix
        (activeSplitEquiv m s q) (activeSplitEquiv m s q) =
      fromBlocks (activeResidualCore AF Sigma_a) 0 0
        (activeScalarResidual AF β • (1 : Matrix (Fin q) (Fin q) ℝ)) := by
  let F := AF.toActionFrame; let S := activeHiddenState Sigma_a β hβ hdet
  let Q := blockDiagSPD (coordM F B) (coordRho F B) (coordRho_pos F B) S
  let R₀ := coordR₀ F B; let e := activeSplitEquiv m s q; let Qa := activeCoordQa AF Sigma_a
  let c : ℝ := coordRho F B * β; have hc : 0 < c := mul_pos (coordRho_pos F B) hβ
  have hQinv : Q.invSqrt.val.submatrix e e =
      fromBlocks (Qa.invSqrt : Matrix (Fin m ⊕ Fin s) (Fin m ⊕ Fin s) ℝ) 0 0
        ((c ^ (-(1 / 2 : ℝ))) • (1 : Matrix (Fin q) (Fin q) ℝ)) := by
    rw [PosDefMatrix.coe_invSqrt, rpow_submatrix_equiv e Q.prop,
      submatrix_blockDiagSPD_activeHiddenState AF Sigma_a β hβ hdet,
      rpow_fromBlocks_diag Qa.prop (Matrix.PosDef.one.smul hc), rpow_pos_smul_one hc,
      ← PosDefMatrix.coe_invSqrt]
  have hmul : (Q.invSqrt.val * R₀.val * Q.invSqrt.val).submatrix e e =
      fromBlocks (Qa.invSqrt.val * (activeCoordR₀a AF).val * Qa.invSqrt.val) 0 0
        (c⁻¹ • (1 : Matrix (Fin q) (Fin q) ℝ)) := by
    rw [submatrix_equiv_mul, submatrix_equiv_mul, hQinv, submatrix_coordR₀_eq AF,
      fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
      smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1; rw [← Real.rpow_add hc, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num,
      Real.rpow_neg_one]
  rw [actionResidual_def]
  change (cfc Real.log (Q.invSqrt.val * R₀.val * Q.invSqrt.val)).submatrix e e = _
  rw [cfc_log_submatrix_equiv e (posDef_conj_invSqrt Q R₀), hmul,
    cfc_log_fromBlocks_diag (posDef_conj_invSqrt Qa (activeCoordR₀a AF))
      (Matrix.PosDef.one.smul (inv_pos.mpr hc)),
    cfc_log_pos_smul_one (inv_pos.mpr hc), Real.log_inv]; rfl

/-- **Active residual splitting:**
For $\Sigma = \Sigma_a \oplus \beta I_q$ ($\det \Sigma_a\, \beta^q = 1$), $W_B(\Sigma)$ splits
into $W_a \oplus w_c I_q$, $\|W_B(\Sigma)\|_F^2 = \|W_a\|_F^2 + q w_c^2$, and
$\mathrm{tr}\, W_a + q w_c = 0$. -/
theorem active_residual_splitting (Sigma_a : PosDefMatrix (Fin s)) (β : ℝ) (hβ : 0 < β)
    (hdet : (Sigma_a : Matrix (Fin s) (Fin s) ℝ).det * β ^ q = 1) :
    let W := actionWhitenedResidual AF.toActionFrame B (activeHiddenState Sigma_a β hβ hdet)
    let Wa := activeWhitenedWa AF Sigma_a β; let wc := activeWhitenedWc AF Sigma_a β
    W.submatrix finSumFinEquiv finSumFinEquiv =
        fromBlocks Wa 0 0 (wc • (1 : Matrix (Fin q) (Fin q) ℝ)) ∧
      frobNorm W ^ 2 = frobNorm Wa ^ 2 + (q : ℝ) * wc ^ 2 ∧
      Wa.trace + (q : ℝ) * wc = 0 := by
  intro W Wa wc
  let R := actionResidual AF.toActionFrame B (activeHiddenState Sigma_a β hβ hdet)
  let Ra := activeResidualCore AF Sigma_a
  have hR22 : R.toBlocks₂₂.submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks Ra.toBlocks₂₂ 0 0
        (activeScalarResidual AF β • (1 : Matrix (Fin q) (Fin q) ℝ)) := by
    have hR := submatrix_actionResidual_eq AF Sigma_a β hβ hdet
    ext (a | b) (a' | b')
    · exact congrFun (congrFun hR (Sum.inl (Sum.inr a))) (Sum.inl (Sum.inr a'))
    · exact congrFun (congrFun hR (Sum.inl (Sum.inr a))) (Sum.inr b')
    · exact congrFun (congrFun hR (Sum.inr b)) (Sum.inl (Sum.inr a'))
    · exact congrFun (congrFun hR (Sum.inr b)) (Sum.inr b')
  have htr : R.toBlocks₂₂.trace = Ra.toBlocks₂₂.trace + (q : ℝ) * activeScalarResidual AF β := by
    rw [← trace_submatrix_equiv finSumFinEquiv R.toBlocks₂₂, hR22, Matrix.trace,
      Fintype.sum_sum_type]; simp [Matrix.trace]
  have hsub : W.submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks Wa 0 0 (wc • (1 : Matrix (Fin q) (Fin q) ℝ)) := by
    dsimp only [W, Wa, wc]
    rw [actionWhitenedResidual_eq_traceFree, activeWhitenedWa_def, activeWhitenedWc_def,
      activeCommonMean_def]
    change R.toBlocks₂₂.submatrix finSumFinEquiv finSumFinEquiv -
        (R.toBlocks₂₂.trace / ((s + q : ℕ) : ℝ)) •
          ((1 : Matrix (Fin (s + q)) (Fin (s + q)) ℝ).submatrix finSumFinEquiv finSumFinEquiv) = _
    rw [hR22, htr]; dsimp only [Ra]
    ext (a | b) (a' | b') <;> simp [Matrix.one_apply]; split_ifs <;> simp
  have hnorm : frobNorm W ^ 2 = frobNorm Wa ^ 2 + (q : ℝ) * wc ^ 2 := by
    rw [← frobNorm_submatrix_equiv finSumFinEquiv W, hsub, frobNorm_sq_fromBlocks_diag,
      frobNorm_smul_one_sq]
  exact ⟨hsub, hnorm, activeWhitened_trace_balance AF Sigma_a β⟩

/-- Initial curvature-comparison constant $L_0 = \psi(D_0 / \sqrt{2})$ at $\Sigma_0 = I_{s+q}$. -/
def activeSolverL₀ : ℝ := actionSolverL₀ AF.toActionFrame B 1
/-- Definitional equality for `activeSolverL₀`. -/
theorem activeSolverL₀_def : activeSolverL₀ AF = actionSolverL₀ AF.toActionFrame B 1 := by rfl
/-- Positivity $0 < L_0$ for `activeSolverL₀`. -/
theorem activeSolverL₀_pos : 0 < activeSolverL₀ AF := actionSolverL₀_pos AF.toActionFrame B 1

/-- Coupled active-solver hidden pair $(\Sigma_{a,k}, \beta_k)$ initialized at $(I_s, 1)$. -/
def activeSolverPairSeq : ℕ → PosDefMatrix (Fin s) × ℝ
  | 0 => (1, 1)
  | k + 1 =>
    let p := activeSolverPairSeq k; let L₀ := activeSolverL₀ AF
    let Wa := activeWhitenedWa AF p.1 p.2
    (⟨p.1.sqrt * exp (L₀⁻¹ • Wa) * p.1.sqrt, by
      have hH := isHermitian_smul_real (isHermitian_activeWhitenedWa AF p.1 p.2) L₀⁻¹
      simpa only [← conjTranspose_eq_transpose_of_trivial, p.1.sqrt.prop.1.eq] using
        hH.posDef_exp.conjTranspose_mul_mul_same
          (mulVec_injective_of_isUnit p.1.sqrt.prop.isUnit)⟩,
      p.2 * Real.exp (L₀⁻¹ * activeWhitenedWc AF p.1 p.2))
/-- Definitional equality for `activeSolverPairSeq`. -/
theorem activeSolverPairSeq_def :
    activeSolverPairSeq AF = fun k ↦ match k with
      | 0 => (1, 1)
      | k + 1 =>
        let p := activeSolverPairSeq AF k; let L₀ := activeSolverL₀ AF
        let Wa := activeWhitenedWa AF p.1 p.2
        (⟨p.1.sqrt * exp (L₀⁻¹ • Wa) * p.1.sqrt, by
          have hH : (L₀⁻¹ • Wa).IsHermitian := by
            rw [IsHermitian, conjTranspose_smul, star_trivial,
              (isHermitian_activeWhitenedWa AF p.1 p.2).eq]
          simpa only [← conjTranspose_eq_transpose_of_trivial, p.1.sqrt.prop.1.eq] using
            hH.posDef_exp.conjTranspose_mul_mul_same
              (mulVec_injective_of_isUnit p.1.sqrt.prop.isUnit)⟩,
          p.2 * Real.exp (L₀⁻¹ * activeWhitenedWc AF p.1 p.2)) := by
  funext k; cases k <;> rfl
/-- Active-block iterate $\Sigma_{a,k} \in \mathrm{SPD}^s$. -/
def activeSigmaASeq (k : ℕ) : PosDefMatrix (Fin s) := (activeSolverPairSeq AF k).1
/-- Definitional equality for `activeSigmaASeq`. -/
theorem activeSigmaASeq_def (k : ℕ) :
    activeSigmaASeq AF k = (activeSolverPairSeq AF k).1 := by rfl
/-- Inactive scalar iterate $\beta_k > 0$. -/
def activeBetaSeq (k : ℕ) : ℝ := (activeSolverPairSeq AF k).2
/-- Definitional equality for `activeBetaSeq`. -/
theorem activeBetaSeq_def (k : ℕ) : activeBetaSeq AF k = (activeSolverPairSeq AF k).2 := by rfl
/-- Base step $\Sigma_{a,0} = I_s$. -/
@[simp] theorem activeSigmaASeq_zero : activeSigmaASeq AF 0 = 1 := by rfl
/-- Base step $\beta_0 = 1$. -/
@[simp] theorem activeBetaSeq_zero : activeBetaSeq AF 0 = 1 := by rfl
/-- Positivity $0 < \beta_k$ and unit-determinant invariant $\det(\Sigma_{a,k})\,\beta_k^q = 1$. -/
theorem activeSolverPairSeq_invariants (k : ℕ) :
    0 < activeBetaSeq AF k ∧
      (activeSigmaASeq AF k : Matrix (Fin s) (Fin s) ℝ).det * activeBetaSeq AF k ^ q = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨hβ, hdet⟩
    let p := activeSolverPairSeq AF k; let L₀ := activeSolverL₀ AF
    let Wa := activeWhitenedWa AF p.1 p.2; let wc := activeWhitenedWc AF p.1 p.2
    have hsqrt_det : (p.1.sqrt : Matrix (Fin s) (Fin s) ℝ).det ^ 2 =
        (p.1 : Matrix (Fin s) (Fin s) ℝ).det := by rw [sq, ← Matrix.det_mul, p.1.sqrt_mul_sqrt]
    have hdet_Sa : ((activeSigmaASeq AF (k + 1) : PosDefMatrix (Fin s)) :
        Matrix (Fin s) (Fin s) ℝ).det =
        (p.1 : Matrix (Fin s) (Fin s) ℝ).det * Real.exp (L₀⁻¹ * Wa.trace) := by
      change ((p.1.sqrt : Matrix (Fin s) (Fin s) ℝ) * exp (L₀⁻¹ • Wa) * p.1.sqrt).det = _
      rw [Matrix.det_mul, Matrix.det_mul,
        det_exp_of_isHermitian (isHermitian_smul_real (isHermitian_activeWhitenedWa AF p.1 p.2) _),
        Matrix.trace_smul, smul_eq_mul, ← hsqrt_det]; ring
    have hdet_β : activeBetaSeq AF (k + 1) ^ q = p.2 ^ q * Real.exp (L₀⁻¹ * ((q : ℝ) * wc)) := by
      change (p.2 * Real.exp (L₀⁻¹ * wc)) ^ q = _; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    refine ⟨mul_pos hβ (Real.exp_pos _), ?_⟩
    rw [hdet_Sa, hdet_β, mul_mul_mul_comm,
      show (p.1 : Matrix (Fin s) (Fin s) ℝ).det * p.2 ^ q = 1 from hdet, one_mul,
      ← Real.exp_add, ← mul_add, activeWhitened_trace_balance AF p.1 p.2, mul_zero, Real.exp_zero]
/-- Positivity $0 < \beta_k$ for all $k \in \mathbb{N}$. -/
theorem activeBetaSeq_pos (k : ℕ) : 0 < activeBetaSeq AF k :=
  (activeSolverPairSeq_invariants AF k).1
/-- Determinant invariant $\det(\Sigma_{a,k})\, \beta_k^q = 1$ for all $k \in \mathbb{N}$. -/
theorem activeSigmaASeq_det_mul_beta_pow (k : ℕ) :
    (activeSigmaASeq AF k : Matrix (Fin s) (Fin s) ℝ).det * activeBetaSeq AF k ^ q = 1 :=
  (activeSolverPairSeq_invariants AF k).2
/-- Successor formula for `activeSigmaASeq`. -/
theorem activeSigmaASeq_succ (k : ℕ) :
    (activeSigmaASeq AF (k + 1) : Matrix (Fin s) (Fin s) ℝ) =
      ((activeSigmaASeq AF k).sqrt : Matrix (Fin s) (Fin s) ℝ) *
        exp ((activeSolverL₀ AF)⁻¹ • activeWhitenedWa AF (activeSigmaASeq AF k)
          (activeBetaSeq AF k)) *
        ((activeSigmaASeq AF k).sqrt : Matrix (Fin s) (Fin s) ℝ) := by rfl
/-- Successor formula for `activeBetaSeq`. -/
theorem activeBetaSeq_succ (k : ℕ) :
    activeBetaSeq AF (k + 1) = activeBetaSeq AF k *
      Real.exp ((activeSolverL₀ AF)⁻¹ * activeWhitenedWc AF (activeSigmaASeq AF k)
        (activeBetaSeq AF k)) := by rfl

private lemma actionSolverSeq_eq_activeHiddenState (k : ℕ) :
    actionSolverSeq AF.toActionFrame B 1 k =
      activeHiddenState (activeSigmaASeq AF k) (activeBetaSeq AF k)
        (activeBetaSeq_pos AF k) (activeSigmaASeq_det_mul_beta_pow AF k) := by
  induction k with
  | zero => simp only [actionSolverSeq_zero, activeSigmaASeq_zero, activeBetaSeq_zero,
      activeHiddenState_one]
  | succ k ih =>
    let F := AF.toActionFrame; let Sk := actionSolverSeq F B 1 k
    let Sa := activeSigmaASeq AF k; let β := activeBetaSeq AF k; let L₀ := activeSolverL₀ AF
    have hβ := activeBetaSeq_pos AF k; have hdet := activeSigmaASeq_det_mul_beta_pow AF k
    let W := actionWhitenedResidual F B Sk
    let Wa := activeWhitenedWa AF Sa β; let wc := activeWhitenedWc AF Sa β
    have hW_sub : W.submatrix finSumFinEquiv finSumFinEquiv =
        fromBlocks Wa 0 0 (wc • (1 : Matrix (Fin q) (Fin q) ℝ)) := by
      dsimp only [W, Sk]; rw [ih]; exact (active_residual_splitting AF Sa β hβ hdet).1
    have hSk_sqrt_sub : (Sk.toPosDef.sqrt : Matrix (Fin (s + q)) (Fin (s + q)) ℝ).submatrix
        finSumFinEquiv finSumFinEquiv =
        fromBlocks (Sa.sqrt : Matrix (Fin s) (Fin s) ℝ) 0 0
          ((β ^ (1 / 2 : ℝ)) • (1 : Matrix (Fin q) (Fin q) ℝ)) := by
      have hSk_sub : (Sk.toPosDef : Matrix (Fin (s + q)) (Fin (s + q)) ℝ).submatrix
          finSumFinEquiv finSumFinEquiv =
          fromBlocks (Sa : Matrix (Fin s) (Fin s) ℝ) 0 0 (β • (1 : Matrix (Fin q) (Fin q) ℝ)) := by
        dsimp only [Sk, Sa, β]; rw [ih]; exact submatrix_activeHiddenState _ _ hβ hdet
      rw [PosDefMatrix.coe_sqrt, rpow_submatrix_equiv finSumFinEquiv Sk.toPosDef.prop, hSk_sub,
        rpow_fromBlocks_diag (A := (Sa : Matrix (Fin s) (Fin s) ℝ)) Sa.prop
          (Matrix.PosDef.one.smul hβ), rpow_pos_smul_one hβ, ← PosDefMatrix.coe_sqrt]
    have hexp_sub : (exp (L₀⁻¹ • W)).submatrix finSumFinEquiv finSumFinEquiv =
        fromBlocks (exp (L₀⁻¹ • Wa)) 0 0
          (Real.exp (L₀⁻¹ * wc) • (1 : Matrix (Fin q) (Fin q) ℝ)) := by
      rw [exp_submatrix_equiv finSumFinEquiv, show (L₀⁻¹ • W).submatrix finSumFinEquiv
          finSumFinEquiv = L₀⁻¹ • W.submatrix finSumFinEquiv finSumFinEquiv from rfl, hW_sub,
        show L₀⁻¹ • fromBlocks Wa 0 0 (wc • (1 : Matrix (Fin q) (Fin q) ℝ)) =
          fromBlocks (L₀⁻¹ • Wa) 0 0 ((L₀⁻¹ * wc) • (1 : Matrix (Fin q) (Fin q) ℝ)) by
            ext (a | b) (a' | b') <;> simp [smul_eq_mul, mul_assoc],
        Matrix.exp_fromBlocks_diagonal, NormedSpace.exp_real_smul_one]
    apply DetOneSPD.ext; ext : 1; refine (submatrixAlgEquiv finSumFinEquiv).injective ?_
    change ((actionSolverSeq F B 1 (k + 1) : DetOneSPD (s + q)) :
        Matrix (Fin (s + q)) (Fin (s + q)) ℝ).submatrix finSumFinEquiv finSumFinEquiv =
      ((activeHiddenState (activeSigmaASeq AF (k + 1)) (activeBetaSeq AF (k + 1))
        (activeBetaSeq_pos AF (k + 1)) (activeSigmaASeq_det_mul_beta_pow AF (k + 1)) :
          DetOneSPD (s + q)) : Matrix (Fin (s + q)) (Fin (s + q)) ℝ).submatrix
        finSumFinEquiv finSumFinEquiv
    rw [submatrix_activeHiddenState, actionSolverSeq_succ, coe_detOneGeodesicStep]
    change (Sk.toPosDef.sqrt.val * exp ((actionSolverL₀ F B 1)⁻¹ • W) *
        Sk.toPosDef.sqrt.val).submatrix finSumFinEquiv finSumFinEquiv = _
    rw [submatrix_equiv_mul, submatrix_equiv_mul, hSk_sqrt_sub, ← activeSolverL₀_def AF,
      hexp_sub, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
      smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [activeSigmaASeq_succ, activeBetaSeq_succ]; congr 2
    rw [mul_left_comm, ← Real.rpow_add hβ, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
      Real.rpow_one, mul_comm]

/-- **Implicit controller-vector application (`f_solver_recovery_proofs.tex:378-380`).**
$(E H E^\top + c (I_d - E E^\top)) x = c x + E (H - c I_r) E^\top x$. -/
theorem active_implicit_matvec (H : Matrix (Fin (m + s)) (Fin (m + s)) ℝ) (c : ℝ)
    (x : Fin d → ℝ) :
    (AF.E * H * AF.Eᵀ + c • (1 - AF.E * AF.Eᵀ)) *ᵥ x =
      c • x + AF.E *ᵥ ((H - c • (1 : Matrix (Fin (m + s)) (Fin (m + s)) ℝ)) *ᵥ
        (AF.Eᵀ *ᵥ x)) := by
  have hmat : AF.E * H * AF.Eᵀ + c • (1 - AF.E * AF.Eᵀ) =
      c • 1 + AF.E * (H - c • (1 : Matrix (Fin (m + s)) (Fin (m + s)) ℝ)) * AF.Eᵀ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      smul_sub]; abel
  rw [hmat, add_mulVec, smul_mulVec, one_mulVec, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]

end ActiveCoordinates

/-- When $s = 0$, the active solver has no variable ($\Sigma_a = I_0$, $\beta_k = 1$) and the
canonical controller has the closed form $s_A(B) = E M E^\top + \rho (I_d - E E^\top)$. -/
theorem canonicalController_eq_of_active_s_zero {d m q : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    {B : ActionBase A} (AF0 : ActiveAdaptedFrame (s := 0) (q := q) A B) :
    let F := AF0.toActionFrame
    let M : Matrix (Fin (m + 0)) (Fin (m + 0)) ℝ :=
      (coordM F B : Matrix (Fin m) (Fin m) ℝ).submatrix
        (finCongr (Nat.add_zero m)) (finCongr (Nat.add_zero m))
    ((canonicalController F.mulVec_injective F.dim_lt B : PosDefMatrix (Fin d)) :
        Matrix (Fin d) (Fin d) ℝ) =
      AF0.E * M * AF0.Eᵀ + coordRho F B • (1 - AF0.E * AF0.Eᵀ) := by
  intro F M
  have hN0 : coordN F B = 0 := by
    rw [coordN_def, AF0.toActionFrame_def.2.1, AF0.toActionFrame_def.2.2]
    ext k j; obtain ⟨p, rfl⟩ := finSumFinEquiv.surjective k; rcases p with a | b
    · exact Fin.elim0 a
    · have hZB : AF0.Zᵀ * (B : Matrix (Fin d) (Fin m) ℝ) * AF0.C⁻¹ = 0 := by
        rw [AF0.Z_mul_B, Matrix.zero_mul]
      simpa only [Matrix.mul_apply, transpose_apply, AF0.V_apply_inr, Matrix.zero_apply] using
        congrFun (congrFun hZB b) j
  have hT0 : coordT F B = 0 := by rw [coordT_def, hN0, Matrix.zero_mul]
  have hL1 : coordL F B = 1 := by rw [coordL_def, hT0, Matrix.blockLowerShear_zero]
  have hR1 : coordR₀ F B = 1 := by
    ext : 1; rw [coe_coordR₀, hT0, neg_zero, Matrix.blockLowerShear_zero, transpose_one,
      Matrix.mul_one, PosDefMatrix.coe_one]
  have hW0 : actionWhitenedResidual F B 1 = 0 := by
    let Q := blockDiagSPD (coordM F B) (coordRho F B) (coordRho_pos F B) (1 : DetOneSPD (0 + q))
    have hQ_eq : Q.invSqrt.val * (coordR₀ F B).val * Q.invSqrt.val =
        fromBlocks ((coordM F B : Matrix (Fin m) (Fin m) ℝ)⁻¹) 0 0
          ((coordRho F B)⁻¹ • (1 : Matrix (Fin (0 + q)) (Fin (0 + q)) ℝ)) := by
      rw [hR1, PosDefMatrix.coe_one, Matrix.mul_one, PosDefMatrix.coe_invSqrt, coe_blockDiagSPD,
        DetOneSPD.coe_one, PosDefMatrix.coe_one,
        rpow_fromBlocks_diag (coordM F B).prop (Matrix.PosDef.one.smul (coordRho_pos F B)),
        rpow_pos_smul_one (coordRho_pos F B), fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
        smul_mul_assoc, mul_smul_comm, smul_smul]; congr 1
      · rw [← PosDefMatrix.coe_invSqrt]; exact invSqrt_mul_invSqrt_eq_inv (coordM F B)
      · rw [← Real.rpow_add (coordRho_pos F B), show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num,
          Real.rpow_neg_one]
    have hlog : (actionResidual F B 1).toBlocks₂₂ =
        (-Real.log (coordRho F B)) • (1 : Matrix (Fin (0 + q)) (Fin (0 + q)) ℝ) := by
      rw [actionResidual_def]
      change (cfc Real.log (Q.invSqrt.val * (coordR₀ F B).val * Q.invSqrt.val)).toBlocks₂₂ = _
      rw [hQ_eq, cfc_log_fromBlocks_diag (coordM F B).prop.inv
        (Matrix.PosDef.one.smul (inv_pos.mpr (coordRho_pos F B))),
        toBlocks_fromBlocks₂₂, cfc_log_pos_smul_one (inv_pos.mpr (coordRho_pos F B)),
        Real.log_inv]
    rw [actionWhitenedResidual_eq_traceFree, hlog, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul,
      mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr AF0.hn_pos.ne'), sub_self]
  rw [canonicalController_eq_actionBundleMap F B,
    ((actionWhitenedResidual_eq_zero_iff F B 1).mp hW0).symm, coe_actionBundleMap, hL1,
    transpose_one, Matrix.one_mul, Matrix.mul_one, coe_blockDiagSPD, DetOneSPD.coe_one,
    PosDefMatrix.coe_one]
  have hQ_conj : F.Q * fromBlocks (coordM F B : Matrix (Fin m) (Fin m) ℝ) 0 0
      (coordRho F B • (1 : Matrix (Fin (0 + q)) (Fin (0 + q)) ℝ)) * F.Qᵀ =
      AF0.U * (coordM F B : Matrix (Fin m) (Fin m) ℝ) * AF0.Uᵀ +
        coordRho F B • (AF0.Z * AF0.Zᵀ) := by
    let e₁ : Fin q ≃ Fin (0 + q) := (finCongr (Nat.zero_add q)).symm
    have heV (i : Fin d) (l : Fin q) : AF0.V i (e₁ l) = AF0.Z i l := by
      rw [show e₁ l = Fin.natAdd 0 l from Fin.ext (by simp [e₁]), AF0.V_apply_natAdd]
    have hV_sum (i₁ i₂ : Fin d) :
        ∑ k : Fin (0 + q), AF0.V i₁ k * AF0.V i₂ k = ∑ j, AF0.Z i₁ j * AF0.Z i₂ j := by
      rw [← e₁.sum_comp (fun k ↦ AF0.V i₁ k * AF0.V i₂ k)]; simp only [heV]
    ext i₁ i₂
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, transpose_apply,
      Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
      Finset.sum_mul, F.Q_apply_inl, F.Q_apply_inr, smul_eq_mul, Matrix.one_apply]
    congr 1; rw [← hV_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    change ∑ i, AF0.V i₁ i * (coordRho F B * if i = x then 1 else 0) * AF0.V i₂ x = _
    simp; ring
  have hE_eq : AF0.E * M * AF0.Eᵀ =
      AF0.U * (coordM F B : Matrix (Fin m) (Fin m) ℝ) * AF0.Uᵀ := by
    let e₀ : Fin m ≃ Fin (m + 0) := (finCongr (Nat.add_zero m)).symm
    have heE (i : Fin d) (j : Fin m) : AF0.E i (e₀ j) = AF0.U i j := by
      rw [show e₀ j = Fin.castAdd 0 j from Fin.ext (by simp [e₀]), AF0.E_apply_castAdd]
    have heM (j₁ j₂ : Fin m) :
        M (e₀ j₁) (e₀ j₂) = (coordM F B : Matrix (Fin m) (Fin m) ℝ) j₁ j₂ := by simp [M, e₀]
    ext i₁ i₂; simp only [Matrix.mul_apply, transpose_apply]
    rw [← e₀.sum_comp (fun x ↦ (∑ y, AF0.E i₁ y * M y x) * AF0.E i₂ x)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [heE, ← e₀.sum_comp (fun y ↦ AF0.E i₁ y * M y (e₀ j))]; simp only [heE, heM]
  change F.Q * fromBlocks (coordM F B : Matrix (Fin m) (Fin m) ℝ) 0 0
      (coordRho F B • (1 : Matrix (Fin (0 + q)) (Fin (0 + q)) ℝ)) * F.Qᵀ = _
  rw [hQ_conj, hE_eq, eq_sub_of_add_eq' AF0.proj_sum_EZ]

/-- **Active canonical solver.** Starting from $\Sigma_{a,0} = I_s$ and $\beta_0 = 1$:
1. `(activeSigmaASeq AF k, activeBetaSeq AF k)` realizes `actionSolverSeq AF.toActionFrame B 1 k`,
   preserving $\det(\Sigma_{a,k}) \beta_k^q = 1$, $P_k A = B$, $P_k \succ 0$, $\det P_k = 1$;
2. Stopping certificate: $\|W_{a,k}\|_F^2 + q w_{c,k}^2 \le \varepsilon^2 \implies
   d_{\mathrm{AI}}(P_k, s_A(B)) \le \varepsilon$;
3. Implicit matvec $(E H E^\top + c(I_d - E E^\top)) x = c x + E (H - c I_r) E^\top x$ with
   arithmetic cost $4 d r + 2 r^2 + r + 2 d \le 6(dr + r^2)$ when $1 \le r$;
4. For $D_0 > 0$, $\varepsilon > 0$,
   $K = \lceil (2/\chi_0)\max(0,\log(\sqrt{L_0} D_0/\varepsilon)) \rceil$ achieves tolerance
   $\varepsilon$ in arithmetic cost at most
   $2(d m^2 + r^3 (1 + \chi_0^{-1} \max(0, \log(\sqrt{L_0} D_0 / \varepsilon))))$, $r \le 2m$. -/
theorem active_core_solver {d m s q : ℕ} {A : Matrix (Fin d) (Fin m) ℝ} {B : ActionBase A}
    (AF : ActiveAdaptedFrame (s := s) (q := q) A B) :
    let F := AF.toActionFrame; let S_full := actionSolverSeq F B 1
    let P_full := actionSolverPSeq F B 1; let D₀ := actionSolverD₀ F B 1
    let L₀ := actionSolverL₀ F B 1; let χ₀ := actionSolverChi₀ F B 1; let r : ℕ := m + s
    (∀ k : ℕ,
      S_full k = activeHiddenState (activeSigmaASeq AF k) (activeBetaSeq AF k)
        (activeBetaSeq_pos AF k) (activeSigmaASeq_det_mul_beta_pow AF k) ∧
      (activeSigmaASeq AF k : Matrix (Fin s) (Fin s) ℝ).det * activeBetaSeq AF k ^ q = 1 ∧
      P_full k ∈ ActionFiber A (B : Matrix (Fin d) (Fin m) ℝ) ∧
      ((P_full k : PosDefMatrix (Fin d)) : Matrix (Fin d) (Fin d) ℝ).PosDef ∧
      ((P_full k : PosDefMatrix (Fin d)) : Matrix (Fin d) (Fin d) ℝ).det = 1) ∧
    (∀ k : ℕ, ∀ ε : ℝ, 0 ≤ ε →
      frobNorm (activeWhitenedWa AF (activeSigmaASeq AF k) (activeBetaSeq AF k)) ^ 2 +
        (q : ℝ) * activeWhitenedWc AF (activeSigmaASeq AF k) (activeBetaSeq AF k) ^ 2 ≤ ε ^ 2 →
      dist (P_full k) (canonicalController F.mulVec_injective F.dim_lt B) ≤ ε) ∧
    (∀ (H : Matrix (Fin r) (Fin r) ℝ) (c : ℝ) (x : Fin d → ℝ),
      (AF.E * H * AF.Eᵀ + c • (1 - AF.E * AF.Eᵀ)) *ᵥ x =
        c • x + AF.E *ᵥ ((H - c • (1 : Matrix (Fin r) (Fin r) ℝ)) *ᵥ (AF.Eᵀ *ᵥ x))) ∧
    (1 ≤ r → 4 * d * r + 2 * r ^ 2 + r + 2 * d ≤ 6 * (d * r + r ^ 2)) ∧ r ≤ 2 * m ∧
    (0 < D₀ → ∀ ε > 0,
      let K : ℕ := Nat.ceil ((2 / χ₀) * max 0 (Real.log (Real.sqrt L₀ * D₀ / ε)))
      frobNorm (activeWhitenedWa AF (activeSigmaASeq AF K) (activeBetaSeq AF K)) ^ 2 +
        (q : ℝ) * activeWhitenedWc AF (activeSigmaASeq AF K) (activeBetaSeq AF K) ^ 2 ≤ ε ^ 2 ∧
      dist (P_full K) (canonicalController F.mulVec_injective F.dim_lt B) ≤ ε ∧
      (d : ℝ) * (m : ℝ) ^ 2 + (r : ℝ) ^ 3 * (1 + (K : ℝ)) ≤
        2 * ((d : ℝ) * (m : ℝ) ^ 2 +
          (r : ℝ) ^ 3 * (1 + (1 / χ₀) * max 0 (Real.log (Real.sqrt L₀ * D₀ / ε))))) := by
  intro F S_full P_full D₀ L₀ χ₀ r
  rcases certified_action_solver F B 1 with ⟨hfeas, _, _, _, _, _, _, hpost, hcomp⟩
  have h1 (k : ℕ) := And.intro (actionSolverSeq_eq_activeHiddenState AF k) <|
    And.intro (activeSigmaASeq_det_mul_beta_pow AF k) <|
      And.intro (hfeas k).1 <| And.intro (P_full k).toPosDef.prop (hfeas k).2.2
  have hW_norm_sq (k : ℕ) : frobNorm (actionWhitenedResidual F B (S_full k)) ^ 2 =
      frobNorm (activeWhitenedWa AF (activeSigmaASeq AF k) (activeBetaSeq AF k)) ^ 2 +
        (q : ℝ) * activeWhitenedWc AF (activeSigmaASeq AF k) (activeBetaSeq AF k) ^ 2 := by
    change frobNorm (actionWhitenedResidual F B (actionSolverSeq F B 1 k)) ^ 2 = _
    rw [actionSolverSeq_eq_activeHiddenState AF k]
    exact (active_residual_splitting AF _ _ (activeBetaSeq_pos AF k)
      (activeSigmaASeq_det_mul_beta_pow AF k)).2.1
  have h2 (k : ℕ) (ε : ℝ) (hε : 0 ≤ ε)
      (hle : frobNorm (activeWhitenedWa AF (activeSigmaASeq AF k) (activeBetaSeq AF k)) ^ 2 +
        (q : ℝ) * activeWhitenedWc AF (activeSigmaASeq AF k) (activeBetaSeq AF k) ^ 2 ≤ ε ^ 2) :
      dist (P_full k) (canonicalController F.mulVec_injective F.dim_lt B) ≤ ε := by
    rw [← hW_norm_sq k] at hle
    exact (hpost k).1.trans ((sq_le_sq₀ (PosDefMatrix.frobNorm_nonneg _) hε).mp hle)
  refine ⟨h1, h2, active_implicit_matvec AF, fun hr1 ↦ by have := AF.hs_add; nlinarith,
    AF.active_dim_le, ?_⟩
  intro hD₀ ε hε K
  have hχ₀ : 0 < χ₀ := actionSolverChi₀_pos hD₀
  let target : ℝ := (2 / χ₀) * max 0 (Real.log (Real.sqrt L₀ * D₀ / ε))
  have hW_sq : frobNorm (activeWhitenedWa AF (activeSigmaASeq AF K) (activeBetaSeq AF K)) ^ 2 +
      (q : ℝ) * activeWhitenedWc AF (activeSigmaASeq AF K) (activeBetaSeq AF K) ^ 2 ≤ ε ^ 2 := by
    rw [← hW_norm_sq K]; exact pow_le_pow_left₀ (PosDefMatrix.frobNorm_nonneg _)
      ((hcomp hD₀).2.2 K ε hε (Nat.le_ceil target)) 2
  have hK_lt : (K : ℝ) < target + 1 := Nat.ceil_lt_add_one (by positivity)
  have hK_bd : 1 + (K : ℝ) ≤ 2 * (1 + (1 / χ₀) * max 0 (Real.log (Real.sqrt L₀ * D₀ / ε))) := by
    have : target = 2 * ((1 / χ₀) * max 0 (Real.log (Real.sqrt L₀ * D₀ / ε))) := by
      dsimp only [target]; ring
    linarith
  have h1_le := mul_le_mul_of_nonneg_left hK_bd (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ 3)
  exact ⟨hW_sq, h2 K ε hε.le hW_sq,
    by linarith [show (0 : ℝ) ≤ (d : ℝ) * (m : ℝ) ^ 2 by positivity]⟩

end ActiveCoreSolver

/-! ### Part 2: Conditional Inexact Solver (, Appendix F.3) -/

section InexactActionSolver

/-- Inexact smoothness majorant $\widehat{L}_0 = \psi(\widehat{D}_0 / \sqrt{2})$. -/
def inexactLhat₀ (Dhat₀ : ℝ) : ℝ := psiMajorant (Dhat₀ / Real.sqrt 2)
/-- Definitional equality for `inexactLhat₀`. -/
theorem inexactLhat₀_def (Dhat₀ : ℝ) :
    inexactLhat₀ Dhat₀ = psiMajorant (Dhat₀ / Real.sqrt 2) := by rfl
/-- Lower bound $1 \le \widehat{L}_0$. -/
theorem one_le_inexactLhat₀ (Dhat₀ : ℝ) : 1 ≤ inexactLhat₀ Dhat₀ := one_le_psiMajorant _
/-- Positivity $0 < \widehat{L}_0$. -/
theorem inexactLhat₀_pos (Dhat₀ : ℝ) : 0 < inexactLhat₀ Dhat₀ :=
  zero_lt_one.trans_le (one_le_inexactLhat₀ Dhat₀)

/-- Relative-error degradation factor $c_\delta = ((1 - \delta)/(1 + \delta))^2$. -/
def inexactCDelta (δ : ℝ) : ℝ := ((1 - δ) / (1 + δ)) ^ 2
/-- Definitional equality for `inexactCDelta`. -/
theorem inexactCDelta_def (δ : ℝ) : inexactCDelta δ = ((1 - δ) / (1 + δ)) ^ 2 := by rfl
/-- Bounds $0 < c_\delta \le 1$ when $0 \le \delta < 1$. -/
theorem inexactCDelta_bounds {δ : ℝ} (hδ_nn : 0 ≤ δ) (hδ_lt : δ < 1) :
    0 < inexactCDelta δ ∧ inexactCDelta δ ≤ 1 := by
  have h1m : 0 < 1 - δ := sub_pos.mpr hδ_lt; have h1p : 0 < 1 + δ := by linarith
  have hq : 0 < (1 - δ) / (1 + δ) := div_pos h1m h1p
  have hq_le : (1 - δ) / (1 + δ) ≤ 1 := (div_le_one h1p).mpr (by linarith)
  refine ⟨sq_pos_of_pos hq, ?_⟩
  rw [inexactCDelta_def]; nlinarith [hq, hq_le]

/-- Inexact linear contraction factor $\widehat{q}_\delta = 1 - c_\delta / \widehat{L}_0$. -/
def inexactQhat (Dhat₀ δ : ℝ) : ℝ := 1 - inexactCDelta δ / inexactLhat₀ Dhat₀
/-- Definitional equality for `inexactQhat`. -/
theorem inexactQhat_def (Dhat₀ δ : ℝ) :
    inexactQhat Dhat₀ δ = 1 - inexactCDelta δ / inexactLhat₀ Dhat₀ := by rfl
/-- Bounds $0 \le \widehat{q}_\delta < 1$ when $0 \le \delta < 1$. -/
theorem inexactQhat_bounds (Dhat₀ : ℝ) {δ : ℝ} (hδ_nn : 0 ≤ δ) (hδ_lt : δ < 1) :
    0 ≤ inexactQhat Dhat₀ δ ∧ inexactQhat Dhat₀ δ < 1 := by
  obtain ⟨hc_pos, hc_le⟩ := inexactCDelta_bounds hδ_nn hδ_lt
  have hL_pos := inexactLhat₀_pos Dhat₀; rw [inexactQhat_def]
  exact ⟨sub_nonneg.mpr ((div_le_one hL_pos).mpr (hc_le.trans (one_le_inexactLhat₀ Dhat₀))),
    sub_lt_self _ (div_pos hc_pos hL_pos)⟩

/-- Inexact step size $\eta = (1 - \delta) / (\widehat{L}_0 (1 + \delta)^2)$. -/
def inexactEta (Dhat₀ δ : ℝ) : ℝ := (1 - δ) / (inexactLhat₀ Dhat₀ * (1 + δ) ^ 2)
/-- Definitional equality for `inexactEta`. -/
theorem inexactEta_def (Dhat₀ δ : ℝ) :
    inexactEta Dhat₀ δ = (1 - δ) / (inexactLhat₀ Dhat₀ * (1 + δ) ^ 2) := by rfl
/-- Positivity $0 < \eta$ when $0 \le \delta < 1$. -/
theorem inexactEta_pos (Dhat₀ : ℝ) {δ : ℝ} (hδ_nn : 0 ≤ δ) (hδ_lt : δ < 1) :
    0 < inexactEta Dhat₀ δ :=
  div_pos (sub_pos.mpr hδ_lt) (mul_pos (inexactLhat₀_pos Dhat₀) (sq_pos_of_pos (by linarith)))

/-- Inexact geodesic solver sequence
$\Sigma_{k+1} = \Sigma_k^{1/2} \exp(\eta \widetilde{W}_k) \Sigma_k^{1/2}$. -/
def inexactActionSolverSeq {n : ℕ} (S₀ : DetOneSPD n) (Wtilde : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hW_herm : ∀ k, (Wtilde k).IsHermitian) (hW_tr : ∀ k, (Wtilde k).trace = 0)
    (η : ℝ) : ℕ → DetOneSPD n
  | 0 => S₀
  | k + 1 => detOneGeodesicStep (inexactActionSolverSeq S₀ Wtilde hW_herm hW_tr η k)
      (Wtilde k) (hW_herm k) (hW_tr k) η
/-- Definitional equality for `inexactActionSolverSeq`. -/
theorem inexactActionSolverSeq_def {n : ℕ} (S₀ : DetOneSPD n)
    (Wtilde : ℕ → Matrix (Fin n) (Fin n) ℝ) (hW_herm : ∀ k, (Wtilde k).IsHermitian)
    (hW_tr : ∀ k, (Wtilde k).trace = 0) (η : ℝ) :
    inexactActionSolverSeq S₀ Wtilde hW_herm hW_tr η = fun k ↦ match k with
      | 0 => S₀
      | k + 1 => detOneGeodesicStep (inexactActionSolverSeq S₀ Wtilde hW_herm hW_tr η k)
          (Wtilde k) (hW_herm k) (hW_tr k) η := by funext k; cases k <;> rfl
/-- Base step $S_0$ of `inexactActionSolverSeq`. -/
@[simp] theorem inexactActionSolverSeq_zero {n : ℕ} (S₀ : DetOneSPD n)
    (Wtilde : ℕ → Matrix (Fin n) (Fin n) ℝ) (hW_herm : ∀ k, (Wtilde k).IsHermitian)
    (hW_tr : ∀ k, (Wtilde k).trace = 0) (η : ℝ) :
    inexactActionSolverSeq S₀ Wtilde hW_herm hW_tr η 0 = S₀ := by rfl
/-- Successor step of `inexactActionSolverSeq`. -/
@[simp] theorem inexactActionSolverSeq_succ {n : ℕ} (S₀ : DetOneSPD n)
    (Wtilde : ℕ → Matrix (Fin n) (Fin n) ℝ) (hW_herm : ∀ k, (Wtilde k).IsHermitian)
    (hW_tr : ∀ k, (Wtilde k).trace = 0) (η : ℝ) (k : ℕ) :
    inexactActionSolverSeq S₀ Wtilde hW_herm hW_tr η (k + 1) =
      detOneGeodesicStep (inexactActionSolverSeq S₀ Wtilde hW_herm hW_tr η k)
        (Wtilde k) (hW_herm k) (hW_tr k) η := by rfl

private lemma inexact_descent_step {d m n : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    (F : ActionFrame (n := n) A) (B : ActionBase A) (S₀ Sk : DetOneSPD n) (Dhat₀ : ℝ)
    (hDhat : actionSolverD₀ F B S₀ ≤ Dhat₀) {δ : ℝ} (hδ_nn : 0 ≤ δ) (hδ_lt : δ < 1)
    (Wt Ek : Matrix (Fin n) (Fin n) ℝ) (hW_herm : Wt.IsHermitian) (hW_tr : Wt.trace = 0)
    (hsplit : Wt = actionWhitenedResidual F B Sk + Ek)
    (hE_rel : frobNorm Ek ≤ δ * frobNorm (actionWhitenedResidual F B Sk))
    (hsub : actionFiberObj F B Sk ≤ actionFiberObj F B S₀) :
    (∀ t ∈ Icc (0 : ℝ) (inexactEta Dhat₀ δ),
      actionFiberObj F B (detOneGeodesicStep Sk Wt hW_herm hW_tr t) ≤ actionFiberObj F B S₀) ∧
    actionFiberObj F B (detOneGeodesicStep Sk Wt hW_herm hW_tr (inexactEta Dhat₀ δ)) ≤
      actionFiberObj F B Sk - (inexactCDelta δ / (2 * inexactLhat₀ Dhat₀)) *
        frobNorm (actionWhitenedResidual F B Sk) ^ 2 := by
  let η := inexactEta Dhat₀ δ; let Lhat₀ := inexactLhat₀ Dhat₀; let c_δ := inexactCDelta δ
  let W := actionWhitenedResidual F B Sk; let g := frobNorm W; let M : ℝ := Lhat₀ * (1 + δ) ^ 2
  let φ : ℝ → ℝ := fun t ↦ actionFiberObj F B (detOneGeodesicStep Sk Wt hW_herm hW_tr t)
  have h1m : 0 < 1 - δ := sub_pos.mpr hδ_lt; have h1p : 0 < 1 + δ := by linarith
  have hLhat_pos : 0 < Lhat₀ := inexactLhat₀_pos Dhat₀
  have hM_pos : 0 < M := mul_pos hLhat_pos (sq_pos_of_pos h1p)
  have hη_pos : 0 < η := inexactEta_pos Dhat₀ hδ_nn hδ_lt
  have hDhat_nn : 0 ≤ Dhat₀ := (actionSolverD₀_nonneg F B S₀).trans hDhat
  have hWt_ub : frobNorm Wt ≤ (1 + δ) * g := by
    have htri : frobNorm Wt ≤ g + frobNorm Ek := hsplit ▸ frobNorm_add_le W Ek; linarith [hE_rel]
  have hφ_eq : φ = fun t ↦ blockFiberObj (coordM F B) (coordRho F B) (coordRho_pos F B)
      (coordR₀ F B) (detOneGeodesicStep Sk Wt hW_herm hW_tr t) :=
    funext fun t ↦ actionFiberObj_def F B _
  have hφ0 : φ 0 = actionFiberObj F B Sk := by dsimp [φ]; rw [detOneGeodesicStep_zero]
  have hd0 : deriv φ 0 ≤ -(1 - δ) * g ^ 2 := by
    have hd_val : deriv φ 0 = -(Wᵀ * Wt).trace := by
      rw [hφ_eq]; simpa [W, actionWhitenedResidual_def] using
        (hasDerivAt_blockFiberObj_step (coordM F B) (coordRho F B) (coordRho_pos F B)
          (coordR₀ F B) Sk Wt hW_herm hW_tr).deriv
    have htr : (Wᵀ * Wt).trace = g ^ 2 + (Wᵀ * Ek).trace := by
      rw [hsplit, Matrix.mul_add, Matrix.trace_add,
        ← PosDefMatrix.frobNormSq_eq_trace_transpose_mul, ← PosDefMatrix.frobNorm_sq]
    have hcs : |(Wᵀ * Ek).trace| ≤ δ * g ^ 2 := (abs_trace_transpose_mul_le W Ek).trans <| by
      nlinarith [mul_le_mul_of_nonneg_left hE_rel (PosDefMatrix.frobNorm_nonneg W)]
    rw [hd_val, htr]; linarith [(abs_le.mp hcs).1]
  have hd2 : ∀ u ∈ Icc (0 : ℝ) η, φ u ≤ actionFiberObj F B S₀ → deriv (deriv φ) u ≤ M * g ^ 2 := by
    intro u _ hu_sub; rw [hφ_eq]
    let Bu := blockDiagSPD (coordM F B) (coordRho F B) (coordRho_pos F B)
      (detOneGeodesicStep Sk Wt hW_herm hW_tr u)
    have hdist_le : dist (coordR₀ F B) Bu ≤ Dhat₀ := by
      have h1 : (1 / 2 : ℝ) * dist (coordR₀ F B) Bu ^ 2 = φ u := by
        dsimp [φ, Bu]; rw [actionFiberObj_def, blockFiberObj_apply]
      have h2 : (1 / 2 : ℝ) * actionSolverD₀ F B S₀ ^ 2 = actionFiberObj F B S₀ := by
        rw [actionFiberObj_eq_half_sq_D₀]; ring
      exact (sq_le_sq₀ dist_nonneg hDhat_nn).mp
        (by nlinarith [pow_le_pow_left₀ (actionSolverD₀_nonneg F B S₀) hDhat 2])
    have hpsi := strictMonoOn_psiMajorant.monotoneOn (div_nonneg dist_nonneg (Real.sqrt_nonneg 2))
      (div_nonneg hDhat_nn (Real.sqrt_nonneg 2))
      (div_le_div_of_nonneg_right hdist_le (Real.sqrt_nonneg 2))
    have hbd := (deriv2_blockFiberObj_step_bounds (coordM F B) (coordRho F B) (coordRho_pos F B)
      (coordR₀ F B) Sk Wt hW_herm hW_tr u).2
    calc deriv (deriv _) u ≤ _ := hbd
      _ ≤ Lhat₀ * ((1 + δ) * g) ^ 2 := mul_le_mul hpsi
          (pow_le_pow_left₀ (PosDefMatrix.frobNorm_nonneg _) hWt_ub 2) (sq_nonneg _) hLhat_pos.le
      _ = M * g ^ 2 := by dsimp only [M]; ring
  have hg_zero : g = 0 → ∀ t ∈ Icc (0 : ℝ) η, φ t = φ 0 := by
    intro hg0 t _
    have hE0 : frobNorm Ek = 0 :=
      le_antisymm (by simpa [g, W, hg0] using hE_rel) (PosDefMatrix.frobNorm_nonneg _)
    have hWt0 : Wt = 0 := by
      rw [hsplit]; change W + Ek = 0
      rw [(PosDefMatrix.frobNorm_eq_zero_iff W).mp hg0,
        (PosDefMatrix.frobNorm_eq_zero_iff Ek).mp hE0, add_zero]
    dsimp only [φ]
    rw [show detOneGeodesicStep Sk Wt hW_herm hW_tr t = Sk by
      apply DetOneSPD.ext; ext : 1
      rw [coe_detOneGeodesicStep, hWt0, smul_zero, NormedSpace.exp_zero, Matrix.mul_one,
        Sk.toPosDef.sqrt_mul_sqrt], detOneGeodesicStep_zero]
  have hdesc := firstReturnOneDimDescent (φ := φ)
    (by rw [hφ_eq]; exact (contDiff_blockFiberObj_step _ _ _ _ Sk Wt hW_herm hW_tr).of_le (by simp))
    (B₀ := actionFiberObj F B S₀) (α := 1 - δ) (M := M) (g := g) (η := η)
    (by rw [hφ0]; exact hsub) h1m hM_pos (PosDefMatrix.frobNorm_nonneg _) hη_pos.le
    (by dsimp only [M, η]; rw [inexactEta_def, mul_div_cancel₀ _ hM_pos.ne']) hg_zero hd0 hd2
  refine ⟨fun t ht ↦ (hdesc.1 t ht).trans (by rw [hφ0]; exact hsub), ?_⟩
  have hquad : φ 0 - (1 - δ) * g ^ 2 * η + (M * g ^ 2 / 2) * η ^ 2 =
      actionFiberObj F B Sk - (c_δ / (2 * Lhat₀)) * g ^ 2 := by
    rw [hφ0]; dsimp only [M, η, c_δ, Lhat₀]
    rw [inexactEta_def, inexactCDelta_def, inexactLhat₀_def]
    field_simp [(inexactLhat₀_pos Dhat₀).ne', h1p.ne']; ring
  exact hquad ▸ hdesc.2

/-- **Conditional inexact global rate (,
, –
).**
Assume $\widehat{D}_0 \ge D_0$, symmetric trace-free directions
$\widetilde{W}_k = W_B(\Sigma_k) + E_k$ with $\|E_k\|_F \le b_k$, and
$b_k \le \frac{\delta}{1+\delta}\|\widetilde{W}_k\|_F$ for fixed $0 \le \delta < 1$. Then
$\|E_k\|_F \le \delta \|W_B(\Sigma_k)\|_F$, geodesic segments $[0, \eta]$ remain in the initial
sublevel, $f_B$ drops by $\frac{c_\delta}{2\widehat{L}_0}\|W_B(\Sigma_k)\|_F^2$, linear rates in
$\widehat{q}_\delta$ hold, and posterior certificates hold in $\|\widetilde{W}_k\|_F$. -/
theorem inexact_action_solver {d m n : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    (F : ActionFrame (n := n) A) (B : ActionBase A) (S₀ : DetOneSPD n)
    (Dhat₀ : ℝ) (hDhat : actionSolverD₀ F B S₀ ≤ Dhat₀)
    (δ : ℝ) (hδ_nn : 0 ≤ δ) (hδ_lt : δ < 1)
    (Wtilde E_err : ℕ → Matrix (Fin n) (Fin n) ℝ) (b : ℕ → ℝ)
    (hW_herm : ∀ k, (Wtilde k).IsHermitian) (hW_tr : ∀ k, (Wtilde k).trace = 0)
    (hsplit : ∀ k, Wtilde k = actionWhitenedResidual F B
      (inexactActionSolverSeq S₀ Wtilde hW_herm hW_tr (inexactEta Dhat₀ δ) k) + E_err k)
    (hE_bd : ∀ k, frobNorm (E_err k) ≤ b k)
    (hb_test : ∀ k, b k ≤ (δ / (1 + δ)) * frobNorm (Wtilde k)) :
    let η := inexactEta Dhat₀ δ; let Lhat₀ := inexactLhat₀ Dhat₀
    let c_δ := inexactCDelta δ; let qhat_δ := inexactQhat Dhat₀ δ
    let S := inexactActionSolverSeq S₀ Wtilde hW_herm hW_tr η
    let S_star := actionHiddenMinimizer F B
    (∀ k : ℕ, frobNorm (E_err k) ≤ δ * frobNorm (actionWhitenedResidual F B (S k))) ∧
    (∀ k : ℕ, actionFiberObj F B (S (k + 1)) ≤ actionFiberObj F B (S k)) ∧
    (∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) η,
      actionFiberObj F B (detOneGeodesicStep (S k) (Wtilde k) (hW_herm k) (hW_tr k) t) ≤
        actionFiberObj F B S₀) ∧
    (∀ k : ℕ, actionFiberObj F B (S (k + 1)) ≤
      actionFiberObj F B (S k) -
        (c_δ / (2 * Lhat₀)) * frobNorm (actionWhitenedResidual F B (S k)) ^ 2) ∧
    (∀ k : ℕ, actionFiberObj F B (S k) - actionFiberObj F B S_star ≤
      (Dhat₀ ^ 2 / 2) * qhat_δ ^ k) ∧
    (∀ k : ℕ, dist (actionBundleMap F B (S k))
        (canonicalController F.mulVec_injective F.dim_lt B) ≤
      Dhat₀ * qhat_δ ^ ((k : ℝ) / 2)) ∧
    (∀ k : ℕ, frobNorm (Wtilde k) ≤
      ((1 + δ) ^ 2 / (1 - δ)) * Real.sqrt Lhat₀ * Dhat₀ * qhat_δ ^ ((k : ℝ) / 2)) ∧
    (∀ k : ℕ,
      dist (actionBundleMap F B (S k)) (canonicalController F.mulVec_injective F.dim_lt B) ≤
        frobNorm (Wtilde k) / (1 - δ) ∧
      actionFiberObj F B (S k) - actionFiberObj F B S_star ≤
        frobNorm (Wtilde k) ^ 2 / (2 * (1 - δ) ^ 2)) := by
  intro η Lhat₀ c_δ qhat_δ S S_star
  have h1m : 0 < 1 - δ := sub_pos.mpr hδ_lt; have h1p : 0 < 1 + δ := by linarith
  have hLhat_pos : 0 < Lhat₀ := inexactLhat₀_pos Dhat₀
  obtain ⟨hc_pos, _⟩ := inexactCDelta_bounds hδ_nn hδ_lt
  have hc_pos' : 0 < c_δ := hc_pos
  obtain ⟨hq_nn, _⟩ := inexactQhat_bounds Dhat₀ hδ_nn hδ_lt
  have hDhat_nn : 0 ≤ Dhat₀ := (actionSolverD₀_nonneg F B S₀).trans hDhat
  have hE_rel (k : ℕ) :
      frobNorm (E_err k) ≤ δ * frobNorm (actionWhitenedResidual F B (S k)) := by
    have htri := (hsplit k) ▸ frobNorm_add_le (actionWhitenedResidual F B (S k)) (E_err k)
    have h3 := mul_le_mul_of_nonneg_left ((hE_bd k).trans (hb_test k) |>.trans
      (mul_le_mul_of_nonneg_left htri (div_nonneg hδ_nn h1p.le))) h1p.le
    rw [← mul_assoc, mul_div_cancel₀ _ h1p.ne'] at h3; linarith
  have hWt_ub (k : ℕ) :
      frobNorm (Wtilde k) ≤ (1 + δ) * frobNorm (actionWhitenedResidual F B (S k)) := by
    have := (hsplit k) ▸ frobNorm_add_le (actionWhitenedResidual F B (S k)) (E_err k)
    linarith [hE_rel k]
  have hWt_lb (k : ℕ) :
      (1 - δ) * frobNorm (actionWhitenedResidual F B (S k)) ≤ frobNorm (Wtilde k) := by
    have htri : frobNorm (actionWhitenedResidual F B (S k)) ≤
        frobNorm (Wtilde k) + frobNorm (E_err k) :=
      (show actionWhitenedResidual F B (S k) = Wtilde k - E_err k by
        rw [hsplit k, add_sub_cancel_right]) ▸ frobNorm_sub_le _ _
    linarith [hE_rel k]
  have hIter (k : ℕ) : actionFiberObj F B (S k) ≤ actionFiberObj F B S₀ ∧
      (∀ t ∈ Icc (0 : ℝ) η,
        actionFiberObj F B (detOneGeodesicStep (S k) (Wtilde k) (hW_herm k) (hW_tr k) t) ≤
          actionFiberObj F B S₀) ∧
      actionFiberObj F B (S (k + 1)) ≤ actionFiberObj F B (S k) -
        (c_δ / (2 * Lhat₀)) * frobNorm (actionWhitenedResidual F B (S k)) ^ 2 := by
    induction k with
    | zero =>
      have hs := inexact_descent_step F B S₀ (S 0) Dhat₀ hDhat hδ_nn hδ_lt (Wtilde 0) (E_err 0)
        (hW_herm 0) (hW_tr 0) (hsplit 0) (hE_rel 0) (by simp [S])
      exact ⟨by simp [S], hs.1, hs.2⟩
    | succ k ih =>
      have hk1 : actionFiberObj F B (S (k + 1)) ≤ actionFiberObj F B S₀ := by
        have : 0 ≤ (c_δ / (2 * Lhat₀)) * frobNorm (actionWhitenedResidual F B (S k)) ^ 2 := by
          positivity
        linarith [ih.2.2, ih.1]
      have hs := inexact_descent_step F B S₀ (S (k + 1)) Dhat₀ hDhat hδ_nn hδ_lt (Wtilde (k + 1))
        (E_err (k + 1)) (hW_herm (k + 1)) (hW_tr (k + 1)) (hsplit (k + 1)) (hE_rel (k + 1)) hk1
      exact ⟨hk1, hs.1, hs.2⟩
  have hGapRate (k : ℕ) :
      actionFiberObj F B (S k) - actionFiberObj F B S_star ≤ (Dhat₀ ^ 2 / 2) * qhat_δ ^ k := by
    have hrec : ∀ m : ℕ, actionFiberObj F B (S m) - actionFiberObj F B S_star ≤
        qhat_δ ^ m * (actionFiberObj F B S₀ - actionFiberObj F B S_star) := by
      intro m; induction m with
      | zero => simp [S]
      | succ m ih =>
        have h2 : (c_δ / Lhat₀) * (actionFiberObj F B (S m) - actionFiberObj F B S_star) ≤
            (c_δ / (2 * Lhat₀)) * frobNorm (actionWhitenedResidual F B (S m)) ^ 2 := by
          rw [show (c_δ / (2 * Lhat₀)) * frobNorm (actionWhitenedResidual F B (S m)) ^ 2 =
              (c_δ / Lhat₀) * ((1 / 2 : ℝ) * frobNorm (actionWhitenedResidual F B (S m)) ^ 2) by
            field_simp [hLhat_pos.ne']]
          exact mul_le_mul_of_nonneg_left (actionFiberObj_sub_min_bounds F B (S m)).2
            (div_nonneg hc_pos'.le hLhat_pos.le)
        have hstep : actionFiberObj F B (S (m + 1)) - actionFiberObj F B S_star ≤
            qhat_δ * (actionFiberObj F B (S m) - actionFiberObj F B S_star) := by
          have := (hIter m).2.2; dsimp only [qhat_δ]; rw [inexactQhat_def]; linarith
        exact (hstep.trans (mul_le_mul_of_nonneg_left ih hq_nn)).trans_eq (by rw [pow_succ']; ring)
    have hΔ₀ : actionFiberObj F B S₀ - actionFiberObj F B S_star ≤ Dhat₀ ^ 2 / 2 := by
      have : 0 ≤ actionFiberObj F B S_star := by
        rw [actionFiberObj_def, blockFiberObj_apply]; positivity
      have := pow_le_pow_left₀ (actionSolverD₀_nonneg F B S₀) hDhat 2
      rw [actionFiberObj_eq_half_sq_D₀ F B S₀]; linarith
    exact ((hrec k).trans (mul_le_mul_of_nonneg_left hΔ₀ (pow_nonneg hq_nn k))).trans_eq
      (mul_comm _ _)
  have hDistRate (k : ℕ) :
      dist (actionBundleMap F B (S k)) (canonicalController F.mulVec_injective F.dim_lt B) ≤
        Dhat₀ * qhat_δ ^ ((k : ℝ) / 2) := by
    rw [← (dist_bundle_canonicalController_le F B (S k)).1]
    have hqg := half_dist_sq_le_blockFiberObj_sub_min (coordM F B) (coordRho F B)
      (coordRho_pos F B) (coordR₀ F B) (S k)
    have hsq : dist (S k) S_star ^ 2 ≤ Dhat₀ ^ 2 * qhat_δ ^ k := by
      dsimp only [S_star] at hGapRate ⊢
      rw [← actionHiddenMinimizer_def F B, ← actionFiberObj_def F B (S k),
        ← actionFiberObj_def F B (actionHiddenMinimizer F B)] at hqg; linarith [hGapRate k]
    simpa [Real.sqrt_sq hDhat_nn] using
      sq_le_mul_pow_imp_le_sqrt_rpow dist_nonneg (sq_nonneg Dhat₀) hq_nn hsq
  have hResRate (k : ℕ) :
      frobNorm (Wtilde k) ≤
        ((1 + δ) ^ 2 / (1 - δ)) * Real.sqrt Lhat₀ * Dhat₀ * qhat_δ ^ ((k : ℝ) / 2) := by
    have hnext_ge : actionFiberObj F B S_star ≤ actionFiberObj F B (S (k + 1)) := by
      dsimp only [S_star]; rw [actionFiberObj_def, actionFiberObj_def, actionHiddenMinimizer_def]
      exact blockFiberObj_minimizer_le _ _ _ _ (S (k + 1))
    have h1 : (c_δ / (2 * Lhat₀)) * frobNorm (actionWhitenedResidual F B (S k)) ^ 2 ≤
        actionFiberObj F B (S k) - actionFiberObj F B S_star := by linarith [(hIter k).2.2]
    have hsq : frobNorm (actionWhitenedResidual F B (S k)) ^ 2 ≤
        ((Lhat₀ / c_δ) * Dhat₀ ^ 2) * qhat_δ ^ k := by
      have h2 := mul_le_mul_of_nonneg_left (h1.trans (hGapRate k))
        (by positivity : 0 ≤ 2 * Lhat₀ / c_δ)
      have hlhs : (2 * Lhat₀ / c_δ) *
          ((c_δ / (2 * Lhat₀)) * frobNorm (actionWhitenedResidual F B (S k)) ^ 2) =
          frobNorm (actionWhitenedResidual F B (S k)) ^ 2 := by
        field_simp [hc_pos'.ne', hLhat_pos.ne']
      have hrhs : (2 * Lhat₀ / c_δ) * ((Dhat₀ ^ 2 / 2) * qhat_δ ^ k) =
          ((Lhat₀ / c_δ) * Dhat₀ ^ 2) * qhat_δ ^ k := by ring
      linarith
    have hrt := sq_le_mul_pow_imp_le_sqrt_rpow (PosDefMatrix.frobNorm_nonneg _)
      (mul_nonneg (div_nonneg hLhat_pos.le hc_pos'.le) (sq_nonneg Dhat₀)) hq_nn hsq
    have hsqrt_c : Real.sqrt (Lhat₀ / c_δ * Dhat₀ ^ 2) =
        ((1 + δ) / (1 - δ)) * Real.sqrt Lhat₀ * Dhat₀ := by
      dsimp only [c_δ]
      rw [inexactCDelta_def, Real.sqrt_mul (div_nonneg hLhat_pos.le (sq_nonneg _)),
        Real.sqrt_div hLhat_pos.le, Real.sqrt_sq (div_pos h1m h1p).le, Real.sqrt_sq hDhat_nn]
      field_simp [h1m.ne', h1p.ne']
    rw [hsqrt_c] at hrt
    exact ((hWt_ub k).trans (mul_le_mul_of_nonneg_left hrt h1p.le)).trans_eq (by ring)
  have hPost (k : ℕ) :
      dist (actionBundleMap F B (S k)) (canonicalController F.mulVec_injective F.dim_lt B) ≤
          frobNorm (Wtilde k) / (1 - δ) ∧
        actionFiberObj F B (S k) - actionFiberObj F B S_star ≤
          frobNorm (Wtilde k) ^ 2 / (2 * (1 - δ) ^ 2) := by
    have hg_le : frobNorm (actionWhitenedResidual F B (S k)) ≤ frobNorm (Wtilde k) / (1 - δ) :=
      (le_div_iff₀ h1m).mpr (by rw [mul_comm]; exact hWt_lb k)
    refine ⟨(dist_bundle_canonicalController_le F B (S k)).2.trans hg_le, ?_⟩
    have hmul := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (PosDefMatrix.frobNorm_nonneg _) hg_le 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have heq : (1 / 2 : ℝ) * (frobNorm (Wtilde k) / (1 - δ)) ^ 2 =
        frobNorm (Wtilde k) ^ 2 / (2 * (1 - δ) ^ 2) := by field_simp [h1m.ne']
    exact (actionFiberObj_sub_min_bounds F B (S k)).2.trans (hmul.trans_eq heq)
  exact ⟨hE_rel, fun k ↦ by
    have : 0 ≤ (c_δ / (2 * Lhat₀)) * frobNorm (actionWhitenedResidual F B (S k)) ^ 2 := by
      positivity
    linarith [(hIter k).2.2], fun k ↦ (hIter k).2.1, fun k ↦ (hIter k).2.2, hGapRate, hDistRate,
    hResRate, hPost⟩

end InexactActionSolver

end Papers.arxiv_2607_06723
