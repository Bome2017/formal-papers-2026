module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uliana Parkina, Askar Tsyganov, Sergei
   Kudriashov, Sergey Samsonov, Maxim Rakhuba, "Fast Differentiable SVD on GPU via Polar
   Decomposition", arXiv:2609.32505, https://arxiv.org/abs/2609.32505. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Papers.arxiv_2609_32505.PolarBackwardReg
public import Papers.arxiv_2609_32505.SvdBackwardClassical
public import Papers.arxiv_2609_32505.SvdBackwardDegenerate

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Rank-Deficient QR Repair, Complete SVD Pipeline, Unification, and Limit Convergence

Formalization of Appendix A.2 rank-deficient thin QR repair (`appendix.tex:30-46`,
`\label{alg:svd_forward}` in `text/forward_svd.tex`) and Algorithm 4 (`\label{alg:svd_pipeline}`,
`appendix.tex:1518-1581`) from `arXiv:2609.32505v1` (*Fast Differentiable SVD on GPU via Polar
Decomposition*):

1. **Appendix A.2 rank-deficient thin QR orthogonalization**:
   `thin_qr_of_partialPolarFactor_prefix`, `exists_thin_qr_repair_of_partialPolarFactor`, and
   `thin_qr_sign_condition_sharpness_fin2`.
2. **Algorithm 4 (`alg:svd_pipeline`)**: `svdPipelineGrad`, linearity API,
   `svdPipelineGrad_eq_polarRegBackwardGrad`, and `contDiff_svdPipelineGrad`.
3. **Unification, $\varepsilon \to 0^+$ convergence, and differentiability**:
   `svdPipelineLimitGrad`, `svdPipelineLimitGrad_eq_svdFullRankBackwardGrad_add_degenerate`,
   unification with `svdFullRankBackwardGrad` and `svdDegenerateGrad`,
   `tendsto_svdPipelineGrad_perturbed_nhdsGT_zero`, `tendsto_svdPipelineGrad_nhdsGT_zero`,
   `svdPipelineRankDefLimitGrad` (`svdPipelineRankDefLimitGrad_def`,
   `svdPipelineRankDefLimitGrad_eq_pinv`, `svdPipelineRankDefLimitGrad_eq_svdPipelineLimitGrad`,
   `tendsto_svdPipelineGrad_nhdsGT_zero_of_nonneg`), and `hasFDerivAt_loss_svdPipeline_limit`.
4. **Concrete $3 \times 2$ witnesses**: `svdPipeline_witness_fin3_fin2` and
   `svdPipeline_rankDef_witness_fin3_fin2`.

## Formalization notes

None (uses the repaired `svdFullRankBackwardGrad` from `SvdBackwardClassical` and includes both
full-rank and rank-deficient $\varepsilon \to 0^+$ limit theorems).
-/

public section

open Filter Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2609_32505

open Matrix

/-! ### 1. Appendix A.2 Rank-Deficient Thin QR Orthogonalization -/

section RankDeficientThinQR

private theorem isOrthonormalCols_iff_isUnitaryCols {m n : Type*} [Fintype m] [DecidableEq n]
    (Q : Matrix m n ℝ) : Q.IsOrthonormalCols ↔ Q.IsUnitaryCols := by
  rw [isOrthonormalCols_iff, isUnitaryCols_iff, conjTranspose_eq_transpose_of_trivial]

private theorem partialPolarFactor_mul_prefix_col {m n r : ℕ}
    (U : Matrix (Fin m) (Fin n) ℝ) {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ orthogonalGroup (Fin n) ℝ) {j : Fin n} (hj : (j : ℕ) < r) :
    (partialPolarFactor U V (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < r) * V).col j =
      U.col j := by
  ext x; simp [partialPolarFactor_def, Matrix.mul_assoc,
    (mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV, Matrix.col_apply, Matrix.mul_diagonal, hj]

/-- Exact prefix preservation for any nonnegative-diagonal thin QR factorization of the
rank-deficient partial polar matrix `Wr * V`: if `Wr = partialPolarFactor U V {i | i < r}` and
`Wr * V = Q * R` with `Q.IsOrthonormalCols`, `R.IsUpperTriangular`, and `∀ j, 0 ≤ R j j`, then
`Q.col j = U.col j` and `R i j = if i = j then 1 else 0` for `(j : ℕ) < r`, while `R.col j = 0`
for `r ≤ (j : ℕ)`; hence `M = Q * diagonal σ * Vᵀ` whenever `σ` vanishes past `r`. -/
theorem thin_qr_of_partialPolarFactor_prefix {m n r : ℕ}
    {M U : Matrix (Fin m) (Fin n) ℝ} {V : Matrix (Fin n) (Fin n) ℝ} {σ : Fin n → ℝ}
    (hU : U.IsOrthonormalCols) (hV : V ∈ orthogonalGroup (Fin n) ℝ)
    (hσ : ∀ i : Fin n, r ≤ (i : ℕ) → σ i = 0) (hM : M = U * diagonal σ * Vᵀ)
    {Q : Matrix (Fin m) (Fin n) ℝ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsOrthonormalCols) (hR_tri : R.IsUpperTriangular) (hR_nonneg : ∀ j, 0 ≤ R j j)
    (hQR : partialPolarFactor U V (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < r) * V =
      Q * R) :
    (∀ j : Fin n, (j : ℕ) < r → Q.col j = U.col j) ∧
      (∀ i j : Fin n, (j : ℕ) < r → R i j = if i = j then 1 else 0) ∧
      (∀ i j : Fin n, r ≤ (j : ℕ) → R i j = 0) ∧ M = Q * diagonal σ * Vᵀ := by
  let S := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < r; let Wr := partialPolarFactor U V S
  have hQtWrV := hQ.eq_transpose_mul_of_eq_mul hQR
  have hUgram := isOrthonormalCols_iff.mp hU; have hQgram := isOrthonormalCols_iff.mp hQ
  have hR_tail (i j : Fin n) (hj : r ≤ (j : ℕ)) : R i j = 0 := by
    have h0 := partialPolarFactor_mul_col_of_notMem U hV (show j ∉ S by simpa [S] using hj)
    rw [hQtWrV, Matrix.mul_apply]; exact Finset.sum_eq_zero fun x _ ↦ by
      rw [show (Wr * V) x j = 0 by simpa [Matrix.col_apply] using congr_fun h0 x, mul_zero]
  have hprefix (k : ℕ) (hk : k < r) (j : Fin n) (hj_eq : (j : ℕ) = k) : Q.col j = U.col j := by
    induction k using Nat.strong_induction_on generalizing j with
    | ind k ih =>
      have hjr : (j : ℕ) < r := hj_eq ▸ hk
      have hWr : ∀ x, (Wr * V) x j = U x j :=
        congr_fun (partialPolarFactor_mul_prefix_col U hV hjr)
      dsimp only [Wr, S] at hWr
      have hR_col (i : Fin n) (hij : i ≠ j) : R i j = 0 := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · rw [hQtWrV, Matrix.mul_apply]
          trans ∑ x : Fin m, Uᵀ i x * U x j
          · refine Finset.sum_congr rfl fun x _ ↦ ?_
            have hQi : Q x i = U x i :=
              congr_fun (ih i (hj_eq ▸ hlt) (hlt.trans hjr) i rfl) x
            simp only [transpose_apply, hQi, hWr x]
          · rw [← Matrix.mul_apply, hUgram, Matrix.one_apply_ne hij]
        · exact hR_tri (by simpa using hgt)
      have hQR_col (x : Fin m) : U x j = Q x j * R j j := by
        rw [← hWr x, congr_fun (congr_fun hQR x) j, Matrix.mul_apply]
        exact Finset.sum_eq_single j (fun i _ hij ↦ by rw [hR_col i hij, mul_zero]) (by simp)
      have hRjj : R j j = 1 := by
        have h1 : (Uᵀ * U) j j = R j j ^ 2 * (Qᵀ * Q) j j := by
          simp only [Matrix.mul_apply, Finset.mul_sum, transpose_apply, hQR_col]
          exact Finset.sum_congr rfl fun x _ ↦ by ring
        rw [hUgram, hQgram, Matrix.one_apply_eq] at h1; nlinarith [hR_nonneg j]
      ext x; simp [Matrix.col_apply, hQR_col x, hRjj]
  have hQ_pref (j : Fin n) (hj : (j : ℕ) < r) : Q.col j = U.col j := hprefix _ hj j rfl
  refine ⟨hQ_pref, fun i j hj ↦ ?_, hR_tail, ?_⟩
  · have hQ_wr (x : Fin m) : (Wr * V) x j = Q x j := by
      simpa [Matrix.col_apply] using congr_fun
        ((partialPolarFactor_mul_prefix_col U hV hj).trans (hQ_pref j hj).symm) x
    rw [hQtWrV, Matrix.mul_apply]
    trans ∑ x : Fin m, Qᵀ i x * Q x j
    · exact Finset.sum_congr rfl fun x _ ↦ by rw [hQ_wr x]
    · rw [← Matrix.mul_apply, hQgram, Matrix.one_apply]
  · rw [hM]; congr 1; ext x j; simp only [Matrix.mul_diagonal]
    by_cases hj : (j : ℕ) < r
    · exact congr_arg (· * σ j) (congr_fun (hQ_pref j hj) x).symm
    · rw [hσ j (not_lt.mp hj), mul_zero, mul_zero]

/-- Existence of the Appendix A.2 thin QR repair of `partialPolarFactor U V S * V`: for `n ≤ m`
and `M = U * diagonal σ * Vᵀ` of rank `≤ r`, `Matrix.exists_thin_qr_factorization` yields `(Q, R)`
with `Q.IsOrthonormalCols`, `R.IsUpperTriangular`, `∀ j, 0 ≤ R j j`, `Wr * V = Q * R`,
`Q.col j = U.col j` for `j < r`, and `M = Q * diagonal σ * Vᵀ`, while `Wr * V` fails
`IsOrthonormalCols` whenever `r < n`. -/
theorem exists_thin_qr_repair_of_partialPolarFactor {m n r : ℕ} (hmn : n ≤ m)
    {M U : Matrix (Fin m) (Fin n) ℝ} {V : Matrix (Fin n) (Fin n) ℝ} {σ : Fin n → ℝ}
    (hU : U.IsOrthonormalCols) (hV : V ∈ orthogonalGroup (Fin n) ℝ)
    (hσ : ∀ i : Fin n, r ≤ (i : ℕ) → σ i = 0) (hM : M = U * diagonal σ * Vᵀ) :
    let S := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < r
    let Wr := partialPolarFactor U V S
    ∃ (Q : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin n) (Fin n) ℝ),
      Q.IsOrthonormalCols ∧ R.IsUpperTriangular ∧ (∀ j, 0 ≤ R j j) ∧ Wr * V = Q * R ∧
        (∀ j : Fin n, (j : ℕ) < r → Q.col j = U.col j) ∧
        M = Q * diagonal σ * Vᵀ ∧ (r < n → ¬ (Wr * V).IsOrthonormalCols) := by
  dsimp only
  obtain ⟨Q, R, hQ_u, hR_tri, hR_nn, hQR, _⟩ := exists_thin_qr_factorization hmn
    (partialPolarFactor U V (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < r) * V)
  have hQ := (isOrthonormalCols_iff_isUnitaryCols Q).mpr hQ_u
  obtain ⟨hQ_pref, _, _, hM_rec⟩ :=
    thin_qr_of_partialPolarFactor_prefix hU hV hσ hM hQ hR_tri hR_nn hQR
  exact ⟨Q, R, hQ, hR_tri, hR_nn, hQR, hQ_pref, hM_rec, fun hrn ↦
    not_isOrthonormalCols_partialPolarFactor_mul U hV ⟨⟨r, hrn⟩, by simp⟩⟩

/-- Sign-condition sharpness remark (`appendix.tex:44`) for `r = 1, n = 2, m = 2`: dropping
`0 ≤ R j j` allows `Q = -U`, `R = -diagonal ![1, 0]` to satisfy `Wr * V = Q * R` with
`Q.IsOrthonormalCols`, `R.IsUpperTriangular`, and `R 0 0 < 0`, yet `Q.col 0 ≠ U.col 0` and
`Q * diagonal σ * Vᵀ ≠ M`. -/
theorem thin_qr_sign_condition_sharpness_fin2 :
    let U : Matrix (Fin 2) (Fin 2) ℝ := 1; let V : Matrix (Fin 2) (Fin 2) ℝ := 1
    let σ : Fin 2 → ℝ := ![1, 0]; let M : Matrix (Fin 2) (Fin 2) ℝ := U * diagonal σ * Vᵀ
    let S : Finset (Fin 2) := Finset.univ.filter fun i : Fin 2 ↦ (i : ℕ) < 1
    let Wr : Matrix (Fin 2) (Fin 2) ℝ := partialPolarFactor U V S
    let Q : Matrix (Fin 2) (Fin 2) ℝ := -U; let R : Matrix (Fin 2) (Fin 2) ℝ := -diagonal ![1, 0]
    Q.IsOrthonormalCols ∧ R.IsUpperTriangular ∧ R 0 0 < 0 ∧
      Wr * V = Q * R ∧ Q.col 0 ≠ U.col 0 ∧ Q * diagonal σ * Vᵀ ≠ M := by
  dsimp only; refine ⟨by rw [isOrthonormalCols_iff]; simp,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all, by simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [partialPolarFactor_def],
    fun h ↦ by have h0 := congr_fun h 0; simp [Matrix.col_apply] at h0; norm_num at h0,
    fun h ↦ by have h00 := congr_fun (congr_fun h 0) 0; simp at h00; norm_num at h00⟩

end RankDeficientThinQR

/-! ### 2. Algorithm 4 (`alg:svd_pipeline`): Definition, Polar Reduction, and Smoothness -/

section SvdPipelineAlgorithm

/-- Complete regularized SVD backward pass from Algorithm 4 (`\label{alg:svd_pipeline}`,
`appendix.tex:1550-1579`). -/
noncomputable def svdPipelineGrad {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M U : Matrix m n ℝ) (σ : n → ℝ) (V : Matrix n n ℝ) (Ubar : Matrix m n ℝ)
    (Sbar Vbar : Matrix n n ℝ) (ε : ℝ) : Matrix m n ℝ :=
  let W := U * Vᵀ; let Wbar := Ubar * Vᵀ; let Vtot := Vbar + Wᵀ * Ubar
  let B := (1 / 2 : ℝ) • (Vᵀ * Vtot - Vtotᵀ * V)
  let Hbar := V * (Sbar + (evdRegGapMask σ (ε ^ (1 / 2 : ℝ)))ᵀ ⊙ B) * Vᵀ
  let Rε := V * (diagonal σ * (diagonal σ ^ 2 + (ε ^ (1 / 2 : ℝ)) • (1 : Matrix n n ℝ))⁻¹) * Vᵀ
  let Cε := symmPart (Hbar - Rε * Mᵀ * Wbar * Rε)
  let Xε := V * (polarRegSumMask σ ε ⊙ (Vᵀ * Cε * V)) * Vᵀ
  Wbar * Rε + (2 : ℝ) • (M * Xε)

/-- Definitional expansion of `svdPipelineGrad`. -/
theorem svdPipelineGrad_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M U : Matrix m n ℝ) (σ : n → ℝ) (V : Matrix n n ℝ) (Ubar : Matrix m n ℝ)
    (Sbar Vbar : Matrix n n ℝ) (ε : ℝ) :
    svdPipelineGrad M U σ V Ubar Sbar Vbar ε =
      let W := U * Vᵀ; let Wbar := Ubar * Vᵀ; let Vtot := Vbar + Wᵀ * Ubar
      let B := (1 / 2 : ℝ) • (Vᵀ * Vtot - Vtotᵀ * V)
      let Hbar := V * (Sbar + (evdRegGapMask σ (ε ^ (1 / 2 : ℝ)))ᵀ ⊙ B) * Vᵀ
      let Rε := V * (diagonal σ * (diagonal σ ^ 2 + (ε ^ (1 / 2 : ℝ)) • 1)⁻¹) * Vᵀ
      let Cε := symmPart (Hbar - Rε * Mᵀ * Wbar * Rε)
      let Xε := V * (polarRegSumMask σ ε ⊙ (Vᵀ * Cε * V)) * Vᵀ
      Wbar * Rε + (2 : ℝ) • (M * Xε) := by rfl

/-- `svdPipelineGrad` vanishes when all incoming sensitivities `(Ubar, Sbar, Vbar)` are zero. -/
@[simp, grind =] theorem svdPipelineGrad_zero {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (M U : Matrix m n ℝ) (σ : n → ℝ) (V : Matrix n n ℝ) (ε : ℝ) :
    svdPipelineGrad M U σ V 0 0 0 ε = 0 := by simp [svdPipelineGrad_def]

private theorem symmPart_add {n : Type*} (A B : Matrix n n ℝ) :
    symmPart (A + B) = symmPart A + symmPart B := by ext i j; simp [symmPart_apply]; ring

private theorem symmPart_smul {n : Type*} (c : ℝ) (A : Matrix n n ℝ) :
    symmPart (c • A) = c • symmPart A := by ext i j; simp [symmPart_apply, smul_eq_mul]; ring

/-- `svdPipelineGrad` is additive in `(Ubar, Sbar, Vbar)`. -/
theorem svdPipelineGrad_add {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M U : Matrix m n ℝ) (σ : n → ℝ) (V : Matrix n n ℝ) (Ubar₁ Ubar₂ : Matrix m n ℝ)
    (Sbar₁ Sbar₂ Vbar₁ Vbar₂ : Matrix n n ℝ) (ε : ℝ) :
    svdPipelineGrad M U σ V (Ubar₁ + Ubar₂) (Sbar₁ + Sbar₂) (Vbar₁ + Vbar₂) ε =
      svdPipelineGrad M U σ V Ubar₁ Sbar₁ Vbar₁ ε +
        svdPipelineGrad M U σ V Ubar₂ Sbar₂ Vbar₂ ε := by
  let W := U * Vᵀ
  let B (Ub : Matrix m n ℝ) (Vb : Matrix n n ℝ) : Matrix n n ℝ :=
    (1 / 2 : ℝ) • (Vᵀ * (Vb + Wᵀ * Ub) - (Vb + Wᵀ * Ub)ᵀ * V)
  let Hb (Ub : Matrix m n ℝ) (Sb Vb : Matrix n n ℝ) : Matrix n n ℝ :=
    V * (Sb + (evdRegGapMask σ (ε ^ (1 / 2 : ℝ)))ᵀ ⊙ B Ub Vb) * Vᵀ
  let Rε : Matrix n n ℝ :=
    V * (diagonal σ * (diagonal σ ^ 2 + (ε ^ (1 / 2 : ℝ)) • (1 : Matrix n n ℝ))⁻¹) * Vᵀ
  let Cε (Ub : Matrix m n ℝ) (Sb Vb : Matrix n n ℝ) : Matrix n n ℝ :=
    symmPart (Hb Ub Sb Vb - Rε * Mᵀ * (Ub * Vᵀ) * Rε)
  have hVtot : Vbar₁ + Vbar₂ + Wᵀ * (Ubar₁ + Ubar₂) =
      (Vbar₁ + Wᵀ * Ubar₁) + (Vbar₂ + Wᵀ * Ubar₂) := by rw [Matrix.mul_add]; abel
  have hB : B (Ubar₁ + Ubar₂) (Vbar₁ + Vbar₂) = B Ubar₁ Vbar₁ + B Ubar₂ Vbar₂ := by
    dsimp only [B]
    rw [hVtot, Matrix.mul_add Vᵀ, transpose_add, Matrix.add_mul _ _ V, add_sub_add_comm, smul_add]
  have hHb : Hb (Ubar₁ + Ubar₂) (Sbar₁ + Sbar₂) (Vbar₁ + Vbar₂) =
      Hb Ubar₁ Sbar₁ Vbar₁ + Hb Ubar₂ Sbar₂ Vbar₂ := by
    dsimp only [Hb]
    rw [hB, hadamard_add, add_add_add_comm, Matrix.mul_add V, Matrix.add_mul _ _ Vᵀ]
  have hCε : Cε (Ubar₁ + Ubar₂) (Sbar₁ + Sbar₂) (Vbar₁ + Vbar₂) =
      Cε Ubar₁ Sbar₁ Vbar₁ + Cε Ubar₂ Sbar₂ Vbar₂ := by
    dsimp only [Cε]
    rw [hHb, Matrix.add_mul Ubar₁ Ubar₂, Matrix.mul_add (Rε * Mᵀ), Matrix.add_mul _ _ Rε,
      add_sub_add_comm, symmPart_add]
  change (Ubar₁ + Ubar₂) * Vᵀ * Rε + (2 : ℝ) • (M * (V * (polarRegSumMask σ ε ⊙
      (Vᵀ * Cε (Ubar₁ + Ubar₂) (Sbar₁ + Sbar₂) (Vbar₁ + Vbar₂) * V)) * Vᵀ)) =
    (Ubar₁ * Vᵀ * Rε + (2 : ℝ) • (M * (V * (polarRegSumMask σ ε ⊙
      (Vᵀ * Cε Ubar₁ Sbar₁ Vbar₁ * V)) * Vᵀ))) +
    (Ubar₂ * Vᵀ * Rε + (2 : ℝ) • (M * (V * (polarRegSumMask σ ε ⊙
      (Vᵀ * Cε Ubar₂ Sbar₂ Vbar₂ * V)) * Vᵀ)))
  rw [hCε, Matrix.add_mul Ubar₁ Ubar₂, Matrix.add_mul (Ubar₁ * Vᵀ), Matrix.mul_add Vᵀ,
    Matrix.add_mul _ _ V, hadamard_add, Matrix.mul_add V, Matrix.add_mul _ _ Vᵀ,
    Matrix.mul_add M, smul_add]; abel

/-- `svdPipelineGrad` is `ℝ`-homogeneous in `(Ubar, Sbar, Vbar)`. -/
theorem svdPipelineGrad_smul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M U : Matrix m n ℝ) (σ : n → ℝ) (V : Matrix n n ℝ) (c : ℝ) (Ubar : Matrix m n ℝ)
    (Sbar Vbar : Matrix n n ℝ) (ε : ℝ) :
    svdPipelineGrad M U σ V (c • Ubar) (c • Sbar) (c • Vbar) ε =
      c • svdPipelineGrad M U σ V Ubar Sbar Vbar ε := by
  simp only [svdPipelineGrad_def, Matrix.smul_mul, Matrix.mul_smul, transpose_smul, ← smul_sub,
    smul_comm (1 / 2 : ℝ) c, hadamard_smul, ← smul_add, symmPart_smul, smul_comm (2 : ℝ) c]

/-- For every `0 < ε`, Algorithm 4 (`svdPipelineGrad`) equals the composition of
`polarRegBackwardGrad` with `evdRegGrad` at `Vtot = Vbar + (U * Vᵀ)ᵀ * Ubar`. -/
theorem svdPipelineGrad_eq_polarRegBackwardGrad {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (M U : Matrix m n ℝ) (σ : n → ℝ) (V : Matrix n n ℝ) (Ubar : Matrix m n ℝ)
    (Sbar Vbar : Matrix n n ℝ) {ε : ℝ} (hε : 0 < ε) :
    svdPipelineGrad M U σ V Ubar Sbar Vbar ε =
      polarRegBackwardGrad M V σ (Ubar * Vᵀ)
        (evdRegGrad V σ (Vbar + (U * Vᵀ)ᵀ * Ubar) Sbar (ε ^ (1 / 2 : ℝ))) ε := by
  simp only [svdPipelineGrad_def, polarRegBackwardGrad_def, polarRegLyapunovSol_def,
    polarRegRhs_def, ← polarRegInv_eq_mul_inv_of_pos V σ hε, evdRegGrad_def, hadamard_smul,
    add_comm Sbar]

private theorem contDiff_of_mat_entries {p q : Type*} [Fintype p] [Fintype q] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → Matrix p q ℝ}
    (hF : ∀ i j, ContDiff ℝ ⊤ (fun x ↦ F x i j)) : ContDiff ℝ ⊤ F := by
  let e : (p → q → ℝ) ≃L[ℝ] Matrix p q ℝ := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  have h1 : ContDiff ℝ ⊤ (fun x (i : p) (j : q) ↦ F x i j) :=
    contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ hF i j
  have heq : (e ∘ fun x (i : p) (j : q) ↦ F x i j) = F := funext fun x ↦ ext fun _ _ ↦ rfl
  exact heq ▸ e.contDiff.comp h1

private theorem contDiff_mat_entry {p q : Type*} [Fintype p] [Fintype q] (i : p) (j : q) :
    ContDiff ℝ ⊤ (fun A : Matrix p q ℝ ↦ A i j) :=
  (⟨⟨fun A : Matrix p q ℝ ↦ A i j, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ :
    Matrix p q ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap.contDiff

private theorem contDiff_mat_mul {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E → Matrix p q ℝ}
    {B : E → Matrix q r ℝ} (hA : ContDiff ℝ ⊤ A) (hB : ContDiff ℝ ⊤ B) :
    ContDiff ℝ ⊤ (fun x ↦ A x * B x) :=
  contDiff_of_mat_entries fun i j ↦ ContDiff.sum fun k _ ↦
    ((contDiff_mat_entry i k).comp hA).mul ((contDiff_mat_entry k j).comp hB)

private theorem contDiff_mat_transpose {p q : Type*} [Fintype p] [Fintype q] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E → Matrix p q ℝ} (hA : ContDiff ℝ ⊤ A) :
    ContDiff ℝ ⊤ (fun x ↦ (A x)ᵀ) :=
  contDiff_of_mat_entries fun i j ↦ (contDiff_mat_entry j i).comp hA

private theorem contDiff_div_sq_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ⊤ f) {c : ℝ} (hc : 0 < c) :
    ContDiff ℝ ⊤ (fun x ↦ f x / (f x ^ 2 + c)) :=
  hf.div ((hf.pow 2).add contDiff_const) fun _ ↦ (add_pos_of_nonneg_of_pos (sq_nonneg _) hc).ne'

/-- For every fixed `ε > 0`, `svdPipelineGrad` is jointly $C^\infty$-smooth (`ContDiff ℝ ⊤`) in
`(M, U, σ, V, Ubar, Sbar, Vbar)`, with no rank or simple-spectrum hypotheses required. -/
theorem contDiff_svdPipelineGrad {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ⊤
      (fun p : Matrix m n ℝ × Matrix m n ℝ × (n → ℝ) × Matrix n n ℝ ×
          Matrix m n ℝ × Matrix n n ℝ × Matrix n n ℝ ↦
        svdPipelineGrad p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
          p.2.2.2.2.2.2 ε) := by
  let Dom := Matrix m n ℝ × Matrix m n ℝ × (n → ℝ) × Matrix n n ℝ ×
    Matrix m n ℝ × Matrix n n ℝ × Matrix n n ℝ
  rw [funext fun p : Dom ↦ svdPipelineGrad_eq_polarRegBackwardGrad
    p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 hε]
  simp_rw [polarRegBackwardGrad_def, polarRegLyapunovSol_def, polarRegRhs_def, polarRegInv_def,
    symmPart_def]
  have hM : ContDiff ℝ ⊤ (fun p : Dom ↦ p.1) := contDiff_fst
  have h2 : ContDiff ℝ ⊤ (fun p : Dom ↦ p.2) := contDiff_snd
  have hU := h2.fst; have hσ := h2.snd.fst; have hV := h2.snd.snd.fst
  have hUb := h2.snd.snd.snd.fst; have hSb := h2.snd.snd.snd.snd.fst
  have hVb := h2.snd.snd.snd.snd.snd; have hVt := contDiff_mat_transpose hV
  have hα := Real.rpow_pos_of_pos hε (1 / 2 : ℝ); have hβ := Real.rpow_pos_of_pos hε (1 / 4 : ℝ)
  have hWbar := contDiff_mat_mul hUb hVt
  have hHbar := (contDiff_evdRegGrad (n := n) hα).comp (hV.prodMk (hσ.prodMk ((hVb.add
    (contDiff_mat_mul (contDiff_mat_transpose (contDiff_mat_mul hU hVt)) hUb)).prodMk hSb)))
  have hσi (i : n) : ContDiff ℝ ⊤ (fun p : Dom ↦ p.2.2.1 i) :=
    (contDiff_apply ℝ (fun _ : n ↦ ℝ) i).comp hσ
  have hdiag : ContDiff ℝ ⊤ (fun p : Dom ↦
      diagonal fun i ↦ p.2.2.1 i / (p.2.2.1 i ^ 2 + ε ^ (1 / 2 : ℝ))) :=
    contDiff_of_mat_entries fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simpa only [diagonal_apply_eq] using contDiff_div_sq_add (hσi i) hα
      · simpa only [diagonal_apply_ne _ hij] using contDiff_const
  have hR := contDiff_mat_mul (contDiff_mat_mul hV hdiag) hVt
  have hD := hHbar.sub (contDiff_mat_mul (contDiff_mat_mul (contDiff_mat_mul hR
    (contDiff_mat_transpose hM)) hWbar) hR)
  have hC := (hD.add (contDiff_mat_transpose hD)).const_smul (1 / 2 : ℝ)
  have hmask (i j : n) : ContDiff ℝ ⊤ (fun p : Dom ↦ polarRegSumMask p.2.2.1 ε i j) := by
    simpa only [polarRegSumMask_apply] using contDiff_div_sq_add ((hσi i).add (hσi j)) hβ
  have hHad := contDiff_of_mat_entries fun i j ↦ (hmask i j).mul
    ((contDiff_mat_entry i j).comp (contDiff_mat_mul (contDiff_mat_mul hVt hC) hV))
  exact (contDiff_mat_mul hWbar hR).add
    ((contDiff_mat_mul hM (contDiff_mat_mul (contDiff_mat_mul hV hHad) hVt)).const_smul (2 : ℝ))

end SvdPipelineAlgorithm

/-! ### 3. Unification, $\varepsilon \to 0^+$ Convergence, and End-to-End Differentiability -/

section PipelineLimitAndUnification

/-- Exact $\varepsilon \to 0^+$ limit operator of `svdPipelineGrad`: the unregularized polar
backward pass evaluated at `(W, H) = (U * Vᵀ, V * diagonal σ * Vᵀ)` with incoming gradient
`Hbar = evdPseudoGrad V σ (Vbar + (U * Vᵀ)ᵀ * Ubar) Sbar`. -/
noncomputable def svdPipelineLimitGrad {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M U : Matrix m n ℝ) (σ : n → ℝ) (V : Matrix n n ℝ) (Ubar : Matrix m n ℝ)
    (Sbar Vbar : Matrix n n ℝ) : Matrix m n ℝ :=
  polarBackwardGrad M (U * Vᵀ) (V * diagonal σ * Vᵀ) V σ (Ubar * Vᵀ)
    (evdPseudoGrad V σ (Vbar + (U * Vᵀ)ᵀ * Ubar) Sbar)

/-- Definitional expansion of `svdPipelineLimitGrad`. -/
theorem svdPipelineLimitGrad_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M U : Matrix m n ℝ) (σ : n → ℝ) (V : Matrix n n ℝ) (Ubar : Matrix m n ℝ)
    (Sbar Vbar : Matrix n n ℝ) :
    svdPipelineLimitGrad M U σ V Ubar Sbar Vbar =
      polarBackwardGrad M (U * Vᵀ) (V * diagonal σ * Vᵀ) V σ (Ubar * Vᵀ)
        (evdPseudoGrad V σ (Vbar + (U * Vᵀ)ᵀ * Ubar) Sbar) := by rfl

/-- `svdPipelineLimitGrad` vanishes when all incoming sensitivities are `0`. -/
@[simp, grind =] theorem svdPipelineLimitGrad_zero {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (M U : Matrix m n ℝ) (σ : n → ℝ) (V : Matrix n n ℝ) :
    svdPipelineLimitGrad M U σ V 0 0 0 = 0 := by
  simp [svdPipelineLimitGrad_def, polarBackwardGrad_def, evdPseudoGrad_def]

/-- `svdPipelineLimitGrad` is additive in `(Ubar, Sbar, Vbar)`. -/
theorem svdPipelineLimitGrad_add {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M U : Matrix m n ℝ) (σ : n → ℝ) (V : Matrix n n ℝ) (Ubar₁ Ubar₂ : Matrix m n ℝ)
    (Sbar₁ Sbar₂ Vbar₁ Vbar₂ : Matrix n n ℝ) :
    svdPipelineLimitGrad M U σ V (Ubar₁ + Ubar₂) (Sbar₁ + Sbar₂) (Vbar₁ + Vbar₂) =
      svdPipelineLimitGrad M U σ V Ubar₁ Sbar₁ Vbar₁ +
        svdPipelineLimitGrad M U σ V Ubar₂ Sbar₂ Vbar₂ := by
  let W := U * Vᵀ
  let H := V * diagonal σ * Vᵀ
  let E (Ub : Matrix m n ℝ) (Sb Vb : Matrix n n ℝ) : Matrix n n ℝ :=
    evdPseudoGrad V σ (Vb + Wᵀ * Ub) Sb
  have hE : E (Ubar₁ + Ubar₂) (Sbar₁ + Sbar₂) (Vbar₁ + Vbar₂) =
      E Ubar₁ Sbar₁ Vbar₁ + E Ubar₂ Sbar₂ Vbar₂ := by
    dsimp only [E]; rw [evdPseudoGrad_def, evdPseudoGrad_def, evdPseudoGrad_def]
    have hVtot : Vbar₁ + Vbar₂ + Wᵀ * (Ubar₁ + Ubar₂) =
        (Vbar₁ + Wᵀ * Ubar₁) + (Vbar₂ + Wᵀ * Ubar₂) := by rw [Matrix.mul_add]; abel
    rw [hVtot, Matrix.mul_add Vᵀ, transpose_add, Matrix.add_mul _ _ V, add_sub_add_comm,
      hadamard_add, smul_add, add_add_add_comm, Matrix.mul_add V, Matrix.add_mul _ _ Vᵀ]
  rw [svdPipelineLimitGrad_def, polarBackwardGrad_def]
  change (Ubar₁ + Ubar₂) * Vᵀ * H⁻¹ + (2 : ℝ) • (M * (V * (polarSumMask σ ⊙
      (Vᵀ * symmPart (E (Ubar₁ + Ubar₂) (Sbar₁ + Sbar₂) (Vbar₁ + Vbar₂) -
        Wᵀ * ((Ubar₁ + Ubar₂) * Vᵀ) * H⁻¹) * V)) * Vᵀ)) =
    (Ubar₁ * Vᵀ * H⁻¹ + (2 : ℝ) • (M * (V * (polarSumMask σ ⊙
      (Vᵀ * symmPart (E Ubar₁ Sbar₁ Vbar₁ - Wᵀ * (Ubar₁ * Vᵀ) * H⁻¹) * V)) * Vᵀ))) +
    (Ubar₂ * Vᵀ * H⁻¹ + (2 : ℝ) • (M * (V * (polarSumMask σ ⊙
      (Vᵀ * symmPart (E Ubar₂ Sbar₂ Vbar₂ - Wᵀ * (Ubar₂ * Vᵀ) * H⁻¹) * V)) * Vᵀ)))
  rw [hE, Matrix.add_mul Ubar₁ Ubar₂, Matrix.add_mul (Ubar₁ * Vᵀ), Matrix.mul_add Wᵀ,
    Matrix.add_mul _ _ H⁻¹, add_sub_add_comm, symmPart_add, Matrix.mul_add Vᵀ,
    Matrix.add_mul _ _ V, hadamard_add, Matrix.mul_add V, Matrix.add_mul _ _ Vᵀ, Matrix.mul_add M,
    smul_add]; abel

/-- `svdPipelineLimitGrad` is `ℝ`-homogeneous in `(Ubar, Sbar, Vbar)`. -/
theorem svdPipelineLimitGrad_smul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M U : Matrix m n ℝ) (σ : n → ℝ) (V : Matrix n n ℝ) (c : ℝ) (Ubar : Matrix m n ℝ)
    (Sbar Vbar : Matrix n n ℝ) :
    svdPipelineLimitGrad M U σ V (c • Ubar) (c • Sbar) (c • Vbar) =
      c • svdPipelineLimitGrad M U σ V Ubar Sbar Vbar := by
  simp only [svdPipelineLimitGrad_def, polarBackwardGrad_def, evdPseudoGrad_def, Matrix.smul_mul,
    Matrix.mul_smul, transpose_smul, ← smul_sub, symmPart_smul, hadamard_smul,
    smul_comm (1 / 2 : ℝ) c, smul_comm (2 : ℝ) c, ← smul_add]

/-- Master algebraic unification identity: at any full-rank thin SVD `M = U * diagonal σ * Vᵀ`
with `V ∈ orthogonalGroup n ℝ`, `∀ i, 0 < σ i`, and diagonal `Sbar`, `svdPipelineLimitGrad`
equals `svdFullRankBackwardGrad` plus
`U * (svdDegenerateZeroMask σ ⊙ ((2 : ℝ) • skewPart (Uᵀ * Ubar))) * Vᵀ`. -/
theorem svdPipelineLimitGrad_eq_svdFullRankBackwardGrad_add_degenerate {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq m] [DecidableEq n] {M U : Matrix m n ℝ} {σ : n → ℝ}
    {V : Matrix n n ℝ} (hV : V ∈ orthogonalGroup n ℝ) (hσ : ∀ i, 0 < σ i)
    (hM : M = U * diagonal σ * Vᵀ) (Ubar : Matrix m n ℝ) {Sbar : Matrix n n ℝ}
    (hSbar : Sbar.IsDiag) (Vbar : Matrix n n ℝ) :
    svdPipelineLimitGrad M U σ V Ubar Sbar Vbar =
      svdFullRankBackwardGrad U σ V Ubar Sbar Vbar +
        U * (svdDegenerateZeroMask σ ⊙ ((2 : ℝ) • skewPart (Uᵀ * Ubar))) * Vᵀ := by
  have hVVt := (mem_orthogonalGroup_iff n ℝ).mp hV
  have hVtV := (mem_orthogonalGroup_iff' n ℝ).mp hV
  let Dinv := diagonal fun i ↦ (σ i)⁻¹
  have hD_inv : diagonal σ * Dinv = 1 := by
    rw [diagonal_mul_diagonal]; ext i j; rcases eq_or_ne i j with rfl | h <;> simp [*, (hσ _).ne']
  have hH_inv : (V * diagonal σ * Vᵀ)⁻¹ = V * Dinv * Vᵀ := by
    have hmul : (V * diagonal σ * Vᵀ) * (V * Dinv * Vᵀ) = 1 := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Vᵀ V, hVtV, Matrix.one_mul,
        ← Matrix.mul_assoc (diagonal σ), hD_inv, Matrix.one_mul, hVVt]
    have hdet : IsUnit (V * diagonal σ * Vᵀ).det := isUnit_iff_ne_zero.mpr fun h0 ↦ by
      have hd := congrArg Matrix.det hmul; simp [det_mul, h0] at hd
    rw [← Matrix.mul_one (_⁻¹), ← hmul, ← Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.one_mul]
  let A := Uᵀ * Ubar; let B := Vᵀ * Vbar
  let M_evd := (1 / 2 : ℝ) • ((evdGapMask σ)ᵀ ⊙ ((A - Aᵀ) + (B - Bᵀ))) + Sbar
  have hHbar : evdPseudoGrad V σ (Vbar + (U * Vᵀ)ᵀ * Ubar) Sbar = V * M_evd * Vᵀ := by
    have h1 : Vᵀ * (Vbar + (U * Vᵀ)ᵀ * Ubar) = A + B := by
      simp only [Matrix.mul_add, transpose_mul, transpose_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc Vᵀ V, hVtV, Matrix.one_mul, A, B, add_comm]
    have h2 : (Vbar + (U * Vᵀ)ᵀ * Ubar)ᵀ * V = Aᵀ + Bᵀ := by
      rw [← transpose_transpose V, ← transpose_mul, transpose_transpose, h1, transpose_add]
    rw [evdPseudoGrad_def, h1, h2, show A + B - (Aᵀ + Bᵀ) = A - Aᵀ + (B - Bᵀ) by abel]
  have hWtWbarH : (U * Vᵀ)ᵀ * (Ubar * Vᵀ) * (V * diagonal σ * Vᵀ)⁻¹ = V * (A * Dinv) * Vᵀ := by
    rw [hH_inv]; simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᵀ V, hVtV, Matrix.one_mul]; simp only [A, Matrix.mul_assoc]
  have hsym_conj : Vᵀ * symmPart (V * M_evd * Vᵀ - V * (A * Dinv) * Vᵀ) * V =
      M_evd - symmPart (A * Dinv) := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← symmPart_orthogonal_conj,
      show Vᵀ * (V * (M_evd - A * Dinv) * Vᵀ) * V = M_evd - A * Dinv by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Vᵀ V, hVtV, Matrix.one_mul, Matrix.mul_one]]
    ext i j; have hK := congr_fun (congr_fun (transpose_evdGapMask σ) j) i
    simp only [Matrix.sub_apply, symmPart_apply, M_evd, Matrix.add_apply, Matrix.smul_apply,
      hadamard_apply, transpose_apply, Matrix.neg_apply] at hK ⊢
    rw [hK, hSbar.isSymm.apply i j]; ring
  have hWbar_term : (Ubar * Vᵀ) * (V * diagonal σ * Vᵀ)⁻¹ =
      (1 - U * Uᵀ) * Ubar * Dinv * Vᵀ + U * (A * Dinv) * Vᵀ := by
    rw [hH_inv]; simp only [A, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᵀ V, hVtV, Matrix.one_mul, sub_add_cancel]
  have hM_term : (2 : ℝ) • (M * (V * (polarSumMask σ ⊙
        (M_evd - symmPart (A * Dinv))) * Vᵀ)) =
      U * ((2 : ℝ) • (diagonal σ * (polarSumMask σ ⊙ (M_evd - symmPart (A * Dinv))))) * Vᵀ := by
    rw [hM]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Vᵀ V, hVtV, Matrix.one_mul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  let Rhs := (svdGapInvMask σ ⊙ (A - Aᵀ)) * diagonal σ + (1 : Matrix n n ℝ) ⊙ Sbar +
    diagonal σ * (svdGapInvMask σ ⊙ (B - Bᵀ)) + svdDegenerateZeroMask σ ⊙ ((2 : ℝ) • skewPart A)
  have hLR : A * Dinv + (2 : ℝ) • (diagonal σ * (polarSumMask σ ⊙
      (M_evd - symmPart (A * Dinv)))) = Rhs := by
    ext i j; have hpos_ij := add_pos (hσ i) (hσ j)
    have hσi := (hσ i).ne'; have hσj := (hσ j).ne'
    have hmask : polarSumMask σ i j = (σ i + σ j)⁻¹ := by
      rw [polarSumMask_apply, ite_eq_left_iff.mpr fun h ↦ (h hpos_ij).elim]
    simp only [Rhs, Dinv, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, mul_diagonal,
      diagonal_mul, hadamard_apply, hmask, symmPart_apply, M_evd, transpose_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp [svdGapInvMask_apply, skewPart_apply]; field_simp [hσi]; ring
    · by_cases hσij : σ i = σ j
      · simp [hσij, hσ j, two_mul, svdGapInvMask_apply, hSbar hij, skewPart_apply, hij]
        field_simp [hσj]; ring
      · have hji := Ne.symm hσij; have hsub := sub_ne_zero.mpr hji
        have hsq : σ j ^ 2 - σ i ^ 2 ≠ 0 := by
          rw [sq_sub_sq]; exact mul_ne_zero (by rw [add_comm]; exact hpos_ij.ne') hsub
        simp [hσij, hji, svdGapInvMask_apply, hsq, hSbar hij, hij]
        field_simp [hsub, hσi, hσj, hpos_ij.ne']; ring
  rw [svdPipelineLimitGrad_def, polarBackwardGrad_def, hHbar, hWtWbarH, hsym_conj, hWbar_term,
    hM_term, svdFullRankBackwardGrad_def, show Ubarᵀ * U = Aᵀ by simp [A],
    show Vbarᵀ * V = Bᵀ by simp [B], add_assoc, ← Matrix.add_mul, ← Matrix.mul_add, hLR]
  simp only [Rhs, Dinv, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel

/-- Unification with classical full-rank SVD differentiation
(`\label{cor:fullrank_svd_backward}`): when singular values are strictly positive and distinct
(`Function.Injective σ`), `svdPipelineLimitGrad` coincides with `svdFullRankBackwardGrad`. -/
theorem svdPipelineLimitGrad_eq_svdFullRankBackwardGrad_of_injective {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq m] [DecidableEq n] {M U : Matrix m n ℝ} {σ : n → ℝ}
    {V : Matrix n n ℝ} (hV : V ∈ orthogonalGroup n ℝ) (hσ : ∀ i, 0 < σ i)
    (hσ_inj : Function.Injective σ) (hM : M = U * diagonal σ * Vᵀ) (Ubar : Matrix m n ℝ)
    {Sbar : Matrix n n ℝ} (hSbar : Sbar.IsDiag) (Vbar : Matrix n n ℝ) :
    svdPipelineLimitGrad M U σ V Ubar Sbar Vbar =
      svdFullRankBackwardGrad U σ V Ubar Sbar Vbar := by
  rw [svdPipelineLimitGrad_eq_svdFullRankBackwardGrad_add_degenerate hV hσ hM Ubar hSbar Vbar]
  have hzero : svdDegenerateZeroMask σ ⊙ ((2 : ℝ) • skewPart (Uᵀ * Ubar)) = 0 := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [skewPart_apply]
    · rw [hadamard_apply, svdDegenerateZeroMask_apply_of_ne (hσ_inj.ne hij), zero_mul]; rfl
  rw [hzero, Matrix.mul_zero, Matrix.zero_mul, add_zero]

/-- Unification with degenerate minimum-norm SVD differentiation
(`\label{theorem:svd_degenerate}`): for square full-rank `M = U * diagonal σ * Vᵀ` with
`U, V ∈ orthogonalGroup n ℝ`, positive singular values, diagonal `Sbar`, and block gauge invariance
`∀ i j, σ i = σ j → skewPart (Uᵀ * Ubar + Vᵀ * Vbar) i j = 0`, `svdPipelineLimitGrad` coincides
identically with `svdDegenerateGrad`. -/
theorem svdPipelineLimitGrad_eq_svdDegenerateGrad_of_gauge_inv {n : Type*} [Fintype n]
    [DecidableEq n] {M U V : Matrix n n ℝ} {σ : n → ℝ} (hU : U ∈ orthogonalGroup n ℝ)
    (hV : V ∈ orthogonalGroup n ℝ) (hσ : ∀ i, 0 < σ i) (hM : M = U * diagonal σ * Vᵀ)
    (Ubar : Matrix n n ℝ) {Sbar : Matrix n n ℝ} (hSbar : Sbar.IsDiag) (Vbar : Matrix n n ℝ)
    (hgauge : ∀ i j, σ i = σ j → skewPart (Uᵀ * Ubar + Vᵀ * Vbar) i j = 0) :
    svdPipelineLimitGrad M U σ V Ubar Sbar Vbar = svdDegenerateGrad U σ V Ubar Sbar Vbar := by
  rw [svdPipelineLimitGrad_eq_svdFullRankBackwardGrad_add_degenerate hV hσ hM Ubar hSbar Vbar,
    svdFullRankBackwardGrad_def, svdDegenerateGrad_def,
    show 1 - U * Uᵀ = 0 from by rw [(mem_orthogonalGroup_iff n ℝ).mp hU, sub_self]]
  simp only [Matrix.zero_mul, add_zero]
  have hdiagS : (1 : Matrix n n ℝ) ⊙ Sbar = Sbar := by
    ext i j; rcases eq_or_ne i j with rfl | hij <;> [simp; simp [hij, hSbar hij]]
  have hdeg : svdDegenerateZeroMask σ ⊙ ((2 : ℝ) • skewPart (Uᵀ * Ubar)) =
      svdDegenerateZeroMask σ ⊙ skewPart (Uᵀ * Ubar - Vᵀ * Vbar) := by
    ext i j; by_cases hσij : σ i = σ j
    · have hg := hgauge i j hσij; simp only [skewPart_apply, Matrix.add_apply] at hg
      simp only [hadamard_apply, Matrix.smul_apply, skewPart_apply, Matrix.sub_apply, smul_eq_mul]
      congr 1; linarith
    · simp [hσij]
  rw [hdiagS, hdeg, Matrix.mul_assoc U _ (diagonal σ), Matrix.mul_assoc U (diagonal σ)]
  simp only [← Matrix.add_mul, ← Matrix.mul_add]; congr 2; ext i j
  simp only [Matrix.add_apply, hadamard_apply, mul_diagonal, diagonal_mul, transpose_mul,
    transpose_transpose]; ring

private theorem abs_entry_le_frobenius_norm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (i : m) (j : n) : |A i j| ≤ ‖A‖ := by
  refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_; rw [sq_abs, frobenius_norm_sq_eq_sum_sq]
  exact (Finset.single_le_sum (fun b _ ↦ sq_nonneg (A i b)) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg _) (Finset.mem_univ i))

private theorem frobenius_norm_hadamard_le {n : Type*} [Fintype n]
    {F A : Matrix n n ℝ} {C : ℝ} (hC : 0 ≤ C) (hF : ∀ i j, |F i j| ≤ C) :
    ‖F ⊙ A‖ ≤ C * ‖A‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg A))).mp ?_
  rw [frobenius_norm_sq_eq_sum_sq, mul_pow, frobenius_norm_sq_eq_sum_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_; rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ by
    rw [hadamard_apply, mul_pow, ← sq_abs (F i j)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hF i j) 2) (sq_nonneg _)

private theorem polarRegBackwardGrad_sub_right {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (M : Matrix m n ℝ) (V' : Matrix n n ℝ) (σ : n → ℝ)
    (Wbar₁ Wbar₂ : Matrix m n ℝ) (Hbar₁ Hbar₂ : Matrix n n ℝ) (ε : ℝ) :
    polarRegBackwardGrad M V' σ Wbar₁ Hbar₁ ε - polarRegBackwardGrad M V' σ Wbar₂ Hbar₂ ε =
      polarRegBackwardGrad M V' σ (Wbar₁ - Wbar₂) (Hbar₁ - Hbar₂) ε := by
  have hrhs : polarRegRhs M V' σ Wbar₁ Hbar₁ ε - polarRegRhs M V' σ Wbar₂ Hbar₂ ε =
      polarRegRhs M V' σ (Wbar₁ - Wbar₂) (Hbar₁ - Hbar₂) ε := by
    simp only [polarRegRhs_def, Matrix.mul_sub, Matrix.sub_mul]
    ext i j; simp only [Matrix.sub_apply, symmPart_apply]; ring
  have hhad (A B : Matrix n n ℝ) :
      polarRegSumMask σ ε ⊙ (A - B) = polarRegSumMask σ ε ⊙ A - polarRegSumMask σ ε ⊙ B := by
    ext i j; simp [mul_sub]
  simp only [polarRegBackwardGrad_def, polarRegLyapunovSol_def, ← hrhs]
  simp only [Matrix.sub_mul, Matrix.mul_sub, hhad, smul_sub]; abel

private theorem div_sq_add_le_inv {x d e : ℝ} (hd : 0 < d) (hxd : d ≤ x) (he : 0 < e) :
    x / (x ^ 2 + e) ≤ d⁻¹ :=
  have hx := lt_of_lt_of_le hd hxd
  ((div_le_div_of_nonneg_left hx.le (sq_pos_of_pos hx) (le_add_of_nonneg_right he.le)).trans_eq
    (by rw [sq, div_mul_eq_div_div, div_self hx.ne', one_div])).trans (inv_anti₀ hd hxd)

private theorem polarRegBackwardGrad_norm_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {M : Matrix m n ℝ} {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ {Mtilde : Matrix m n ℝ} {Vtilde : Matrix n n ℝ} {σtilde : n → ℝ} (ε : ℝ)
      (ΔW : Matrix m n ℝ) (ΔH : Matrix n n ℝ), 0 < ε → Vtilde ∈ orthogonalGroup n ℝ →
      (∀ i, δ / 2 ≤ σtilde i) → ‖Mtilde‖ ≤ ‖M‖ + 1 →
      ‖polarRegBackwardGrad Mtilde Vtilde σtilde ΔW ΔH ε‖ ≤ C * (‖ΔW‖ + ‖ΔH‖) := by
  set R0 := (2 / δ) * ‖(1 : Matrix n n ℝ)‖; set B0 := R0 ^ 2 * (‖M‖ + 1)
  refine ⟨R0 + 2 * (‖M‖ + 1) * δ⁻¹ * (1 + B0), fun {Mt Vt σt} ε ΔW ΔH hε hVe hσlb hMb ↦ ?_⟩
  have hα := Real.rpow_pos_of_pos hε (1 / 2 : ℝ); have hβ := Real.rpow_pos_of_pos hε (1 / 4 : ℝ)
  have hR : ‖polarRegInv Vt σt ε‖ ≤ R0 := by
    rw [polarRegInv_def, frobenius_norm_conj_orthogonal_right hVe,
      show diagonal (fun i ↦ σt i / (σt i ^ 2 + ε ^ (1 / 2 : ℝ))) =
        (Matrix.of fun i (_ : n) ↦ σt i / (σt i ^ 2 + ε ^ (1 / 2 : ℝ))) ⊙ 1 from by
        ext i j; by_cases hij : i = j <;> simp [hij]]
    refine frobenius_norm_hadamard_le (by positivity) fun i _ ↦ ?_
    have hs := lt_of_lt_of_le (half_pos hδ) (hσlb i)
    rw [of_apply, abs_of_nonneg (by positivity)]
    exact (div_sq_add_le_inv (half_pos hδ) (hσlb i) hα).trans_eq (inv_div _ _)
  have hB : ‖polarRegRhs Mt Vt σt ΔW ΔH ε‖ ≤ ‖ΔH‖ + B0 * ‖ΔW‖ := by
    rw [polarRegRhs_def]; refine (frobenius_norm_symmPart_le _).trans ((norm_sub_le _ _).trans ?_)
    have hMt : ‖Mtᵀ‖ ≤ ‖M‖ + 1 := by rwa [frobenius_norm_transpose]
    let R := polarRegInv Vt σt ε
    have hmul : ‖R * Mtᵀ * ΔW * R‖ ≤ ‖R‖ * ‖Mtᵀ‖ * ‖ΔW‖ * ‖R‖ :=
      (frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_right ((frobenius_norm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (frobenius_norm_mul _ _) (norm_nonneg _))) (norm_nonneg _))
    linarith [hmul.trans ((by gcongr : _ ≤ R0 * (‖M‖ + 1) * ‖ΔW‖ * R0).trans_eq
      (show R0 * (‖M‖ + 1) * ‖ΔW‖ * R0 = B0 * ‖ΔW‖ from by dsimp only [B0]; ring))]
  have hX : ‖polarRegLyapunovSol Vt σt (polarRegRhs Mt Vt σt ΔW ΔH ε) ε‖ ≤
      δ⁻¹ * (‖ΔH‖ + B0 * ‖ΔW‖) := by
    rw [polarRegLyapunovSol_def, frobenius_norm_conj_orthogonal_right hVe]
    refine (frobenius_norm_hadamard_le (C := δ⁻¹) (by positivity) fun i j ↦ ?_).trans (by
      rw [frobenius_norm_conj_orthogonal hVe]; exact mul_le_mul_of_nonneg_left hB (by positivity))
    have hs : δ ≤ σt i + σt j := by linarith [hσlb i, hσlb j]
    have hsp := lt_of_lt_of_le hδ hs
    rw [polarRegSumMask_apply, abs_of_nonneg (by positivity)]; exact div_sq_add_le_inv hδ hs hβ
  rw [polarRegBackwardGrad_def]
  have h1 : ‖ΔW * polarRegInv Vt σt ε‖ ≤ R0 * ‖ΔW‖ := (frobenius_norm_mul _ _).trans
    ((mul_le_mul_of_nonneg_left hR (norm_nonneg _)).trans_eq (mul_comm _ _))
  have h2 : ‖(2 : ℝ) • (Mt * polarRegLyapunovSol Vt σt (polarRegRhs Mt Vt σt ΔW ΔH ε) ε)‖ ≤
      2 * (‖M‖ + 1) * (δ⁻¹ * (‖ΔH‖ + B0 * ‖ΔW‖)) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((frobenius_norm_mul _ _).trans (mul_le_mul hMb hX (norm_nonneg _) (by positivity)))
      (by positivity)
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  have h_eq : (R0 + 2 * (‖M‖ + 1) * δ⁻¹ * (1 + B0)) * (‖ΔW‖ + ‖ΔH‖) =
      R0 * ‖ΔW‖ + 2 * (‖M‖ + 1) * (δ⁻¹ * (‖ΔH‖ + B0 * ‖ΔW‖)) +
      (R0 * ‖ΔH‖ + 2 * (‖M‖ + 1) * δ⁻¹ * ‖ΔW‖ + 2 * (‖M‖ + 1) * δ⁻¹ * B0 * ‖ΔH‖) := by ring
  linarith [show 0 ≤ R0 * ‖ΔH‖ + 2 * (‖M‖ + 1) * δ⁻¹ * ‖ΔW‖ +
    2 * (‖M‖ + 1) * δ⁻¹ * B0 * ‖ΔH‖ by positivity]

private theorem tendsto_mat_mul {p q r : Type*} [Fintype q]
    {α : Type*} {l : Filter α} {A : α → Matrix p q ℝ} {B : α → Matrix q r ℝ}
    {A₀ : Matrix p q ℝ} {B₀ : Matrix q r ℝ} (hA : Tendsto A l (𝓝 A₀)) (hB : Tendsto B l (𝓝 B₀)) :
    Tendsto (fun x ↦ A x * B x) l (𝓝 (A₀ * B₀)) :=
  ((continuous_fst.matrix_mul continuous_snd).tendsto (A₀, B₀)).comp (hA.prodMk_nhds hB)

private theorem isOrthonormalCols_transpose_of_orth {n : Type*} [Fintype n] [DecidableEq n]
    {V : Matrix n n ℝ} (hV : V ∈ orthogonalGroup n ℝ) : Vᵀ.IsOrthonormalCols :=
  isOrthonormalCols_iff.mpr <| by
    rw [transpose_transpose]; exact (mem_orthogonalGroup_iff n ℝ).mp hV

/-- Perturbed $\varepsilon \to 0^+$ convergence theorem for Algorithm 4 (`svdPipelineGrad`): for
any full-column-rank thin SVD `M = U * diagonal σ * Vᵀ` (`∀ i, 0 < σ i`) and any perturbation
family `(Mtilde ε, Utilde ε, σtilde ε, Vtilde ε)` satisfying `‖M - Mtilde ε‖ ≤ ε`, orthonormal thin
SVD at `ε`, `Utilde ε → U`, and `Vtilde ε → V` as `ε → 0⁺`, `svdPipelineGrad` converges to
`svdPipelineLimitGrad M U σ V Ubar Sbar Vbar`. -/
theorem tendsto_svdPipelineGrad_perturbed_nhdsGT_zero {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {M U : Matrix m n ℝ} {V : Matrix n n ℝ} {σ : n → ℝ}
    (hU : U.IsOrthonormalCols) (hV : V ∈ orthogonalGroup n ℝ) (hσ : ∀ i, 0 < σ i)
    (hM : M = U * diagonal σ * Vᵀ) (Ubar : Matrix m n ℝ) (Sbar Vbar : Matrix n n ℝ)
    {Mtilde Utilde : ℝ → Matrix m n ℝ} {Vtilde : ℝ → Matrix n n ℝ} {σtilde : ℝ → n → ℝ}
    (hpert : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖M - Mtilde ε‖ ≤ ε ∧ (Utilde ε).IsOrthonormalCols ∧ Vtilde ε ∈ orthogonalGroup n ℝ ∧
      (∀ i, 0 ≤ σtilde ε i) ∧ Mtilde ε = Utilde ε * diagonal (σtilde ε) * (Vtilde ε)ᵀ)
    (hU_lim : Tendsto Utilde (𝓝[>] 0) (𝓝 U))
    (hV_lim : Tendsto Vtilde (𝓝[>] 0) (𝓝 V)) :
    Tendsto (fun ε ↦ svdPipelineGrad (Mtilde ε) (Utilde ε) (σtilde ε) (Vtilde ε) Ubar Sbar Vbar ε)
      (𝓝[>] 0) (𝓝 (svdPipelineLimitGrad M U σ V Ubar Sbar Vbar)) := by
  by_cases hne : Nonempty n
  · let Wbar₀ := Ubar * Vᵀ; let Vtot₀ := Vbar + (U * Vᵀ)ᵀ * Ubar
    let Hbar₀ := evdPseudoGrad V σ Vtot₀ Sbar
    let Htilde' (ε : ℝ) := evdRegGrad (Vtilde ε) (σtilde ε)
      (Vbar + (Utilde ε * (Vtilde ε)ᵀ)ᵀ * Ubar) Sbar (ε ^ (1 / 2 : ℝ))
    have hpol := isRightPolarDecomp_of_thin_svd hU hV (fun i ↦ (hσ i).le) hM
    have hrank : M.rank = Fintype.card n := (posDef_polarSymmFactor_iff_rank_eq_card M).mp <| by
      rw [polarSymmFactor_eq_of_thin_svd hU hV (fun i ↦ (hσ i).le) hM]
      exact (orthogonal_conj_right_posDef_iff hV).mpr (posDef_diagonal_iff.mpr hσ)
    have hpolar_lim := tendsto_polarRegBackwardGrad_perturbed_nhdsGT_zero hrank hpol hV rfl Wbar₀
      Hbar₀ (Wtilde := fun ε ↦ Utilde ε * (Vtilde ε)ᵀ)
      (Htilde := fun ε ↦ Vtilde ε * diagonal (σtilde ε) * (Vtilde ε)ᵀ) <|
      hpert.mono fun ε ⟨hMe, hUe, hVe, hσe, hMe_eq⟩ ↦
        ⟨hMe, isRightPolarDecomp_of_thin_svd hUe hVe hσe hMe_eq, hVe, rfl⟩
    have hVt_lim : Tendsto (fun ε ↦ (Vtilde ε)ᵀ) (𝓝[>] 0) (𝓝 Vᵀ) :=
      continuous_id.matrix_transpose.continuousAt.tendsto.comp hV_lim
    have hσ_rate : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, |σ i - σtilde ε i| ≤ 2 * Real.sqrt 2 * ε := by
      have hQ_lim : Tendsto (fun ε ↦ Vᵀ * Vtilde ε) (𝓝[>] 0) (𝓝 (1 : Matrix n n ℝ)) := by
        simpa only [(mem_orthogonalGroup_iff' n ℝ).mp hV] using
          tendsto_mat_mul (tendsto_const_nhds (x := Vᵀ)) hV_lim
      have hQ_diag : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i : n, (1 / 2 : ℝ) ≤ (Vᵀ * Vtilde ε) i i :=
        eventually_all.mpr fun i ↦ by
          have hQii : Tendsto (fun ε ↦ (Vᵀ * Vtilde ε) i i) (𝓝[>] 0) (𝓝 1) := by
            simpa only [Function.comp_def, Matrix.one_apply_eq] using
              ((contDiff_mat_entry i i).continuous.tendsto (1 : Matrix n n ℝ)).comp hQ_lim
          exact hQii.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
      filter_upwards [hpert, hQ_diag] with ε ⟨hMe, hUe, hVe, hσe, hMe_eq⟩ hQi i
      let Q := Vᵀ * Vtilde ε; let D := diagonal σ * Q - Q * diagonal (σtilde ε)
      have hconj : Vᵀ * (V * diagonal σ * Vᵀ - Vtilde ε * diagonal (σtilde ε) * (Vtilde ε)ᵀ) *
          ((Vtilde ε)ᵀ)ᵀ = D := by
        simp only [D, Q, transpose_transpose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Vᵀ V, (mem_orthogonalGroup_iff' n ℝ).mp hV, Matrix.one_mul,
          (mem_orthogonalGroup_iff' n ℝ).mp hVe, Matrix.mul_one]
      have hnorm : ‖D‖ ≤ Real.sqrt 2 * ε := by
        rw [← hconj, (isOrthonormalCols_transpose_of_orth hVe).frobenius_norm_mul_transpose_right,
          (isOrthonormalCols_transpose_of_orth hV).frobenius_norm_mul_left_eq]
        exact (polarSymmFactor_perturbation_le hpol
          (isRightPolarDecomp_of_thin_svd hUe hVe hσe hMe_eq) hMe).2
      have hent := abs_entry_le_frobenius_norm D i i
      rw [show D i i = (σ i - σtilde ε i) * Q i i by simp [D, diagonal_mul, mul_diagonal]; ring,
        abs_mul, abs_of_pos (show (0 : ℝ) < Q i i by linarith [hQi i])] at hent
      linarith [(mul_le_mul_of_nonneg_left (hQi i) (abs_nonneg _)).trans (hent.trans hnorm)]
    let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty σ
    have hδ : 0 < δ := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hσ i
    have hrpow_half : Tendsto (fun ε : ℝ ↦ ε ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow] using (Real.continuousAt_rpow_const 0 (1 / 2 : ℝ)
        (Or.inr (by norm_num))).tendsto.mono_left nhdsWithin_le_nhds
    have hlin : Tendsto (fun ε : ℝ ↦ 2 * Real.sqrt 2 * ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_id.const_mul (2 * Real.sqrt 2)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    have hσ_lim (k : n) : Tendsto (fun ε ↦ σtilde ε k) (𝓝[>] 0) (𝓝 (σ k)) :=
      Metric.tendsto_nhds.mpr fun γ hγ ↦ by
        filter_upwards [hσ_rate, hlin.eventually (gt_mem_nhds hγ)] with ε hσr hlt
        rw [Real.dist_eq, abs_sub_comm]; exact (hσr k).trans_lt hlt
    have hWbar_lim : Tendsto (fun ε ↦ Ubar * (Vtilde ε)ᵀ) (𝓝[>] 0) (𝓝 Wbar₀) :=
      tendsto_mat_mul tendsto_const_nhds hVt_lim
    have hVtot_lim : Tendsto (fun ε ↦ Vbar + (Utilde ε * (Vtilde ε)ᵀ)ᵀ * Ubar) (𝓝[>] 0)
        (𝓝 Vtot₀) := tendsto_const_nhds.add (tendsto_mat_mul
      (continuous_id.matrix_transpose.continuousAt.tendsto.comp (tendsto_mat_mul hU_lim hVt_lim))
      tendsto_const_nhds)
    have hK_lim : Tendsto (fun ε ↦ evdRegGapMask (σtilde ε) (ε ^ (1 / 2 : ℝ)))
        (𝓝[>] 0) (𝓝 (evdGapMask σ)) := by
      refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
      by_cases hσij : σ i = σ j
      · rw [evdGapMask_apply_of_eq hσij]; refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
          squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
            (by simpa using hrpow_half.const_mul (4 * Real.sqrt 2))
        filter_upwards [self_mem_nhdsWithin, hσ_rate] with ε (hε : 0 < ε) hσr
        have hdiff : |σtilde ε i - σtilde ε j| ≤ 4 * Real.sqrt 2 * ε := by
          rw [show σtilde ε i - σtilde ε j = (σ i - σtilde ε j) - (σ i - σtilde ε i) by ring]
          exact (abs_sub _ _).trans (by linarith [hσij ▸ hσr j, hσr i])
        have hα := Real.rpow_pos_of_pos hε (1 / 2 : ℝ)
        have hden : ε ^ (1 / 2 : ℝ) ≤ (σtilde ε i - σtilde ε j) ^ 2 + ε ^ (1 / 2 : ℝ) :=
          le_add_of_nonneg_left (sq_nonneg _)
        rw [Real.norm_eq_abs, evdRegGapMask_apply, abs_div, abs_of_pos (lt_of_lt_of_le hα hden)]
        exact (div_le_div₀ (by positivity) hdiff hα hden).trans_eq <| by
          rw [div_eq_iff hα.ne', mul_assoc, mul_assoc, ← Real.rpow_add hε]; norm_num; ring
      · rw [evdGapMask_apply_of_ne hσij]; have hsub : σ i - σ j ≠ 0 := sub_ne_zero.mpr hσij
        have hdiv : Tendsto (fun ε ↦ (σtilde ε i - σtilde ε j) /
            ((σtilde ε i - σtilde ε j) ^ 2 + ε ^ (1 / 2 : ℝ))) (𝓝[>] 0)
            (𝓝 ((σ i - σ j) / ((σ i - σ j) ^ 2 + 0))) :=
          ((hσ_lim i).sub (hσ_lim j)).div ((((hσ_lim i).sub (hσ_lim j)).pow 2).add hrpow_half)
            (by rw [add_zero]; exact pow_ne_zero 2 hsub)
        rw [add_zero, sq, div_mul_eq_div_div, div_self hsub, one_div (σ i - σ j)] at hdiv
        simpa only [evdRegGapMask_apply] using hdiv
    have hHbar_lim : Tendsto Htilde' (𝓝[>] 0) (𝓝 Hbar₀) := by
      simp_rw [Htilde', evdRegGrad_def]
      have hKt := continuous_id.matrix_transpose.continuousAt.tendsto.comp hK_lim
      have hB := (tendsto_mat_mul hVt_lim hVtot_lim).sub
        (tendsto_mat_mul (continuous_id.matrix_transpose.continuousAt.tendsto.comp hVtot_lim)
          hV_lim)
      have hHad := tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
        (((contDiff_mat_entry i j).continuous.tendsto _).comp hKt).mul
          (((contDiff_mat_entry i j).continuous.tendsto _).comp hB)
      exact tendsto_mat_mul
        (tendsto_mat_mul hV_lim ((hHad.const_smul (1 / 2 : ℝ)).add tendsto_const_nhds)) hVt_lim
    obtain ⟨C, hC⟩ := polarRegBackwardGrad_norm_le (M := M) hδ
    have hσ_lb : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, δ / 2 ≤ σtilde ε i := by
      filter_upwards [hσ_rate, hlin.eventually ((gt_mem_nhds (half_pos hδ)).mono fun _ h ↦ h.le)]
        with ε hσr hle i
      linarith [(abs_le.mp (hσr i)).2, Finset.inf'_le σ (Finset.mem_univ i)]
    have hM_bound : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖Mtilde ε‖ ≤ ‖M‖ + 1 := by
      filter_upwards [hpert, Ioo_mem_nhdsGT one_pos] with ε ⟨hMe, _⟩ ⟨_, hε1⟩
      linarith [show ‖Mtilde ε‖ ≤ ‖M‖ + ‖M - Mtilde ε‖ by
        simpa only [sub_sub_cancel] using norm_sub_le M (M - Mtilde ε)]
    have hdiff_lim : Tendsto (fun ε ↦ polarRegBackwardGrad (Mtilde ε) (Vtilde ε) (σtilde ε)
        (Ubar * (Vtilde ε)ᵀ - Wbar₀) (Htilde' ε - Hbar₀) ε) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa only [sub_self, norm_zero, add_zero, mul_zero] using
          (((hWbar_lim.sub (tendsto_const_nhds (x := Wbar₀))).norm).add
            ((hHbar_lim.sub (tendsto_const_nhds (x := Hbar₀))).norm)).const_mul C)
      filter_upwards [self_mem_nhdsWithin, hpert, hσ_lb, hM_bound] with ε hε ⟨_, _, hVe, _⟩
        hσlb hMb
      exact hC ε _ _ hε hVe hσlb hMb
    have hsum := hdiff_lim.add hpolar_lim; rw [zero_add] at hsum; refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [svdPipelineGrad_eq_polarRegBackwardGrad _ _ _ _ _ _ _ hε,
      ← polarRegBackwardGrad_sub_right (Mtilde ε) (Vtilde ε) (σtilde ε)
        (Ubar * (Vtilde ε)ᵀ) Wbar₀ (Htilde' ε) Hbar₀ ε, sub_add_cancel]
  · rw [not_nonempty_iff] at hne
    exact tendsto_const_nhds.congr fun _ ↦ Matrix.ext fun _ j ↦ isEmptyElim j

/-- Unperturbed $\varepsilon \to 0^+$ convergence of Algorithm 4 (`svdPipelineGrad`) to
`svdPipelineLimitGrad` at any full-column-rank thin SVD `M = U * diagonal σ * Vᵀ` with
`∀ i, 0 < σ i`. -/
theorem tendsto_svdPipelineGrad_nhdsGT_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M U : Matrix m n ℝ} {V : Matrix n n ℝ} {σ : n → ℝ} (hU : U.IsOrthonormalCols)
    (hV : V ∈ orthogonalGroup n ℝ) (hσ : ∀ i, 0 < σ i) (hM : M = U * diagonal σ * Vᵀ)
    (Ubar : Matrix m n ℝ) (Sbar Vbar : Matrix n n ℝ) :
    Tendsto (fun ε ↦ svdPipelineGrad M U σ V Ubar Sbar Vbar ε)
      (𝓝[>] 0) (𝓝 (svdPipelineLimitGrad M U σ V Ubar Sbar Vbar)) :=
  tendsto_svdPipelineGrad_perturbed_nhdsGT_zero hU hV hσ hM Ubar Sbar Vbar
    (Mtilde := fun _ ↦ M) (Utilde := fun _ ↦ U) (Vtilde := fun _ ↦ V) (σtilde := fun _ ↦ σ)
    (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun _ (hε : 0 < _) ↦
      ⟨by rw [sub_self, norm_zero]; exact hε.le, hU, hV, fun i ↦ (hσ i).le, hM⟩))
    tendsto_const_nhds tendsto_const_nhds

/-- Convergence of Algorithm 4 (`svdPipelineGrad`) as `ε → 0⁺` to `svdFullRankBackwardGrad` when
singular values are strictly positive and distinct (`Function.Injective σ`) and `Sbar.IsDiag`. -/
theorem tendsto_svdPipelineGrad_eq_svdFullRankBackwardGrad_nhdsGT_zero {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq m] [DecidableEq n] {M U : Matrix m n ℝ} {V : Matrix n n ℝ}
    {σ : n → ℝ} (hU : U.IsOrthonormalCols) (hV : V ∈ orthogonalGroup n ℝ) (hσ : ∀ i, 0 < σ i)
    (hσ_inj : Function.Injective σ) (hM : M = U * diagonal σ * Vᵀ) (Ubar : Matrix m n ℝ)
    {Sbar : Matrix n n ℝ} (hSbar : Sbar.IsDiag) (Vbar : Matrix n n ℝ) :
    Tendsto (fun ε ↦ svdPipelineGrad M U σ V Ubar Sbar Vbar ε)
      (𝓝[>] 0) (𝓝 (svdFullRankBackwardGrad U σ V Ubar Sbar Vbar)) :=
  svdPipelineLimitGrad_eq_svdFullRankBackwardGrad_of_injective hV hσ hσ_inj hM Ubar hSbar Vbar ▸
    tendsto_svdPipelineGrad_nhdsGT_zero hU hV hσ hM Ubar Sbar Vbar

/-- Convergence of Algorithm 4 (`svdPipelineGrad`) as `ε → 0⁺` to `svdDegenerateGrad` when
`U, V ∈ orthogonalGroup n ℝ`, `∀ i, 0 < σ i`, `Sbar.IsDiag`, and gauge invariance holds on equal
singular value blocks. -/
theorem tendsto_svdPipelineGrad_eq_svdDegenerateGrad_nhdsGT_zero {n : Type*} [Fintype n]
    [DecidableEq n] {M U V : Matrix n n ℝ} {σ : n → ℝ} (hU : U ∈ orthogonalGroup n ℝ)
    (hV : V ∈ orthogonalGroup n ℝ) (hσ : ∀ i, 0 < σ i) (hM : M = U * diagonal σ * Vᵀ)
    (Ubar : Matrix n n ℝ) {Sbar : Matrix n n ℝ} (hSbar : Sbar.IsDiag) (Vbar : Matrix n n ℝ)
    (hgauge : ∀ i j, σ i = σ j → skewPart (Uᵀ * Ubar + Vᵀ * Vbar) i j = 0) :
    Tendsto (fun ε ↦ svdPipelineGrad M U σ V Ubar Sbar Vbar ε)
      (𝓝[>] 0) (𝓝 (svdDegenerateGrad U σ V Ubar Sbar Vbar)) :=
  svdPipelineLimitGrad_eq_svdDegenerateGrad_of_gauge_inv hU hV hσ hM Ubar hSbar Vbar hgauge ▸
    tendsto_svdPipelineGrad_nhdsGT_zero
      (isOrthonormalCols_iff.mpr ((mem_orthogonalGroup_iff' n ℝ).mp hU)) hV hσ hM Ubar Sbar Vbar

/-- Exact $\varepsilon \to 0^+$ limit operator of `svdPipelineGrad` for general nonnegative singular
values `0 ≤ σ i`, covering rank-deficient inputs (`\label{alg:svd_pipeline}`,
`appendix.tex:1525-1526`). Replaces $R_\varepsilon = V \mathrm{diag}(\sigma_i / (\sigma_i^2 +
\varepsilon^{1/2})) V^\top$ with $R_0 = V \mathrm{diag}(\mathbf{1}_{\sigma_i > 0} \sigma_i^{-1})
V^\top$ (equal to `(V * diagonal σ * Vᵀ).pinv` when `V ∈ orthogonalGroup n ℝ`). -/
noncomputable def svdPipelineRankDefLimitGrad {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (M U : Matrix m n ℝ) (σ : n → ℝ) (V : Matrix n n ℝ)
    (Ubar : Matrix m n ℝ) (Sbar Vbar : Matrix n n ℝ) : Matrix m n ℝ :=
  let W := U * Vᵀ; let Wbar := Ubar * Vᵀ; let Vtot := Vbar + Wᵀ * Ubar
  let R₀ := V * diagonal (fun i ↦ if 0 < σ i then (σ i)⁻¹ else 0) * Vᵀ
  let Hbar := evdPseudoGrad V σ Vtot Sbar
  let C₀ := symmPart (Hbar - R₀ * Mᵀ * Wbar * R₀)
  let X₀ := V * (polarSumMask σ ⊙ (Vᵀ * C₀ * V)) * Vᵀ
  Wbar * R₀ + (2 : ℝ) • (M * X₀)

/-- Definitional expansion of `svdPipelineRankDefLimitGrad`. -/
theorem svdPipelineRankDefLimitGrad_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M U : Matrix m n ℝ) (σ : n → ℝ) (V : Matrix n n ℝ) (Ubar : Matrix m n ℝ)
    (Sbar Vbar : Matrix n n ℝ) :
    svdPipelineRankDefLimitGrad M U σ V Ubar Sbar Vbar =
      let W := U * Vᵀ; let Wbar := Ubar * Vᵀ; let Vtot := Vbar + Wᵀ * Ubar
      let R₀ := V * diagonal (fun i ↦ if 0 < σ i then (σ i)⁻¹ else 0) * Vᵀ
      let Hbar := evdPseudoGrad V σ Vtot Sbar
      let C₀ := symmPart (Hbar - R₀ * Mᵀ * Wbar * R₀)
      let X₀ := V * (polarSumMask σ ⊙ (Vᵀ * C₀ * V)) * Vᵀ
      Wbar * R₀ + (2 : ℝ) • (M * X₀) := by rfl

/-- `svdPipelineRankDefLimitGrad` vanishes when all incoming sensitivities are `0`. -/
@[simp, grind =] theorem svdPipelineRankDefLimitGrad_zero {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (M U : Matrix m n ℝ) (σ : n → ℝ) (V : Matrix n n ℝ) :
    svdPipelineRankDefLimitGrad M U σ V 0 0 0 = 0 := by
  simp [svdPipelineRankDefLimitGrad_def, evdPseudoGrad_def]

/-- `svdPipelineRankDefLimitGrad` is additive in `(Ubar, Sbar, Vbar)`. -/
theorem svdPipelineRankDefLimitGrad_add {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M U : Matrix m n ℝ) (σ : n → ℝ) (V : Matrix n n ℝ) (Ubar₁ Ubar₂ : Matrix m n ℝ)
    (Sbar₁ Sbar₂ Vbar₁ Vbar₂ : Matrix n n ℝ) :
    svdPipelineRankDefLimitGrad M U σ V (Ubar₁ + Ubar₂) (Sbar₁ + Sbar₂) (Vbar₁ + Vbar₂) =
      svdPipelineRankDefLimitGrad M U σ V Ubar₁ Sbar₁ Vbar₁ +
        svdPipelineRankDefLimitGrad M U σ V Ubar₂ Sbar₂ Vbar₂ := by
  let W := U * Vᵀ
  let R₀ := V * diagonal (fun i ↦ if 0 < σ i then (σ i)⁻¹ else 0) * Vᵀ
  let E (Ub : Matrix m n ℝ) (Sb Vb : Matrix n n ℝ) : Matrix n n ℝ :=
    evdPseudoGrad V σ (Vb + Wᵀ * Ub) Sb
  have hE : E (Ubar₁ + Ubar₂) (Sbar₁ + Sbar₂) (Vbar₁ + Vbar₂) =
      E Ubar₁ Sbar₁ Vbar₁ + E Ubar₂ Sbar₂ Vbar₂ := by
    dsimp only [E]; rw [evdPseudoGrad_def, evdPseudoGrad_def, evdPseudoGrad_def]
    have hVtot : Vbar₁ + Vbar₂ + Wᵀ * (Ubar₁ + Ubar₂) =
        (Vbar₁ + Wᵀ * Ubar₁) + (Vbar₂ + Wᵀ * Ubar₂) := by rw [Matrix.mul_add]; abel
    rw [hVtot, Matrix.mul_add Vᵀ, transpose_add, Matrix.add_mul _ _ V, add_sub_add_comm,
      hadamard_add, smul_add, add_add_add_comm, Matrix.mul_add V, Matrix.add_mul _ _ Vᵀ]
  rw [svdPipelineRankDefLimitGrad_def]
  change (Ubar₁ + Ubar₂) * Vᵀ * R₀ + (2 : ℝ) • (M * (V * (polarSumMask σ ⊙
      (Vᵀ * symmPart (E (Ubar₁ + Ubar₂) (Sbar₁ + Sbar₂) (Vbar₁ + Vbar₂) -
        R₀ * Mᵀ * ((Ubar₁ + Ubar₂) * Vᵀ) * R₀) * V)) * Vᵀ)) =
    (Ubar₁ * Vᵀ * R₀ + (2 : ℝ) • (M * (V * (polarSumMask σ ⊙
      (Vᵀ * symmPart (E Ubar₁ Sbar₁ Vbar₁ - R₀ * Mᵀ * (Ubar₁ * Vᵀ) * R₀) * V)) * Vᵀ))) +
    (Ubar₂ * Vᵀ * R₀ + (2 : ℝ) • (M * (V * (polarSumMask σ ⊙
      (Vᵀ * symmPart (E Ubar₂ Sbar₂ Vbar₂ - R₀ * Mᵀ * (Ubar₂ * Vᵀ) * R₀) * V)) * Vᵀ)))
  rw [hE, Matrix.add_mul Ubar₁ Ubar₂, Matrix.add_mul (Ubar₁ * Vᵀ), Matrix.mul_add (R₀ * Mᵀ),
    Matrix.add_mul _ _ R₀, add_sub_add_comm, symmPart_add, Matrix.mul_add Vᵀ,
    Matrix.add_mul _ _ V, hadamard_add, Matrix.mul_add V, Matrix.add_mul _ _ Vᵀ, Matrix.mul_add M,
    smul_add]; abel

/-- `svdPipelineRankDefLimitGrad` is `ℝ`-homogeneous in `(Ubar, Sbar, Vbar)`. -/
theorem svdPipelineRankDefLimitGrad_smul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M U : Matrix m n ℝ) (σ : n → ℝ) (V : Matrix n n ℝ) (c : ℝ) (Ubar : Matrix m n ℝ)
    (Sbar Vbar : Matrix n n ℝ) :
    svdPipelineRankDefLimitGrad M U σ V (c • Ubar) (c • Sbar) (c • Vbar) =
      c • svdPipelineRankDefLimitGrad M U σ V Ubar Sbar Vbar := by
  simp only [svdPipelineRankDefLimitGrad_def, evdPseudoGrad_def, Matrix.smul_mul, Matrix.mul_smul,
    transpose_smul, ← smul_sub, symmPart_smul, hadamard_smul, smul_comm (1 / 2 : ℝ) c,
    smul_comm (2 : ℝ) c, ← smul_add]

/-- Moore–Penrose pseudoinverse of `V * diagonal σ * Vᵀ` for `V ∈ orthogonalGroup n ℝ` and
`∀ i, 0 ≤ σ i`: `(V * diagonal σ * Vᵀ).pinv = V * diagonal (fun i ↦ if 0 < σ i then (σ i)⁻¹
else 0) * Vᵀ`. -/
theorem pinv_conj_diagonal_of_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {V : Matrix n n ℝ} (hV : V ∈ orthogonalGroup n ℝ) {σ : n → ℝ} (hσ : ∀ i, 0 ≤ σ i) :
    (V * diagonal σ * Vᵀ).pinv =
      V * diagonal (fun i ↦ if 0 < σ i then (σ i)⁻¹ else 0) * Vᵀ := by
  have hV' : V.IsOrthonormalCols :=
    isOrthonormalCols_iff.mpr ((mem_orthogonalGroup_iff' n ℝ).mp hV)
  rw [pinv_eq_of_thin_svd hV' hV rfl, show (fun i ↦ (σ i)⁻¹) =
      (fun i ↦ if 0 < σ i then (σ i)⁻¹ else 0) from funext fun i ↦ by
    by_cases hi : 0 < σ i
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hi).elim]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hi h).elim, le_antisymm (not_lt.mp hi) (hσ i),
        _root_.inv_zero]]

/-- Whenever `V ∈ orthogonalGroup n ℝ` and `∀ i, 0 ≤ σ i`, `svdPipelineRankDefLimitGrad` expresses
the regularized limit directly using the Moore–Penrose pseudoinverse
`Hpinv = (V * diagonal σ * Vᵀ).pinv`. -/
theorem svdPipelineRankDefLimitGrad_eq_pinv {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M U : Matrix m n ℝ) {σ : n → ℝ} {V : Matrix n n ℝ} (hV : V ∈ orthogonalGroup n ℝ)
    (hσ : ∀ i, 0 ≤ σ i) (Ubar : Matrix m n ℝ) (Sbar Vbar : Matrix n n ℝ) :
    svdPipelineRankDefLimitGrad M U σ V Ubar Sbar Vbar =
      let W := U * Vᵀ; let Wbar := Ubar * Vᵀ; let Vtot := Vbar + Wᵀ * Ubar
      let Hpinv := (V * diagonal σ * Vᵀ).pinv
      let Hbar := evdPseudoGrad V σ Vtot Sbar
      let C₀ := symmPart (Hbar - Hpinv * Mᵀ * Wbar * Hpinv)
      let X₀ := V * (polarSumMask σ ⊙ (Vᵀ * C₀ * V)) * Vᵀ
      Wbar * Hpinv + (2 : ℝ) • (M * X₀) := by
  rw [svdPipelineRankDefLimitGrad_def, pinv_conj_diagonal_of_nonneg hV hσ]

/-- Compatibility with the full-rank limit: when `V ∈ orthogonalGroup n ℝ`, `∀ i, 0 < σ i`, and
`M = U * diagonal σ * Vᵀ`, `svdPipelineRankDefLimitGrad` coincides identically with
`svdPipelineLimitGrad`. -/
theorem svdPipelineRankDefLimitGrad_eq_svdPipelineLimitGrad {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {M U : Matrix m n ℝ} {σ : n → ℝ} {V : Matrix n n ℝ}
    (hV : V ∈ orthogonalGroup n ℝ) (hσ : ∀ i, 0 < σ i) (hM : M = U * diagonal σ * Vᵀ)
    (Ubar : Matrix m n ℝ) (Sbar Vbar : Matrix n n ℝ) :
    svdPipelineRankDefLimitGrad M U σ V Ubar Sbar Vbar =
      svdPipelineLimitGrad M U σ V Ubar Sbar Vbar := by
  have hVVt : V * Vᵀ = 1 := (mem_orthogonalGroup_iff n ℝ).mp hV
  have hVtV : Vᵀ * V = 1 := (mem_orthogonalGroup_iff' n ℝ).mp hV
  let Dinv := diagonal fun i ↦ (σ i)⁻¹
  have hD_inv : diagonal σ * Dinv = 1 := by
    rw [diagonal_mul_diagonal]; ext i j; rcases eq_or_ne i j with rfl | h <;> simp [*, (hσ _).ne']
  have hH_inv : (V * diagonal σ * Vᵀ)⁻¹ = V * Dinv * Vᵀ := by
    have hmul : (V * diagonal σ * Vᵀ) * (V * Dinv * Vᵀ) = 1 := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Vᵀ V, hVtV, Matrix.one_mul,
        ← Matrix.mul_assoc (diagonal σ), hD_inv, Matrix.one_mul, hVVt]
    have hdet : IsUnit (V * diagonal σ * Vᵀ).det := isUnit_iff_ne_zero.mpr fun h0 ↦ by
      have hd := congrArg Matrix.det hmul; simp [det_mul, h0] at hd
    rw [← Matrix.mul_one (_⁻¹), ← hmul, ← Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.one_mul]
  have hR₀ : V * diagonal (fun i ↦ if 0 < σ i then (σ i)⁻¹ else 0) * Vᵀ =
      (V * diagonal σ * Vᵀ)⁻¹ := by
    rw [hH_inv, show (fun i ↦ if 0 < σ i then (σ i)⁻¹ else 0) = (fun i ↦ (σ i)⁻¹) from
      funext fun i ↦ ite_eq_left_iff.mpr fun h ↦ (h (hσ i)).elim]
  have hR₀Mt : (V * diagonal σ * Vᵀ)⁻¹ * Mᵀ = (U * Vᵀ)ᵀ := by
    rw [hH_inv, hM, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᵀ V, hVtV, Matrix.one_mul, ← Matrix.mul_assoc Dinv,
      diagonal_mul_diagonal, show (fun i ↦ (σ i)⁻¹ * σ i) = fun _ ↦ 1 from
        funext fun i ↦ inv_mul_cancel₀ (hσ i).ne', diagonal_one, Matrix.one_mul,
      transpose_mul, transpose_transpose]
  rw [svdPipelineRankDefLimitGrad_def, svdPipelineLimitGrad_def, polarBackwardGrad_def]
  dsimp only; rw [hR₀, hR₀Mt]

private theorem tendsto_div_sq_add_of_nonneg {s : ℝ} (hs : 0 ≤ s) {f : ℝ → ℝ}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε ↦ s / (s ^ 2 + f ε)) (𝓝[>] 0) (𝓝 (if 0 < s then s⁻¹ else 0)) := by
  by_cases hs_pos : 0 < s
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hs_pos).elim]
    have hlim : s / (s ^ 2 + 0) = s⁻¹ := by
      rw [add_zero, sq, div_mul_eq_div_div, div_self hs_pos.ne', one_div]
    exact hlim ▸ (tendsto_const_nhds.div (tendsto_const_nhds.add hf)
      (by rw [add_zero]; exact pow_ne_zero 2 hs_pos.ne'))
  · have hs0 : s = 0 := le_antisymm (not_lt.mp hs_pos) hs
    simp [hs0]

/-- Rank-deficient $\varepsilon \to 0^+$ limit theorem for Algorithm 4 (`\label{alg:svd_pipeline}`,
`appendix.tex:1525-1526`): for any fixed matrices `M, U : Matrix m n ℝ`, `V : Matrix n n ℝ`,
nonnegative singular values `∀ i, 0 ≤ σ i` (including rank-deficient inputs with `σ i = 0`), and
incoming gradients `(Ubar, Sbar, Vbar)`, `svdPipelineGrad M U σ V Ubar Sbar Vbar ε` converges as
`ε → 0⁺` to `svdPipelineRankDefLimitGrad M U σ V Ubar Sbar Vbar`. -/
theorem tendsto_svdPipelineGrad_nhdsGT_zero_of_nonneg {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (M U : Matrix m n ℝ) {σ : n → ℝ} (hσ : ∀ i, 0 ≤ σ i) (V : Matrix n n ℝ)
    (Ubar : Matrix m n ℝ) (Sbar Vbar : Matrix n n ℝ) :
    Tendsto (fun ε ↦ svdPipelineGrad M U σ V Ubar Sbar Vbar ε)
      (𝓝[>] 0) (𝓝 (svdPipelineRankDefLimitGrad M U σ V Ubar Sbar Vbar)) := by
  let W := U * Vᵀ; let Wbar := Ubar * Vᵀ; let Vtot := Vbar + Wᵀ * Ubar
  let R₀ := V * diagonal (fun i ↦ if 0 < σ i then (σ i)⁻¹ else 0) * Vᵀ
  let Hbar₀ := evdPseudoGrad V σ Vtot Sbar
  let C₀ := symmPart (Hbar₀ - R₀ * Mᵀ * Wbar * R₀)
  have hrpow_half : Tendsto (fun ε : ℝ ↦ ε ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow] using (Real.continuousAt_rpow_const 0 (1 / 2 : ℝ)
      (Or.inr (by norm_num))).tendsto.mono_left nhdsWithin_le_nhds
  have hrpow_quarter : Tendsto (fun ε : ℝ ↦ ε ^ (1 / 4 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow] using (Real.continuousAt_rpow_const 0 (1 / 4 : ℝ)
      (Or.inr (by norm_num))).tendsto.mono_left nhdsWithin_le_nhds
  have hdiag_lim : Tendsto (fun ε ↦ diagonal (fun i ↦ σ i / (σ i ^ 2 + ε ^ (1 / 2 : ℝ))))
      (𝓝[>] 0) (𝓝 (diagonal (fun i ↦ if 0 < σ i then (σ i)⁻¹ else 0))) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simpa only [diagonal_apply_eq] using tendsto_div_sq_add_of_nonneg (hσ i) hrpow_half
    · simpa only [diagonal_apply_ne _ hij] using tendsto_const_nhds
  have hR_lim : Tendsto (fun ε ↦ polarRegInv V σ ε) (𝓝[>] 0) (𝓝 R₀) :=
    tendsto_mat_mul (tendsto_mat_mul tendsto_const_nhds hdiag_lim) tendsto_const_nhds
  have hHbar_lim : Tendsto (fun ε ↦ evdRegGrad V σ Vtot Sbar (ε ^ (1 / 2 : ℝ))) (𝓝[>] 0)
      (𝓝 Hbar₀) := tendsto_evdRegGrad_rpow_half_nhdsGT_zero V σ Vtot Sbar
  have hD_lim : Tendsto
      (fun ε ↦ evdRegGrad V σ Vtot Sbar (ε ^ (1 / 2 : ℝ)) -
        polarRegInv V σ ε * Mᵀ * Wbar * polarRegInv V σ ε)
      (𝓝[>] 0) (𝓝 (Hbar₀ - R₀ * Mᵀ * Wbar * R₀)) :=
    hHbar_lim.sub (tendsto_mat_mul (tendsto_mat_mul (tendsto_mat_mul hR_lim tendsto_const_nhds)
      tendsto_const_nhds) hR_lim)
  have hC_lim : Tendsto (fun ε ↦ polarRegRhs M V σ Wbar
      (evdRegGrad V σ Vtot Sbar (ε ^ (1 / 2 : ℝ))) ε) (𝓝[>] 0) (𝓝 C₀) := by
    simp_rw [polarRegRhs_def, symmPart_def]
    exact (hD_lim.add (continuous_id.matrix_transpose.continuousAt.tendsto.comp hD_lim)).const_smul
      (1 / 2 : ℝ)
  have hT_lim : Tendsto (fun ε ↦ polarRegSumMask σ ε) (𝓝[>] 0) (𝓝 (polarSumMask σ)) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    simpa only [polarRegSumMask_apply, polarSumMask_apply] using
      tendsto_div_sq_add_of_nonneg (add_nonneg (hσ i) (hσ j)) hrpow_quarter
  have hVCV_lim := tendsto_mat_mul (tendsto_mat_mul (tendsto_const_nhds (x := Vᵀ)) hC_lim)
    (tendsto_const_nhds (x := V))
  have hHad_lim : Tendsto (fun ε ↦ polarRegSumMask σ ε ⊙
      (Vᵀ * polarRegRhs M V σ Wbar (evdRegGrad V σ Vtot Sbar (ε ^ (1 / 2 : ℝ))) ε * V))
      (𝓝[>] 0) (𝓝 (polarSumMask σ ⊙ (Vᵀ * C₀ * V))) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
      (((contDiff_mat_entry i j).continuous.tendsto _).comp hT_lim).mul
        (((contDiff_mat_entry i j).continuous.tendsto _).comp hVCV_lim)
  have hX_lim : Tendsto (fun ε ↦ polarRegLyapunovSol V σ
      (polarRegRhs M V σ Wbar (evdRegGrad V σ Vtot Sbar (ε ^ (1 / 2 : ℝ))) ε) ε)
      (𝓝[>] 0) (𝓝 (V * (polarSumMask σ ⊙ (Vᵀ * C₀ * V)) * Vᵀ)) :=
    tendsto_mat_mul (tendsto_mat_mul tendsto_const_nhds hHad_lim) tendsto_const_nhds
  have hpol_lim : Tendsto (fun ε ↦ polarRegBackwardGrad M V σ Wbar
      (evdRegGrad V σ Vtot Sbar (ε ^ (1 / 2 : ℝ))) ε)
      (𝓝[>] 0) (𝓝 (svdPipelineRankDefLimitGrad M U σ V Ubar Sbar Vbar)) := by
    rw [svdPipelineRankDefLimitGrad_def]
    simp_rw [polarRegBackwardGrad_def]
    exact (tendsto_mat_mul tendsto_const_nhds hR_lim).add
      ((tendsto_mat_mul tendsto_const_nhds hX_lim).const_smul (2 : ℝ))
  refine hpol_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (svdPipelineGrad_eq_polarRegBackwardGrad M U σ V Ubar Sbar Vbar hε).symm

/-- Moore–Penrose pseudoinverse form of `tendsto_svdPipelineGrad_nhdsGT_zero_of_nonneg` when
`V ∈ orthogonalGroup n ℝ`. -/
theorem tendsto_svdPipelineGrad_pinv_nhdsGT_zero_of_nonneg {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (M U : Matrix m n ℝ) {σ : n → ℝ} {V : Matrix n n ℝ}
    (hV : V ∈ orthogonalGroup n ℝ) (hσ : ∀ i, 0 ≤ σ i) (Ubar : Matrix m n ℝ)
    (Sbar Vbar : Matrix n n ℝ) :
    Tendsto (fun ε ↦ svdPipelineGrad M U σ V Ubar Sbar Vbar ε) (𝓝[>] 0)
      (𝓝 (let W := U * Vᵀ; let Wbar := Ubar * Vᵀ; let Vtot := Vbar + Wᵀ * Ubar
        let Hpinv := (V * diagonal σ * Vᵀ).pinv
        let Hbar := evdPseudoGrad V σ Vtot Sbar
        let C₀ := symmPart (Hbar - Hpinv * Mᵀ * Wbar * Hpinv)
        let X₀ := V * (polarSumMask σ ⊙ (Vᵀ * C₀ * V)) * Vᵀ
        Wbar * Hpinv + (2 : ℝ) • (M * X₀))) :=
  svdPipelineRankDefLimitGrad_eq_pinv M U hV hσ Ubar Sbar Vbar ▸
    tendsto_svdPipelineGrad_nhdsGT_zero_of_nonneg M U hσ V Ubar Sbar Vbar

/-- End-to-end differentiable SVD pipeline theorem: around any full-column-rank simple-spectrum
thin SVD `M₀ = U₀ * diagonal σ₀ * V₀ᵀ`, there exists a local $C^\infty$ thin SVD branch
`(U_loc, σ_loc, V_loc)` such that for any scalar loss `ℓ` differentiable at
`(U₀, diagonal σ₀, V₀)` with diagonal singular-value sensitivity `Sbar`, the $\varepsilon \to 0^+$
limit `svdPipelineLimitGrad M₀ U₀ σ₀ V₀ Ubar Sbar Vbar` of Algorithm 4 gives the exact Fréchet
derivative of `M ↦ ℓ (U_loc M, diagonal (σ_loc M), V_loc M)` at `M₀`. -/
theorem hasFDerivAt_loss_svdPipeline_limit {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M₀ U₀ : Matrix m n ℝ} {V₀ : Matrix n n ℝ} {σ₀ : n → ℝ}
    (hU₀ : U₀.IsOrthonormalCols) (hV₀ : V₀ ∈ orthogonalGroup n ℝ) (hσ₀_pos : ∀ i, 0 < σ₀ i)
    (hσ₀_inj : Function.Injective σ₀) (hM₀ : M₀ = U₀ * diagonal σ₀ * V₀ᵀ)
    {Ubar : Matrix m n ℝ} {Sbar Vbar : Matrix n n ℝ} (hSbar : Sbar.IsDiag)
    {ℓ : Matrix m n ℝ × Matrix n n ℝ × Matrix n n ℝ → ℝ} (hℓ : HasFDerivAt ℓ
      ((frobeniusGradCLM Ubar).comp (ContinuousLinearMap.fst ℝ _ _) + (frobeniusGradCLM Sbar).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) +
        (frobeniusGradCLM Vbar).comp ((ContinuousLinearMap.snd ℝ _ _).comp
          (ContinuousLinearMap.snd ℝ _ _))) (U₀, diagonal σ₀, V₀)) :
    ∃ (U_loc : Matrix m n ℝ → Matrix m n ℝ) (σ_loc : Matrix m n ℝ → n → ℝ)
      (V_loc : Matrix m n ℝ → Matrix n n ℝ),
      U_loc M₀ = U₀ ∧ σ_loc M₀ = σ₀ ∧ V_loc M₀ = V₀ ∧
      ContDiffAt ℝ ⊤ U_loc M₀ ∧ ContDiffAt ℝ ⊤ σ_loc M₀ ∧ ContDiffAt ℝ ⊤ V_loc M₀ ∧
      (∀ M, V_loc M ∈ orthogonalGroup n ℝ) ∧
      (∀ᶠ M in 𝓝 M₀, (U_loc M).IsOrthonormalCols ∧ (∀ i, 0 < σ_loc M i) ∧
        M = U_loc M * diagonal (σ_loc M) * (V_loc M)ᵀ) ∧
      Tendsto (fun ε ↦ svdPipelineGrad M₀ U₀ σ₀ V₀ Ubar Sbar Vbar ε)
        (𝓝[>] 0) (𝓝 (svdPipelineLimitGrad M₀ U₀ σ₀ V₀ Ubar Sbar Vbar)) ∧
      HasFDerivAt (fun M ↦ ℓ (U_loc M, diagonal (σ_loc M), V_loc M))
        (frobeniusGradCLM (svdPipelineLimitGrad M₀ U₀ σ₀ V₀ Ubar Sbar Vbar)) M₀ := by
  classical
  obtain ⟨U_loc, σ_loc, V_loc, hU_at, hσ_at, hV_at, hU_sm, hσ_sm, hV_sm, hV_orth, h_svd⟩ :=
    exists_local_smooth_thin_svd_of_injective hU₀ hV₀ hσ₀_pos hσ₀_inj hM₀
  exact ⟨U_loc, σ_loc, V_loc, hU_at, hσ_at, hV_at, hU_sm, hσ_sm, hV_sm, hV_orth, h_svd,
    tendsto_svdPipelineGrad_nhdsGT_zero hU₀ hV₀ hσ₀_pos hM₀ Ubar Sbar Vbar,
    svdPipelineLimitGrad_eq_svdFullRankBackwardGrad_of_injective hV₀ hσ₀_pos hσ₀_inj hM₀ Ubar
      hSbar Vbar ▸ hasFDerivAt_loss_of_fullrank_simple_svd hU₀ hV₀ hσ₀_pos hσ₀_inj hU_at hσ_at
      hV_at (hU_sm.differentiableAt (by simp)) (hσ_sm.differentiableAt (by simp))
      (hV_sm.differentiableAt (by simp)) (h_svd.mono fun M hM ↦ ⟨hM.1, hV_orth M, hM.2.2⟩) hℓ⟩

end PipelineLimitAndUnification

/-! ### 4. Concrete $3 \times 2$ End-to-End Witness and Rank-Deficient QR Witness -/

section ConcreteWitness

/-- Concrete $3 \times 2$ end-to-end witness jointly instantiating the full-column-rank SVD
pipeline (`U = W * V`, `σ = ![50, 25]`, `M = U * diagonal σ * Vᵀ`, nonzero asymmetric `Ubar`,
diagonal `Sbar`, asymmetric `Vbar`, smooth `svdPipelineGrad`, $\varepsilon \to 0^+$ limit,
unification with `svdFullRankBackwardGrad`, nonzero gradient, and exact `HasFDerivAt` on the
smooth local thin SVD branch) together with a rank-deficient `3 × 2` (`σ₀ = ![50, 0]`, `r = 1`)
thin QR repair witness. -/
theorem svdPipeline_witness_fin3_fin2 :
    let W : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ) / 5, 0], ![4 / 5, 0], ![0, 1]]
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ) / 5, -(4 / 5)], ![4 / 5, 3 / 5]]
    let U : Matrix (Fin 3) (Fin 2) ℝ := polarToSvd W V
    let σ : Fin 2 → ℝ := ![50, 25]; let σ₀ : Fin 2 → ℝ := ![50, 0]
    let M : Matrix (Fin 3) (Fin 2) ℝ := U * diagonal σ * Vᵀ
    let M₀ : Matrix (Fin 3) (Fin 2) ℝ := U * diagonal σ₀ * Vᵀ
    let Ubar : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![5, 1], ![0, 2], ![0, 0]]
    let Sbar : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![3, -1]
    let Vbar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![0, 1]]
    let ℓ : Matrix (Fin 3) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ → ℝ :=
      fun p ↦ ⟪Ubar, p.1⟫_ℝ + ⟪Sbar, p.2.1⟫_ℝ + ⟪Vbar, p.2.2⟫_ℝ
    let S₀ : Finset (Fin 2) := Finset.univ.filter fun i : Fin 2 ↦ (i : ℕ) < 1
    let Wr : Matrix (Fin 3) (Fin 2) ℝ := partialPolarFactor U V S₀
    U.IsOrthonormalCols ∧ V ∈ orthogonalGroup (Fin 2) ℝ ∧ ¬ V.IsDiag ∧
      (∀ i, 0 < σ i) ∧ Function.Injective σ ∧ M = U * diagonal σ * Vᵀ ∧
      Sbar.IsDiag ∧ ¬ Vbar.IsSymm ∧
      ContDiff ℝ ⊤ (fun p : Matrix (Fin 3) (Fin 2) ℝ × Matrix (Fin 3) (Fin 2) ℝ ×
          (Fin 2 → ℝ) × Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 3) (Fin 2) ℝ ×
          Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ ↦
        svdPipelineGrad p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 1) ∧
      svdPipelineLimitGrad M U σ V Ubar Sbar Vbar =
        svdFullRankBackwardGrad U σ V Ubar Sbar Vbar ∧
      svdPipelineLimitGrad M U σ V Ubar Sbar Vbar ≠ 0 ∧
      Tendsto (fun ε ↦ svdPipelineGrad M U σ V Ubar Sbar Vbar ε)
        (𝓝[>] 0) (𝓝 (svdPipelineLimitGrad M U σ V Ubar Sbar Vbar)) ∧
      (∃ (U_loc : Matrix (Fin 3) (Fin 2) ℝ → Matrix (Fin 3) (Fin 2) ℝ)
          (σ_loc : Matrix (Fin 3) (Fin 2) ℝ → Fin 2 → ℝ)
          (V_loc : Matrix (Fin 3) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ),
        U_loc M = U ∧ σ_loc M = σ ∧ V_loc M = V ∧
        HasFDerivAt (fun A ↦ ℓ (U_loc A, diagonal (σ_loc A), V_loc A))
          (frobeniusGradCLM (svdPipelineLimitGrad M U σ V Ubar Sbar Vbar)) M) ∧
      ¬ (Wr * V).IsOrthonormalCols ∧
      ∃ (Q : Matrix (Fin 3) (Fin 2) ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ),
        Q.IsOrthonormalCols ∧ R.IsUpperTriangular ∧ (∀ j, 0 ≤ R j j) ∧ Wr * V = Q * R ∧
        Q.col 0 = U.col 0 ∧ M₀ = Q * diagonal σ₀ * Vᵀ := by
  dsimp only
  let W : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ) / 5, 0], ![4 / 5, 0], ![0, 1]]
  let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ) / 5, -(4 / 5)], ![4 / 5, 3 / 5]]
  let U := polarToSvd W V; let σ : Fin 2 → ℝ := ![50, 25]; let σ₀ : Fin 2 → ℝ := ![50, 0]
  let M := U * diagonal σ * Vᵀ; let Sbar : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![3, -1]
  let Ubar : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![5, 1], ![0, 2], ![0, 0]]
  let Vbar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![0, 1]]
  let ℓ := fun p : Matrix (Fin 3) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ ×
    Matrix (Fin 2) (Fin 2) ℝ ↦ ⟪Ubar, p.1⟫_ℝ + ⟪Sbar, p.2.1⟫_ℝ + ⟪Vbar, p.2.2⟫_ℝ
  have hW : W.IsOrthonormalCols := isOrthonormalCols_iff.mpr <| by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [W, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hV : V ∈ orthogonalGroup (Fin 2) ℝ := (mem_orthogonalGroup_iff _ _).mpr <| by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [V, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hU : U.IsOrthonormalCols :=
    hW.mul (isOrthonormalCols_iff.mpr ((mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hV))
  have hσ_pos : ∀ i, 0 < σ i := fun i ↦ by fin_cases i <;> norm_num [σ]
  have hσ_inj : Function.Injective σ := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp [σ] at h ⊢
  have hSbar : Sbar.IsDiag := isDiag_diagonal _
  have hunif := svdPipelineLimitGrad_eq_svdFullRankBackwardGrad_of_injective hV hσ_pos hσ_inj
    (rfl : M = U * diagonal σ * Vᵀ) Ubar hSbar Vbar
  have hne : svdPipelineLimitGrad M U σ V Ubar Sbar Vbar ≠ 0 := fun h0 ↦ by
    have h00 : (Uᵀ * svdPipelineLimitGrad M U σ V Ubar Sbar Vbar * V) 0 0 = 0 := by simp [h0]
    have hUtU : Uᵀ * U = 1 := isOrthonormalCols_iff.mp hU
    have hUt_perp : Uᵀ * (1 - U * Uᵀ) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hUtU, Matrix.one_mul, sub_self]
    rw [hunif, svdFullRankBackwardGrad_def] at h00
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc,
      (mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hV, Matrix.mul_one, ← Matrix.mul_assoc Uᵀ,
      hUtU, hUt_perp, Matrix.one_mul, Matrix.zero_mul, add_zero] at h00
    simp [svdGapInvMask_apply, Sbar] at h00
  let p3 := Matrix (Fin 3) (Fin 2) ℝ; let p2 := Matrix (Fin 2) (Fin 2) ℝ
  let Lℓ : p3 × p2 × p2 →L[ℝ] ℝ :=
    (frobeniusGradCLM Ubar).comp (ContinuousLinearMap.fst ℝ p3 (p2 × p2)) +
    (frobeniusGradCLM Sbar).comp ((ContinuousLinearMap.fst ℝ p2 p2).comp
      (ContinuousLinearMap.snd ℝ p3 (p2 × p2))) +
    (frobeniusGradCLM Vbar).comp ((ContinuousLinearMap.snd ℝ p2 p2).comp
      (ContinuousLinearMap.snd ℝ p3 (p2 × p2)))
  have hℓ : HasFDerivAt ℓ Lℓ (U, diagonal σ, V) := by
    rw [show ℓ = Lℓ from by ext p; simp [ℓ, Lℓ, frobeniusGradCLM_apply]]; exact Lℓ.hasFDerivAt
  obtain ⟨U_loc, σ_loc, V_loc, hU_at, hσ_at, hV_at, _, _, _, _, _, hlim, hfderiv⟩ :=
    hasFDerivAt_loss_svdPipeline_limit hU hV hσ_pos hσ_inj (rfl : M = U * diagonal σ * Vᵀ)
      hSbar hℓ
  obtain ⟨Q, R, hQ, hR_tri, hR_nn, hQR, hQ_col, hM₀_rec, hnot⟩ :=
    exists_thin_qr_repair_of_partialPolarFactor (r := 1) (σ := σ₀) (by decide : 2 ≤ 3) hU hV
      (fun i hi ↦ by fin_cases i <;> [exact absurd hi (by decide); rfl]) rfl
  exact ⟨hU, hV, fun hd ↦ by simpa [V] using hd (by decide : (0 : Fin 2) ≠ 1), hσ_pos, hσ_inj,
    rfl, hSbar, fun hs ↦ by simpa [Vbar] using hs.apply 0 1,
    contDiff_svdPipelineGrad (m := Fin 3) (n := Fin 2) one_pos, hunif, hne, hlim,
    ⟨U_loc, σ_loc, V_loc, hU_at, hσ_at, hV_at, hfderiv⟩, hnot (by decide),
    ⟨Q, R, hQ, hR_tri, hR_nn, hQR, hQ_col 0 (by decide), hM₀_rec⟩⟩

/-- Concrete $3 \times 2$ rank-deficient witness (`σ₀ = ![50, 0]`, `M₀.rank < 2`) jointly
instantiating nonnegative singular values, rank deficiency, the Moore–Penrose pseudoinverse
identification (`pinv_conj_diagonal_of_nonneg`), nonzero `svdPipelineRankDefLimitGrad`, and
$\varepsilon \to 0^+$ convergence (`tendsto_svdPipelineGrad_nhdsGT_zero_of_nonneg`). -/
theorem svdPipeline_rankDef_witness_fin3_fin2 :
    let W : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ) / 5, 0], ![4 / 5, 0], ![0, 1]]
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ) / 5, -(4 / 5)], ![4 / 5, 3 / 5]]
    let U : Matrix (Fin 3) (Fin 2) ℝ := polarToSvd W V
    let σ₀ : Fin 2 → ℝ := ![50, 0]
    let M₀ : Matrix (Fin 3) (Fin 2) ℝ := U * diagonal σ₀ * Vᵀ
    let Ubar : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![5, 1], ![0, 2], ![0, 0]]
    let Sbar : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![3, -1]
    let Vbar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![0, 1]]
    U.IsOrthonormalCols ∧ V ∈ orthogonalGroup (Fin 2) ℝ ∧
      (∀ i, 0 ≤ σ₀ i) ∧ σ₀ 1 = 0 ∧ 0 < σ₀ 0 ∧ M₀.rank < Fintype.card (Fin 2) ∧
      (V * diagonal σ₀ * Vᵀ).pinv =
        V * diagonal (fun i ↦ if 0 < σ₀ i then (σ₀ i)⁻¹ else 0) * Vᵀ ∧
      svdPipelineRankDefLimitGrad M₀ U σ₀ V Ubar Sbar Vbar ≠ 0 ∧
      Tendsto (fun ε ↦ svdPipelineGrad M₀ U σ₀ V Ubar Sbar Vbar ε)
        (𝓝[>] 0) (𝓝 (svdPipelineRankDefLimitGrad M₀ U σ₀ V Ubar Sbar Vbar)) := by
  dsimp only
  let W : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ) / 5, 0], ![4 / 5, 0], ![0, 1]]
  let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ) / 5, -(4 / 5)], ![4 / 5, 3 / 5]]
  let U := polarToSvd W V; let σ₀ : Fin 2 → ℝ := ![50, 0]
  let M₀ := U * diagonal σ₀ * Vᵀ; let Sbar : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![3, -1]
  let Ubar : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![5, 1], ![0, 2], ![0, 0]]
  let Vbar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![0, 1]]
  have hW : W.IsOrthonormalCols := isOrthonormalCols_iff.mpr <| by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [W, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hV : V ∈ orthogonalGroup (Fin 2) ℝ := (mem_orthogonalGroup_iff _ _).mpr <| by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [V, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hU : U.IsOrthonormalCols :=
    hW.mul (isOrthonormalCols_iff.mpr ((mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hV))
  have hσ₀_nn : ∀ i, 0 ≤ σ₀ i := fun i ↦ by fin_cases i <;> norm_num [σ₀]
  have hrank_lt : M₀.rank < Fintype.card (Fin 2) := by
    refine lt_of_le_of_ne M₀.rank_le_width fun hrank ↦ ?_
    have hinj := (isUnit_conjTranspose_mul_self_iff_mulVec_injective M₀).mp
      ((isUnit_conjTranspose_mul_self_iff_rank_eq_card M₀).mpr hrank)
    let v : Fin 2 → ℝ := fun i ↦ V i 1
    have hVtv : Vᵀ *ᵥ v = Pi.single 1 1 := by
      ext i; have hVtV := (mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hV
      simpa [mulVec, v, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using
        congr_fun (congr_fun hVtV i) 1
    have hM₀v : M₀ *ᵥ v = M₀ *ᵥ 0 := by
      rw [mulVec_zero]; dsimp only [M₀]
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hVtv]
      have hdz : diagonal σ₀ *ᵥ (Pi.single 1 (1 : ℝ)) = 0 := by
        ext i; fin_cases i <;> simp [σ₀, mulVec_diagonal]
      rw [hdz, mulVec_zero]
    have hv1 := congr_fun (hinj hM₀v) 1
    norm_num [v, V] at hv1
  have hne : svdPipelineRankDefLimitGrad M₀ U σ₀ V Ubar Sbar Vbar ≠ 0 := fun h0 ↦ by
    have h00 : (Uᵀ * svdPipelineRankDefLimitGrad M₀ U σ₀ V Ubar Sbar Vbar * V) 0 0 = 0 := by
      simp [h0]
    have hUtU : Uᵀ * U = 1 := isOrthonormalCols_iff.mp hU
    have hVtV : Vᵀ * V = 1 := (mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hV
    rw [svdPipelineRankDefLimitGrad_def] at h00
    dsimp only at h00
    set D₀ := diagonal fun i : Fin 2 ↦ if 0 < σ₀ i then (σ₀ i)⁻¹ else 0
    have h1 : (Uᵀ * (Ubar * Vᵀ * (V * D₀ * Vᵀ)) * V) 0 0 = (Uᵀ * Ubar) 0 0 * (50 : ℝ)⁻¹ := by
      calc (Uᵀ * (Ubar * Vᵀ * (V * D₀ * Vᵀ)) * V) 0 0
          = (Uᵀ * Ubar * (Vᵀ * V) * D₀ * (Vᵀ * V)) 0 0 := by simp only [Matrix.mul_assoc]
        _ = ((Uᵀ * Ubar) * D₀) 0 0 := by rw [hVtV, Matrix.mul_one, Matrix.mul_one]
        _ = (Uᵀ * Ubar) 0 0 * (50 : ℝ)⁻¹ := by simp [D₀, mul_diagonal, σ₀]
    have hC00 : (Vᵀ * symmPart (evdPseudoGrad V σ₀ (Vbar + (U * Vᵀ)ᵀ * Ubar) Sbar -
          (V * D₀ * Vᵀ) * M₀ᵀ * (Ubar * Vᵀ) * (V * D₀ * Vᵀ)) * V) 0 0 =
        Sbar 0 0 - (Uᵀ * Ubar) 0 0 * (50 : ℝ)⁻¹ := by
      let E₀ := evdPseudoGrad V σ₀ (Vbar + (U * Vᵀ)ᵀ * Ubar) Sbar
      let P₀ := (V * D₀ * Vᵀ) * M₀ᵀ * (Ubar * Vᵀ) * (V * D₀ * Vᵀ)
      have hsym : Vᵀ * symmPart (E₀ - P₀) * V = symmPart (Vᵀ * E₀ * V - Vᵀ * P₀ * V) := by
        rw [← symmPart_orthogonal_conj, Matrix.mul_sub, Matrix.sub_mul]
      have hE : (Vᵀ * E₀ * V) 0 0 = Sbar 0 0 := by
        dsimp only [E₀]; rw [evdPseudoGrad_def]
        let B₀ := Vᵀ * (Vbar + (U * Vᵀ)ᵀ * Ubar) - (Vbar + (U * Vᵀ)ᵀ * Ubar)ᵀ * V
        calc (Vᵀ * (V * ((1 / 2 : ℝ) • ((evdGapMask σ₀)ᵀ ⊙ B₀) + Sbar) * Vᵀ) * V) 0 0
            = ((Vᵀ * V) * ((1 / 2 : ℝ) • ((evdGapMask σ₀)ᵀ ⊙ B₀) + Sbar) * (Vᵀ * V)) 0 0 := by
                simp only [Matrix.mul_assoc]
          _ = ((1 / 2 : ℝ) • ((evdGapMask σ₀)ᵀ ⊙ B₀) + Sbar) 0 0 := by
                rw [hVtV, Matrix.one_mul, Matrix.mul_one]
          _ = Sbar 0 0 := by simp [evdGapMask_apply]
      have hP : Vᵀ * P₀ * V = D₀ * diagonal σ₀ * (Uᵀ * Ubar) * D₀ := by
        calc Vᵀ * P₀ * V
            = (Vᵀ * V) * D₀ * (Vᵀ * V) * diagonal σ₀ * (Uᵀ * Ubar) *
                (Vᵀ * V) * D₀ * (Vᵀ * V) := by
                simp only [P₀, M₀, transpose_mul, diagonal_transpose, transpose_transpose,
                  Matrix.mul_assoc]
          _ = D₀ * diagonal σ₀ * (Uᵀ * Ubar) * D₀ := by
                rw [hVtV]; simp only [Matrix.one_mul, Matrix.mul_one]
      have hP00 : (Vᵀ * P₀ * V) 0 0 = (Uᵀ * Ubar) 0 0 * (50 : ℝ)⁻¹ := by
        rw [hP, diagonal_mul_diagonal]
        simp [D₀, σ₀, diagonal_mul, mul_diagonal]
      rw [hsym, symmPart_apply, Matrix.sub_apply, hE, hP00]; ring
    have h2 : (Uᵀ * ((2 : ℝ) • (M₀ * (V * (polarSumMask σ₀ ⊙
          (Vᵀ * symmPart (evdPseudoGrad V σ₀ (Vbar + (U * Vᵀ)ᵀ * Ubar) Sbar -
            (V * D₀ * Vᵀ) * M₀ᵀ * (Ubar * Vᵀ) * (V * D₀ * Vᵀ)) * V)) * Vᵀ))) * V) 0 0 =
        Sbar 0 0 - (Uᵀ * Ubar) 0 0 * (50 : ℝ)⁻¹ := by
      set Cmat := Vᵀ * symmPart (evdPseudoGrad V σ₀ (Vbar + (U * Vᵀ)ᵀ * Ubar) Sbar -
        (V * D₀ * Vᵀ) * M₀ᵀ * (Ubar * Vᵀ) * (V * D₀ * Vᵀ)) * V
      have hprod : Uᵀ * ((2 : ℝ) • (M₀ * (V * (polarSumMask σ₀ ⊙ Cmat) * Vᵀ))) * V =
          (2 : ℝ) • (diagonal σ₀ * (polarSumMask σ₀ ⊙ Cmat)) := by
        calc Uᵀ * ((2 : ℝ) • (M₀ * (V * (polarSumMask σ₀ ⊙ Cmat) * Vᵀ))) * V
            = (2 : ℝ) • ((Uᵀ * U) * diagonal σ₀ * (Vᵀ * V) * (polarSumMask σ₀ ⊙ Cmat) *
                (Vᵀ * V)) := by
                simp only [M₀, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
          _ = (2 : ℝ) • (diagonal σ₀ * (polarSumMask σ₀ ⊙ Cmat)) := by
                rw [hUtU, hVtV, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
      rw [hprod]
      simp only [Matrix.smul_apply, diagonal_mul, hadamard_apply, polarSumMask_apply, smul_eq_mul]
      rw [show Cmat 0 0 = Sbar 0 0 - (Uᵀ * Ubar) 0 0 * (50 : ℝ)⁻¹ from hC00]
      norm_num [σ₀]; ring
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, h1, h2] at h00
    simp [Sbar] at h00
  exact ⟨hU, hV, hσ₀_nn, rfl, by norm_num [σ₀], hrank_lt, pinv_conj_diagonal_of_nonneg hV hσ₀_nn,
    hne, tendsto_svdPipelineGrad_nhdsGT_zero_of_nonneg M₀ U hσ₀_nn V Ubar Sbar Vbar⟩

end ConcreteWitness

end Papers.arxiv_2609_32505
