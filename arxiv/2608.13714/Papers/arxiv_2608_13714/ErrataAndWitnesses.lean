module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Kane, Lucas Onisk, Lothar Reichel,
   Giuseppe Rodriguez, "Approximating matrix functions by block Krylov methods with randomized
   vectors", arXiv:2608.13714, https://arxiv.org/abs/2608.13714. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13714.MatrixFunctionApprox

/-!
# Source Discrepancies (Errata) and Joint Non-Vacuity Witnesses

This module formalizes:

1. **Erratum 1 (Section 3, `paper_main.tex:648`)**: the paper writes `ξ = ‖V₁‖_F` for the global
   methods (`RGBA`/`RGBL`), whereas `V₁ = Ω_ℓ / ‖Ω_ℓ‖_F` always satisfies `‖V₁‖_F = 1`. We prove
   both the general failure of eq. `\eqref{proj_fab}` at `j = 0` whenever `b ≠ 0` and
   `‖Ω_ℓ‖_F ≠ 1` (`erratum_global_xi_fails_rba`, `erratum_global_xi_fails_rbl`) and a concrete
   non-breakdown counterexample (`erratum_global_xi_counterexample`), alongside the sharp repair
   `ξ = ‖Ω_ℓ‖_F` proved in `rgba_poly_exact` and `rgbl_poly_exact`.
2. **Erratum 2 (Section 2.1, eq. `\eqref{startBlock}`, `paper_main.tex:272`)**: the paper writes
   `V₁ = [b, Q̂_{ℓ-1}]` without normalizing `b`, which violates `V₁ᵀ V₁ = I_ℓ` whenever
   `‖b‖₂ ≠ 1`. We prove the general failure (`erratum_startBlock_fails`), a concrete
   counterexample (`erratum_startBlock_counterexample`), and the sharp repair
   `V₁ = [b / ‖b‖₂, Q̂_{ℓ-1}]` (`erratum_startBlock_repair`).
3. **Joint Standing-Hypothesis Non-Vacuity Witnesses (`n = 6, ℓ = 2, q = 2`)**: concrete
   non-degenerate symmetric (`witnessSymA`) and non-symmetric (`witnessNonSymA`) matrices
   satisfying every non-breakdown and standing hypothesis of Sections 2–3 simultaneously across
   all six Table 1 methods (`RCBA`, `RCBL`, `RGBA`, `RGBL`, `RLBA`, `RLBL`).

All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_2608_13714

open Matrix BigOperators Polynomial

public section

/-! ### Erratum 1: Global Scaling Factor `ξ = ‖V₁‖_F` vs. `ξ = ‖Ω_ℓ‖_F` (`paper_main.tex:648`) -/

/-- **Erratum 1 (general failure for `RGBA`, `paper_main.tex:648`)**: using the paper's
stated scaling `ξ = ‖V₁‖_F` (which equals `1`) violates eq. `\eqref{proj_fab}` at `j = 0`
whenever `b ≠ 0` and `‖[b, Ω]‖_F ≠ 1`. -/
theorem erratum_global_xi_fails_rba {n r q : ℕ} (hq : 0 < q)
    (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (Ω : Matrix (Fin n) (Fin r) ℝ)
    (hb : b ≠ 0) (hnorm : frobNorm (prependVec b Ω) ≠ 1) :
    let F := globalFramework n (r + 1)
    let M := prependVec b Ω
    let ξPaper := frobNorm (rbaV F A M 0)
    (Polynomial.aeval A (1 : ℝ[X])).mulVec b ≠
      (rbaVMat F A M q).mulVec
        ((Polynomial.aeval (rbaHMat F A M q) (1 : ℝ[X])).mulVec
          (ξPaper • firstBlockVec q (r + 1) hq (Nat.succ_pos r))) := by
  intro F M ξPaper heq
  have hM : M ≠ 0 := by
    intro h0
    apply hb
    funext i
    have hi := congrFun (congrFun h0 i) 0
    simpa [M] using hi
  have hξ : ξPaper = 1 := by
    change frobNorm (rbaV F A M 0) = 1
    rw [rbaV_zero]
    exact frobNorm_globalFramework_normalize hM
  rw [map_one, map_one, Matrix.one_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul,
    firstBlockVec_def, rbaVMat_mulVec_single_zero F A M hq (Nat.succ_pos r), rbaV_zero, hξ,
    one_smul, globalFramework_normalize_eq hM] at heq
  have hcol : ((frobNorm M)⁻¹ • M).col ⟨0, Nat.succ_pos r⟩ = (frobNorm M)⁻¹ • b := by
    funext i
    change (frobNorm M)⁻¹ * M i 0 = (frobNorm M)⁻¹ * b i
    simp [M]
  rw [hcol] at heq
  have hsub : (1 - (frobNorm M)⁻¹) • b = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero]
    exact heq
  rcases smul_eq_zero.mp hsub with hcoef | hb0
  · have hinv : (frobNorm M)⁻¹ = 1 := by linarith
    exact hnorm (inv_eq_one.mp hinv)
  · exact hb hb0

/-- **Erratum 1 (general failure for `RGBL`, `paper_main.tex:648`)**: the same failure holds for
the global Lanczos branch `RGBL`. -/
theorem erratum_global_xi_fails_rbl {n r q : ℕ} (hq : 0 < q)
    (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (Ω : Matrix (Fin n) (Fin r) ℝ)
    (hb : b ≠ 0) (hnorm : frobNorm (prependVec b Ω) ≠ 1) :
    let F := globalFramework n (r + 1)
    let M := prependVec b Ω
    let ξPaper := frobNorm (rblV F A M 0)
    (Polynomial.aeval A (1 : ℝ[X])).mulVec b ≠
      (rblVMat F A M q).mulVec
        ((Polynomial.aeval (rblTMat F A M q) (1 : ℝ[X])).mulVec
          (ξPaper • firstBlockVec q (r + 1) hq (Nat.succ_pos r))) := by
  intro F M ξPaper heq
  have hM : M ≠ 0 := by
    intro h0
    apply hb
    funext i
    have hi := congrFun (congrFun h0 i) 0
    simpa [M] using hi
  have hξ : ξPaper = 1 := by
    change frobNorm (rblV F A M 0) = 1
    rw [rblV_zero]
    exact frobNorm_globalFramework_normalize hM
  rw [map_one, map_one, Matrix.one_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul,
    firstBlockVec_def, rblVMat_mulVec_single_zero F A M hq (Nat.succ_pos r), rblV_zero, hξ,
    one_smul, globalFramework_normalize_eq hM] at heq
  have hcol : ((frobNorm M)⁻¹ • M).col ⟨0, Nat.succ_pos r⟩ = (frobNorm M)⁻¹ • b := by
    funext i
    change (frobNorm M)⁻¹ * M i 0 = (frobNorm M)⁻¹ * b i
    simp [M]
  rw [hcol] at heq
  have hsub : (1 - (frobNorm M)⁻¹) • b = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero]
    exact heq
  rcases smul_eq_zero.mp hsub with hcoef | hb0
  · have hinv : (frobNorm M)⁻¹ = 1 := by linarith
    exact hnorm (inv_eq_one.mp hinv)
  · exact hb hb0

/-! ### Erratum 2: Unnormalized First Column in `\eqref{startBlock}` (`paper_main.tex:272`) -/

/-- **Erratum 2 (general failure, eq. `\eqref{startBlock}`, `paper_main.tex:272`)**: the block
`V₁ = [b, Q̂_{ℓ-1}]` cannot have orthonormal columns (`V₁ᵀ V₁ = I_ℓ`) whenever `‖b‖₂ ≠ 1`. -/
theorem erratum_startBlock_fails {n r : ℕ}
    (b : Fin n → ℝ) (Qhat : Matrix (Fin n) (Fin r) ℝ) (hb : vecNorm b ≠ 1) :
    ¬ (prependVec b Qhat).IsUnitaryCols := by
  intro hU
  have hgram : (prependVec b Qhat)ᵀ * prependVec b Qhat = 1 := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.isUnitaryCols_iff.mp hU
  have h00 := congrFun (congrFun hgram 0) 0
  have hsq : (vecNorm b) ^ 2 = 1 := by
    rw [vecNorm_sq]
    simpa [Matrix.mul_apply, sq] using h00
  have hnn : 0 ≤ vecNorm b := vecNorm_nonneg b
  have h1 : vecNorm b = 1 := by nlinarith
  exact hb h1

/-- **Erratum 2 (sharp repair, eq. `\eqref{startBlock}`)**: normalizing the first column to
`V₁ = [b / ‖b‖₂, Q̂_{ℓ-1}]` whenever `b ≠ 0`, `Q̂_{ℓ-1}` has orthonormal columns, and every
column of `Q̂_{ℓ-1}` is orthogonal to `b / ‖b‖₂`, yields an orthonormal block `V₁ᵀ V₁ = I_ℓ`
whose first column scaled by `ξ = ‖b‖₂` recovers `b`. -/
theorem erratum_startBlock_repair {n r : ℕ}
    (b : Fin n → ℝ) (Qhat : Matrix (Fin n) (Fin r) ℝ)
    (hb : b ≠ 0) (hQ : Qhat.IsUnitaryCols)
    (horth : ∀ k : Fin r, dotProduct ((vecNorm b)⁻¹ • b) (Qhat.col k) = 0) :
    let V₁ := prependVec ((vecNorm b)⁻¹ • b) Qhat
    V₁.IsUnitaryCols ∧ vecNorm b • V₁.col 0 = b := by
  intro V₁
  have hbn : vecNorm b ≠ 0 := mt vecNorm_eq_zero_iff.mp hb
  have hQgram : Qhatᵀ * Qhat = 1 := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.isUnitaryCols_iff.mp hQ
  constructor
  · rw [Matrix.isUnitaryCols_iff]
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp only [V₁, Matrix.mul_apply, Matrix.transpose_apply, prependVec_apply_zero,
          Pi.smul_apply, smul_eq_mul, Matrix.one_apply_eq]
        have hsum : ∑ s : Fin n, (vecNorm b)⁻¹ * b s * ((vecNorm b)⁻¹ * b s) =
            ((vecNorm b)⁻¹) ^ 2 * ∑ s : Fin n, (b s) ^ 2 := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; ring
        rw [hsum, ← vecNorm_sq]
        field_simp [hbn]
      · have hne : (0 : Fin (r + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
        simp only [V₁, Matrix.mul_apply, Matrix.transpose_apply, prependVec_apply_zero,
          prependVec_apply_succ, Matrix.one_apply_ne hne]
        simpa [dotProduct, Matrix.col_apply] using horth j'
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · have hne : i'.succ ≠ (0 : Fin (r + 1)) := Fin.succ_ne_zero i'
        simp only [V₁, Matrix.mul_apply, Matrix.transpose_apply, prependVec_apply_zero,
          prependVec_apply_succ, Matrix.one_apply_ne hne]
        have hcomm : ∑ s : Fin n, Qhat s i' * ((vecNorm b)⁻¹ • b) s =
            dotProduct ((vecNorm b)⁻¹ • b) (Qhat.col i') := by
          simp only [dotProduct, Matrix.col_apply]
          exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
        rw [hcomm, horth i']
      · have h0 := congrFun (congrFun hQgram i') j'
        have hiff : i'.succ = j'.succ ↔ i' = j' := Fin.succ_inj
        simp only [V₁, Matrix.mul_apply, Matrix.transpose_apply, prependVec_apply_succ]
        rw [Matrix.one_apply, if_congr hiff rfl rfl, ← Matrix.one_apply]
        simpa [Matrix.mul_apply] using h0
  · rw [prependVec_col_zero, smul_smul, mul_inv_cancel₀ hbn, one_smul]

/-! ### Concrete Non-Degenerate Witness Data (`n = 6, ℓ = 2, q = 2`) -/

/-- Canonical `6 × 2` block basis `E_k` (`k ∈ {0, 1, 2}`): columns `2k` and `2k + 1` of `I_6`. -/
def witnessBlock (k : Fin 3) : Matrix (Fin 6) (Fin 2) ℝ :=
  Matrix.of fun i c ↦ if (i : ℕ) = 2 * (k : ℕ) + (c : ℕ) then 1 else 0

/-- Diagonal scaling matrix `D = diag(2, 1)` producing a non-unit-norm initial block
`Ω₂ = E₀ D` with `‖b‖₂ = 2` and `‖Ω₂‖_F = √5 ≠ 1`. -/
def witnessDiag : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![2, 1]

/-- Target vector `b = (2, 0, 0, 0, 0, 0)ᵀ ∈ ℝ⁶` (`‖b‖₂ = 2 ≠ 1`). -/
def witnessB : Fin 6 → ℝ :=
  fun i ↦ if i = 0 then 2 else 0

/-- Random companion column `Ω₁ = (0, 1, 0, 0, 0, 0)ᵀ ∈ ℝ^{6 × 1}`. -/
def witnessOmega : Matrix (Fin 6) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 1 then 1 else 0

/-- Initial block `Ω₂ = [b, Ω₁] ∈ ℝ^{6 × 2}`. -/
def witnessInit : Matrix (Fin 6) (Fin 2) ℝ :=
  prependVec witnessB witnessOmega

/-- Concrete non-diagonal symmetric block-tridiagonal matrix `A_sym ∈ ℝ^{6 × 6}`:
`[[I₂, I₂, 0], [I₂, 2 I₂, I₂], [0, I₂, 0]]`. -/
def witnessSymA : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < 2 then 1
    else if (i : ℕ) = (j : ℕ) ∧ 2 ≤ (i : ℕ) ∧ (i : ℕ) < 4 then 2
    else if (i : ℕ) + 2 = (j : ℕ) ∨ (j : ℕ) + 2 = (i : ℕ) then 1
    else 0

/-- Concrete non-symmetric block-tridiagonal matrix `A_nonsym ∈ ℝ^{6 × 6}`:
`[[I₂, 2 I₂, 0], [I₂, 2 I₂, I₂], [0, I₂, 0]]`. -/
def witnessNonSymA : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < 2 then 1
    else if (i : ℕ) = (j : ℕ) ∧ 2 ≤ (i : ℕ) ∧ (i : ℕ) < 4 then 2
    else if (i : ℕ) + 2 = (j : ℕ) ∧ (i : ℕ) < 2 then 2
    else if (i : ℕ) + 2 = (j : ℕ) ∨ (j : ℕ) + 2 = (i : ℕ) then 1
    else 0

private theorem mat_inv_one_2 : (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = 1 :=
  Matrix.inv_eq_right_inv (Matrix.mul_one 1)

private theorem witnessSymA_isSymm : witnessSymA.IsSymm := by
  ext i j
  simp only [witnessSymA, Matrix.transpose_apply, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> norm_num

private theorem witnessSymA_ne_one : witnessSymA ≠ 1 := by
  intro h
  have h02 := congrFun (congrFun h 0) 2
  simp [witnessSymA] at h02

private theorem witnessNonSymA_not_isSymm : ¬ witnessNonSymA.IsSymm := by
  intro h
  have h02 := congrFun (congrFun h.eq 0) 2
  simp [witnessNonSymA, Matrix.transpose_apply] at h02

private theorem witnessBlock_orthonormal (k m : Fin 3) :
    (witnessBlock k)ᵀ * witnessBlock m = if k = m then 1 else 0 := by
  fin_cases k <;> fin_cases m <;>
  · ext r c
    fin_cases r <;> fin_cases c <;>
      simp [witnessBlock, Matrix.mul_apply, Fin.sum_univ_six]

private theorem witnessInit_apply_one (i : Fin 6) :
    witnessInit i 1 = witnessOmega i 0 :=
  prependVec_apply_succ witnessB witnessOmega i 0

private theorem witnessInit_eq_block_mul_diag :
    witnessInit = witnessBlock 0 * witnessDiag := by
  ext i c
  fin_cases c
  · fin_cases i <;>
      simp [witnessInit, witnessB, witnessBlock, witnessDiag, Matrix.mul_apply, Fin.sum_univ_two]
  · change witnessInit i 1 = (witnessBlock 0 * witnessDiag) i 1
    rw [witnessInit_apply_one]
    fin_cases i <;>
      simp [witnessOmega, witnessBlock, witnessDiag, Matrix.mul_apply, Fin.sum_univ_two]

private theorem witnessSymA_mul_block0 :
    witnessSymA * witnessBlock 0 = witnessBlock 0 + witnessBlock 1 := by
  ext i c
  fin_cases i <;> fin_cases c <;>
    simp [witnessSymA, witnessBlock, Matrix.mul_apply, Fin.sum_univ_six]

private theorem witnessSymA_mul_block1 :
    witnessSymA * witnessBlock 1 =
      (1 : ℝ) • witnessBlock 0 + (2 : ℝ) • witnessBlock 1 + witnessBlock 2 := by
  ext i c
  fin_cases i <;> fin_cases c <;>
    simp [witnessSymA, witnessBlock, Matrix.mul_apply, Fin.sum_univ_six]

private theorem witnessNonSymA_mul_block0 :
    witnessNonSymA * witnessBlock 0 = witnessBlock 0 + witnessBlock 1 := by
  ext i c
  fin_cases i <;> fin_cases c <;>
    simp [witnessNonSymA, witnessBlock, Matrix.mul_apply, Fin.sum_univ_six]

private theorem witnessNonSymA_mul_block1 :
    witnessNonSymA * witnessBlock 1 =
      (2 : ℝ) • witnessBlock 0 + (2 : ℝ) • witnessBlock 1 + witnessBlock 2 := by
  ext i c
  fin_cases i <;> fin_cases c <;>
    simp [witnessNonSymA, witnessBlock, Matrix.mul_apply, Fin.sum_univ_six]

private theorem witnessB_ne_zero : witnessB ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [witnessB] at h0

private theorem vecNorm_witnessB : vecNorm witnessB = 2 := by
  rw [vecNorm_def, Fin.sum_univ_six]
  simp [witnessB]

private theorem frobNorm_witnessInit : frobNorm witnessInit = Real.sqrt 5 := by
  rw [frobNorm_def, frobInner_def, witnessInit_eq_block_mul_diag]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_six, witnessBlock, witnessDiag, Matrix.of_apply, Matrix.diagonal_apply]
  norm_num

private theorem frobNorm_witnessInit_ne_one : frobNorm witnessInit ≠ 1 := by
  rw [frobNorm_witnessInit]
  intro h
  have hsq : (Real.sqrt 5) ^ 2 = 1 ^ 2 := by rw [h]
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)] at hsq
  norm_num at hsq

private theorem witnessDiag_isUnit : IsUnit witnessDiag := by
  rw [Matrix.isUnit_iff_isUnit_det, witnessDiag, Matrix.det_diagonal, Fin.prod_univ_two]
  norm_num

private theorem thinQR_diag_unique (h26 : 2 ≤ 6) (k : Fin 3) (d0 d1 : ℝ)
    (hd0 : 0 < d0) (hd1 : 0 < d1) :
    (PaperLib.Matrix.thinQR h26 (witnessBlock k * Matrix.diagonal ![d0, d1])).2 =
        Matrix.diagonal ![d0, d1] ∧
      (PaperLib.Matrix.thinQR h26 (witnessBlock k * Matrix.diagonal ![d0, d1])).1 =
        witnessBlock k := by
  set D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![d0, d1]
  set M := witnessBlock k * D
  set Q := (PaperLib.Matrix.thinQR h26 M).1
  set R := (PaperLib.Matrix.thinQR h26 M).2
  have hQR : Q * R = M := PaperLib.Matrix.thinQR_mul h26 M
  have hQ : Qᵀ * Q = 1 := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isUnitaryCols_iff.mp (PaperLib.Matrix.thinQR_Q_isUnitaryCols h26 M)
  have hU : R.IsUpperTriangular := PaperLib.Matrix.thinQR_R_isUpperTriangular h26 M
  have hR00_nn : 0 ≤ R 0 0 := PaperLib.Matrix.thinQR_R_diag_nonneg h26 M 0
  have hR11_nn : 0 ≤ R 1 1 := PaperLib.Matrix.thinQR_R_diag_nonneg h26 M 1
  have hR10 : R 1 0 = 0 := hU (by decide : (0 : Fin 2) < 1)
  have hgram : Rᵀ * R = Dᵀ * D := by
    calc Rᵀ * R = Rᵀ * (1 * R) := by rw [Matrix.one_mul]
      _ = Rᵀ * ((Qᵀ * Q) * R) := by rw [hQ]
      _ = (Q * R)ᵀ * (Q * R) := by rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = Mᵀ * M := by rw [hQR]
      _ = Dᵀ * ((witnessBlock k)ᵀ * witnessBlock k) * D := by
          simp only [M, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Dᵀ * D := by rw [witnessBlock_orthonormal k k, ite_eq_left rfl, Matrix.mul_one]
  have h00 : (R 0 0) ^ 2 = d0 ^ 2 := by
    have h := congrFun (congrFun hgram 0) 0
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hR10, D] at h
    nlinarith
  have hR00 : R 0 0 = d0 := by nlinarith
  have hR01 : R 0 1 = 0 := by
    have h := congrFun (congrFun hgram 0) 1
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hR10, D] at h
    exact h.resolve_left (by linarith)
  have h11 : (R 1 1) ^ 2 = d1 ^ 2 := by
    have h := congrFun (congrFun hgram 1) 1
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hR01, D] at h
    nlinarith
  have hR11 : R 1 1 = d1 := by nlinarith
  have hReq : R = D := by
    ext r c
    fin_cases r <;> fin_cases c <;> simp [D, hR00, hR01, hR10, hR11]
  have hDunit : IsUnit D := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, Fin.prod_univ_two]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero hd0.ne' hd1.ne')
  have hQeq : Q = witnessBlock k := by
    have hDdet : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hDunit
    calc Q = Q * (D * D⁻¹) := by rw [Matrix.mul_nonsing_inv D hDdet, Matrix.mul_one]
      _ = (Q * R) * D⁻¹ := by rw [hReq, Matrix.mul_assoc]
      _ = (witnessBlock k * D) * D⁻¹ := by rw [hQR]
      _ = witnessBlock k * (D * D⁻¹) := Matrix.mul_assoc _ _ _
      _ = witnessBlock k := by rw [Matrix.mul_nonsing_inv D hDdet, Matrix.mul_one]
  exact ⟨hReq, hQeq⟩

private theorem classical_scale_witnessBlock (h26 : 2 ≤ 6) (k : Fin 3) :
    (classicalFramework h26).scale (witnessBlock k) = 1 ∧
      (classicalFramework h26).normalize (witnessBlock k) = witnessBlock k := by
  have hd : Matrix.diagonal ![(1 : ℝ), 1] = 1 := by
    ext r c; fin_cases r <;> fin_cases c <;> simp
  have hqr := thinQR_diag_unique h26 k 1 1 zero_lt_one zero_lt_one
  rw [hd, Matrix.mul_one] at hqr
  have hsc : (classicalFramework h26).scale (witnessBlock k) = 1 := by
    rw [classicalFramework_scale]; exact hqr.1
  refine ⟨hsc, ?_⟩
  rw [BlockFramework.normalize_def, hsc, mat_inv_one_2, Matrix.mul_one]

private theorem classical_scale_witnessInit (h26 : 2 ≤ 6) :
    (classicalFramework h26).scale witnessInit = witnessDiag ∧
      (classicalFramework h26).normalize witnessInit = witnessBlock 0 := by
  have hqr := thinQR_diag_unique h26 0 2 1 (by norm_num) zero_lt_one
  have hR : (classicalFramework h26).scale witnessInit = witnessDiag := by
    rw [classicalFramework_scale, witnessInit_eq_block_mul_diag, witnessDiag]
    exact hqr.1
  refine ⟨hR, ?_⟩
  have hdet : IsUnit witnessDiag.det := (Matrix.isUnit_iff_isUnit_det _).mp witnessDiag_isUnit
  rw [BlockFramework.normalize_def, hR, witnessInit_eq_block_mul_diag, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]

private theorem loopInterchange_scale_witnessBlock (k : Fin 3) :
    (loopInterchangeFramework 6 2).scale (witnessBlock k) = 1 ∧
      (loopInterchangeFramework 6 2).normalize (witnessBlock k) = witnessBlock k := by
  have hcn : colNorm (witnessBlock k) = fun _ ↦ 1 := by
    funext c
    rw [colNorm_def, vecNorm_def, Fin.sum_univ_six]
    fin_cases k <;> fin_cases c <;> simp [witnessBlock, Matrix.col_apply]
  have hsc : (loopInterchangeFramework 6 2).scale (witnessBlock k) = 1 := by
    rw [loopInterchangeFramework_scale, hcn, Matrix.diagonal_one]
  refine ⟨hsc, ?_⟩
  rw [BlockFramework.normalize_def, hsc, mat_inv_one_2, Matrix.mul_one]

private theorem loopInterchange_scale_witnessInit :
    (loopInterchangeFramework 6 2).scale witnessInit = witnessDiag ∧
      (loopInterchangeFramework 6 2).normalize witnessInit = witnessBlock 0 := by
  have hcn : colNorm witnessInit = ![2, 1] := by
    funext c
    rw [colNorm_def, vecNorm_def, Fin.sum_univ_six, witnessInit_eq_block_mul_diag]
    fin_cases c <;>
      simp [witnessBlock, witnessDiag, Matrix.col_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have hsc : (loopInterchangeFramework 6 2).scale witnessInit = witnessDiag := by
    rw [loopInterchangeFramework_scale, hcn, witnessDiag]
  refine ⟨hsc, ?_⟩
  have hdet : IsUnit witnessDiag.det := (Matrix.isUnit_iff_isUnit_det _).mp witnessDiag_isUnit
  rw [BlockFramework.normalize_def, hsc, witnessInit_eq_block_mul_diag, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]

private noncomputable def witnessGlobalBlock (k : Fin 3) : Matrix (Fin 6) (Fin 2) ℝ :=
  (Real.sqrt 5)⁻¹ • (witnessBlock k * witnessDiag)

private theorem frobInner_witnessGlobalBlock (k m : Fin 3) :
    frobInner (witnessGlobalBlock k) (witnessGlobalBlock m) = if k = m then 1 else 0 := by
  have hraw : frobInner (witnessBlock k * witnessDiag) (witnessBlock m * witnessDiag) =
      if k = m then 5 else 0 := by
    rw [frobInner_def, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (witnessBlock k)ᵀ,
      witnessBlock_orthonormal k m]
    by_cases hkm : k = m
    · rw [ite_eq_left hkm, ite_eq_left hkm, Matrix.one_mul]
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply,
        Matrix.transpose_apply, witnessDiag, Matrix.diagonal_apply]
      norm_num
    · rw [ite_eq_right hkm, ite_eq_right hkm, Matrix.zero_mul, Matrix.mul_zero, Matrix.trace_zero]
  have hsqrt : (Real.sqrt 5)⁻¹ * (Real.sqrt 5)⁻¹ * 5 = 1 := by
    have hsq : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 5 ≠ 0 := by positivity
    field_simp [hne]
    linarith
  rw [witnessGlobalBlock, witnessGlobalBlock, frobInner_def, Matrix.transpose_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
    smul_eq_mul, ← frobInner_def, hraw]
  by_cases hkm : k = m
  · rw [ite_eq_left hkm, ite_eq_left hkm, ← mul_assoc, hsqrt]
  · rw [ite_eq_right hkm, ite_eq_right hkm, mul_zero, mul_zero]

private theorem global_scale_witnessGlobalBlock (k : Fin 3) :
    (globalFramework 6 2).scale (witnessGlobalBlock k) = 1 ∧
      (globalFramework 6 2).normalize (witnessGlobalBlock k) = witnessGlobalBlock k := by
  have hfn : frobNorm (witnessGlobalBlock k) = 1 := by
    rw [frobNorm_def, frobInner_witnessGlobalBlock k k, ite_eq_left rfl, Real.sqrt_one]
  have hsc : (globalFramework 6 2).scale (witnessGlobalBlock k) = 1 := by
    rw [globalFramework_scale, hfn, one_smul]
  refine ⟨hsc, ?_⟩
  rw [BlockFramework.normalize_def, hsc, mat_inv_one_2, Matrix.mul_one]

private theorem global_scale_witnessInit :
    IsUnit ((globalFramework 6 2).scale witnessInit) ∧
      (globalFramework 6 2).normalize witnessInit = witnessGlobalBlock 0 := by
  have hne : witnessInit ≠ 0 := by
    intro h0
    have h := congrFun (congrFun h0 0) 0
    simp [witnessInit, witnessB] at h
  refine ⟨(globalFramework_scale_isUnit_iff (by norm_num)).mpr hne, ?_⟩
  rw [globalFramework_normalize_eq hne, frobNorm_witnessInit, witnessInit_eq_block_mul_diag,
    witnessGlobalBlock]

/-- Unified non-breakdown verification helper for any framework `F` and `prd`-orthonormal
3-block basis `E 0, E 1, E 2` closed under `A`. -/
private theorem witness_rba_nonbreakdown_of_basis (F : BlockFramework 6 2)
    (A : Matrix (Fin 6) (Fin 6) ℝ) (E : Fin 3 → Matrix (Fin 6) (Fin 2) ℝ) (c : ℝ)
    (hinitN : F.normalize witnessInit = E 0)
    (hBsc : ∀ k : Fin 3, F.scale (E k) = 1)
    (hBN : ∀ k : Fin 3, F.normalize (E k) = E k)
    (hprd : ∀ k m : Fin 3, F.prd (E k) (E m) = if k = m then 1 else 0)
    (hsmul : ∀ (X Y : Matrix (Fin 6) (Fin 2) ℝ) (r : ℝ), F.prd X (r • Y) = r • F.prd X Y)
    (hA0 : A * E 0 = E 0 + E 1)
    (hA1 : A * E 1 = c • E 0 + (2 : ℝ) • E 1 + E 2) :
    ∀ k < 2, IsUnit (rbaSubdiag F A witnessInit k) := by
  have hV0 : rbaV F A witnessInit 0 = E 0 := by rw [rbaV_zero, hinitN]
  have hres0 : rbaRes F A witnessInit 0 = E 1 := by
    rw [rbaRes_def, rbaMgsFinalRes_def]
    change rbaMgsRes F (fun j : Fin 1 ↦ rbaV F A witnessInit j) (A * rbaV F A witnessInit 0)
      (Fin.succ 0) = E 1
    have h0c : (0 : Fin 1).castSucc = 0 := rfl
    rw [rbaMgsRes_succ, rbaMgsCoeff_def, h0c, rbaMgsRes_zero, Fin.val_zero, hV0, hA0,
      F.prd_add_right, hprd 0 0, hprd 0 1, ite_eq_left rfl, ite_eq_right (by decide), add_zero,
      Matrix.mul_one, add_sub_cancel_left]
  have hsub0 : rbaSubdiag F A witnessInit 0 = 1 := by rw [rbaSubdiag_def, hres0, hBsc 1]
  have hV1 : rbaV F A witnessInit 1 = E 1 := by rw [rbaV_succ, hres0, hBN 1]
  have hres1 : rbaRes F A witnessInit 1 = E 2 := by
    rw [rbaRes_def, rbaMgsFinalRes_def]
    change rbaMgsRes F (fun j : Fin 2 ↦ rbaV F A witnessInit j) (A * rbaV F A witnessInit 1)
      (Fin.succ 1) = E 2
    have h0cast : (0 : Fin 2).castSucc = 0 := rfl
    have h1cast : (1 : Fin 2).castSucc = (0 : Fin 2).succ := rfl
    rw [rbaMgsRes_succ, rbaMgsCoeff_def, h1cast, rbaMgsRes_succ, rbaMgsCoeff_def, h0cast,
      rbaMgsRes_zero]
    have hf0 : rbaV F A witnessInit (0 : Fin 2) = E 0 := hV0
    have hf1 : rbaV F A witnessInit (1 : Fin 2) = E 1 := hV1
    rw [hf0, hf1, hV1, hA1]
    have hp0 : F.prd (E 0) (c • E 0 + (2 : ℝ) • E 1 + E 2) = c • 1 := by
      rw [F.prd_add_right, F.prd_add_right, hsmul, hsmul, hprd 0 0, hprd 0 1, hprd 0 2,
        ite_eq_left rfl, ite_eq_right (by decide), ite_eq_right (by decide), smul_zero,
        add_zero, add_zero]
    rw [hp0, Matrix.mul_smul, Matrix.mul_one]
    have hrem : c • E 0 + (2 : ℝ) • E 1 + E 2 - c • E 0 = (2 : ℝ) • E 1 + E 2 := by abel
    rw [hrem]
    have hp1 : F.prd (E 1) ((2 : ℝ) • E 1 + E 2) = (2 : ℝ) • 1 := by
      rw [F.prd_add_right, hsmul, hprd 1 1, hprd 1 2, ite_eq_left rfl,
        ite_eq_right (by decide), add_zero]
    rw [hp1, Matrix.mul_smul, Matrix.mul_one]
    abel
  have hsub1 : rbaSubdiag F A witnessInit 1 = 1 := by rw [rbaSubdiag_def, hres1, hBsc 2]
  intro k hk
  interval_cases k
  · rw [hsub0]; exact isUnit_one
  · rw [hsub1]; exact isUnit_one

/-- Unified RBL non-breakdown verification helper for symmetric `witnessSymA`. -/
private theorem witness_rbl_nonbreakdown_of_basis (F : BlockFramework 6 2)
    (E : Fin 3 → Matrix (Fin 6) (Fin 2) ℝ)
    (hinitN : F.normalize witnessInit = E 0)
    (hBsc : ∀ k : Fin 3, F.scale (E k) = 1)
    (hBN : ∀ k : Fin 3, F.normalize (E k) = E k)
    (hprd : ∀ k m : Fin 3, F.prd (E k) (E m) = if k = m then 1 else 0)
    (hsmul : ∀ (X Y : Matrix (Fin 6) (Fin 2) ℝ) (r : ℝ), F.prd X (r • Y) = r • F.prd X Y)
    (hA0 : witnessSymA * E 0 = E 0 + E 1)
    (hA1 : witnessSymA * E 1 = (1 : ℝ) • E 0 + (2 : ℝ) • E 1 + E 2) :
    ∀ k < 2, IsUnit (rblSubdiag F witnessSymA witnessInit k) := by
  have hV0 : rblV F witnessSymA witnessInit 0 = E 0 := by rw [rblV_zero, hinitN]
  have hpre0 : rblPreRes F witnessSymA witnessInit 0 = E 0 + E 1 := by
    rw [rblPreRes_zero, hV0, hA0]
  have hdiag0 : rblDiag F witnessSymA witnessInit 0 = 1 := by
    rw [rblDiag_def, hV0, hpre0, F.prd_add_right, hprd 0 0, hprd 0 1, ite_eq_left rfl,
      ite_eq_right (by decide), add_zero]
  have hres0 : rblRes F witnessSymA witnessInit 0 = E 1 := by
    rw [rblRes_def, hpre0, hV0, hdiag0, Matrix.mul_one, add_sub_cancel_left]
  have hsub0 : rblSubdiag F witnessSymA witnessInit 0 = 1 := by
    rw [rblSubdiag_def, hres0, hBsc 1]
  have hV1 : rblV F witnessSymA witnessInit 1 = E 1 := by
    rw [rblV_succ, hres0, hBN 1]
  have hpre1 : rblPreRes F witnessSymA witnessInit 1 = (2 : ℝ) • E 1 + E 2 := by
    rw [rblPreRes_succ, hV1, hV0, hsub0, Matrix.transpose_one, Matrix.mul_one, hA1, one_smul]
    abel
  have hdiag1 : rblDiag F witnessSymA witnessInit 1 = (2 : ℝ) • 1 := by
    rw [rblDiag_def, hV1, hpre1, F.prd_add_right, hsmul, hprd 1 1, hprd 1 2, ite_eq_left rfl,
      ite_eq_right (by decide), add_zero]
  have hres1 : rblRes F witnessSymA witnessInit 1 = E 2 := by
    rw [rblRes_def, hpre1, hV1, hdiag1, Matrix.mul_smul, Matrix.mul_one]
    abel
  have hsub1 : rblSubdiag F witnessSymA witnessInit 1 = 1 := by
    rw [rblSubdiag_def, hres1, hBsc 2]
  intro k hk
  interval_cases k
  · rw [hsub0]; exact isUnit_one
  · rw [hsub1]; exact isUnit_one

/-! ### Concrete Counterexamples (Errata 1 & 2) and Joint Non-Vacuity Witnesses -/

/-- **Erratum 1 (concrete non-breakdown counterexample, `paper_main.tex:648`)**:
on the concrete non-degenerate symmetric system `(witnessSymA, witnessB, witnessOmega)`
with `n = 6, ℓ = 2, q = 2`, ALL standing hypotheses of `RGBA` and `RGBL` hold simultaneously
(`A.IsSymm`, `IsUnit (scale Ω₂)`, `∀ k < 2, IsUnit (subdiag k)`), yet eq. `\eqref{proj_fab}`
fails at `j = 0` under the paper's `ξ = ‖V₁‖_F = 1`, while holding for all polynomials of
degree `< 2` under the sharp repair `ξ = ‖Ω₂‖_F = √5`. -/
theorem erratum_global_xi_counterexample :
    let F := globalFramework 6 2
    witnessSymA.IsSymm ∧
    IsUnit (F.scale witnessInit) ∧
    (∀ k < 2, IsUnit (rbaSubdiag F witnessSymA witnessInit k)) ∧
    (∀ k < 2, IsUnit (rblSubdiag F witnessSymA witnessInit k)) ∧
    ((Polynomial.aeval witnessSymA (1 : ℝ[X])).mulVec witnessB ≠
      (rbaVMat F witnessSymA witnessInit 2).mulVec
        ((Polynomial.aeval (rbaHMat F witnessSymA witnessInit 2) (1 : ℝ[X])).mulVec
          (frobNorm (rbaV F witnessSymA witnessInit 0) •
            firstBlockVec 2 2 (by norm_num) (by norm_num)))) ∧
    ((Polynomial.aeval witnessSymA (1 : ℝ[X])).mulVec witnessB ≠
      (rblVMat F witnessSymA witnessInit 2).mulVec
        ((Polynomial.aeval (rblTMat F witnessSymA witnessInit 2) (1 : ℝ[X])).mulVec
          (frobNorm (rblV F witnessSymA witnessInit 0) •
            firstBlockVec 2 2 (by norm_num) (by norm_num)))) ∧
    (∀ p : ℝ[X], p.natDegree < 2 →
      (Polynomial.aeval witnessSymA p).mulVec witnessB =
        (rblVMat F witnessSymA witnessInit 2).mulVec
          ((Polynomial.aeval (rblTMat F witnessSymA witnessInit 2) p).mulVec
            (frobNorm witnessInit • firstBlockVec 2 2 (by norm_num) (by norm_num)))) := by
  intro F
  have hprd : ∀ k m : Fin 3,
      F.prd (witnessGlobalBlock k) (witnessGlobalBlock m) = if k = m then 1 else 0 := by
    intro k m
    rw [globalFramework_prd, frobInner_witnessGlobalBlock]
    by_cases hkm : k = m
    · rw [ite_eq_left hkm, ite_eq_left hkm, one_smul]
    · rw [ite_eq_right hkm, ite_eq_right hkm, zero_smul]
  have hsmul : ∀ (X Y : Matrix (Fin 6) (Fin 2) ℝ) (r : ℝ), F.prd X (r • Y) = r • F.prd X Y := by
    intro X Y r
    simp [F, globalFramework_prd, frobInner_def, Matrix.mul_smul, Matrix.trace_smul, smul_smul]
  have hA0 : witnessSymA * witnessGlobalBlock 0 = witnessGlobalBlock 0 + witnessGlobalBlock 1 := by
    simp only [witnessGlobalBlock, Matrix.mul_smul, ← Matrix.mul_assoc, witnessSymA_mul_block0,
      Matrix.add_mul, smul_add]
  have hA1 : witnessSymA * witnessGlobalBlock 1 =
      (1 : ℝ) • witnessGlobalBlock 0 + (2 : ℝ) • witnessGlobalBlock 1 + witnessGlobalBlock 2 := by
    simp only [witnessGlobalBlock, Matrix.mul_smul, ← Matrix.mul_assoc, witnessSymA_mul_block1,
      Matrix.add_mul, Matrix.smul_mul, smul_add, smul_comm (Real.sqrt 5)⁻¹]
  have hsub_rba : ∀ k < 2, IsUnit (rbaSubdiag F witnessSymA witnessInit k) :=
    witness_rba_nonbreakdown_of_basis F witnessSymA witnessGlobalBlock 1
      global_scale_witnessInit.2 (fun k ↦ (global_scale_witnessGlobalBlock k).1)
      (fun k ↦ (global_scale_witnessGlobalBlock k).2) hprd hsmul hA0 hA1
  have hsub_rbl : ∀ k < 2, IsUnit (rblSubdiag F witnessSymA witnessInit k) :=
    witness_rbl_nonbreakdown_of_basis F witnessGlobalBlock
      global_scale_witnessInit.2 (fun k ↦ (global_scale_witnessGlobalBlock k).1)
      (fun k ↦ (global_scale_witnessGlobalBlock k).2) hprd hsmul hA0 hA1
  refine ⟨witnessSymA_isSymm, global_scale_witnessInit.1, hsub_rba, hsub_rbl,
    erratum_global_xi_fails_rba (by norm_num) witnessSymA witnessB witnessOmega
      witnessB_ne_zero frobNorm_witnessInit_ne_one,
    erratum_global_xi_fails_rbl (by norm_num) witnessSymA witnessB witnessOmega
      witnessB_ne_zero frobNorm_witnessInit_ne_one,
    fun p hp ↦ rgbl_poly_exact (by norm_num) witnessSymA witnessB witnessOmega
      global_scale_witnessInit.1 hsub_rbl p hp⟩

/-- **Erratum 2 (concrete counterexample, eq. `\eqref{startBlock}`, `paper_main.tex:272`)**:
for `b = (2, 0, 0, 0, 0, 0)ᵀ` (`‖b‖₂ = 2 ≠ 1`) and `Q̂₁ = (0, 1, 0, 0, 0, 0)ᵀ`, `Q̂₁` has
orthonormal columns orthogonal to `b / ‖b‖₂`, yet `[b, Q̂₁]` fails `V₁ᵀ V₁ = I₂`, whereas the
repaired `[b / ‖b‖₂, Q̂₁]` is orthonormal and recovers `b` on scaling by `‖b‖₂`. -/
theorem erratum_startBlock_counterexample :
    witnessOmega.IsUnitaryCols ∧
    (∀ k : Fin 1, dotProduct ((vecNorm witnessB)⁻¹ • witnessB) (witnessOmega.col k) = 0) ∧
    ¬ (prependVec witnessB witnessOmega).IsUnitaryCols ∧
    (prependVec ((vecNorm witnessB)⁻¹ • witnessB) witnessOmega).IsUnitaryCols ∧
    vecNorm witnessB • (prependVec ((vecNorm witnessB)⁻¹ • witnessB) witnessOmega).col 0 =
      witnessB := by
  have hQ : witnessOmega.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]
    ext i j
    fin_cases i; fin_cases j
    simp [witnessOmega, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply]
  have horth : ∀ k : Fin 1,
      dotProduct ((vecNorm witnessB)⁻¹ • witnessB) (witnessOmega.col k) = 0 := by
    intro k; fin_cases k
    simp [dotProduct, witnessB, witnessOmega, Matrix.col_apply]
  have hb1 : vecNorm witnessB ≠ 1 := by rw [vecNorm_witnessB]; norm_num
  have hrep := erratum_startBlock_repair witnessB witnessOmega witnessB_ne_zero hQ horth
  exact ⟨hQ, horth, erratum_startBlock_fails witnessB witnessOmega hb1, hrep.1, hrep.2⟩

/-- **Joint standing-hypothesis non-vacuity witness (symmetric case, `n = 6, ℓ = 2, q = 2`)**:
`witnessSymA` is non-diagonal and symmetric, and `(witnessSymA, witnessB, witnessOmega)`
simultaneously satisfies all standing non-breakdown hypotheses of `RCBA`, `RCBL`, `RGBA`, `RGBL`,
`RLBA`, and `RLBL` with `q = 2, ℓ = 2`. -/
theorem nonvacuity_symmetric_all_methods :
    let h26 : 2 ≤ 6 := by norm_num
    witnessSymA.IsSymm ∧ witnessSymA ≠ 1 ∧ witnessB ≠ 0 ∧
    IsUnit ((classicalFramework h26).scale witnessInit) ∧
    (∀ k < 2, IsUnit (rbaSubdiag (classicalFramework h26) witnessSymA witnessInit k)) ∧
    (∀ k < 2, IsUnit (rblSubdiag (classicalFramework h26) witnessSymA witnessInit k)) ∧
    IsUnit ((globalFramework 6 2).scale witnessInit) ∧
    (∀ k < 2, IsUnit (rbaSubdiag (globalFramework 6 2) witnessSymA witnessInit k)) ∧
    (∀ k < 2, IsUnit (rblSubdiag (globalFramework 6 2) witnessSymA witnessInit k)) ∧
    IsUnit ((loopInterchangeFramework 6 2).scale witnessInit) ∧
    (∀ k < 2, IsUnit (rbaSubdiag (loopInterchangeFramework 6 2) witnessSymA witnessInit k)) ∧
    (∀ k < 2, IsUnit (rblSubdiag (loopInterchangeFramework 6 2) witnessSymA witnessInit k)) := by
  intro h26
  have hcl_prd : ∀ k m : Fin 3,
      (classicalFramework h26).prd (witnessBlock k) (witnessBlock m) = if k = m then 1 else 0 :=
    fun k m ↦ by rw [classicalFramework_prd]; exact witnessBlock_orthonormal k m
  have hcl_smul : ∀ (X Y : Matrix (Fin 6) (Fin 2) ℝ) (r : ℝ),
      (classicalFramework h26).prd X (r • Y) = r • (classicalFramework h26).prd X Y := by
    intro X Y r; simp [classicalFramework_prd, Matrix.mul_smul]
  have hli_prd : ∀ k m : Fin 3,
      (loopInterchangeFramework 6 2).prd (witnessBlock k) (witnessBlock m) =
        if k = m then 1 else 0 := by
    intro k m
    rw [loopInterchangeFramework_prd, witnessBlock_orthonormal k m]
    by_cases hkm : k = m
    · rw [ite_eq_left hkm]; ext r c; fin_cases r <;> fin_cases c <;> simp
    · rw [ite_eq_right hkm]; ext r c; fin_cases r <;> fin_cases c <;> simp
  have hli_smul : ∀ (X Y : Matrix (Fin 6) (Fin 2) ℝ) (r : ℝ),
      (loopInterchangeFramework 6 2).prd X (r • Y) =
        r • (loopInterchangeFramework 6 2).prd X Y := by
    intro X Y r
    ext i j
    by_cases hij : i = j
    · subst hij; simp [loopInterchangeFramework_prd, Matrix.mul_smul]
    · simp [loopInterchangeFramework_prd, hij]
  have hgl := erratum_global_xi_counterexample
  refine ⟨witnessSymA_isSymm, witnessSymA_ne_one, witnessB_ne_zero,
    (by rw [(classical_scale_witnessInit h26).1]; exact witnessDiag_isUnit),
    witness_rba_nonbreakdown_of_basis (classicalFramework h26) witnessSymA witnessBlock 1
      (classical_scale_witnessInit h26).2 (fun k ↦ (classical_scale_witnessBlock h26 k).1)
      (fun k ↦ (classical_scale_witnessBlock h26 k).2) hcl_prd hcl_smul
      witnessSymA_mul_block0 witnessSymA_mul_block1,
    witness_rbl_nonbreakdown_of_basis (classicalFramework h26) witnessBlock
      (classical_scale_witnessInit h26).2 (fun k ↦ (classical_scale_witnessBlock h26 k).1)
      (fun k ↦ (classical_scale_witnessBlock h26 k).2) hcl_prd hcl_smul
      witnessSymA_mul_block0 witnessSymA_mul_block1,
    hgl.2.1, hgl.2.2.1, hgl.2.2.2.1,
    (by rw [loopInterchange_scale_witnessInit.1]; exact witnessDiag_isUnit),
    witness_rba_nonbreakdown_of_basis (loopInterchangeFramework 6 2) witnessSymA witnessBlock 1
      loopInterchange_scale_witnessInit.2 (fun k ↦ (loopInterchange_scale_witnessBlock k).1)
      (fun k ↦ (loopInterchange_scale_witnessBlock k).2) hli_prd hli_smul
      witnessSymA_mul_block0 witnessSymA_mul_block1,
    witness_rbl_nonbreakdown_of_basis (loopInterchangeFramework 6 2) witnessBlock
      loopInterchange_scale_witnessInit.2 (fun k ↦ (loopInterchange_scale_witnessBlock k).1)
      (fun k ↦ (loopInterchange_scale_witnessBlock k).2) hli_prd hli_smul
      witnessSymA_mul_block0 witnessSymA_mul_block1⟩

/-- **Joint standing-hypothesis non-vacuity witness (non-symmetric case, `n = 6, ℓ = 2, q = 2`)**:
`witnessNonSymA` is non-symmetric, and `(witnessNonSymA, witnessB, witnessOmega)` simultaneously
satisfies all standing non-breakdown hypotheses of `RCBA`, `RGBA`, and `RLBA` with
`q = 2, ℓ = 2`. -/
theorem nonvacuity_nonsymmetric_all_methods :
    let h26 : 2 ≤ 6 := by norm_num
    ¬ witnessNonSymA.IsSymm ∧ witnessB ≠ 0 ∧
    IsUnit ((classicalFramework h26).scale witnessInit) ∧
    (∀ k < 2, IsUnit (rbaSubdiag (classicalFramework h26) witnessNonSymA witnessInit k)) ∧
    IsUnit ((globalFramework 6 2).scale witnessInit) ∧
    (∀ k < 2, IsUnit (rbaSubdiag (globalFramework 6 2) witnessNonSymA witnessInit k)) ∧
    IsUnit ((loopInterchangeFramework 6 2).scale witnessInit) ∧
    (∀ k < 2, IsUnit (rbaSubdiag (loopInterchangeFramework 6 2) witnessNonSymA witnessInit k)) := by
  intro h26
  have hcl_prd : ∀ k m : Fin 3,
      (classicalFramework h26).prd (witnessBlock k) (witnessBlock m) = if k = m then 1 else 0 :=
    fun k m ↦ by rw [classicalFramework_prd]; exact witnessBlock_orthonormal k m
  have hcl_smul : ∀ (X Y : Matrix (Fin 6) (Fin 2) ℝ) (r : ℝ),
      (classicalFramework h26).prd X (r • Y) = r • (classicalFramework h26).prd X Y := by
    intro X Y r; simp [classicalFramework_prd, Matrix.mul_smul]
  have hgl_prd : ∀ k m : Fin 3,
      (globalFramework 6 2).prd (witnessGlobalBlock k) (witnessGlobalBlock m) =
        if k = m then 1 else 0 := by
    intro k m
    rw [globalFramework_prd, frobInner_witnessGlobalBlock]
    by_cases hkm : k = m
    · rw [ite_eq_left hkm, ite_eq_left hkm, one_smul]
    · rw [ite_eq_right hkm, ite_eq_right hkm, zero_smul]
  have hgl_smul : ∀ (X Y : Matrix (Fin 6) (Fin 2) ℝ) (r : ℝ),
      (globalFramework 6 2).prd X (r • Y) = r • (globalFramework 6 2).prd X Y := by
    intro X Y r
    simp [globalFramework_prd, frobInner_def, Matrix.mul_smul, Matrix.trace_smul, smul_smul]
  have hgl_A0 : witnessNonSymA * witnessGlobalBlock 0 =
      witnessGlobalBlock 0 + witnessGlobalBlock 1 := by
    simp only [witnessGlobalBlock, Matrix.mul_smul, ← Matrix.mul_assoc, witnessNonSymA_mul_block0,
      Matrix.add_mul, smul_add]
  have hgl_A1 : witnessNonSymA * witnessGlobalBlock 1 =
      (2 : ℝ) • witnessGlobalBlock 0 + (2 : ℝ) • witnessGlobalBlock 1 + witnessGlobalBlock 2 := by
    simp only [witnessGlobalBlock, Matrix.mul_smul, ← Matrix.mul_assoc, witnessNonSymA_mul_block1,
      Matrix.add_mul, Matrix.smul_mul, smul_add, smul_comm (Real.sqrt 5)⁻¹]
  have hli_prd : ∀ k m : Fin 3,
      (loopInterchangeFramework 6 2).prd (witnessBlock k) (witnessBlock m) =
        if k = m then 1 else 0 := by
    intro k m
    rw [loopInterchangeFramework_prd, witnessBlock_orthonormal k m]
    by_cases hkm : k = m
    · rw [ite_eq_left hkm]; ext r c; fin_cases r <;> fin_cases c <;> simp
    · rw [ite_eq_right hkm]; ext r c; fin_cases r <;> fin_cases c <;> simp
  have hli_smul : ∀ (X Y : Matrix (Fin 6) (Fin 2) ℝ) (r : ℝ),
      (loopInterchangeFramework 6 2).prd X (r • Y) =
        r • (loopInterchangeFramework 6 2).prd X Y := by
    intro X Y r
    ext i j
    by_cases hij : i = j
    · subst hij; simp [loopInterchangeFramework_prd, Matrix.mul_smul]
    · simp [loopInterchangeFramework_prd, hij]
  refine ⟨witnessNonSymA_not_isSymm, witnessB_ne_zero,
    (by rw [(classical_scale_witnessInit h26).1]; exact witnessDiag_isUnit),
    witness_rba_nonbreakdown_of_basis (classicalFramework h26) witnessNonSymA witnessBlock 2
      (classical_scale_witnessInit h26).2 (fun k ↦ (classical_scale_witnessBlock h26 k).1)
      (fun k ↦ (classical_scale_witnessBlock h26 k).2) hcl_prd hcl_smul
      witnessNonSymA_mul_block0 witnessNonSymA_mul_block1,
    global_scale_witnessInit.1,
    witness_rba_nonbreakdown_of_basis (globalFramework 6 2) witnessNonSymA witnessGlobalBlock 2
      global_scale_witnessInit.2 (fun k ↦ (global_scale_witnessGlobalBlock k).1)
      (fun k ↦ (global_scale_witnessGlobalBlock k).2) hgl_prd hgl_smul hgl_A0 hgl_A1,
    (by rw [loopInterchange_scale_witnessInit.1]; exact witnessDiag_isUnit),
    witness_rba_nonbreakdown_of_basis (loopInterchangeFramework 6 2) witnessNonSymA witnessBlock 2
      loopInterchange_scale_witnessInit.2 (fun k ↦ (loopInterchange_scale_witnessBlock k).1)
      (fun k ↦ (loopInterchange_scale_witnessBlock k).2) hli_prd hli_smul
      witnessNonSymA_mul_block0 witnessNonSymA_mul_block1⟩

end

end Papers.arxiv_2608_13714
