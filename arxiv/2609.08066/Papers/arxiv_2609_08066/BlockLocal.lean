module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohit Sinha, "Finite-Precision Symmetric Krylov Methods: Exact Rounding Examples, Block Paige
Identities, and a Variable-Block Lanczos Model", arXiv:2609.08066,
https://arxiv.org/abs/2609.08066. Original paper copyright (c) 2026 Mohit Sinha, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2609_08066.FloatVectorOps
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.IsDiag

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Variable-Block Lanczos Arithmetic, Orthogonalization, and One-Step Recurrence

Formalizes the local finite-precision variable-block Lanczos step of `arXiv:2609.08066` under
standard Lean axioms.

## Main declarations
- `blockMatvecErrBound`, `blockAlphaErrBound`, `blockRawErrBound`, `blockSvdThreshold`,
  `BlockStepArithmetic`, `blockStepArithmetic_of_flMatOps`, `blockStepArithmetic_rnBinade`,
  `block_arithmetic_errors`.
- `BlockStepOrthogonalization`, `blockNextGramBound`, `blockTailFactor`, `blockFacErrBound`,
  `blockFacErr`, `thresholded_factorization`, `blockGramDefect`, `blockPrevAdjNorm`,
  `blockQrLowerBound`, `blockCurrentCoeffBound`, `current_block_coefficient_bound`,
  `blockAdjProdBound`, `local_block_recurrence`, `local_block_fin_three_witness`.

## Source correspondence
- `main.tex` (`arXiv:2609.08066`), Section 6.1–6.2
  (`\label{eq:matvec-error-bound}`, `\label{eq:alpha-error-bound}`, `\label{eq:raw-error-bound}`,
  `\label{ass:block-arithmetic}`, `\label{lem:block-arithmetic}`, `\label{eq:threshold}`,
  `\label{ass:block-orthogonalization}`, `\label{lem:thresholded-factorization}`,
  `\label{lem:current-block-coefficient}`, `\label{thm:local-block}`).
-/

public section

namespace Papers.arxiv_2609_08066

open FloatingPoint
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

section LocalBounds
variable {n rPrev rCur : ℕ}

/-- Computable matrix-block product error bound `ε_i^A = ‖γ_n |A| |V_i|‖_2`. -/
noncomputable def blockMatvecErrBound (u : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (VCur : Matrix (Fin n) (Fin rCur) ℝ) : ℝ :=
  Matrix.spectralNorm (gamma n u • (A.entryAbs * VCur.entryAbs))
/-- Computable diagonal-block projection error bound `ε_i^α`. -/
noncomputable def blockAlphaErrBound (u : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (VCur Y : Matrix (Fin n) (Fin rCur) ℝ) (AHat : Matrix (Fin rCur) (Fin rCur) ℝ) : ℝ :=
  Matrix.spectralNorm VCur * blockMatvecErrBound u A VCur +
    Matrix.spectralNorm (gamma n u • ((VCur.entryAbs)ᵀ * Y.entryAbs)) +
    Matrix.spectralNorm ((u / 2) • (AHat.entryAbs + (AHat.entryAbs)ᵀ))
/-- Computable raw-residual error bound `ε_i^R`. -/
noncomputable def blockRawErrBound (u : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (VPrev : Matrix (Fin n) (Fin rPrev) ℝ) (BCur : Matrix (Fin rCur) (Fin rPrev) ℝ)
    (VCur : Matrix (Fin n) (Fin rCur) ℝ) (ACur : Matrix (Fin rCur) (Fin rCur) ℝ)
    (Y PHatMinus PHatZero : Matrix (Fin n) (Fin rCur) ℝ) : ℝ :=
  blockMatvecErrBound u A VCur + Matrix.spectralNorm (gamma rPrev u •
      (VPrev.entryAbs * (BCur.entryAbs)ᵀ) + gamma rCur u • (VCur.entryAbs * ACur.entryAbs) +
    gamma 2 u • (Y.entryAbs + PHatMinus.entryAbs + PHatZero.entryAbs))
/-- Absolute singular-value truncation threshold `τ_i` for rank selection. -/
noncomputable def blockSvdThreshold (vartheta u : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (Y : Matrix (Fin n) (Fin rCur) ℝ) (BCur : Matrix (Fin rCur) (Fin rPrev) ℝ)
    (R : Matrix (Fin n) (Fin rCur) ℝ) : ℝ :=
  vartheta * u * max (max (Matrix.spectralNorm A) (Matrix.spectralNorm Y))
    (max (Matrix.spectralNorm BCur) (Matrix.spectralNorm R))

variable {vartheta u : ℝ} {A : Matrix (Fin n) (Fin n) ℝ} {VPrev : Matrix (Fin n) (Fin rPrev) ℝ}
  {BCur : Matrix (Fin rCur) (Fin rPrev) ℝ} {AHat ACur : Matrix (Fin rCur) (Fin rCur) ℝ}
  {VCur Y PHatMinus PHatZero R : Matrix (Fin n) (Fin rCur) ℝ}

theorem blockMatvecErrBound_def : blockMatvecErrBound u A VCur =
    Matrix.spectralNorm (gamma n u • (A.entryAbs * VCur.entryAbs)) := by rfl
theorem blockMatvecErrBound_nonneg : 0 ≤ blockMatvecErrBound u A VCur :=
  Matrix.spectralNorm_nonneg _
theorem blockAlphaErrBound_def : blockAlphaErrBound u A VCur Y AHat =
    Matrix.spectralNorm VCur * blockMatvecErrBound u A VCur +
      Matrix.spectralNorm (gamma n u • ((VCur.entryAbs)ᵀ * Y.entryAbs)) +
      Matrix.spectralNorm ((u / 2) • (AHat.entryAbs + (AHat.entryAbs)ᵀ)) := by rfl
theorem blockAlphaErrBound_nonneg : 0 ≤ blockAlphaErrBound u A VCur Y AHat := by
  rw [blockAlphaErrBound_def]; positivity [Matrix.spectralNorm_nonneg VCur,
    blockMatvecErrBound_nonneg (u := u) (A := A) (VCur := VCur),
    Matrix.spectralNorm_nonneg (gamma n u • ((VCur.entryAbs)ᵀ * Y.entryAbs)),
    Matrix.spectralNorm_nonneg ((u / 2) • (AHat.entryAbs + (AHat.entryAbs)ᵀ))]
theorem blockRawErrBound_def : blockRawErrBound u A VPrev BCur VCur ACur Y PHatMinus PHatZero =
    blockMatvecErrBound u A VCur + Matrix.spectralNorm (gamma rPrev u •
        (VPrev.entryAbs * (BCur.entryAbs)ᵀ) + gamma rCur u • (VCur.entryAbs * ACur.entryAbs) +
      gamma 2 u • (Y.entryAbs + PHatMinus.entryAbs + PHatZero.entryAbs)) := by rfl
theorem blockRawErrBound_nonneg :
    0 ≤ blockRawErrBound u A VPrev BCur VCur ACur Y PHatMinus PHatZero :=
  add_nonneg blockMatvecErrBound_nonneg (Matrix.spectralNorm_nonneg _)
theorem blockSvdThreshold_def : blockSvdThreshold vartheta u A Y BCur R =
    vartheta * u * max (max (Matrix.spectralNorm A) (Matrix.spectralNorm Y))
      (max (Matrix.spectralNorm BCur) (Matrix.spectralNorm R)) := by rfl
theorem blockSvdThreshold_nonneg (hv : 0 ≤ vartheta) (hu : 0 ≤ u) :
    0 ≤ blockSvdThreshold vartheta u A Y BCur R := by
  rw [blockSvdThreshold_def]; exact mul_nonneg (mul_nonneg hv hu)
    ((Matrix.spectralNorm_nonneg A).trans ((le_max_left _ _).trans (le_max_left _ _)))
end LocalBounds

section BlockArithmetic
/-- Componentwise floating-point arithmetic conditions for one block Lanczos step:
Higham `γ_s` bounds on `Y_i`, `Â_i`, `P̂_i^-`, `P̂_i^0`, symmetric `u / 2` averaging on `A_i`, and
`γ_2` two-step subtraction bound on `R_i` (`γ_0 = 0` when `rPrev = 0`). -/
structure BlockStepArithmetic {n rPrev rCur : ℕ} (u : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (VPrev : Matrix (Fin n) (Fin rPrev) ℝ) (BCur : Matrix (Fin rCur) (Fin rPrev) ℝ)
    (VCur Y : Matrix (Fin n) (Fin rCur) ℝ) (AHat ACur : Matrix (Fin rCur) (Fin rCur) ℝ)
    (PHatMinus PHatZero R : Matrix (Fin n) (Fin rCur) ℝ) : Prop where
  hu_nonneg : 0 ≤ u
  hnu : (n : ℝ) * u < 1
  hrCur_u : (rCur : ℝ) * u < 1
  hrPrev_u : (rPrev : ℝ) * u < 1
  h2u : (2 : ℝ) * u < 1
  hY : ∀ a b, |Y a b - (A * VCur) a b| ≤ gamma n u * (A.entryAbs * VCur.entryAbs) a b
  hAHat : ∀ a b, |AHat a b - (VCurᵀ * Y) a b| ≤ gamma n u * ((VCur.entryAbs)ᵀ * Y.entryAbs) a b
  hACur_symm : ACur.IsSymm
  hACur_avg : ∀ a b, |ACur a b - symPart AHat a b| ≤ (u / 2) * (|AHat a b| + |AHat b a|)
  hPHatMinus : ∀ a b, |PHatMinus a b - (VPrev * BCurᵀ) a b| ≤
    gamma rPrev u * (VPrev.entryAbs * (BCur.entryAbs)ᵀ) a b
  hPHatZero : ∀ a b, |PHatZero a b - (VCur * ACur) a b| ≤
    gamma rCur u * (VCur.entryAbs * ACur.entryAbs) a b
  hR : ∀ a b, |R a b - (Y a b - PHatMinus a b - PHatZero a b)| ≤
    gamma 2 u * (|Y a b| + |PHatMinus a b| + |PHatZero a b|)

private lemma entryAbs_transpose_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (Mᵀ).entryAbs = (M.entryAbs)ᵀ := by ext i j; simp [Matrix.entryAbs_apply]

/-- Concrete floating-point operations `flMatMulPermOp`, `flMatSymAvgOp`, and `flMatSubTwoOp`
satisfy `BlockStepArithmetic` under `IsFloatRound u` and exact halving in symmetric averaging. -/
theorem blockStepArithmetic_of_flMatOps {fl : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u)
    {n rPrev rCur : ℕ} (hnu : (n : ℝ) * u < 1) (hrCur_u : (rCur : ℝ) * u < 1)
    (hrPrev_u : (rPrev : ℝ) * u < 1) (h2u : (2 : ℝ) * u < 1)
    (σY σA : Equiv.Perm (Fin n)) (σP : Equiv.Perm (Fin rPrev)) (σQ : Equiv.Perm (Fin rCur))
    (A : Matrix (Fin n) (Fin n) ℝ) (VPrev : Matrix (Fin n) (Fin rPrev) ℝ)
    (BCur : Matrix (Fin rCur) (Fin rPrev) ℝ) (VCur : Matrix (Fin n) (Fin rCur) ℝ)
    (hWY : FlMatMulPermWithin fl (fun z ↦ IsFloatRound u z (fl z)) σY A VCur)
    (hWA : FlMatMulPermWithin fl (fun z ↦ IsFloatRound u z (fl z)) σA VCurᵀ
      (flMatMulPermOp fl σY A VCur))
    (hWSym : FlMatSymAvgWithin fl u (flMatMulPermOp fl σA VCurᵀ (flMatMulPermOp fl σY A VCur)))
    (hWP : FlMatMulPermWithin fl (fun z ↦ IsFloatRound u z (fl z)) σP VPrev BCurᵀ)
    (hWQ : FlMatMulPermWithin fl (fun z ↦ IsFloatRound u z (fl z)) σQ VCur
      (flMatSymAvgOp fl (flMatMulPermOp fl σA VCurᵀ (flMatMulPermOp fl σY A VCur))))
    (hWR : FlMatSubTwoWithin fl (fun z ↦ IsFloatRound u z (fl z))
      (flMatMulPermOp fl σY A VCur) (flMatMulPermOp fl σP VPrev BCurᵀ)
      (flMatMulPermOp fl σQ VCur
        (flMatSymAvgOp fl (flMatMulPermOp fl σA VCurᵀ (flMatMulPermOp fl σY A VCur))))) :
    let Y := flMatMulPermOp fl σY A VCur; let AHat := flMatMulPermOp fl σA VCurᵀ Y
    let ACur := flMatSymAvgOp fl AHat; let PHatMinus := flMatMulPermOp fl σP VPrev BCurᵀ
    let PHatZero := flMatMulPermOp fl σQ VCur ACur; let R := flMatSubTwoOp fl Y PHatMinus PHatZero
    BlockStepArithmetic u A VPrev BCur VCur Y AHat ACur PHatMinus PHatZero R :=
  ⟨hu, hnu, hrCur_u, hrPrev_u, h2u,
    fun a b ↦ abs_flMatMulPermOp_sub_mul_le_gamma hu hnu σY A VCur hWY a b,
    fun a b ↦ by simpa only [entryAbs_transpose_eq] using
      abs_flMatMulPermOp_sub_mul_le_gamma hu hnu σA VCurᵀ _ hWA a b,
    isSymm_flMatSymAvgOp _ _, fun a b ↦ abs_flMatSymAvgOp_sub_symPart_le hu hWSym a b,
    fun a b ↦ by simpa only [entryAbs_transpose_eq] using
      abs_flMatMulPermOp_sub_mul_le_gamma hu hrPrev_u σP VPrev BCurᵀ hWP a b,
    fun a b ↦ abs_flMatMulPermOp_sub_mul_le_gamma hu hrCur_u σQ VCur _ hWQ a b,
    fun a b ↦ abs_flMatSubTwoOp_sub_le_gamma hu h2u hWR a b⟩

/-- Unbounded-exponent binary round-to-nearest `rnBinade p` (`1 ≤ p`) satisfies
`BlockStepArithmetic` for `flMatMulOp`, `flMatSymAvgOp`, and `flMatSubTwoOp`. -/
theorem blockStepArithmetic_rnBinade {p : ℕ} (hp : 1 ≤ p) {n rPrev rCur : ℕ}
    (hnu : (n : ℝ) * unitRoundoff p < 1) (hrCur_u : (rCur : ℝ) * unitRoundoff p < 1)
    (hrPrev_u : (rPrev : ℝ) * unitRoundoff p < 1) (h2u : (2 : ℝ) * unitRoundoff p < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (VPrev : Matrix (Fin n) (Fin rPrev) ℝ)
    (BCur : Matrix (Fin rCur) (Fin rPrev) ℝ) (VCur : Matrix (Fin n) (Fin rCur) ℝ) :
    let fl := rnBinade p; let Y := flMatMulOp fl A VCur; let AHat := flMatMulOp fl VCurᵀ Y
    let ACur := flMatSymAvgOp fl AHat; let PHatMinus := flMatMulOp fl VPrev BCurᵀ
    let PHatZero := flMatMulOp fl VCur ACur; let R := flMatSubTwoOp fl Y PHatMinus PHatZero
    BlockStepArithmetic (unitRoundoff p) A VPrev BCur VCur Y AHat ACur PHatMinus PHatZero R := by
  set u := unitRoundoff p; have hu : 0 ≤ u := (unitRoundoff_pos p).le
  have hall : ∀ z : ℝ, IsFloatRound u z (rnBinade p z) := isFloatRound_rnBinade p
  have hMul : ∀ {l m k : ℕ} (X : Matrix (Fin l) (Fin m) ℝ) (Z : Matrix (Fin m) (Fin k) ℝ),
      FlMatMulPermWithin (rnBinade p) (fun z ↦ IsFloatRound u z (rnBinade p z))
        (Equiv.refl _) X Z :=
    fun _ _ ↦ (flMatMulPermWithin_iff _ _ _ _ _).mpr fun _ _ ↦ flDotPermWithin_of_forall hall _ _ _
  refine ⟨hu, hnu, hrCur_u, hrPrev_u, h2u,
    fun a b ↦ by simpa only [flMatMulOp_def] using
      abs_flMatMulPermOp_sub_mul_le_gamma hu hnu (Equiv.refl _) A VCur (hMul _ _) a b,
    fun a b ↦ by simpa only [flMatMulOp_def, entryAbs_transpose_eq] using
      abs_flMatMulPermOp_sub_mul_le_gamma hu hnu (Equiv.refl _) VCurᵀ _ (hMul _ _) a b,
    isSymm_flMatSymAvgOp _ _, ?_,
    fun a b ↦ by simpa only [flMatMulOp_def, entryAbs_transpose_eq] using
      abs_flMatMulPermOp_sub_mul_le_gamma hu hrPrev_u (Equiv.refl _) VPrev BCurᵀ (hMul _ _) a b,
    fun a b ↦ by simpa only [flMatMulOp_def] using
      abs_flMatMulPermOp_sub_mul_le_gamma hu hrCur_u (Equiv.refl _) VCur _ (hMul _ _) a b, ?_⟩
  · intro a b; set X := flMatMulOp (rnBinade p) VCurᵀ (flMatMulOp (rnBinade p) A VCur)
    have hpair : ∀ x y : ℝ, |rnBinade p (rnBinade p (x + y) / 2) - 1 / 2 * (x + y)| ≤
        (u / 2) * (|x| + |y|) := fun x y ↦ by
      obtain ⟨δ, hδ, hfl⟩ := (isFloatRound_iff _ _ _).mp (hall (x + y))
      have hh : rnBinade p (rnBinade p (x + y) / 2) = rnBinade p (x + y) / 2 := by
        rw [show (2 : ℝ) = (2 : ℝ) ^ (1 : ℤ) by norm_num, rnBinade_div_zpow_two,
          rnBinade_eq_self_of_isBinaryFloat hp (isBinaryFloat_rnBinade hp _)]
      rw [hh, hfl, show (x + y) * (1 + δ) / 2 - 1 / 2 * (x + y) = (δ / 2) * (x + y) by ring,
        abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul (by linarith) (abs_add_le _ _) (abs_nonneg _) (by positivity)
    rw [flMatSymAvgOp_apply, symPart_def]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
    split_ifs with hab
    · exact hpair (X a b) (X b a)
    · simpa only [add_comm (X b a), add_comm |X b a|] using hpair (X b a) (X a b)
  · intro a b
    set Y := flMatMulOp (rnBinade p) A VCur; set P := flMatMulOp (rnBinade p) VPrev BCurᵀ
    set Q := flMatMulOp (rnBinade p) VCur
      (flMatSymAvgOp (rnBinade p) (flMatMulOp (rnBinade p) VCurᵀ Y))
    obtain ⟨δ1, hδ1, hfl1⟩ := (isFloatRound_iff _ _ _).mp (hall (Y a b - P a b))
    obtain ⟨δ2, hδ2, hfl2⟩ := (isFloatRound_iff _ _ _).mp
      (hall (rnBinade p (Y a b - P a b) - Q a b))
    rw [flMatSubTwoOp_apply, hfl2, hfl1,
      show ((Y a b - P a b) * (1 + δ1) - Q a b) * (1 + δ2) - (Y a b - P a b - Q a b) =
        (δ1 + δ2 + δ1 * δ2) * (Y a b - P a b) - δ2 * Q a b by ring]
    have hfac : |δ1 + δ2 + δ1 * δ2| ≤ gamma 2 u := by
      have ha1 := abs_add_le (δ1 + δ2) (δ1 * δ2); rw [abs_mul] at ha1
      have hgam : (1 + u) ^ 2 - 1 ≤ gamma 2 u := by
        simpa using one_add_pow_sub_one_le_gamma (s := 2) hu h2u
      nlinarith [abs_add_le δ1 δ2, mul_le_mul hδ1 hδ2 (abs_nonneg _) hu]
    have hYP : |(δ1 + δ2 + δ1 * δ2) * (Y a b - P a b)| ≤ gamma 2 u * (|Y a b| + |P a b|) := by
      rw [abs_mul]; exact mul_le_mul hfac (abs_sub _ _) (abs_nonneg _) (gamma_nonneg hu h2u)
    have hQ : |δ2 * Q a b| ≤ gamma 2 u * |Q a b| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right
        (hδ2.trans (le_gamma_of_one_le (by omega) hu h2u)) (abs_nonneg _)
    linarith [abs_sub ((δ1 + δ2 + δ1 * δ2) * (Y a b - P a b)) (δ2 * Q a b)]
/-- At the initial block step (`rPrev = 0`), the previous-block term `VPrev * BCurᵀ` vanishes. -/
theorem mul_transpose_zero_of_rPrev_zero {n rCur : ℕ} (VPrev : Matrix (Fin n) (Fin 0) ℝ)
    (BCur : Matrix (Fin rCur) (Fin 0) ℝ) : VPrev * BCurᵀ = 0 := by ext i j; simp [Matrix.mul_apply]
/-- Errors in the diagonal and raw-residual blocks: for symmetric `A`, under `BlockStepArithmetic`,
`ACur` is symmetric and perturbations `EA`, `ER` satisfy `ACur = VCurᵀ * A * VCur + EA`
(`‖EA‖_2 ≤ ε_i^α`) and `R = A * VCur - VPrev * BCurᵀ - VCur * ACur + ER` (`‖ER‖_2 ≤ ε_i^R`). -/
theorem block_arithmetic_errors {n rPrev rCur : ℕ} {u : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {VPrev : Matrix (Fin n) (Fin rPrev) ℝ} {BCur : Matrix (Fin rCur) (Fin rPrev) ℝ}
    {VCur Y : Matrix (Fin n) (Fin rCur) ℝ} {AHat ACur : Matrix (Fin rCur) (Fin rCur) ℝ}
    {PHatMinus PHatZero R : Matrix (Fin n) (Fin rCur) ℝ}
    (hArith : BlockStepArithmetic u A VPrev BCur VCur Y AHat ACur PHatMinus PHatZero R) :
    ACur.IsSymm ∧
      (∃ EA : Matrix (Fin rCur) (Fin rCur) ℝ, ACur = VCurᵀ * A * VCur + EA ∧
        Matrix.spectralNorm EA ≤ blockAlphaErrBound u A VCur Y AHat) ∧
      (∃ ER : Matrix (Fin n) (Fin rCur) ℝ, R = A * VCur - VPrev * BCurᵀ - VCur * ACur + ER ∧
        Matrix.spectralNorm ER ≤
          blockRawErrBound u A VPrev BCur VCur ACur Y PHatMinus PHatZero) := by
  have hY_err : Matrix.spectralNorm (Y - A * VCur) ≤ blockMatvecErrBound u A VCur := by
    rw [blockMatvecErrBound_def]; exact spectralNorm_le_of_entryAbs_le fun a b ↦ by
      simpa [Matrix.smul_apply, smul_eq_mul] using hArith.hY a b
  refine ⟨hArith.hACur_symm, ⟨ACur - VCurᵀ * A * VCur, by abel, ?_⟩,
    ⟨R - (A * VCur - VPrev * BCurᵀ - VCur * ACur), by abel, ?_⟩⟩
  · have htr : (VCurᵀ * A * VCur)ᵀ = VCurᵀ * A * VCur := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq,
        Matrix.mul_assoc]
    have hVAV_sym : symPart (VCurᵀ * A * VCur) = VCurᵀ * A * VCur := by
      ext a b; have hab := congrFun (congrFun htr a) b
      simp only [symPart_def, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
        smul_eq_mul] at hab ⊢; linarith
    set S1 := symPart (VCurᵀ * (Y - A * VCur)); set S2 := symPart (AHat - VCurᵀ * Y)
    set S3 := ACur - symPart AHat
    have hsplit : ACur - VCurᵀ * A * VCur = S1 + S2 + S3 := by
      ext a b; have hv := congrFun (congrFun hVAV_sym a) b
      simp only [S1, S2, S3, Matrix.sub_apply, Matrix.add_apply, symPart_def, Matrix.smul_apply,
        Matrix.transpose_apply, smul_eq_mul, Matrix.mul_sub, ← Matrix.mul_assoc] at hv ⊢; linarith
    have h1 : Matrix.spectralNorm S1 ≤ Matrix.spectralNorm VCur * blockMatvecErrBound u A VCur :=
      (spectralNorm_symPart_le _).trans <| (Matrix.spectralNorm_mul_le _ _).trans <| by
        rw [Matrix.spectralNorm_transpose]
        exact mul_le_mul_of_nonneg_left hY_err (Matrix.spectralNorm_nonneg _)
    have h2 : Matrix.spectralNorm S2 ≤
        Matrix.spectralNorm (gamma n u • ((VCur.entryAbs)ᵀ * Y.entryAbs)) :=
      (spectralNorm_symPart_le _).trans <| spectralNorm_le_of_entryAbs_le fun a b ↦ by
        simpa [Matrix.smul_apply, smul_eq_mul] using hArith.hAHat a b
    have h3 : Matrix.spectralNorm S3 ≤
        Matrix.spectralNorm ((u / 2) • (AHat.entryAbs + (AHat.entryAbs)ᵀ)) :=
      spectralNorm_le_of_entryAbs_le fun a b ↦ by
        simpa [S3, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
          Matrix.entryAbs_apply, smul_eq_mul] using hArith.hACur_avg a b
    rw [hsplit, blockAlphaErrBound_def]
    exact (Matrix.spectralNorm_add_le (S1 + S2) S3).trans
      (add_le_add ((Matrix.spectralNorm_add_le S1 S2).trans (add_le_add h1 h2)) h3)
  · set ERest : Matrix (Fin n) (Fin rCur) ℝ :=
      -(PHatMinus - VPrev * BCurᵀ) - (PHatZero - VCur * ACur) + (R - (Y - PHatMinus - PHatZero))
    have hRest_err : Matrix.spectralNorm ERest ≤ Matrix.spectralNorm (gamma rPrev u •
        (VPrev.entryAbs * (BCur.entryAbs)ᵀ) + gamma rCur u • (VCur.entryAbs * ACur.entryAbs) +
          gamma 2 u • (Y.entryAbs + PHatMinus.entryAbs + PHatZero.entryAbs)) := by
      refine spectralNorm_le_of_entryAbs_le fun a b ↦ ?_
      have hp := hArith.hPHatMinus a b; have hq := hArith.hPHatZero a b; have hr := hArith.hR a b
      have h_a := abs_add_le
        (-(PHatMinus a b - (VPrev * BCurᵀ) a b) - (PHatZero a b - (VCur * ACur) a b))
        (R a b - (Y a b - PHatMinus a b - PHatZero a b))
      have h_b := abs_sub (-(PHatMinus a b - (VPrev * BCurᵀ) a b))
        (PHatZero a b - (VCur * ACur) a b)
      rw [abs_neg] at h_b
      simp only [ERest, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.entryAbs_apply, smul_eq_mul] at h_a ⊢; linarith
    rw [show R - (A * VCur - VPrev * BCurᵀ - VCur * ACur) = (Y - A * VCur) + ERest by
      simp only [ERest]; abel, blockRawErrBound_def]
    exact (Matrix.spectralNorm_add_le (Y - A * VCur) ERest).trans (add_le_add hY_err hRest_err)
end BlockArithmetic

section BlockOrthogonalizationAndRecurrence
/-- Rounding-error model for Householder QR of `VCur`, reflector application to `R`, and
thresholded compact SVD at block step `i`. -/
structure BlockStepOrthogonalization {n rCur rNext : ℕ}
    (VCur R : Matrix (Fin n) (Fin rCur) ℝ) (VNext : Matrix (Fin n) (Fin rNext) ℝ)
    (BNext : Matrix (Fin rNext) (Fin rCur) ℝ) (tau aV aH aSv aS aM aU aUD aZD : ℝ) where
  hrCur_pos : 1 ≤ rCur
  hrCur_le : rCur ≤ n
  /-- Number of discarded singular-value components. -/ d : ℕ
  /-- Exact orthonormal Householder QR factor `Q_i`. -/ Q : Matrix (Fin n) (Fin rCur) ℝ
  /-- Backward error `E_i^V` in Householder QR of `VCur`. -/ EV : Matrix (Fin n) (Fin rCur) ℝ
  /-- Backward error `E_i^H` in applying Householder reflectors. -/ EH : Matrix (Fin n) (Fin rCur) ℝ
  /-- Orthonormal complement `Q_{i,⊥}` of `Q_i`. -/ QPerp : Matrix (Fin n) (Fin (n - rCur)) ℝ
  /-- Upper-triangular QR factor `R_{i,11}`. -/ R11 : Matrix (Fin rCur) (Fin rCur) ℝ
  /-- Current-block projection block `C_i`. -/ C : Matrix (Fin rCur) (Fin rCur) ℝ
  /-- Complementary residual block `G_i`. -/ G : Matrix (Fin (n - rCur)) (Fin rCur) ℝ
  /-- Backward error `E_i^{sv}` of singular-value computation. -/
  ESv : Matrix (Fin (n - rCur)) (Fin rCur) ℝ
  /-- Backward error `E_i^S` of compact SVD reconstruction. -/
  ES : Matrix (Fin (n - rCur)) (Fin rCur) ℝ
  /-- Retained left singular vectors `U_{i,J}`. -/ UJ : Matrix (Fin (n - rCur)) (Fin rNext) ℝ
  /-- Discarded left singular vectors `U_{i,D}`. -/ UD : Matrix (Fin (n - rCur)) (Fin d) ℝ
  /-- Discarded singular-value diagonal matrix `Σ_{i,D}`. -/ SigmaD : Matrix (Fin d) (Fin d) ℝ
  /-- Discarded right singular vectors `Z_{i,D}`. -/ ZD : Matrix (Fin rCur) (Fin d) ℝ
  /-- Error `E_i^M` in forming `V_{i+1}`. -/ EM : Matrix (Fin n) (Fin rNext) ℝ
  hQ : Q.IsOrthonormalCols
  hQPerp : QPerp.IsOrthonormalCols
  hQ_orth : Qᵀ * QPerp = 0
  hQ_compl : Q * Qᵀ + QPerp * QPerpᵀ = 1
  hR11_tri : R11.BlockTriangular id
  hQR : VCur + EV = Q * R11
  hEV_le : Matrix.spectralNorm EV ≤ aV * Matrix.spectralNorm VCur
  hC_eq : C = Qᵀ * (R + EH)
  hG_eq : G = QPerpᵀ * (R + EH)
  hEH_le : Matrix.spectralNorm EH ≤ aH * Matrix.spectralNorm R
  hESv_le : Matrix.spectralNorm ESv ≤ aSv * Matrix.spectralNorm G
  hSigmaD_diag : SigmaD.IsDiag
  hSigmaD_nonneg : ∀ k : Fin d, 0 ≤ SigmaD k k
  hSigmaD_le_tau : ∀ k : Fin d, SigmaD k k ≤ tau
  hG_svd : G = UJ * BNext + UD * SigmaD * ZDᵀ + ES
  hES_le : Matrix.spectralNorm ES ≤ aS * Matrix.spectralNorm G
  hVNext : VNext = QPerp * UJ + EM
  hEM_le : Matrix.spectralNorm EM ≤ aM
  hBNext_rank : 0 < rNext → BNext.rank = rNext
  hBNext_le : 0 < rNext → Matrix.spectralNorm BNext ≤ (1 + aS) * Matrix.spectralNorm G
  hUJ_gram : Matrix.spectralNorm (UJᵀ * UJ - 1) ≤ aU
  hUD_gram : Matrix.spectralNorm (UDᵀ * UD - 1) ≤ aUD
  hZD_gram : Matrix.spectralNorm (ZDᵀ * ZD - 1) ≤ aZD
  htau_nonneg : 0 ≤ tau
  haV_nonneg : 0 ≤ aV
  haH_nonneg : 0 ≤ aH
  haSv_nonneg : 0 ≤ aSv
  haS_nonneg : 0 ≤ aS
  haM_nonneg : 0 ≤ aM
  haU_nonneg : 0 ≤ aU
  haUD_nonneg : 0 ≤ aUD
  haZD_nonneg : 0 ≤ aZD
variable {n rPrev rCur rNext : ℕ} {VCur R : Matrix (Fin n) (Fin rCur) ℝ}
  {VNext : Matrix (Fin n) (Fin rNext) ℝ} {BNext : Matrix (Fin rNext) (Fin rCur) ℝ}
  {tau aV aH aSv aS aM aU aUD aZD : ℝ}
/-- Next-block Gram defect bound `η_i = a_i^U + 2 √(1 + a_i^U) a_i^M + (a_i^M)^2`. -/
noncomputable def blockNextGramBound (aU aM : ℝ) : ℝ := aU + 2 * Real.sqrt (1 + aU) * aM + aM ^ 2
theorem blockNextGramBound_def (aU aM : ℝ) :
    blockNextGramBound aU aM = aU + 2 * Real.sqrt (1 + aU) * aM + aM ^ 2 := by rfl
theorem blockNextGramBound_nonneg (haU : 0 ≤ aU) (haM : 0 ≤ aM) :
    0 ≤ blockNextGramBound aU aM := by rw [blockNextGramBound_def]; positivity
/-- Discarded-tail singular-vector factor `κ_i^{tail} = √(1 + a_{i,D}^U) √(1 + a_{i,D}^Z)`. -/
noncomputable def blockTailFactor (aUD aZD : ℝ) : ℝ := Real.sqrt (1 + aUD) * Real.sqrt (1 + aZD)
theorem blockTailFactor_def (aUD aZD : ℝ) :
    blockTailFactor aUD aZD = Real.sqrt (1 + aUD) * Real.sqrt (1 + aZD) := by rfl
theorem blockTailFactor_nonneg (aUD aZD : ℝ) : 0 ≤ blockTailFactor aUD aZD :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
/-- Non-truncation residual factorization error bound `h_i`. -/
noncomputable def blockFacErrBound (aH aS aM : ℝ) (R : Matrix (Fin n) (Fin rCur) ℝ) : ℝ :=
  (aH + aS * (1 + aH) + aM * (1 + aS) * (1 + aH)) * Matrix.spectralNorm R
theorem blockFacErrBound_def (aH aS aM : ℝ) (R : Matrix (Fin n) (Fin rCur) ℝ) :
    blockFacErrBound aH aS aM R =
      (aH + aS * (1 + aH) + aM * (1 + aS) * (1 + aH)) * Matrix.spectralNorm R := by rfl
theorem blockFacErrBound_nonneg (haH : 0 ≤ aH) (haS : 0 ≤ aS) (haM : 0 ≤ aM)
    (R : Matrix (Fin n) (Fin rCur) ℝ) : 0 ≤ blockFacErrBound aH aS aM R := by
  rw [blockFacErrBound_def]; positivity [Matrix.spectralNorm_nonneg R]
/-- Residual factorization error matrix `E_i^{fac}`. -/
def blockFacErr
    (hOrth : BlockStepOrthogonalization VCur R VNext BNext tau aV aH aSv aS aM aU aUD aZD) :
    Matrix (Fin n) (Fin rCur) ℝ :=
  hOrth.QPerp * (hOrth.UD * hOrth.SigmaD * hOrth.ZDᵀ + hOrth.ES) - hOrth.EM * BNext - hOrth.EH
theorem blockFacErr_def
    (hOrth : BlockStepOrthogonalization VCur R VNext BNext tau aV aH aSv aS aM aU aUD aZD) :
    blockFacErr hOrth = hOrth.QPerp * (hOrth.UD * hOrth.SigmaD * hOrth.ZDᵀ + hOrth.ES) -
      hOrth.EM * BNext - hOrth.EH := by rfl
/-- Current-block Gram defect `δ_i = ‖V_iᵀ V_i - I‖_2`. -/
noncomputable def blockGramDefect (VCur : Matrix (Fin n) (Fin rCur) ℝ) : ℝ :=
  Matrix.spectralNorm (VCurᵀ * VCur - 1)
theorem blockGramDefect_def (VCur : Matrix (Fin n) (Fin rCur) ℝ) :
    blockGramDefect VCur = Matrix.spectralNorm (VCurᵀ * VCur - 1) := by rfl
theorem blockGramDefect_nonneg (VCur : Matrix (Fin n) (Fin rCur) ℝ) :
    0 ≤ blockGramDefect VCur := Matrix.spectralNorm_nonneg _
/-- Any matrix `M` satisfying `‖Mᵀ M - I‖_2 ≤ a` has spectral norm at most `√(1 + a)`. -/
theorem spectralNorm_le_sqrt_one_add_of_gram {m k : ℕ} {M : Matrix (Fin m) (Fin k) ℝ} {a : ℝ}
    (h : Matrix.spectralNorm (Mᵀ * M - 1) ≤ a) : Matrix.spectralNorm M ≤ Real.sqrt (1 + a) := by
  have hsq : Matrix.spectralNorm M ^ 2 ≤ 1 + a := by
    rw [← Matrix.spectralNorm_transpose_mul_self, show Mᵀ * M = (Mᵀ * M - 1) + 1 by abel]
    linarith [Matrix.spectralNorm_add_le (Mᵀ * M - 1) 1,
      (Matrix.isOrthonormalCols_one (n := Fin k) (R := ℝ)).spectralNorm_le_one]
  exact (sq_le_sq₀ (Matrix.spectralNorm_nonneg M) (Real.sqrt_nonneg _)).mp
    (by rwa [Real.sq_sqrt ((sq_nonneg _).trans hsq)])
/-- Under `BlockStepOrthogonalization`, `‖G_i‖_2 ≤ (1 + a_i^H) ‖R_i‖_2`. -/
theorem BlockStepOrthogonalization.spectralNorm_G_le
    (hOrth : BlockStepOrthogonalization VCur R VNext BNext tau aV aH aSv aS aM aU aUD aZD) :
    Matrix.spectralNorm hOrth.G ≤ (1 + aH) * Matrix.spectralNorm R := by
  rw [hOrth.hG_eq]; refine (Matrix.spectralNorm_mul_le _ _).trans ?_
  rw [Matrix.spectralNorm_transpose]
  exact (mul_le_mul hOrth.hQPerp.spectralNorm_le_one
    ((Matrix.spectralNorm_add_le R hOrth.EH).trans (add_le_add le_rfl hOrth.hEH_le))
    (Matrix.spectralNorm_nonneg _) zero_le_one).trans_eq (by ring)
/-- Under `BlockStepOrthogonalization`, `‖B_{i+1}‖_2 ≤ (1 + a_i^S) ‖G_i‖_2` for all `rNext`. -/
theorem BlockStepOrthogonalization.spectralNorm_BNext_le
    (hOrth : BlockStepOrthogonalization VCur R VNext BNext tau aV aH aSv aS aM aU aUD aZD) :
    Matrix.spectralNorm BNext ≤ (1 + aS) * Matrix.spectralNorm hOrth.G := by
  rcases Nat.eq_zero_or_pos rNext with rfl | hpos
  · conv_lhs => rw [show BNext = 0 by ext i; exact i.elim0, Matrix.spectralNorm_zero]
    exact mul_nonneg (by linarith [hOrth.haS_nonneg]) (Matrix.spectralNorm_nonneg _)
  · exact hOrth.hBNext_le hpos
private lemma spectralNorm_diag_le_of_bounds {d : ℕ} {D : Matrix (Fin d) (Fin d) ℝ}
    (hDiag : D.IsDiag) (hnn : ∀ k : Fin d, 0 ≤ D k k) (hle : ∀ k : Fin d, D k k ≤ tau)
    (htau : 0 ≤ tau) : Matrix.spectralNorm D ≤ tau := by
  rw [Matrix.spectralNorm_le_iff htau]; intro x
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg htau (norm_nonneg _))).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have happly : (D.toEuclideanLin x).ofLp k = D k k * x.ofLp k := by
    change (D *ᵥ x.ofLp) k = D k k * x.ofLp k
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single k]
    · intro j _ hjk; rw [hDiag hjk.symm, zero_mul]
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
  have hcoord : ‖(D.toEuclideanLin x).ofLp k‖ ≤ tau * ‖x.ofLp k‖ := by
    rw [happly, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnn k)]
    exact mul_le_mul_of_nonneg_right (hle k) (abs_nonneg _)
  exact (pow_le_pow_left₀ (norm_nonneg _) hcoord 2).trans_eq (mul_pow _ _ 2)
/-- Residual factorization after rank truncation: `R_i = Q_i C_i + V_{i+1} B_{i+1} + E_i^{fac}`
with `‖E_i^{fac}‖_2 ≤ h_i + κ_i^{tail} τ_i` and `‖V_{i+1}ᵀ V_{i+1} - I‖_2 ≤ η_i`. -/
theorem thresholded_factorization
    (hOrth : BlockStepOrthogonalization VCur R VNext BNext tau aV aH aSv aS aM aU aUD aZD) :
    R = hOrth.Q * hOrth.C + VNext * BNext + blockFacErr hOrth ∧
      Matrix.spectralNorm (blockFacErr hOrth) ≤
        blockFacErrBound aH aS aM R + blockTailFactor aUD aZD * tau ∧
      Matrix.spectralNorm (VNextᵀ * VNext - 1) ≤ blockNextGramBound aU aM := by
  refine ⟨?_, ?_, ?_⟩
  · calc R = (hOrth.Q * hOrth.Qᵀ + hOrth.QPerp * hOrth.QPerpᵀ) * (R + hOrth.EH) - hOrth.EH := by
            rw [hOrth.hQ_compl, Matrix.one_mul]; abel
      _ = hOrth.Q * hOrth.C + hOrth.QPerp * hOrth.G - hOrth.EH := by
            rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← hOrth.hC_eq, ← hOrth.hG_eq]
      _ = hOrth.Q * hOrth.C + VNext * BNext + blockFacErr hOrth := by
            rw [hOrth.hG_svd, add_assoc, Matrix.mul_add, ← Matrix.mul_assoc hOrth.QPerp hOrth.UJ,
              eq_sub_of_add_eq hOrth.hVNext.symm, Matrix.sub_mul, blockFacErr_def]; abel
  · have hUS_le : Matrix.spectralNorm (hOrth.UD * hOrth.SigmaD) ≤ Real.sqrt (1 + aUD) * tau :=
      (Matrix.spectralNorm_mul_le _ _).trans (mul_le_mul
        (spectralNorm_le_sqrt_one_add_of_gram hOrth.hUD_gram)
        (spectralNorm_diag_le_of_bounds hOrth.hSigmaD_diag hOrth.hSigmaD_nonneg
          hOrth.hSigmaD_le_tau hOrth.htau_nonneg)
        (Matrix.spectralNorm_nonneg _) (Real.sqrt_nonneg _))
    have htail : Matrix.spectralNorm (hOrth.UD * hOrth.SigmaD * hOrth.ZDᵀ) ≤
        blockTailFactor aUD aZD * tau := by
      refine (Matrix.spectralNorm_mul_le _ _).trans ?_
      rw [Matrix.spectralNorm_transpose, blockTailFactor_def]
      exact (mul_le_mul hUS_le (spectralNorm_le_sqrt_one_add_of_gram hOrth.hZD_gram)
        (Matrix.spectralNorm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) hOrth.htau_nonneg)).trans_eq (by ring)
    have hG_le := hOrth.spectralNorm_G_le
    have hES_le : Matrix.spectralNorm hOrth.ES ≤ aS * (1 + aH) * Matrix.spectralNorm R :=
      hOrth.hES_le.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hG_le hOrth.haS_nonneg)
    have hB_le : Matrix.spectralNorm BNext ≤ (1 + aS) * (1 + aH) * Matrix.spectralNorm R :=
      hOrth.spectralNorm_BNext_le.trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hG_le (by linarith [hOrth.haS_nonneg]))
    have hEMB_le : Matrix.spectralNorm (hOrth.EM * BNext) ≤
        aM * (1 + aS) * (1 + aH) * Matrix.spectralNorm R :=
      (Matrix.spectralNorm_mul_le _ _).trans <| (mul_le_mul hOrth.hEM_le hB_le
        (Matrix.spectralNorm_nonneg _) hOrth.haM_nonneg).trans_eq (by ring)
    set T1 := hOrth.QPerp * (hOrth.UD * hOrth.SigmaD * hOrth.ZDᵀ + hOrth.ES)
    set T2 := hOrth.EM * BNext
    have hT1_le : Matrix.spectralNorm T1 ≤
        blockTailFactor aUD aZD * tau + aS * (1 + aH) * Matrix.spectralNorm R := by
      simp only [T1, hOrth.hQPerp.spectralNorm_mul_left]
      exact (Matrix.spectralNorm_add_le _ _).trans (add_le_add htail hES_le)
    rw [blockFacErr_def, blockFacErrBound_def]
    linarith [Matrix.spectralNorm_sub_le (T1 - T2) hOrth.EH, Matrix.spectralNorm_sub_le T1 T2,
      hOrth.hEH_le]
  · set G1 := hOrth.UJᵀ * hOrth.UJ - 1; set G2 := (hOrth.QPerp * hOrth.UJ)ᵀ * hOrth.EM
    set G3 := hOrth.EMᵀ * (hOrth.QPerp * hOrth.UJ); set G4 := hOrth.EMᵀ * hOrth.EM
    have hexp : VNextᵀ * VNext - 1 = G1 + (G2 + G3) + G4 := by
      conv_lhs => rw [hOrth.hVNext]
      rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        show (hOrth.QPerp * hOrth.UJ)ᵀ * (hOrth.QPerp * hOrth.UJ) = hOrth.UJᵀ * hOrth.UJ by
          rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc hOrth.QPerpᵀ,
            Matrix.isOrthonormalCols_iff.mp hOrth.hQPerp, Matrix.one_mul]]
      simp only [G1, G2, G3, G4]; abel
    have hG2_le : Matrix.spectralNorm G2 ≤ Real.sqrt (1 + aU) * aM :=
      (Matrix.spectralNorm_mul_le _ _).trans <| by
        rw [Matrix.spectralNorm_transpose, hOrth.hQPerp.spectralNorm_mul_left]
        exact mul_le_mul (spectralNorm_le_sqrt_one_add_of_gram hOrth.hUJ_gram) hOrth.hEM_le
          (Matrix.spectralNorm_nonneg _) (Real.sqrt_nonneg _)
    have hG3_le : Matrix.spectralNorm G3 ≤ Real.sqrt (1 + aU) * aM := by
      rw [show G3 = G2ᵀ by simp [G2, G3], Matrix.spectralNorm_transpose]; exact hG2_le
    have hG4_le : Matrix.spectralNorm G4 ≤ aM ^ 2 := by
      simp only [G4, Matrix.spectralNorm_transpose_mul_self]
      exact pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) hOrth.hEM_le 2
    rw [hexp, blockNextGramBound_def]
    linarith [Matrix.spectralNorm_add_le (G1 + (G2 + G3)) G4,
      Matrix.spectralNorm_add_le G1 (G2 + G3), Matrix.spectralNorm_add_le G2 G3,
      show Matrix.spectralNorm G1 ≤ aU from hOrth.hUJ_gram]

/-- Left-weighted previous adjacent-block norm `ρ_i^- = ‖B_i V_{i-1}ᵀ V_i‖_2`. -/
noncomputable def blockPrevAdjNorm (VPrev : Matrix (Fin n) (Fin rPrev) ℝ)
    (BCur : Matrix (Fin rCur) (Fin rPrev) ℝ) (VCur : Matrix (Fin n) (Fin rCur) ℝ) : ℝ :=
  Matrix.spectralNorm (BCur * VPrevᵀ * VCur)
theorem blockPrevAdjNorm_def (VPrev : Matrix (Fin n) (Fin rPrev) ℝ)
    (BCur : Matrix (Fin rCur) (Fin rPrev) ℝ) (VCur : Matrix (Fin n) (Fin rCur) ℝ) :
    blockPrevAdjNorm VPrev BCur VCur = Matrix.spectralNorm (BCur * VPrevᵀ * VCur) := by rfl
@[simp, grind =] theorem blockPrevAdjNorm_zero_of_rPrev_zero
    (VPrev : Matrix (Fin n) (Fin 0) ℝ) (BCur : Matrix (Fin rCur) (Fin 0) ℝ)
    (VCur : Matrix (Fin n) (Fin rCur) ℝ) : blockPrevAdjNorm VPrev BCur VCur = 0 := by
  simp [blockPrevAdjNorm_def, show BCur = 0 by ext a b; exact b.elim0]
/-- Lower bound `ℓ_i^{qr} = √(1 - δ_i) - a_i^V √(1 + δ_i)` on `σ_{min}(R_{i,11})`. -/
noncomputable def blockQrLowerBound (VCur : Matrix (Fin n) (Fin rCur) ℝ) (aV : ℝ) : ℝ :=
  Real.sqrt (1 - blockGramDefect VCur) - aV * Real.sqrt (1 + blockGramDefect VCur)
theorem blockQrLowerBound_def (VCur : Matrix (Fin n) (Fin rCur) ℝ) (aV : ℝ) :
    blockQrLowerBound VCur aV =
      Real.sqrt (1 - blockGramDefect VCur) - aV * Real.sqrt (1 + blockGramDefect VCur) := by rfl
/-- Upper bound `c_i` on the current-block coefficient `‖C_i‖_2`. -/
noncomputable def blockCurrentCoeffBound (u : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (VPrev : Matrix (Fin n) (Fin rPrev) ℝ) (BCur : Matrix (Fin rCur) (Fin rPrev) ℝ)
    (VCur : Matrix (Fin n) (Fin rCur) ℝ) (ACur : Matrix (Fin rCur) (Fin rCur) ℝ)
    (Y : Matrix (Fin n) (Fin rCur) ℝ) (AHat : Matrix (Fin rCur) (Fin rCur) ℝ)
    (PHatMinus PHatZero R : Matrix (Fin n) (Fin rCur) ℝ) (aV aH : ℝ) : ℝ :=
  (blockQrLowerBound VCur aV)⁻¹ * (blockPrevAdjNorm VPrev BCur VCur +
      blockAlphaErrBound u A VCur Y AHat + blockGramDefect VCur * Matrix.spectralNorm ACur +
      Real.sqrt (1 + blockGramDefect VCur) *
        blockRawErrBound u A VPrev BCur VCur ACur Y PHatMinus PHatZero +
      aV * Real.sqrt (1 + blockGramDefect VCur) * Matrix.spectralNorm R) +
    aH * Matrix.spectralNorm R

section CoeffAndRecurrence
variable {u : ℝ} {A : Matrix (Fin n) (Fin n) ℝ} {VPrev : Matrix (Fin n) (Fin rPrev) ℝ}
  {BCur : Matrix (Fin rCur) (Fin rPrev) ℝ} {ACur AHat : Matrix (Fin rCur) (Fin rCur) ℝ}
  {Y PHatMinus PHatZero : Matrix (Fin n) (Fin rCur) ℝ}
theorem blockCurrentCoeffBound_def :
    blockCurrentCoeffBound u A VPrev BCur VCur ACur Y AHat PHatMinus PHatZero R aV aH =
      (blockQrLowerBound VCur aV)⁻¹ * (blockPrevAdjNorm VPrev BCur VCur +
          blockAlphaErrBound u A VCur Y AHat + blockGramDefect VCur * Matrix.spectralNorm ACur +
          Real.sqrt (1 + blockGramDefect VCur) *
            blockRawErrBound u A VPrev BCur VCur ACur Y PHatMinus PHatZero +
          aV * Real.sqrt (1 + blockGramDefect VCur) * Matrix.spectralNorm R) +
        aH * Matrix.spectralNorm R := by rfl
private lemma mul_toEuclideanLin_eq {l m k : ℕ} (M : Matrix (Fin l) (Fin m) ℝ)
    (N : Matrix (Fin m) (Fin k) ℝ) (v : EuclideanSpace ℝ (Fin k)) :
    (M * N).toEuclideanLin v = M.toEuclideanLin (N.toEuclideanLin v) := by
  apply WithLp.ofLp_injective 2; exact (Matrix.mulVec_mulVec v.ofLp M N).symm
/-- If `δ_i = blockGramDefect VCur ≤ 1`, then `√(1 - δ_i) * ‖x‖ ≤ ‖VCur x‖` for all `x`. -/
theorem sqrt_one_sub_gramDefect_mul_norm_le (hδ : blockGramDefect VCur ≤ 1)
    (x : EuclideanSpace ℝ (Fin rCur)) :
    Real.sqrt (1 - blockGramDefect VCur) * ‖x‖ ≤ ‖VCur.toEuclideanLin x‖ := by
  set q : ℝ := ⟪x, (VCurᵀ * VCur - 1).toEuclideanLin x⟫_ℝ
  have hgram : ‖VCur.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 + q := by
    have hadj : ⟪VCur.toEuclideanLin x, VCur.toEuclideanLin x⟫_ℝ =
        ⟪x, (VCurᵀ * VCur).toEuclideanLin x⟫_ℝ := by
      rw [mul_toEuclideanLin_eq, ← LinearMap.adjoint_inner_right,
        ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial]
    have hone : (1 : Matrix (Fin rCur) (Fin rCur) ℝ).toEuclideanLin x = x :=
      WithLp.ofLp_injective 2 (Matrix.one_mulVec x.ofLp)
    rw [← real_inner_self_eq_norm_sq, hadj,
      show (VCurᵀ * VCur).toEuclideanLin x = x + (VCurᵀ * VCur - 1).toEuclideanLin x by
        conv_lhs => rw [show VCurᵀ * VCur = 1 + (VCurᵀ * VCur - 1) by abel]
        rw [map_add, LinearMap.add_apply, hone],
      inner_add_right, real_inner_self_eq_norm_sq]
  have herr : |q| ≤ blockGramDefect VCur * ‖x‖ ^ 2 :=
    (abs_real_inner_le_norm _ _).trans <| (mul_le_mul_of_nonneg_left
      (Matrix.norm_toEuclideanLin_le_spectralNorm _ _) (norm_nonneg _)).trans_eq
      (by rw [blockGramDefect_def]; ring)
  have hlo : (1 - blockGramDefect VCur) * ‖x‖ ^ 2 ≤ ‖VCur.toEuclideanLin x‖ ^ 2 := by
    have hneg := neg_le_of_abs_le herr
    set nx := ‖x‖ ^ 2; set nv := ‖VCur.toEuclideanLin x‖ ^ 2; linarith
  exact (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mp
    (by rwa [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hδ)])
/-- Under `BlockStepOrthogonalization` with `δ_i < 1` and `0 < ℓ_i^{qr}`, `R_{i,11}` satisfies
`ℓ_i^{qr} ≤ σ_{min}(R_{i,11})`, is invertible (`IsUnit R_{i,11}`), and satisfies
`‖R_{i,11}⁻¹‖_2 ≤ (ℓ_i^{qr})⁻¹`. -/
theorem BlockStepOrthogonalization.isUnit_R11_and_spectralNorm_inv_le
    (hOrth : BlockStepOrthogonalization VCur R VNext BNext tau aV aH aSv aS aM aU aUD aZD)
    (hδ : blockGramDefect VCur < 1) (hℓ : 0 < blockQrLowerBound VCur aV) :
    IsUnit hOrth.R11 ∧ blockQrLowerBound VCur aV ≤ hOrth.R11.singularValue (rCur - 1) ∧
      Matrix.spectralNorm hOrth.R11⁻¹ ≤ (blockQrLowerBound VCur aV)⁻¹ := by
  have hV_norm := spectralNorm_le_sqrt_one_add_of_gram (le_of_eq (blockGramDefect_def VCur).symm)
  have hR11_lo : ∀ x : EuclideanSpace ℝ (Fin rCur),
      blockQrLowerBound VCur aV * ‖x‖ ≤ ‖hOrth.R11.toEuclideanLin x‖ := fun x ↦ by
    have hQR_x : (hOrth.Q * hOrth.R11).toEuclideanLin x =
        VCur.toEuclideanLin x + hOrth.EV.toEuclideanLin x := by
      rw [← hOrth.hQR, map_add, LinearMap.add_apply]
    set vx := VCur.toEuclideanLin x; set ex := hOrth.EV.toEuclideanLin x
    set rx := hOrth.R11.toEuclideanLin x
    have htri : ‖vx‖ ≤ ‖rx‖ + ‖ex‖ := by
      have h := norm_add_le (vx + ex) (-ex)
      rwa [show vx + ex + -ex = vx by abel, ← hQR_x, mul_toEuclideanLin_eq,
        hOrth.hQ.norm_toEuclideanLin, norm_neg] at h
    have hVx := sqrt_one_sub_gramDefect_mul_norm_le hδ.le x
    have hEVx : ‖ex‖ ≤ aV * Real.sqrt (1 + blockGramDefect VCur) * ‖x‖ :=
      (Matrix.norm_toEuclideanLin_le_spectralNorm _ _).trans <|
        (mul_le_mul_of_nonneg_right (hOrth.hEV_le.trans
          (mul_le_mul_of_nonneg_left hV_norm hOrth.haV_nonneg)) (norm_nonneg _)).trans_eq (by ring)
    rw [blockQrLowerBound_def, sub_mul]
    set nx := ‖x‖; set nvx := ‖vx‖; set nex := ‖ex‖; set nrx := ‖rx‖; linarith
  have hinj_lin : Function.Injective hOrth.R11.toEuclideanLin := by
    rw [injective_iff_map_eq_zero]; intro x hx
    exact norm_eq_zero.mp (le_antisymm
      (nonpos_of_mul_nonpos_right (by simpa [hx] using hR11_lo x) hℓ) (norm_nonneg x))
  have hunit : IsUnit hOrth.R11 := Matrix.mulVec_injective_iff_isUnit.mp fun u v huv ↦
    congrArg WithLp.ofLp <| hinj_lin <| WithLp.ofLp_injective 2 huv
  have hmul_inv := Matrix.mul_nonsing_inv hOrth.R11 (hOrth.R11.isUnit_iff_isUnit_det.mp hunit)
  have hsig : blockQrLowerBound VCur aV ≤ hOrth.R11.singularValue (rCur - 1) := by
    let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin rCur))) :=
      ⟨rCur - 1, by rw [finrank_euclideanSpace_fin]; exact Nat.sub_lt hOrth.hrCur_pos Nat.one_pos⟩
    have hlo := hR11_lo (hOrth.R11.toEuclideanLin.rightSingularBasis idx)
    rwa [hOrth.R11.toEuclideanLin.rightSingularBasis.orthonormal.1 idx, mul_one,
      hOrth.R11.toEuclideanLin.norm_apply_rightSingularBasis idx, ← Matrix.singularValue_def] at hlo
  refine ⟨hunit, hsig, (Matrix.spectralNorm_le_iff (inv_nonneg.mpr hℓ.le)).mpr fun y ↦ ?_⟩
  have hR_inv_y : hOrth.R11.toEuclideanLin (hOrth.R11⁻¹.toEuclideanLin y) = y := by
    rw [← mul_toEuclideanLin_eq, hmul_inv]; exact WithLp.ofLp_injective 2 (Matrix.one_mulVec y.ofLp)
  exact (le_inv_mul_iff₀ hℓ).mpr (by simpa [hR_inv_y] using hR11_lo (hOrth.R11⁻¹.toEuclideanLin y))
/-- Bound for the component along the current block: if `δ_i < 1` and `0 < ℓ_i^{qr}`, then
`‖C_i‖_2 ≤ c_i`. -/
theorem current_block_coefficient_bound (hA : A.IsSymm)
    (hArith : BlockStepArithmetic u A VPrev BCur VCur Y AHat ACur PHatMinus PHatZero R)
    (hOrth : BlockStepOrthogonalization VCur R VNext BNext tau aV aH aSv aS aM aU aUD aZD)
    (hδ : blockGramDefect VCur < 1) (hℓ : 0 < blockQrLowerBound VCur aV) :
    Matrix.spectralNorm hOrth.C ≤
      blockCurrentCoeffBound u A VPrev BCur VCur ACur Y AHat PHatMinus PHatZero R aV aH := by
  obtain ⟨_, ⟨EA, hEA_eq, hEA_le⟩, ⟨ER, hER_eq, hER_le⟩⟩ := block_arithmetic_errors hA hArith
  obtain ⟨hR11_unit, _, hR11_inv_le⟩ := hOrth.isUnit_R11_and_spectralNorm_inv_le hδ hℓ
  have hQ_eq : hOrth.Q = (VCur + hOrth.EV) * hOrth.R11⁻¹ := by
    rw [hOrth.hQR, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv hOrth.R11 ((Matrix.isUnit_iff_isUnit_det _).mp hR11_unit),
      Matrix.mul_one]
  have hQTR : hOrth.Qᵀ * R = (hOrth.R11⁻¹)ᵀ * (VCurᵀ * R + hOrth.EVᵀ * R) := by
    conv_lhs => rw [hQ_eq]
    rw [Matrix.transpose_mul, Matrix.transpose_add, Matrix.mul_assoc, Matrix.add_mul]
  set M1 := -(BCur * VPrevᵀ * VCur)ᵀ; set M2 := (VCurᵀ * VCur - 1) * ACur; set M3 := VCurᵀ * ER
  have hVTR_id : VCurᵀ * R = M1 - EA - M2 + M3 := by
    conv_lhs => rw [hER_eq]
    rw [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_sub,
      show VCurᵀ * (A * VCur) = ACur - EA by rw [← Matrix.mul_assoc, hEA_eq]; abel,
      show VCurᵀ * (VPrev * BCurᵀ) = (BCur * VPrevᵀ * VCur)ᵀ by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose],
      show VCurᵀ * (VCur * ACur) = ACur + M2 by
        simp only [M2]; rw [← Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul]; abel]
    simp only [M1, M3]; abel
  have hV_norm := spectralNorm_le_sqrt_one_add_of_gram (le_of_eq (blockGramDefect_def VCur).symm)
  have hM1 : Matrix.spectralNorm M1 = blockPrevAdjNorm VPrev BCur VCur := by
    simp only [M1, Matrix.spectralNorm_neg, Matrix.spectralNorm_transpose, blockPrevAdjNorm_def]
  have hM2 : Matrix.spectralNorm M2 ≤ blockGramDefect VCur * Matrix.spectralNorm ACur := by
    rw [blockGramDefect_def]; exact Matrix.spectralNorm_mul_le _ _
  have hM3 : Matrix.spectralNorm M3 ≤ Real.sqrt (1 + blockGramDefect VCur) *
      blockRawErrBound u A VPrev BCur VCur ACur Y PHatMinus PHatZero :=
    (Matrix.spectralNorm_mul_le _ _).trans <| by
      rw [Matrix.spectralNorm_transpose]
      exact mul_le_mul hV_norm hER_le (Matrix.spectralNorm_nonneg _) (Real.sqrt_nonneg _)
  set num := blockPrevAdjNorm VPrev BCur VCur + blockAlphaErrBound u A VCur Y AHat +
    blockGramDefect VCur * Matrix.spectralNorm ACur + Real.sqrt (1 + blockGramDefect VCur) *
      blockRawErrBound u A VPrev BCur VCur ACur Y PHatMinus PHatZero
  have hVTR_le : Matrix.spectralNorm (VCurᵀ * R) ≤ num := by
    rw [hVTR_id]; linarith [Matrix.spectralNorm_add_le (M1 - EA - M2) M3,
      Matrix.spectralNorm_sub_le (M1 - EA) M2, Matrix.spectralNorm_sub_le M1 EA]
  have hEVR_le : Matrix.spectralNorm (hOrth.EVᵀ * R) ≤
      aV * Real.sqrt (1 + blockGramDefect VCur) * Matrix.spectralNorm R :=
    (Matrix.spectralNorm_mul_le _ _).trans <| by
      rw [Matrix.spectralNorm_transpose]
      exact (mul_le_mul_of_nonneg_right (hOrth.hEV_le.trans
        (mul_le_mul_of_nonneg_left hV_norm hOrth.haV_nonneg))
        (Matrix.spectralNorm_nonneg _)).trans_eq (by ring)
  have hQTR_le : Matrix.spectralNorm (hOrth.Qᵀ * R) ≤ (blockQrLowerBound VCur aV)⁻¹ *
      (num + aV * Real.sqrt (1 + blockGramDefect VCur) * Matrix.spectralNorm R) := by
    rw [hQTR]; refine (Matrix.spectralNorm_mul_le _ _).trans ?_
    rw [Matrix.spectralNorm_transpose]
    exact (mul_le_mul hR11_inv_le (Matrix.spectralNorm_add_le (VCurᵀ * R) (hOrth.EVᵀ * R))
      (Matrix.spectralNorm_nonneg _) (inv_nonneg.mpr hℓ.le)).trans
      (mul_le_mul_of_nonneg_left (add_le_add hVTR_le hEVR_le) (inv_nonneg.mpr hℓ.le))
  have hQTEH_le : Matrix.spectralNorm (hOrth.Qᵀ * hOrth.EH) ≤ aH * Matrix.spectralNorm R := by
    refine (Matrix.spectralNorm_mul_le _ _).trans ?_; rw [Matrix.spectralNorm_transpose]
    exact (mul_le_mul hOrth.hQ.spectralNorm_le_one hOrth.hEH_le
      (Matrix.spectralNorm_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [hOrth.hC_eq, Matrix.mul_add, blockCurrentCoeffBound_def]
  exact (Matrix.spectralNorm_add_le (hOrth.Qᵀ * R) (hOrth.Qᵀ * hOrth.EH)).trans
    (add_le_add hQTR_le hQTEH_le)
/-- Two-sided adjacent-block orthogonality bound `q_i`. -/
noncomputable def blockAdjProdBound (VCur : Matrix (Fin n) (Fin rCur) ℝ)
    (BNext : Matrix (Fin rNext) (Fin rCur) ℝ) (aV aU aM : ℝ) : ℝ :=
  (aV * Matrix.spectralNorm VCur * Real.sqrt (1 + aU) + aM * Matrix.spectralNorm VCur) *
    Matrix.spectralNorm BNext
theorem blockAdjProdBound_def (VCur : Matrix (Fin n) (Fin rCur) ℝ)
    (BNext : Matrix (Fin rNext) (Fin rCur) ℝ) (aV aU aM : ℝ) :
    blockAdjProdBound VCur BNext aV aU aM =
      (aV * Matrix.spectralNorm VCur * Real.sqrt (1 + aU) + aM * Matrix.spectralNorm VCur) *
        Matrix.spectralNorm BNext := by rfl
theorem blockAdjProdBound_nonneg (VCur : Matrix (Fin n) (Fin rCur) ℝ)
    (BNext : Matrix (Fin rNext) (Fin rCur) ℝ) {aV aU aM : ℝ} (haV : 0 ≤ aV) (haM : 0 ≤ aM) :
    0 ≤ blockAdjProdBound VCur BNext aV aU aM := by
  rw [blockAdjProdBound_def]
  positivity [Matrix.spectralNorm_nonneg VCur, Matrix.spectralNorm_nonneg BNext,
    Real.sqrt_nonneg (1 + aU)]
/-- Computed variable-block Lanczos recurrence: under `BlockStepArithmetic` and
`BlockStepOrthogonalization` with `δ_i < 1 / 2`, `η_i < 1 / 2`, and `0 < ℓ_i^{qr}`, `A_i` is
symmetric, `A V_i = V_{i-1} B_iᵀ + V_i A_i + V_{i+1} B_{i+1} + F̃_i` with
`‖F̃_i‖_2 ≤ c_i + h_i + κ_i^{tail} τ_i + ε_i^R`, both adjacent-block products have spectral norm at
most `q_i`, and `‖V_{i+1}ᵀ V_{i+1} - I‖_2 ≤ η_i < 1 / 2`. -/
theorem local_block_recurrence (hA : A.IsSymm)
    (hArith : BlockStepArithmetic u A VPrev BCur VCur Y AHat ACur PHatMinus PHatZero R)
    (hOrth : BlockStepOrthogonalization VCur R VNext BNext tau aV aH aSv aS aM aU aUD aZD)
    (hδ : blockGramDefect VCur < 1 / 2) (hη : blockNextGramBound aU aM < 1 / 2)
    (hℓ : 0 < blockQrLowerBound VCur aV) :
    ACur.IsSymm ∧
      (∃ FTilde : Matrix (Fin n) (Fin rCur) ℝ,
        A * VCur = VPrev * BCurᵀ + VCur * ACur + VNext * BNext + FTilde ∧
        Matrix.spectralNorm FTilde ≤
          blockCurrentCoeffBound u A VPrev BCur VCur ACur Y AHat PHatMinus PHatZero R aV aH +
            blockFacErrBound aH aS aM R + blockTailFactor aUD aZD * tau +
            blockRawErrBound u A VPrev BCur VCur ACur Y PHatMinus PHatZero) ∧
      max (Matrix.spectralNorm (BNext * VCurᵀ * VNext))
          (Matrix.spectralNorm (VCurᵀ * VNext * BNext)) ≤
        blockAdjProdBound VCur BNext aV aU aM ∧
      Matrix.spectralNorm (VNextᵀ * VNext - 1) ≤ blockNextGramBound aU aM ∧
      blockNextGramBound aU aM < 1 / 2 := by
  obtain ⟨hACur_symm, _, ⟨ER, hER_eq, hER_le⟩⟩ := block_arithmetic_errors hA hArith
  obtain ⟨hR_fac, hFac_le, hVNext_gram⟩ := thresholded_factorization hOrth
  have hC_le := current_block_coefficient_bound hA hArith hOrth (by linarith) hℓ
  refine ⟨hACur_symm, ?_, ?_, hVNext_gram, hη⟩
  · set QC := hOrth.Q * hOrth.C; set EF := blockFacErr hOrth
    refine ⟨QC + EF - ER, ?_, ?_⟩
    · have h1 : A * VCur = VPrev * BCurᵀ + VCur * ACur + R - ER := by rw [hER_eq]; abel
      rw [h1, congrArg (fun X ↦ VPrev * BCurᵀ + VCur * ACur + X - ER) hR_fac]
      simp only [QC, EF]; abel
    · have hQC : Matrix.spectralNorm QC = Matrix.spectralNorm hOrth.C :=
        hOrth.hQ.spectralNorm_mul_left _
      linarith [Matrix.spectralNorm_sub_le (QC + EF) ER, Matrix.spectralNorm_add_le QC EF]
  · have hVQPerp : VCurᵀ * hOrth.QPerp = -hOrth.EVᵀ * hOrth.QPerp := by
      have hzero : (VCur + hOrth.EV)ᵀ * hOrth.QPerp = 0 := by
        rw [hOrth.hQR, Matrix.transpose_mul, Matrix.mul_assoc, hOrth.hQ_orth, Matrix.mul_zero]
      rw [Matrix.transpose_add, Matrix.add_mul] at hzero
      rw [Matrix.neg_mul]; exact eq_neg_of_add_eq_zero_left hzero
    set P1 := -hOrth.EVᵀ * (hOrth.QPerp * hOrth.UJ); set P2 := VCurᵀ * hOrth.EM
    have hVVNext : VCurᵀ * VNext = P1 + P2 := by
      conv_lhs => rw [hOrth.hVNext]
      rw [Matrix.mul_add, ← Matrix.mul_assoc, hVQPerp, Matrix.mul_assoc]
    have hP1 : Matrix.spectralNorm P1 ≤ aV * Matrix.spectralNorm VCur * Real.sqrt (1 + aU) := by
      simp only [P1, Matrix.neg_mul, Matrix.spectralNorm_neg]
      refine (Matrix.spectralNorm_mul_le _ _).trans ?_
      rw [Matrix.spectralNorm_transpose, hOrth.hQPerp.spectralNorm_mul_left]
      exact (mul_le_mul hOrth.hEV_le (spectralNorm_le_sqrt_one_add_of_gram hOrth.hUJ_gram)
        (Matrix.spectralNorm_nonneg _)
        (mul_nonneg hOrth.haV_nonneg (Matrix.spectralNorm_nonneg _))).trans_eq (by ring)
    have hP2 : Matrix.spectralNorm P2 ≤ aM * Matrix.spectralNorm VCur := by
      refine (Matrix.spectralNorm_mul_le _ _).trans ?_; rw [Matrix.spectralNorm_transpose]
      exact (mul_le_mul_of_nonneg_left hOrth.hEM_le
        (Matrix.spectralNorm_nonneg _)).trans_eq (mul_comm _ _)
    have hVVNext_le : Matrix.spectralNorm (VCurᵀ * VNext) ≤
        aV * Matrix.spectralNorm VCur * Real.sqrt (1 + aU) + aM * Matrix.spectralNorm VCur := by
      rw [hVVNext]; exact (Matrix.spectralNorm_add_le P1 P2).trans (add_le_add hP1 hP2)
    rw [blockAdjProdBound_def, max_le_iff]
    refine ⟨?_, (Matrix.spectralNorm_mul_le (VCurᵀ * VNext) BNext).trans
      (mul_le_mul_of_nonneg_right hVVNext_le (Matrix.spectralNorm_nonneg _))⟩
    rw [Matrix.mul_assoc]; exact (Matrix.spectralNorm_mul_le BNext (VCurᵀ * VNext)).trans
      ((mul_le_mul_of_nonneg_left hVVNext_le (Matrix.spectralNorm_nonneg _)).trans_eq
        (mul_comm _ _))
end CoeffAndRecurrence
end BlockOrthogonalizationAndRecurrence

section Witness
/-- Concrete `3 × 3` symmetric non-vacuity witness instantiating `BlockStepArithmetic` (under IEEE
binary32 `rnBinade 24` with `u = 2 ^ (-24) > 0`), `BlockStepOrthogonalization` with partial rank
deflation `2 → 1` (`d_1 = 1`, `B_2 = !![1, 0]` of full row rank `1`), and
`local_block_recurrence`. -/
theorem local_block_fin_three_witness :
    let p : ℕ := 24; let u : ℝ := unitRoundoff p; let fl := rnBinade p
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 1; 0, 1, 0; 1, 0, 1]
    let VPrev : Matrix (Fin 3) (Fin 0) ℝ := 0; let BCur : Matrix (Fin 2) (Fin 0) ℝ := 0
    let VCur : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0]
    let Y := flMatMulOp fl A VCur; let AHat := flMatMulOp fl VCurᵀ Y
    let ACur := flMatSymAvgOp fl AHat; let PHatMinus := flMatMulOp fl VPrev BCurᵀ
    let PHatZero := flMatMulOp fl VCur ACur; let R := flMatSubTwoOp fl Y PHatMinus PHatZero
    let VNext : Matrix (Fin 3) (Fin 1) ℝ := !![0; 0; 1]
    let BNext : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    0 < u ∧ A.IsSymm ∧ BNext ≠ 0 ∧ BNext.rank = 1 ∧
      BlockStepArithmetic u A VPrev BCur VCur Y AHat ACur PHatMinus PHatZero R ∧
      ∃ _ : BlockStepOrthogonalization VCur R VNext BNext u u u u u u u u u,
        blockGramDefect VCur < 1 / 2 ∧ blockNextGramBound u u < 1 / 2 ∧
        0 < blockQrLowerBound VCur u ∧ ACur.IsSymm ∧
        (∃ FTilde : Matrix (Fin 3) (Fin 2) ℝ,
          A * VCur = VPrev * BCurᵀ + VCur * ACur + VNext * BNext + FTilde ∧
          Matrix.spectralNorm FTilde ≤ blockCurrentCoeffBound u A VPrev BCur VCur ACur Y AHat
            PHatMinus PHatZero R u u + blockFacErrBound u u u R + blockTailFactor u u * u +
            blockRawErrBound u A VPrev BCur VCur ACur Y PHatMinus PHatZero) ∧
        max (Matrix.spectralNorm (BNext * VCurᵀ * VNext))
          (Matrix.spectralNorm (VCurᵀ * VNext * BNext)) ≤ blockAdjProdBound VCur BNext u u u := by
  intro p u fl A VPrev BCur VCur Y AHat ACur PHatMinus PHatZero R VNext BNext
  have hu_eq : unitRoundoff p = (2 : ℝ) ^ (-24 : ℤ) := by rw [unitRoundoff_def]; norm_num [p]
  have hu_pos : 0 < u := unitRoundoff_pos p
  have hu_lt : u ≤ (1 : ℝ) / 16 := by change unitRoundoff p ≤ _; rw [hu_eq]; norm_num
  have hA_symm : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [A]
  have hB_ne : BNext ≠ 0 := fun h ↦ by have h0 := congrFun (congrFun h 0) 0; norm_num [BNext] at h0
  have hB_rank : BNext.rank = 1 := le_antisymm (by simpa using BNext.rank_le_card_height) <| by
    have hmul : BNext * (!![1; 0] : Matrix (Fin 2) (Fin 1) ℝ) = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [BNext, Matrix.mul_apply, Fin.sum_univ_two]
    simpa [hmul] using Matrix.rank_mul_le_left BNext (!![1; 0] : Matrix (Fin 2) (Fin 1) ℝ)
  have hArith : BlockStepArithmetic u A VPrev BCur VCur Y AHat ACur PHatMinus PHatZero R :=
    blockStepArithmetic_rnBinade (by omega) (by rw [hu_eq]; norm_num) (by rw [hu_eq]; norm_num)
      (by rw [hu_eq]; norm_num) (by rw [hu_eq]; norm_num) A VPrev BCur VCur
  have hfl0 : fl 0 = 0 := rnBinade_zero p; have hfl1 : fl 1 = 1 := rnBinade_one (by omega)
  have hfl2 : fl 2 = 2 := by simpa [fl] using rnBinade_zpow_two (p := p) (by omega) 1
  have hsum3 : ∀ x : Fin 3 → ℝ, flSumOp fl x = fl (fl (x 0 + x 1) + x 2) := fun x ↦ by
    rw [flSumOp_succ_succ, flSumOp_fin_two]; rfl
  have hR_eq : R = !![0, 0; 0, 0; 1, 0] := by
    have hY : Y = !![1, 0; 0, 1; 1, 0] := by ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [Y, flMatMulOp_apply, flDotOp_def, hsum3]; norm_num [A, VCur, hfl0, hfl1])
    have hAH : AHat = !![1, 0; 0, 1] := by ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [AHat, hY, flMatMulOp_apply, flDotOp_def, hsum3]; norm_num [VCur, hfl0, hfl1])
    have hAC : ACur = !![1, 0; 0, 1] := by ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [ACur, hAH, flMatSymAvgOp_apply]; norm_num [hfl0, hfl1, hfl2])
    have hPZ : PHatZero = !![1, 0; 0, 1; 0, 0] := by ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [PHatZero, hAC, flMatMulOp_apply, flDotOp_def, flSumOp_fin_two];
       norm_num [VCur, hfl0, hfl1])
    have hPM : PHatMinus = 0 := by ext i j; simp [PHatMinus, flMatMulOp_apply, flDotOp_def]
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [R, hY, hPM, hPZ, flMatSubTwoOp_apply]; norm_num [hfl0, hfl1])
  have hVCur_orth : VCur.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [VCur, Matrix.mul_apply, Fin.sum_univ_three]
  have hVNext_orth : VNext.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr <| by
    ext i j; fin_cases i; fin_cases j; simp [VNext, Matrix.mul_apply, Fin.sum_univ_three]
  let ZDMat : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
  have hz0 : ∀ {l k : ℕ} (M : Matrix (Fin l) (Fin k) ℝ),
      Matrix.spectralNorm (0 : Matrix (Fin l) (Fin k) ℝ) ≤ u * Matrix.spectralNorm M := fun M ↦ by
    rw [Matrix.spectralNorm_zero]; exact mul_nonneg hu_pos.le (Matrix.spectralNorm_nonneg M)
  have hz1 : Matrix.spectralNorm (0 : Matrix (Fin 1) (Fin 1) ℝ) ≤ u := by
    rw [Matrix.spectralNorm_zero]; exact hu_pos.le
  have hOrth : BlockStepOrthogonalization VCur R VNext BNext u u u u u u u u u :=
    { hrCur_pos := by omega, hrCur_le := by omega, d := 1, Q := VCur, QPerp := VNext, R11 := 1
      C := 0, G := BNext, EV := 0, EH := 0, ESv := 0, UJ := 1, UD := 1, SigmaD := 0
      ZD := ZDMat, ES := 0, EM := 0, hQ := hVCur_orth, hQPerp := hVNext_orth
      hQ_orth := by ext i j; fin_cases i <;> fin_cases j <;>
        simp [VCur, VNext, Matrix.mul_apply, Fin.sum_univ_three]
      hQ_compl := by ext i j; fin_cases i <;> fin_cases j <;>
        (simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two];
         norm_num [VCur, VNext, Matrix.one_apply])
      hR11_tri := Matrix.blockTriangular_one, hQR := by simp, hEV_le := hz0 _
      hC_eq := by ext i j; fin_cases i <;> fin_cases j <;>
        simp [VCur, hR_eq, Matrix.mul_apply, Fin.sum_univ_three]
      hG_eq := by ext i j; fin_cases i; fin_cases j <;>
        simp [BNext, VNext, hR_eq, Matrix.mul_apply, Fin.sum_univ_three]
      hEH_le := hz0 _, hESv_le := hz0 _, hSigmaD_diag := Matrix.isDiag_zero
      hSigmaD_nonneg := fun _ ↦ le_rfl, hSigmaD_le_tau := fun _ ↦ hu_pos.le
      hG_svd := by simp, hES_le := hz0 _, hVNext := by simp, hEM_le := by simpa using hu_pos.le
      hBNext_rank := fun _ ↦ hB_rank
      hBNext_le := fun _ ↦ le_mul_of_one_le_left (Matrix.spectralNorm_nonneg _) (by linarith)
      hUJ_gram := by simpa using hz1, hUD_gram := by simpa using hz1
      hZD_gram := by
        have h : ZDMatᵀ * ZDMat = 1 := by
          ext i j; fin_cases i; fin_cases j; simp [ZDMat, Matrix.mul_apply, Fin.sum_univ_two]
        simpa [h] using hz1
      htau_nonneg := hu_pos.le, haV_nonneg := hu_pos.le, haH_nonneg := hu_pos.le
      haSv_nonneg := hu_pos.le, haS_nonneg := hu_pos.le, haM_nonneg := hu_pos.le
      haU_nonneg := hu_pos.le, haUD_nonneg := hu_pos.le, haZD_nonneg := hu_pos.le }
  have hδ0 : blockGramDefect VCur = 0 := by
    rw [blockGramDefect_def, Matrix.isOrthonormalCols_iff.mp hVCur_orth, sub_self]
    exact Matrix.spectralNorm_zero
  have hδ_lt : blockGramDefect VCur < 1 / 2 := by rw [hδ0]; norm_num
  have hη_lt : blockNextGramBound u u < 1 / 2 := by
    rw [blockNextGramBound_def]
    nlinarith [(sq_le_sq₀ (Real.sqrt_nonneg (1 + u)) (by norm_num : (0 : ℝ) ≤ 2)).mp
      (by rw [Real.sq_sqrt (by linarith)]; linarith)]
  have hℓ_pos : 0 < blockQrLowerBound VCur u := by
    rw [blockQrLowerBound_def, hδ0]; simp only [sub_zero, add_zero, Real.sqrt_one]; linarith
  obtain ⟨hACur_symm, hRec, hAdj, _⟩ :=
    local_block_recurrence hA_symm hArith hOrth hδ_lt hη_lt hℓ_pos
  exact ⟨hu_pos, hA_symm, hB_ne, hB_rank, hArith, hOrth, hδ_lt, hη_lt, hℓ_pos,
    hACur_symm, hRec, hAdj⟩
end Witness

end Papers.arxiv_2609_08066
