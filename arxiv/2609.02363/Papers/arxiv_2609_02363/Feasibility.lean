module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeongjun Jang, "On the Invariance of
   Risk-Sensitive LQR Gain Under Input Randomization", arXiv:2609.02363,
   https://arxiv.org/abs/2609.02363. Original paper copyright (c) 2026 Yeongjun Jang, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2609_02363.Defs

import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Topology.Instances.Matrix

/-!
# Monotonicity and Interval Structure of the Joint LEQR Feasibility Set (`arXiv:2609.02363`)

Formalizes the monotonicity, continuity, openness, spectral upper bound, and half-line interval
characterization $\Theta = (-\infty, \bar{\theta}) \setminus \{0\}$ of the joint feasibility set
`leqrJointFeasibleSet` for standard and input-randomized discrete-time risk-sensitive
LQR (LEQR), from Yeongjun Jang, *On the Invariance of Risk-Sensitive LQR Gain Under Input
Randomization* (`arXiv:2609.02363`).

## Main declarations

* **Feasibility at `θ = 0`**: `leqrRiccatiS_zero`, `leqrRandXi_zero`, `isLEQRFeasible_zero`,
  `isRandLEQRFeasible_zero`, `isLEQRWellDefined_zero`.
* **Resolvent monotonicity and backward induction**:
  `isLEQRFeasible_and_smul_leqrRiccatiP_le_of_pos_lt`, `isRandLEQRFeasible_of_pos_lt`,
  `mem_leqrJointFeasibleSet_of_pos_lt`, `mem_leqrJointFeasibleSet_of_lt`.
* **Symmetry, continuity, and openness**: `isSymm_leqrRiccatiP`, `isSymm_leqrRiccatiS`,
  `isSymm_leqrRiccatiPtilde`, `isSymm_leqrRiccatiHtilde`, `isSymm_leqrRandXi`,
  `continuousAt_leqrRiccatiP_of_isLEQRFeasible`, `continuousAt_leqrRiccatiS_of_isLEQRFeasible`,
  `continuousAt_leqrRiccatiPtilde_of_isLEQRFeasible`,
  `continuousAt_leqrRiccatiHtilde_of_isLEQRFeasible`, `continuousAt_leqrRandXi_of_isLEQRFeasible`,
  `isOpen_feasiblePairSet`, `isOpen_leqrJointFeasibleSet`, `exists_pos_mem_leqrJointFeasibleSet`.
* **Spectral upper bound**: `lt_minEigenvalue_inv_div_of_mem_leqrJointFeasibleSet`,
  `bddAbove_leqrJointFeasibleSet`.
* **Interval characterization**: `leqrJointFeasibleSet_eq_Iio_sSup_diff`,
  `leqrJointFeasibleSet_eq_Iio_diff`.

## Source correspondence

* `\label{lem:monotone}`: `isLEQRFeasible_zero`, `isRandLEQRFeasible_zero`,
  `isLEQRFeasible_and_smul_leqrRiccatiP_le_of_pos_lt`, `isRandLEQRFeasible_of_pos_lt`,
  `mem_leqrJointFeasibleSet_of_pos_lt`, `mem_leqrJointFeasibleSet_of_lt`,
  `continuousAt_leqrRiccatiP_of_isLEQRFeasible`, `isOpen_feasiblePairSet`,
  `isOpen_leqrJointFeasibleSet`, `exists_pos_mem_leqrJointFeasibleSet`,
  `lt_minEigenvalue_inv_div_of_mem_leqrJointFeasibleSet`, `bddAbove_leqrJointFeasibleSet`,
  `leqrJointFeasibleSet_eq_Iio_sSup_diff`, `leqrJointFeasibleSet_eq_Iio_diff`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Topology
open scoped Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2609_02363

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-! ### 1. Feasibility at `θ = 0` -/

section ZeroFeasibility

variable {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ}
  {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ} {SigmaE : ℕ → Matrix m m ℝ} {N : ℕ}

/-- At `θ = 0`, the process-noise precision pencil reduces to `S_t(0) = W_t⁻¹`. -/
theorem leqrRiccatiS_zero (t : ℕ) : leqrRiccatiS A B Q R W N 0 t = (W t)⁻¹ := by
  rw [leqrRiccatiS_def, mul_zero, zero_smul, sub_zero]

/-- At `θ = 0`, the input-randomization precision pencil reduces to `Ξ_t(0) = Σ_t⁻¹`. -/
theorem leqrRandXi_zero (t : ℕ) : leqrRandXi A B Q R W SigmaE N 0 t = (SigmaE t)⁻¹ := by
  rw [leqrRandXi_def, mul_zero, zero_smul, sub_zero]

/-- Under positive-definite process-noise covariances `W_k`, process-noise feasibility holds at
`θ = 0`. -/
theorem isLEQRFeasible_zero (hW : ∀ k < N, (W k).PosDef) : IsLEQRFeasible A B Q R W N 0 := by
  rw [isLEQRFeasible_iff]
  intro t ht
  rw [leqrRiccatiS_zero]
  exact (hW t ht).inv

/-- Under positive-definite input-noise covariances `Σ_k`, input-randomization feasibility holds
at `θ = 0`. -/
theorem isRandLEQRFeasible_zero (hSigma : ∀ k < N, (SigmaE k).PosDef) :
    IsRandLEQRFeasible A B Q R W SigmaE N 0 := by
  rw [isRandLEQRFeasible_iff]
  intro t ht
  rw [leqrRandXi_zero]
  exact (hSigma t ht).inv

/-- Under standing weight and covariance positivity, the backward Riccati recursion is well-defined
at `θ = 0`. -/
theorem isLEQRWellDefined_zero (hQ : ∀ k ≤ N, (Q k).PosSemidef)
    (hR : ∀ k < N, (R k).PosDef) (hW : ∀ k < N, (W k).PosDef) :
    IsLEQRWellDefined A B Q R W N 0 :=
  (isLEQRWellDefined_and_posSemidef_of_isLEQRFeasible hQ hR hW (isLEQRFeasible_zero hW)).1

end ZeroFeasibility

/-! ### 2. Resolvent Monotonicity and Backward Induction -/

section Monotonicity

private lemma posDef_of_le {ι : Type*} {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hle : A ≤ B) : B.PosDef := by
  simpa only [add_sub_cancel] using hA.add_posSemidef (Matrix.le_iff.mp hle)

private lemma posSemidef_transpose_mul_mul {ι κ : Type*} [Fintype ι] [Finite κ]
    (M : Matrix ι κ ℝ) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    (Mᵀ * S * M).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hS.conjTranspose_mul_mul_same M

private lemma le_of_transpose_mul_mul_le {ι κ : Type*} [Fintype ι] [Finite κ]
    (M : Matrix ι κ ℝ) {S₁ S₂ : Matrix ι ι ℝ} (hle : S₁ ≤ S₂) :
    Mᵀ * S₁ * M ≤ Mᵀ * S₂ * M := by
  rw [Matrix.le_iff] at hle ⊢
  have hdiff : Mᵀ * S₂ * M - Mᵀ * S₁ * M = Mᵀ * (S₂ - S₁) * M := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [hdiff]
  exact posSemidef_transpose_mul_mul M hle

private lemma schurComplement_smul {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (D : Matrix κ κ ℝ) {c : ℝ} (hc : c ≠ 0) :
    Matrix.schurComplement (c • A) (c • B) (c • D) = c • Matrix.schurComplement A B D := by
  let _ : Invertible c := invertibleOfNonzero hc
  have hinv : (c • D)⁻¹ = c⁻¹ • D⁻¹ := by
    by_cases hdet : IsUnit D.det
    · exact Matrix.inv_smul D c hdet
    · have hcdet : ¬ IsUnit (c • D).det := by
        rw [Matrix.det_smul, IsUnit.mul_iff]
        exact fun h ↦ hdet h.2
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet,
        Matrix.nonsing_inv_apply_not_isUnit _ hcdet, smul_zero]
  rw [Matrix.schurComplement_eq_sub_transpose, Matrix.schurComplement_eq_sub_transpose, hinv,
    Matrix.transpose_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel_left₀ hc, smul_sub]

private lemma smul_leqrGammaBlock_eq_fromBlocks (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (W : ℕ → Matrix n n ℝ) (N : ℕ) (θ : ℝ)
    (t : ℕ) :
    θ • leqrGammaBlock A B Q R W N θ t =
      Matrix.fromBlocks
        (θ • (Q t + (A t)ᵀ * leqrRiccatiPtilde A B Q R W N θ t * A t))
        (θ • ((A t)ᵀ * leqrRiccatiPtilde A B Q R W N θ t * B t))
        (θ • ((B t)ᵀ * leqrRiccatiPtilde A B Q R W N θ t * A t))
        (θ • leqrRiccatiHtilde A B Q R W N θ t) := by
  rw [leqrGammaBlock_def]
  ext (i | i) (j | j) <;> simp [mul_add]

private lemma dotProduct_mulVec_leqrGammaBlock (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (W : ℕ → Matrix n n ℝ) (N : ℕ) (θ : ℝ)
    (t : ℕ) (x : n → ℝ) (u : m → ℝ) :
    Sum.elim x u ⬝ᵥ (leqrGammaBlock A B Q R W N θ t *ᵥ Sum.elim x u) =
      x ⬝ᵥ (Q t *ᵥ x) + u ⬝ᵥ (R t *ᵥ u) +
        (A t *ᵥ x + B t *ᵥ u) ⬝ᵥ
          (leqrRiccatiPtilde A B Q R W N θ t *ᵥ (A t *ᵥ x + B t *ᵥ u)) := by
  let Ptil := leqrRiccatiPtilde A B Q R W N θ t
  rw [leqrGammaBlock_def]
  have hquad := Matrix.star_sumElim_dotProduct_fromBlocks_mulVec
    (Q t + (A t)ᵀ * Ptil * A t) ((A t)ᵀ * Ptil * B t) ((B t)ᵀ * Ptil * A t)
    (leqrRiccatiHtilde A B Q R W N θ t) x u
  simp only [star_trivial] at hquad
  rw [hquad, leqrRiccatiHtilde_def]
  have h1 : x ⬝ᵥ ((Q t + (A t)ᵀ * Ptil * A t) *ᵥ x) =
      x ⬝ᵥ (Q t *ᵥ x) + (A t *ᵥ x) ⬝ᵥ (Ptil *ᵥ (A t *ᵥ x)) := by
    rw [Matrix.add_mulVec, dotProduct_add]; congr 1
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have h2 : x ⬝ᵥ (((A t)ᵀ * Ptil * B t) *ᵥ u) = (A t *ᵥ x) ⬝ᵥ (Ptil *ᵥ (B t *ᵥ u)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
  have h3 : u ⬝ᵥ (((B t)ᵀ * Ptil * A t) *ᵥ x) = (B t *ᵥ u) ⬝ᵥ (Ptil *ᵥ (A t *ᵥ x)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
  have h4 : u ⬝ᵥ ((R t + (B t)ᵀ * Ptil * B t) *ᵥ u) =
      u ⬝ᵥ (R t *ᵥ u) + (B t *ᵥ u) ⬝ᵥ (Ptil *ᵥ (B t *ᵥ u)) := by
    rw [Matrix.add_mulVec, dotProduct_add]; congr 1
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  change _ = x ⬝ᵥ (Q t *ᵥ x) + u ⬝ᵥ (R t *ᵥ u) +
    (A t *ᵥ x + B t *ᵥ u) ⬝ᵥ (Ptil *ᵥ (A t *ᵥ x + B t *ᵥ u))
  rw [h1, h2, h3, h4, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]
  ring

private lemma smul_leqrGammaBlock_isSymm {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ}
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ} {N t : ℕ}
    (hQ : (Q t).IsSymm) (hR : (R t).IsSymm) {θ : ℝ}
    (hPtil : (leqrRiccatiPtilde A B Q R W N θ t).IsSymm) :
    (θ • leqrGammaBlock A B Q R W N θ t).IsSymm := by
  rw [leqrGammaBlock_def]
  refine Matrix.IsSymm.smul ?_ θ
  have h11 : (Q t + (A t)ᵀ * leqrRiccatiPtilde A B Q R W N θ t * A t).IsSymm := by
    refine hQ.add ?_
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hPtil.eq, Matrix.mul_assoc]
  have h22 : (leqrRiccatiHtilde A B Q R W N θ t).IsSymm := by
    rw [leqrRiccatiHtilde_eq_lqrControlHessian]
    exact Matrix.isSymm_lqrControlHessian (B t) hR hPtil
  have h12 : ((A t)ᵀ * leqrRiccatiPtilde A B Q R W N θ t * B t)ᵀ =
      (B t)ᵀ * leqrRiccatiPtilde A B Q R W N θ t * A t := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hPtil.eq,
      Matrix.mul_assoc]
  have h21 : ((B t)ᵀ * leqrRiccatiPtilde A B Q R W N θ t * A t)ᵀ =
      (A t)ᵀ * leqrRiccatiPtilde A B Q R W N θ t * B t := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hPtil.eq,
      Matrix.mul_assoc]
  rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, h11.eq, h22.eq, h12, h21]

private lemma smul_leqrGammaBlock_le_smul_leqrGammaBlock {A : ℕ → Matrix n n ℝ}
    {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ}
    {W : ℕ → Matrix n n ℝ} {N t : ℕ} (hQ : (Q t).PosSemidef) (hR : (R t).PosSemidef)
    {θ₁ θ₂ : ℝ} (hθ₁₂ : θ₁ ≤ θ₂)
    (hPtil₁ : (leqrRiccatiPtilde A B Q R W N θ₁ t).IsSymm)
    (hPtil₂ : (leqrRiccatiPtilde A B Q R W N θ₂ t).IsSymm)
    (hPtil_le : θ₁ • leqrRiccatiPtilde A B Q R W N θ₁ t ≤
      θ₂ • leqrRiccatiPtilde A B Q R W N θ₂ t) :
    θ₁ • leqrGammaBlock A B Q R W N θ₁ t ≤ θ₂ • leqrGammaBlock A B Q R W N θ₂ t := by
  rw [Matrix.le_iff]
  have hSymm₁ : (θ₁ • leqrGammaBlock A B Q R W N θ₁ t).IsSymm :=
    smul_leqrGammaBlock_isSymm hQ.isHermitian.isSymm hR.isHermitian.isSymm hPtil₁
  have hSymm₂ : (θ₂ • leqrGammaBlock A B Q R W N θ₂ t).IsSymm :=
    smul_leqrGammaBlock_isSymm hQ.isHermitian.isSymm hR.isHermitian.isSymm hPtil₂
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (hSymm₂.sub hSymm₁)) fun z ↦ ?_
  let x : n → ℝ := z ∘ Sum.inl
  let u : m → ℝ := z ∘ Sum.inr
  have hz : Sum.elim x u = z := Sum.elim_comp_inl_inr z
  rw [star_trivial, ← hz, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
    Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_mulVec_leqrGammaBlock, dotProduct_mulVec_leqrGammaBlock]
  have hPtil_quad := (Matrix.le_iff.mp hPtil_le).dotProduct_mulVec_nonneg (A t *ᵥ x + B t *ᵥ u)
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hPtil_quad
  have hQx : 0 ≤ x ⬝ᵥ (Q t *ᵥ x) := by
    simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg x
  have hRu : 0 ≤ u ⬝ᵥ (R t *ᵥ u) := by
    simpa only [star_trivial] using hR.dotProduct_mulVec_nonneg u
  have hquad : 0 ≤ (θ₂ - θ₁) * (x ⬝ᵥ (Q t *ᵥ x) + u ⬝ᵥ (R t *ᵥ u)) :=
    mul_nonneg (sub_nonneg.mpr hθ₁₂) (add_nonneg hQx hRu)
  linarith

variable {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ}
  {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ} {SigmaE : ℕ → Matrix m m ℝ} {N : ℕ}

private lemma leqr_backward_monotone_aux (hQ : ∀ k ≤ N, (Q k).PosSemidef)
    (hR : ∀ k < N, (R k).PosDef) (hW : ∀ k < N, (W k).PosDef)
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₁₂ : θ₁ < θ₂)
    (hS₂ : IsLEQRFeasible A B Q R W N θ₂) :
    ∀ k ≤ N,
      (leqrRiccatiP A B Q R W N θ₁ (N - k)).PosSemidef ∧
        θ₁ • leqrRiccatiP A B Q R W N θ₁ (N - k) ≤
          θ₂ • leqrRiccatiP A B Q R W N θ₂ (N - k) ∧
        ∀ t, N - k ≤ t → t < N →
          (leqrRiccatiS A B Q R W N θ₁ t).PosDef ∧
            (2 * θ₁) • leqrRiccatiPtilde A B Q R W N θ₁ t ≤
              (2 * θ₂) • leqrRiccatiPtilde A B Q R W N θ₂ t := by
  have hWD₂ := isLEQRWellDefined_and_posSemidef_of_isLEQRFeasible hQ hR hW hS₂
  have hPtil₂ := hWD₂.2.2.1
  have hH₂ := hWD₂.2.2.2
  intro k hk
  induction k with
  | zero =>
    rw [Nat.sub_zero, leqrRiccatiP_terminal, leqrRiccatiP_terminal]
    refine ⟨hQ N le_rfl, ?_, fun t ht₁ ht₂ ↦ by omega⟩
    rw [Matrix.le_iff, ← sub_smul]
    exact (hQ N le_rfl).smul (sub_nonneg.mpr hθ₁₂.le)
  | succ k ih =>
    set t := N - (k + 1)
    have ht : t < N := by omega
    have hsucc : t + 1 = N - k := by omega
    obtain ⟨hP1_next, hP_le_next, htail⟩ := ih (by omega)
    rw [← hsucc] at hP1_next hP_le_next
    have hS_le : leqrRiccatiS A B Q R W N θ₂ t ≤ leqrRiccatiS A B Q R W N θ₁ t := by
      rw [Matrix.le_iff, leqrRiccatiS_def, leqrRiccatiS_def]
      have hdiff : ((W t)⁻¹ - (2 * θ₁) • leqrRiccatiP A B Q R W N θ₁ (t + 1)) -
          ((W t)⁻¹ - (2 * θ₂) • leqrRiccatiP A B Q R W N θ₂ (t + 1)) =
          (2 : ℝ) • (θ₂ • leqrRiccatiP A B Q R W N θ₂ (t + 1) -
            θ₁ • leqrRiccatiP A B Q R W N θ₁ (t + 1)) := by
        ext i j
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [hdiff]
      exact (Matrix.le_iff.mp hP_le_next).smul (by norm_num)
    have hS1_t : (leqrRiccatiS A B Q R W N θ₁ t).PosDef := posDef_of_le (hS₂ t ht) hS_le
    have h2Ptil_le : (2 * θ₁) • leqrRiccatiPtilde A B Q R W N θ₁ t ≤
        (2 * θ₂) • leqrRiccatiPtilde A B Q R W N θ₂ t := by
      rw [leqrRiccatiPtilde_eq_leqrTiltedMatrix, leqrRiccatiPtilde_eq_leqrTiltedMatrix,
        two_mul_smul_leqrTiltedMatrix hS1_t.isUnit,
        two_mul_smul_leqrTiltedMatrix (hS₂ t ht).isUnit]
      have hSinv_le : (leqrRiccatiS A B Q R W N θ₁ t)⁻¹ ≤ (leqrRiccatiS A B Q R W N θ₂ t)⁻¹ :=
        (hS₂ t ht).inv_le_inv hS_le
      have hW_inv_symm : ((W t)⁻¹)ᵀ = (W t)⁻¹ := (hW t ht).isHermitian.isSymm.inv.eq
      have hcong := le_of_transpose_mul_mul_le (W t)⁻¹ hSinv_le
      rw [hW_inv_symm] at hcong
      rw [Matrix.le_iff] at hcong ⊢
      have hdiff :
          (-(W t)⁻¹ + (W t)⁻¹ * (leqrRiccatiS A B Q R W N θ₂ t)⁻¹ * (W t)⁻¹) -
            (-(W t)⁻¹ + (W t)⁻¹ * (leqrRiccatiS A B Q R W N θ₁ t)⁻¹ * (W t)⁻¹) =
          (W t)⁻¹ * (leqrRiccatiS A B Q R W N θ₂ t)⁻¹ * (W t)⁻¹ -
            (W t)⁻¹ * (leqrRiccatiS A B Q R W N θ₁ t)⁻¹ * (W t)⁻¹ := by
        abel
      rw [← leqrRiccatiS_eq_leqrPrecisionPencil, ← leqrRiccatiS_eq_leqrPrecisionPencil, hdiff]
      exact hcong
    have hPtil_le : θ₁ • leqrRiccatiPtilde A B Q R W N θ₁ t ≤
        θ₂ • leqrRiccatiPtilde A B Q R W N θ₂ t := by
      have hhalf := smul_le_smul_of_nonneg_left h2Ptil_le (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      simpa only [smul_smul, show (2⁻¹ : ℝ) * (2 * θ₁) = θ₁ by ring,
        show (2⁻¹ : ℝ) * (2 * θ₂) = θ₂ by ring] using hhalf
    have hPtil₁ : (leqrRiccatiPtilde A B Q R W N θ₁ t).PosSemidef :=
      posSemidef_leqrTiltedMatrix hP1_next (hW t ht) hS1_t
    have hP1_t : (leqrRiccatiP A B Q R W N θ₁ t).PosSemidef := by
      rw [leqrRiccatiP_eq_riccatiStep A B Q R W ht θ₁]
      exact Matrix.posSemidef_riccatiStep (A t) (B t) (hQ t ht.le) (hR t ht) hPtil₁
    have hH₁_t : (leqrRiccatiHtilde A B Q R W N θ₁ t).PosDef := by
      rw [leqrRiccatiHtilde_eq_lqrControlHessian]
      exact Matrix.posDef_lqrControlHessian (B t) (hR t ht) hPtil₁
    have hP_le_t : θ₁ • leqrRiccatiP A B Q R W N θ₁ t ≤ θ₂ • leqrRiccatiP A B Q R W N θ₂ t := by
      have hPtil₁_symm : (leqrRiccatiPtilde A B Q R W N θ₁ t).IsSymm :=
        hPtil₁.isHermitian.isSymm
      have hPtil₂_symm : (leqrRiccatiPtilde A B Q R W N θ₂ t).IsSymm :=
        (hPtil₂ t ht).isHermitian.isSymm
      have htr₁ : ((A t)ᵀ * leqrRiccatiPtilde A B Q R W N θ₁ t * B t)ᵀ =
          (B t)ᵀ * leqrRiccatiPtilde A B Q R W N θ₁ t * A t := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          hPtil₁_symm.eq, Matrix.mul_assoc]
      have htr₂ : ((A t)ᵀ * leqrRiccatiPtilde A B Q R W N θ₂ t * B t)ᵀ =
          (B t)ᵀ * leqrRiccatiPtilde A B Q R W N θ₂ t * A t := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          hPtil₂_symm.eq, Matrix.mul_assoc]
      have hΓ₁_eq : θ₁ • leqrGammaBlock A B Q R W N θ₁ t =
          Matrix.fromBlocks
            (θ₁ • (Q t + (A t)ᵀ * leqrRiccatiPtilde A B Q R W N θ₁ t * A t))
            (θ₁ • ((A t)ᵀ * leqrRiccatiPtilde A B Q R W N θ₁ t * B t))
            (θ₁ • ((A t)ᵀ * leqrRiccatiPtilde A B Q R W N θ₁ t * B t))ᵀ
            (θ₁ • leqrRiccatiHtilde A B Q R W N θ₁ t) := by
        rw [smul_leqrGammaBlock_eq_fromBlocks, Matrix.transpose_smul, htr₁]
      have hΓ₂_eq : θ₂ • leqrGammaBlock A B Q R W N θ₂ t =
          Matrix.fromBlocks
            (θ₂ • (Q t + (A t)ᵀ * leqrRiccatiPtilde A B Q R W N θ₂ t * A t))
            (θ₂ • ((A t)ᵀ * leqrRiccatiPtilde A B Q R W N θ₂ t * B t))
            (θ₂ • ((A t)ᵀ * leqrRiccatiPtilde A B Q R W N θ₂ t * B t))ᵀ
            (θ₂ • leqrRiccatiHtilde A B Q R W N θ₂ t) := by
        rw [smul_leqrGammaBlock_eq_fromBlocks, Matrix.transpose_smul, htr₂]
      have hΓ_le := smul_leqrGammaBlock_le_smul_leqrGammaBlock (hQ t ht.le) (hR t ht).posSemidef
        hθ₁₂.le hPtil₁_symm hPtil₂_symm hPtil_le
      have hΓ₁_symm := smul_leqrGammaBlock_isSymm (hQ t ht.le).isHermitian.isSymm
        (hR t ht).isHermitian.isSymm hPtil₁_symm (θ := θ₁)
      have hΓ₂_symm := smul_leqrGammaBlock_isSymm (hQ t ht.le).isHermitian.isSymm
        (hR t ht).isHermitian.isSymm hPtil₂_symm (θ := θ₂)
      rw [hΓ₁_eq] at hΓ₁_symm hΓ_le
      rw [hΓ₂_eq] at hΓ₂_symm hΓ_le
      have hSchur := Matrix.PosDef.schurComplement_real_le_of_fromBlocks_le
        (hH₁_t.smul hθ₁) ((hH₂ t ht).smul (hθ₁.trans hθ₁₂)) hΓ₁_symm hΓ₂_symm hΓ_le
      have hsc₁ : Matrix.schurComplement
          (θ₁ • (Q t + (A t)ᵀ * leqrRiccatiPtilde A B Q R W N θ₁ t * A t))
          (θ₁ • ((A t)ᵀ * leqrRiccatiPtilde A B Q R W N θ₁ t * B t))
          (θ₁ • leqrRiccatiHtilde A B Q R W N θ₁ t) =
          θ₁ • leqrRiccatiP A B Q R W N θ₁ t := by
        rw [schurComplement_smul _ _ _ hθ₁.ne',
          schurComplement_leqrGammaBlock A B Q R W ht hPtil₁_symm]
      have hsc₂ : Matrix.schurComplement
          (θ₂ • (Q t + (A t)ᵀ * leqrRiccatiPtilde A B Q R W N θ₂ t * A t))
          (θ₂ • ((A t)ᵀ * leqrRiccatiPtilde A B Q R W N θ₂ t * B t))
          (θ₂ • leqrRiccatiHtilde A B Q R W N θ₂ t) =
          θ₂ • leqrRiccatiP A B Q R W N θ₂ t := by
        rw [schurComplement_smul _ _ _ (hθ₁.trans hθ₁₂).ne',
          schurComplement_leqrGammaBlock A B Q R W ht hPtil₂_symm]
      rwa [hsc₁, hsc₂] at hSchur
    refine ⟨hP1_t, hP_le_t, fun s hs₁ hs₂ ↦ ?_⟩
    rcases eq_or_lt_of_le hs₁ with rfl | hgt
    · exact ⟨hS1_t, h2Ptil_le⟩
    · exact htail s (by omega) hs₂

/-- **Monotonicity of standard LEQR feasibility and scaled Riccati matrices** for `0 < θ₁ < θ₂`:
if `θ₂` is process-noise feasible, then `θ₁` is also process-noise feasible,
`0 ≤ θ₁ • P_t(θ₁) ≤ θ₂ • P_t(θ₂)` for all `t ≤ N`, and
`(2 * θ₁) • P̃_{t+1}(θ₁) ≤ (2 * θ₂) • P̃_{t+1}(θ₂)` for all `t < N`. -/
theorem isLEQRFeasible_and_smul_leqrRiccatiP_le_of_pos_lt
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₁₂ : θ₁ < θ₂)
    (hS₂ : IsLEQRFeasible A B Q R W N θ₂) :
    IsLEQRFeasible A B Q R W N θ₁ ∧
      (∀ t ≤ N, 0 ≤ θ₁ • leqrRiccatiP A B Q R W N θ₁ t ∧
        θ₁ • leqrRiccatiP A B Q R W N θ₁ t ≤ θ₂ • leqrRiccatiP A B Q R W N θ₂ t) ∧
      ∀ t < N, (2 * θ₁) • leqrRiccatiPtilde A B Q R W N θ₁ t ≤
        (2 * θ₂) • leqrRiccatiPtilde A B Q R W N θ₂ t := by
  have hback := leqr_backward_monotone_aux hQ hR hW hθ₁ hθ₁₂ hS₂
  have hfull := hback N le_rfl
  rw [Nat.sub_self] at hfull
  refine ⟨fun t ht ↦ (hfull.2.2 t (Nat.zero_le t) ht).1, fun t ht ↦ ?_,
    fun t ht ↦ (hfull.2.2 t (Nat.zero_le t) ht).2⟩
  have hsub := hback (N - t) (Nat.sub_le N t)
  rw [show N - (N - t) = t by omega] at hsub
  exact ⟨Matrix.nonneg_iff_posSemidef.mpr (hsub.1.smul hθ₁.le), hsub.2.1⟩

/-- **Monotonicity of input-randomization feasibility** for `0 < θ₁ < θ₂`: joint feasibility at `θ₂`
implies input-randomization feasibility at `θ₁`. -/
theorem isRandLEQRFeasible_of_pos_lt
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₁₂ : θ₁ < θ₂)
    (hS₂ : IsLEQRFeasible A B Q R W N θ₂)
    (hXi₂ : IsRandLEQRFeasible A B Q R W SigmaE N θ₂) :
    IsRandLEQRFeasible A B Q R W SigmaE N θ₁ := by
  have hPtil_le := (isLEQRFeasible_and_smul_leqrRiccatiP_le_of_pos_lt hQ hR hW hθ₁ hθ₁₂ hS₂).2.2
  rw [isRandLEQRFeasible_iff]
  intro t ht
  have hH_le : (2 * θ₁) • leqrRiccatiHtilde A B Q R W N θ₁ t ≤
      (2 * θ₂) • leqrRiccatiHtilde A B Q R W N θ₂ t := by
    have h_conj (c : ℝ) (P : Matrix n n ℝ) :
        (B t)ᵀ * (c • P) * B t = c • ((B t)ᵀ * P * B t) := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [leqrRiccatiHtilde_def, leqrRiccatiHtilde_def, smul_add, smul_add,
      ← h_conj (2 * θ₁), ← h_conj (2 * θ₂)]
    have hR_le : (2 * θ₁) • R t ≤ (2 * θ₂) • R t := by
      rw [Matrix.le_iff, ← sub_smul]
      exact (hR t ht).posSemidef.smul (by linarith)
    exact add_le_add hR_le (le_of_transpose_mul_mul_le (B t) (hPtil_le t ht))
  have hXi_le : leqrRandXi A B Q R W SigmaE N θ₂ t ≤ leqrRandXi A B Q R W SigmaE N θ₁ t := by
    rw [leqrRandXi_def, leqrRandXi_def]
    rw [Matrix.le_iff] at hH_le ⊢
    have hdiff : ((SigmaE t)⁻¹ - (2 * θ₁) • leqrRiccatiHtilde A B Q R W N θ₁ t) -
        ((SigmaE t)⁻¹ - (2 * θ₂) • leqrRiccatiHtilde A B Q R W N θ₂ t) =
        (2 * θ₂) • leqrRiccatiHtilde A B Q R W N θ₂ t -
          (2 * θ₁) • leqrRiccatiHtilde A B Q R W N θ₁ t := by
      abel
    simpa only [hdiff] using hH_le
  exact posDef_of_le (hXi₂ t ht) hXi_le

/-- Downward closure of `leqrJointFeasibleSet` on positive parameters `0 < θ₁ < θ₂`.
-/
theorem mem_leqrJointFeasibleSet_of_pos_lt
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₁₂ : θ₁ < θ₂)
    (hmem₂ : θ₂ ∈ leqrJointFeasibleSet A B Q R W SigmaE N) :
    θ₁ ∈ leqrJointFeasibleSet A B Q R W SigmaE N := by
  rw [mem_leqrJointFeasibleSet_iff] at hmem₂ ⊢
  have hS₁ := (isLEQRFeasible_and_smul_leqrRiccatiP_le_of_pos_lt hQ hR hW hθ₁ hθ₁₂ hmem₂.2.2.1).1
  have hXi₁ := isRandLEQRFeasible_of_pos_lt hQ hR hW hθ₁ hθ₁₂ hmem₂.2.2.1 hmem₂.2.2.2
  exact ⟨hθ₁.ne', (isLEQRWellDefined_and_posSemidef_of_isLEQRFeasible hQ hR hW hS₁).1, hS₁, hXi₁⟩

/-- **Full monotonicity of `leqrJointFeasibleSet`**: if `θ₂ ∈ Θ`, `θ₁ < θ₂`, and
`θ₁ ≠ 0`, then `θ₁ ∈ Θ`. -/
theorem mem_leqrJointFeasibleSet_of_lt
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) (hSigma : ∀ k < N, (SigmaE k).PosDef)
    {θ₁ θ₂ : ℝ} (hθ₁₂ : θ₁ < θ₂) (hθ₁_ne : θ₁ ≠ 0)
    (hmem₂ : θ₂ ∈ leqrJointFeasibleSet A B Q R W SigmaE N) :
    θ₁ ∈ leqrJointFeasibleSet A B Q R W SigmaE N := by
  rcases lt_trichotomy θ₁ 0 with hneg | rfl | hpos
  · exact mem_leqrJointFeasibleSet_of_neg hQ hR hW hSigma hneg
  · exact absurd rfl hθ₁_ne
  · exact mem_leqrJointFeasibleSet_of_pos_lt hQ hR hW hpos hθ₁₂ hmem₂

end Monotonicity

/-! ### 3. Symmetry, Continuity, and Openness -/

section ContinuityAndOpenness

variable {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ}
  {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ} {SigmaE : ℕ → Matrix m m ℝ} {N : ℕ}

private lemma isSymm_leqrRiccatiP_backward (hQ : ∀ k ≤ N, (Q k).IsSymm)
    (hR : ∀ k < N, (R k).IsSymm) (hW : ∀ k < N, (W k).IsSymm) (θ : ℝ) :
    ∀ k ≤ N, (leqrRiccatiP A B Q R W N θ (N - k)).IsSymm := by
  intro k hk
  induction k with
  | zero =>
    rw [Nat.sub_zero, leqrRiccatiP_terminal]
    exact hQ N le_rfl
  | succ k ih =>
    set t := N - (k + 1)
    have ht : t < N := by omega
    have hnext : (leqrRiccatiP A B Q R W N θ (t + 1)).IsSymm := by
      rw [show t + 1 = N - k by omega]
      exact ih (by omega)
    rw [leqrRiccatiP_eq_riccatiStep A B Q R W ht θ]
    exact Matrix.isSymm_riccatiStep (A t) (B t) (hQ t ht.le) (hR t ht)
      (isSymm_leqrTiltedMatrix (hW t ht) hnext θ)

/-- Symmetry of `leqrRiccatiP A B Q R W N θ t` for all `θ : ℝ` and `t ≤ N`. -/
theorem isSymm_leqrRiccatiP (hQ : ∀ k ≤ N, (Q k).IsSymm) (hR : ∀ k < N, (R k).IsSymm)
    (hW : ∀ k < N, (W k).IsSymm) (θ : ℝ) {t : ℕ} (ht : t ≤ N) :
    (leqrRiccatiP A B Q R W N θ t).IsSymm := by
  have h := isSymm_leqrRiccatiP_backward (A := A) (B := B) hQ hR hW θ (N - t) (Nat.sub_le N t)
  rwa [show N - (N - t) = t by omega] at h

/-- Symmetry of `leqrRiccatiS A B Q R W N θ t` for all `θ : ℝ` and `t < N`. -/
theorem isSymm_leqrRiccatiS (hQ : ∀ k ≤ N, (Q k).IsSymm) (hR : ∀ k < N, (R k).IsSymm)
    (hW : ∀ k < N, (W k).IsSymm) (θ : ℝ) {t : ℕ} (ht : t < N) :
    (leqrRiccatiS A B Q R W N θ t).IsSymm := by
  rw [leqrRiccatiS_eq_leqrPrecisionPencil]
  exact isSymm_leqrPrecisionPencil (hW t ht)
    (isSymm_leqrRiccatiP hQ hR hW θ ht) θ

/-- Symmetry of `leqrRiccatiPtilde A B Q R W N θ t` for all `θ : ℝ` and `t < N`. -/
theorem isSymm_leqrRiccatiPtilde (hQ : ∀ k ≤ N, (Q k).IsSymm) (hR : ∀ k < N, (R k).IsSymm)
    (hW : ∀ k < N, (W k).IsSymm) (θ : ℝ) {t : ℕ} (ht : t < N) :
    (leqrRiccatiPtilde A B Q R W N θ t).IsSymm := by
  rw [leqrRiccatiPtilde_eq_leqrTiltedMatrix]
  exact isSymm_leqrTiltedMatrix (hW t ht) (isSymm_leqrRiccatiP hQ hR hW θ ht) θ

/-- Symmetry of `leqrRiccatiHtilde A B Q R W N θ t` for all `θ : ℝ` and `t < N`. -/
theorem isSymm_leqrRiccatiHtilde (hQ : ∀ k ≤ N, (Q k).IsSymm) (hR : ∀ k < N, (R k).IsSymm)
    (hW : ∀ k < N, (W k).IsSymm) (θ : ℝ) {t : ℕ} (ht : t < N) :
    (leqrRiccatiHtilde A B Q R W N θ t).IsSymm := by
  rw [leqrRiccatiHtilde_eq_lqrControlHessian]
  exact Matrix.isSymm_lqrControlHessian (B t) (hR t ht) (isSymm_leqrRiccatiPtilde hQ hR hW θ ht)

/-- Symmetry of `leqrRandXi A B Q R W SigmaE N θ t` for all `θ : ℝ` and `t < N`. -/
theorem isSymm_leqrRandXi (hQ : ∀ k ≤ N, (Q k).IsSymm) (hR : ∀ k < N, (R k).IsSymm)
    (hW : ∀ k < N, (W k).IsSymm) (hSigma : ∀ k < N, (SigmaE k).IsSymm)
    (θ : ℝ) {t : ℕ} (ht : t < N) :
    (leqrRandXi A B Q R W SigmaE N θ t).IsSymm := by
  rw [leqrRandXi_eq_leqrPrecisionPencil]
  exact isSymm_leqrPrecisionPencil (hSigma t ht) (isSymm_leqrRiccatiHtilde hQ hR hW θ ht) θ

private lemma continuousAt_leqrRiccati_step_aux
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) {θ₀ : ℝ} (hS₀ : IsLEQRFeasible A B Q R W N θ₀)
    {t : ℕ} (ht : t < N)
    (hcontNext : ContinuousAt (fun θ ↦ leqrRiccatiP A B Q R W N θ (t + 1)) θ₀) :
    ContinuousAt (fun θ ↦ leqrRiccatiS A B Q R W N θ t) θ₀ ∧
      ContinuousAt (fun θ ↦ leqrRiccatiPtilde A B Q R W N θ t) θ₀ ∧
      ContinuousAt (fun θ ↦ leqrRiccatiHtilde A B Q R W N θ t) θ₀ ∧
      ContinuousAt (fun θ ↦ leqrRiccatiP A B Q R W N θ t) θ₀ := by
  have hH₀ := (isLEQRWellDefined_and_posSemidef_of_isLEQRFeasible hQ hR hW hS₀).2.2.2 t ht
  have hS_cont : ContinuousAt (fun θ ↦ leqrRiccatiS A B Q R W N θ t) θ₀ := by
    simp_rw [leqrRiccatiS_def]
    fun_prop
  have hSinv_cont : ContinuousAt (fun θ ↦ (leqrRiccatiS A B Q R W N θ t)⁻¹) θ₀ :=
    ContinuousAt.matrix_inv hS_cont (hS₀ t ht).det_pos.ne'
  have hPtil_cont : ContinuousAt (fun θ ↦ leqrRiccatiPtilde A B Q R W N θ t) θ₀ := by
    simp_rw [leqrRiccatiPtilde_def]
    fun_prop
  have hH_cont : ContinuousAt (fun θ ↦ leqrRiccatiHtilde A B Q R W N θ t) θ₀ := by
    simp_rw [leqrRiccatiHtilde_def]
    fun_prop
  have hHinv_cont : ContinuousAt (fun θ ↦ (leqrRiccatiHtilde A B Q R W N θ t)⁻¹) θ₀ :=
    ContinuousAt.matrix_inv hH_cont hH₀.det_pos.ne'
  have hP_cont : ContinuousAt (fun θ ↦ leqrRiccatiP A B Q R W N θ t) θ₀ := by
    simp_rw [leqrRiccatiP_of_lt A B Q R W ht]
    fun_prop
  exact ⟨hS_cont, hPtil_cont, hH_cont, hP_cont⟩

private lemma continuousAt_leqrRiccatiP_backward
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) {θ₀ : ℝ} (hS₀ : IsLEQRFeasible A B Q R W N θ₀) :
    ∀ k ≤ N, ContinuousAt (fun θ ↦ leqrRiccatiP A B Q R W N θ (N - k)) θ₀ := by
  intro k hk
  induction k with
  | zero =>
    simp_rw [Nat.sub_zero, leqrRiccatiP_terminal]
    exact continuousAt_const
  | succ k ih =>
    set t := N - (k + 1)
    have ht : t < N := by omega
    have hcontNext : ContinuousAt (fun θ ↦ leqrRiccatiP A B Q R W N θ (t + 1)) θ₀ := by
      have heq : t + 1 = N - k := by omega
      simpa only [heq] using ih (by omega)
    exact (continuousAt_leqrRiccati_step_aux hQ hR hW hS₀ ht hcontNext).2.2.2

/-- Continuity of `θ ↦ leqrRiccatiP A B Q R W N θ t` at any process-noise feasible parameter
`θ₀`, for every `t ≤ N`. -/
theorem continuousAt_leqrRiccatiP_of_isLEQRFeasible
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) {θ₀ : ℝ} (hS₀ : IsLEQRFeasible A B Q R W N θ₀)
    {t : ℕ} (ht : t ≤ N) :
    ContinuousAt (fun θ ↦ leqrRiccatiP A B Q R W N θ t) θ₀ := by
  have h := continuousAt_leqrRiccatiP_backward hQ hR hW hS₀ (N - t) (Nat.sub_le N t)
  have heq : N - (N - t) = t := by omega
  simpa only [heq] using h

/-- Continuity of `θ ↦ leqrRiccatiS A B Q R W N θ t` at any process-noise feasible parameter
`θ₀`, for every `t < N`. -/
theorem continuousAt_leqrRiccatiS_of_isLEQRFeasible
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) {θ₀ : ℝ} (hS₀ : IsLEQRFeasible A B Q R W N θ₀)
    {t : ℕ} (ht : t < N) :
    ContinuousAt (fun θ ↦ leqrRiccatiS A B Q R W N θ t) θ₀ :=
  (continuousAt_leqrRiccati_step_aux hQ hR hW hS₀ ht
    (continuousAt_leqrRiccatiP_of_isLEQRFeasible hQ hR hW hS₀ ht)).1

/-- Continuity of `θ ↦ leqrRiccatiPtilde A B Q R W N θ t` at any process-noise feasible parameter
`θ₀`, for every `t < N`. -/
theorem continuousAt_leqrRiccatiPtilde_of_isLEQRFeasible
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) {θ₀ : ℝ} (hS₀ : IsLEQRFeasible A B Q R W N θ₀)
    {t : ℕ} (ht : t < N) :
    ContinuousAt (fun θ ↦ leqrRiccatiPtilde A B Q R W N θ t) θ₀ :=
  (continuousAt_leqrRiccati_step_aux hQ hR hW hS₀ ht
    (continuousAt_leqrRiccatiP_of_isLEQRFeasible hQ hR hW hS₀ ht)).2.1

/-- Continuity of `θ ↦ leqrRiccatiHtilde A B Q R W N θ t` at any process-noise feasible parameter
`θ₀`, for every `t < N`. -/
theorem continuousAt_leqrRiccatiHtilde_of_isLEQRFeasible
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) {θ₀ : ℝ} (hS₀ : IsLEQRFeasible A B Q R W N θ₀)
    {t : ℕ} (ht : t < N) :
    ContinuousAt (fun θ ↦ leqrRiccatiHtilde A B Q R W N θ t) θ₀ :=
  (continuousAt_leqrRiccati_step_aux hQ hR hW hS₀ ht
    (continuousAt_leqrRiccatiP_of_isLEQRFeasible hQ hR hW hS₀ ht)).2.2.1

/-- Continuity of `θ ↦ leqrRandXi A B Q R W SigmaE N θ t` at any process-noise feasible parameter
`θ₀`, for every `t < N`. -/
theorem continuousAt_leqrRandXi_of_isLEQRFeasible
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) {θ₀ : ℝ} (hS₀ : IsLEQRFeasible A B Q R W N θ₀)
    {t : ℕ} (ht : t < N) :
    ContinuousAt (fun θ ↦ leqrRandXi A B Q R W SigmaE N θ t) θ₀ := by
  simp_rw [leqrRandXi_def]
  exact continuousAt_const.sub ((continuousAt_const.mul continuousAt_id).smul
    (continuousAt_leqrRiccatiHtilde_of_isLEQRFeasible hQ hR hW hS₀ ht))

/-- The augmented joint feasibility set `{θ | IsLEQRFeasible θ ∧ IsRandLEQRFeasible θ}` (which
contains `0`) is open in `ℝ`. -/
theorem isOpen_feasiblePairSet
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) (hSigma : ∀ k < N, (SigmaE k).PosDef) :
    IsOpen {θ : ℝ | IsLEQRFeasible A B Q R W N θ ∧ IsRandLEQRFeasible A B Q R W SigmaE N θ} := by
  let Un : Set (Matrix n n ℝ) :=
    {M : Matrix n n ℝ | ∀ x : n → ℝ, x ≠ 0 → 0 < RCLike.re (star x ⬝ᵥ M *ᵥ x)}
  let Um : Set (Matrix m m ℝ) :=
    {M : Matrix m m ℝ | ∀ x : m → ℝ, x ≠ 0 → 0 < RCLike.re (star x ⬝ᵥ M *ᵥ x)}
  have hUn : IsOpen Un := TauCeti.isOpen_setOfPred_re_dotProduct_pos
  have hUm : IsOpen Um := TauCeti.isOpen_setOfPred_re_dotProduct_pos
  rw [isOpen_iff_mem_nhds]
  intro θ₀ hθ₀
  obtain ⟨hS₀, hXi₀⟩ := hθ₀
  have hev_step : ∀ t : Fin N, ∀ᶠ θ in 𝓝 θ₀,
      leqrRiccatiS A B Q R W N θ t.1 ∈ Un ∧ leqrRandXi A B Q R W SigmaE N θ t.1 ∈ Um := by
    intro t
    have hS_mem : leqrRiccatiS A B Q R W N θ₀ t.1 ∈ Un := fun x hx ↦ by
      simpa only [RCLike.re_to_real] using (hS₀ t.1 t.2).dotProduct_mulVec_pos hx
    have hXi_mem : leqrRandXi A B Q R W SigmaE N θ₀ t.1 ∈ Um := fun x hx ↦ by
      simpa only [RCLike.re_to_real] using (hXi₀ t.1 t.2).dotProduct_mulVec_pos hx
    have hS_nhds :=
      (continuousAt_leqrRiccatiS_of_isLEQRFeasible hQ hR hW hS₀ t.2).preimage_mem_nhds
        (hUn.mem_nhds hS_mem)
    have hXi_nhds :=
      (continuousAt_leqrRandXi_of_isLEQRFeasible
        (SigmaE := SigmaE) hQ hR hW hS₀ t.2).preimage_mem_nhds
        (hUm.mem_nhds hXi_mem)
    exact Filter.Eventually.and hS_nhds hXi_nhds
  have hev : ∀ᶠ θ in 𝓝 θ₀, ∀ t : Fin N,
      leqrRiccatiS A B Q R W N θ t.1 ∈ Un ∧ leqrRandXi A B Q R W SigmaE N θ t.1 ∈ Um :=
    Filter.eventually_all.mpr hev_step
  filter_upwards [hev] with θ hθ
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hSymm := isSymm_leqrRiccatiS (A := A) (B := B)
      (fun k hk ↦ (hQ k hk).isHermitian.isSymm)
      (fun k hk ↦ (hR k hk).isHermitian.isSymm) (fun k hk ↦ (hW k hk).isHermitian.isSymm) θ ht
    exact Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hSymm)
      fun x hx ↦ by simpa only [RCLike.re_to_real] using (hθ ⟨t, ht⟩).1 x hx
  · have hSymm := isSymm_leqrRandXi (A := A) (B := B)
      (fun k hk ↦ (hQ k hk).isHermitian.isSymm)
      (fun k hk ↦ (hR k hk).isHermitian.isSymm) (fun k hk ↦ (hW k hk).isHermitian.isSymm)
      (fun k hk ↦ (hSigma k hk).isHermitian.isSymm) θ ht
    exact Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hSymm)
      fun x hx ↦ by simpa only [RCLike.re_to_real] using (hθ ⟨t, ht⟩).2 x hx

/-- Openness of `leqrJointFeasibleSet` in `ℝ`. -/
theorem isOpen_leqrJointFeasibleSet
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) (hSigma : ∀ k < N, (SigmaE k).PosDef) :
    IsOpen (leqrJointFeasibleSet A B Q R W SigmaE N) := by
  have heq : leqrJointFeasibleSet A B Q R W SigmaE N =
      {θ : ℝ | IsLEQRFeasible A B Q R W N θ ∧ IsRandLEQRFeasible A B Q R W SigmaE N θ} \ {0} := by
    ext θ
    simp only [mem_leqrJointFeasibleSet_iff, Set.mem_sdiff, Set.mem_ofPred_eq,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨hne, _, hS, hXi⟩ ↦ ⟨⟨hS, hXi⟩, hne⟩, fun ⟨⟨hS, hXi⟩, hne⟩ ↦ ?_⟩
    exact ⟨hne, (isLEQRWellDefined_and_posSemidef_of_isLEQRFeasible hQ hR hW hS).1, hS, hXi⟩
  rw [heq]
  exact (isOpen_feasiblePairSet hQ hR hW hSigma).sdiff isClosed_singleton

/-- Under standing positivity, there exists a strictly positive parameter `θ > 0` in
`leqrJointFeasibleSet`. -/
theorem exists_pos_mem_leqrJointFeasibleSet
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) (hSigma : ∀ k < N, (SigmaE k).PosDef) :
    ∃ θ : ℝ, 0 < θ ∧ θ ∈ leqrJointFeasibleSet A B Q R W SigmaE N := by
  have hopen := isOpen_feasiblePairSet (A := A) (B := B) (Q := Q) (R := R) (W := W)
    (SigmaE := SigmaE) (N := N) hQ hR hW hSigma
  have h0 : (0 : ℝ) ∈
      {θ : ℝ | IsLEQRFeasible A B Q R W N θ ∧ IsRandLEQRFeasible A B Q R W SigmaE N θ} :=
    ⟨isLEQRFeasible_zero hW, isRandLEQRFeasible_zero hSigma⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
  have hmem_pair : ε / 2 ∈
      {θ : ℝ | IsLEQRFeasible A B Q R W N θ ∧ IsRandLEQRFeasible A B Q R W SigmaE N θ} :=
    hball (by simp [abs_of_pos hε, hε])
  refine ⟨ε / 2, half_pos hε, ?_⟩
  rw [mem_leqrJointFeasibleSet_iff]
  exact ⟨(half_pos hε).ne',
    (isLEQRWellDefined_and_posSemidef_of_isLEQRFeasible hQ hR hW hmem_pair.1).1,
    hmem_pair.1, hmem_pair.2⟩

end ContinuityAndOpenness

/-! ### 4. Spectral Upper Bound -/

section SpectralUpperBound

variable {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ}
  {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ} {SigmaE : ℕ → Matrix m m ℝ} {N : ℕ}

private lemma minEigenvalue_mul_norm_sq_le_dotProduct [Nonempty m] {M : Matrix m m ℝ}
    (hM : M.IsHermitian) (x : EuclideanSpace ℝ m) :
    (Finset.univ.inf' Finset.univ_nonempty hM.eigenvalues) * ‖x‖ ^ 2 ≤
      x.ofLp ⬝ᵥ M *ᵥ x.ofLp := by
  let b := hM.eigenvectorBasis
  let c : m → ℝ := fun j ↦ ⟪b j, x⟫
  have hx : x = ∑ j, c j • b j := (b.sum_repr' x).symm
  have hquad : x.ofLp ⬝ᵥ M *ᵥ x.ofLp = ∑ j, hM.eigenvalues j * (c j) ^ 2 := by
    conv_lhs => rw [← inner_toEuclideanLin_eq_dotProduct_mulVec, hx]
    have h := hM.inner_toEuclideanLin_sum_smul_eigenvectorBasis c
    simpa only [RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs, sq_abs] using h
  have hnorm : ‖x‖ ^ 2 = ∑ j, (c j) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [hx]
    rw [b.orthonormal.inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [sq]
  rw [hquad, hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (Finset.inf'_le hM.eigenvalues (Finset.mem_univ j)) (sq_nonneg _)

private lemma exists_unit_dotProduct_eq_minEigenvalue [Nonempty m] {M : Matrix m m ℝ}
    (hM : M.IsHermitian) :
    ∃ v : EuclideanSpace ℝ m, ‖v‖ = 1 ∧
      v.ofLp ⬝ᵥ M *ᵥ v.ofLp = Finset.univ.inf' Finset.univ_nonempty hM.eigenvalues := by
  obtain ⟨i₀, -, hi₀⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty hM.eigenvalues
  let v := hM.eigenvectorBasis i₀
  refine ⟨v, hM.eigenvectorBasis.orthonormal.norm_eq_one i₀, ?_⟩
  rw [← inner_toEuclideanLin_eq_dotProduct_mulVec, hM.toEuclideanLin_eigenvectorBasis,
    RCLike.ofReal_real_eq_id, id_eq, inner_smul_right,
    hM.eigenvectorBasis.inner_eq_one i₀, mul_one, ← hi₀]

private lemma minEigenvalue_pos_of_posDef [Nonempty m] {M : Matrix m m ℝ} (hM : M.PosDef) :
    0 < Finset.univ.inf' Finset.univ_nonempty hM.isHermitian.eigenvalues := by
  obtain ⟨i₀, -, hi₀⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty hM.isHermitian.eigenvalues
  simpa only [hi₀] using hM.eigenvalues_pos i₀

/-- **Spectral upper bound on joint feasibility**: under `[Nonempty m]` and standing positivity,
any `θ ∈ leqrJointFeasibleSet` satisfies `θ < λ_min(Σ_t⁻¹) / (2 * λ_min(R_t))` at every
stage `t < N`. -/
theorem lt_minEigenvalue_inv_div_of_mem_leqrJointFeasibleSet [Nonempty m]
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) (hSigma : ∀ k < N, (SigmaE k).PosDef)
    {t : ℕ} (ht : t < N) {θ : ℝ}
    (hmem : θ ∈ leqrJointFeasibleSet A B Q R W SigmaE N) :
    θ < (Finset.univ.inf' Finset.univ_nonempty (hSigma t ht).inv.isHermitian.eigenvalues) /
      (2 * Finset.univ.inf' Finset.univ_nonempty (hR t ht).isHermitian.eigenvalues) := by
  let lamSigmaInv := Finset.univ.inf' Finset.univ_nonempty (hSigma t ht).inv.isHermitian.eigenvalues
  let lamR := Finset.univ.inf' Finset.univ_nonempty (hR t ht).isHermitian.eigenvalues
  have hlamSigmaInv : 0 < lamSigmaInv := minEigenvalue_pos_of_posDef (hSigma t ht).inv
  have hlamR : 0 < lamR := minEigenvalue_pos_of_posDef (hR t ht)
  have hrhs_pos : 0 < lamSigmaInv / (2 * lamR) := div_pos hlamSigmaInv (mul_pos (by norm_num) hlamR)
  rcases le_or_gt θ 0 with hθ_le | hθ_pos
  · exact hθ_le.trans_lt hrhs_pos
  · rw [mem_leqrJointFeasibleSet_iff] at hmem
    have hPtil : (leqrRiccatiPtilde A B Q R W N θ t).PosSemidef :=
      (isLEQRWellDefined_and_posSemidef_of_isLEQRFeasible hQ hR hW hmem.2.2.1).2.2.1 t ht
    have hXi_t : (leqrRandXi A B Q R W SigmaE N θ t).PosDef := hmem.2.2.2 t ht
    obtain ⟨v, hv_norm, hv_eig⟩ :=
      exists_unit_dotProduct_eq_minEigenvalue (hSigma t ht).inv.isHermitian
    have hv_ne : v.ofLp ≠ 0 := by
      intro h0
      have hv0 : v = 0 := WithLp.ofLp_injective 2 h0
      rw [hv0, norm_zero] at hv_norm
      exact zero_ne_one hv_norm
    have hR_low : lamR ≤ v.ofLp ⬝ᵥ (R t *ᵥ v.ofLp) := by
      have h := minEigenvalue_mul_norm_sq_le_dotProduct (hR t ht).isHermitian v
      simpa only [hv_norm, one_pow, mul_one] using h
    have hXi_pos : 0 < v.ofLp ⬝ᵥ (leqrRandXi A B Q R W SigmaE N θ t *ᵥ v.ofLp) := by
      simpa only [star_trivial] using hXi_t.dotProduct_mulVec_pos hv_ne
    have hB_nonneg : 0 ≤ v.ofLp ⬝ᵥ
        (((B t)ᵀ * leqrRiccatiPtilde A B Q R W N θ t * B t) *ᵥ v.ofLp) := by
      simpa only [star_trivial] using
        (posSemidef_transpose_mul_mul (B t) hPtil).dotProduct_mulVec_nonneg v.ofLp
    have hXi_expand : v.ofLp ⬝ᵥ (leqrRandXi A B Q R W SigmaE N θ t *ᵥ v.ofLp) =
        v.ofLp ⬝ᵥ ((SigmaE t)⁻¹ *ᵥ v.ofLp) - (2 * θ) *
          (v.ofLp ⬝ᵥ (R t *ᵥ v.ofLp) +
            v.ofLp ⬝ᵥ (((B t)ᵀ * leqrRiccatiPtilde A B Q R W N θ t * B t) *ᵥ v.ofLp)) := by
      rw [leqrRandXi_def, leqrRiccatiHtilde_def, Matrix.sub_mulVec, dotProduct_sub,
        Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.add_mulVec, dotProduct_add]
    rw [hXi_expand, hv_eig] at hXi_pos
    have hmul : (2 * θ) * lamR ≤ (2 * θ) * (v.ofLp ⬝ᵥ (R t *ᵥ v.ofLp) +
        v.ofLp ⬝ᵥ (((B t)ᵀ * leqrRiccatiPtilde A B Q R W N θ t * B t) *ᵥ v.ofLp)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2θlamR : θ * (2 * lamR) < lamSigmaInv := by linarith
    exact (lt_div_iff₀ (mul_pos (by norm_num) hlamR)).mpr h2θlamR

/-- Under `0 < N`, `[Nonempty m]`, and standing positivity, `leqrJointFeasibleSet`
is bounded above. -/
theorem bddAbove_leqrJointFeasibleSet [Nonempty m] (hN : 0 < N)
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) (hSigma : ∀ k < N, (SigmaE k).PosDef) :
    BddAbove (leqrJointFeasibleSet A B Q R W SigmaE N) :=
  ⟨(Finset.univ.inf' Finset.univ_nonempty (hSigma 0 hN).inv.isHermitian.eigenvalues) /
      (2 * Finset.univ.inf' Finset.univ_nonempty (hR 0 hN).isHermitian.eigenvalues),
    fun _ hmem ↦ (lt_minEigenvalue_inv_div_of_mem_leqrJointFeasibleSet hQ hR hW hSigma hN hmem).le⟩

end SpectralUpperBound

/-! ### 5. Interval Characterization of the Joint Feasibility Set -/

section MainCharacterization

variable {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ}
  {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ} {SigmaE : ℕ → Matrix m m ℝ} {N : ℕ}

/-- **Monotone interval characterization with explicit threshold `sSup Θ`**: under `0 < N`,
`[Nonempty m]`, and standing positivity, $\bar{\theta} := \sup \Theta \in (0, \infty)$ satisfies
$\Theta = (-\infty, \bar{\theta}) \setminus \{0\}$. -/
theorem leqrJointFeasibleSet_eq_Iio_sSup_diff [Nonempty m] (hN : 0 < N)
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) (hSigma : ∀ k < N, (SigmaE k).PosDef) :
    0 < sSup (leqrJointFeasibleSet A B Q R W SigmaE N) ∧
      leqrJointFeasibleSet A B Q R W SigmaE N =
        Set.Iio (sSup (leqrJointFeasibleSet A B Q R W SigmaE N)) \ {0} := by
  obtain ⟨θ₀, hθ₀_pos, hθ₀_mem⟩ := exists_pos_mem_leqrJointFeasibleSet
    (A := A) (B := B) (Q := Q) (R := R) (W := W) (SigmaE := SigmaE) (N := N) hQ hR hW hSigma
  have hne : (leqrJointFeasibleSet A B Q R W SigmaE N).Nonempty := ⟨θ₀, hθ₀_mem⟩
  have hbdd : BddAbove (leqrJointFeasibleSet A B Q R W SigmaE N) :=
    bddAbove_leqrJointFeasibleSet hN hQ hR hW hSigma
  have hopen : IsOpen (leqrJointFeasibleSet A B Q R W SigmaE N) :=
    isOpen_leqrJointFeasibleSet hQ hR hW hSigma
  have hsSup_pos : 0 < sSup (leqrJointFeasibleSet A B Q R W SigmaE N) :=
    hθ₀_pos.trans_le (le_csSup hbdd hθ₀_mem)
  refine ⟨hsSup_pos, ?_⟩
  ext θ
  simp only [Set.mem_sdiff, Set.mem_Iio, Set.mem_singleton_iff]
  refine ⟨fun hmem ↦ ⟨?_, (mem_leqrJointFeasibleSet_iff.mp hmem).1⟩, fun ⟨hlt, hne0⟩ ↦ ?_⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen θ hmem
    have hmem_eps : θ + ε / 2 ∈ leqrJointFeasibleSet A B Q R W SigmaE N :=
      hball (by simp [abs_of_pos hε, hε])
    have hlt_eps : θ < θ + ε / 2 := lt_add_of_pos_right θ (half_pos hε)
    exact hlt_eps.trans_le (le_csSup hbdd hmem_eps)
  · obtain ⟨θ₂, hθ₂_mem, hθ₂_gt⟩ := exists_lt_of_lt_csSup hne hlt
    exact mem_leqrJointFeasibleSet_of_lt hQ hR hW hSigma hθ₂_gt hne0 hθ₂_mem

/-- **Interval structure of the joint feasibility set**: under `0 < N`,
`[Nonempty m]`, and standing positivity, there exists $\bar{\theta} \in (0, \infty)$ such that
$\Theta = (-\infty, \bar{\theta}) \setminus \{0\}$. -/
theorem leqrJointFeasibleSet_eq_Iio_diff [Nonempty m] (hN : 0 < N)
    (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) (hSigma : ∀ k < N, (SigmaE k).PosDef) :
    ∃ θbar : ℝ, 0 < θbar ∧ leqrJointFeasibleSet A B Q R W SigmaE N = Set.Iio θbar \ {0} :=
  ⟨sSup (leqrJointFeasibleSet A B Q R W SigmaE N),
    leqrJointFeasibleSet_eq_Iio_sSup_diff hN hQ hR hW hSigma⟩

end MainCharacterization

end Papers.arxiv_2609_02363
