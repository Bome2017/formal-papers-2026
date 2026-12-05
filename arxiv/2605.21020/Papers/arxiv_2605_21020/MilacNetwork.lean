module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziang Liu, Zheyu Wu, Bruno Clerckx,
   "Microwave Linear Analog Computer (MiLAC)-Aided MIMO Radar Sensing: Transmit Beamforming
   Design and DoA Estimation", arXiv:2605.21020 (v1), https://arxiv.org/abs/2605.21020v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import PaperLib.Analysis.Matrix.SymmetricUnitaryDilation

/-!
# MiLAC Microwave Network Model, Beamforming Feasible Sets, and Covariance Equivalence

This module formalizes the microwave linear analog computer (MiLAC) multiport network model,
the transmit- and receive-side MiLAC feasible sets under lossless and reciprocal physical
constraints, and the transmit covariance equivalence between MiLAC-aided and fully-digital
beamforming under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_21020.scatteringMatrix`: the scattering matrix
  $\mathbf{\Theta} = (\mathbf{I} + Z_0 \mathbf{Y})^{-1} (\mathbf{I} - Z_0 \mathbf{Y})$ associated
  with admittance matrix $\mathbf{Y}$ and characteristic impedance $Z_0$.
* `Papers.arxiv_2605_21020.IsLosslessScattering`,
  `Papers.arxiv_2605_21020.IsReciprocalScattering`,
  `Papers.arxiv_2605_21020.IsLosslessReciprocalScattering`: physical-compliance predicates
  $\mathbf{\Theta}^H \mathbf{\Theta} = \mathbf{I}$ and $\mathbf{\Theta} = \mathbf{\Theta}^\top$.
* `Papers.arxiv_2605_21020.isReciprocalScattering_scatteringMatrix`,
  `Papers.arxiv_2605_21020.isLosslessScattering_scatteringMatrix`: Cayley-transform derivations
  of scattering symmetry from $\mathbf{Y} = \mathbf{Y}^\top$ and scattering unitarity from
  $\mathbf{Y}^H + \mathbf{Y} = \mathbf{0}$.
* `Papers.arxiv_2605_21020.milacTransferMatrix`,
  `Papers.arxiv_2605_21020.milacScaledSubmatrix`: the input-output transfer matrix
  $\mathbf{F}_{\mathsf{MiLAC}} = \frac{1}{2} [\mathbf{\Theta}]_{M+1:M+N, 1:M}$ and scaled
  submatrix $\mathbf{F} = 2 \mathbf{F}_{\mathsf{MiLAC}}$.
* `Papers.arxiv_2605_21020.antiDiagScattering`: the block anti-diagonal scattering matrix
  $\begin{bmatrix} \mathbf{0} & \mathbf{F}^\top \\ \mathbf{F} & \mathbf{0} \end{bmatrix}$ realizing
  any unitary matrix $\mathbf{F}$ via a lossless reciprocal MiLAC.
* `Papers.arxiv_2605_21020.milacBeamformingSetScattering`,
  `Papers.arxiv_2605_21020.milacBeamformingSetContraction`,
  `Papers.arxiv_2605_21020.milacBeamformingSet`,
  `Papers.arxiv_2605_21020.digitalBeamformingSet`: the transmit-side MiLAC and digital
  beamforming feasible sets, together with the full set-equality theorems
  `milacBeamformingSetScattering_eq_contraction`,
  `milacBeamformingSetContraction_eq_milacBeamformingSet`,
  `milacBeamformingSetScattering_eq_milacBeamformingSet`, the canonical spectral- and
  Frobenius-norm bridges `mem_milacBeamformingSetContraction_iff_l2_opNorm`,
  `frobeniusNormSq_eq_frobenius_norm_sq`, `mem_digitalBeamformingSet_iff_frobenius_norm_sq`, and
  the inclusion `milacBeamformingSet_subset_digitalBeamformingSet`.
* `Papers.arxiv_2605_21020.rxMilacFeasibleSet`: the receiver-side MiLAC feasible set, its
  realization of scaled unitary transforms, and its exact matrix-inequality and spectral-norm
  characterizations `mem_rxMilacFeasibleSet_iff_posSemidef` and
  `mem_rxMilacFeasibleSet_iff_l2_opNorm`.
* `Papers.arxiv_2605_21020.milacCovarianceSetScattering`,
  `Papers.arxiv_2605_21020.milacCovarianceSet`,
  `Papers.arxiv_2605_21020.digitalCovarianceSet`,
  `Papers.arxiv_2605_21020.psdTraceBoundedSet`: the achievable transmit covariance sets and the
  equality theorems `milacCovarianceSet_eq_digitalCovarianceSet`,
  `digitalCovarianceSet_eq_psdTraceBoundedSet`, `milacCovarianceSet_eq_psdTraceBoundedSet`, and
  `milacCovarianceSetScattering_eq_psdTraceBoundedSet`.
* `Papers.arxiv_2605_21020.conjTranspose_mul_self_eq_powerDiag_of_frobeniusNormSq_eq`,
  `exists_mem_digitalBeamformingSet_not_mem_milacBeamformingSet_of_two_le_card`,
  `milacBeamformingSet_ssubset_digitalBeamformingSet_of_two_le_card`,
  `Papers.arxiv_2605_21020.exists_mem_digitalBeamformingSet_not_mem_milacBeamformingSet`,
  `Papers.arxiv_2605_21020.milacBeamformingSet_ssubset_digitalBeamformingSet`: column
  orthogonality of full-power MiLAC beamformers and strict inclusion of the MiLAC beamforming set
  in the digital beamforming set for all dimensions with $M \ge 2$ and $N \ge 1$.

## Source correspondence

* Section II-B (`\label{subsec:milac_model}`, equations (8)–(10)): `scatteringMatrix`,
  `IsLosslessScattering`, `IsReciprocalScattering`, `IsLosslessReciprocalScattering`,
  `isReciprocalScattering_scatteringMatrix`, `isLosslessScattering_scatteringMatrix`,
  `milacTransferMatrix`, `milacScaledSubmatrix`.
* Section II-C (`\label{subsec:milac_bf}`, equations (11)–(13)): `powerDiag`, `sqrtPowerDiag`,
  `milacBeamformingSetScattering`, `milacBeamformingSetContraction`, `milacBeamformingSet`,
  `milacBeamformingSetScattering_eq_contraction`,
  `milacBeamformingSetContraction_eq_milacBeamformingSet`,
  `milacBeamformingSetScattering_eq_milacBeamformingSet`,
  `mem_milacBeamformingSetContraction_iff_l2_opNorm`.
* Section II-D (`\label{eq:milac_2DDFT}`, equation (15)): `rxMilacFeasibleSet`,
  `half_smul_mem_rxMilacFeasibleSet`,
  `posSemidef_quarter_sub_conjTranspose_mul_self_of_mem_rxMilacFeasibleSet`,
  `mem_rxMilacFeasibleSet_iff_posSemidef`,
  `mem_rxMilacFeasibleSet_iff_l2_opNorm`,
  `frobeniusNormSq_le_card_div_four_of_mem_rxMilacFeasibleSet`.
* Section III-A (Footnote 1) and Section III-B (`\label{subsec:crb_equiv}`, Theorem 1
  `\label{prop:same_crb}`, equation (23) `\label{eq:same_cov_set}`, Remark 1
  `\label{rmk:crb_vs_sumrate}`): `frobeniusNormSq`, `frobeniusNormSq_eq_frobenius_norm_sq`,
  `digitalBeamformingSet`, `mem_digitalBeamformingSet_iff_frobenius_norm_sq`,
  `milacBeamformingSet_subset_digitalBeamformingSet`, `milacCovarianceSetScattering`,
  `milacCovarianceSet`, `digitalCovarianceSet`, `psdTraceBoundedSet`,
  `milacCovarianceSet_eq_digitalCovarianceSet`, `digitalCovarianceSet_eq_psdTraceBoundedSet`,
  `milacCovarianceSet_eq_psdTraceBoundedSet`,
  `milacCovarianceSetScattering_eq_psdTraceBoundedSet`,
  `conjTranspose_mul_self_eq_powerDiag_of_frobeniusNormSq_eq`,
  `exists_mem_digitalBeamformingSet_not_mem_milacBeamformingSet_of_two_le_card`,
  `milacBeamformingSet_ssubset_digitalBeamformingSet_of_two_le_card`,
  `exists_mem_digitalBeamformingSet_not_mem_milacBeamformingSet`,
  `milacBeamformingSet_ssubset_digitalBeamformingSet`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace Papers.arxiv_2605_21020

variable {κ ι μ : Type*}

/-! ### Section II-B: MiLAC Scattering Matrix and Physical-Compliance Constraints -/

/-- The scattering matrix $\mathbf{\Theta} = (\mathbf{I} + Z_0 \mathbf{Y})^{-1}
(\mathbf{I} - Z_0 \mathbf{Y})$ of a multiport microwave network with admittance matrix
$\mathbf{Y}$ and characteristic impedance $Z_0$. -/
noncomputable def scatteringMatrix [Fintype κ] [DecidableEq κ]
    (Z0 : ℝ) (Y : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  (1 + (Z0 : ℂ) • Y)⁻¹ * (1 - (Z0 : ℂ) • Y)

theorem scatteringMatrix_def [Fintype κ] [DecidableEq κ]
    (Z0 : ℝ) (Y : Matrix κ κ ℂ) :
    scatteringMatrix Z0 Y = (1 + (Z0 : ℂ) • Y)⁻¹ * (1 - (Z0 : ℂ) • Y) :=
  rfl

/-- Physical losslessness constraint $\mathbf{\Theta}^H \mathbf{\Theta} = \mathbf{I}$ on a
multiport scattering matrix $\mathbf{\Theta}$, requiring that the microwave network dissipates no
energy. -/
def IsLosslessScattering [Fintype κ] [DecidableEq κ] (Θ : Matrix κ κ ℂ) : Prop :=
  Θᴴ * Θ = 1

@[simp, grind =]
theorem isLosslessScattering_iff [Fintype κ] [DecidableEq κ] (Θ : Matrix κ κ ℂ) :
    IsLosslessScattering Θ ↔ Θᴴ * Θ = 1 :=
  Iff.rfl

/-- Over a finite port index type, left-unitarity $\mathbf{\Theta}^H \mathbf{\Theta} = \mathbf{I}$
is equivalent to right-unitarity $\mathbf{\Theta} \mathbf{\Theta}^H = \mathbf{I}$. -/
theorem isLosslessScattering_iff_mul_conjTranspose_eq_one [Fintype κ] [DecidableEq κ]
    {Θ : Matrix κ κ ℂ} :
    IsLosslessScattering Θ ↔ Θ * Θᴴ = 1 :=
  mul_eq_one_comm

theorem IsLosslessScattering.mul_conjTranspose_eq_one [Fintype κ] [DecidableEq κ]
    {Θ : Matrix κ κ ℂ} (hΘ : IsLosslessScattering Θ) : Θ * Θᴴ = 1 :=
  mul_eq_one_comm.mp hΘ

/-- Physical reciprocity constraint $\mathbf{\Theta} = \mathbf{\Theta}^\top$ on a multiport
scattering matrix $\mathbf{\Theta}$, requiring that the scattering response between any two ports
is symmetric. -/
def IsReciprocalScattering (Θ : Matrix κ κ ℂ) : Prop :=
  Θ = Θᵀ

@[simp, grind =]
theorem isReciprocalScattering_iff (Θ : Matrix κ κ ℂ) :
    IsReciprocalScattering Θ ↔ Θ = Θᵀ :=
  Iff.rfl

/-- Combined physical-compliance constraint requiring that a multiport scattering matrix
$\mathbf{\Theta}$ is both lossless ($\mathbf{\Theta}^H \mathbf{\Theta} = \mathbf{I}$) and
reciprocal ($\mathbf{\Theta} = \mathbf{\Theta}^\top$). -/
def IsLosslessReciprocalScattering [Fintype κ] [DecidableEq κ] (Θ : Matrix κ κ ℂ) : Prop :=
  IsLosslessScattering Θ ∧ IsReciprocalScattering Θ

@[simp, grind =]
theorem isLosslessReciprocalScattering_iff [Fintype κ] [DecidableEq κ] (Θ : Matrix κ κ ℂ) :
    IsLosslessReciprocalScattering Θ ↔ IsLosslessScattering Θ ∧ IsReciprocalScattering Θ :=
  Iff.rfl

/-- The factors $\mathbf{I} + Z_0 \mathbf{Y}$ and $\mathbf{I} - Z_0 \mathbf{Y}$ in the Cayley
transform of an admittance matrix commute. -/
theorem add_smul_mul_sub_smul_comm [Fintype κ] [DecidableEq κ]
    (Z0 : ℝ) (Y : Matrix κ κ ℂ) :
    (1 + (Z0 : ℂ) • Y) * (1 - (Z0 : ℂ) • Y) = (1 - (Z0 : ℂ) • Y) * (1 + (Z0 : ℂ) • Y) := by
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul,
    smul_mul_assoc, mul_smul_comm, smul_add, smul_sub]
  abel

/-- When $\mathbf{I} + Z_0 \mathbf{Y}$ is invertible, left- and right-multiplication in the Cayley
transform commute:
$(\mathbf{I} + Z_0 \mathbf{Y})^{-1} (\mathbf{I} - Z_0 \mathbf{Y}) =
(\mathbf{I} - Z_0 \mathbf{Y}) (\mathbf{I} + Z_0 \mathbf{Y})^{-1}$. -/
theorem scatteringMatrix_eq_sub_mul_inv [Fintype κ] [DecidableEq κ]
    (Z0 : ℝ) {Y : Matrix κ κ ℂ} (hU : IsUnit (1 + (Z0 : ℂ) • Y)) :
    scatteringMatrix Z0 Y = (1 - (Z0 : ℂ) • Y) * (1 + (Z0 : ℂ) • Y)⁻¹ := by
  have hdet : IsUnit (1 + (Z0 : ℂ) • Y).det := (isUnit_iff_isUnit_det _).mp hU
  set A := 1 + (Z0 : ℂ) • Y
  set B := 1 - (Z0 : ℂ) • Y
  calc A⁻¹ * B
    _ = A⁻¹ * B * (A * A⁻¹) := by rw [mul_nonsing_inv A hdet, mul_one]
    _ = A⁻¹ * (B * A) * A⁻¹ := by noncomm_ring
    _ = A⁻¹ * (A * B) * A⁻¹ := by rw [add_smul_mul_sub_smul_comm]
    _ = (A⁻¹ * A) * B * A⁻¹ := by noncomm_ring
    _ = B * A⁻¹ := by rw [nonsing_inv_mul A hdet, one_mul]

/-- A reciprocal admittance matrix $\mathbf{Y} = \mathbf{Y}^\top$ with invertible
$\mathbf{I} + Z_0 \mathbf{Y}$ yields a reciprocal (symmetric) scattering matrix
$\mathbf{\Theta} = \mathbf{\Theta}^\top$. -/
theorem isReciprocalScattering_scatteringMatrix [Fintype κ] [DecidableEq κ]
    (Z0 : ℝ) {Y : Matrix κ κ ℂ} (hU : IsUnit (1 + (Z0 : ℂ) • Y)) (hY : Y = Yᵀ) :
    IsReciprocalScattering (scatteringMatrix Z0 Y) := by
  rw [isReciprocalScattering_iff]
  have hA : (1 + (Z0 : ℂ) • Y)ᵀ = 1 + (Z0 : ℂ) • Y := by
    rw [transpose_add, transpose_one, transpose_smul, ← hY]
  have hB : (1 - (Z0 : ℂ) • Y)ᵀ = 1 - (Z0 : ℂ) • Y := by
    rw [transpose_sub, transpose_one, transpose_smul, ← hY]
  calc scatteringMatrix Z0 Y
    _ = (1 - (Z0 : ℂ) • Y) * (1 + (Z0 : ℂ) • Y)⁻¹ := scatteringMatrix_eq_sub_mul_inv Z0 hU
    _ = (1 - (Z0 : ℂ) • Y)ᵀ * ((1 + (Z0 : ℂ) • Y)ᵀ)⁻¹ := by rw [hA, hB]
    _ = (1 - (Z0 : ℂ) • Y)ᵀ * ((1 + (Z0 : ℂ) • Y)⁻¹)ᵀ := by rw [transpose_nonsing_inv]
    _ = (scatteringMatrix Z0 Y)ᵀ := by rw [scatteringMatrix, transpose_mul]

/-- A purely reactive admittance matrix $\mathbf{Y}^H + \mathbf{Y} = \mathbf{0}$ with invertible
$\mathbf{I} + Z_0 \mathbf{Y}$ yields a lossless (unitary) scattering matrix
$\mathbf{\Theta}^H \mathbf{\Theta} = \mathbf{I}$. -/
theorem isLosslessScattering_scatteringMatrix [Fintype κ] [DecidableEq κ]
    (Z0 : ℝ) {Y : Matrix κ κ ℂ} (hU : IsUnit (1 + (Z0 : ℂ) • Y)) (hY : Yᴴ + Y = 0) :
    IsLosslessScattering (scatteringMatrix Z0 Y) := by
  rw [isLosslessScattering_iff]
  have hdet : IsUnit (1 + (Z0 : ℂ) • Y).det := (isUnit_iff_isUnit_det _).mp hU
  have hY' : Yᴴ = -Y := eq_neg_of_add_eq_zero_left hY
  set A := 1 + (Z0 : ℂ) • Y
  set B := 1 - (Z0 : ℂ) • Y
  have hA_conj : Aᴴ = B := by
    simp [A, B, conjTranspose_add, conjTranspose_smul, hY', sub_eq_add_neg]
  have hB_conj : Bᴴ = A := by
    simp [A, B, conjTranspose_smul, hY', sub_eq_add_neg]
  have hAΘ : A * scatteringMatrix Z0 Y = B := by
    change A * (A⁻¹ * B) = B
    rw [← mul_assoc, mul_nonsing_inv A hdet, one_mul]
  have hΘB : (scatteringMatrix Z0 Y)ᴴ * B = A := by
    calc (scatteringMatrix Z0 Y)ᴴ * B
      _ = (scatteringMatrix Z0 Y)ᴴ * Aᴴ := by rw [hA_conj]
      _ = (A * scatteringMatrix Z0 Y)ᴴ := by rw [conjTranspose_mul]
      _ = Bᴴ := by rw [hAΘ]
      _ = A := hB_conj
  calc (scatteringMatrix Z0 Y)ᴴ * scatteringMatrix Z0 Y
    _ = (scatteringMatrix Z0 Y)ᴴ * (B * A⁻¹) := by
        rw [← scatteringMatrix_eq_sub_mul_inv Z0 hU]
    _ = ((scatteringMatrix Z0 Y)ᴴ * B) * A⁻¹ := by rw [mul_assoc]
    _ = A * A⁻¹ := by rw [hΘB]
    _ = 1 := mul_nonsing_inv A hdet

/-- A reciprocal and purely reactive admittance matrix ($\mathbf{Y} = \mathbf{Y}^\top$ and
$\mathbf{Y}^H + \mathbf{Y} = \mathbf{0}$) with invertible $\mathbf{I} + Z_0 \mathbf{Y}$ yields a
lossless and reciprocal scattering matrix. -/
theorem isLosslessReciprocalScattering_scatteringMatrix [Fintype κ] [DecidableEq κ]
    (Z0 : ℝ) {Y : Matrix κ κ ℂ} (hU : IsUnit (1 + (Z0 : ℂ) • Y))
    (hY_loss : Yᴴ + Y = 0) (hY_rec : Y = Yᵀ) :
    IsLosslessReciprocalScattering (scatteringMatrix Z0 Y) :=
  ⟨isLosslessScattering_scatteringMatrix Z0 hU hY_loss,
    isReciprocalScattering_scatteringMatrix Z0 hU hY_rec⟩

/-- The input-output transfer matrix
$\mathbf{F}_{\mathsf{MiLAC}} = \frac{1}{2} [\mathbf{\Theta}]_{M+1:M+N, 1:M}$ of an $(M+N)$-port
MiLAC with input ports indexed by `μ` and output ports indexed by `ι`. -/
noncomputable def milacTransferMatrix (Θ : Matrix (μ ⊕ ι) (μ ⊕ ι) ℂ) : Matrix ι μ ℂ :=
  (1 / 2 : ℂ) • Θ.toBlocks₂₁

theorem milacTransferMatrix_def (Θ : Matrix (μ ⊕ ι) (μ ⊕ ι) ℂ) :
    milacTransferMatrix Θ = (1 / 2 : ℂ) • Θ.toBlocks₂₁ :=
  rfl

@[simp, grind =]
theorem milacTransferMatrix_apply (Θ : Matrix (μ ⊕ ι) (μ ⊕ ι) ℂ) (i : ι) (m : μ) :
    milacTransferMatrix Θ i m = (1 / 2 : ℂ) * Θ (Sum.inr i) (Sum.inl m) :=
  rfl

/-- The normalized submatrix $\mathbf{F} = [\mathbf{\Theta}]_{M+1:M+N, 1:M} =
2 \mathbf{F}_{\mathsf{MiLAC}}$ extracted from the bottom-left block of the scattering matrix
$\mathbf{\Theta}$. -/
def milacScaledSubmatrix (Θ : Matrix (μ ⊕ ι) (μ ⊕ ι) ℂ) : Matrix ι μ ℂ :=
  Θ.toBlocks₂₁

theorem milacScaledSubmatrix_def (Θ : Matrix (μ ⊕ ι) (μ ⊕ ι) ℂ) :
    milacScaledSubmatrix Θ = Θ.toBlocks₂₁ :=
  rfl

@[simp, grind =]
theorem milacScaledSubmatrix_apply (Θ : Matrix (μ ⊕ ι) (μ ⊕ ι) ℂ) (i : ι) (m : μ) :
    milacScaledSubmatrix Θ i m = Θ (Sum.inr i) (Sum.inl m) :=
  rfl

/-- The scaled submatrix satisfies $\mathbf{F} = 2 \mathbf{F}_{\mathsf{MiLAC}}$. -/
theorem milacScaledSubmatrix_eq_two_smul_milacTransferMatrix
    (Θ : Matrix (μ ⊕ ι) (μ ⊕ ι) ℂ) :
    milacScaledSubmatrix Θ = (2 : ℂ) • milacTransferMatrix Θ := by
  rw [milacScaledSubmatrix, milacTransferMatrix, smul_smul]
  norm_num

/-- The symmetric block anti-diagonal scattering matrix
$\mathbf{\Theta} = \begin{bmatrix} \mathbf{0} & \mathbf{F}^\top \\
\mathbf{F} & \mathbf{0} \end{bmatrix}$ associated with a square matrix $\mathbf{F}$. -/
def antiDiagScattering (F : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  Matrix.fromBlocks 0 Fᵀ F 0

theorem antiDiagScattering_def (F : Matrix ι ι ℂ) :
    antiDiagScattering F = Matrix.fromBlocks 0 Fᵀ F 0 :=
  rfl

@[simp, grind =]
theorem toBlocks₁₁_antiDiagScattering (F : Matrix ι ι ℂ) :
    (antiDiagScattering F).toBlocks₁₁ = 0 :=
  rfl

@[simp, grind =]
theorem toBlocks₁₂_antiDiagScattering (F : Matrix ι ι ℂ) :
    (antiDiagScattering F).toBlocks₁₂ = Fᵀ :=
  rfl

@[simp, grind =]
theorem toBlocks₂₁_antiDiagScattering (F : Matrix ι ι ℂ) :
    (antiDiagScattering F).toBlocks₂₁ = F :=
  rfl

@[simp, grind =]
theorem toBlocks₂₂_antiDiagScattering (F : Matrix ι ι ℂ) :
    (antiDiagScattering F).toBlocks₂₂ = 0 :=
  rfl

@[simp, grind =]
theorem milacTransferMatrix_antiDiagScattering (F : Matrix ι ι ℂ) :
    milacTransferMatrix (antiDiagScattering F) = (1 / 2 : ℂ) • F :=
  rfl

/-- The block anti-diagonal scattering matrix
$\begin{bmatrix} \mathbf{0} & \mathbf{F}^\top \\ \mathbf{F} & \mathbf{0} \end{bmatrix}$ is
unconditionally reciprocal (symmetric) for every matrix $\mathbf{F}$. -/
theorem isReciprocalScattering_antiDiagScattering (F : Matrix ι ι ℂ) :
    IsReciprocalScattering (antiDiagScattering F) := by
  simp [IsReciprocalScattering, antiDiagScattering, fromBlocks_transpose]

/-- If $\mathbf{F}$ is unitary ($\mathbf{F}^H \mathbf{F} = \mathbf{I}$), then the block
anti-diagonal scattering matrix
$\begin{bmatrix} \mathbf{0} & \mathbf{F}^\top \\ \mathbf{F} & \mathbf{0} \end{bmatrix}$ is
lossless (unitary). -/
theorem isLosslessScattering_antiDiagScattering [Fintype ι] [DecidableEq ι]
    {F : Matrix ι ι ℂ} (hF : Fᴴ * F = 1) :
    IsLosslessScattering (antiDiagScattering F) := by
  rw [isLosslessScattering_iff, antiDiagScattering, fromBlocks_conjTranspose,
    fromBlocks_multiply]
  have hFF : F * Fᴴ = 1 := mul_eq_one_comm.mp hF
  have hFT : (Fᵀ)ᴴ * Fᵀ = 1 := by
    change (Fᴴ)ᵀ * Fᵀ = 1
    rw [← transpose_mul, hFF, transpose_one]
  simp [hF, hFT]

/-- If $\mathbf{F}$ is unitary ($\mathbf{F}^H \mathbf{F} = \mathbf{I}$), then the block
anti-diagonal scattering matrix
$\begin{bmatrix} \mathbf{0} & \mathbf{F}^\top \\ \mathbf{F} & \mathbf{0} \end{bmatrix}$ is both
lossless and reciprocal. -/
theorem isLosslessReciprocalScattering_antiDiagScattering [Fintype ι] [DecidableEq ι]
    {F : Matrix ι ι ℂ} (hF : Fᴴ * F = 1) :
    IsLosslessReciprocalScattering (antiDiagScattering F) :=
  ⟨isLosslessScattering_antiDiagScattering hF, isReciprocalScattering_antiDiagScattering F⟩

/-- For any lossless scattering matrix $\mathbf{\Theta}$ on ports $\mu \oplus \iota$, the top-left
and bottom-left blocks satisfy
$\mathbf{\Theta}_{21}^H \mathbf{\Theta}_{21} +
\mathbf{\Theta}_{11}^H \mathbf{\Theta}_{11} = \mathbf{I}$. -/
theorem toBlocks₂₁_conjTranspose_mul_self_add_toBlocks₁₁
    [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
    {Θ : Matrix (μ ⊕ ι) (μ ⊕ ι) ℂ} (hΘ : IsLosslessScattering Θ) :
    Θ.toBlocks₂₁ᴴ * Θ.toBlocks₂₁ + Θ.toBlocks₁₁ᴴ * Θ.toBlocks₁₁ = 1 := by
  have h1 : (Θᴴ * Θ).toBlocks₁₁ = (1 : Matrix (μ ⊕ ι) (μ ⊕ ι) ℂ).toBlocks₁₁ := by
    rw [hΘ]
  have h2 : (Θᴴ * Θ).toBlocks₁₁ =
      Θ.toBlocks₁₁ᴴ * Θ.toBlocks₁₁ + Θ.toBlocks₂₁ᴴ * Θ.toBlocks₂₁ := by
    conv_lhs => rw [← fromBlocks_toBlocks Θ]
    rw [fromBlocks_conjTranspose, fromBlocks_multiply, toBlocks_fromBlocks₁₁]
  have h3 : (1 : Matrix (μ ⊕ ι) (μ ⊕ ι) ℂ).toBlocks₁₁ = 1 := by
    rw [← fromBlocks_one, toBlocks_fromBlocks₁₁]
  rw [add_comm]
  exact h2.symm.trans (h1.trans h3)

/-- Subblock contraction property: for any lossless scattering matrix $\mathbf{\Theta}$, the
bottom-left block $\mathbf{F} = \mathbf{\Theta}_{21}$ satisfies
$\mathbf{I} - \mathbf{F}^H \mathbf{F} = \mathbf{\Theta}_{11}^H \mathbf{\Theta}_{11} \succeq
\mathbf{0}$. -/
theorem posSemidef_one_sub_toBlocks₂₁_conjTranspose_mul_self
    [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
    {Θ : Matrix (μ ⊕ ι) (μ ⊕ ι) ℂ} (hΘ : IsLosslessScattering Θ) :
    (1 - Θ.toBlocks₂₁ᴴ * Θ.toBlocks₂₁).PosSemidef := by
  have hsub : 1 - Θ.toBlocks₂₁ᴴ * Θ.toBlocks₂₁ = Θ.toBlocks₁₁ᴴ * Θ.toBlocks₁₁ :=
    sub_eq_of_eq_add' (toBlocks₂₁_conjTranspose_mul_self_add_toBlocks₁₁ hΘ).symm
  rw [hsub]
  exact posSemidef_conjTranspose_mul_self Θ.toBlocks₁₁

/-! ### Section II-C: Transmit-Side MiLAC Beamforming Feasible Sets -/

/-- The diagonal power allocation matrix $\mathrm{diag}(\mathbf{p}) \in \mathbb{C}^{M \times M}$
for a real power vector $\mathbf{p}$. -/
def powerDiag [DecidableEq μ] (p : μ → ℝ) : Matrix μ μ ℂ :=
  Matrix.diagonal fun m ↦ (p m : ℂ)

theorem powerDiag_def [DecidableEq μ] (p : μ → ℝ) :
    powerDiag p = Matrix.diagonal fun m ↦ (p m : ℂ) :=
  rfl

@[simp, grind =]
theorem powerDiag_apply_same [DecidableEq μ] (p : μ → ℝ) (m : μ) :
    powerDiag p m m = (p m : ℂ) :=
  diagonal_apply_eq _ m

/-- The square-root diagonal power allocation matrix
$\mathrm{diag}(\mathbf{p})^{1/2} \in \mathbb{C}^{M \times M}$. -/
noncomputable def sqrtPowerDiag [DecidableEq μ] (p : μ → ℝ) : Matrix μ μ ℂ :=
  Matrix.diagonal fun m ↦ (Real.sqrt (p m) : ℂ)

theorem sqrtPowerDiag_def [DecidableEq μ] (p : μ → ℝ) :
    sqrtPowerDiag p = Matrix.diagonal fun m ↦ (Real.sqrt (p m) : ℂ) :=
  rfl

@[simp, grind =]
theorem sqrtPowerDiag_apply_same [DecidableEq μ] (p : μ → ℝ) (m : μ) :
    sqrtPowerDiag p m m = (Real.sqrt (p m) : ℂ) :=
  diagonal_apply_eq _ m

@[simp]
theorem conjTranspose_powerDiag [DecidableEq μ] (p : μ → ℝ) :
    (powerDiag p)ᴴ = powerDiag p := by
  ext m₁ m₂
  by_cases h : m₁ = m₂
  · subst h
    simp [powerDiag]
  · simp [powerDiag, diagonal_apply_ne, h, Ne.symm h]

theorem isHermitian_powerDiag [DecidableEq μ] (p : μ → ℝ) :
    (powerDiag p).IsHermitian :=
  conjTranspose_powerDiag p

@[simp]
theorem conjTranspose_sqrtPowerDiag [DecidableEq μ] (p : μ → ℝ) :
    (sqrtPowerDiag p)ᴴ = sqrtPowerDiag p := by
  ext m₁ m₂
  by_cases h : m₁ = m₂
  · subst h
    simp [sqrtPowerDiag]
  · simp [sqrtPowerDiag, diagonal_apply_ne, h, Ne.symm h]

theorem isHermitian_sqrtPowerDiag [DecidableEq μ] (p : μ → ℝ) :
    (sqrtPowerDiag p).IsHermitian :=
  conjTranspose_sqrtPowerDiag p

/-- When $p_m \ge 0$ for all $m$, $\mathrm{diag}(\mathbf{p})^{1/2}
\mathrm{diag}(\mathbf{p})^{1/2} = \mathrm{diag}(\mathbf{p})$. -/
theorem sqrtPowerDiag_mul_self [Fintype μ] [DecidableEq μ]
    {p : μ → ℝ} (hp : ∀ m, 0 ≤ p m) :
    sqrtPowerDiag p * sqrtPowerDiag p = powerDiag p := by
  rw [sqrtPowerDiag, powerDiag, diagonal_mul_diagonal]
  congr 1
  ext m
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp m)]

/-- When $p_m \ge 0$ for all $m$, $\mathrm{diag}(\mathbf{p}) \succeq \mathbf{0}$. -/
theorem posSemidef_powerDiag [DecidableEq μ] {p : μ → ℝ} (hp : ∀ m, 0 ≤ p m) :
    (powerDiag p).PosSemidef :=
  PosSemidef.diagonal fun m ↦ by simp [hp m]

@[simp]
theorem trace_powerDiag [Fintype μ] [DecidableEq μ] (p : μ → ℝ) :
    (powerDiag p).trace = ∑ m, (p m : ℂ) := by
  simp [powerDiag, trace_diagonal]

theorem re_trace_powerDiag [Fintype μ] [DecidableEq μ] (p : μ → ℝ) :
    Complex.re (powerDiag p).trace = ∑ m, p m := by
  simp [trace_powerDiag]

/-- The transmit-side MiLAC beamforming set parameterized directly by a lossless and reciprocal
scattering matrix $\mathbf{\Theta}$ and nonnegative power allocation vector $\mathbf{p}$:
$\mathcal{W}_{\mathsf{MiLAC}}^{(0)}(P_T) = \{\mathbf{W} = \mathbf{F}
\mathrm{diag}(\mathbf{p})^{1/2} \mid \mathbf{F} = [\mathbf{\Theta}]_{M+1:M+N, 1:M},\
\mathbf{\Theta} = \mathbf{\Theta}^\top,\ \mathbf{\Theta}^H \mathbf{\Theta} = \mathbf{I},\
\mathbf{p} \ge \mathbf{0},\ \mathbf{1}^\top \mathbf{p} \le P_T\}$. -/
def milacBeamformingSetScattering [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
    (PT : ℝ) : Set (Matrix ι μ ℂ) :=
  {W | ∃ (Θ : Matrix (μ ⊕ ι) (μ ⊕ ι) ℂ) (p : μ → ℝ),
    (∀ m, 0 ≤ p m) ∧ W = Θ.toBlocks₂₁ * sqrtPowerDiag p ∧
    IsReciprocalScattering Θ ∧ IsLosslessScattering Θ ∧ ∑ m, p m ≤ PT}

@[simp, grind =]
theorem mem_milacBeamformingSetScattering_iff
    [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
    (PT : ℝ) (W : Matrix ι μ ℂ) :
    W ∈ milacBeamformingSetScattering PT ↔
      ∃ (Θ : Matrix (μ ⊕ ι) (μ ⊕ ι) ℂ) (p : μ → ℝ),
        (∀ m, 0 ≤ p m) ∧ W = Θ.toBlocks₂₁ * sqrtPowerDiag p ∧
        IsReciprocalScattering Θ ∧ IsLosslessScattering Θ ∧ ∑ m, p m ≤ PT :=
  Iff.rfl

/-- The transmit-side MiLAC beamforming set characterized by the contraction (spectral-norm)
condition $\|\mathbf{F}\|_2 \le 1$, expressed as $\mathbf{I} - \mathbf{F}^H \mathbf{F} \succeq
\mathbf{0}$:
$\mathcal{W}_{\mathsf{MiLAC}}^{(\mathrm{contr})}(P_T) = \{\mathbf{W} = \mathbf{F}
\mathrm{diag}(\mathbf{p})^{1/2} \mid \mathbf{I} - \mathbf{F}^H \mathbf{F} \succeq \mathbf{0},\
\mathbf{p} \ge \mathbf{0},\ \mathbf{1}^\top \mathbf{p} \le P_T\}$. -/
def milacBeamformingSetContraction [Fintype ι] [Fintype μ] [DecidableEq μ]
    (PT : ℝ) : Set (Matrix ι μ ℂ) :=
  {W | ∃ (F : Matrix ι μ ℂ) (p : μ → ℝ),
    (∀ m, 0 ≤ p m) ∧ W = F * sqrtPowerDiag p ∧
    (1 - Fᴴ * F).PosSemidef ∧ ∑ m, p m ≤ PT}

@[simp, grind =]
theorem mem_milacBeamformingSetContraction_iff [Fintype ι] [Fintype μ] [DecidableEq μ]
    (PT : ℝ) (W : Matrix ι μ ℂ) :
    W ∈ milacBeamformingSetContraction PT ↔
      ∃ (F : Matrix ι μ ℂ) (p : μ → ℝ),
        (∀ m, 0 ≤ p m) ∧ W = F * sqrtPowerDiag p ∧
        (1 - Fᴴ * F).PosSemidef ∧ ∑ m, p m ≤ PT :=
  Iff.rfl

open scoped Matrix.Norms.L2Operator in
/-- Spectral-norm characterization of the contraction-form MiLAC beamforming set:
$\mathbf{W} \in \mathcal{W}_{\mathsf{MiLAC}}^{(\mathrm{contr})}(P_T)$ if and only if
$\mathbf{W} = \mathbf{F} \mathrm{diag}(\mathbf{p})^{1/2}$ with $\|\mathbf{F}\|_2 \le 1$,
$\mathbf{p} \ge \mathbf{0}$, and $\mathbf{1}^\top \mathbf{p} \le P_T$. -/
theorem mem_milacBeamformingSetContraction_iff_l2_opNorm
    [Fintype ι] [Fintype μ] [DecidableEq μ] (PT : ℝ) (W : Matrix ι μ ℂ) :
    W ∈ milacBeamformingSetContraction PT ↔
      ∃ (F : Matrix ι μ ℂ) (p : μ → ℝ),
        (∀ m, 0 ≤ p m) ∧ W = F * sqrtPowerDiag p ∧ ‖F‖ ≤ 1 ∧ ∑ m, p m ≤ PT := by
  simp only [mem_milacBeamformingSetContraction_iff,
    Matrix.posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one]

/-- The transmit-side MiLAC beamforming set characterized by the Gram matrix inequality
$\mathbf{W}^H \mathbf{W} \preceq \mathrm{diag}(\mathbf{p})$:
$\mathcal{W}_{\mathsf{MiLAC}}(P_T) = \{\mathbf{W} \mid \exists \mathbf{p} \ge \mathbf{0},\
\mathrm{diag}(\mathbf{p}) - \mathbf{W}^H \mathbf{W} \succeq \mathbf{0},\
\mathbf{1}^\top \mathbf{p} \le P_T\}$. -/
def milacBeamformingSet [Fintype ι] [Fintype μ] [DecidableEq μ]
    (PT : ℝ) : Set (Matrix ι μ ℂ) :=
  {W | ∃ p : μ → ℝ,
    (∀ m, 0 ≤ p m) ∧ (powerDiag p - Wᴴ * W).PosSemidef ∧ ∑ m, p m ≤ PT}

@[simp, grind =]
theorem mem_milacBeamformingSet_iff [Fintype ι] [Fintype μ] [DecidableEq μ]
    (PT : ℝ) (W : Matrix ι μ ℂ) :
    W ∈ milacBeamformingSet PT ↔
      ∃ p : μ → ℝ,
        (∀ m, 0 ≤ p m) ∧ (powerDiag p - Wᴴ * W).PosSemidef ∧ ∑ m, p m ≤ PT :=
  Iff.rfl

/-- Exact equivalence between the scattering-matrix formulation
$\mathcal{W}_{\mathsf{MiLAC}}^{(0)}(P_T)$ and the contraction formulation
$\mathcal{W}_{\mathsf{MiLAC}}^{(\mathrm{contr})}(P_T)$ via symmetric unitary dilation of
rectangular contractions. -/
theorem milacBeamformingSetScattering_eq_contraction
    [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ] (PT : ℝ) :
    milacBeamformingSetScattering (ι := ι) (μ := μ) PT =
      milacBeamformingSetContraction PT := by
  ext W
  constructor
  · rintro ⟨Θ, p, hp, hW, _, hLoss, hsum⟩
    exact ⟨Θ.toBlocks₂₁, p, hp, hW,
      posSemidef_one_sub_toBlocks₂₁_conjTranspose_mul_self hLoss, hsum⟩
  · rintro ⟨F, p, hp, hW, hF, hsum⟩
    rcases (Matrix.posSemidef_one_sub_conjTranspose_mul_self_iff_exists_isSymm_unitary F).mp hF
      with ⟨Θ, hsym, hunit, h21⟩
    exact ⟨Θ, p, hp, by rwa [h21], hsym, hunit, hsum⟩

/-- Every beamforming matrix realized by a lossless reciprocal scattering matrix satisfies the
contraction constraint $\mathbf{I} - \mathbf{F}^H \mathbf{F} \succeq \mathbf{0}$. -/
theorem milacBeamformingSetScattering_subset_contraction
    [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ] (PT : ℝ) :
    milacBeamformingSetScattering (ι := ι) (μ := μ) PT ⊆
      milacBeamformingSetContraction PT :=
  (milacBeamformingSetScattering_eq_contraction PT).subset

/-- Pseudo-inverse square-root diagonal matrix with entries $p_m^{-1/2}$ (equal to $0$ when
$p_m = 0$). -/
private noncomputable def invSqrtPowerDiag [DecidableEq μ] (p : μ → ℝ) : Matrix μ μ ℂ :=
  Matrix.diagonal fun m ↦ (((Real.sqrt (p m))⁻¹ : ℝ) : ℂ)

private theorem conjTranspose_invSqrtPowerDiag [DecidableEq μ] (p : μ → ℝ) :
    (invSqrtPowerDiag p)ᴴ = invSqrtPowerDiag p := by
  ext m₁ m₂
  by_cases h : m₁ = m₂
  · subst h
    simp [invSqrtPowerDiag]
  · simp [invSqrtPowerDiag, diagonal_apply_ne, h, Ne.symm h]

/-- If $\mathrm{diag}(\mathbf{p}) - \mathbf{W}^H \mathbf{W} \succeq \mathbf{0}$ and $p_m = 0$,
then the $m$-th column of $\mathbf{W}$ vanishes identically. -/
theorem col_eq_zero_of_posSemidef_powerDiag_sub [Fintype ι] [DecidableEq μ]
    {W : Matrix ι μ ℂ} {p : μ → ℝ}
    (hPSD : (powerDiag p - Wᴴ * W).PosSemidef) {m : μ} (hpm : p m = 0) :
    ∀ i : ι, W i m = 0 := by
  have hdiag : 0 ≤ (powerDiag p - Wᴴ * W) m m := hPSD.diag_nonneg
  have hre : 0 ≤ Complex.re ((powerDiag p - Wᴴ * W) m m) := (Complex.nonneg_iff.mp hdiag).1
  have hval : Complex.re ((powerDiag p - Wᴴ * W) m m) = -∑ i : ι, ‖W i m‖ ^ 2 := by
    rw [Matrix.sub_apply, powerDiag_apply_same, hpm, Complex.ofReal_zero, zero_sub,
      Matrix.mul_apply, Complex.neg_re, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.conjTranspose_apply, RCLike.star_def, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hsum_le : ∑ i : ι, ‖W i m‖ ^ 2 ≤ 0 := by linarith
  have hsum_eq : ∑ i : ι, ‖W i m‖ ^ 2 = 0 :=
    le_antisymm hsum_le (Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖W i m‖)
  intro i
  have hi : ‖W i m‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg ‖W j m‖).mp hsum_eq i
      (Finset.mem_univ i)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)

/-- Equivalence between the contraction formulation
$\{\mathbf{W} = \mathbf{F} \mathrm{diag}(\mathbf{p})^{1/2} \mid \mathbf{I} - \mathbf{F}^H
\mathbf{F} \succeq \mathbf{0}\}$ and the Gram-LMI formulation
$\{\mathbf{W} \mid \mathrm{diag}(\mathbf{p}) - \mathbf{W}^H \mathbf{W} \succeq \mathbf{0}\}$ of
the transmit-side MiLAC beamforming set. -/
theorem milacBeamformingSetContraction_eq_milacBeamformingSet
    [Fintype ι] [Fintype μ] [DecidableEq μ] (PT : ℝ) :
    milacBeamformingSetContraction (ι := ι) (μ := μ) PT = milacBeamformingSet PT := by
  ext W
  constructor
  · rintro ⟨F, p, hp, rfl, hF, hsum⟩
    refine ⟨p, hp, ?_, hsum⟩
    have hEq : (sqrtPowerDiag p)ᴴ * (1 - Fᴴ * F) * sqrtPowerDiag p =
        powerDiag p - (F * sqrtPowerDiag p)ᴴ * (F * sqrtPowerDiag p) := by
      simp only [mul_sub, sub_mul, mul_one, conjTranspose_mul, conjTranspose_sqrtPowerDiag,
        ← sqrtPowerDiag_mul_self hp, Matrix.mul_assoc]
    rw [← hEq]
    exact hF.conjTranspose_mul_mul_same (sqrtPowerDiag p)
  · rintro ⟨p, hp, hPSD, hsum⟩
    let D := invSqrtPowerDiag p
    let F := W * D
    refine ⟨F, p, hp, ?_, ?_, hsum⟩
    · ext i m
      have hmul : (F * sqrtPowerDiag p) i m =
          W i m * ((((Real.sqrt (p m))⁻¹ * Real.sqrt (p m) : ℝ) : ℂ)) := by
        simp [F, D, invSqrtPowerDiag, sqrtPowerDiag, mul_assoc]
      rw [hmul]
      by_cases hpm : p m = 0
      · rw [col_eq_zero_of_posSemidef_powerDiag_sub hPSD hpm i, zero_mul]
      · have hsqrt : Real.sqrt (p m) ≠ 0 :=
          Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (hp m) (Ne.symm hpm))
        rw [inv_mul_cancel₀ hsqrt, Complex.ofReal_one, mul_one]
    · have hFF : Fᴴ * F = Dᴴ * (Wᴴ * W) * D := by
        simp only [F, conjTranspose_mul, Matrix.mul_assoc]
      have hdecomp : 1 - Fᴴ * F =
          (1 - Dᴴ * powerDiag p * D) + Dᴴ * (powerDiag p - Wᴴ * W) * D := by
        rw [hFF, mul_sub, sub_mul]
        abel
      rw [hdecomp]
      refine PosSemidef.add ?_ (hPSD.conjTranspose_mul_mul_same D)
      have hdiag_eq : 1 - Dᴴ * powerDiag p * D =
          Matrix.diagonal
            (fun m ↦ ((1 - (Real.sqrt (p m))⁻¹ * p m * (Real.sqrt (p m))⁻¹ : ℝ) : ℂ)) := by
        rw [conjTranspose_invSqrtPowerDiag]
        ext m₁ m₂
        by_cases h : m₁ = m₂
        · subst h
          simp [D, invSqrtPowerDiag, powerDiag, diagonal_mul_diagonal]
        · simp [D, invSqrtPowerDiag, powerDiag, diagonal_mul_diagonal, diagonal_apply_ne, h]
      rw [hdiag_eq]
      refine PosSemidef.diagonal fun m ↦ ?_
      simp only [Pi.zero_apply, Complex.zero_le_real]
      by_cases hpm : p m = 0
      · simp [hpm]
      · have hsqrt : Real.sqrt (p m) ≠ 0 :=
          Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (hp m) (Ne.symm hpm))
        have hprod : (Real.sqrt (p m))⁻¹ * p m * (Real.sqrt (p m))⁻¹ = 1 := by
          calc (Real.sqrt (p m))⁻¹ * p m * (Real.sqrt (p m))⁻¹
            _ = (Real.sqrt (p m))⁻¹ * (Real.sqrt (p m) * Real.sqrt (p m)) *
                (Real.sqrt (p m))⁻¹ := by rw [Real.mul_self_sqrt (hp m)]
            _ = ((Real.sqrt (p m))⁻¹ * Real.sqrt (p m)) *
                (Real.sqrt (p m) * (Real.sqrt (p m))⁻¹) := by ring
            _ = 1 := by rw [inv_mul_cancel₀ hsqrt, mul_inv_cancel₀ hsqrt, mul_one]
        linarith

/-- Exact equivalence between the scattering-matrix formulation
$\mathcal{W}_{\mathsf{MiLAC}}^{(0)}(P_T)$ and the Gram-LMI formulation
$\mathcal{W}_{\mathsf{MiLAC}}(P_T)$ of the transmit-side MiLAC beamforming set. -/
theorem milacBeamformingSetScattering_eq_milacBeamformingSet
    [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ] (PT : ℝ) :
    milacBeamformingSetScattering (ι := ι) (μ := μ) PT = milacBeamformingSet PT :=
  (milacBeamformingSetScattering_eq_contraction PT).trans
    (milacBeamformingSetContraction_eq_milacBeamformingSet PT)

/-- Every beamforming matrix in `milacBeamformingSetScattering PT` belongs to
`milacBeamformingSet PT`. -/
theorem milacBeamformingSetScattering_subset_milacBeamformingSet
    [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ] (PT : ℝ) :
    milacBeamformingSetScattering (ι := ι) (μ := μ) PT ⊆ milacBeamformingSet PT :=
  (milacBeamformingSetScattering_eq_milacBeamformingSet PT).subset

/-- The squared Frobenius norm $\|\mathbf{W}\|_F^2 = \mathfrak{R}\{\mathrm{tr}(\mathbf{W}
\mathbf{W}^H)\}$ of a complex matrix $\mathbf{W}$. -/
def frobeniusNormSq [Fintype ι] [Fintype μ] (W : Matrix ι μ ℂ) : ℝ :=
  Complex.re (W * Wᴴ).trace

theorem frobeniusNormSq_def [Fintype ι] [Fintype μ] (W : Matrix ι μ ℂ) :
    frobeniusNormSq W = Complex.re (W * Wᴴ).trace :=
  rfl

/-- The squared Frobenius norm satisfies
$\|\mathbf{W}\|_F^2 = \mathfrak{R}\{\mathrm{tr}(\mathbf{W}^H \mathbf{W})\}$. -/
theorem frobeniusNormSq_eq_re_trace_conjTranspose_mul [Fintype ι] [Fintype μ]
    (W : Matrix ι μ ℂ) :
    frobeniusNormSq W = Complex.re (Wᴴ * W).trace := by
  rw [frobeniusNormSq, trace_mul_comm]

/-- Entrywise expansion of the squared Frobenius norm:
$\|\mathbf{W}\|_F^2 = \sum_{i, m} |W_{i, m}|^2$. -/
theorem frobeniusNormSq_eq_sum_norm_sq [Fintype ι] [Fintype μ] (W : Matrix ι μ ℂ) :
    frobeniusNormSq W = ∑ i : ι, ∑ m : μ, ‖W i m‖ ^ 2 := by
  rw [frobeniusNormSq, trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Matrix.conjTranspose_apply, RCLike.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- The squared Frobenius norm of any matrix is nonnegative. -/
theorem frobeniusNormSq_nonneg [Fintype ι] [Fintype μ] (W : Matrix ι μ ℂ) :
    0 ≤ frobeniusNormSq W := by
  rw [frobeniusNormSq_eq_sum_norm_sq]
  positivity

open scoped Matrix.Norms.Frobenius in
/-- `frobeniusNormSq W` agrees with `‖W‖ ^ 2` under the canonical `Matrix.Norms.Frobenius` norm
instance. -/
theorem frobeniusNormSq_eq_frobenius_norm_sq [Fintype ι] [Fintype μ] (W : Matrix ι μ ℂ) :
    frobeniusNormSq W = ‖W‖ ^ 2 := by
  rw [frobeniusNormSq_eq_re_trace_conjTranspose_mul,
    Matrix.frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self, RCLike.re_to_complex]

/-- The fully-digital transmit beamforming feasible set
$\mathcal{W}_{\mathsf{Digital}}(P_T) = \{\mathbf{W} \mid \|\mathbf{W}\|_F^2 \le P_T\}$. -/
def digitalBeamformingSet [Fintype ι] [Fintype μ] (PT : ℝ) : Set (Matrix ι μ ℂ) :=
  {W | frobeniusNormSq W ≤ PT}

@[simp, grind =]
theorem mem_digitalBeamformingSet_iff [Fintype ι] [Fintype μ]
    (PT : ℝ) (W : Matrix ι μ ℂ) :
    W ∈ digitalBeamformingSet PT ↔ frobeniusNormSq W ≤ PT :=
  Iff.rfl

open scoped Matrix.Norms.Frobenius in
/-- Characterization of the fully-digital transmit beamforming feasible set using the canonical
`Matrix.Norms.Frobenius` norm: $\mathbf{W} \in \mathcal{W}_{\mathsf{Digital}}(P_T) \iff
\|\mathbf{W}\|_F^2 \le P_T$. -/
theorem mem_digitalBeamformingSet_iff_frobenius_norm_sq [Fintype ι] [Fintype μ]
    (PT : ℝ) (W : Matrix ι μ ℂ) :
    W ∈ digitalBeamformingSet PT ↔ ‖W‖ ^ 2 ≤ PT := by
  rw [mem_digitalBeamformingSet_iff, frobeniusNormSq_eq_frobenius_norm_sq]

/-- Every MiLAC-achievable transmit beamforming matrix satisfies the total transmit power budget
and therefore belongs to the fully-digital beamforming set:
$\mathcal{W}_{\mathsf{MiLAC}}(P_T) \subseteq \mathcal{W}_{\mathsf{Digital}}(P_T)$. -/
theorem milacBeamformingSet_subset_digitalBeamformingSet
    [Fintype ι] [Fintype μ] [DecidableEq μ] (PT : ℝ) :
    milacBeamformingSet (ι := ι) (μ := μ) PT ⊆ digitalBeamformingSet PT := by
  rintro W ⟨p, _, hPSD, hsum⟩
  rw [mem_digitalBeamformingSet_iff, frobeniusNormSq_eq_re_trace_conjTranspose_mul]
  have htr : 0 ≤ (powerDiag p - Wᴴ * W).trace := hPSD.trace_nonneg
  have hre : 0 ≤ Complex.re (powerDiag p - Wᴴ * W).trace := (Complex.nonneg_iff.mp htr).1
  rw [trace_sub, Complex.sub_re, re_trace_powerDiag] at hre
  linarith

/-! ### Section II-D: Receiver-Side MiLAC Feasible Set -/

/-- The feasible set of receiver-side $N \times N$ MiLAC transfer matrices under lossless and
reciprocal scattering constraints:
$\mathcal{V}_{\mathsf{MiLAC}} = \{\mathbf{V}_{\mathsf{MiLAC}} =
\frac{1}{2} [\mathbf{\Theta}]_{N+1:2N, 1:N} \mid \mathbf{\Theta} = \mathbf{\Theta}^\top,\
\mathbf{\Theta}^H \mathbf{\Theta} = \mathbf{I}\}$. -/
def rxMilacFeasibleSet [Fintype ι] [DecidableEq ι] : Set (Matrix ι ι ℂ) :=
  {V | ∃ Θ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ,
    V = (1 / 2 : ℂ) • Θ.toBlocks₂₁ ∧ IsReciprocalScattering Θ ∧ IsLosslessScattering Θ}

@[simp, grind =]
theorem mem_rxMilacFeasibleSet_iff [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℂ) :
    V ∈ rxMilacFeasibleSet ↔
      ∃ Θ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ,
        V = (1 / 2 : ℂ) • Θ.toBlocks₂₁ ∧ IsReciprocalScattering Θ ∧ IsLosslessScattering Θ :=
  Iff.rfl

/-- Any unitary matrix $\mathbf{F}$ ($\mathbf{F}^H \mathbf{F} = \mathbf{I}$) scaled by $1/2$ is
realizable by a lossless reciprocal receiver-side MiLAC via the block anti-diagonal scattering
matrix $\begin{bmatrix} \mathbf{0} & \mathbf{F}^\top \\ \mathbf{F} & \mathbf{0} \end{bmatrix}$. -/
theorem half_smul_mem_rxMilacFeasibleSet [Fintype ι] [DecidableEq ι]
    {F : Matrix ι ι ℂ} (hF : Fᴴ * F = 1) :
    (1 / 2 : ℂ) • F ∈ rxMilacFeasibleSet (ι := ι) :=
  ⟨antiDiagScattering F, rfl, isReciprocalScattering_antiDiagScattering F,
    isLosslessScattering_antiDiagScattering hF⟩

/-- Every receiver-side MiLAC transfer matrix $\mathbf{V} \in \mathcal{V}_{\mathsf{MiLAC}}$
satisfies $\frac{1}{4} \mathbf{I} - \mathbf{V}^H \mathbf{V} \succeq \mathbf{0}$. -/
theorem posSemidef_quarter_sub_conjTranspose_mul_self_of_mem_rxMilacFeasibleSet
    [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℂ} (hV : V ∈ rxMilacFeasibleSet (ι := ι)) :
    ((1 / 4 : ℂ) • (1 : Matrix ι ι ℂ) - Vᴴ * V).PosSemidef := by
  rcases hV with ⟨Θ, rfl, _, hLoss⟩
  have hEq : ((1 / 2 : ℂ) • (1 : Matrix ι ι ℂ))ᴴ *
      (1 - Θ.toBlocks₂₁ᴴ * Θ.toBlocks₂₁) * ((1 / 2 : ℂ) • (1 : Matrix ι ι ℂ)) =
      (1 / 4 : ℂ) • (1 : Matrix ι ι ℂ) -
        ((1 / 2 : ℂ) • Θ.toBlocks₂₁)ᴴ * ((1 / 2 : ℂ) • Θ.toBlocks₂₁) := by
    simp only [conjTranspose_smul, conjTranspose_one, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, smul_sub, smul_smul]
    norm_num
  rw [← hEq]
  exact (posSemidef_one_sub_toBlocks₂₁_conjTranspose_mul_self hLoss).conjTranspose_mul_mul_same _

/-- Exact matrix-inequality characterization of the receiver-side MiLAC feasible set:
$\mathbf{V} \in \mathcal{V}_{\mathsf{MiLAC}} \iff
\frac{1}{4}\mathbf{I} - \mathbf{V}^H \mathbf{V} \succeq \mathbf{0}$. -/
theorem mem_rxMilacFeasibleSet_iff_posSemidef [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℂ) :
    V ∈ rxMilacFeasibleSet (ι := ι) ↔
      ((1 / 4 : ℂ) • (1 : Matrix ι ι ℂ) - Vᴴ * V).PosSemidef := by
  constructor
  · exact posSemidef_quarter_sub_conjTranspose_mul_self_of_mem_rxMilacFeasibleSet
  · intro hPSD
    have hEq : ((2 : ℂ) • (1 : Matrix ι ι ℂ))ᴴ *
        ((1 / 4 : ℂ) • (1 : Matrix ι ι ℂ) - Vᴴ * V) * ((2 : ℂ) • (1 : Matrix ι ι ℂ)) =
        1 - ((2 : ℂ) • V)ᴴ * ((2 : ℂ) • V) := by
      simp only [conjTranspose_smul, conjTranspose_one, smul_mul_assoc, mul_smul_comm,
        one_mul, mul_one, smul_sub, smul_smul]
      norm_num
    have h2 : (1 - ((2 : ℂ) • V)ᴴ * ((2 : ℂ) • V)).PosSemidef := by
      rw [← hEq]
      exact hPSD.conjTranspose_mul_mul_same _
    rcases (Matrix.posSemidef_one_sub_conjTranspose_mul_self_iff_exists_isSymm_unitary
      ((2 : ℂ) • V)).mp h2 with ⟨Θ, hsym, hunit, h21⟩
    refine ⟨Θ, ?_, hsym, hunit⟩
    rw [h21, smul_smul]
    norm_num

open scoped Matrix.Norms.L2Operator in
/-- Exact spectral-norm characterization of the receiver-side MiLAC feasible set:
$\mathbf{V} \in \mathcal{V}_{\mathsf{MiLAC}} \iff \|\mathbf{V}\|_2 \le \frac{1}{2}$. -/
theorem mem_rxMilacFeasibleSet_iff_l2_opNorm [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℂ) :
    V ∈ rxMilacFeasibleSet (ι := ι) ↔ ‖V‖ ≤ 1 / 2 := by
  have hnorm : ‖(2 : ℂ) • V‖ ≤ 1 ↔ ‖V‖ ≤ 1 / 2 := by
    rw [norm_smul]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]
    constructor <;> intro h <;> linarith
  rw [← hnorm, Matrix.l2_opNorm_le_one_iff_exists_isSymm_unitary, mem_rxMilacFeasibleSet_iff]
  constructor
  · rintro ⟨Θ, hV, hsym, hunit⟩
    refine ⟨Θ, hsym, hunit, ?_⟩
    rw [hV, smul_smul]
    norm_num
  · rintro ⟨Θ, hsym, hunit, h21⟩
    refine ⟨Θ, ?_, hsym, hunit⟩
    rw [h21, smul_smul]
    norm_num

/-- Every receiver-side MiLAC transfer matrix $\mathbf{V} \in \mathcal{V}_{\mathsf{MiLAC}}$ has
squared Frobenius norm bounded by $\|\mathbf{V}\|_F^2 \le N / 4$. -/
theorem frobeniusNormSq_le_card_div_four_of_mem_rxMilacFeasibleSet
    [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℂ} (hV : V ∈ rxMilacFeasibleSet (ι := ι)) :
    frobeniusNormSq V ≤ (Fintype.card ι : ℝ) / 4 := by
  have hPSD := posSemidef_quarter_sub_conjTranspose_mul_self_of_mem_rxMilacFeasibleSet hV
  have htr : 0 ≤ ((1 / 4 : ℂ) • (1 : Matrix ι ι ℂ) - Vᴴ * V).trace := hPSD.trace_nonneg
  have hre : 0 ≤ Complex.re ((1 / 4 : ℂ) • (1 : Matrix ι ι ℂ) - Vᴴ * V).trace :=
    (Complex.nonneg_iff.mp htr).1
  rw [trace_sub, trace_smul, trace_one, Complex.sub_re,
    ← frobeniusNormSq_eq_re_trace_conjTranspose_mul] at hre
  have hcard : Complex.re ((1 / 4 : ℂ) • (Fintype.card ι : ℂ)) = (Fintype.card ι : ℝ) / 4 := by
    simp [div_eq_inv_mul]
  linarith

/-! ### Section III-B: Transmit Covariance Equivalence (Theorem 1) and Remark 1 -/

/-- The set of transmit covariance matrices $\mathbf{R}_x = \mathbf{W} \mathbf{W}^H$ achievable by
the scattering-matrix MiLAC beamforming set $\mathcal{W}_{\mathsf{MiLAC}}^{(0)}(P_T)$ when
$M = N$. -/
def milacCovarianceSetScattering [Fintype ι] [DecidableEq ι] (PT : ℝ) : Set (Matrix ι ι ℂ) :=
  {Rx | ∃ W ∈ milacBeamformingSetScattering (ι := ι) (μ := ι) PT, Rx = W * Wᴴ}

@[simp, grind =]
theorem mem_milacCovarianceSetScattering_iff [Fintype ι] [DecidableEq ι]
    (PT : ℝ) (Rx : Matrix ι ι ℂ) :
    Rx ∈ milacCovarianceSetScattering PT ↔
      ∃ W ∈ milacBeamformingSetScattering (ι := ι) (μ := ι) PT, Rx = W * Wᴴ :=
  Iff.rfl

/-- The set of transmit covariance matrices $\mathbf{R}_x = \mathbf{W} \mathbf{W}^H$ achievable by
MiLAC-aided transmit beamforming $\mathcal{W}_{\mathsf{MiLAC}}(P_T)$ when $M = N$:
$\mathcal{R}_{\mathsf{MiLAC}}(P_T) = \{\mathbf{R}_x = \mathbf{W} \mathbf{W}^H \mid
\mathbf{W} \in \mathcal{W}_{\mathsf{MiLAC}}(P_T)\}$. -/
def milacCovarianceSet [Fintype ι] [DecidableEq ι] (PT : ℝ) : Set (Matrix ι ι ℂ) :=
  {Rx | ∃ W ∈ milacBeamformingSet (ι := ι) (μ := ι) PT, Rx = W * Wᴴ}

@[simp, grind =]
theorem mem_milacCovarianceSet_iff [Fintype ι] [DecidableEq ι]
    (PT : ℝ) (Rx : Matrix ι ι ℂ) :
    Rx ∈ milacCovarianceSet PT ↔
      ∃ W ∈ milacBeamformingSet (ι := ι) (μ := ι) PT, Rx = W * Wᴴ :=
  Iff.rfl

/-- The set of transmit covariance matrices $\mathbf{R}_x = \mathbf{W} \mathbf{W}^H$ achievable by
fully-digital transmit beamforming $\mathcal{W}_{\mathsf{Digital}}(P_T)$ when $M = N$:
$\mathcal{R}_{\mathsf{Digital}}(P_T) = \{\mathbf{R}_x = \mathbf{W} \mathbf{W}^H \mid
\mathbf{W} \in \mathcal{W}_{\mathsf{Digital}}(P_T)\}$. -/
def digitalCovarianceSet [Fintype ι] (PT : ℝ) : Set (Matrix ι ι ℂ) :=
  {Rx | ∃ W ∈ digitalBeamformingSet (ι := ι) (μ := ι) PT, Rx = W * Wᴴ}

@[simp, grind =]
theorem mem_digitalCovarianceSet_iff [Fintype ι] (PT : ℝ) (Rx : Matrix ι ι ℂ) :
    Rx ∈ digitalCovarianceSet PT ↔
      ∃ W ∈ digitalBeamformingSet (ι := ι) (μ := ι) PT, Rx = W * Wᴴ :=
  Iff.rfl

/-- The set of positive semidefinite matrices with trace bounded by $P_T$:
$\{\mathbf{R}_x \succeq \mathbf{0} \mid \mathrm{tr}(\mathbf{R}_x) \le P_T\}$. -/
def psdTraceBoundedSet [Fintype ι] (PT : ℝ) : Set (Matrix ι ι ℂ) :=
  {Rx : Matrix ι ι ℂ | Rx.PosSemidef ∧ Complex.re Rx.trace ≤ PT}

@[simp, grind =]
theorem mem_psdTraceBoundedSet_iff [Fintype ι] (PT : ℝ) (Rx : Matrix ι ι ℂ) :
    Rx ∈ psdTraceBoundedSet PT ↔ Rx.PosSemidef ∧ Complex.re Rx.trace ≤ PT :=
  Iff.rfl

theorem milacCovarianceSetScattering_subset_milacCovarianceSet
    [Fintype ι] [DecidableEq ι] (PT : ℝ) :
    milacCovarianceSetScattering (ι := ι) PT ⊆ milacCovarianceSet PT := by
  rintro Rx ⟨W, hW, rfl⟩
  exact ⟨W, milacBeamformingSetScattering_subset_milacBeamformingSet PT hW, rfl⟩

theorem milacCovarianceSet_subset_digitalCovarianceSet
    [Fintype ι] [DecidableEq ι] (PT : ℝ) :
    milacCovarianceSet (ι := ι) PT ⊆ digitalCovarianceSet PT := by
  rintro Rx ⟨W, hW, rfl⟩
  exact ⟨W, milacBeamformingSet_subset_digitalBeamformingSet PT hW, rfl⟩

theorem digitalCovarianceSet_subset_psdTraceBoundedSet [Fintype ι] (PT : ℝ) :
    digitalCovarianceSet (ι := ι) PT ⊆ psdTraceBoundedSet PT := by
  rintro Rx ⟨W, hW, rfl⟩
  exact ⟨posSemidef_self_mul_conjTranspose W, hW⟩

/-- Spectral synthesis of any positive semidefinite trace-bounded covariance matrix
$\mathbf{R}_x \succeq \mathbf{0}$ with $\mathrm{tr}(\mathbf{R}_x) \le P_T$ via a lossless and
reciprocal MiLAC scattering matrix: using the unitary eigendecomposition
$\mathbf{R}_x = \mathbf{U} \mathbf{\Lambda} \mathbf{U}^H$, the block anti-diagonal scattering
matrix $\mathbf{\Theta} = \begin{bmatrix} \mathbf{0} & \mathbf{U}^\top \\
\mathbf{U} & \mathbf{0} \end{bmatrix}$ and power vector
$\mathbf{p} = \mathrm{diag}(\mathbf{\Lambda})$ realize $\mathbf{W} = \mathbf{U}
\mathbf{\Lambda}^{1/2} \in \mathcal{W}_{\mathsf{MiLAC}}^{(0)}(P_T)$ with
$\mathbf{W} \mathbf{W}^H = \mathbf{R}_x$. -/
theorem psdTraceBoundedSet_subset_milacCovarianceSetScattering
    [Fintype ι] [DecidableEq ι] (PT : ℝ) :
    psdTraceBoundedSet (ι := ι) PT ⊆ milacCovarianceSetScattering PT := by
  rintro Rx ⟨hR, htr⟩
  let U : Matrix ι ι ℂ := (hR.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  let p : ι → ℝ := hR.isHermitian.eigenvalues
  have hp : ∀ i, 0 ≤ p i := hR.eigenvalues_nonneg
  have hU_unitary : Uᴴ * U = 1 := Unitary.coe_star_mul_self hR.isHermitian.eigenvectorUnitary
  have hsum : ∑ i, p i ≤ PT := by
    have htr_eq : Complex.re Rx.trace = ∑ i, p i := by
      simp [p, hR.isHermitian.trace_eq_sum_eigenvalues]
    linarith
  let W : Matrix ι ι ℂ := U * sqrtPowerDiag p
  refine ⟨W, ?_, ?_⟩
  · exact ⟨antiDiagScattering U, p, hp, rfl,
      isReciprocalScattering_antiDiagScattering U,
      isLosslessScattering_antiDiagScattering hU_unitary, hsum⟩
  · have hspec : Rx = U * powerDiag p * Uᴴ := by
      have h1 := hR.isHermitian.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at h1
      exact h1
    calc Rx
      _ = U * powerDiag p * Uᴴ := hspec
      _ = U * (sqrtPowerDiag p * sqrtPowerDiag p) * Uᴴ := by rw [sqrtPowerDiag_mul_self hp]
      _ = U * (sqrtPowerDiag p * (sqrtPowerDiag p)ᴴ) * Uᴴ := by rw [conjTranspose_sqrtPowerDiag]
      _ = (U * sqrtPowerDiag p) * (U * sqrtPowerDiag p)ᴴ := by
          rw [conjTranspose_mul]
          noncomm_ring

/-- Every positive semidefinite trace-bounded covariance matrix is achievable by a lossless and
reciprocal MiLAC scattering matrix:
$\mathcal{R}_{\mathsf{MiLAC}}^{(0)}(P_T) = \{\mathbf{R}_x \succeq \mathbf{0} \mid
\mathrm{tr}(\mathbf{R}_x) \le P_T\}$. -/
theorem milacCovarianceSetScattering_eq_psdTraceBoundedSet
    [Fintype ι] [DecidableEq ι] (PT : ℝ) :
    milacCovarianceSetScattering (ι := ι) PT = psdTraceBoundedSet PT :=
  Set.Subset.antisymm
    ((milacCovarianceSetScattering_subset_milacCovarianceSet PT).trans
      ((milacCovarianceSet_subset_digitalCovarianceSet PT).trans
        (digitalCovarianceSet_subset_psdTraceBoundedSet PT)))
    (psdTraceBoundedSet_subset_milacCovarianceSetScattering PT)

/-- The set of digitally achievable transmit covariance matrices equals the set of positive
semidefinite matrices with trace at most $P_T$:
$\mathcal{R}_{\mathsf{Digital}}(P_T) = \{\mathbf{R}_x \succeq \mathbf{0} \mid
\mathrm{tr}(\mathbf{R}_x) \le P_T\}$. -/
theorem digitalCovarianceSet_eq_psdTraceBoundedSet [Fintype ι] (PT : ℝ) :
    digitalCovarianceSet (ι := ι) PT = psdTraceBoundedSet PT := by
  classical
  exact Set.Subset.antisymm
    (digitalCovarianceSet_subset_psdTraceBoundedSet PT)
    ((psdTraceBoundedSet_subset_milacCovarianceSetScattering PT).trans
      ((milacCovarianceSetScattering_subset_milacCovarianceSet PT).trans
        (milacCovarianceSet_subset_digitalCovarianceSet PT)))

/-- The set of MiLAC-achievable transmit covariance matrices equals the set of positive
semidefinite matrices with trace at most $P_T$:
$\mathcal{R}_{\mathsf{MiLAC}}(P_T) = \{\mathbf{R}_x \succeq \mathbf{0} \mid
\mathrm{tr}(\mathbf{R}_x) \le P_T\}$. -/
theorem milacCovarianceSet_eq_psdTraceBoundedSet [Fintype ι] [DecidableEq ι] (PT : ℝ) :
    milacCovarianceSet (ι := ι) PT = psdTraceBoundedSet PT :=
  Set.Subset.antisymm
    ((milacCovarianceSet_subset_digitalCovarianceSet PT).trans
      (digitalCovarianceSet_subset_psdTraceBoundedSet PT))
    ((psdTraceBoundedSet_subset_milacCovarianceSetScattering PT).trans
      (milacCovarianceSetScattering_subset_milacCovarianceSet PT))

/-- When $M = N$, the sets of transmit covariance matrices achievable by MiLAC-aided and
fully-digital transmit beamforming are identical:
$\mathcal{R}_{\mathsf{MiLAC}}(P_T) = \mathcal{R}_{\mathsf{Digital}}(P_T)$. -/
theorem milacCovarianceSet_eq_digitalCovarianceSet [Fintype ι] [DecidableEq ι] (PT : ℝ) :
    milacCovarianceSet (ι := ι) PT = digitalCovarianceSet PT := by
  rw [milacCovarianceSet_eq_psdTraceBoundedSet, digitalCovarianceSet_eq_psdTraceBoundedSet]

/-- The scattering-level and Gram-LMI-level MiLAC transmit covariance sets coincide:
$\mathcal{R}_{\mathsf{MiLAC}}^{(0)}(P_T) = \mathcal{R}_{\mathsf{MiLAC}}(P_T)$. -/
theorem milacCovarianceSetScattering_eq_milacCovarianceSet
    [Fintype ι] [DecidableEq ι] (PT : ℝ) :
    milacCovarianceSetScattering (ι := ι) PT = milacCovarianceSet PT := by
  rw [milacCovarianceSetScattering_eq_psdTraceBoundedSet,
    milacCovarianceSet_eq_psdTraceBoundedSet]

/-- Consequently, optimizing any CRB objective $f(\mathbf{W} \mathbf{W}^H)$ that depends on the
transmit beamforming matrix $\mathbf{W}$ solely through the transmit covariance
$\mathbf{R}_x = \mathbf{W} \mathbf{W}^H$ yields identical sets of achievable objective values
under MiLAC-aided and fully-digital transmit beamforming. -/
theorem image_covObjective_milacBeamformingSet_eq_digitalBeamformingSet
    [Fintype ι] [DecidableEq ι] {α : Type*} (f : Matrix ι ι ℂ → α) (PT : ℝ) :
    (fun W : Matrix ι ι ℂ ↦ f (W * Wᴴ)) '' milacBeamformingSet PT =
      (fun W : Matrix ι ι ℂ ↦ f (W * Wᴴ)) '' digitalBeamformingSet PT := by
  have h1 : (fun W : Matrix ι ι ℂ ↦ f (W * Wᴴ)) '' milacBeamformingSet PT =
      f '' milacCovarianceSet PT := by
    ext y
    simp [milacCovarianceSet]
  have h2 : (fun W : Matrix ι ι ℂ ↦ f (W * Wᴴ)) '' digitalBeamformingSet PT =
      f '' digitalCovarianceSet PT := by
    ext y
    simp [digitalCovarianceSet]
  rw [h1, h2, milacCovarianceSet_eq_digitalCovarianceSet]

/-- Column-orthogonality restriction on full-power MiLAC beamformers: if a beamforming matrix
$\mathbf{W}$ satisfies $\mathrm{diag}(\mathbf{p}) - \mathbf{W}^H \mathbf{W} \succeq \mathbf{0}$
with $\sum_m p_m \le P_T$ and achieves the full transmit power $\|\mathbf{W}\|_F^2 = P_T$, then
$\mathbf{W}^H \mathbf{W} = \mathrm{diag}(\mathbf{p})$, so all distinct columns of $\mathbf{W}$
are mutually orthogonal. -/
theorem conjTranspose_mul_self_eq_powerDiag_of_frobeniusNormSq_eq
    [Fintype ι] [Fintype μ] [DecidableEq μ]
    {W : Matrix ι μ ℂ} {p : μ → ℝ} {PT : ℝ}
    (hPSD : (powerDiag p - Wᴴ * W).PosSemidef)
    (hsum : ∑ m, p m ≤ PT)
    (hfull : frobeniusNormSq W = PT) :
    Wᴴ * W = powerDiag p := by
  have htr_nonneg : 0 ≤ (powerDiag p - Wᴴ * W).trace := hPSD.trace_nonneg
  have ⟨hre_nonneg, him_zero⟩ := Complex.nonneg_iff.mp htr_nonneg
  have hre_le : Complex.re (powerDiag p - Wᴴ * W).trace ≤ 0 := by
    rw [trace_sub, Complex.sub_re, re_trace_powerDiag,
      ← frobeniusNormSq_eq_re_trace_conjTranspose_mul, hfull]
    linarith
  have hre_zero : Complex.re (powerDiag p - Wᴴ * W).trace = 0 :=
    le_antisymm hre_le hre_nonneg
  have htr_zero : (powerDiag p - Wᴴ * W).trace = 0 :=
    Complex.ext hre_zero him_zero.symm
  have hsub_zero : powerDiag p - Wᴴ * W = 0 :=
    hPSD.trace_eq_zero_iff.mp htr_zero
  exact (sub_eq_zero.mp hsub_zero).symm

/-- For any full-power MiLAC beamformer ($\|\mathbf{W}\|_F^2 = P_T$), any two distinct columns
$m_1 \ne m_2$ of $\mathbf{W}$ have zero inner product
$(\mathbf{W}^H \mathbf{W})_{m_1, m_2} = 0$. -/
theorem conjTranspose_mul_self_apply_ne_eq_zero_of_mem_milacBeamformingSet
    [Fintype ι] [Fintype μ] [DecidableEq μ]
    {W : Matrix ι μ ℂ} {PT : ℝ}
    (hW : W ∈ milacBeamformingSet PT)
    (hfull : frobeniusNormSq W = PT)
    {m₁ m₂ : μ} (hne : m₁ ≠ m₂) :
    (Wᴴ * W) m₁ m₂ = 0 := by
  rcases hW with ⟨p, _, hPSD, hsum⟩
  rw [conjTranspose_mul_self_eq_powerDiag_of_frobeniusNormSq_eq hPSD hsum hfull,
    powerDiag, diagonal_apply_ne _ hne]

/-- For any nonempty finite transmit antenna index `ι`, any finite input port index `μ` with at
least two ports ($M \ge 2$), and any positive power budget $P_T > 0$, there exists a full-power
digital beamforming matrix with two identical nonzero columns that belongs to
$\mathcal{W}_{\mathsf{Digital}}(P_T)$ but not to $\mathcal{W}_{\mathsf{MiLAC}}(P_T)$. -/
theorem exists_mem_digitalBeamformingSet_not_mem_milacBeamformingSet_of_two_le_card
    [Fintype ι] [Nonempty ι] [Fintype μ] [DecidableEq μ]
    (hμ : 2 ≤ Fintype.card μ) {PT : ℝ} (hPT : 0 < PT) :
    ∃ W : Matrix ι μ ℂ, W ∈ digitalBeamformingSet PT ∧ W ∉ milacBeamformingSet PT := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  obtain ⟨m₀, m₁, hne⟩ : ∃ m₀ m₁ : μ, m₀ ≠ m₁ :=
    Fintype.exists_pair_of_one_lt_card (by omega)
  let c : ℝ := Real.sqrt (PT / 2)
  let W : Matrix ι μ ℂ := Matrix.of fun i m ↦
    if i = i₀ then (if m = m₀ then (c : ℂ) else if m = m₁ then (c : ℂ) else 0) else 0
  have hc : c ^ 2 = PT / 2 := Real.sq_sqrt (by linarith)
  have hnorm : frobeniusNormSq W = PT := by
    rw [frobeniusNormSq_eq_sum_norm_sq]
    have houter : ∑ i : ι, ∑ m : μ, ‖W i m‖ ^ 2 = ∑ m : μ, ‖W i₀ m‖ ^ 2 := by
      refine Finset.sum_eq_single i₀ (fun i _ hi ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i₀) h)
      simp [W, hi]
    rw [houter]
    have hinner : ∑ m : μ, ‖W i₀ m‖ ^ 2 = ‖W i₀ m₀‖ ^ 2 + ‖W i₀ m₁‖ ^ 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ {m₀, m₁}) fun m _ hm ↦ ?_]
      · rw [Finset.sum_pair hne]
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        simp [W, hm.1, hm.2]
    rw [hinner]
    simp [W, hne.symm, Complex.norm_real, hc]
  refine ⟨W, ?_, ?_⟩
  · rw [mem_digitalBeamformingSet_iff]
    exact hnorm.le
  · intro hW
    have horth := conjTranspose_mul_self_apply_ne_eq_zero_of_mem_milacBeamformingSet
      hW hnorm hne
    have hm01 : (Wᴴ * W) m₀ m₁ = (PT / 2 : ℂ) := by
      rw [Matrix.mul_apply]
      have hsum : ∑ i : ι, Wᴴ m₀ i * W i m₁ = Wᴴ m₀ i₀ * W i₀ m₁ := by
        refine Finset.sum_eq_single i₀ (fun i _ hi ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i₀) h)
        simp [W, hi]
      rw [hsum]
      have hc2 : (c : ℂ) * (c : ℂ) = (PT / 2 : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith), Complex.ofReal_div,
          Complex.ofReal_ofNat]
      simp [W, hne.symm, hc2]
    rw [hm01] at horth
    have hPT_ne : (PT / 2 : ℂ) ≠ 0 :=
      div_ne_zero (Complex.ofReal_ne_zero.mpr hPT.ne') two_ne_zero
    exact hPT_ne horth

/-- For any nonempty finite transmit antenna index `ι`, any finite input port index `μ` with at
least two ports ($M \ge 2$), and any positive power budget $P_T > 0$, the MiLAC beamforming
feasible set is a strict subset of the fully-digital beamforming feasible set:
$\mathcal{W}_{\mathsf{MiLAC}}(P_T) \subset \mathcal{W}_{\mathsf{Digital}}(P_T)$. -/
theorem milacBeamformingSet_ssubset_digitalBeamformingSet_of_two_le_card
    [Fintype ι] [Nonempty ι] [Fintype μ] [DecidableEq μ]
    (hμ : 2 ≤ Fintype.card μ) {PT : ℝ} (hPT : 0 < PT) :
    milacBeamformingSet (ι := ι) (μ := μ) PT ⊂ digitalBeamformingSet PT := by
  refine ssubset_iff_subset_not_subset.mpr
    ⟨milacBeamformingSet_subset_digitalBeamformingSet PT, ?_⟩
  intro hsub
  rcases exists_mem_digitalBeamformingSet_not_mem_milacBeamformingSet_of_two_le_card
      (ι := ι) hμ hPT with ⟨W, hW_dig, hW_not⟩
  exact hW_not (hsub hW_dig)

/-- There exists a full-power $2 \times 2$ digital beamforming matrix with identical nonzero
columns that belongs to $\mathcal{W}_{\mathsf{Digital}}(P_T)$ but not to
$\mathcal{W}_{\mathsf{MiLAC}}(P_T)$ whenever $P_T > 0$. -/
theorem exists_mem_digitalBeamformingSet_not_mem_milacBeamformingSet
    {PT : ℝ} (hPT : 0 < PT) :
    ∃ W : Matrix (Fin 2) (Fin 2) ℂ,
      W ∈ digitalBeamformingSet PT ∧ W ∉ milacBeamformingSet PT :=
  exists_mem_digitalBeamformingSet_not_mem_milacBeamformingSet_of_two_le_card (by simp) hPT

/-- For $2 \times 2$ beamforming matrices and positive power budget $P_T > 0$, the MiLAC
beamforming feasible set is a strict subset of the fully-digital beamforming feasible set:
$\mathcal{W}_{\mathsf{MiLAC}}(P_T) \subset \mathcal{W}_{\mathsf{Digital}}(P_T)$. -/
theorem milacBeamformingSet_ssubset_digitalBeamformingSet
    {PT : ℝ} (hPT : 0 < PT) :
    milacBeamformingSet (ι := Fin 2) (μ := Fin 2) PT ⊂ digitalBeamformingSet PT :=
  milacBeamformingSet_ssubset_digitalBeamformingSet_of_two_le_card
    (ι := Fin 2) (μ := Fin 2) (by simp) hPT

end Papers.arxiv_2605_21020
