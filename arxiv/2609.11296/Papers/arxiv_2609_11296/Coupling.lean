module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Caravaca Gallego, Pini Gurfil,
   Hector Rotstein, "Geometric Analysis of Doppler-Based Navigation with Low Earth Orbit
   Satellites", arXiv:2609.11296 (v1), https://arxiv.org/abs/2609.11296. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.MoorePenroseProjection
public import Papers.arxiv_2609_11296.Jacobian
public import Papers.arxiv_2609_11296.SensitivityBounds

import Mathlib.Tactic

/-!
# Clock-Bias Coupling Structure and Irreducible Correlations

Formalization of Section 4 (`subsec:formulations` and `subsec:coupling_structure`, plus the
rank-independent Schur/collinearity definitions from Section 5.2 and Eq. `eq:rcz_def` from
Section 5.3) of Carlos Caravaca Gallego, Pini Gurfil, and Hector Rotstein, *Geometric Analysis of
Doppler-Based Navigation with Low Earth Orbit Satellites* (`arXiv:2609.11296v1`).

## Main declarations

* `Constellation.gram8_eq_blockBorder`, `Constellation.totalClockBiasSensitivity`,
  `Constellation.totalClockBiasSensitivity_le`,
  `Constellation.totalClockBiasSensitivity_eq_card_iff`.
* `Constellation.couplingVec`, `Constellation.couplingPos`, `Constellation.couplingVel`,
  `Constellation.couplingDrift`, `Constellation.couplingDriftRef`,
  `Constellation.couplingVec_pos`, `Constellation.couplingVec_vel`,
  `Constellation.couplingVec_drift`, `Constellation.couplingVel_two_eq`.
* `Constellation.couplingDrift_neg`, `Constellation.couplingDriftRef_neg`,
  `Constellation.couplingVelZ_neg`.
* `Constellation.schurComplement`, `Constellation.lsCoeffs`, `Constellation.collinearityCoeff`,
  `Constellation.orthLsCoeffs`, `Constellation.orthColProjMatrix`,
  `Constellation.orthComplementProjMatrix`, `Constellation.orthSchurComplement`,
  `Constellation.orthCollinearityCoeff`, `Constellation.orthLsCoeffs_eq_lsCoeffs`,
  `Constellation.orthSchurComplement_eq_schurComplement`,
  `Constellation.orthCollinearityCoeff_eq_collinearityCoeff`,
  `Constellation.clockBiasVariance`, `Constellation.velZClockBiasCorr`.

## Source correspondence

All references are to `main.tex` (`arXiv:2609.11296v1`):
* Section 4.1 (`\label{eq:M8_block}`, lines 413--416):
  `Constellation.gram8_eq_blockBorder`, `Constellation.totalClockBiasSensitivity`,
  `Constellation.couplingVec`, `Constellation.couplingPos`, `Constellation.couplingVel`,
  `Constellation.couplingDrift`, `Constellation.couplingVec_pos`,
  `Constellation.couplingVec_vel`, `Constellation.couplingVec_drift`.
* Section 4.2 (`\label{cor:drift_correlation}`, lines 452--458):
  `Constellation.totalClockBiasSensitivity_le`,
  `Constellation.totalClockBiasSensitivity_eq_card_iff`,
  `Constellation.couplingDrift_neg`, `Constellation.couplingDriftRef_neg`,
  `Constellation.couplingVelZ_neg`.
* Section 5.2--5.3 (`\label{eq:rho_def}`, `\label{eq:rcz_def}`):
  `Constellation.schurComplement`, `Constellation.lsCoeffs`, `Constellation.collinearityCoeff`,
  `Constellation.orthLsCoeffs`, `Constellation.orthColProjMatrix`,
  `Constellation.orthComplementProjMatrix`, `Constellation.orthSchurComplement`,
  `Constellation.orthCollinearityCoeff`, `Constellation.clockBiasVariance`,
  `Constellation.velZClockBiasCorr`.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2609_11296

namespace Constellation

variable {N : ℕ} (C : Constellation N)

/-! ### 1. Block decomposition, total sensitivity, and coupling vector -/

/-- Block-bordered identity `M_8 = blockBorder M_7 (H_7ᵀ *ᵥ c) (c ⬝ᵥ c)`. -/
theorem gram8_eq_blockBorder :
    C.gram8 =
      Matrix.blockBorder C.gram7 (C.jacobian7ᵀ *ᵥ C.clockBiasCol)
        (C.clockBiasCol ⬝ᵥ C.clockBiasCol) := by
  rw [C.gram8_def, C.gram7_def]
  exact Matrix.borderedGram_eq_blockBorder C.jacobian7 C.clockBiasCol

/-- Total clock-bias sensitivity `d = ‖c‖² = c ⬝ᵥ c = ∑ j, (c^j) ^ 2`. -/
def totalClockBiasSensitivity : ℝ :=
  C.clockBiasCol ⬝ᵥ C.clockBiasCol

/-- Definitional equation for `Constellation.totalClockBiasSensitivity`. -/
theorem totalClockBiasSensitivity_def :
    C.totalClockBiasSensitivity = C.clockBiasCol ⬝ᵥ C.clockBiasCol := by rfl

/-- Total clock-bias sensitivity equals `∑ j : Fin N, (C.clockBiasCol j) ^ 2`. -/
theorem totalClockBiasSensitivity_eq_sum_sq :
    C.totalClockBiasSensitivity = ∑ j : Fin N, C.clockBiasCol j ^ 2 := by
  simp [totalClockBiasSensitivity_def, dotProduct, sq]

/-- Per-satellite normalized total clock-bias information `d = ∑ j : Fin N, (c^j)^2` is bounded
above by the satellite count `N`. -/
theorem totalClockBiasSensitivity_le :
    C.totalClockBiasSensitivity ≤ N := by
  rw [C.totalClockBiasSensitivity_eq_sum_sq]
  have hterm : ∀ j : Fin N, C.clockBiasCol j ^ 2 ≤ 1 := fun j ↦ by
    have habs : |C.clockBiasCol j| ≤ 1 := by
      rw [C.clockBiasCol_def]
      exact abs_clockBiasSensitivity_le_one (C.elevSin_mem_Icc j).1 (C.elevSin_mem_Icc j).2
        (C.beta_mem_Ioo j).1 (C.beta_mem_Ioo j).2 (C.aspectAngle j)
    rw [← sq_abs]
    nlinarith [abs_nonneg (C.clockBiasCol j)]
  calc
    ∑ j : Fin N, C.clockBiasCol j ^ 2 ≤ ∑ _j : Fin N, (1 : ℝ) :=
      Finset.sum_le_sum fun j _ ↦ hterm j
    _ = N := by simp

/-- Equality characterization `main.tex:452`: the upper bound `d ≤ N` is attained
(`C.totalClockBiasSensitivity = N`) if and only if every visible satellite is at zenith
(`∀ j : Fin N, C.elevSin j = 1`). -/
theorem totalClockBiasSensitivity_eq_card_iff :
    C.totalClockBiasSensitivity = N ↔ ∀ j : Fin N, C.elevSin j = 1 := by
  have hterm : ∀ j : Fin N, C.clockBiasCol j ^ 2 ≤ 1 := fun j ↦ by
    have habs : |C.clockBiasCol j| ≤ 1 := by
      rw [C.clockBiasCol_def]
      exact abs_clockBiasSensitivity_le_one (C.elevSin_mem_Icc j).1 (C.elevSin_mem_Icc j).2
        (C.beta_mem_Ioo j).1 (C.beta_mem_Ioo j).2 (C.aspectAngle j)
    rw [← sq_abs]
    nlinarith [abs_nonneg (C.clockBiasCol j)]
  rw [C.totalClockBiasSensitivity_eq_sum_sq]
  have hN : (N : ℝ) = ∑ _j : Fin N, (1 : ℝ) := by simp
  constructor
  · intro heq j
    have hdiff : ∑ i : Fin N, (1 - C.clockBiasCol i ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, ← hN, heq, sub_self]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sub_nonneg.mpr (hterm i)).mp hdiff
    have hsq1 : C.clockBiasCol j ^ 2 = 1 := by linarith [hzero j (Finset.mem_univ j)]
    have habs1 : |C.clockBiasCol j| = 1 := by
      rw [← sq_abs] at hsq1
      nlinarith [abs_nonneg (C.clockBiasCol j)]
    rw [C.clockBiasCol_def] at habs1
    exact (abs_clockBiasSensitivity_eq_one_iff (C.elevSin_mem_Icc j).1 (C.elevSin_mem_Icc j).2
      (C.beta_mem_Ioo j).1 (C.beta_mem_Ioo j).2 (C.aspectAngle j)).mp habs1
  · intro hz
    have h1 : ∀ j : Fin N, C.clockBiasCol j ^ 2 = 1 := fun j ↦ by
      have habs1 : |C.clockBiasCol j| = 1 := by
        rw [C.clockBiasCol_def]
        exact (abs_clockBiasSensitivity_eq_one_iff (C.elevSin_mem_Icc j).1 (C.elevSin_mem_Icc j).2
          (C.beta_mem_Ioo j).1 (C.beta_mem_Ioo j).2 (C.aspectAngle j)).mpr (hz j)
      rw [← sq_abs, habs1, one_pow]
    simp [h1]

/-- Strict inequality `C.totalClockBiasSensitivity < N` whenever at least one visible satellite
lies strictly below zenith (`∃ j : Fin N, C.elevSin j < 1`). -/
theorem totalClockBiasSensitivity_lt_card_of_exists_lt_one
    (hSub : ∃ j : Fin N, C.elevSin j < 1) :
    C.totalClockBiasSensitivity < (N : ℝ) := by
  refine lt_of_le_of_ne C.totalClockBiasSensitivity_le fun heq ↦ ?_
  obtain ⟨j, hj⟩ := hSub
  have hz := C.totalClockBiasSensitivity_eq_card_iff.mp heq j
  linarith

/-- Seven-state coupling vector `b = H_7ᵀ *ᵥ c`. -/
def couplingVec : State7 → ℝ :=
  C.jacobian7ᵀ *ᵥ C.clockBiasCol

/-- Definitional equation for `Constellation.couplingVec`. -/
theorem couplingVec_def : C.couplingVec = C.jacobian7ᵀ *ᵥ C.clockBiasCol := by rfl

/-- Position-block coupling vector `b_p = A_pᵀ *ᵥ c`. -/
def couplingPos : Fin 3 → ℝ :=
  C.posBlockᵀ *ᵥ C.clockBiasCol

/-- Definitional equation for `Constellation.couplingPos`. -/
theorem couplingPos_def : C.couplingPos = C.posBlockᵀ *ᵥ C.clockBiasCol := by rfl

/-- Component formula `C.couplingPos k = ∑ j : Fin N, C.posBlock j k * C.clockBiasCol j`. -/
theorem couplingPos_eq_sum (k : Fin 3) :
    C.couplingPos k = ∑ j : Fin N, C.posBlock j k * C.clockBiasCol j := by
  simp [couplingPos_def, Matrix.mulVec, dotProduct]

/-- Velocity-block coupling vector `b_v = A_vᵀ *ᵥ c`. -/
def couplingVel : Fin 3 → ℝ :=
  C.velBlockᵀ *ᵥ C.clockBiasCol

/-- Definitional equation for `Constellation.couplingVel`. -/
theorem couplingVel_def : C.couplingVel = C.velBlockᵀ *ᵥ C.clockBiasCol := by rfl

/-- Component formula `C.couplingVel k = ∑ j : Fin N, C.velBlock j k * C.clockBiasCol j`. -/
theorem couplingVel_eq_sum (k : Fin 3) :
    C.couplingVel k = ∑ j : Fin N, C.velBlock j k * C.clockBiasCol j := by
  simp [couplingVel_def, Matrix.mulVec, dotProduct]

/-- Clock-drift coupling scalar `b_d = A_dᵀ *ᵥ c = ∑ j : Fin N, c^j`. -/
def couplingDrift : ℝ :=
  ∑ j : Fin N, C.clockBiasCol j

/-- Definitional equation for `Constellation.couplingDrift`. -/
theorem couplingDrift_def :
    C.couplingDrift = ∑ j : Fin N, C.clockBiasCol j := by rfl

/-- Position-block slice `C.couplingVec (Sum.inl (Sum.inl k)) = C.couplingPos k`. -/
@[simp, grind =]
theorem couplingVec_pos (k : Fin 3) :
    C.couplingVec (Sum.inl (Sum.inl k)) = C.couplingPos k := by
  simp [couplingVec_def, couplingPos_def, Matrix.mulVec, dotProduct]

/-- Velocity-block slice `C.couplingVec (Sum.inl (Sum.inr k)) = C.couplingVel k`. -/
@[simp, grind =]
theorem couplingVec_vel (k : Fin 3) :
    C.couplingVec (Sum.inl (Sum.inr k)) = C.couplingVel k := by
  simp [couplingVec_def, couplingVel_def, Matrix.mulVec, dotProduct]

/-- Clock-drift entry `C.couplingVec (Sum.inr u) = C.couplingDrift`. -/
@[simp, grind =]
theorem couplingVec_drift (u : Unit) :
    C.couplingVec (Sum.inr u) = C.couplingDrift := by
  simp [couplingVec_def, couplingDrift_def, Matrix.mulVec, dotProduct]

/-- The third velocity entry `C.couplingVel 2` equals `∑ j : Fin N, C.elevSin j * C.clockBiasCol j`.
-/
theorem couplingVel_two_eq :
    C.couplingVel 2 = ∑ j : Fin N, C.elevSin j * C.clockBiasCol j := by
  rw [C.couplingVel_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [C.velBlock_col_two j]

/-- Common-reference-normalized clock-drift coupling `b_d,ref = ∑ j : Fin N, c_ref^j`. -/
def couplingDriftRef (gravParam etaRef : ℝ) : ℝ :=
  ∑ j : Fin N, C.clockBiasColRef gravParam etaRef j

/-- Definitional equation for `Constellation.couplingDriftRef`. -/
theorem couplingDriftRef_def (gravParam etaRef : ℝ) :
    C.couplingDriftRef gravParam etaRef =
      ∑ j : Fin N, C.clockBiasColRef gravParam etaRef j := by rfl

/-! ### 2. Irreducible clock-drift and vertical-velocity correlations -/

/-- **Corollary (Irreducible Clock-Drift Correlation — Per-Satellite Normalization)**:
For every visible constellation containing at least one satellite strictly above the horizon
(`∃ j0 : Fin N, 0 < Real.sin (C.elev j0)`), `b_d = ∑ j : Fin N, c^j < 0`. -/
theorem couplingDrift_neg (hAbove : ∃ j0 : Fin N, 0 < Real.sin (C.elev j0)) :
    C.couplingDrift < 0 := by
  obtain ⟨j0, hj0⟩ := hAbove
  have hj0' : 0 < C.elevSin j0 := by simpa [C.elevSin_def] using hj0
  rw [couplingDrift_def]
  refine Finset.sum_neg' (fun j _ ↦ ?_) ⟨j0, Finset.mem_univ j0, ?_⟩
  · rw [C.clockBiasCol_def]
    exact clockBiasSensitivity_nonpos (C.elevSin_mem_Icc j).1 (C.elevSin_mem_Icc j).2
      (C.beta_mem_Ioo j).1 (C.beta_mem_Ioo j).2 (C.aspectAngle j)
  · rw [C.clockBiasCol_def]
    exact clockBiasSensitivity_neg_of_pos hj0' (C.elevSin_mem_Icc j0).2
      (C.beta_mem_Ioo j0).1 (C.beta_mem_Ioo j0).2 (C.aspectAngle j0)

/-- **Corollary (Irreducible Clock-Drift Correlation — Common Reference Normalization)**:
For every visible constellation containing at least one satellite strictly above the horizon
(`∃ j0 : Fin N, 0 < Real.sin (C.elev j0)`), every gravitational parameter `μ > 0`, and every
positive reference scale `η_ref > 0`, the common-reference drift inner product
`b_d,ref = ∑ j : Fin N, c_ref^j < 0`. -/
theorem couplingDriftRef_neg {gravParam etaRef : ℝ} (hμ : 0 < gravParam) (hEta : 0 < etaRef)
    (hAbove : ∃ j0 : Fin N, 0 < Real.sin (C.elev j0)) :
    C.couplingDriftRef gravParam etaRef < 0 := by
  obtain ⟨j0, hj0⟩ := hAbove
  have hj0' : 0 < C.elevSin j0 := by simpa [C.elevSin_def] using hj0
  have hscale_pos : ∀ j : Fin N,
      0 < clockScale gravParam (C.orbitalRadius j) C.earthRadius / etaRef :=
    fun j ↦ div_pos
      (clockScale_pos hμ C.earthRadius_pos (C.earthRadius_lt_orbitalRadius j)) hEta
  rw [couplingDriftRef_def]
  refine Finset.sum_neg' (fun j _ ↦ ?_) ⟨j0, Finset.mem_univ j0, ?_⟩
  · rw [C.clockBiasColRef_def, C.clockBiasCol_def]
    exact mul_nonpos_of_nonneg_of_nonpos (hscale_pos j).le
      (clockBiasSensitivity_nonpos (C.elevSin_mem_Icc j).1 (C.elevSin_mem_Icc j).2
        (C.beta_mem_Ioo j).1 (C.beta_mem_Ioo j).2 (C.aspectAngle j))
  · rw [C.clockBiasColRef_def, C.clockBiasCol_def]
    exact mul_neg_of_pos_of_neg (hscale_pos j0)
      (clockBiasSensitivity_neg_of_pos hj0' (C.elevSin_mem_Icc j0).2
        (C.beta_mem_Ioo j0).1 (C.beta_mem_Ioo j0).2 (C.aspectAngle j0))

/-- **Sign-Definiteness of Vertical Velocity Coupling**:
For every visible constellation containing at least one satellite strictly above the horizon,
`b_{v,z} = ∑ j : Fin N, z^j * c^j < 0`. -/
theorem couplingVelZ_neg (hAbove : ∃ j0 : Fin N, 0 < Real.sin (C.elev j0)) :
    C.couplingVel 2 < 0 := by
  obtain ⟨j0, hj0⟩ := hAbove
  have hj0' : 0 < C.elevSin j0 := by simpa [C.elevSin_def] using hj0
  rw [C.couplingVel_two_eq]
  refine Finset.sum_neg' (fun j _ ↦ ?_) ⟨j0, Finset.mem_univ j0, ?_⟩
  · rw [C.clockBiasCol_def]
    exact mul_nonpos_of_nonneg_of_nonpos (C.elevSin_mem_Icc j).1
      (clockBiasSensitivity_nonpos (C.elevSin_mem_Icc j).1 (C.elevSin_mem_Icc j).2
        (C.beta_mem_Ioo j).1 (C.beta_mem_Ioo j).2 (C.aspectAngle j))
  · rw [C.clockBiasCol_def]
    exact mul_neg_of_pos_of_neg hj0'
      (clockBiasSensitivity_neg_of_pos hj0' (C.elevSin_mem_Icc j0).2
        (C.beta_mem_Ioo j0).1 (C.beta_mem_Ioo j0).2 (C.aspectAngle j0))

/-! ### 3. Schur complement, collinearity, and orthogonal projection quantities -/

/-- Scalar Schur complement `S = d - bᵀ *ᵥ (G_7 *ᵥ b)` of the 8-state information matrix. -/
def schurComplement : ℝ :=
  Matrix.schurComplementScalar C.gram7 C.couplingVec C.totalClockBiasSensitivity

/-- Definitional equation for `Constellation.schurComplement`. -/
theorem schurComplement_def :
    C.schurComplement =
      Matrix.schurComplementScalar C.gram7 C.couplingVec C.totalClockBiasSensitivity := by rfl

attribute [irreducible] schurComplement

/-- Least-squares projection coefficient vector `ξ = G_7 *ᵥ b : State7 → ℝ`. -/
def lsCoeffs : State7 → ℝ :=
  Matrix.lsCoeffs C.jacobian7 C.clockBiasCol

/-- Definitional equation for `Constellation.lsCoeffs`. -/
theorem lsCoeffs_def :
    C.lsCoeffs = Matrix.lsCoeffs C.jacobian7 C.clockBiasCol := by rfl

attribute [irreducible] lsCoeffs

/-- Collinearity coefficient `ζ² = (b ⬝ᵥ ξ) / d ∈ [0, 1]`. -/
def collinearityCoeff : ℝ :=
  Matrix.collinearityCoeff C.jacobian7 C.clockBiasCol

/-- Definitional equation for `Constellation.collinearityCoeff`. -/
theorem collinearityCoeff_def :
    C.collinearityCoeff = Matrix.collinearityCoeff C.jacobian7 C.clockBiasCol := by rfl

attribute [irreducible] collinearityCoeff

/-- Rank-independent minimum-norm least-squares coefficient vector
`ξ^+ = Matrix.pinv H_7 *ᵥ c : State7 → ℝ`. -/
def orthLsCoeffs : State7 → ℝ :=
  Matrix.pinvLsCoeffs C.jacobian7 C.clockBiasCol

/-- Definitional equation for `Constellation.orthLsCoeffs`. -/
theorem orthLsCoeffs_def :
    C.orthLsCoeffs = Matrix.pinvLsCoeffs C.jacobian7 C.clockBiasCol := by rfl

/-- Rank-independent orthogonal projection matrix `P_{col(H_7)} = H_7 * Matrix.pinv H_7`. -/
def orthColProjMatrix : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.orthColProjMatrix C.jacobian7

/-- Definitional equation for `Constellation.orthColProjMatrix`. -/
theorem orthColProjMatrix_def :
    C.orthColProjMatrix = Matrix.orthColProjMatrix C.jacobian7 := by rfl

/-- Rank-independent complementary orthogonal projector `Q_{col(H_7)} = 1 - P_{col(H_7)}`. -/
def orthComplementProjMatrix : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.orthComplementProjMatrix C.jacobian7

/-- Definitional equation for `Constellation.orthComplementProjMatrix`. -/
theorem orthComplementProjMatrix_def :
    C.orthComplementProjMatrix = Matrix.orthComplementProjMatrix C.jacobian7 := by rfl

/-- Rank-independent orthogonal-projector Schur complement
`S_orth = c ⬝ᵥ c - (H_7ᵀ *ᵥ c) ⬝ᵥ (Matrix.pinv H_7 *ᵥ c) = ‖P_{col(H_7)ᗮ} c‖²`. -/
def orthSchurComplement : ℝ :=
  Matrix.orthSchurComplement C.jacobian7 C.clockBiasCol

/-- Definitional equation for `Constellation.orthSchurComplement`. -/
theorem orthSchurComplement_def :
    C.orthSchurComplement = Matrix.orthSchurComplement C.jacobian7 C.clockBiasCol := by rfl

/-- Rank-independent orthogonal-projector collinearity coefficient
`ζ_orth² = ‖P_{col(H_7)} c‖² / ‖c‖²`. -/
def orthCollinearityCoeff : ℝ :=
  Matrix.orthCollinearityCoeff C.jacobian7 C.clockBiasCol

/-- Definitional equation for `Constellation.orthCollinearityCoeff`. -/
theorem orthCollinearityCoeff_def :
    C.orthCollinearityCoeff = Matrix.orthCollinearityCoeff C.jacobian7 C.clockBiasCol := by rfl

/-- Agreement `C.orthLsCoeffs = C.lsCoeffs` whenever `C.gram7.PosDef`. -/
theorem orthLsCoeffs_eq_lsCoeffs (hM7 : C.gram7.PosDef) :
    C.orthLsCoeffs = C.lsCoeffs := by
  rw [orthLsCoeffs_def, lsCoeffs_def]
  rw [C.gram7_def] at hM7
  exact Matrix.pinvLsCoeffs_eq_lsCoeffs hM7 C.clockBiasCol

/-- Agreement `C.orthSchurComplement = C.schurComplement` whenever `C.gram7.PosDef`. -/
theorem orthSchurComplement_eq_schurComplement (hM7 : C.gram7.PosDef) :
    C.orthSchurComplement = C.schurComplement := by
  rw [orthSchurComplement_def, schurComplement_def, couplingVec_def, totalClockBiasSensitivity_def,
    C.gram7_def]
  rw [C.gram7_def] at hM7
  exact Matrix.orthSchurComplement_eq_schurComplementScalar hM7 C.clockBiasCol

/-- Agreement `C.orthCollinearityCoeff = C.collinearityCoeff` whenever `C.gram7.PosDef`. -/
theorem orthCollinearityCoeff_eq_collinearityCoeff (hM7 : C.gram7.PosDef) :
    C.orthCollinearityCoeff = C.collinearityCoeff := by
  rw [orthCollinearityCoeff_def, collinearityCoeff_def]
  rw [C.gram7_def] at hM7
  exact Matrix.orthCollinearityCoeff_eq_collinearityCoeff hM7 C.clockBiasCol

/-- Estimation variance `σ_{δ_R}^2 = (G_8)_{8,8}` of the scaled receiver clock bias. -/
def clockBiasVariance : ℝ := C.cov8 (Sum.inr ()) (Sum.inr ())

/-- Definitional equation for `Constellation.clockBiasVariance`. -/
theorem clockBiasVariance_def :
    C.clockBiasVariance = C.cov8 (Sum.inr ()) (Sum.inr ()) := by rfl

/-- Pairwise correlation `r_{c,z} = (∑ j, z^j c^j) / (√(∑ j, (z^j)^2) * √d)` between the
clock-bias column and the vertical velocity column. -/
def velZClockBiasCorr : ℝ :=
  (∑ j : Fin N, C.elevSin j * C.clockBiasCol j) /
    (Real.sqrt (∑ j : Fin N, C.elevSin j ^ 2) * Real.sqrt C.totalClockBiasSensitivity)

/-- Definitional equation for `Constellation.velZClockBiasCorr`. -/
theorem velZClockBiasCorr_def :
    C.velZClockBiasCorr =
      (∑ j : Fin N, C.elevSin j * C.clockBiasCol j) /
        (Real.sqrt (∑ j : Fin N, C.elevSin j ^ 2) *
          Real.sqrt C.totalClockBiasSensitivity) := by rfl

end Constellation

end Papers.arxiv_2609_11296
