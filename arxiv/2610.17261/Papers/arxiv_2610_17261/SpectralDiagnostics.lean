module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Kocvara, "Failure Modes of
   Interior-Point SDP Solvers on Moment--SOS Hierarchies", arXiv:2610.17261,
   https://arxiv.org/abs/2610.17261. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Optimization.Conic.SemidefiniteCone
public import TauCeti.Analysis.InnerProductSpace.Projection.SpectralPerturbation

import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Spectral Diagnostics and Numerical Strict Complementarity for Moment--SOS SDPs

Formalizes the spectral cutoff, positive spectral part restriction, PSD-cone projection contrast,
Davis--Kahan subspace stability, and numerical strict complementarity diagnostics for
interior-point SDP relaxations (`coap.tex`, Sections 1, 3.1, 3.2):
- , , :
  `spectralMaxEig`, `relCutoffTol`, `spectralCutoff`, `PosEigIdx`, `posNumRank`, `posEigCols`,
  `posSpectralPart`, `posPartCond`, `posSpectralSubspace`, `posPartCond_eq_div`,
  `posNumRank_lt_rank_and_posPartCond_lt_of_posDef`,
  `posDef_posSpectralPart_and_det_posPart_eq_zero_of_indefinite`,
  `posSpectralPart_vs_symmFrobenius_posPart_finTwo`,
  `mul_norm_sub_starProjection_posSpectralSubspace_le`, `mul_norm_sub_posEigCols_mul_transpose_le`.
- , :
  `posSemidef_rank_add_rank_le_of_mul_eq_zero`, `posSemidef_rank_add_rank_eq_card_iff_posDef`,
  `IsNumStrictComp`, `posNumRank_eq_of_spectralGap_of_norm_sub_lt`,
  `isNumStrictComp_iff_of_spectralGap_of_norm_sub_lt`, `numRank_tolerance_sensitivity_finTwo`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_17261

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

/-! ### 1. Positive spectral part restriction -/

/-- Largest eigenvalue of `M : Matrix (Fin m) (Fin m) ℝ`, returning `0` when `m = 0`. -/
noncomputable def spectralMaxEig {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) : ℝ :=
  if hm : 0 < m then hM.eigenvalues₀ ⟨0, by simpa using hm⟩ else 0

/-- Definitional expansion of `spectralMaxEig`. -/
theorem spectralMaxEig_def {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian) :
    spectralMaxEig hM = if hm : 0 < m then hM.eigenvalues₀ ⟨0, by simpa using hm⟩ else 0 := rfl

/-- For `m = 0`, `spectralMaxEig` vanishes. -/
@[simp, grind =]
theorem spectralMaxEig_eq_zero_of_zero {M : Matrix (Fin 0) (Fin 0) ℝ} (hM : M.IsHermitian) :
    spectralMaxEig hM = 0 := by simp [spectralMaxEig_def]

/-- When `0 < m`, `spectralMaxEig hM` equals `hM.eigenvalues₀ ⟨0, _⟩`. -/
theorem spectralMaxEig_of_pos {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian)
    (hm : 0 < m) : spectralMaxEig hM = hM.eigenvalues₀ ⟨0, by simpa using hm⟩ := by
  simp [spectralMaxEig_def, hm]

private lemma pos_of_spectralMaxEig_pos {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    {hM : M.IsHermitian} (hpos : 0 < spectralMaxEig hM) : 0 < m := by
  by_contra hnot; obtain rfl : m = 0 := Nat.eq_zero_of_not_pos hnot
  exact lt_irrefl 0 (spectralMaxEig_eq_zero_of_zero hM ▸ hpos)

/-- Every eigenvalue `hM.eigenvalues i` is bounded above by `spectralMaxEig hM`. -/
theorem eigenvalues_le_spectralMaxEig {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian)
    (i : Fin m) : hM.eigenvalues i ≤ spectralMaxEig hM :=
  (spectralMaxEig_of_pos hM (Fin.pos i)) ▸ hM.eigenvalues₀_antitone (Nat.zero_le _)

/-- When `0 < m`, some index `i : Fin m` attains `hM.eigenvalues i = spectralMaxEig hM`. -/
theorem exists_eigenvalues_eq_spectralMaxEig {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) (hm : 0 < m) : ∃ i : Fin m, hM.eigenvalues i = spectralMaxEig hM :=
  ⟨Fintype.equivOfCardEq (Fintype.card_fin _) ⟨0, by simpa using hm⟩,
    by rw [spectralMaxEig_of_pos hM hm, hM.eigenvalues_apply_equivOfCardEq]⟩

/-- When `0 < m`, `spectralMaxEig hM` is the greatest element of `spectrum ℝ M`. -/
theorem isGreatest_spectrum_spectralMaxEig {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) (hm : 0 < m) : IsGreatest (spectrum ℝ M) (spectralMaxEig hM) := by
  obtain ⟨i₀, hi₀⟩ := exists_eigenvalues_eq_spectralMaxEig hM hm
  refine ⟨hi₀ ▸ hM.eigenvalues_mem_spectrum_real i₀, ?_⟩
  rintro _ hx; rw [hM.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx; exact eigenvalues_le_spectralMaxEig hM i

/-- For a real positive semidefinite matrix `M`, `0 ≤ spectralMaxEig hM`. -/
theorem spectralMaxEig_nonneg_of_posSemidef {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosSemidef) : 0 ≤ spectralMaxEig hM.isHermitian := by
  by_cases hm : 0 < m
  · obtain ⟨i₀, hi₀⟩ := exists_eigenvalues_eq_spectralMaxEig hM.isHermitian hm
    exact hi₀ ▸ hM.eigenvalues_nonneg i₀
  · obtain rfl : m = 0 := Nat.eq_zero_of_not_pos hm; simp

/-- For a real positive semidefinite matrix `M`, `spectralMaxEig` equals its `ℓ²` operator norm. -/
theorem spectralMaxEig_eq_l2_opNorm_of_posSemidef {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosSemidef) : spectralMaxEig hM.isHermitian = ‖M‖ := by
  by_cases hm : 0 < m
  · have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    rw [spectralMaxEig_of_pos hM.isHermitian hm, hM.l2_opNorm_eq_eigenvalues₀_zero]
  · obtain rfl : m = 0 := Nat.eq_zero_of_not_pos hm
    rw [spectralMaxEig_eq_zero_of_zero, Subsingleton.elim M 0, norm_zero]

/-- Weyl perturbation bound: `|spectralMaxEig hA - spectralMaxEig hB| ≤ ‖A - B‖`. -/
theorem abs_spectralMaxEig_sub_le_norm {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    |spectralMaxEig hA - spectralMaxEig hB| ≤ ‖A - B‖ := by
  by_cases hm : 0 < m
  · rw [spectralMaxEig_of_pos hA hm, spectralMaxEig_of_pos hB hm]
    exact hA.abs_eigenvalues₀_sub_le_norm hB ⟨0, by simpa using hm⟩
  · obtain rfl : m = 0 := Nat.eq_zero_of_not_pos hm; simp [Subsingleton.elim A B]

/-- Relative eigenvalue cutoff tolerance `10⁻¹²`. -/
noncomputable def relCutoffTol : ℝ := (10 : ℝ) ^ (-12 : ℤ)

/-- Definitional expansion of `relCutoffTol`. -/
theorem relCutoffTol_def : relCutoffTol = (10 : ℝ) ^ (-12 : ℤ) := rfl

/-- Positivity of `relCutoffTol`. -/
theorem relCutoffTol_pos : 0 < relCutoffTol := by rw [relCutoffTol_def]; norm_num

/-- `relCutoffTol < 1`. -/
theorem relCutoffTol_lt_one : relCutoffTol < 1 := by rw [relCutoffTol_def]; norm_num

/-- Numerical spectral cutoff threshold `τ(M) = 10⁻¹² · λ_max(M)`. -/
noncomputable def spectralCutoff {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) : ℝ := relCutoffTol * spectralMaxEig hM

/-- Definitional expansion of `spectralCutoff`. -/
theorem spectralCutoff_def {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian) :
    spectralCutoff hM = relCutoffTol * spectralMaxEig hM := rfl

/-- For a real positive semidefinite matrix `M`, `0 ≤ spectralCutoff hM`. -/
theorem spectralCutoff_nonneg_of_posSemidef {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosSemidef) : 0 ≤ spectralCutoff hM.isHermitian :=
  mul_nonneg relCutoffTol_pos.le (spectralMaxEig_nonneg_of_posSemidef hM)

/-- When `0 < spectralMaxEig hM`, `0 < spectralCutoff hM`. -/
theorem spectralCutoff_pos {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} {hM : M.IsHermitian}
    (hpos : 0 < spectralMaxEig hM) : 0 < spectralCutoff hM := mul_pos relCutoffTol_pos hpos

/-- When `0 < spectralMaxEig hM`, `spectralCutoff hM < spectralMaxEig hM`. -/
theorem spectralCutoff_lt_spectralMaxEig {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    {hM : M.IsHermitian} (hpos : 0 < spectralMaxEig hM) :
    spectralCutoff hM < spectralMaxEig hM := mul_lt_of_lt_one_left hpos relCutoffTol_lt_one

/-- Perturbation bound: `|spectralCutoff hA - spectralCutoff hB| ≤ relCutoffTol * ‖A - B‖`. -/
theorem abs_spectralCutoff_sub_le {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    |spectralCutoff hA - spectralCutoff hB| ≤ relCutoffTol * ‖A - B‖ := by
  rw [spectralCutoff_def, spectralCutoff_def, ← mul_sub, abs_mul, abs_of_pos relCutoffTol_pos]
  exact mul_le_mul_of_nonneg_left (abs_spectralMaxEig_sub_le_norm hA hB) relCutoffTol_pos.le

/-- Index set `{i : Fin m | spectralCutoff hM < hM.eigenvalues i}` above the cutoff `τ(M)`. -/
noncomputable def PosEigIdx {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian) :
    Set (Fin m) := {i : Fin m | spectralCutoff hM < hM.eigenvalues i}

/-- Definitional expansion of `PosEigIdx`. -/
theorem posEigIdx_def {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian) :
    PosEigIdx hM = {i : Fin m | spectralCutoff hM < hM.eigenvalues i} := rfl

/-- Membership characterization for `PosEigIdx`. -/
@[simp, grind =]
theorem mem_posEigIdx_iff {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} {hM : M.IsHermitian}
    {i : Fin m} : i ∈ PosEigIdx hM ↔ spectralCutoff hM < hM.eigenvalues i := Iff.rfl

/-- Finite type instance for `PosEigIdx hM`. -/
noncomputable instance instFintypePosEigIdx {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) : Fintype (PosEigIdx hM) := by
  classical
  exact Subtype.fintype _

/-- `PosEigIdx hM` is nonempty if and only if `0 < spectralMaxEig hM`. -/
theorem nonempty_posEigIdx_iff {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian) :
    Nonempty (PosEigIdx hM) ↔ 0 < spectralMaxEig hM := by
  refine ⟨fun ⟨⟨i, hi⟩⟩ ↦ ?_, fun hpos ↦ ?_⟩
  · have hlt : relCutoffTol * spectralMaxEig hM < spectralMaxEig hM :=
      (mem_posEigIdx_iff.mp hi).trans_le (eigenvalues_le_spectralMaxEig hM i)
    exact pos_of_mul_pos_right (show 0 < (1 - relCutoffTol) * spectralMaxEig hM by linarith)
      (sub_nonneg.mpr relCutoffTol_lt_one.le)
  · obtain ⟨i₀, hi₀⟩ := exists_eigenvalues_eq_spectralMaxEig hM (pos_of_spectralMaxEig_pos hpos)
    exact ⟨⟨i₀, mem_posEigIdx_iff.mpr (hi₀ ▸ spectralCutoff_lt_spectralMaxEig hpos)⟩⟩

/-- Numerical rank `posNumRank hM`, counting eigenvalues strictly above `spectralCutoff hM`. -/
noncomputable def posNumRank {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian) : ℕ :=
  Fintype.card (PosEigIdx hM)

/-- Definitional expansion of `posNumRank`. -/
theorem posNumRank_def {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian) :
    posNumRank hM = Fintype.card (PosEigIdx hM) := rfl

/-- `posNumRank hM` is at most the matrix dimension `m`. -/
theorem posNumRank_le_card {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian) :
    posNumRank hM ≤ m :=
  (posNumRank_def hM) ▸ (Fintype.card_le_of_injective Subtype.val
    Subtype.val_injective).trans_eq (Fintype.card_fin m)

/-- `0 < posNumRank hM` holds if and only if `0 < spectralMaxEig hM`. -/
theorem posNumRank_pos_iff {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian) :
    0 < posNumRank hM ↔ 0 < spectralMaxEig hM := by
  rw [posNumRank_def, Fintype.card_pos_iff, nonempty_posEigIdx_iff]

/-- If `0 < posNumRank hM`, then `0 < spectralMaxEig hM`. -/
theorem spectralMaxEig_pos_of_posNumRank_pos {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    {hM : M.IsHermitian} (hpos : 0 < posNumRank hM) : 0 < spectralMaxEig hM :=
  (posNumRank_pos_iff hM).mp hpos

/-- If `M` is PSD and every nonzero eigenvalue exceeds `spectralCutoff hM`,
then `posNumRank hM = M.rank`. -/
theorem posNumRank_eq_rank_of_posSemidef_of_gap {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosSemidef) (hgap : ∀ i : Fin m, hM.isHermitian.eigenvalues i = 0 ∨
      spectralCutoff hM.isHermitian < hM.isHermitian.eigenvalues i) :
    posNumRank hM.isHermitian = M.rank := by
  classical
  rw [posNumRank_def, hM.isHermitian.rank_eq_card_non_zero_eigs]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ ?_)
  rw [mem_posEigIdx_iff]
  exact ⟨fun hi ↦ by linarith [spectralCutoff_nonneg_of_posSemidef hM], (hgap i).resolve_left⟩

/-- Matrix `Q_+` whose columns are the orthonormal eigenvectors corresponding to `PosEigIdx hM`. -/
noncomputable def posEigCols {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian) :
    Matrix (Fin m) (PosEigIdx hM) ℝ :=
  (hM.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ).submatrix id Subtype.val

/-- Definitional expansion of `posEigCols`. -/
theorem posEigCols_def {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian) :
    posEigCols hM =
      (hM.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ).submatrix id Subtype.val := rfl

/-- Entrywise formula for `posEigCols`. -/
@[simp, grind =]
theorem posEigCols_apply {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian)
    (i : Fin m) (j : PosEigIdx hM) :
    posEigCols hM i j = (hM.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) i j.1 := rfl

/-- The columns of `Q_+ = posEigCols hM` are orthonormal: `Q_+ᵀ Q_+ = I`. -/
theorem posEigCols_transpose_mul_self {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) : (posEigCols hM)ᵀ * posEigCols hM = 1 := by
  have hunit : (hM.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ *
      (hM.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hM.eigenvectorUnitary
  ext i j
  have hij := congrFun (congrFun hunit i.1) j.1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, posEigCols_apply] at hij ⊢
  rw [hij]
  by_cases h : i = j
  · subst h; simp
  · have hne : i.1 ≠ j.1 := fun hval ↦ h (Subtype.ext hval); simp [h, hne]

/-- Left multiplication by `posEigCols hM` is injective. -/
theorem mulVec_posEigCols_injective {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian) :
    Function.Injective (posEigCols hM).mulVec := fun x y hxy ↦ by
  have h := congrArg (fun v ↦ (posEigCols hM)ᵀ *ᵥ v) hxy
  simpa only [Matrix.mulVec_mulVec, posEigCols_transpose_mul_self hM, Matrix.one_mulVec] using h

/-- Positive spectral part restriction `M_+ = Q_+ᵀ M Q_+`. -/
noncomputable def posSpectralPart {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) : Matrix (PosEigIdx hM) (PosEigIdx hM) ℝ :=
  (posEigCols hM)ᵀ * M * posEigCols hM

/-- Definitional expansion of `posSpectralPart`. -/
theorem posSpectralPart_def {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian) :
    posSpectralPart hM = (posEigCols hM)ᵀ * M * posEigCols hM := rfl

/-- `posSpectralPart hM` equals the diagonal matrix of retained eigenvalues `hM.eigenvalues j.1`. -/
theorem posSpectralPart_eq_diagonal {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) :
    posSpectralPart hM = Matrix.diagonal (fun j : PosEigIdx hM ↦ hM.eigenvalues j.1) := by
  have hdiag : (hM.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ * M *
      (hM.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) = Matrix.diagonal hM.eigenvalues := by
    simpa [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using
      hM.conjStarAlgAut_star_eigenvectorUnitary
  ext i j
  have hij := congrFun (congrFun hdiag i.1) j.1
  simp only [posSpectralPart_def, Matrix.mul_apply, Matrix.transpose_apply, posEigCols_apply,
    Finset.sum_mul] at hij ⊢
  rw [hij]
  by_cases h : i = j
  · subst h; simp
  · have hne : i.1 ≠ j.1 := fun hval ↦ h (Subtype.ext hval); simp [h, hne]

/-- `posSpectralPart hM` is symmetric (`IsHermitian`). -/
theorem isHermitian_posSpectralPart {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) : (posSpectralPart hM).IsHermitian :=
  posSpectralPart_eq_diagonal hM ▸ Matrix.isHermitian_diagonal _

/-- When `0 < spectralMaxEig hM`, `posSpectralPart hM` is positive definite. -/
theorem posDef_posSpectralPart {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} {hM : M.IsHermitian}
    (hpos : 0 < spectralMaxEig hM) : (posSpectralPart hM).PosDef := by
  rw [posSpectralPart_eq_diagonal, Matrix.posDef_diagonal_iff]
  exact fun j ↦ (spectralCutoff_pos hpos).trans (mem_posEigIdx_iff.mp j.2)

/-- Spectral condition number `κ(M_+)` of the positive spectral part restriction. -/
noncomputable def posPartCond {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian) : ℝ :=
  (posSpectralPart hM).l2CondNumber

/-- Definitional expansion of `posPartCond`. -/
theorem posPartCond_def {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian) :
    posPartCond hM = (posSpectralPart hM).l2CondNumber := rfl

/-- `posPartCond hM` is always nonnegative. -/
theorem posPartCond_nonneg {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian) :
    0 ≤ posPartCond hM := Matrix.l2CondNumber_nonneg _

/-- When `0 < spectralMaxEig hM`, `posPartCond hM = λ_max(M_+) / λ_min(M_+)`. -/
theorem posPartCond_eq_div {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} {hM : M.IsHermitian}
    (hpos : 0 < spectralMaxEig hM) :
    posPartCond hM =
      (isHermitian_posSpectralPart hM).eigenvalues₀
          ⟨0, Fintype.card_pos_iff.mpr ((nonempty_posEigIdx_iff hM).mpr hpos)⟩ /
        (isHermitian_posSpectralPart hM).eigenvalues₀
          ⟨posNumRank hM - 1, (posNumRank_def hM) ▸
            Nat.sub_lt ((posNumRank_pos_iff hM).mpr hpos) zero_lt_one⟩ := by
  let hMp := isHermitian_posSpectralPart hM
  have hne : Nonempty (PosEigIdx hM) := (nonempty_posEigIdx_iff hM).mpr hpos
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (PosEigIdx hM)))
  refine (posDef_posSpectralPart hpos).l2CondNumber_eq_div_of_isLeast_isGreatest ?_ ?_
  · rw [hMp.spectrum_real_eq_range_eigenvalues]
    refine ⟨⟨e ⟨posNumRank hM - 1, (posNumRank_def hM) ▸
      Nat.sub_lt ((posNumRank_pos_iff hM).mpr hpos) zero_lt_one⟩,
      by simp [Matrix.IsHermitian.eigenvalues, e]⟩, ?_⟩
    rintro _ ⟨j, rfl⟩; refine hMp.eigenvalues₀_antitone ?_
    change (e.symm j).1 ≤ posNumRank hM - 1; rw [posNumRank_def]
    exact Nat.le_sub_one_of_lt (e.symm j).2
  · rw [hMp.spectrum_real_eq_range_eigenvalues]
    exact ⟨⟨e ⟨0, Fintype.card_pos⟩, by simp [Matrix.IsHermitian.eigenvalues, e]⟩,
      by rintro _ ⟨j, rfl⟩; exact hMp.eigenvalues₀_antitone (Fin.zero_le _)⟩

/-- When `0 < spectralMaxEig hM`, `posPartCond hM = spectralMaxEig hM / inf' λ_j`. -/
theorem posPartCond_eq_spectralMaxEig_div_inf' {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    {hM : M.IsHermitian} (hpos : 0 < spectralMaxEig hM) :
    posPartCond hM = spectralMaxEig hM /
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ((nonempty_posEigIdx_iff hM).mpr hpos))
        (fun j : PosEigIdx hM ↦ hM.eigenvalues j.1) := by
  have hne : Nonempty (PosEigIdx hM) := (nonempty_posEigIdx_iff hM).mpr hpos
  obtain ⟨i₀, hi₀⟩ := exists_eigenvalues_eq_spectralMaxEig hM (pos_of_spectralMaxEig_pos hpos)
  have hspec : spectrum ℝ (posSpectralPart hM) =
      Set.range (fun j : PosEigIdx hM ↦ hM.eigenvalues j.1) := by
    rw [posSpectralPart_eq_diagonal, _root_.spectrum_diagonal]
  refine (posDef_posSpectralPart hpos).l2CondNumber_eq_div_of_isLeast_isGreatest ?_ ?_
  · rw [hspec]
    obtain ⟨jmin, -, hjmin⟩ := Finset.exists_mem_eq_inf'
      (Finset.univ_nonempty_iff.mpr hne) (fun j : PosEigIdx hM ↦ hM.eigenvalues j.1)
    exact ⟨⟨jmin, hjmin.symm⟩, by rintro _ ⟨j, rfl⟩; exact Finset.inf'_le _ (Finset.mem_univ j)⟩
  · rw [hspec]
    exact ⟨⟨⟨i₀, mem_posEigIdx_iff.mpr (hi₀ ▸ spectralCutoff_lt_spectralMaxEig hpos)⟩, hi₀⟩,
      by rintro _ ⟨j, rfl⟩; exact eigenvalues_le_spectralMaxEig hM j.1⟩

/-- When `0 < spectralMaxEig hM`, `1 ≤ posPartCond hM`. -/
theorem one_le_posPartCond {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} {hM : M.IsHermitian}
    (hpos : 0 < spectralMaxEig hM) : 1 ≤ posPartCond hM := by
  have : Nonempty (PosEigIdx hM) := (nonempty_posEigIdx_iff hM).mpr hpos
  exact Matrix.one_le_l2CondNumber (posDef_posSpectralPart hpos).isUnit

/-- When `0 < spectralMaxEig hM`, `0 < posPartCond hM`. -/
theorem posPartCond_pos {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} {hM : M.IsHermitian}
    (hpos : 0 < spectralMaxEig hM) : 0 < posPartCond hM :=
  zero_lt_one.trans_le (one_le_posPartCond hpos)

/-- When `posNumRank hM = 1`, `posPartCond hM = 1`. -/
theorem posPartCond_eq_one_of_rank_one {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    {hM : M.IsHermitian} (hrank : posNumRank hM = 1) : posPartCond hM = 1 := by
  have hpos := spectralMaxEig_pos_of_posNumRank_pos (hrank ▸ Nat.one_pos)
  have hsub : Subsingleton (PosEigIdx hM) :=
    Fintype.card_le_one_iff_subsingleton.mp ((posNumRank_def hM) ▸ hrank).le
  rw [posPartCond_eq_spectralMaxEig_div_inf' hpos]
  obtain ⟨j₀, hj₀⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty_iff.mpr ((nonempty_posEigIdx_iff hM).mpr hpos))
    (fun j : PosEigIdx hM ↦ hM.eigenvalues j.1)
  obtain ⟨i₁, hi₁⟩ := exists_eigenvalues_eq_spectralMaxEig hM (Fin.pos j₀.1)
  have heq : j₀ = ⟨i₁, mem_posEigIdx_iff.mpr (hi₁ ▸ spectralCutoff_lt_spectralMaxEig hpos)⟩ :=
    Subsingleton.elim _ _
  rw [hj₀.2, heq, hi₁, div_self hpos.ne']

/-! ### 2. Distinction from PSD-cone projection and `Fin 2` witness -/

private lemma symmFrobenius_posPart_toMatrix_of_posSemidef {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosSemidef) :
    let Ms := Matrix.SymmFrobenius.ofIsSymm M (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian)
    (ProperCone.psdCone (Fin m)).proj Ms = Ms.posPart ∧
      Ms.posPart = Ms ∧ Ms.posPart.toMatrix = M := by
  intro Ms
  have hmem : Ms ∈ ProperCone.psdCone (Fin m) := by
    rw [ProperCone.mem_psdCone_iff, Matrix.SymmFrobenius.toMatrix_ofIsSymm]; exact hM
  have hpos : Ms.posPart = Ms := by
    rw [Matrix.SymmFrobenius.posPart_def, Matrix.SymmFrobenius.absSymm_of_mem_psdCone hmem]; module
  exact ⟨ProperCone.psdCone_proj_eq_posPart Ms, hpos,
    by rw [hpos, Matrix.SymmFrobenius.toMatrix_ofIsSymm]⟩

/-- If `M` is PD with `0 < spectralMaxEig hM.isHermitian` and an eigenvalue `≤ spectralCutoff`,
then `posSpectralPart` has strictly smaller numerical rank and condition number than
`Matrix.SymmFrobenius.posPart`. -/
theorem posNumRank_lt_rank_and_posPartCond_lt_of_posDef {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef) (hpos : 0 < spectralMaxEig hM.isHermitian)
    (hsmall : ∃ i : Fin m, hM.isHermitian.eigenvalues i ≤ spectralCutoff hM.isHermitian) :
    let Ms := Matrix.SymmFrobenius.ofIsSymm M (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian)
    posNumRank hM.isHermitian < Ms.posPart.toMatrix.rank ∧
      posPartCond hM.isHermitian < Ms.posPart.toMatrix.l2CondNumber := by
  intro Ms
  obtain ⟨-, -, hmat⟩ := symmFrobenius_posPart_toMatrix_of_posSemidef hM.posSemidef
  rw [hmat]; obtain ⟨i_s, hi_s⟩ := hsmall
  have hrank : posNumRank hM.isHermitian < M.rank := by
    rw [posNumRank_def, hM.isHermitian.rank_eq_card_non_zero_eigs]
    refine Fintype.card_lt_of_injective_of_notMem
      (fun j : PosEigIdx hM.isHermitian ↦
        ⟨j.1, ((spectralCutoff_pos hpos).trans (mem_posEigIdx_iff.mp j.2)).ne'⟩)
      (fun a b h ↦ Subtype.ext (congrArg (fun x ↦ x.1) h))
      (b := ⟨i_s, (hM.eigenvalues_pos i_s).ne'⟩) ?_
    rintro ⟨⟨j, hj⟩, heq⟩
    have hj_eq : j = i_s := congrArg (fun x ↦ x.1) heq
    exact (mem_posEigIdx_iff.mp (hj_eq ▸ hj)).not_ge hi_s
  have hne_fin : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (Fin.pos i_s)
  obtain ⟨jmin, -, hjmin⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty_iff.mpr ((nonempty_posEigIdx_iff hM.isHermitian).mpr hpos))
    (fun j : PosEigIdx hM.isHermitian ↦ hM.isHermitian.eigenvalues j.1)
  obtain ⟨kmin, -, hkmin⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty (α := Fin m)) hM.isHermitian.eigenvalues
  have hmin_lt : hM.isHermitian.eigenvalues kmin < hM.isHermitian.eigenvalues jmin.1 :=
    calc hM.isHermitian.eigenvalues kmin
        = Finset.univ.inf' Finset.univ_nonempty hM.isHermitian.eigenvalues := hkmin.symm
      _ ≤ hM.isHermitian.eigenvalues i_s := Finset.inf'_le _ (Finset.mem_univ i_s)
      _ ≤ spectralCutoff hM.isHermitian := hi_s
      _ < hM.isHermitian.eigenvalues jmin.1 := mem_posEigIdx_iff.mp jmin.2
  refine ⟨hrank, ?_⟩
  rw [posPartCond_eq_spectralMaxEig_div_inf' hpos, hjmin,
    hM.l2CondNumber_eq_div_of_isLeast_isGreatest ?_
      (isGreatest_spectrum_spectralMaxEig hM.isHermitian (Fin.pos i_s))]
  · exact div_lt_div_of_pos_left hpos (hM.eigenvalues_pos kmin) hmin_lt
  · rw [hM.isHermitian.spectrum_real_eq_range_eigenvalues]
    exact ⟨⟨kmin, rfl⟩, by rintro _ ⟨i, rfl⟩; exact hkmin ▸ Finset.inf'_le _ (Finset.mem_univ i)⟩

/-- For an indefinite symmetric matrix with `0 < spectralMaxEig hM` and a negative eigenvalue,
`posSpectralPart hM` is PD, whereas `Matrix.SymmFrobenius.posPart` is singular. -/
theorem posDef_posSpectralPart_and_det_posPart_eq_zero_of_indefinite {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian) (hpos : 0 < spectralMaxEig hM)
    (hneg : ∃ i : Fin m, hM.eigenvalues i < 0) :
    let Ms := Matrix.SymmFrobenius.ofIsSymm M (Matrix.isHermitian_iff_isSymm.mp hM)
    (posSpectralPart hM).PosDef ∧ Ms.posPart.toMatrix.det = 0 ∧
      Ms.posPart.toMatrix.l2CondNumber = 0 := by
  classical
  open scoped MatrixOrder in
  intro Ms
  refine ⟨posDef_posSpectralPart hpos, ?_⟩
  obtain ⟨i_neg, hi_neg⟩ := hneg
  have hpos_cfc : Ms.posPart.toMatrix = cfc (fun x : ℝ ↦ max x 0) M := by
    have habs : Ms.absSymm.toMatrix = cfc (fun x : ℝ ↦ |x|) M := by
      rw [Matrix.SymmFrobenius.toMatrix_absSymm, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
        show CFC.sqrt (M * M) = CFC.abs M by rw [CFC.abs, Matrix.star_eq_conjTranspose, hM.eq],
        CFC.abs_eq_cfc_norm M hM.isSelfAdjoint]
      exact cfc_congr fun x _ ↦ Real.norm_eq_abs x
    rw [Matrix.SymmFrobenius.posPart_def, map_smul, map_add,
      Matrix.SymmFrobenius.toMatrix_ofIsSymm, habs]
    conv_lhs => arg 2; arg 1; rw [← cfc_id' ℝ M hM.isSelfAdjoint]
    rw [← cfc_add (a := M) (fun x : ℝ ↦ x) (fun x : ℝ ↦ |x|)
        (M.finite_real_spectrum.continuousOn _) (M.finite_real_spectrum.continuousOn _),
      ← cfc_smul (1 / 2 : ℝ) (fun x : ℝ ↦ x + |x|) M (M.finite_real_spectrum.continuousOn _)]
    refine cfc_congr fun x _ ↦ ?_
    simp only [smul_eq_mul]; rcases le_total x 0 with hx | hx
    · rw [max_eq_right hx, abs_of_nonpos hx]; ring
    · rw [max_eq_left hx, abs_of_nonneg hx]; ring
  have hdet0 : Ms.posPart.toMatrix.det = 0 := by
    rw [hpos_cfc]
    have hcfc_eig :
        Matrix.toEuclideanLin (cfc (fun x : ℝ ↦ max x 0) M) (hM.eigenvectorBasis i_neg) = 0 := by
      simpa [max_eq_right hi_neg.le] using
        Matrix.IsHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul hM
          (fun x : ℝ ↦ max x 0) (hM.toEuclideanLin_eigenvectorBasis i_neg)
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨⇑(hM.eigenvectorBasis i_neg),
      fun h0 ↦ hM.eigenvectorBasis.orthonormal.ne_zero i_neg (WithLp.ofLp_injective 2 h0),
      by simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp hcfc_eig⟩
  exact ⟨hdet0, Matrix.l2CondNumber_eq_zero_of_det_eq_zero hdet0⟩

private lemma multiset_eigenvalues_diagonal {m : ℕ} (d : Fin m → ℝ)
    (hM : (Matrix.diagonal d).IsHermitian) :
    Multiset.map hM.eigenvalues Finset.univ.val = Multiset.map d Finset.univ.val := by
  apply Multiset.map_injective (RCLike.ofReal_injective (K := ℝ))
  rw [Multiset.map_map, ← hM.roots_charpoly_eq_eigenvalues, Matrix.charpoly_diagonal,
    Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦
      Polynomial.X_sub_C_ne_zero (d i))]
  simp [Function.comp_def]

/-- For a diagonal Hermitian matrix with entries `≤ 1` and `d i₀ = 1`, `spectralMaxEig hM = 1`. -/
theorem spectralMaxEig_diagonal_eq_one {m : ℕ} (hm : 0 < m) {d : Fin m → ℝ}
    (hM : (Matrix.diagonal d).IsHermitian) (hle : ∀ i, d i ≤ 1) (i₀ : Fin m)
    (hi₀ : d i₀ = 1) : spectralMaxEig hM = 1 := by
  have h1 := isGreatest_spectrum_spectralMaxEig hM hm
  rw [_root_.spectrum_diagonal] at h1
  exact h1.unique ⟨⟨i₀, hi₀⟩, by rintro _ ⟨i, rfl⟩; exact hle i⟩

private lemma posNumRank_diagonal {m : ℕ} (d : Fin m → ℝ)
    (hM : (Matrix.diagonal d).IsHermitian) :
    posNumRank hM = (Finset.univ.filter fun i : Fin m ↦ spectralCutoff hM < d i).card := by
  classical
  rw [posNumRank_def, Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_posEigIdx_iff),
    Fintype.card_subtype]
  simpa only [Multiset.filter_map, Multiset.card_map, Finset.card_def, Finset.filter_val,
    Function.comp_def] using
    congrArg (fun s ↦ Multiset.card (Multiset.filter (fun x ↦ spectralCutoff hM < x) s))
      (multiset_eigenvalues_diagonal d hM)

private lemma posPartCond_diagonal {m : ℕ} {d : Fin m → ℝ}
    {hM : (Matrix.diagonal d).IsHermitian} (hpos : 0 < spectralMaxEig hM) {μ L : ℝ}
    (hmin : IsLeast {x : ℝ | ∃ i : Fin m, spectralCutoff hM < d i ∧ d i = x} μ)
    (hmax : IsGreatest {x : ℝ | ∃ i : Fin m, spectralCutoff hM < d i ∧ d i = x} L) :
    posPartCond hM = L / μ := by
  have hset : Set.range (fun j : PosEigIdx hM ↦ hM.eigenvalues j.1) =
      {x : ℝ | ∃ i : Fin m, spectralCutoff hM < d i ∧ d i = x} := by
    have hmult := multiset_eigenvalues_diagonal d hM
    ext x; constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      obtain ⟨j, -, hj⟩ := Multiset.mem_map.mp
        (hmult ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ i))
      exact ⟨j, hj ▸ mem_posEigIdx_iff.mp hi, hj⟩
    · rintro ⟨j, hj_lt, rfl⟩
      obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp
        (hmult.symm ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ j))
      exact ⟨⟨i, mem_posEigIdx_iff.mpr (hi.symm ▸ hj_lt)⟩, hi⟩
  have hspec : spectrum ℝ (posSpectralPart hM) =
      {x : ℝ | ∃ i : Fin m, spectralCutoff hM < d i ∧ d i = x} := by
    rw [posSpectralPart_eq_diagonal, _root_.spectrum_diagonal, hset]
  exact (posDef_posSpectralPart hpos).l2CondNumber_eq_div_of_isLeast_isGreatest
    (hspec ▸ hmin) (hspec ▸ hmax)

/-- Numerical rank of a diagonal Hermitian matrix with `spectralMaxEig hM = 1`. -/
theorem posNumRank_diagonal_of_max_one {m : ℕ} {d : Fin m → ℝ}
    {hM : (Matrix.diagonal d).IsHermitian} (hmax : spectralMaxEig hM = 1) {s : Finset (Fin m)}
    (hs : Finset.univ.filter (fun i : Fin m ↦ (10 : ℝ) ^ (-12 : ℤ) < d i) = s) :
    posNumRank hM = s.card := by
  rw [posNumRank_diagonal d hM, spectralCutoff_def, hmax, mul_one, relCutoffTol_def, hs]

/-- Positive-part condition number `1 / μ` of a diagonal Hermitian matrix with
`spectralMaxEig hM = 1` and minimum retained eigenvalue `μ > 10⁻¹²`. -/
theorem posPartCond_diagonal_of_max_one {m : ℕ} {d : Fin m → ℝ}
    {hM : (Matrix.diagonal d).IsHermitian} (hmax : spectralMaxEig hM = 1) {μ : ℝ}
    (hμ : (10 : ℝ) ^ (-12 : ℤ) < μ)
    (hbnd : ∀ i : Fin m, (10 : ℝ) ^ (-12 : ℤ) < d i → μ ≤ d i ∧ d i ≤ 1)
    (iMin iMax : Fin m) (hiMin : d iMin = μ) (hiMax : d iMax = 1) :
    posPartCond hM = 1 / μ := by
  have hcut : spectralCutoff hM = (10 : ℝ) ^ (-12 : ℤ) := by
    rw [spectralCutoff_def, hmax, mul_one, relCutoffTol_def]
  refine posPartCond_diagonal (hmax.symm ▸ one_pos)
    ⟨⟨iMin, by rw [hcut, hiMin]; exact hμ, hiMin⟩,
      by rintro _ ⟨i, hi, rfl⟩; exact (hbnd i (hcut ▸ hi)).1⟩
    ⟨⟨iMax, by rw [hcut, hiMax]; norm_num, hiMax⟩,
      by rintro _ ⟨i, hi, rfl⟩; exact (hbnd i (hcut ▸ hi)).2⟩

/-- Concrete `Fin 2` separation witness (`coap.tex`, `\ref{sec:positive-parts}`): for
`M = diag(1, 10⁻¹³)`, `posSpectralPart` restricts to `posNumRank = 1`, `posPartCond = 1`,
whereas `Matrix.SymmFrobenius.posPart` retains `rank = 2`, `l2CondNumber = 10¹³`. -/
theorem posSpectralPart_vs_symmFrobenius_posPart_finTwo :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (10 : ℝ) ^ (-13 : ℤ)]
    let hM : M.IsHermitian := Matrix.isHermitian_diagonal _
    let Ms : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.ofIsSymm M hM.isSymm
    (ProperCone.psdCone (Fin 2)).proj Ms = Ms.posPart ∧
      Ms.posPart = Ms ∧ Ms.posPart.toMatrix = M ∧
      posNumRank hM = 1 ∧ posPartCond hM = 1 ∧
      Ms.posPart.toMatrix.rank = 2 ∧ Ms.posPart.toMatrix.l2CondNumber = (10 : ℝ) ^ (13 : ℕ) ∧
      posNumRank hM < Ms.posPart.toMatrix.rank ∧
      posPartCond hM < Ms.posPart.toMatrix.l2CondNumber := by
  dsimp only
  set d : Fin 2 → ℝ := ![1, (10 : ℝ) ^ (-13 : ℤ)]
  set M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal d
  have hM : M.IsHermitian := Matrix.isHermitian_diagonal _
  set Ms : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.ofIsSymm M hM.isSymm
  have hM_pd : M.PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num [d]
  obtain ⟨hproj, hpos, hmat⟩ := symmFrobenius_posPart_toMatrix_of_posSemidef hM_pd.posSemidef
  have hmax : spectralMaxEig hM = 1 :=
    spectralMaxEig_diagonal_eq_one (by decide) hM (fun i ↦ by fin_cases i <;> norm_num [d]) 0 rfl
  have hrank_num : posNumRank hM = 1 := by
    refine (posNumRank_diagonal_of_max_one hmax (s := {0}) ?_).trans (Finset.card_singleton 0)
    ext i; fin_cases i <;> simp [d] <;> norm_num
  have hcond_num : posPartCond hM = 1 := posPartCond_eq_one_of_rank_one hrank_num
  have hrank_M : M.rank = 2 := by
    rw [Matrix.rank_diagonal, Fintype.card_subtype,
      show (Finset.univ.filter fun i : Fin 2 ↦ d i ≠ 0) = Finset.univ by
        ext i; fin_cases i <;> norm_num [d], Finset.card_univ, Fintype.card_fin]
  have hcond_M : M.l2CondNumber = (10 : ℝ) ^ (13 : ℕ) := by
    rw [hM_pd.l2CondNumber_eq_div_of_isLeast_isGreatest
      (by rw [_root_.spectrum_diagonal]; refine ⟨⟨1, rfl⟩, ?_⟩
          rintro _ ⟨i, rfl⟩; fin_cases i <;> norm_num [d])
      (by rw [_root_.spectrum_diagonal]; refine ⟨⟨0, rfl⟩, ?_⟩
          rintro _ ⟨i, rfl⟩; fin_cases i <;> norm_num [d])]
    simp [d]
  exact ⟨hproj, hpos, hmat, hrank_num, hcond_num, hmat ▸ hrank_M, hmat ▸ hcond_M,
    by rw [hmat, hrank_num, hrank_M]; decide, by rw [hmat, hcond_num, hcond_M]; norm_num⟩

/-! ### 3. Spectral subspace stability (Golub--Van Loan Thm. 8.1.10) -/

/-- Positive spectral subspace of `M` selected by `(τ(M), ∞)` in `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def posSpectralSubspace {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
  Module.End.pointSpectralSubspace (Matrix.toEuclideanLin M) (Set.Ioi (spectralCutoff hM))

/-- Definitional expansion of `posSpectralSubspace`. -/
theorem posSpectralSubspace_def {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian) :
    posSpectralSubspace hM =
      Module.End.pointSpectralSubspace (Matrix.toEuclideanLin M) (Set.Ioi (spectralCutoff hM)) :=
  rfl

/-- The dimension of `posSpectralSubspace hM` equals `posNumRank hM`. -/
theorem finrank_posSpectralSubspace {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian) :
    Module.finrank ℝ (posSpectralSubspace hM) = posNumRank hM := by
  classical
  have hsymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  have heig0 : hsymm.eigenvalues finrank_euclideanSpace = hM.eigenvalues₀ := rfl
  rw [posSpectralSubspace_def,
    hsymm.finrank_pointSpectralSubspace finrank_euclideanSpace (Set.Ioi (spectralCutoff hM)),
    heig0, posNumRank_def, ← Nat.card_eq_fintype_card (α := PosEigIdx hM), Nat.card_coe_set_eq]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
  refine Set.ncard_congr (fun k _ ↦ e k) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
    fun i hi ↦ ⟨e.symm i, ?_, e.apply_symm_apply i⟩
  · simp only [Set.mem_ofPred_eq, Set.mem_Ioi, mem_posEigIdx_iff] at hk ⊢
    change spectralCutoff hM < hM.eigenvalues₀ (e.symm (e k)); rwa [e.symm_apply_apply]
  · simp only [Set.mem_ofPred_eq, Set.mem_Ioi, mem_posEigIdx_iff] at hi ⊢
    simpa [Matrix.IsHermitian.eigenvalues, e] using hi

/-- `posSpectralSubspace hM` equals the column range of `posEigCols hM` in
`EuclideanSpace ℝ (Fin m)`. -/
theorem posSpectralSubspace_eq_range_posEigCols {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) :
    posSpectralSubspace hM = LinearMap.range (posEigCols hM).toEuclideanLin := by
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · rintro _ ⟨y, rfl⟩
    let b := EuclideanSpace.basisFun (PosEigIdx hM) ℝ
    rw [← b.toBasis.sum_repr y, map_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_; rw [map_smul]; refine Submodule.smul_mem _ _ ?_
    have hcol : (posEigCols hM).toEuclideanLin (b.toBasis j) = hM.eigenvectorBasis j.1 := by
      apply WithLp.ofLp_injective 2; ext i
      simp only [b, Matrix.toLpLin_apply, OrthonormalBasis.coe_toBasis,
        EuclideanSpace.basisFun_apply, PiLp.ofLp_single, Matrix.mulVec_single,
        MulOpposite.op_one, one_smul, Matrix.col_apply, posEigCols_apply,
        Matrix.IsHermitian.eigenvectorUnitary_apply]
    rw [hcol, posSpectralSubspace_def]
    exact Module.End.eigenspace_le_pointSpectralSubspace (mem_posEigIdx_iff.mp j.2)
      (Module.End.mem_eigenspace_iff.mpr (hM.toEuclideanLin_eigenvectorBasis j.1))
  · have hinj : Function.Injective (posEigCols hM).toEuclideanLin := fun x y hxy ↦
      WithLp.ofLp_injective 2 (mulVec_posEigCols_injective hM (congrArg WithLp.ofLp hxy))
    rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace,
      finrank_posSpectralSubspace, posNumRank_def]

/-- The orthogonal projection onto `posSpectralSubspace hM` is the operator of `Q_+ Q_+ᵀ`. -/
theorem starProjection_posSpectralSubspace {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) :
    (posSpectralSubspace hM).starProjection =
      Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (posEigCols hM * (posEigCols hM)ᵀ) := by
  let U := posSpectralSubspace hM
  let Q := posEigCols hM
  let P := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (Q * Qᵀ)
  have hQ_range := posSpectralSubspace_eq_range_posEigCols hM
  have hmul_toLin : ∀ (A : Matrix (Fin m) (PosEigIdx hM) ℝ)
      (B : Matrix (PosEigIdx hM) (Fin m) ℝ) (v : EuclideanSpace ℝ (Fin m)),
      (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := fun A B v ↦
    WithLp.ofLp_injective 2 (Matrix.mulVec_mulVec v.ofLp A B).symm
  have hPU : ∀ u ∈ U, P u = u := by
    rintro u hu
    change u ∈ posSpectralSubspace hM at hu
    rw [hQ_range] at hu; obtain ⟨y, rfl⟩ := hu
    change (Q * Qᵀ).toEuclideanLin (Q.toEuclideanLin y) = Q.toEuclideanLin y
    rw [hmul_toLin, show Qᵀ.toEuclideanLin (Q.toEuclideanLin y) = y from
      WithLp.ofLp_injective 2 (by
        change Qᵀ *ᵥ (Q *ᵥ y.ofLp) = y.ofLp
        rw [Matrix.mulVec_mulVec, posEigCols_transpose_mul_self hM, Matrix.one_mulVec])]
  have hPUperp : ∀ w ∈ Uᗮ, P w = 0 := by
    intro w hw
    have hmemU : Q.toEuclideanLin (Qᵀ.toEuclideanLin w) ∈ U := by
      change (posEigCols hM).toEuclideanLin (Qᵀ.toEuclideanLin w) ∈ posSpectralSubspace hM
      rw [hQ_range]; exact ⟨Qᵀ.toEuclideanLin w, rfl⟩
    have hQTw : Qᵀ.toEuclideanLin w = 0 := by
      have hinner : ⟪Q.toEuclideanLin (Qᵀ.toEuclideanLin w), w⟫_ℝ = 0 :=
        Submodule.inner_right_of_mem_orthogonal hmemU hw
      have hadj : ⟪Q.toEuclideanLin (Qᵀ.toEuclideanLin w), w⟫_ℝ =
          ⟪Qᵀ.toEuclideanLin w, Qᵀ.toEuclideanLin w⟫_ℝ := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial Q,
          Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
      exact inner_self_eq_zero.mp (hadj.symm.trans hinner)
    change (Q * Qᵀ).toEuclideanLin w = 0; rw [hmul_toLin, hQTw, map_zero]
  ext1 x
  conv_rhs =>
    rw [← add_sub_cancel (U.starProjection x) x, map_add, hPU _ (U.starProjection_apply_mem x),
      hPUperp _ (U.sub_starProjection_mem_orthogonal x), add_zero]

private lemma spectralCutoff_eigenvalues₀_iff_of_gap {m : ℕ} {M Mhat : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) (hMhat : Mhat.IsHermitian) {μLo μHi : ℝ}
    (hgap : ∀ i : Fin m, hM.eigenvalues i ≤ μLo ∨ μHi ≤ hM.eigenvalues i)
    (hcutLo : μLo < spectralCutoff hM) (hcutHi : spectralCutoff hM < μHi)
    (hpert : (1 + relCutoffTol) * ‖Mhat - M‖ <
      min (spectralCutoff hM - μLo) (μHi - spectralCutoff hM))
    (k : Fin (Fintype.card (Fin m))) :
    (spectralCutoff hMhat < hMhat.eigenvalues₀ k ↔ spectralCutoff hM < hM.eigenvalues₀ k) ∧
      (hMhat.eigenvalues₀ k ≤ spectralCutoff hMhat →
        hMhat.eigenvalues₀ k ≤ μLo + ‖Mhat - M‖) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
  have hweyl := hM.abs_eigenvalues₀_sub_le_norm hMhat k
  rw [norm_sub_rev] at hweyl; obtain ⟨hweylLo, hweylHi⟩ := abs_le.mp hweyl
  have hcut_diff := abs_spectralCutoff_sub_le hM hMhat
  rw [norm_sub_rev] at hcut_diff; obtain ⟨hcut_dLo, hcut_dHi⟩ := abs_le.mp hcut_diff
  have hsplit : hM.eigenvalues₀ k ≤ μLo ∨ μHi ≤ hM.eigenvalues₀ k := by
    simpa [Matrix.IsHermitian.eigenvalues, e] using hgap (e k)
  have hpertLo : ‖Mhat - M‖ + relCutoffTol * ‖Mhat - M‖ < spectralCutoff hM - μLo := by
    have := lt_of_lt_of_le hpert (min_le_left _ _); linarith
  have hpertHi : ‖Mhat - M‖ + relCutoffTol * ‖Mhat - M‖ < μHi - spectralCutoff hM := by
    have := lt_of_lt_of_le hpert (min_le_right _ _); linarith
  rcases hsplit with hkLo | hkHi
  · have hhat_le : hMhat.eigenvalues₀ k ≤ μLo + ‖Mhat - M‖ := by linarith
    have hhat_lt : hMhat.eigenvalues₀ k < spectralCutoff hMhat := by linarith
    exact ⟨iff_of_false hhat_lt.not_gt (by linarith), fun _ ↦ hhat_le⟩
  · have hhat_gt : spectralCutoff hMhat < hMhat.eigenvalues₀ k := by linarith
    exact ⟨iff_of_true hhat_gt (by linarith), fun hle ↦ False.elim (hle.not_gt hhat_gt)⟩

/-- Perturbation stability of `posNumRank` (`sec:positive-parts`, `sec:tolerance`). -/
theorem posNumRank_eq_of_spectralGap_of_norm_sub_lt {m : ℕ} {M Mhat : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) (hMhat : Mhat.IsHermitian) {μLo μHi : ℝ}
    (hgap : ∀ i : Fin m, hM.eigenvalues i ≤ μLo ∨ μHi ≤ hM.eigenvalues i)
    (hcutLo : μLo < spectralCutoff hM) (hcutHi : spectralCutoff hM < μHi)
    (hpert : (1 + relCutoffTol) * ‖Mhat - M‖ <
      min (spectralCutoff hM - μLo) (μHi - spectralCutoff hM)) :
    posNumRank hMhat = posNumRank hM := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
  have hcard (N : Matrix (Fin m) (Fin m) ℝ) (hN : N.IsHermitian) :
      Fintype.card (PosEigIdx hN) =
        Fintype.card {k : Fin (Fintype.card (Fin m)) // spectralCutoff hN < hN.eigenvalues₀ k} :=
    Fintype.card_congr (e.symm.subtypeEquiv fun i ↦ by
      simp [mem_posEigIdx_iff, Matrix.IsHermitian.eigenvalues, e])
  rw [posNumRank_def, posNumRank_def, hcard Mhat hMhat, hcard M hM]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun k ↦
    (spectralCutoff_eigenvalues₀_iff_of_gap hM hMhat hgap hcutLo hcutHi hpert k).1)

/-- **Spectral subspace stability (Golub--Van Loan Thm. 8.1.10 bridge)**:
`(μHi - μLo - ‖Mhat - M‖) * ‖P_+(M) - P_+(Mhat)‖ ≤ ‖Mhat - M‖`. -/
theorem mul_norm_sub_starProjection_posSpectralSubspace_le {m : ℕ}
    {M Mhat : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian) (hMhat : Mhat.IsHermitian)
    {μLo μHi : ℝ} (hgap : ∀ i : Fin m, hM.eigenvalues i ≤ μLo ∨ μHi ≤ hM.eigenvalues i)
    (hcutLo : μLo < spectralCutoff hM) (hcutHi : spectralCutoff hM < μHi)
    (hpert : (1 + relCutoffTol) * ‖Mhat - M‖ <
      min (spectralCutoff hM - μLo) (μHi - spectralCutoff hM)) :
    posNumRank hMhat = posNumRank hM ∧
      (μHi - μLo - ‖Mhat - M‖) *
        ‖(posSpectralSubspace hM).starProjection - (posSpectralSubspace hMhat).starProjection‖ ≤
        ‖Mhat - M‖ := by
  have hrank_num := posNumRank_eq_of_spectralGap_of_norm_sub_lt hM hMhat hgap hcutLo hcutHi hpert
  refine ⟨hrank_num, ?_⟩
  let A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) M
  let B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Mhat
  let Al : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) := A
  let Bl : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) := B
  have hAl_eq : Al = Matrix.toEuclideanLin M := Matrix.coe_toEuclideanCLM_eq_toEuclideanLin M
  have hBl_eq : Bl = Matrix.toEuclideanLin Mhat :=
    Matrix.coe_toEuclideanCLM_eq_toEuclideanLin Mhat
  have hA_symm : Al.IsSymmetric := hAl_eq ▸ Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  have hB_symm : Bl.IsSymmetric := hBl_eq ▸ Matrix.isSymmetric_toEuclideanLin_iff.mpr hMhat
  have hrank :
      Module.finrank ℝ (Module.End.pointSpectralSubspace Al (Set.Ioi (spectralCutoff hM))) =
      Module.finrank ℝ (Module.End.pointSpectralSubspace Bl (Set.Ioi (spectralCutoff hMhat))) := by
    rw [hAl_eq, hBl_eq]; change Module.finrank ℝ (posSpectralSubspace hM) =
      Module.finrank ℝ (posSpectralSubspace hMhat)
    rw [finrank_posSpectralSubspace, finrank_posSpectralSubspace, hrank_num]
  have hA_in : Module.End.PointSpectrumIn Al
      (Module.End.pointSpectralSubspace Al (Set.Ioi (spectralCutoff hM)))
      (Set.Icc μHi (spectralMaxEig hM)) := by
    refine Module.End.pointSpectrumIn_iff.mpr fun x hx hx0 μ hxEig ↦ ?_
    have hμ_in : μ ∈ Set.Ioi (spectralCutoff hM) :=
      (Module.End.pointSpectrumIn_iff_restrictedPointSpectrum_subset.mp
        (Module.End.pointSpectrumIn_pointSpectralSubspace Al _))
        (Module.End.mem_restrictedPointSpectrum hx hx0 hxEig)
    have hμ_spec : μ ∈ spectrum ℝ M := by
      rw [← Matrix.spectrum_toLpLin 2, ← hAl_eq]
      exact (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr hxEig, hx0⟩).mem_spectrum
    obtain ⟨i, rfl⟩ := hM.spectrum_real_eq_range_eigenvalues ▸ hμ_spec
    exact ⟨(hgap i).resolve_left (fun hle ↦ by linarith [Set.mem_Ioi.mp hμ_in]),
      eigenvalues_le_spectralMaxEig hM i⟩
  have hB_out : Module.End.PointSpectrumIn Bl
      (Module.End.pointSpectralSubspace Bl (Set.Ioi (spectralCutoff hMhat)))ᗮ
      (Set.Ioo (μHi - (μHi - μLo - ‖Mhat - M‖))
        (spectralMaxEig hM + (μHi - μLo - ‖Mhat - M‖)))ᶜ := by
    rw [hB_symm.orthogonal_pointSpectralSubspace]
    refine Module.End.pointSpectrumIn_iff.mpr fun x hx hx0 ν hxEig ↦ ?_
    have hν_compl : ν ∈ (Set.Ioi (spectralCutoff hMhat))ᶜ :=
      (Module.End.pointSpectrumIn_iff_restrictedPointSpectrum_subset.mp
        (Module.End.pointSpectrumIn_pointSpectralSubspace Bl _))
        (Module.End.mem_restrictedPointSpectrum hx hx0 hxEig)
    have hν_spec : ν ∈ spectrum ℝ Mhat := by
      rw [← Matrix.spectrum_toLpLin 2, ← hBl_eq]
      exact (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr hxEig, hx0⟩).mem_spectrum
    obtain ⟨i, rfl⟩ := hMhat.spectrum_real_eq_range_eigenvalues ▸ hν_spec
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
    have hle_eig0 : hMhat.eigenvalues₀ (e.symm i) ≤ spectralCutoff hMhat := by
      simpa [Matrix.IsHermitian.eigenvalues, e] using not_lt.mp hν_compl
    have hbound : hMhat.eigenvalues i ≤ μLo + ‖Mhat - M‖ := by
      simpa [Matrix.IsHermitian.eigenvalues, e] using
        (spectralCutoff_eigenvalues₀_iff_of_gap hM hMhat hgap hcutLo hcutHi hpert
          (e.symm i)).2 hle_eig0
    rw [Set.mem_compl_iff, Set.mem_Ioo, not_and_or, not_lt, not_lt]
    exact Or.inl (by linarith)
  have hdk := Module.End.mul_norm_sub_starProjection_pointSpectralSubspace_le
    A B hA_symm hB_symm hrank ⟨hA_in, hB_out⟩
  have hBA_norm : ‖B - A‖ = ‖Mhat - M‖ := by
    rw [show B - A = Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (Mhat - M) from
      (map_sub _ Mhat M).symm, Matrix.l2_opNorm_toEuclideanCLM]
  change (μHi - μLo - ‖Mhat - M‖) *
      ‖(Module.End.pointSpectralSubspace Al (Set.Ioi (spectralCutoff hM))).starProjection -
        (Module.End.pointSpectralSubspace Bl (Set.Ioi (spectralCutoff hMhat))).starProjection‖ ≤
    ‖B - A‖ at hdk
  rw [hAl_eq, hBl_eq, hBA_norm] at hdk
  simpa only [posSpectralSubspace_def] using hdk

/-- Matrix-projector corollary of `mul_norm_sub_starProjection_posSpectralSubspace_le`. -/
theorem mul_norm_sub_posEigCols_mul_transpose_le {m : ℕ}
    {M Mhat : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian) (hMhat : Mhat.IsHermitian)
    {μLo μHi : ℝ} (hgap : ∀ i : Fin m, hM.eigenvalues i ≤ μLo ∨ μHi ≤ hM.eigenvalues i)
    (hcutLo : μLo < spectralCutoff hM) (hcutHi : spectralCutoff hM < μHi)
    (hpert : (1 + relCutoffTol) * ‖Mhat - M‖ <
      min (spectralCutoff hM - μLo) (μHi - spectralCutoff hM)) :
    (μHi - μLo - ‖Mhat - M‖) *
        ‖posEigCols hM * (posEigCols hM)ᵀ - posEigCols hMhat * (posEigCols hMhat)ᵀ‖ ≤
        ‖Mhat - M‖ := by
  have h := (mul_norm_sub_starProjection_posSpectralSubspace_le hM hMhat hgap hcutLo hcutHi hpert).2
  rwa [starProjection_posSpectralSubspace hM, starProjection_posSpectralSubspace hMhat,
    ← map_sub, Matrix.l2_opNorm_toEuclideanCLM] at h

/-! ### 4. Numerical ranks and strict complementarity -/

private lemma posSemidef_ker_add_eq_inf {ι : Type*} [Fintype ι] {X S : Matrix ι ι ℝ}
    (hX : X.PosSemidef) (hS : S.PosSemidef) :
    LinearMap.ker (X + S).mulVecLin = LinearMap.ker X.mulVecLin ⊓ LinearMap.ker S.mulVecLin := by
  ext x
  rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.mem_ker,
    Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
    ← (hX.add hS).dotProduct_mulVec_zero_iff, ← hX.dotProduct_mulVec_zero_iff,
    ← hS.dotProduct_mulVec_zero_iff, star_trivial, Matrix.add_mulVec, dotProduct_add]
  exact add_eq_zero_iff_of_nonneg
    (by simpa only [star_trivial] using hX.dotProduct_mulVec_nonneg x)
    (by simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg x)

/-- For real PSD matrices `X` and `S` with `X * S = 0`, `X.rank + S.rank = (X + S).rank`. -/
theorem posSemidef_rank_add_rank_eq_rank_add_of_mul_eq_zero {ι : Type*} [Fintype ι]
    {X S : Matrix ι ι ℝ} (hX : X.PosSemidef) (hS : S.PosSemidef) (hXS : X * S = 0) :
    X.rank + S.rank = (X + S).rank := by
  have hSX : S * X = 0 := (Matrix.PosSemidef.mul_eq_zero_comm hX hS).mp hXS
  have hrange_le : LinearMap.range X.mulVecLin ≤ LinearMap.ker S.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      hSX, Matrix.zero_mulVec]
  have hcompl : IsCompl (LinearMap.ker X.mulVecLin) (LinearMap.range X.mulVecLin) := by
    simpa only [hX.isHermitian.eq] using
      Matrix.isCompl_ker_mulVecLin_range_mulVecLin_conjTranspose X
  have hker_sup : LinearMap.ker X.mulVecLin ⊔ LinearMap.ker S.mulVecLin = ⊤ :=
    eq_top_iff.mpr (hcompl.codisjoint.eq_top ▸ sup_le_sup_left hrange_le _)
  have hfin := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.ker X.mulVecLin) (LinearMap.ker S.mulVecLin)
  rw [hker_sup, ← posSemidef_ker_add_eq_inf hX hS, finrank_top,
    Module.finrank_fintype_fun_eq_card] at hfin
  have hX_rn := X.mulVecLin.finrank_range_add_finrank_ker
  have hS_rn := S.mulVecLin.finrank_range_add_finrank_ker
  have hXS_rn := (X + S).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at hX_rn hS_rn hXS_rn
  change X.rank + Module.finrank ℝ (LinearMap.ker X.mulVecLin) = Fintype.card ι at hX_rn
  change S.rank + Module.finrank ℝ (LinearMap.ker S.mulVecLin) = Fintype.card ι at hS_rn
  change (X + S).rank + Module.finrank ℝ (LinearMap.ker (X + S).mulVecLin) =
    Fintype.card ι at hXS_rn
  omega

/-- For real PSD matrices `X` and `S` with `X * S = 0`, `X.rank + S.rank ≤ Fintype.card ι`. -/
theorem posSemidef_rank_add_rank_le_of_mul_eq_zero {ι : Type*} [Fintype ι]
    {X S : Matrix ι ι ℝ} (hX : X.PosSemidef) (hS : S.PosSemidef) (hXS : X * S = 0) :
    X.rank + S.rank ≤ Fintype.card ι :=
  (posSemidef_rank_add_rank_eq_rank_add_of_mul_eq_zero hX hS hXS) ▸
    Matrix.rank_le_card_height (X + S)

/-- **Exact PSD strict complementarity rank theorem**: for real PSD `X, S` with `X * S = 0`,
`X.rank + S.rank = Fintype.card ι ↔ (X + S).PosDef`. -/
theorem posSemidef_rank_add_rank_eq_card_iff_posDef {ι : Type*} [Fintype ι]
    {X S : Matrix ι ι ℝ} (hX : X.PosSemidef) (hS : S.PosSemidef) (hXS : X * S = 0) :
    X.rank + S.rank = Fintype.card ι ↔ (X + S).PosDef := by
  rw [posSemidef_rank_add_rank_eq_rank_add_of_mul_eq_zero hX hS hXS,
    (hX.add hS).posDef_iff_mulVec_injective, ← Matrix.coe_mulVecLin,
    ← LinearMap.ker_eq_bot (f := (X + S).mulVecLin), ← Submodule.finrank_eq_zero]
  have hrn := (X + S).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at hrn
  change (X + S).rank + Module.finrank ℝ (LinearMap.ker (X + S).mulVecLin) =
    Fintype.card ι at hrn
  omega

/-- Numerical strict complementarity diagnostic (`eq:numerical-sc`):
`posNumRank hX + posNumRank hS = m`. -/
def IsNumStrictComp {m : ℕ} {X S : Matrix (Fin m) (Fin m) ℝ}
    (hX : X.IsHermitian) (hS : S.IsHermitian) : Prop :=
  posNumRank hX + posNumRank hS = m

/-- Definitional expansion of `IsNumStrictComp`. -/
theorem isNumStrictComp_def {m : ℕ} {X S : Matrix (Fin m) (Fin m) ℝ}
    (hX : X.IsHermitian) (hS : S.IsHermitian) :
    IsNumStrictComp hX hS ↔ posNumRank hX + posNumRank hS = m := Iff.rfl

/-- Equivalence characterization of `IsNumStrictComp`. -/
@[simp, grind =]
theorem isNumStrictComp_iff {m : ℕ} {X S : Matrix (Fin m) (Fin m) ℝ}
    {hX : X.IsHermitian} {hS : S.IsHermitian} :
    IsNumStrictComp hX hS ↔ posNumRank hX + posNumRank hS = m := Iff.rfl

/-- Symmetry of `IsNumStrictComp` in the primal and dual matrices. -/
theorem isNumStrictComp_comm {m : ℕ} {X S : Matrix (Fin m) (Fin m) ℝ}
    {hX : X.IsHermitian} {hS : S.IsHermitian} :
    IsNumStrictComp hX hS ↔ IsNumStrictComp hS hX := by
  rw [isNumStrictComp_iff, isNumStrictComp_iff, add_comm]

/-- If `(X, S)` is an exact complementary PSD pair with `(X + S).PosDef` and all nonzero
eigenvalues of `X` and `S` exceed their cutoffs, then `IsNumStrictComp` holds. -/
theorem isNumStrictComp_of_posDef_of_gap {m : ℕ} {X S : Matrix (Fin m) (Fin m) ℝ}
    (hX : X.PosSemidef) (hS : S.PosSemidef) (hXS : X * S = 0) (hPos : (X + S).PosDef)
    (hgapX : ∀ i : Fin m, hX.isHermitian.eigenvalues i = 0 ∨
      spectralCutoff hX.isHermitian < hX.isHermitian.eigenvalues i)
    (hgapS : ∀ i : Fin m, hS.isHermitian.eigenvalues i = 0 ∨
      spectralCutoff hS.isHermitian < hS.isHermitian.eigenvalues i) :
    IsNumStrictComp hX.isHermitian hS.isHermitian := by
  rw [isNumStrictComp_iff, posNumRank_eq_rank_of_posSemidef_of_gap hX hgapX,
    posNumRank_eq_rank_of_posSemidef_of_gap hS hgapS]
  exact ((posSemidef_rank_add_rank_eq_card_iff_posDef hX hS hXS).mpr hPos).trans
    (Fintype.card_fin m)

/-- Perturbation stability of `IsNumStrictComp` under spectral gaps around cutoffs. -/
theorem isNumStrictComp_iff_of_spectralGap_of_norm_sub_lt {m : ℕ}
    {X Xhat S Shat : Matrix (Fin m) (Fin m) ℝ} (hX : X.IsHermitian) (hXhat : Xhat.IsHermitian)
    (hS : S.IsHermitian) (hShat : Shat.IsHermitian) {μLoX μHiX μLoS μHiS : ℝ}
    (hgapX : ∀ i : Fin m, hX.eigenvalues i ≤ μLoX ∨ μHiX ≤ hX.eigenvalues i)
    (hcutLoX : μLoX < spectralCutoff hX) (hcutHiX : spectralCutoff hX < μHiX)
    (hpertX : (1 + relCutoffTol) * ‖Xhat - X‖ <
      min (spectralCutoff hX - μLoX) (μHiX - spectralCutoff hX))
    (hgapS : ∀ i : Fin m, hS.eigenvalues i ≤ μLoS ∨ μHiS ≤ hS.eigenvalues i)
    (hcutLoS : μLoS < spectralCutoff hS) (hcutHiS : spectralCutoff hS < μHiS)
    (hpertS : (1 + relCutoffTol) * ‖Shat - S‖ <
      min (spectralCutoff hS - μLoS) (μHiS - spectralCutoff hS)) :
    IsNumStrictComp hXhat hShat ↔ IsNumStrictComp hX hS := by
  rw [isNumStrictComp_iff, isNumStrictComp_iff,
    posNumRank_eq_of_spectralGap_of_norm_sub_lt hX hXhat hgapX hcutLoX hcutHiX hpertX,
    posNumRank_eq_of_spectralGap_of_norm_sub_lt hS hShat hgapS hcutLoS hcutHiS hpertS]

/-- Concrete `Fin 2` tolerance-sensitivity witness (`sec:tolerance`): a perturbation `X_approx`
within `10⁻¹¹ < 10⁻⁶` of `X = diag(1, 0)` raises `posNumRank` from `1` to `2` and destroys
`IsNumStrictComp` against `S = diag(0, 1)`. -/
theorem numRank_tolerance_sensitivity_finTwo :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
    let Xapprox : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (10 : ℝ) ^ (-11 : ℤ)]
    let hX : X.IsHermitian := Matrix.isHermitian_diagonal _
    let hS : S.IsHermitian := Matrix.isHermitian_diagonal _
    let hXa : Xapprox.IsHermitian := Matrix.isHermitian_diagonal _
    X.PosSemidef ∧ S.PosSemidef ∧ X * S = 0 ∧ (X + S).PosDef ∧
      ‖Xapprox - X‖ = (10 : ℝ) ^ (-11 : ℤ) ∧ ‖Xapprox - X‖ < (10 : ℝ) ^ (-6 : ℤ) ∧
      posNumRank hX = 1 ∧ posNumRank hXa = 2 ∧
      IsNumStrictComp hX hS ∧ ¬ IsNumStrictComp hXa hS := by
  dsimp only
  set dX : Fin 2 → ℝ := ![1, 0]
  set dS : Fin 2 → ℝ := ![0, 1]
  set dXa : Fin 2 → ℝ := ![1, (10 : ℝ) ^ (-11 : ℤ)]
  set X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal dX
  set S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal dS
  set Xapprox : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal dXa
  have hX : X.IsHermitian := Matrix.isHermitian_diagonal _
  have hS : S.IsHermitian := Matrix.isHermitian_diagonal _
  have hXa : Xapprox.IsHermitian := Matrix.isHermitian_diagonal _
  have hX_psd : X.PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num [dX]
  have hS_psd : S.PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num [dS]
  have hXS : X * S = 0 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp [dX, dS]
  have hXpS : (X + S).PosDef := by
    have hsum : X + S = Matrix.diagonal fun i ↦ dX i + dS i := Matrix.diagonal_add dX dS
    rw [hsum, Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num [dX, dS]
  have hdiff_norm : ‖Xapprox - X‖ = (10 : ℝ) ^ (-11 : ℤ) := by
    have hdiff : Xapprox - X = Matrix.diagonal ![0, (10 : ℝ) ^ (-11 : ℤ)] := by
      have hsub : Xapprox - X = Matrix.diagonal fun i ↦ dXa i - dX i := Matrix.diagonal_sub dXa dX
      rw [hsub]; congr 1; ext i; fin_cases i <;> norm_num [dXa, dX]
    rw [hdiff, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_)
      (by simpa using norm_le_pi_norm ![0, (10 : ℝ) ^ (-11 : ℤ)] 1)
    fin_cases i <;> norm_num
  have hmaxX : spectralMaxEig hX = 1 :=
    spectralMaxEig_diagonal_eq_one (by decide) hX (fun i ↦ by fin_cases i <;> norm_num [dX]) 0 rfl
  have hmaxS : spectralMaxEig hS = 1 :=
    spectralMaxEig_diagonal_eq_one (by decide) hS (fun i ↦ by fin_cases i <;> norm_num [dS]) 1 rfl
  have hmaxXa : spectralMaxEig hXa = 1 :=
    spectralMaxEig_diagonal_eq_one (by decide) hXa (fun i ↦ by fin_cases i <;> norm_num [dXa]) 0 rfl
  have hrankX : posNumRank hX = 1 := by
    refine (posNumRank_diagonal_of_max_one hmaxX (s := {0}) ?_).trans (Finset.card_singleton 0)
    ext i; fin_cases i
    · simp [dX]; norm_num
    · simp [dX]
  have hrankS : posNumRank hS = 1 := by
    refine (posNumRank_diagonal_of_max_one hmaxS (s := {1}) ?_).trans (Finset.card_singleton 1)
    ext i; fin_cases i
    · simp [dS]
    · simp [dS]; norm_num
  have hrankXa : posNumRank hXa = 2 := by
    refine (posNumRank_diagonal_of_max_one hmaxXa (s := Finset.univ) ?_).trans ?_
    · ext i; fin_cases i <;> simp [dXa] <;> norm_num
    · simp
  exact ⟨hX_psd, hS_psd, hXS, hXpS, hdiff_norm, by rw [hdiff_norm]; norm_num, hrankX, hrankXa,
    by rw [isNumStrictComp_iff, hrankX, hrankS],
    by rw [isNumStrictComp_iff, hrankXa, hrankS]; decide⟩

end Papers.arxiv_2610_17261
