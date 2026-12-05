module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuan Liu and Jianliang Qian, "High-order
   WENO-based semi-implicit Newton-type fast sweeping methods for static Hamilton-Jacobi equations",
   arXiv:2608.01304 (v1), https://arxiv.org/abs/2608.01304. Dedicated to the public domain
   (2026) under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2608_01304.LineNewtonJacobian

/-!
# Line-Wise Alternating Gauss–Seidel Newton-Type Fast Sweeping Algorithms

Formalization of Section 3.2 (`\label{alg:column}`, `\label{alg:row}`, `\label{alg:columnrow}`) and
the symmetry observation of Section 4.1 (`\label{2d_static_eikonal_1}`) of Yuan Liu and Jianliang
Qian, *High-order WENO-based semi-implicit Newton-type fast sweeping methods for static
Hamilton-Jacobi equations* (`arXiv:2608.01304v1`): single-column/row Gauss–Seidel Newton updates
with outflow boundary extrapolation, forward/backward sweeps, Algorithms 1–3, multi-step iterates
and stopping criteria, exact transpose duality, steady-state fixed-point characterizations, $O(M N)$
Thomas flop bounds, and `4 × 4` generalized Eikonal witnesses.

## Main declarations

* `Papers.arxiv_2608_01304.colNewtonStep_zero`, `Papers.arxiv_2608_01304.rowNewtonStep_zero`,
  `Papers.arxiv_2608_01304.colNewtonStep_eq_self_iff`,
  `Papers.arxiv_2608_01304.rowNewtonStep_eq_self_iff`.
* `Papers.arxiv_2608_01304.transposeHam`, `Papers.arxiv_2608_01304.norm_transposeGrid`,
  `Papers.arxiv_2608_01304.colSweepResidualVec`, `Papers.arxiv_2608_01304.colSweepDerivU`,
  `Papers.arxiv_2608_01304.colSweepResidualVec_apply_eq_lfResidual2D`,
  `Papers.arxiv_2608_01304.updateSingleColumn`,
  `Papers.arxiv_2608_01304.updateSingleColumn_apply_of_ne`,
  `Papers.arxiv_2608_01304.updateSingleColumn_eq_self_of_colResidualVec_eq_zero`,
  `Papers.arxiv_2608_01304.updateSingleColumn_eq_self_iff`,
  `Papers.arxiv_2608_01304.applyOuterColBoundaries`,
  `Papers.arxiv_2608_01304.applyOuterColBoundaries_eq_applyAllRowBoundaryExtrap`.
* `Papers.arxiv_2608_01304.rowSweepResidualVec`, `Papers.arxiv_2608_01304.rowSweepDerivV`,
  `Papers.arxiv_2608_01304.rowSweepResidualVec_apply_eq_lfResidual2D`,
  `Papers.arxiv_2608_01304.updateSingleRow`,
  `Papers.arxiv_2608_01304.updateSingleRow_apply_of_ne`,
  `Papers.arxiv_2608_01304.updateSingleRow_eq_transpose_updateSingleColumn`,
  `Papers.arxiv_2608_01304.updateSingleRow_eq_self_of_rowResidualVec_eq_zero`,
  `Papers.arxiv_2608_01304.updateSingleRow_eq_self_iff`,
  `Papers.arxiv_2608_01304.applyOuterRowBoundaries`,
  `Papers.arxiv_2608_01304.applyOuterRowBoundaries_eq_applyAllColBoundaryExtrap`.
* `Papers.arxiv_2608_01304.colForwardSweep`, `Papers.arxiv_2608_01304.colBackwardSweep`,
  `Papers.arxiv_2608_01304.alg1ColSweepIter`, `Papers.arxiv_2608_01304.rowForwardSweep`,
  `Papers.arxiv_2608_01304.rowBackwardSweep`,
  `Papers.arxiv_2608_01304.rowForwardSweep_eq_transpose_colForwardSweep`,
  `Papers.arxiv_2608_01304.rowBackwardSweep_eq_transpose_colBackwardSweep`,
  `Papers.arxiv_2608_01304.alg2RowSweepIter`,
  `Papers.arxiv_2608_01304.alg2RowSweepIter_eq_transpose_alg1ColSweepIter`,
  `Papers.arxiv_2608_01304.alg2RowSweepIter_eq_rowBackward_rowForward`,
  `Papers.arxiv_2608_01304.alg3ColRowSweepIter`,
  `Papers.arxiv_2608_01304.alg3ColRowSweepIter_eq_four_sweeps`,
  `Papers.arxiv_2608_01304.alg1Iterates`, `Papers.arxiv_2608_01304.alg2Iterates`,
  `Papers.arxiv_2608_01304.alg3Iterates`, `Papers.arxiv_2608_01304.IsSweepStoppedAt`.
* `Papers.arxiv_2608_01304.alg2Iterates_eq_transpose_alg1Iterates`,
  `Papers.arxiv_2608_01304.alg2RowSweepIter_iterate_eq_transpose_of_symm`,
  `Papers.arxiv_2608_01304.norm_alg2Iterates_succ_sub_eq_of_symm`,
  `Papers.arxiv_2608_01304.isSweepStoppedAt_alg2Iterates_iff_of_symm`,
  `Papers.arxiv_2608_01304.norm_alg2Iterates_sub_eq_of_symm`.
* `Papers.arxiv_2608_01304.IsDiscreteSteadyState`,
  `Papers.arxiv_2608_01304.isDiscreteSteadyState_transposeGrid_iff`,
  `Papers.arxiv_2608_01304.IsDiscreteSteadyState.colForwardSweep_eq`,
  `Papers.arxiv_2608_01304.IsDiscreteSteadyState.colBackwardSweep_eq`,
  `Papers.arxiv_2608_01304.IsDiscreteSteadyState.rowForwardSweep_eq`,
  `Papers.arxiv_2608_01304.IsDiscreteSteadyState.rowBackwardSweep_eq`,
  `Papers.arxiv_2608_01304.IsDiscreteSteadyState.alg1ColSweepIter_eq`,
  `Papers.arxiv_2608_01304.IsDiscreteSteadyState.alg2RowSweepIter_eq`,
  `Papers.arxiv_2608_01304.IsDiscreteSteadyState.alg3ColRowSweepIter_eq`,
  `Papers.arxiv_2608_01304.IsDiscreteSteadyState.alg1Iterates_eq`,
  `Papers.arxiv_2608_01304.IsDiscreteSteadyState.alg2Iterates_eq`,
  `Papers.arxiv_2608_01304.IsDiscreteSteadyState.alg3Iterates_eq`,
  `Papers.arxiv_2608_01304.colForwardSweep_eq_self_iff`,
  `Papers.arxiv_2608_01304.rowForwardSweep_eq_self_iff`,
  `Papers.arxiv_2608_01304.isDiscreteSteadyState_iff_colForward_and_rowForward`,
  `Papers.arxiv_2608_01304.regEikonal_sweeping_steadyState_iff`.
* `Papers.arxiv_2608_01304.alg1FlopCount`, `Papers.arxiv_2608_01304.alg2FlopCount`,
  `Papers.arxiv_2608_01304.alg3FlopCount`, `Papers.arxiv_2608_01304.alg1FlopCount_swap`,
  `Papers.arxiv_2608_01304.alg1FlopCount_le`, `Papers.arxiv_2608_01304.alg2FlopCount_le`,
  `Papers.arxiv_2608_01304.alg3FlopCount_le`.
* `Papers.arxiv_2608_01304.sweepingAlgorithms_anisotropic_fin4_witness`,
  `Papers.arxiv_2608_01304.sweepingAlgorithms_isotropic_symm_fin4_witness`.

## Source correspondence

`report_staticHJ_arxiv.tex` (Sections 3.2 and 4.1):
* `\label{alg:column}` (lines 328–345): `updateSingleColumn`, `applyOuterColBoundaries`,
  `colForwardSweep`, `colBackwardSweep`, `alg1ColSweepIter`, `alg1Iterates`, `alg1FlopCount`.
* `\label{alg:row}` (lines 348–365): `updateSingleRow`, `applyOuterRowBoundaries`,
  `rowForwardSweep`, `rowBackwardSweep`, `alg2RowSweepIter`,
  `alg2RowSweepIter_eq_rowBackward_rowForward`, `alg2Iterates`, `alg2FlopCount`.
* `\label{alg:columnrow}` (lines 375–404): `alg3ColRowSweepIter`,
  `alg3ColRowSweepIter_eq_four_sweeps`, `alg3Iterates`, `alg3FlopCount`.
* Stopping criterion (line 558) and `\label{2d_static_eikonal_1}` symmetry (lines 564–572):
  `IsSweepStoppedAt`, `alg2RowSweepIter_eq_transpose_alg1ColSweepIter`,
  `alg2RowSweepIter_iterate_eq_transpose_of_symm`, `isSweepStoppedAt_alg2Iterates_iff_of_symm`,
  `norm_alg2Iterates_sub_eq_of_symm`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2608_01304

/-! ### 1. Zero-RHS Thomas Solve and Line-Wise Newton Fixed-Point Characterizations -/

section LineFixedPoints

private lemma thomasForwardRhs_zero_rhs {n : ℕ} (a : Fin n → ℝ) (b c : Fin (n - 1) → ℝ) :
    Matrix.thomasForwardRhs a b c 0 = 0 := by
  suffices ∀ (m : ℕ) (i : Fin n), i.1 = m → Matrix.thomasForwardRhs a b c 0 i = 0 from
    funext fun i ↦ this i.1 i rfl
  intro m; induction m with
  | zero =>
      intro i hi; have : NeZero n := ⟨Nat.ne_zero_of_lt i.isLt⟩
      have hi0 : i = 0 := Fin.ext hi; rw [hi0, Matrix.thomasForwardRhs_zero]; rfl
  | succ k ih =>
      intro i hi; have hk1 : k + 1 < n := hi ▸ i.isLt
      have hi_eq : i = ⟨(⟨k, by omega⟩ : Fin (n - 1)).1 + 1, by omega⟩ := Fin.ext hi
      rw [hi_eq, Matrix.thomasForwardRhs_succ, ih ⟨k, by omega⟩ rfl]; simp

private lemma thomasBackSubst_zero_rhs {n : ℕ} (a : Fin n → ℝ) (b c : Fin (n - 1) → ℝ) :
    Matrix.thomasBackSubst a b c 0 = 0 := by
  suffices ∀ (r : ℕ) (i : Fin n), n - 1 - i.1 = r → Matrix.thomasBackSubst a b c 0 i = 0 from
    funext fun i ↦ this (n - 1 - i.1) i rfl
  intro r; induction r with
  | zero =>
      intro i hi; have : NeZero n := ⟨Nat.ne_zero_of_lt i.isLt⟩
      have hlast : i = ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hlast, Matrix.thomasBackSubst_last]; simp
  | succ m ih =>
      intro i hi; have hlt : i.1 < n - 1 := by omega
      have hi_eq : i = ⟨(⟨i.1, hlt⟩ : Fin (n - 1)).1, by omega⟩ := Fin.ext rfl
      rw [hi_eq, Matrix.thomasBackSubst_step, ih ⟨i.1 + 1, by omega⟩ (by dsimp; omega)]; simp

private lemma thomasSolve_zero_rhs {n : ℕ} (a : Fin n → ℝ) (b c : Fin (n - 1) → ℝ) :
    Matrix.thomasSolve a b c 0 = 0 := by
  rw [Matrix.thomasSolve_def, thomasForwardRhs_zero_rhs, thomasBackSubst_zero_rhs]

/-- Zero residual leaves a column unchanged under `colNewtonStep`. -/
@[simp] theorem colNewtonStep_zero (M : ℕ) (αx αy Δx Δy : ℝ) (Hu Tcol : Fin (M - 2) → ℝ) :
    colNewtonStep M αx αy Δx Δy Hu Tcol 0 = Tcol := by
  rw [colNewtonStep_def, thomasSolve_zero_rhs, sub_zero]

/-- Zero residual leaves a row unchanged under `rowNewtonStep`. -/
@[simp] theorem rowNewtonStep_zero (N : ℕ) (αx αy Δx Δy : ℝ) (Hv Trow : Fin (N - 2) → ℝ) :
    rowNewtonStep N αx αy Δx Δy Hv Trow 0 = Trow := by
  rw [rowNewtonStep_def, thomasSolve_zero_rhs, sub_zero]

/-- Fixed-point characterization of `colNewtonStep` under strict row diagonal dominance. -/
theorem colNewtonStep_eq_self_iff {M : ℕ} {αx αy Δx Δy : ℝ} {Hu : Fin (M - 2) → ℝ}
    (hM : 3 ≤ M) (hΔx : 0 < Δx) (hΔy : 0 < Δy) (hαy : 0 < αy) (hHu : ∀ k, |Hu k| ≤ αx)
    (Tcol Fvec : Fin (M - 2) → ℝ) :
    colNewtonStep M αx αy Δx Δy Hu Tcol Fvec = Tcol ↔ Fvec = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact colNewtonStep_zero M αx αy Δx Δy Hu Tcol⟩
  have hmul := colNewtonJacobian_mulVec_sub_colNewtonStep hM hΔx hΔy hαy hHu Tcol Fvec
  rw [h, sub_self, Matrix.mulVec_zero] at hmul; exact hmul.symm

/-- Fixed-point characterization of `rowNewtonStep` under strict row diagonal dominance. -/
theorem rowNewtonStep_eq_self_iff {N : ℕ} {αx αy Δx Δy : ℝ} {Hv : Fin (N - 2) → ℝ}
    (hN : 3 ≤ N) (hΔx : 0 < Δx) (hΔy : 0 < Δy) (hαx : 0 < αx) (hHv : ∀ k, |Hv k| ≤ αy)
    (Trow Fvec : Fin (N - 2) → ℝ) :
    rowNewtonStep N αx αy Δx Δy Hv Trow Fvec = Trow ↔ Fvec = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact rowNewtonStep_zero N αx αy Δx Δy Hv Trow⟩
  have hmul := rowNewtonJacobian_mulVec_sub_rowNewtonStep hN hΔx hΔy hαx hHv Trow Fvec
  rw [h, sub_self, Matrix.mulVec_zero] at hmul; exact hmul.symm

end LineFixedPoints

/-! ### 2. Single-Column and Single-Row Gauss–Seidel Updates and Boundary Steps -/

section SingleLineUpdates

/-- Grid-and-momentum transpose of `G : Fin M → Fin N → ℝ → ℝ → ℝ`, swapping `(i, j)` to `(j, i)`
and `(u, v)` to `(v, u)`. -/
def transposeHam {M N : ℕ} (G : Fin M → Fin N → ℝ → ℝ → ℝ) :
    Fin N → Fin M → ℝ → ℝ → ℝ := fun j i v u ↦ G i j u v
lemma transposeHam_def {M N : ℕ} (G : Fin M → Fin N → ℝ → ℝ → ℝ) :
    transposeHam G = fun j i v u ↦ G i j u v := rfl
@[simp, grind =] lemma transposeHam_apply {M N : ℕ} (G : Fin M → Fin N → ℝ → ℝ → ℝ)
    (j : Fin N) (i : Fin M) (v u : ℝ) : transposeHam G j i v u = G i j u v := rfl
@[simp] lemma transposeHam_transposeHam {M N : ℕ} (G : Fin M → Fin N → ℝ → ℝ → ℝ) :
    transposeHam (transposeHam G) = G := rfl

private lemma norm_transposeGrid_le {M N : ℕ} (G : Fin M → Fin N → ℝ) : ‖transposeGrid G‖ ≤ ‖G‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg G)).mpr fun j ↦
    (pi_norm_le_iff_of_nonneg (norm_nonneg G)).mpr fun i ↦ by
      rw [transposeGrid_apply]; exact (norm_le_pi_norm (G i) j).trans (norm_le_pi_norm G i)

/-- Sup-norm isometry of `transposeGrid` on `Fin M → Fin N → ℝ`. -/
@[simp] theorem norm_transposeGrid {M N : ℕ} (G : Fin M → Fin N → ℝ) :
    ‖transposeGrid G‖ = ‖G‖ :=
  le_antisymm (norm_transposeGrid_le G)
    (by simpa only [transposeGrid_transposeGrid] using norm_transposeGrid_le (transposeGrid G))

section ColResDef
variable {M N : ℕ} (H : Fin M → Fin N → ℝ → ℝ → ℝ) (αx αy Δx Δy : ℝ)
  (f : Fin M → Fin N → ℝ) (hM : 3 ≤ M) (T : Fin M → Fin N → ℝ) (k : Fin (N - 2))

/-- Interior column residual vector $\mathbf{F}_j(\mathbf{T}_j)$ at column `j = ⟨k.1 + 1, _⟩`. -/
noncomputable def colSweepResidualVec : Fin (M - 2) → ℝ :=
  colResidualVec (fun r ↦ H ⟨r.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩) αx αy Δx Δy
    (T ⟨0, by omega⟩ ⟨k.1 + 1, by omega⟩) (T ⟨M - 1, by omega⟩ ⟨k.1 + 1, by omega⟩)
    (fun r ↦ T ⟨r.1 + 1, by omega⟩ ⟨k.1, by omega⟩)
    (fun r ↦ T ⟨r.1 + 1, by omega⟩ ⟨k.1 + 2, by omega⟩)
    (fun r ↦ f ⟨r.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩) (extractColumn T ⟨k.1 + 1, by omega⟩)
lemma colSweepResidualVec_def : colSweepResidualVec H αx αy Δx Δy f hM T k =
    colResidualVec (fun r ↦ H ⟨r.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩) αx αy Δx Δy
      (T ⟨0, by omega⟩ ⟨k.1 + 1, by omega⟩) (T ⟨M - 1, by omega⟩ ⟨k.1 + 1, by omega⟩)
      (fun r ↦ T ⟨r.1 + 1, by omega⟩ ⟨k.1, by omega⟩)
      (fun r ↦ T ⟨r.1 + 1, by omega⟩ ⟨k.1 + 2, by omega⟩)
      (fun r ↦ f ⟨r.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩)
      (extractColumn T ⟨k.1 + 1, by omega⟩) := rfl
@[simp, grind =] lemma colSweepResidualVec_apply (r : Fin (M - 2)) :
    colSweepResidualVec H αx αy Δx Δy f hM T k r =
      colResidualComponent (H ⟨r.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩) αx αy Δx Δy
        (f ⟨r.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩) (T ⟨r.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩)
        (colNeighborLeft (T ⟨0, by omega⟩ ⟨k.1 + 1, by omega⟩)
          (extractColumn T ⟨k.1 + 1, by omega⟩) r)
        (colNeighborRight (T ⟨M - 1, by omega⟩ ⟨k.1 + 1, by omega⟩)
          (extractColumn T ⟨k.1 + 1, by omega⟩) r)
        (T ⟨r.1 + 1, by omega⟩ ⟨k.1, by omega⟩) (T ⟨r.1 + 1, by omega⟩ ⟨k.1 + 2, by omega⟩) := by
  rw [colSweepResidualVec_def, colResidualVec_apply, extractColumn_apply]
end ColResDef

/-- Componentwise identity between `colSweepResidualVec` and `lfResidual2D` (`Δx ≠ 0`, `Δy ≠ 0`).
-/
theorem colSweepResidualVec_apply_eq_lfResidual2D {M N : ℕ}
    (H : Fin M → Fin N → ℝ → ℝ → ℝ) (αx αy : ℝ) {Δx Δy : ℝ} (hΔx : Δx ≠ 0) (hΔy : Δy ≠ 0)
    (f : Fin M → Fin N → ℝ) (hM : 3 ≤ M) (T : Fin M → Fin N → ℝ)
    (k : Fin (N - 2)) (r : Fin (M - 2)) :
    colSweepResidualVec H αx αy Δx Δy f hM T k r =
      lfResidual2D H αx αy Δx Δy T f ⟨r.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩
        (Nat.succ_pos _) (by have := r.isLt; dsimp; omega)
        (Nat.succ_pos _) (by have := k.isLt; dsimp; omega) := by
  rw [colSweepResidualVec_def]
  exact colResidualVec_apply_eq_lfResidual2D H αx αy hΔx hΔy T f hM ⟨k.1 + 1, by omega⟩
    (Nat.succ_pos _) (by have := k.isLt; dsimp; omega) r

section ColDerivDef
variable {M N : ℕ} (HuGrid : Fin M → Fin N → ℝ → ℝ → ℝ) (Δx Δy : ℝ)
  (T : Fin M → Fin N → ℝ) (k : Fin (N - 2))

/-- Central-slope evaluation of $(\partial H / \partial u)_{i,j}$ along column `k`.
-/
noncomputable def colSweepDerivU : Fin (M - 2) → ℝ :=
  fun r ↦ HuGrid ⟨r.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩
    ((T ⟨r.1 + 2, by omega⟩ ⟨k.1 + 1, by omega⟩ -
      T ⟨r.1, by omega⟩ ⟨k.1 + 1, by omega⟩) / (2 * Δx))
    ((T ⟨r.1 + 1, by omega⟩ ⟨k.1 + 2, by omega⟩ -
      T ⟨r.1 + 1, by omega⟩ ⟨k.1, by omega⟩) / (2 * Δy))
lemma colSweepDerivU_def : colSweepDerivU HuGrid Δx Δy T k =
    fun r ↦ HuGrid ⟨r.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩
      ((T ⟨r.1 + 2, by omega⟩ ⟨k.1 + 1, by omega⟩ -
        T ⟨r.1, by omega⟩ ⟨k.1 + 1, by omega⟩) / (2 * Δx))
      ((T ⟨r.1 + 1, by omega⟩ ⟨k.1 + 2, by omega⟩ -
        T ⟨r.1 + 1, by omega⟩ ⟨k.1, by omega⟩) / (2 * Δy)) := rfl
@[simp, grind =] lemma colSweepDerivU_apply (r : Fin (M - 2)) :
    colSweepDerivU HuGrid Δx Δy T k r =
      HuGrid ⟨r.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩
        ((T ⟨r.1 + 2, by omega⟩ ⟨k.1 + 1, by omega⟩ -
          T ⟨r.1, by omega⟩ ⟨k.1 + 1, by omega⟩) / (2 * Δx))
        ((T ⟨r.1 + 1, by omega⟩ ⟨k.1 + 2, by omega⟩ -
          T ⟨r.1 + 1, by omega⟩ ⟨k.1, by omega⟩) / (2 * Δy)) := rfl
end ColDerivDef

section UpdateColDef
variable {M N : ℕ} (H HuGrid : Fin M → Fin N → ℝ → ℝ → ℝ) (αx αy Δx Δy : ℝ)
  (f : Fin M → Fin N → ℝ) (hM : 3 ≤ M) (T : Fin M → Fin N → ℝ) (k : Fin (N - 2))

/-- Single-column Gauss–Seidel Newton update followed by endpoint boundary extrapolation. -/
noncomputable def updateSingleColumn : Fin M → Fin N → ℝ :=
  let j : Fin N := ⟨k.1 + 1, by omega⟩
  let TcolNew := colNewtonStep M αx αy Δx Δy (colSweepDerivU HuGrid Δx Δy T k)
    (extractColumn T j) (colSweepResidualVec H αx αy Δx Δy f hM T k)
  applyColEndsExtrap hM (replaceColumn T j TcolNew) j
lemma updateSingleColumn_def : updateSingleColumn H HuGrid αx αy Δx Δy f hM T k =
    applyColEndsExtrap hM (replaceColumn T ⟨k.1 + 1, by omega⟩
      (colNewtonStep M αx αy Δx Δy (colSweepDerivU HuGrid Δx Δy T k)
        (extractColumn T ⟨k.1 + 1, by omega⟩)
        (colSweepResidualVec H αx αy Δx Δy f hM T k))) ⟨k.1 + 1, by omega⟩ := rfl

/-- `updateSingleColumn` at `k` leaves every other column `col ≠ ⟨k.1 + 1, _⟩` untouched. -/
theorem updateSingleColumn_apply_of_ne (i : Fin M) {col : Fin N}
    (hcol : col ≠ ⟨k.1 + 1, by omega⟩) :
    updateSingleColumn H HuGrid αx αy Δx Δy f hM T k i col = T i col := by
  rw [updateSingleColumn_def, applyColEndsExtrap_def, replaceColumn_def]; simp [hcol]

@[simp] theorem extractColumn_updateSingleColumn_self :
    extractColumn (updateSingleColumn H HuGrid αx αy Δx Δy f hM T k) ⟨k.1 + 1, by omega⟩ =
      colNewtonStep M αx αy Δx Δy (colSweepDerivU HuGrid Δx Δy T k)
        (extractColumn T ⟨k.1 + 1, by omega⟩) (colSweepResidualVec H αx αy Δx Δy f hM T k) := by
  rw [updateSingleColumn_def, extractColumn_applyColEndsExtrap, extractColumn_replaceColumn]
end UpdateColDef

private lemma applyColEndsExtrap_eq_self_iff {M N : ℕ} (hM : 3 ≤ M) (T : Fin M → Fin N → ℝ)
    (j : Fin N) :
    applyColEndsExtrap hM T j = T ↔
      T ⟨0, by omega⟩ j = boundaryExtrap (T ⟨1, by omega⟩ j) (T ⟨2, by omega⟩ j) ∧
        T ⟨M - 1, by omega⟩ j =
          boundaryExtrap (T ⟨M - 2, by omega⟩ j) (T ⟨M - 3, by omega⟩ j) := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨ht, hb⟩ ↦ ?_⟩
  · conv_lhs => rw [← h]
    exact applyColEndsExtrap_top T hM j
  · conv_lhs => rw [← h]
    exact applyColEndsExtrap_bot T hM j
  · ext i col; rw [applyColEndsExtrap_def]; dsimp only; split_ifs with hc h0 hm
    · subst hc; rw [show i = ⟨0, by omega⟩ from Fin.ext h0, ht]
    · subst hc; rw [show i = ⟨M - 1, by omega⟩ from Fin.ext hm, hb]
    · rfl
    · rfl

/-- Single-column fixed-point consistency: vanishing residual and outflow boundary extrapolation
at column endpoints imply `updateSingleColumn ... T k = T`. -/
theorem updateSingleColumn_eq_self_of_colResidualVec_eq_zero {M N : ℕ}
    (H HuGrid : Fin M → Fin N → ℝ → ℝ → ℝ) (αx αy Δx Δy : ℝ)
    (f : Fin M → Fin N → ℝ) (hM : 3 ≤ M) (T : Fin M → Fin N → ℝ) (k : Fin (N - 2))
    (hres : colSweepResidualVec H αx αy Δx Δy f hM T k = 0)
    (htop : T ⟨0, by omega⟩ ⟨k.1 + 1, by omega⟩ =
      boundaryExtrap (T ⟨1, by omega⟩ ⟨k.1 + 1, by omega⟩)
        (T ⟨2, by omega⟩ ⟨k.1 + 1, by omega⟩))
    (hbot : T ⟨M - 1, by omega⟩ ⟨k.1 + 1, by omega⟩ =
      boundaryExtrap (T ⟨M - 2, by omega⟩ ⟨k.1 + 1, by omega⟩)
        (T ⟨M - 3, by omega⟩ ⟨k.1 + 1, by omega⟩)) :
    updateSingleColumn H HuGrid αx αy Δx Δy f hM T k = T := by
  rw [updateSingleColumn_def, hres, colNewtonStep_zero, replaceColumn_extractColumn]
  exact (applyColEndsExtrap_eq_self_iff hM T ⟨k.1 + 1, by omega⟩).mpr ⟨htop, hbot⟩

/-- Fixed-point characterization of `updateSingleColumn` under strict row diagonal dominance. -/
theorem updateSingleColumn_eq_self_iff {M N : ℕ}
    (H HuGrid : Fin M → Fin N → ℝ → ℝ → ℝ) {αx αy Δx Δy : ℝ}
    (f : Fin M → Fin N → ℝ) (hM : 3 ≤ M) (T : Fin M → Fin N → ℝ) (k : Fin (N - 2))
    (hΔx : 0 < Δx) (hΔy : 0 < Δy) (hαy : 0 < αy)
    (hHu : ∀ r, |colSweepDerivU HuGrid Δx Δy T k r| ≤ αx) :
    updateSingleColumn H HuGrid αx αy Δx Δy f hM T k = T ↔
      colSweepResidualVec H αx αy Δx Δy f hM T k = 0 ∧
        T ⟨0, by omega⟩ ⟨k.1 + 1, by omega⟩ =
          boundaryExtrap (T ⟨1, by omega⟩ ⟨k.1 + 1, by omega⟩)
            (T ⟨2, by omega⟩ ⟨k.1 + 1, by omega⟩) ∧
        T ⟨M - 1, by omega⟩ ⟨k.1 + 1, by omega⟩ =
          boundaryExtrap (T ⟨M - 2, by omega⟩ ⟨k.1 + 1, by omega⟩)
            (T ⟨M - 3, by omega⟩ ⟨k.1 + 1, by omega⟩) := by
  refine ⟨fun h ↦ ?_, fun ⟨hres, ht, hb⟩ ↦
    updateSingleColumn_eq_self_of_colResidualVec_eq_zero H HuGrid αx αy Δx Δy f hM T k hres ht hb⟩
  have hcol : extractColumn (updateSingleColumn H HuGrid αx αy Δx Δy f hM T k)
      ⟨k.1 + 1, by omega⟩ = extractColumn T ⟨k.1 + 1, by omega⟩ := by rw [h]
  rw [extractColumn_updateSingleColumn_self,
    colNewtonStep_eq_self_iff hM hΔx hΔy hαy hHu] at hcol
  have hextrap : applyColEndsExtrap hM T ⟨k.1 + 1, by omega⟩ = T := by
    have h' := h
    rw [updateSingleColumn_def, hcol, colNewtonStep_zero, replaceColumn_extractColumn] at h'
    exact h'
  exact ⟨hcol, (applyColEndsExtrap_eq_self_iff hM T ⟨k.1 + 1, by omega⟩).mp hextrap⟩

/-- Update the outer columns `j = 0` and `j = N - 1` across all rows `i : Fin M` using
`applyRowEndsExtrap hN`. -/
def applyOuterColBoundaries {M N : ℕ} (hN : 3 ≤ N) (T : Fin M → Fin N → ℝ) :
    Fin M → Fin N → ℝ := (List.finRange M).foldl (applyRowEndsExtrap hN) T
lemma applyOuterColBoundaries_def {M N : ℕ} (hN : 3 ≤ N) (T : Fin M → Fin N → ℝ) :
    applyOuterColBoundaries hN T = (List.finRange M).foldl (applyRowEndsExtrap hN) T := rfl

private lemma applyRowEndsExtrap_apply_of_ne {M N : ℕ} (hN : 3 ≤ N) (T : Fin M → Fin N → ℝ)
    {r i : Fin M} (hir : i ≠ r) (col : Fin N) : applyRowEndsExtrap hN T r i col = T i col := by
  rw [applyRowEndsExtrap_def, transposeGrid_apply, applyColEndsExtrap_def]; simp [hir]

private lemma foldl_applyRowEndsExtrap_nodup {M N : ℕ} (hN : 3 ≤ N) :
    ∀ (L : List (Fin M)), L.Nodup → ∀ (T : Fin M → Fin N → ℝ) (i : Fin M) (col : Fin N),
      L.foldl (applyRowEndsExtrap hN) T i col =
        if i ∈ L then applyAllRowBoundaryExtrap hN T i col else T i col
  | [], _, T, i, col => by simp
  | r :: rs, hnodup, T, i, col => by
      obtain ⟨hr_not_mem, hrs_nodup⟩ := List.nodup_cons.mp hnodup
      rw [List.foldl_cons, foldl_applyRowEndsExtrap_nodup hN rs hrs_nodup]
      by_cases hirs : i ∈ rs
      · have hir : i ≠ r := fun h ↦ hr_not_mem (h ▸ hirs)
        simp only [hirs, List.mem_cons_of_mem r hirs, ↓reduceIte]
        rw [applyAllRowBoundaryExtrap_def, transposeGrid_apply, applyAllColBoundaryExtrap_def,
          applyAllRowBoundaryExtrap_def, transposeGrid_apply, applyAllColBoundaryExtrap_def]
        dsimp only; simp only [transposeGrid_apply, applyRowEndsExtrap_apply_of_ne hN T hir]
      · by_cases hir : i = r
        · subst hir; simp only [hirs, List.mem_cons_self, ↓reduceIte]
          rw [applyRowEndsExtrap_def, applyAllRowBoundaryExtrap_def, transposeGrid_apply,
            transposeGrid_apply, applyColEndsExtrap_def, applyAllColBoundaryExtrap_def]; simp
        · simp only [hirs, show i ∉ r :: rs by simp [hirs, hir], ↓reduceIte]
          exact applyRowEndsExtrap_apply_of_ne hN T hir col

/-- Equivalence between sequential row-wise boundary updates `applyOuterColBoundaries` and
parallel outer-column extrapolation `applyAllRowBoundaryExtrap`. -/
theorem applyOuterColBoundaries_eq_applyAllRowBoundaryExtrap {M N : ℕ}
    (hN : 3 ≤ N) (T : Fin M → Fin N → ℝ) :
    applyOuterColBoundaries hN T = applyAllRowBoundaryExtrap hN T := by
  ext i col
  rw [applyOuterColBoundaries_def,
    foldl_applyRowEndsExtrap_nodup hN (List.finRange M) (List.nodup_finRange M)]; simp

section RowResDef
variable {M N : ℕ} (H : Fin M → Fin N → ℝ → ℝ → ℝ) (αx αy Δx Δy : ℝ)
  (f : Fin M → Fin N → ℝ) (hN : 3 ≤ N) (T : Fin M → Fin N → ℝ) (k : Fin (M - 2))

/-- Interior row residual vector $\mathbf{F}_i(\mathbf{T}_i)$ at row `i = ⟨k.1 + 1, _⟩`. -/
noncomputable def rowSweepResidualVec : Fin (N - 2) → ℝ :=
  rowResidualVec (fun c ↦ H ⟨k.1 + 1, by omega⟩ ⟨c.1 + 1, by omega⟩) αx αy Δx Δy
    (T ⟨k.1 + 1, by omega⟩ ⟨0, by omega⟩) (T ⟨k.1 + 1, by omega⟩ ⟨N - 1, by omega⟩)
    (fun c ↦ T ⟨k.1, by omega⟩ ⟨c.1 + 1, by omega⟩)
    (fun c ↦ T ⟨k.1 + 2, by omega⟩ ⟨c.1 + 1, by omega⟩)
    (fun c ↦ f ⟨k.1 + 1, by omega⟩ ⟨c.1 + 1, by omega⟩) (extractRow T ⟨k.1 + 1, by omega⟩)
lemma rowSweepResidualVec_def : rowSweepResidualVec H αx αy Δx Δy f hN T k =
    rowResidualVec (fun c ↦ H ⟨k.1 + 1, by omega⟩ ⟨c.1 + 1, by omega⟩) αx αy Δx Δy
      (T ⟨k.1 + 1, by omega⟩ ⟨0, by omega⟩) (T ⟨k.1 + 1, by omega⟩ ⟨N - 1, by omega⟩)
      (fun c ↦ T ⟨k.1, by omega⟩ ⟨c.1 + 1, by omega⟩)
      (fun c ↦ T ⟨k.1 + 2, by omega⟩ ⟨c.1 + 1, by omega⟩)
      (fun c ↦ f ⟨k.1 + 1, by omega⟩ ⟨c.1 + 1, by omega⟩)
      (extractRow T ⟨k.1 + 1, by omega⟩) := rfl
@[simp, grind =] lemma rowSweepResidualVec_apply (c : Fin (N - 2)) :
    rowSweepResidualVec H αx αy Δx Δy f hN T k c =
      colResidualComponent (H ⟨k.1 + 1, by omega⟩ ⟨c.1 + 1, by omega⟩) αx αy Δx Δy
        (f ⟨k.1 + 1, by omega⟩ ⟨c.1 + 1, by omega⟩) (T ⟨k.1 + 1, by omega⟩ ⟨c.1 + 1, by omega⟩)
        (T ⟨k.1, by omega⟩ ⟨c.1 + 1, by omega⟩) (T ⟨k.1 + 2, by omega⟩ ⟨c.1 + 1, by omega⟩)
        (colNeighborLeft (T ⟨k.1 + 1, by omega⟩ ⟨0, by omega⟩)
          (extractRow T ⟨k.1 + 1, by omega⟩) c)
        (colNeighborRight (T ⟨k.1 + 1, by omega⟩ ⟨N - 1, by omega⟩)
          (extractRow T ⟨k.1 + 1, by omega⟩) c) := by
  rw [rowSweepResidualVec_def, rowResidualVec_apply, extractRow_apply]

/-- Transpose duality linking `rowSweepResidualVec` and `colSweepResidualVec`. -/
theorem rowSweepResidualVec_eq_colSweepResidualVec :
    rowSweepResidualVec H αx αy Δx Δy f hN T k =
      colSweepResidualVec (transposeHam H) αy αx Δy Δx
        (transposeGrid f) hN (transposeGrid T) k := by
  rw [rowSweepResidualVec_def, colSweepResidualVec_def, rowResidualVec_def, extractRow_def]; rfl
end RowResDef

/-- Componentwise identity between `rowSweepResidualVec` and `lfResidual2D` (`Δx ≠ 0`, `Δy ≠ 0`).
-/
theorem rowSweepResidualVec_apply_eq_lfResidual2D {M N : ℕ}
    (H : Fin M → Fin N → ℝ → ℝ → ℝ) (αx αy : ℝ) {Δx Δy : ℝ} (hΔx : Δx ≠ 0) (hΔy : Δy ≠ 0)
    (f : Fin M → Fin N → ℝ) (hN : 3 ≤ N) (T : Fin M → Fin N → ℝ)
    (k : Fin (M - 2)) (c : Fin (N - 2)) :
    rowSweepResidualVec H αx αy Δx Δy f hN T k c =
      lfResidual2D H αx αy Δx Δy T f ⟨k.1 + 1, by omega⟩ ⟨c.1 + 1, by omega⟩
        (Nat.succ_pos _) (by have := k.isLt; dsimp; omega)
        (Nat.succ_pos _) (by have := c.isLt; dsimp; omega) := by
  rw [rowSweepResidualVec_def]
  exact rowResidualVec_apply_eq_lfResidual2D H αx αy hΔx hΔy T f hN ⟨k.1 + 1, by omega⟩
    (Nat.succ_pos _) (by have := k.isLt; dsimp; omega) c

section RowDerivDef
variable {M N : ℕ} (HvGrid : Fin M → Fin N → ℝ → ℝ → ℝ) (Δx Δy : ℝ)
  (T : Fin M → Fin N → ℝ) (k : Fin (M - 2))

/-- Central-slope evaluation of $(\partial H / \partial v)_{i,j}$ along row `k`. -/
noncomputable def rowSweepDerivV : Fin (N - 2) → ℝ :=
  fun c ↦ HvGrid ⟨k.1 + 1, by omega⟩ ⟨c.1 + 1, by omega⟩
    ((T ⟨k.1 + 2, by omega⟩ ⟨c.1 + 1, by omega⟩ -
      T ⟨k.1, by omega⟩ ⟨c.1 + 1, by omega⟩) / (2 * Δx))
    ((T ⟨k.1 + 1, by omega⟩ ⟨c.1 + 2, by omega⟩ -
      T ⟨k.1 + 1, by omega⟩ ⟨c.1, by omega⟩) / (2 * Δy))
lemma rowSweepDerivV_def : rowSweepDerivV HvGrid Δx Δy T k =
    fun c ↦ HvGrid ⟨k.1 + 1, by omega⟩ ⟨c.1 + 1, by omega⟩
      ((T ⟨k.1 + 2, by omega⟩ ⟨c.1 + 1, by omega⟩ -
        T ⟨k.1, by omega⟩ ⟨c.1 + 1, by omega⟩) / (2 * Δx))
      ((T ⟨k.1 + 1, by omega⟩ ⟨c.1 + 2, by omega⟩ -
        T ⟨k.1 + 1, by omega⟩ ⟨c.1, by omega⟩) / (2 * Δy)) := rfl
@[simp, grind =] lemma rowSweepDerivV_apply (c : Fin (N - 2)) :
    rowSweepDerivV HvGrid Δx Δy T k c =
      HvGrid ⟨k.1 + 1, by omega⟩ ⟨c.1 + 1, by omega⟩
        ((T ⟨k.1 + 2, by omega⟩ ⟨c.1 + 1, by omega⟩ -
          T ⟨k.1, by omega⟩ ⟨c.1 + 1, by omega⟩) / (2 * Δx))
        ((T ⟨k.1 + 1, by omega⟩ ⟨c.1 + 2, by omega⟩ -
          T ⟨k.1 + 1, by omega⟩ ⟨c.1, by omega⟩) / (2 * Δy)) := rfl

/-- Transpose duality linking `rowSweepDerivV` and `colSweepDerivU`. -/
theorem rowSweepDerivV_eq_colSweepDerivU :
    rowSweepDerivV HvGrid Δx Δy T k =
      colSweepDerivU (transposeHam HvGrid) Δy Δx (transposeGrid T) k := rfl
end RowDerivDef

section UpdateRowDef
variable {M N : ℕ} (H HvGrid : Fin M → Fin N → ℝ → ℝ → ℝ) (αx αy Δx Δy : ℝ)
  (f : Fin M → Fin N → ℝ) (hN : 3 ≤ N) (T : Fin M → Fin N → ℝ) (k : Fin (M - 2))

/-- Single-row Gauss–Seidel Newton update followed by endpoint boundary extrapolation. -/
noncomputable def updateSingleRow : Fin M → Fin N → ℝ :=
  let i : Fin M := ⟨k.1 + 1, by omega⟩
  let TrowNew := rowNewtonStep N αx αy Δx Δy (rowSweepDerivV HvGrid Δx Δy T k)
    (extractRow T i) (rowSweepResidualVec H αx αy Δx Δy f hN T k)
  applyRowEndsExtrap hN (replaceRow T i TrowNew) i
lemma updateSingleRow_def : updateSingleRow H HvGrid αx αy Δx Δy f hN T k =
    applyRowEndsExtrap hN (replaceRow T ⟨k.1 + 1, by omega⟩
      (rowNewtonStep N αx αy Δx Δy (rowSweepDerivV HvGrid Δx Δy T k)
        (extractRow T ⟨k.1 + 1, by omega⟩)
        (rowSweepResidualVec H αx αy Δx Δy f hN T k))) ⟨k.1 + 1, by omega⟩ := rfl

/-- Transpose duality linking `updateSingleRow` and `updateSingleColumn`. -/
theorem updateSingleRow_eq_transpose_updateSingleColumn :
    updateSingleRow H HvGrid αx αy Δx Δy f hN T k =
      transposeGrid (updateSingleColumn (transposeHam H) (transposeHam HvGrid)
        αy αx Δy Δx (transposeGrid f) hN (transposeGrid T) k) := by
  rw [updateSingleRow_def, updateSingleColumn_def,
    rowSweepResidualVec_eq_colSweepResidualVec, rowSweepDerivV_eq_colSweepDerivU,
    rowNewtonStep_def, colNewtonStep_def, extractRow_def, replaceRow_def,
    applyRowEndsExtrap_def, transposeGrid_transposeGrid]

/-- `updateSingleRow` at `k` leaves every other row `row ≠ ⟨k.1 + 1, _⟩` untouched. -/
theorem updateSingleRow_apply_of_ne {row : Fin M}
    (hrow : row ≠ ⟨k.1 + 1, by omega⟩) (j : Fin N) :
    updateSingleRow H HvGrid αx αy Δx Δy f hN T k row j = T row j := by
  rw [updateSingleRow_eq_transpose_updateSingleColumn, transposeGrid_apply]
  exact updateSingleColumn_apply_of_ne (transposeHam H) (transposeHam HvGrid) αy αx Δy Δx
    (transposeGrid f) hN (transposeGrid T) k j hrow

@[simp] theorem extractRow_updateSingleRow_self :
    extractRow (updateSingleRow H HvGrid αx αy Δx Δy f hN T k) ⟨k.1 + 1, by omega⟩ =
      rowNewtonStep N αx αy Δx Δy (rowSweepDerivV HvGrid Δx Δy T k)
        (extractRow T ⟨k.1 + 1, by omega⟩) (rowSweepResidualVec H αx αy Δx Δy f hN T k) := by
  rw [updateSingleRow_def, extractRow_applyRowEndsExtrap, extractRow_replaceRow]
end UpdateRowDef

private lemma transposeGrid_eq_iff {M N : ℕ} (A : Fin N → Fin M → ℝ) (B : Fin M → Fin N → ℝ) :
    transposeGrid A = B ↔ A = transposeGrid B :=
  ⟨fun h ↦ by simpa only [transposeGrid_transposeGrid] using congrArg transposeGrid h,
   fun h ↦ by rw [h, transposeGrid_transposeGrid]⟩

/-- Single-row fixed-point consistency: vanishing residual and outflow boundary extrapolation at
row endpoints imply `updateSingleRow ... T k = T`. -/
theorem updateSingleRow_eq_self_of_rowResidualVec_eq_zero {M N : ℕ}
    (H HvGrid : Fin M → Fin N → ℝ → ℝ → ℝ) (αx αy Δx Δy : ℝ)
    (f : Fin M → Fin N → ℝ) (hN : 3 ≤ N) (T : Fin M → Fin N → ℝ) (k : Fin (M - 2))
    (hres : rowSweepResidualVec H αx αy Δx Δy f hN T k = 0)
    (hleft : T ⟨k.1 + 1, by omega⟩ ⟨0, by omega⟩ =
      boundaryExtrap (T ⟨k.1 + 1, by omega⟩ ⟨1, by omega⟩)
        (T ⟨k.1 + 1, by omega⟩ ⟨2, by omega⟩))
    (hright : T ⟨k.1 + 1, by omega⟩ ⟨N - 1, by omega⟩ =
      boundaryExtrap (T ⟨k.1 + 1, by omega⟩ ⟨N - 2, by omega⟩)
        (T ⟨k.1 + 1, by omega⟩ ⟨N - 3, by omega⟩)) :
    updateSingleRow H HvGrid αx αy Δx Δy f hN T k = T := by
  rw [updateSingleRow_eq_transpose_updateSingleColumn]
  rw [rowSweepResidualVec_eq_colSweepResidualVec] at hres
  rw [updateSingleColumn_eq_self_of_colResidualVec_eq_zero (transposeHam H) (transposeHam HvGrid)
    αy αx Δy Δx (transposeGrid f) hN (transposeGrid T) k hres hleft hright,
    transposeGrid_transposeGrid]

/-- Fixed-point characterization of `updateSingleRow` under strict row diagonal dominance. -/
theorem updateSingleRow_eq_self_iff {M N : ℕ}
    (H HvGrid : Fin M → Fin N → ℝ → ℝ → ℝ) {αx αy Δx Δy : ℝ}
    (f : Fin M → Fin N → ℝ) (hN : 3 ≤ N) (T : Fin M → Fin N → ℝ) (k : Fin (M - 2))
    (hΔx : 0 < Δx) (hΔy : 0 < Δy) (hαx : 0 < αx)
    (hHv : ∀ c, |rowSweepDerivV HvGrid Δx Δy T k c| ≤ αy) :
    updateSingleRow H HvGrid αx αy Δx Δy f hN T k = T ↔
      rowSweepResidualVec H αx αy Δx Δy f hN T k = 0 ∧
        T ⟨k.1 + 1, by omega⟩ ⟨0, by omega⟩ =
          boundaryExtrap (T ⟨k.1 + 1, by omega⟩ ⟨1, by omega⟩)
            (T ⟨k.1 + 1, by omega⟩ ⟨2, by omega⟩) ∧
        T ⟨k.1 + 1, by omega⟩ ⟨N - 1, by omega⟩ =
          boundaryExtrap (T ⟨k.1 + 1, by omega⟩ ⟨N - 2, by omega⟩)
            (T ⟨k.1 + 1, by omega⟩ ⟨N - 3, by omega⟩) := by
  rw [updateSingleRow_eq_transpose_updateSingleColumn, rowSweepResidualVec_eq_colSweepResidualVec,
    transposeGrid_eq_iff]
  exact updateSingleColumn_eq_self_iff (transposeHam H) (transposeHam HvGrid)
    (transposeGrid f) hN (transposeGrid T) k hΔy hΔx hαx hHv

/-- Update the outer rows `i = 0` and `i = M - 1` across all columns `j : Fin N` using
`applyColEndsExtrap hM`. -/
def applyOuterRowBoundaries {M N : ℕ} (hM : 3 ≤ M) (T : Fin M → Fin N → ℝ) :
    Fin M → Fin N → ℝ := (List.finRange N).foldl (applyColEndsExtrap hM) T
lemma applyOuterRowBoundaries_def {M N : ℕ} (hM : 3 ≤ M) (T : Fin M → Fin N → ℝ) :
    applyOuterRowBoundaries hM T = (List.finRange N).foldl (applyColEndsExtrap hM) T := rfl

private lemma foldl_commute {α β γ : Type*} (g : α → γ) (step₁ : γ → β → γ) (step₂ : α → β → α)
    (hstep : ∀ x b, step₁ (g x) b = g (step₂ x b)) :
    ∀ (L : List β) (x : α), L.foldl step₁ (g x) = g (L.foldl step₂ x)
  | [], _ => rfl
  | b :: bs, x => by
      rw [List.foldl_cons, List.foldl_cons, hstep, foldl_commute g step₁ step₂ hstep bs]

/-- Transpose duality between `applyOuterRowBoundaries` and `applyOuterColBoundaries`. -/
theorem applyOuterRowBoundaries_eq_transpose {M N : ℕ} (hM : 3 ≤ M) (T : Fin M → Fin N → ℝ) :
    applyOuterRowBoundaries hM T =
      transposeGrid (applyOuterColBoundaries hM (transposeGrid T)) := by
  rw [applyOuterRowBoundaries_def, applyOuterColBoundaries_def]
  conv_lhs => rw [← transposeGrid_transposeGrid T]
  exact foldl_commute transposeGrid (applyColEndsExtrap hM) (applyRowEndsExtrap hM)
    (fun x j ↦ by rw [applyRowEndsExtrap_def, transposeGrid_transposeGrid])
    (List.finRange N) (transposeGrid T)

/-- Equivalence between sequential column-wise boundary updates `applyOuterRowBoundaries` and
parallel outer-row extrapolation `applyAllColBoundaryExtrap`. -/
theorem applyOuterRowBoundaries_eq_applyAllColBoundaryExtrap {M N : ℕ}
    (hM : 3 ≤ M) (T : Fin M → Fin N → ℝ) :
    applyOuterRowBoundaries hM T = applyAllColBoundaryExtrap hM T := by
  rw [applyOuterRowBoundaries_eq_transpose, applyOuterColBoundaries_eq_applyAllRowBoundaryExtrap,
    applyAllRowBoundaryExtrap_def, transposeGrid_transposeGrid, transposeGrid_transposeGrid]

end SingleLineUpdates

/-! ### 3. Forward/Backward Sweeps, Algorithms 1–3, and Multi-Step Iterates -/

section SweepingAlgorithms

section ColSweeps
variable {M N : ℕ} (H HuGrid : Fin M → Fin N → ℝ → ℝ → ℝ) (αx αy Δx Δy : ℝ)
  (f : Fin M → Fin N → ℝ) (hM : 3 ≤ M) (hN : 3 ≤ N) (T : Fin M → Fin N → ℝ)

/-- Forward column-wise line-Newton sweep (`j = 2 .. N - 1`, plus outer columns). -/
noncomputable def colForwardSweep : Fin M → Fin N → ℝ :=
  applyOuterColBoundaries hN
    ((List.finRange (N - 2)).foldl (updateSingleColumn H HuGrid αx αy Δx Δy f hM) T)
lemma colForwardSweep_def : colForwardSweep H HuGrid αx αy Δx Δy f hM hN T =
    applyOuterColBoundaries hN
      ((List.finRange (N - 2)).foldl (updateSingleColumn H HuGrid αx αy Δx Δy f hM) T) := rfl

/-- Backward column-wise line-Newton sweep (`j = N - 1 .. 2`, plus outer columns). -/
noncomputable def colBackwardSweep : Fin M → Fin N → ℝ :=
  applyOuterColBoundaries hN
    ((List.finRange (N - 2)).reverse.foldl (updateSingleColumn H HuGrid αx αy Δx Δy f hM) T)
lemma colBackwardSweep_def : colBackwardSweep H HuGrid αx αy Δx Δy f hM hN T =
    applyOuterColBoundaries hN
      ((List.finRange (N - 2)).reverse.foldl
        (updateSingleColumn H HuGrid αx αy Δx Δy f hM) T) := rfl

/-- One full alternating column-wise sweeping Newton iteration (forward then backward sweep).
-/
noncomputable def alg1ColSweepIter : Fin M → Fin N → ℝ :=
  colBackwardSweep H HuGrid αx αy Δx Δy f hM hN
    (colForwardSweep H HuGrid αx αy Δx Δy f hM hN T)
lemma alg1ColSweepIter_def : alg1ColSweepIter H HuGrid αx αy Δx Δy f hM hN T =
    colBackwardSweep H HuGrid αx αy Δx Δy f hM hN
      (colForwardSweep H HuGrid αx αy Δx Δy f hM hN T) := rfl
end ColSweeps

section RowSweeps
variable {M N : ℕ} (H HvGrid : Fin M → Fin N → ℝ → ℝ → ℝ) (αx αy Δx Δy : ℝ)
  (f : Fin M → Fin N → ℝ) (hM : 3 ≤ M) (hN : 3 ≤ N) (T : Fin M → Fin N → ℝ)

/-- Forward row-wise line-Newton sweep (`i = 2 .. M - 1`, plus outer rows). -/
noncomputable def rowForwardSweep : Fin M → Fin N → ℝ :=
  applyOuterRowBoundaries hM
    ((List.finRange (M - 2)).foldl (updateSingleRow H HvGrid αx αy Δx Δy f hN) T)
lemma rowForwardSweep_def : rowForwardSweep H HvGrid αx αy Δx Δy f hM hN T =
    applyOuterRowBoundaries hM
      ((List.finRange (M - 2)).foldl (updateSingleRow H HvGrid αx αy Δx Δy f hN) T) := rfl

/-- Backward row-wise line-Newton sweep (`i = M - 1 .. 2`, plus outer rows). -/
noncomputable def rowBackwardSweep : Fin M → Fin N → ℝ :=
  applyOuterRowBoundaries hM
    ((List.finRange (M - 2)).reverse.foldl (updateSingleRow H HvGrid αx αy Δx Δy f hN) T)
lemma rowBackwardSweep_def : rowBackwardSweep H HvGrid αx αy Δx Δy f hM hN T =
    applyOuterRowBoundaries hM
      ((List.finRange (M - 2)).reverse.foldl
        (updateSingleRow H HvGrid αx αy Δx Δy f hN) T) := rfl

private lemma foldl_updateSingleRow_eq_transpose (L : List (Fin (M - 2))) :
    L.foldl (updateSingleRow H HvGrid αx αy Δx Δy f hN) T =
      transposeGrid (L.foldl
        (updateSingleColumn (transposeHam H) (transposeHam HvGrid) αy αx Δy Δx
          (transposeGrid f) hN)
        (transposeGrid T)) := by
  conv_lhs => rw [← transposeGrid_transposeGrid T]
  exact foldl_commute transposeGrid (updateSingleRow H HvGrid αx αy Δx Δy f hN)
    (updateSingleColumn (transposeHam H) (transposeHam HvGrid) αy αx Δy Δx (transposeGrid f) hN)
    (fun x k ↦ by
      rw [updateSingleRow_eq_transpose_updateSingleColumn, transposeGrid_transposeGrid])
    L (transposeGrid T)

/-- Transpose duality between `rowForwardSweep` and `colForwardSweep`. -/
theorem rowForwardSweep_eq_transpose_colForwardSweep :
    rowForwardSweep H HvGrid αx αy Δx Δy f hM hN T =
      transposeGrid (colForwardSweep (transposeHam H) (transposeHam HvGrid)
        αy αx Δy Δx (transposeGrid f) hN hM (transposeGrid T)) := by
  rw [rowForwardSweep_def, colForwardSweep_def, foldl_updateSingleRow_eq_transpose,
    applyOuterRowBoundaries_eq_transpose, transposeGrid_transposeGrid]

/-- Transpose duality between `rowBackwardSweep` and `colBackwardSweep`. -/
theorem rowBackwardSweep_eq_transpose_colBackwardSweep :
    rowBackwardSweep H HvGrid αx αy Δx Δy f hM hN T =
      transposeGrid (colBackwardSweep (transposeHam H) (transposeHam HvGrid)
        αy αx Δy Δx (transposeGrid f) hN hM (transposeGrid T)) := by
  rw [rowBackwardSweep_def, colBackwardSweep_def, foldl_updateSingleRow_eq_transpose,
    applyOuterRowBoundaries_eq_transpose, transposeGrid_transposeGrid]

/-- One full alternating row-wise sweeping Newton iteration, defined via `transposeGrid` duality
from `alg1ColSweepIter`. -/
noncomputable def alg2RowSweepIter : Fin M → Fin N → ℝ :=
  transposeGrid (alg1ColSweepIter (transposeHam H) (transposeHam HvGrid)
    αy αx Δy Δx (transposeGrid f) hN hM (transposeGrid T))
lemma alg2RowSweepIter_def : alg2RowSweepIter H HvGrid αx αy Δx Δy f hM hN T =
    transposeGrid (alg1ColSweepIter (transposeHam H) (transposeHam HvGrid)
      αy αx Δy Δx (transposeGrid f) hN hM (transposeGrid T)) := rfl

/-- Transpose duality expressing `alg2RowSweepIter` in terms of `alg1ColSweepIter`. -/
theorem alg2RowSweepIter_eq_transpose_alg1ColSweepIter :
    alg2RowSweepIter H HvGrid αx αy Δx Δy f hM hN T =
      transposeGrid (alg1ColSweepIter (transposeHam H) (transposeHam HvGrid)
        αy αx Δy Δx (transposeGrid f) hN hM (transposeGrid T)) := rfl

/-- Step-by-step equivalence of `alg2RowSweepIter` with explicit row-wise forward and backward
sweeps. -/
theorem alg2RowSweepIter_eq_rowBackward_rowForward :
    alg2RowSweepIter H HvGrid αx αy Δx Δy f hM hN T =
      rowBackwardSweep H HvGrid αx αy Δx Δy f hM hN
        (rowForwardSweep H HvGrid αx αy Δx Δy f hM hN T) := by
  rw [alg2RowSweepIter_def, alg1ColSweepIter_def, rowBackwardSweep_eq_transpose_colBackwardSweep,
    rowForwardSweep_eq_transpose_colForwardSweep, transposeGrid_transposeGrid]
end RowSweeps

section Alg3Def
variable {M N : ℕ} (H HuGrid HvGrid : Fin M → Fin N → ℝ → ℝ → ℝ) (αx αy Δx Δy : ℝ)
  (f : Fin M → Fin N → ℝ) (hM : 3 ≤ M) (hN : 3 ≤ N) (T : Fin M → Fin N → ℝ)

/-- One full alternating column-row-wise sweeping Newton iteration (`alg1ColSweepIter` followed by
`alg2RowSweepIter`). -/
noncomputable def alg3ColRowSweepIter : Fin M → Fin N → ℝ :=
  alg2RowSweepIter H HvGrid αx αy Δx Δy f hM hN
    (alg1ColSweepIter H HuGrid αx αy Δx Δy f hM hN T)
lemma alg3ColRowSweepIter_def : alg3ColRowSweepIter H HuGrid HvGrid αx αy Δx Δy f hM hN T =
    alg2RowSweepIter H HvGrid αx αy Δx Δy f hM hN
      (alg1ColSweepIter H HuGrid αx αy Δx Δy f hM hN T) := rfl

/-- Four-sweep expansion of `alg3ColRowSweepIter`. -/
theorem alg3ColRowSweepIter_eq_four_sweeps :
    alg3ColRowSweepIter H HuGrid HvGrid αx αy Δx Δy f hM hN T =
      rowBackwardSweep H HvGrid αx αy Δx Δy f hM hN
        (rowForwardSweep H HvGrid αx αy Δx Δy f hM hN
          (colBackwardSweep H HuGrid αx αy Δx Δy f hM hN
            (colForwardSweep H HuGrid αx αy Δx Δy f hM hN T))) := by
  rw [alg3ColRowSweepIter_def, alg1ColSweepIter_def, alg2RowSweepIter_eq_rowBackward_rowForward]
end Alg3Def

section IteratesDefs
section Alg1It
variable {M N : ℕ} (H HuGrid : Fin M → Fin N → ℝ → ℝ → ℝ) (αx αy Δx Δy : ℝ)
  (f : Fin M → Fin N → ℝ) (hM : 3 ≤ M) (hN : 3 ≤ N) (T₀ : Fin M → Fin N → ℝ)
/-- Sequence of iterates $T^n$ produced by `alg1ColSweepIter` from `T₀`. -/
noncomputable def alg1Iterates (n : ℕ) : Fin M → Fin N → ℝ :=
  (alg1ColSweepIter H HuGrid αx αy Δx Δy f hM hN)^[n] T₀
lemma alg1Iterates_def (n : ℕ) : alg1Iterates H HuGrid αx αy Δx Δy f hM hN T₀ n =
    (alg1ColSweepIter H HuGrid αx αy Δx Δy f hM hN)^[n] T₀ := rfl
@[simp, grind =] lemma alg1Iterates_zero :
    alg1Iterates H HuGrid αx αy Δx Δy f hM hN T₀ 0 = T₀ := rfl
@[simp, grind =] lemma alg1Iterates_succ (n : ℕ) :
    alg1Iterates H HuGrid αx αy Δx Δy f hM hN T₀ (n + 1) =
      alg1ColSweepIter H HuGrid αx αy Δx Δy f hM hN
        (alg1Iterates H HuGrid αx αy Δx Δy f hM hN T₀ n) := Function.iterate_succ_apply' _ n T₀
end Alg1It

section Alg2It
variable {M N : ℕ} (H HvGrid : Fin M → Fin N → ℝ → ℝ → ℝ) (αx αy Δx Δy : ℝ)
  (f : Fin M → Fin N → ℝ) (hM : 3 ≤ M) (hN : 3 ≤ N) (T₀ : Fin M → Fin N → ℝ)
/-- Sequence of iterates $T^n$ produced by `alg2RowSweepIter` from `T₀`. -/
noncomputable def alg2Iterates (n : ℕ) : Fin M → Fin N → ℝ :=
  (alg2RowSweepIter H HvGrid αx αy Δx Δy f hM hN)^[n] T₀
lemma alg2Iterates_def (n : ℕ) : alg2Iterates H HvGrid αx αy Δx Δy f hM hN T₀ n =
    (alg2RowSweepIter H HvGrid αx αy Δx Δy f hM hN)^[n] T₀ := rfl
@[simp, grind =] lemma alg2Iterates_zero :
    alg2Iterates H HvGrid αx αy Δx Δy f hM hN T₀ 0 = T₀ := rfl
@[simp, grind =] lemma alg2Iterates_succ (n : ℕ) :
    alg2Iterates H HvGrid αx αy Δx Δy f hM hN T₀ (n + 1) =
      alg2RowSweepIter H HvGrid αx αy Δx Δy f hM hN
        (alg2Iterates H HvGrid αx αy Δx Δy f hM hN T₀ n) := Function.iterate_succ_apply' _ n T₀
end Alg2It

section Alg3It
variable {M N : ℕ} (H HuGrid HvGrid : Fin M → Fin N → ℝ → ℝ → ℝ) (αx αy Δx Δy : ℝ)
  (f : Fin M → Fin N → ℝ) (hM : 3 ≤ M) (hN : 3 ≤ N) (T₀ : Fin M → Fin N → ℝ)
/-- Sequence of iterates $T^n$ produced by `alg3ColRowSweepIter` from `T₀`. -/
noncomputable def alg3Iterates (n : ℕ) : Fin M → Fin N → ℝ :=
  (alg3ColRowSweepIter H HuGrid HvGrid αx αy Δx Δy f hM hN)^[n] T₀
lemma alg3Iterates_def (n : ℕ) : alg3Iterates H HuGrid HvGrid αx αy Δx Δy f hM hN T₀ n =
    (alg3ColRowSweepIter H HuGrid HvGrid αx αy Δx Δy f hM hN)^[n] T₀ := rfl
@[simp, grind =] lemma alg3Iterates_zero :
    alg3Iterates H HuGrid HvGrid αx αy Δx Δy f hM hN T₀ 0 = T₀ := rfl
@[simp, grind =] lemma alg3Iterates_succ (n : ℕ) :
    alg3Iterates H HuGrid HvGrid αx αy Δx Δy f hM hN T₀ (n + 1) =
      alg3ColRowSweepIter H HuGrid HvGrid αx αy Δx Δy f hM hN
        (alg3Iterates H HuGrid HvGrid αx αy Δx Δy f hM hN T₀ n) :=
  Function.iterate_succ_apply' _ n T₀
end Alg3It

/-- Stopping criterion `‖seq (n + 1) - seq n‖ ≤ ε` for iterative sweeping.
-/
def IsSweepStoppedAt {M N : ℕ} (seq : ℕ → Fin M → Fin N → ℝ) (ε : ℝ) (n : ℕ) : Prop :=
  ‖seq (n + 1) - seq n‖ ≤ ε
lemma isSweepStoppedAt_def {M N : ℕ} (seq : ℕ → Fin M → Fin N → ℝ) (ε : ℝ) (n : ℕ) :
    IsSweepStoppedAt seq ε n = (‖seq (n + 1) - seq n‖ ≤ ε) := rfl
@[simp, grind =]
theorem isSweepStoppedAt_iff {M N : ℕ} (seq : ℕ → Fin M → Fin N → ℝ) (ε : ℝ) (n : ℕ) :
    IsSweepStoppedAt seq ε n ↔ ‖seq (n + 1) - seq n‖ ≤ ε := Iff.rfl
end IteratesDefs

end SweepingAlgorithms

/-! ### 4. Exact Transpose Duality on Symmetric Setups (`\label{2d_static_eikonal_1}`) -/

section TransposeSymmetry

/-- General iterate-level transpose duality relating `alg2Iterates` and `alg1Iterates`. -/
theorem alg2Iterates_eq_transpose_alg1Iterates {M N : ℕ}
    (H HvGrid : Fin M → Fin N → ℝ → ℝ → ℝ) (αx αy Δx Δy : ℝ)
    (f : Fin M → Fin N → ℝ) (hM : 3 ≤ M) (hN : 3 ≤ N) (T₀ : Fin M → Fin N → ℝ) (n : ℕ) :
    alg2Iterates H HvGrid αx αy Δx Δy f hM hN T₀ n =
      transposeGrid (alg1Iterates (transposeHam H) (transposeHam HvGrid) αy αx Δy Δx
        (transposeGrid f) hN hM (transposeGrid T₀) n) := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [alg2Iterates_succ, alg1Iterates_succ, ih, alg2RowSweepIter_def,
        transposeGrid_transposeGrid]

section SymmSetup
variable {M : ℕ} {H HuGrid HvGrid : Fin M → Fin M → ℝ → ℝ → ℝ} {αx αy Δx Δy : ℝ}
  {f T₀ : Fin M → Fin M → ℝ} (hM : 3 ≤ M) (hα : αx = αy) (hΔ : Δx = Δy)
  (hf : transposeGrid f = f) (hT₀ : transposeGrid T₀ = T₀)
  (hH : ∀ i j u v, H i j u v = H j i v u) (hHv : ∀ i j u v, HvGrid i j u v = HuGrid j i v u)
include hM hα hΔ hf hT₀ hH hHv

/-- Exact iterate-level transpose symmetry on transpose-symmetric problems: the `n`-th iterate of
`alg2RowSweepIter` equals the transpose of the `n`-th iterate of `alg1ColSweepIter`. -/
theorem alg2RowSweepIter_iterate_eq_transpose_of_symm (n : ℕ) :
    (alg2RowSweepIter H HvGrid αx αy Δx Δy f hM hM)^[n] T₀ =
      transposeGrid ((alg1ColSweepIter H HuGrid αx αy Δx Δy f hM hM)^[n] T₀) := by
  have hHam : transposeHam H = H := funext fun j ↦ funext fun i ↦ funext fun v ↦ funext fun u ↦
    (hH j i v u).symm
  have hDeriv : transposeHam HvGrid = HuGrid :=
    funext fun j ↦ funext fun i ↦ funext fun v ↦ funext fun u ↦ hHv i j u v
  rw [← alg2Iterates_def, ← alg1Iterates_def, alg2Iterates_eq_transpose_alg1Iterates,
    hHam, hDeriv, ← hα, ← hΔ, hf, hT₀]

/-- Identical sup-norm increments between `alg2Iterates` and `alg1Iterates` on symmetric setups. -/
theorem norm_alg2Iterates_succ_sub_eq_of_symm (n : ℕ) :
    ‖alg2Iterates H HvGrid αx αy Δx Δy f hM hM T₀ (n + 1) -
        alg2Iterates H HvGrid αx αy Δx Δy f hM hM T₀ n‖ =
      ‖alg1Iterates H HuGrid αx αy Δx Δy f hM hM T₀ (n + 1) -
        alg1Iterates H HuGrid αx αy Δx Δy f hM hM T₀ n‖ := by
  have h0 : ∀ k, alg2Iterates H HvGrid αx αy Δx Δy f hM hM T₀ k =
      transposeGrid (alg1Iterates H HuGrid αx αy Δx Δy f hM hM T₀ k) := fun k ↦
    alg2RowSweepIter_iterate_eq_transpose_of_symm hM hα hΔ hf hT₀ hH hHv k
  rw [h0 (n + 1), h0 n]
  have hsub :
      transposeGrid (alg1Iterates H HuGrid αx αy Δx Δy f hM hM T₀ (n + 1)) -
          transposeGrid (alg1Iterates H HuGrid αx αy Δx Δy f hM hM T₀ n) =
        transposeGrid (alg1Iterates H HuGrid αx αy Δx Δy f hM hM T₀ (n + 1) -
          alg1Iterates H HuGrid αx αy Δx Δy f hM hM T₀ n) := rfl
  rw [hsub, norm_transposeGrid]

/-- Identical stopping-criterion trigger for `alg2Iterates` and `alg1Iterates` on symmetric
setups. -/
theorem isSweepStoppedAt_alg2Iterates_iff_of_symm (ε : ℝ) (n : ℕ) :
    IsSweepStoppedAt (alg2Iterates H HvGrid αx αy Δx Δy f hM hM T₀) ε n ↔
      IsSweepStoppedAt (alg1Iterates H HuGrid αx αy Δx Δy f hM hM T₀) ε n := by
  simp only [isSweepStoppedAt_iff,
    norm_alg2Iterates_succ_sub_eq_of_symm hM hα hΔ hf hT₀ hH hHv n]

/-- Identical sup-norm errors relative to any symmetric reference grid `Texact` for `alg2Iterates`
and `alg1Iterates` on symmetric setups. -/
theorem norm_alg2Iterates_sub_eq_of_symm {Texact : Fin M → Fin M → ℝ}
    (hTex : transposeGrid Texact = Texact) (n : ℕ) :
    ‖alg2Iterates H HvGrid αx αy Δx Δy f hM hM T₀ n - Texact‖ =
      ‖alg1Iterates H HuGrid αx αy Δx Δy f hM hM T₀ n - Texact‖ := by
  have hn := alg2RowSweepIter_iterate_eq_transpose_of_symm hM hα hΔ hf hT₀ hH hHv n
  rw [← alg2Iterates_def, ← alg1Iterates_def] at hn; rw [hn]; conv_lhs => rw [← hTex]
  have hsub :
      transposeGrid (alg1Iterates H HuGrid αx αy Δx Δy f hM hM T₀ n) - transposeGrid Texact =
        transposeGrid (alg1Iterates H HuGrid αx αy Δx Δy f hM hM T₀ n - Texact) := rfl
  rw [hsub, norm_transposeGrid]
end SymmSetup

end TransposeSymmetry

/-! ### 5. Discrete Steady-State Fixed-Point Preservation and Converse Residual Characterization -/

section SteadyStateAndConverse

/-- Discrete steady-state predicate for a 2D grid `T : Fin M → Fin N → ℝ` (`3 ≤ M`, `3 ≤ N`):
every interior node satisfies `lfResidual2D = 0` and all four boundaries satisfy outflow
extrapolation. -/
def IsDiscreteSteadyState {M N : ℕ} (H : Fin M → Fin N → ℝ → ℝ → ℝ) (αx αy Δx Δy : ℝ)
    (f : Fin M → Fin N → ℝ) (hM : 3 ≤ M) (hN : 3 ≤ N) (T : Fin M → Fin N → ℝ) : Prop :=
  (∀ (i : Fin M) (j : Fin N)
      (hi₀ : 0 < i.1) (hi₁ : i.1 + 1 < M) (hj₀ : 0 < j.1) (hj₁ : j.1 + 1 < N),
      lfResidual2D H αx αy Δx Δy T f i j hi₀ hi₁ hj₀ hj₁ = 0) ∧
    applyAllColBoundaryExtrap hM T = T ∧ applyAllRowBoundaryExtrap hN T = T
lemma isDiscreteSteadyState_def {M N : ℕ} (H : Fin M → Fin N → ℝ → ℝ → ℝ) (αx αy Δx Δy : ℝ)
    (f : Fin M → Fin N → ℝ) (hM : 3 ≤ M) (hN : 3 ≤ N) (T : Fin M → Fin N → ℝ) :
    IsDiscreteSteadyState H αx αy Δx Δy f hM hN T =
      ((∀ (i : Fin M) (j : Fin N)
          (hi₀ : 0 < i.1) (hi₁ : i.1 + 1 < M) (hj₀ : 0 < j.1) (hj₁ : j.1 + 1 < N),
          lfResidual2D H αx αy Δx Δy T f i j hi₀ hi₁ hj₀ hj₁ = 0) ∧
        applyAllColBoundaryExtrap hM T = T ∧ applyAllRowBoundaryExtrap hN T = T) := rfl
@[simp, grind =]
theorem isDiscreteSteadyState_iff {M N : ℕ} (H : Fin M → Fin N → ℝ → ℝ → ℝ) (αx αy Δx Δy : ℝ)
    (f : Fin M → Fin N → ℝ) (hM : 3 ≤ M) (hN : 3 ≤ N) (T : Fin M → Fin N → ℝ) :
    IsDiscreteSteadyState H αx αy Δx Δy f hM hN T ↔
      (∀ (i : Fin M) (j : Fin N)
          (hi₀ : 0 < i.1) (hi₁ : i.1 + 1 < M) (hj₀ : 0 < j.1) (hj₁ : j.1 + 1 < N),
          lfResidual2D H αx αy Δx Δy T f i j hi₀ hi₁ hj₀ hj₁ = 0) ∧
        applyAllColBoundaryExtrap hM T = T ∧ applyAllRowBoundaryExtrap hN T = T := Iff.rfl

private lemma applyAllRowBoundaryExtrap_transpose {M N : ℕ} (hN : 3 ≤ N) (T : Fin M → Fin N → ℝ) :
    applyAllColBoundaryExtrap hN (transposeGrid T) = transposeGrid T ↔
      applyAllRowBoundaryExtrap hN T = T := by
  rw [applyAllRowBoundaryExtrap_def, transposeGrid_eq_iff]

private lemma applyAllColBoundaryExtrap_transpose {M N : ℕ} (hM : 3 ≤ M) (T : Fin M → Fin N → ℝ) :
    applyAllRowBoundaryExtrap hM (transposeGrid T) = transposeGrid T ↔
      applyAllColBoundaryExtrap hM T = T := by
  rw [applyAllRowBoundaryExtrap_def, transposeGrid_eq_iff, transposeGrid_transposeGrid]

/-- Transpose invariance of `IsDiscreteSteadyState`. -/
theorem isDiscreteSteadyState_transposeGrid_iff {M N : ℕ}
    (H : Fin M → Fin N → ℝ → ℝ → ℝ) (αx αy Δx Δy : ℝ)
    (f : Fin M → Fin N → ℝ) (hM : 3 ≤ M) (hN : 3 ≤ N) (T : Fin M → Fin N → ℝ) :
    IsDiscreteSteadyState (transposeHam H) αy αx Δy Δx (transposeGrid f) hN hM
        (transposeGrid T) ↔ IsDiscreteSteadyState H αx αy Δx Δy f hM hN T := by
  simp only [isDiscreteSteadyState_iff, applyAllRowBoundaryExtrap_transpose,
    applyAllColBoundaryExtrap_transpose]
  refine ⟨fun ⟨hres, hrow, hcol⟩ ↦ ⟨fun i j hi₀ hi₁ hj₀ hj₁ ↦ ?_, hcol, hrow⟩,
    fun ⟨hres, hcol, hrow⟩ ↦ ⟨fun j i hj₀ hj₁ hi₀ hi₁ ↦ ?_, hrow, hcol⟩⟩
  · exact (lfResidual2D_transposeGrid H αx αy Δx Δy T f i j hi₀ hi₁ hj₀ hj₁).trans
      (hres j i hj₀ hj₁ hi₀ hi₁)
  · exact (lfResidual2D_transposeGrid H αx αy Δx Δy T f i j hi₀ hi₁ hj₀ hj₁).symm.trans
      (hres i j hi₀ hi₁ hj₀ hj₁)

private lemma applyAllColBoundaryExtrap_eq_self_iff {M N : ℕ}
    (hM : 3 ≤ M) (T : Fin M → Fin N → ℝ) :
    applyAllColBoundaryExtrap hM T = T ↔
      ∀ col : Fin N,
        T ⟨0, by omega⟩ col = boundaryExtrap (T ⟨1, by omega⟩ col) (T ⟨2, by omega⟩ col) ∧
        T ⟨M - 1, by omega⟩ col =
          boundaryExtrap (T ⟨M - 2, by omega⟩ col) (T ⟨M - 3, by omega⟩ col) := by
  refine ⟨fun h col ↦ ⟨?_, ?_⟩, fun h ↦ ?_⟩
  · conv_lhs => rw [← h]
    exact applyAllColBoundaryExtrap_top T hM col
  · conv_lhs => rw [← h]
    exact applyAllColBoundaryExtrap_bot T hM col
  · ext i col; rw [applyAllColBoundaryExtrap_def]; dsimp only; split_ifs with h0 hm
    · rw [show i = ⟨0, by omega⟩ from Fin.ext h0, (h col).1]
    · rw [show i = ⟨M - 1, by omega⟩ from Fin.ext hm, (h col).2]
    · rfl

private lemma applyAllRowBoundaryExtrap_eq_self_iff {M N : ℕ}
    (hN : 3 ≤ N) (T : Fin M → Fin N → ℝ) :
    applyAllRowBoundaryExtrap hN T = T ↔
      ∀ row : Fin M,
        T row ⟨0, by omega⟩ = boundaryExtrap (T row ⟨1, by omega⟩) (T row ⟨2, by omega⟩) ∧
        T row ⟨N - 1, by omega⟩ =
          boundaryExtrap (T row ⟨N - 2, by omega⟩) (T row ⟨N - 3, by omega⟩) := by
  rw [← applyAllRowBoundaryExtrap_transpose]
  exact applyAllColBoundaryExtrap_eq_self_iff hN (transposeGrid T)

private lemma foldl_eq_self_of_forall {α β : Type*} (step : α → β → α) (x : α)
    (L : List β) (hstep : ∀ b ∈ L, step x b = x) : L.foldl step x = x := by
  induction L with
  | nil => rfl
  | cons b bs ih =>
      rw [List.foldl_cons, hstep b (List.mem_cons_self),
        ih fun c hc ↦ hstep c (List.mem_cons_of_mem b hc)]

private lemma colSweep_foldl_eq_self_of_steady {M N : ℕ}
    {H : Fin M → Fin N → ℝ → ℝ → ℝ} {αx αy Δx Δy : ℝ} {f : Fin M → Fin N → ℝ}
    {hM : 3 ≤ M} {hN : 3 ≤ N} {T : Fin M → Fin N → ℝ}
    (hT : IsDiscreteSteadyState H αx αy Δx Δy f hM hN T)
    (HuGrid : Fin M → Fin N → ℝ → ℝ → ℝ) (hΔx : Δx ≠ 0) (hΔy : Δy ≠ 0)
    (L : List (Fin (N - 2))) :
    applyOuterColBoundaries hN
      (L.foldl (updateSingleColumn H HuGrid αx αy Δx Δy f hM) T) = T := by
  rcases hT with ⟨hres, hcolB, hrowB⟩
  have hends := (applyAllColBoundaryExtrap_eq_self_iff hM T).mp hcolB
  rw [foldl_eq_self_of_forall _ T L (fun k _ ↦ ?_),
    applyOuterColBoundaries_eq_applyAllRowBoundaryExtrap, hrowB]
  refine updateSingleColumn_eq_self_of_colResidualVec_eq_zero H HuGrid αx αy Δx Δy f hM T k ?_
    (hends ⟨k.1 + 1, by omega⟩).1 (hends ⟨k.1 + 1, by omega⟩).2
  ext r; rw [colSweepResidualVec_apply_eq_lfResidual2D H αx αy hΔx hΔy f hM T k r]
  exact hres _ _ _ _ _ _

section SteadyStateFixedPoints
variable {M N : ℕ} {H : Fin M → Fin N → ℝ → ℝ → ℝ} {αx αy Δx Δy : ℝ}
  {f : Fin M → Fin N → ℝ} {hM : 3 ≤ M} {hN : 3 ≤ N} {T : Fin M → Fin N → ℝ}
  (hT : IsDiscreteSteadyState H αx αy Δx Δy f hM hN T)
include hT

/-- Every discrete steady state `T` (`Δx ≠ 0`, `Δy ≠ 0`) is fixed by `colForwardSweep`. -/
theorem IsDiscreteSteadyState.colForwardSweep_eq (HuGrid : Fin M → Fin N → ℝ → ℝ → ℝ)
    (hΔx : Δx ≠ 0) (hΔy : Δy ≠ 0) : colForwardSweep H HuGrid αx αy Δx Δy f hM hN T = T :=
  colSweep_foldl_eq_self_of_steady hT HuGrid hΔx hΔy (List.finRange (N - 2))

/-- Every discrete steady state `T` (`Δx ≠ 0`, `Δy ≠ 0`) is fixed by `colBackwardSweep`. -/
theorem IsDiscreteSteadyState.colBackwardSweep_eq (HuGrid : Fin M → Fin N → ℝ → ℝ → ℝ)
    (hΔx : Δx ≠ 0) (hΔy : Δy ≠ 0) : colBackwardSweep H HuGrid αx αy Δx Δy f hM hN T = T :=
  colSweep_foldl_eq_self_of_steady hT HuGrid hΔx hΔy (List.finRange (N - 2)).reverse

/-- Every discrete steady state `T` (`Δx ≠ 0`, `Δy ≠ 0`) is fixed by `alg1ColSweepIter`. -/
theorem IsDiscreteSteadyState.alg1ColSweepIter_eq (HuGrid : Fin M → Fin N → ℝ → ℝ → ℝ)
    (hΔx : Δx ≠ 0) (hΔy : Δy ≠ 0) : alg1ColSweepIter H HuGrid αx αy Δx Δy f hM hN T = T := by
  rw [alg1ColSweepIter_def, hT.colForwardSweep_eq HuGrid hΔx hΔy,
    hT.colBackwardSweep_eq HuGrid hΔx hΔy]

/-- Every discrete steady state `T` (`Δx ≠ 0`, `Δy ≠ 0`) is fixed by `rowForwardSweep`. -/
theorem IsDiscreteSteadyState.rowForwardSweep_eq (HvGrid : Fin M → Fin N → ℝ → ℝ → ℝ)
    (hΔx : Δx ≠ 0) (hΔy : Δy ≠ 0) : rowForwardSweep H HvGrid αx αy Δx Δy f hM hN T = T := by
  rw [rowForwardSweep_eq_transpose_colForwardSweep,
    ((isDiscreteSteadyState_transposeGrid_iff H αx αy Δx Δy f hM hN T).mpr
      hT).colForwardSweep_eq (transposeHam HvGrid) hΔy hΔx, transposeGrid_transposeGrid]

/-- Every discrete steady state `T` (`Δx ≠ 0`, `Δy ≠ 0`) is fixed by `rowBackwardSweep`. -/
theorem IsDiscreteSteadyState.rowBackwardSweep_eq (HvGrid : Fin M → Fin N → ℝ → ℝ → ℝ)
    (hΔx : Δx ≠ 0) (hΔy : Δy ≠ 0) : rowBackwardSweep H HvGrid αx αy Δx Δy f hM hN T = T := by
  rw [rowBackwardSweep_eq_transpose_colBackwardSweep,
    ((isDiscreteSteadyState_transposeGrid_iff H αx αy Δx Δy f hM hN T).mpr
      hT).colBackwardSweep_eq (transposeHam HvGrid) hΔy hΔx, transposeGrid_transposeGrid]

/-- Every discrete steady state `T` (`Δx ≠ 0`, `Δy ≠ 0`) is fixed by `alg2RowSweepIter`. -/
theorem IsDiscreteSteadyState.alg2RowSweepIter_eq (HvGrid : Fin M → Fin N → ℝ → ℝ → ℝ)
    (hΔx : Δx ≠ 0) (hΔy : Δy ≠ 0) : alg2RowSweepIter H HvGrid αx αy Δx Δy f hM hN T = T := by
  rw [alg2RowSweepIter_eq_rowBackward_rowForward, hT.rowForwardSweep_eq HvGrid hΔx hΔy,
    hT.rowBackwardSweep_eq HvGrid hΔx hΔy]

/-- Every discrete steady state `T` (`Δx ≠ 0`, `Δy ≠ 0`) is fixed by `alg3ColRowSweepIter`. -/
theorem IsDiscreteSteadyState.alg3ColRowSweepIter_eq (HuGrid HvGrid : Fin M → Fin N → ℝ → ℝ → ℝ)
    (hΔx : Δx ≠ 0) (hΔy : Δy ≠ 0) :
    alg3ColRowSweepIter H HuGrid HvGrid αx αy Δx Δy f hM hN T = T := by
  rw [alg3ColRowSweepIter_def, hT.alg1ColSweepIter_eq HuGrid hΔx hΔy,
    hT.alg2RowSweepIter_eq HvGrid hΔx hΔy]

/-- Every discrete steady state `T` remains invariant across all `n`-th iterates of `alg1Iterates`.
-/
theorem IsDiscreteSteadyState.alg1Iterates_eq (HuGrid : Fin M → Fin N → ℝ → ℝ → ℝ)
    (hΔx : Δx ≠ 0) (hΔy : Δy ≠ 0) (n : ℕ) :
    alg1Iterates H HuGrid αx αy Δx Δy f hM hN T n = T :=
  Function.iterate_fixed (hT.alg1ColSweepIter_eq HuGrid hΔx hΔy) n

/-- Every discrete steady state `T` remains invariant across all `n`-th iterates of `alg2Iterates`.
-/
theorem IsDiscreteSteadyState.alg2Iterates_eq (HvGrid : Fin M → Fin N → ℝ → ℝ → ℝ)
    (hΔx : Δx ≠ 0) (hΔy : Δy ≠ 0) (n : ℕ) :
    alg2Iterates H HvGrid αx αy Δx Δy f hM hN T n = T :=
  Function.iterate_fixed (hT.alg2RowSweepIter_eq HvGrid hΔx hΔy) n

/-- Every discrete steady state `T` remains invariant across all `n`-th iterates of `alg3Iterates`.
-/
theorem IsDiscreteSteadyState.alg3Iterates_eq (HuGrid HvGrid : Fin M → Fin N → ℝ → ℝ → ℝ)
    (hΔx : Δx ≠ 0) (hΔy : Δy ≠ 0) (n : ℕ) :
    alg3Iterates H HuGrid HvGrid αx αy Δx Δy f hM hN T n = T :=
  Function.iterate_fixed (hT.alg3ColRowSweepIter_eq HuGrid HvGrid hΔx hΔy) n
end SteadyStateFixedPoints

private lemma foldl_updateSingleColumn_apply_of_not_mem {M N : ℕ}
    (H HuGrid : Fin M → Fin N → ℝ → ℝ → ℝ) (αx αy Δx Δy : ℝ)
    (f : Fin M → Fin N → ℝ) (hM : 3 ≤ M)
    (L : List (Fin (N - 2))) (T : Fin M → Fin N → ℝ) (i : Fin M) (k : Fin (N - 2)) (hk : k ∉ L) :
    L.foldl (updateSingleColumn H HuGrid αx αy Δx Δy f hM) T i ⟨k.1 + 1, by omega⟩ =
      T i ⟨k.1 + 1, by omega⟩ := by
  induction L generalizing T with
  | nil => rfl
  | cons k₀ ks ih =>
      rw [List.foldl_cons, ih _ (fun h ↦ hk (List.mem_cons_of_mem k₀ h))]
      exact updateSingleColumn_apply_of_ne H HuGrid αx αy Δx Δy f hM T k₀ i
        (Fin.ne_of_val_ne (by
          dsimp; exact Nat.succ_ne_succ_iff.mpr (Fin.val_ne_of_ne (fun h ↦ hk (h ▸ .head _)))))

private lemma foldl_updateSingleColumn_eq_self_of_col_match {M N : ℕ}
    (H HuGrid : Fin M → Fin N → ℝ → ℝ → ℝ) (αx αy Δx Δy : ℝ)
    (f : Fin M → Fin N → ℝ) (hM : 3 ≤ M) :
    ∀ (L : List (Fin (N - 2))), L.Nodup → ∀ (T : Fin M → Fin N → ℝ),
      (∀ (i : Fin M) (k : Fin (N - 2)), k ∈ L →
        L.foldl (updateSingleColumn H HuGrid αx αy Δx Δy f hM) T i ⟨k.1 + 1, by omega⟩ =
          T i ⟨k.1 + 1, by omega⟩) →
      ∀ k ∈ L, updateSingleColumn H HuGrid αx αy Δx Δy f hM T k = T
  | [], _, _, _, _, hk => absurd hk List.not_mem_nil
  | k₀ :: ks, hnodup, T, hmatch, k, hk => by
      obtain ⟨hk₀_not_mem, hks_nodup⟩ := List.nodup_cons.mp hnodup
      have hT₁ : updateSingleColumn H HuGrid αx αy Δx Δy f hM T k₀ = T := by
        ext i col
        by_cases hcol : col = ⟨k₀.1 + 1, by omega⟩
        · subst hcol
          have h1 := hmatch i k₀ List.mem_cons_self
          rwa [List.foldl_cons, foldl_updateSingleColumn_apply_of_not_mem H HuGrid αx αy Δx Δy f hM
            ks _ i k₀ hk₀_not_mem] at h1
        · exact updateSingleColumn_apply_of_ne H HuGrid αx αy Δx Δy f hM T k₀ i hcol
      rcases List.mem_cons.mp hk with rfl | hks
      · exact hT₁
      · refine foldl_updateSingleColumn_eq_self_of_col_match H HuGrid αx αy Δx Δy f hM ks
          hks_nodup T (fun i c hc ↦ ?_) k hks
        have h1 := hmatch i c (List.mem_cons_of_mem k₀ hc); rwa [List.foldl_cons, hT₁] at h1

/-- Fixed-point characterization of `colForwardSweep` under strict row diagonal dominance. -/
theorem colForwardSweep_eq_self_iff {M N : ℕ}
    (H HuGrid : Fin M → Fin N → ℝ → ℝ → ℝ) {αx αy Δx Δy : ℝ}
    (f : Fin M → Fin N → ℝ) (hM : 3 ≤ M) (hN : 3 ≤ N) (T : Fin M → Fin N → ℝ)
    (hΔx : 0 < Δx) (hΔy : 0 < Δy) (hαy : 0 < αy)
    (hHu : ∀ (k : Fin (N - 2)) (r : Fin (M - 2)), |colSweepDerivU HuGrid Δx Δy T k r| ≤ αx) :
    colForwardSweep H HuGrid αx αy Δx Δy f hM hN T = T ↔
      (∀ (i : Fin M) (j : Fin N)
          (hi₀ : 0 < i.1) (hi₁ : i.1 + 1 < M) (hj₀ : 0 < j.1) (hj₁ : j.1 + 1 < N),
          lfResidual2D H αx αy Δx Δy T f i j hi₀ hi₁ hj₀ hj₁ = 0) ∧
        (∀ k : Fin (N - 2),
          T ⟨0, by omega⟩ ⟨k.1 + 1, by omega⟩ =
            boundaryExtrap (T ⟨1, by omega⟩ ⟨k.1 + 1, by omega⟩)
              (T ⟨2, by omega⟩ ⟨k.1 + 1, by omega⟩) ∧
          T ⟨M - 1, by omega⟩ ⟨k.1 + 1, by omega⟩ =
            boundaryExtrap (T ⟨M - 2, by omega⟩ ⟨k.1 + 1, by omega⟩)
              (T ⟨M - 3, by omega⟩ ⟨k.1 + 1, by omega⟩)) ∧
        applyAllRowBoundaryExtrap hN T = T := by
  refine ⟨fun h ↦ ?_, fun ⟨hres, hcolEnds, hrowB⟩ ↦ ?_⟩
  · have h' := h
    rw [colForwardSweep_def, applyOuterColBoundaries_eq_applyAllRowBoundaryExtrap] at h'
    set S := (List.finRange (N - 2)).foldl (updateSingleColumn H HuGrid αx αy Δx Δy f hM) T
    have hmatch : ∀ (i : Fin M) (k : Fin (N - 2)), k ∈ List.finRange (N - 2) →
        S i ⟨k.1 + 1, by omega⟩ = T i ⟨k.1 + 1, by omega⟩ := fun i k _ ↦ by
      have hextr : extractRow (applyAllRowBoundaryExtrap hN S) i k = extractRow T i k := by rw [h']
      rwa [extractRow_applyAllRowBoundaryExtrap, extractRow_apply, extractRow_apply] at hextr
    have hsingle : ∀ k : Fin (N - 2), updateSingleColumn H HuGrid αx αy Δx Δy f hM T k = T :=
      fun k ↦ foldl_updateSingleColumn_eq_self_of_col_match H HuGrid αx αy Δx Δy f hM
        (List.finRange (N - 2)) (List.nodup_finRange (N - 2)) T hmatch k (List.mem_finRange k)
    have hS : S = T := foldl_eq_self_of_forall _ T (List.finRange (N - 2)) (fun k _ ↦ hsingle k)
    have hparts := fun k ↦
      (updateSingleColumn_eq_self_iff H HuGrid f hM T k hΔx hΔy hαy (hHu k)).mp (hsingle k)
    refine ⟨fun i j hi₀ hi₁ hj₀ hj₁ ↦ ?_, fun k ↦ (hparts k).2, by rw [hS] at h'; exact h'⟩
    let r : Fin (M - 2) := ⟨i.1 - 1, by omega⟩; let k : Fin (N - 2) := ⟨j.1 - 1, by omega⟩
    have hcr := congrFun (hparts k).1 r
    rw [colSweepResidualVec_apply_eq_lfResidual2D H αx αy hΔx.ne' hΔy.ne' f hM T k r] at hcr
    have hi_eq : (⟨r.1 + 1, by omega⟩ : Fin M) = i := Fin.ext (by dsimp [r]; omega)
    have hj_eq : (⟨k.1 + 1, by omega⟩ : Fin N) = j := Fin.ext (by dsimp [k]; omega)
    have hres_congr :
        lfResidual2D H αx αy Δx Δy T f ⟨r.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩
            (Nat.succ_pos _) (by have := r.isLt; dsimp; omega)
            (Nat.succ_pos _) (by have := k.isLt; dsimp; omega) =
          lfResidual2D H αx αy Δx Δy T f i j hi₀ hi₁ hj₀ hj₁ := by congr 1
    exact hres_congr.symm.trans hcr
  · rw [colForwardSweep_def, foldl_eq_self_of_forall _ T (List.finRange (N - 2)) (fun k _ ↦ ?_),
      applyOuterColBoundaries_eq_applyAllRowBoundaryExtrap, hrowB]
    refine updateSingleColumn_eq_self_of_colResidualVec_eq_zero H HuGrid αx αy Δx Δy f hM T k ?_
      (hcolEnds k).1 (hcolEnds k).2
    ext r; rw [colSweepResidualVec_apply_eq_lfResidual2D H αx αy hΔx.ne' hΔy.ne' f hM T k r]
    exact hres _ _ _ _ _ _

/-- Fixed-point characterization of `rowForwardSweep` under strict row diagonal dominance. -/
theorem rowForwardSweep_eq_self_iff {M N : ℕ}
    (H HvGrid : Fin M → Fin N → ℝ → ℝ → ℝ) {αx αy Δx Δy : ℝ}
    (f : Fin M → Fin N → ℝ) (hM : 3 ≤ M) (hN : 3 ≤ N) (T : Fin M → Fin N → ℝ)
    (hΔx : 0 < Δx) (hΔy : 0 < Δy) (hαx : 0 < αx)
    (hHv : ∀ (k : Fin (M - 2)) (c : Fin (N - 2)), |rowSweepDerivV HvGrid Δx Δy T k c| ≤ αy) :
    rowForwardSweep H HvGrid αx αy Δx Δy f hM hN T = T ↔
      (∀ (i : Fin M) (j : Fin N)
          (hi₀ : 0 < i.1) (hi₁ : i.1 + 1 < M) (hj₀ : 0 < j.1) (hj₁ : j.1 + 1 < N),
          lfResidual2D H αx αy Δx Δy T f i j hi₀ hi₁ hj₀ hj₁ = 0) ∧
        (∀ k : Fin (M - 2),
          T ⟨k.1 + 1, by omega⟩ ⟨0, by omega⟩ =
            boundaryExtrap (T ⟨k.1 + 1, by omega⟩ ⟨1, by omega⟩)
              (T ⟨k.1 + 1, by omega⟩ ⟨2, by omega⟩) ∧
          T ⟨k.1 + 1, by omega⟩ ⟨N - 1, by omega⟩ =
            boundaryExtrap (T ⟨k.1 + 1, by omega⟩ ⟨N - 2, by omega⟩)
              (T ⟨k.1 + 1, by omega⟩ ⟨N - 3, by omega⟩)) ∧
        applyAllColBoundaryExtrap hM T = T := by
  rw [rowForwardSweep_eq_transpose_colForwardSweep, transposeGrid_eq_iff,
    colForwardSweep_eq_self_iff (transposeHam H) (transposeHam HvGrid) (transposeGrid f) hN hM
      (transposeGrid T) hΔy hΔx hαx hHv, applyAllColBoundaryExtrap_transpose]
  refine ⟨fun ⟨hres, hrowEnds, hcolB⟩ ↦ ⟨fun i j hi₀ hi₁ hj₀ hj₁ ↦ ?_, hrowEnds, hcolB⟩,
    fun ⟨hres, hrowEnds, hcolB⟩ ↦ ⟨fun j i hj₀ hj₁ hi₀ hi₁ ↦ ?_, hrowEnds, hcolB⟩⟩
  · exact (lfResidual2D_transposeGrid H αx αy Δx Δy T f i j hi₀ hi₁ hj₀ hj₁).trans
      (hres j i hj₀ hj₁ hi₀ hi₁)
  · exact (lfResidual2D_transposeGrid H αx αy Δx Δy T f i j hi₀ hi₁ hj₀ hj₁).symm.trans
      (hres i j hi₀ hi₁ hj₀ hj₁)

/-- Equivalence between `IsDiscreteSteadyState` and simultaneous fixed-point invariance of
`colForwardSweep` and `rowForwardSweep` under strict row diagonal dominance. -/
theorem isDiscreteSteadyState_iff_colForward_and_rowForward {M N : ℕ}
    (H HuGrid HvGrid : Fin M → Fin N → ℝ → ℝ → ℝ) {αx αy Δx Δy : ℝ}
    (f : Fin M → Fin N → ℝ) (hM : 3 ≤ M) (hN : 3 ≤ N) (T : Fin M → Fin N → ℝ)
    (hΔx : 0 < Δx) (hΔy : 0 < Δy) (hαx : 0 < αx) (hαy : 0 < αy)
    (hHu : ∀ (k : Fin (N - 2)) (r : Fin (M - 2)), |colSweepDerivU HuGrid Δx Δy T k r| ≤ αx)
    (hHv : ∀ (k : Fin (M - 2)) (c : Fin (N - 2)), |rowSweepDerivV HvGrid Δx Δy T k c| ≤ αy) :
    IsDiscreteSteadyState H αx αy Δx Δy f hM hN T ↔
      colForwardSweep H HuGrid αx αy Δx Δy f hM hN T = T ∧
        rowForwardSweep H HvGrid αx αy Δx Δy f hM hN T = T := by
  refine ⟨fun hT ↦ ⟨hT.colForwardSweep_eq HuGrid hΔx.ne' hΔy.ne',
      hT.rowForwardSweep_eq HvGrid hΔx.ne' hΔy.ne'⟩, fun ⟨hcol, hrow⟩ ↦ ?_⟩
  exact ⟨(colForwardSweep_eq_self_iff H HuGrid f hM hN T hΔx hΔy hαy hHu).mp hcol |>.1,
    (rowForwardSweep_eq_self_iff H HvGrid f hM hN T hΔx hΔy hαx hHv).mp hrow |>.2.2,
    (colForwardSweep_eq_self_iff H HuGrid f hM hN T hΔx hΔy hαy hHu).mp hcol |>.2.2⟩

/-- Steady-state equivalence for `generalizedEikonal2D` with regularized derivatives
`regEikonalDerivU`/`regEikonalDerivV` and `αx = lfViscosityParam α boundX`,
`αy = lfViscosityParam α boundY` (`1 < α`, `0 < Fval`). -/
theorem regEikonal_sweeping_steadyState_iff {M N : ℕ}
    (v1 v2 Fval : Fin M → Fin N → ℝ) {δ α boundX boundY Δx Δy : ℝ}
    (f : Fin M → Fin N → ℝ) (hM : 3 ≤ M) (hN : 3 ≤ N) (T : Fin M → Fin N → ℝ)
    (hδ : 0 < δ) (hΔx : 0 < Δx) (hΔy : 0 < Δy) (hα : 1 < α)
    (hbX0 : 0 ≤ boundX) (hbX : ∀ i j, |v1 i j / Fval i j| ≤ boundX)
    (hbY0 : 0 ≤ boundY) (hbY : ∀ i j, |v2 i j / Fval i j| ≤ boundY)
    (hF : ∀ i j, 0 < Fval i j) :
    let H : Fin M → Fin N → ℝ → ℝ → ℝ := fun i j ↦ generalizedEikonal2D (v1 i j) (v2 i j) (Fval i j)
    let HuGrid : Fin M → Fin N → ℝ → ℝ → ℝ :=
      fun i j ↦ regEikonalDerivU δ (v1 i j) (v2 i j) (Fval i j)
    let HvGrid : Fin M → Fin N → ℝ → ℝ → ℝ :=
      fun i j ↦ regEikonalDerivV δ (v1 i j) (v2 i j) (Fval i j)
    let αx : ℝ := lfViscosityParam α boundX
    let αy : ℝ := lfViscosityParam α boundY
    IsDiscreteSteadyState H αx αy Δx Δy f hM hN T ↔
      colForwardSweep H HuGrid αx αy Δx Δy f hM hN T = T ∧
        rowForwardSweep H HvGrid αx αy Δx Δy f hM hN T = T := by
  intro H HuGrid HvGrid αx αy
  have hαx_pos : 0 < αx := lt_trans
    (add_pos_of_pos_of_nonneg one_pos
      (abs_nonneg (v1 ⟨0, by omega⟩ ⟨0, by omega⟩ / Fval ⟨0, by omega⟩ ⟨0, by omega⟩)))
    (one_add_abs_lt_lfViscosityParam hα hbX0 (hbX ⟨0, by omega⟩ ⟨0, by omega⟩))
  have hαy_pos : 0 < αy := lt_trans
    (add_pos_of_pos_of_nonneg one_pos
      (abs_nonneg (v2 ⟨0, by omega⟩ ⟨0, by omega⟩ / Fval ⟨0, by omega⟩ ⟨0, by omega⟩)))
    (one_add_abs_lt_lfViscosityParam hα hbY0 (hbY ⟨0, by omega⟩ ⟨0, by omega⟩))
  exact isDiscreteSteadyState_iff_colForward_and_rowForward H HuGrid HvGrid f hM hN T
    hΔx hΔy hαx_pos hαy_pos
    (fun k r ↦ (abs_regEikonalDerivU_lt_lfViscosityParam hδ hα hbX0 (hbX _ _) (hF _ _)).le)
    (fun k c ↦ (abs_regEikonalDerivV_lt_lfViscosityParam hδ hα hbY0 (hbY _ _) (hF _ _)).le)

end SteadyStateAndConverse

/-! ### 6. Per-Sweep Linear Thomas Flop Complexity ($O(M N)$) -/

section FlopComplexity

/-- Scalar operation count of one `alg1ColSweepIter` iteration on `M × N`. -/
def alg1FlopCount (M N : ℕ) : ℕ := 2 * (N - 2) * Matrix.thomasFlopCount (M - 2)
lemma alg1FlopCount_def (M N : ℕ) :
    alg1FlopCount M N = 2 * (N - 2) * Matrix.thomasFlopCount (M - 2) := rfl

/-- Scalar operation count of one `alg2RowSweepIter` iteration on `M × N`. -/
def alg2FlopCount (M N : ℕ) : ℕ := 2 * (M - 2) * Matrix.thomasFlopCount (N - 2)
lemma alg2FlopCount_def (M N : ℕ) :
    alg2FlopCount M N = 2 * (M - 2) * Matrix.thomasFlopCount (N - 2) := rfl

/-- Scalar operation count of one `alg3ColRowSweepIter` iteration on `M × N`. -/
def alg3FlopCount (M N : ℕ) : ℕ := alg1FlopCount M N + alg2FlopCount M N
lemma alg3FlopCount_def (M N : ℕ) : alg3FlopCount M N = alg1FlopCount M N + alg2FlopCount M N := rfl

/-- Coordinate symmetry of per-iteration flop counts: `alg1FlopCount N M = alg2FlopCount M N`. -/
theorem alg1FlopCount_swap (M N : ℕ) : alg1FlopCount N M = alg2FlopCount M N := rfl

/-- Linear $O(M N)$ scalar flop complexity bound `alg1FlopCount M N ≤ 16 * M * N`. -/
theorem alg1FlopCount_le (M N : ℕ) : alg1FlopCount M N ≤ 16 * M * N := by
  calc alg1FlopCount M N = 2 * (N - 2) * Matrix.thomasFlopCount (M - 2) := rfl
    _ ≤ 2 * N * (8 * M) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.sub_le N 2)) (colNewton_thomasFlopCount_le M)
    _ = 16 * M * N := by ring

/-- Linear $O(M N)$ scalar flop complexity bound `alg2FlopCount M N ≤ 16 * M * N`. -/
theorem alg2FlopCount_le (M N : ℕ) : alg2FlopCount M N ≤ 16 * M * N := by
  rw [← alg1FlopCount_swap]; simpa only [Nat.mul_comm M N, mul_assoc] using alg1FlopCount_le N M

/-- Linear $O(M N)$ scalar flop complexity bound `alg3FlopCount M N ≤ 32 * M * N`. -/
theorem alg3FlopCount_le (M N : ℕ) : alg3FlopCount M N ≤ 32 * M * N := by
  rw [alg3FlopCount_def]
  calc alg1FlopCount M N + alg2FlopCount M N ≤ 16 * M * N + 16 * M * N :=
        Nat.add_le_add (alg1FlopCount_le M N) (alg2FlopCount_le M N)
    _ = 32 * M * N := by ring

end FlopComplexity

/-! ### 7. Intended-Domain `4 × 4` Non-Vacuity Witnesses -/

section Witnesses

private noncomputable def vShape4 (i : Fin 4) : ℝ := if i.1 = 0 then 1 else (i.1 : ℝ) - 1

private lemma phi_col_boundary_extrap {a b : ℝ} (ha : 0 ≤ a) :
    let T : Fin 4 → Fin 4 → ℝ := fun i j ↦ a * vShape4 i + b * vShape4 j
    applyAllColBoundaryExtrap (by omega) T = T := by
  intro T; rw [applyAllColBoundaryExtrap_eq_self_iff]
  have h0 : vShape4 ⟨0, by omega⟩ = 1 := rfl
  have h1 : vShape4 ⟨1, by omega⟩ = 0 := by simp [vShape4]
  have h2 : vShape4 ⟨2, by omega⟩ = 1 := by simp [vShape4]; norm_num
  have h3 : vShape4 ⟨3, by omega⟩ = 2 := by simp [vShape4]; norm_num
  intro col; simp only [T, h0, h1, h2, h3, boundaryExtrap_apply]
  refine ⟨?_, ?_⟩
  · rw [max_eq_right (by linarith)]
  · rw [max_eq_left (by linarith)]; ring

private lemma phi_row_boundary_extrap {a b : ℝ} (hb : 0 ≤ b) :
    let T : Fin 4 → Fin 4 → ℝ := fun i j ↦ a * vShape4 i + b * vShape4 j
    applyAllRowBoundaryExtrap (by omega) T = T := by
  intro T; rw [← applyAllRowBoundaryExtrap_transpose]
  have htr : transposeGrid T = fun i j ↦ b * vShape4 i + a * vShape4 j := by
    ext i j; simp [T, transposeGrid_apply, add_comm]
  rw [htr]; exact phi_col_boundary_extrap hb

private lemma eq_boundaryExtrap_of_alg1ColSweepIter_eq {M N : ℕ}
    (H HuGrid : Fin M → Fin N → ℝ → ℝ → ℝ) (αx αy Δx Δy : ℝ)
    (f : Fin M → Fin N → ℝ) (hM : 3 ≤ M) (hN : 4 ≤ N) (G T : Fin M → Fin N → ℝ)
    (heq : alg1ColSweepIter H HuGrid αx αy Δx Δy f hM (by omega) G = T) (row : Fin M) :
    T row ⟨0, by omega⟩ = boundaryExtrap (T row ⟨1, by omega⟩) (T row ⟨2, by omega⟩) := by
  rw [alg1ColSweepIter_def, colBackwardSweep_def,
    applyOuterColBoundaries_eq_applyAllRowBoundaryExtrap] at heq
  set S := (List.finRange (N - 2)).reverse.foldl (updateSingleColumn H HuGrid αx αy Δx Δy f hM)
    (colForwardSweep H HuGrid αx αy Δx Δy f hM (by omega) G)
  have h1 : S row ⟨1, by omega⟩ = T row ⟨1, by omega⟩ := by
    have hextr := congrFun (extractRow_applyAllRowBoundaryExtrap S (by omega) row) ⟨0, by omega⟩
    rw [heq] at hextr; simpa [extractRow_apply] using hextr.symm
  have h2 : S row ⟨2, by omega⟩ = T row ⟨2, by omega⟩ := by
    have hextr := congrFun (extractRow_applyAllRowBoundaryExtrap S (by omega) row) ⟨1, by omega⟩
    rw [heq] at hextr; simpa [extractRow_apply] using hextr.symm
  have h0 : applyAllRowBoundaryExtrap (by omega) S row ⟨0, by omega⟩ = T row ⟨0, by omega⟩ := by
    rw [heq]
  rw [applyAllRowBoundaryExtrap_left, h1, h2] at h0; exact h0.symm

private lemma not_alg1_fixed_of_row_extrap_fail {M N : ℕ}
    (H HuGrid : Fin M → Fin N → ℝ → ℝ → ℝ) (αx αy Δx Δy : ℝ)
    (f : Fin M → Fin N → ℝ) (hM : 3 ≤ M) (hN : 4 ≤ N) (T : Fin M → Fin N → ℝ) (row : Fin M)
    (hfail : T row ⟨0, by omega⟩ ≠ boundaryExtrap (T row ⟨1, by omega⟩) (T row ⟨2, by omega⟩)) :
    alg1ColSweepIter H HuGrid αx αy Δx Δy f hM (by omega) T ≠ T :=
  fun heq ↦ hfail (eq_boundaryExtrap_of_alg1ColSweepIter_eq H HuGrid αx αy Δx Δy f hM hN T T heq
    row)

private lemma not_alg2_fixed_of_col_extrap_fail {M N : ℕ}
    (H HvGrid : Fin M → Fin N → ℝ → ℝ → ℝ) (αx αy Δx Δy : ℝ)
    (f : Fin M → Fin N → ℝ) (hM : 4 ≤ M) (hN : 3 ≤ N) (T : Fin M → Fin N → ℝ) (col : Fin N)
    (hfail : T ⟨0, by omega⟩ col ≠ boundaryExtrap (T ⟨1, by omega⟩ col) (T ⟨2, by omega⟩ col)) :
    alg2RowSweepIter H HvGrid αx αy Δx Δy f (by omega) hN T ≠ T := by
  intro heq; rw [alg2RowSweepIter_def] at heq
  exact hfail (eq_boundaryExtrap_of_alg1ColSweepIter_eq (transposeHam H) (transposeHam HvGrid)
    αy αx Δy Δx (transposeGrid f) hN hM (transposeGrid T) (transposeGrid T)
    (by simpa only [transposeGrid_transposeGrid] using congrArg transposeGrid heq) col)

private lemma not_alg3_fixed_of_col_extrap_fail {M N : ℕ}
    (H HuGrid HvGrid : Fin M → Fin N → ℝ → ℝ → ℝ) (αx αy Δx Δy : ℝ)
    (f : Fin M → Fin N → ℝ) (hM : 4 ≤ M) (hN : 3 ≤ N) (T : Fin M → Fin N → ℝ) (col : Fin N)
    (hfail : T ⟨0, by omega⟩ col ≠ boundaryExtrap (T ⟨1, by omega⟩ col) (T ⟨2, by omega⟩ col)) :
    alg3ColRowSweepIter H HuGrid HvGrid αx αy Δx Δy f (by omega) hN T ≠ T := by
  intro heq; rw [alg3ColRowSweepIter_def, alg2RowSweepIter_def] at heq
  exact hfail (eq_boundaryExtrap_of_alg1ColSweepIter_eq (transposeHam H) (transposeHam HvGrid)
    αy αx Δy Δx (transposeGrid f) hN hM
    (transposeGrid (alg1ColSweepIter H HuGrid αx αy Δx Δy f (by omega) hN T)) (transposeGrid T)
    (by simpa only [transposeGrid_transposeGrid] using congrArg transposeGrid heq) col)

/-- Intended-domain `4 × 4` anisotropic generalized Eikonal witness (`v ≡ (1/2, 1/4)`, `F ≡ 2`)
verifying `IsDiscreteSteadyState`, fixed-point invariance of Algorithms 1–3, non-trivial movement
from a boundary-consistent zero grid and an interior-perturbed grid, and flop bounds. -/
theorem sweepingAlgorithms_anisotropic_fin4_witness :
    let δ : ℝ := (10 : ℝ) ^ (-12 : ℤ)
    let H : Fin 4 → Fin 4 → ℝ → ℝ → ℝ := fun _ _ ↦ generalizedEikonal2D (1 / 2) (1 / 4) 2
    let HuGrid : Fin 4 → Fin 4 → ℝ → ℝ → ℝ := fun _ _ ↦ regEikonalDerivU δ (1 / 2) (1 / 4) 2
    let HvGrid : Fin 4 → Fin 4 → ℝ → ℝ → ℝ := fun _ _ ↦ regEikonalDerivV δ (1 / 2) (1 / 4) 2
    let αx : ℝ := lfViscosityParam 2 (1 / 4); let αy : ℝ := lfViscosityParam 2 (1 / 8)
    let T : Fin 4 → Fin 4 → ℝ := fun i j ↦ (3 / 5 : ℝ) * (if i.1 = 0 then 1 else (i.1 : ℝ) - 1) +
      (4 / 5 : ℝ) * (if j.1 = 0 then 1 else (j.1 : ℝ) - 1)
    let f : Fin 4 → Fin 4 → ℝ := fun i j ↦
      if i.1 = 1 ∧ j.1 = 1 then -19 / 5
      else if i.1 = 1 ∧ j.1 = 2 then -11 / 10
      else if i.1 = 2 ∧ j.1 = 1 then -31 / 20
      else if i.1 = 2 ∧ j.1 = 2 then 3 / 4 else 0
    let Tpert : Fin 4 → Fin 4 → ℝ := fun i j ↦ if i = 1 ∧ j = 1 then 2 else T i j
    let Tzero : Fin 4 → Fin 4 → ℝ := fun _ _ ↦ 0
    IsDiscreteSteadyState H αx αy 1 1 f (by omega) (by omega) T ∧
      alg1ColSweepIter H HuGrid αx αy 1 1 f (by omega) (by omega) T = T ∧
      alg2RowSweepIter H HvGrid αx αy 1 1 f (by omega) (by omega) T = T ∧
      alg3ColRowSweepIter H HuGrid HvGrid αx αy 1 1 f (by omega) (by omega) T = T ∧
      (∀ n, alg1Iterates H HuGrid αx αy 1 1 f (by omega) (by omega) T n = T) ∧
      (∀ n, alg2Iterates H HvGrid αx αy 1 1 f (by omega) (by omega) T n = T) ∧
      (∀ n, alg3Iterates H HuGrid HvGrid αx αy 1 1 f (by omega) (by omega) T n = T) ∧
      colForwardSweep H HuGrid αx αy 1 1 f (by omega) (by omega) Tzero ≠ Tzero ∧
      alg1ColSweepIter H HuGrid αx αy 1 1 f (by omega) (by omega) Tpert ≠ Tpert ∧
      alg2RowSweepIter H HvGrid αx αy 1 1 f (by omega) (by omega) Tpert ≠ Tpert ∧
      alg3ColRowSweepIter H HuGrid HvGrid αx αy 1 1 f (by omega) (by omega) Tpert ≠ Tpert ∧
      alg1FlopCount 4 4 = 36 ∧ alg1FlopCount 4 4 ≤ 16 * 4 * 4 ∧
      alg3FlopCount 4 4 = 72 ∧ alg3FlopCount 4 4 ≤ 32 * 4 * 4 := by
  intro δ H HuGrid HvGrid αx αy T f Tpert Tzero
  have hδ : 0 < δ := by positivity
  have hTeq : T = fun i j ↦ (3 / 5 : ℝ) * vShape4 i + (4 / 5 : ℝ) * vShape4 j := rfl
  have hs9 : √(9 : ℝ) = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs16 : √(16 : ℝ) = 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs25 : √(25 : ℝ) = 5 := by rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hres : ∀ (i j : Fin 4) (hi₀ : 0 < i.1) (hi₁ : i.1 + 1 < 4)
      (hj₀ : 0 < j.1) (hj₁ : j.1 + 1 < 4),
      lfResidual2D H αx αy 1 1 T f i j hi₀ hi₁ hj₀ hj₁ = 0 := by
    intro i j hi₀ hi₁ hj₀ hj₁
    fin_cases i <;> fin_cases j <;> simp at hi₀ hi₁ hj₀ hj₁ <;>
      simp [lfResidual2D_apply, lfCellStencilResidual_apply, H, generalizedEikonal2D_apply,
        T, f, αx, αy, lfViscosityParam_apply] <;> norm_num [hs9, hs16, hs25]
  have hsteady : IsDiscreteSteadyState H αx αy 1 1 f (by omega) (by omega) T :=
    ⟨hres, hTeq ▸ phi_col_boundary_extrap (by norm_num),
      hTeq ▸ phi_row_boundary_extrap (by norm_num)⟩
  have hzero_move : colForwardSweep H HuGrid αx αy 1 1 f (by omega) (by omega) Tzero ≠ Tzero := by
    intro hfix; have hαy_pos : 0 < αy := by norm_num [αy, lfViscosityParam_apply]
    have hHu0 : ∀ (k r : Fin 2), |colSweepDerivU HuGrid 1 1 Tzero k r| ≤ αx := fun _ _ ↦
      (abs_regEikonalDerivU_lt_lfViscosityParam hδ (by norm_num) (by norm_num)
        (by norm_num) two_pos).le
    have h22 := ((colForwardSweep_eq_self_iff H HuGrid f (by omega) (by omega) Tzero
      one_pos one_pos hαy_pos hHu0).mp hfix).1 2 2 (by omega) (by omega) (by omega) (by omega)
    simp [lfResidual2D_apply, lfCellStencilResidual_apply, H, generalizedEikonal2D_apply,
      Tzero, f] at h22; norm_num at h22
  have hfail_row : Tpert 1 0 ≠ boundaryExtrap (Tpert 1 1) (Tpert 1 2) := by
    simp [Tpert, T, boundaryExtrap_apply]; norm_num
  have hfail_col : Tpert 0 1 ≠ boundaryExtrap (Tpert 1 1) (Tpert 2 1) := by
    simp [Tpert, T, boundaryExtrap_apply]; norm_num
  refine ⟨hsteady, hsteady.alg1ColSweepIter_eq HuGrid one_ne_zero one_ne_zero,
    hsteady.alg2RowSweepIter_eq HvGrid one_ne_zero one_ne_zero,
    hsteady.alg3ColRowSweepIter_eq HuGrid HvGrid one_ne_zero one_ne_zero,
    hsteady.alg1Iterates_eq HuGrid one_ne_zero one_ne_zero,
    hsteady.alg2Iterates_eq HvGrid one_ne_zero one_ne_zero,
    hsteady.alg3Iterates_eq HuGrid HvGrid one_ne_zero one_ne_zero, hzero_move,
    not_alg1_fixed_of_row_extrap_fail H HuGrid αx αy 1 1 f (by omega) (by omega) Tpert 1 hfail_row,
    not_alg2_fixed_of_col_extrap_fail H HvGrid αx αy 1 1 f (by omega) (by omega) Tpert 1 hfail_col,
    not_alg3_fixed_of_col_extrap_fail H HuGrid HvGrid αx αy 1 1 f (by omega) (by omega) Tpert 1
      hfail_col, ?_, alg1FlopCount_le 4 4, ?_, alg3FlopCount_le 4 4⟩
  · simp [alg1FlopCount_def, Matrix.thomasFlopCount_eq_of_two_le]
  · simp [alg3FlopCount_def, alg1FlopCount_def, alg2FlopCount_def,
      Matrix.thomasFlopCount_eq_of_two_le]

/-- Intended-domain `4 × 4` symmetric isotropic Eikonal witness (`v ≡ (0, 0)`, `F ≡ 1`)
verifying `IsDiscreteSteadyState`, iterate-level transpose symmetry between Algorithms 1 and 2 from
`T₀ ≡ 0`, identical stopping criteria, identical errors relative to `Tsym`, and initial movement.
-/
theorem sweepingAlgorithms_isotropic_symm_fin4_witness :
    let δ : ℝ := (10 : ℝ) ^ (-12 : ℤ)
    let H : Fin 4 → Fin 4 → ℝ → ℝ → ℝ := fun _ _ ↦ generalizedEikonal2D 0 0 1
    let HuGrid : Fin 4 → Fin 4 → ℝ → ℝ → ℝ := fun _ _ ↦ regEikonalDerivU δ 0 0 1
    let HvGrid : Fin 4 → Fin 4 → ℝ → ℝ → ℝ := fun _ _ ↦ regEikonalDerivV δ 0 0 1
    let α : ℝ := lfViscosityParam 2 0
    let Tsym : Fin 4 → Fin 4 → ℝ := fun i j ↦
      (if i.1 = 0 then 1 else (i.1 : ℝ) - 1) + (if j.1 = 0 then 1 else (j.1 : ℝ) - 1)
    let fsym : Fin 4 → Fin 4 → ℝ := fun i j ↦
      if i.1 = 1 ∧ j.1 = 1 then -5
      else if (i.1 = 1 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 1) then -2
      else if i.1 = 2 ∧ j.1 = 2 then √2 - 1 else 0
    let T₀ : Fin 4 → Fin 4 → ℝ := fun _ _ ↦ 0
    IsDiscreteSteadyState H α α 1 1 fsym (by omega) (by omega) Tsym ∧
      alg1ColSweepIter H HuGrid α α 1 1 fsym (by omega) (by omega) Tsym = Tsym ∧
      alg2RowSweepIter H HvGrid α α 1 1 fsym (by omega) (by omega) Tsym = Tsym ∧
      alg3ColRowSweepIter H HuGrid HvGrid α α 1 1 fsym (by omega) (by omega) Tsym = Tsym ∧
      colForwardSweep H HuGrid α α 1 1 fsym (by omega) (by omega) T₀ ≠ T₀ ∧
      (∀ n, alg2Iterates H HvGrid α α 1 1 fsym (by omega) (by omega) T₀ n =
        transposeGrid (alg1Iterates H HuGrid α α 1 1 fsym (by omega) (by omega) T₀ n)) ∧
      (∀ n ε, IsSweepStoppedAt (alg2Iterates H HvGrid α α 1 1 fsym (by omega) (by omega) T₀) ε n ↔
        IsSweepStoppedAt (alg1Iterates H HuGrid α α 1 1 fsym (by omega) (by omega) T₀) ε n) ∧
      (∀ n, ‖alg2Iterates H HvGrid α α 1 1 fsym (by omega) (by omega) T₀ n - Tsym‖ =
        ‖alg1Iterates H HuGrid α α 1 1 fsym (by omega) (by omega) T₀ n - Tsym‖) := by
  intro δ H HuGrid HvGrid α Tsym fsym T₀
  have hδ : 0 < δ := by positivity
  have hT₀ : transposeGrid T₀ = T₀ := rfl
  have hTsym : transposeGrid Tsym = Tsym := by
    ext j i; simp only [transposeGrid_apply, Tsym]; ring
  have hfsym : transposeGrid fsym = fsym := by
    ext j i; fin_cases j <;> fin_cases i <;> simp [transposeGrid_apply, fsym]
  have hHsym : ∀ (i j : Fin 4) (u v : ℝ), H i j u v = H j i v u := fun _ _ u v ↦
    generalizedEikonal2D_swap 0 0 1 u v
  have hHvsym : ∀ (i j : Fin 4) (u v : ℝ), HvGrid i j u v = HuGrid j i v u := fun _ _ u v ↦
    regEikonalDerivV_eq_swap δ 0 0 1 u v
  have hTsym_eq : Tsym = fun i j ↦ (1 : ℝ) * vShape4 i + (1 : ℝ) * vShape4 j := by
    ext i j; simp [Tsym, vShape4]
  have hcolB : applyAllColBoundaryExtrap (by omega) Tsym = Tsym := by
    rw [hTsym_eq]; exact phi_col_boundary_extrap zero_le_one
  have hrowB : applyAllRowBoundaryExtrap (by omega) Tsym = Tsym := by
    rw [← applyAllRowBoundaryExtrap_transpose, hTsym]; exact hcolB
  have hres : ∀ (i j : Fin 4) (hi₀ : 0 < i.1) (hi₁ : i.1 + 1 < 4)
      (hj₀ : 0 < j.1) (hj₁ : j.1 + 1 < 4),
      lfResidual2D H α α 1 1 Tsym fsym i j hi₀ hi₁ hj₀ hj₁ = 0 := by
    intro i j hi₀ hi₁ hj₀ hj₁
    fin_cases i <;> fin_cases j <;> simp at hi₀ hi₁ hj₀ hj₁ <;>
      simp [lfResidual2D_apply, lfCellStencilResidual_apply, H, generalizedEikonal2D_apply,
        Tsym, fsym, α, lfViscosityParam_apply] <;> norm_num
  have hsteady : IsDiscreteSteadyState H α α 1 1 fsym (by omega) (by omega) Tsym :=
    ⟨hres, hcolB, hrowB⟩
  have hzero_move : colForwardSweep H HuGrid α α 1 1 fsym (by omega) (by omega) T₀ ≠ T₀ := by
    intro hfix; have hα_pos : 0 < α := by norm_num [α, lfViscosityParam_apply]
    have hHu0 : ∀ (k r : Fin 2), |colSweepDerivU HuGrid 1 1 T₀ k r| ≤ α := fun _ _ ↦
      (abs_regEikonalDerivU_lt_lfViscosityParam hδ (by norm_num) (by norm_num)
        (by norm_num) one_pos).le
    have h11 := ((colForwardSweep_eq_self_iff H HuGrid fsym (by omega) (by omega) T₀
      one_pos one_pos hα_pos hHu0).mp hfix).1 1 1 (by omega) (by omega) (by omega) (by omega)
    simp [lfResidual2D_apply, lfCellStencilResidual_apply, H, generalizedEikonal2D_apply,
      T₀, fsym] at h11; norm_num at h11
  refine ⟨hsteady, hsteady.alg1ColSweepIter_eq HuGrid one_ne_zero one_ne_zero,
    hsteady.alg2RowSweepIter_eq HvGrid one_ne_zero one_ne_zero,
    hsteady.alg3ColRowSweepIter_eq HuGrid HvGrid one_ne_zero one_ne_zero, hzero_move,
    fun n ↦ alg2RowSweepIter_iterate_eq_transpose_of_symm (by omega) rfl rfl hfsym hT₀ hHsym
      hHvsym n,
    fun n ε ↦ isSweepStoppedAt_alg2Iterates_iff_of_symm (by omega) rfl rfl hfsym hT₀ hHsym
      hHvsym ε n,
    fun n ↦ norm_alg2Iterates_sub_eq_of_symm (by omega) rfl rfl hfsym hT₀ hHsym hHvsym hTsym n⟩

end Witnesses

end Papers.arxiv_2608_01304
