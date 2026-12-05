module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justo E. Karell, "Spectral Analysis and
   Redistribution Thresholds for Cut-Cell Finite-Volume Methods", arXiv:2607.28808,
   https://arxiv.org/abs/2607.28808. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28808.CellMergingDefs
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Cell-Merging Correction Alignment and Volume-Weighted Geometry (`arXiv:2607.28808`, Section 3.1)

This module formalizes the physical-width mass conservation identities, the exact rank-one
decomposition and neighboring-jump representation of the two-cell merging correction `D(U)`, the
volume-weighted inner product, vector norm, alignment functional, and induced matrix operator
norm, and Theorem 3.1 on the `O(alpha)` alignment of `D(U)` with the localized unstable mode
`v_u` in Justo E. Karell, *"Spectral Analysis and Redistribution Thresholds for Cut-Cell
Finite-Volume Methods"* (`arXiv:2607.28808`), formalized in Lean 4 under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2607_28808.cutCellPhysicalWidth`: physical cell widths `alpha * h` at cut cell `c`
  and `h` elsewhere, with local and global mass conservation for the base, merged, and blended
  operators.
* `Papers.arxiv_2607_28808.cellMergingCorrection`,
  `Papers.arxiv_2607_28808.cellMergingDelta`,
  `Papers.arxiv_2607_28808.cellMergingDirection`: two-cell merging correction
  `D(U) = A_ℛ U - A U`, scalar amplitude `Delta(U)`, rank-one identity
  `D(U) = Delta(U) • (alpha e_{c - 1} - e_c)`, and neighboring-jump formula.
* `Papers.arxiv_2607_28808.volumeWeightedInner`,
  `Papers.arxiv_2607_28808.complexVolumeWeightedInner`,
  `Papers.arxiv_2607_28808.volumeWeightedNorm`,
  `Papers.arxiv_2607_28808.volumeWeightedMatrixNorm`,
  `Papers.arxiv_2607_28808.volumeWeightedAlignment`: volume-weighted inner product, norms,
  diagonal scaling isometry, induced matrix norm characterization, and alignment functional.
* `Papers.arxiv_2607_28808.cellMergingCorrection_alignment_uniform_bound` and
  `Papers.arxiv_2607_28808.cellMergingCorrection_alignment_isBigO`: uniform quantitative and
  asymptotic `O(alpha)` alignment of the cell-merging correction with `localizedEigenvector`.
* `Papers.arxiv_2607_28808.concrete_four_cell_alignment`: non-vacuity witness on `N = 4` cells.

## Source correspondence

* Section 3.1 (`\eqref{eq:Qhat}`, `\eqref{eq:Asrd-def}`): `local_mass_conservation`,
  `cutCellPhysicalWidth`, `cutCellUpwindMatrix_mass_conservation`,
  `cellMergingMatrix_mass_conservation`, `blendedCellMergingMatrix_mass_conservation`.
* Section 3.1 (`\eqref{eq:D}`, `\eqref{eq:Delta-jumps}`): `cellMergingCorrection`,
  `cellMergingDelta`, `cellMergingDirection`, `cellMergingCorrection_eq_smul_direction`,
  `cellMergingDelta_eq_jumps`.
* Section 3.1 (`\eqref{eq:ip}`, `\eqref{eq:alignment-def}`) and Section 10.2
  (`\eqref{eq:weighted-induced-norm}`): `volumeWeightedInner`, `complexVolumeWeightedInner`,
  `volumeWeightedNormSq`, `volumeWeightedNorm`, `volumeWeightDiagSqrt`, `volumeWeightDiagInvSqrt`,
  `volumeWeightedMatrixNorm`, `volumeWeightedNorm_mulVec_le`, `isLUB_volumeWeightedMatrixNorm`,
  `volumeWeightedMatrixNorm_eq_sSup`, `volumeWeightedAlignment`, `volumeWeightedAlignment_mem_Icc`,
  `volumeWeightedAlignment_smul_left`.
* Section 3.1 (`Theorem 3.1`, `thm:align`, `\eqref{eq:align}`):
  `volumeWeightedNormSq_cellMergingDirection`,
  `volumeWeightedInner_cellMergingDirection_localizedEigenvector`,
  `alignment_cellMergingDirection_localizedEigenvector_uniform_bound`,
  `alignment_cellMergingDirection_localizedEigenvector_isBigO`,
  `cellMergingCorrection_alignment_uniform_bound`, `cellMergingCorrection_alignment_isBigO`,
  `cellMergingCorrection_alignment_fixedLam_isBigO`, `concrete_four_cell_alignment`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix
open scoped Topology

namespace Papers.arxiv_2607_28808

private lemma sub_one_ne_self {N : ℕ} [NeZero N] (hN : 2 ≤ N) (c : Fin N) : c - 1 ≠ c := by
  intro h
  have h1 : (1 : Fin N) = 0 := by
    have hsub := congrArg (fun x : Fin N ↦ c - x) h
    simpa [sub_sub_cancel, sub_self] using hsub
  have hval := congrArg Fin.val h1
  simp [Nat.mod_eq_of_lt (by omega : 1 < N)] at hval

/-! ### Physical-width local and global mass conservation -/

/-- Physical cell width on `Fin N`: `alpha * h` on the cut cell `c` and `h` on all regular
cells. -/
@[expose] def cutCellPhysicalWidth {N : ℕ} (c : Fin N) (alpha h : ℝ) (i : Fin N) : ℝ :=
  if i = c then alpha * h else h

/-- Definitional equation for `cutCellPhysicalWidth`. -/
theorem cutCellPhysicalWidth_def {N : ℕ} (c : Fin N) (alpha h : ℝ) (i : Fin N) :
    cutCellPhysicalWidth c alpha h i = if i = c then alpha * h else h :=
  rfl

@[simp]
theorem cutCellPhysicalWidth_self {N : ℕ} (c : Fin N) (alpha h : ℝ) :
    cutCellPhysicalWidth c alpha h c = alpha * h := by
  simp [cutCellPhysicalWidth_def]

theorem cutCellPhysicalWidth_of_ne {N : ℕ} {c i : Fin N} (hi : i ≠ c) (alpha h : ℝ) :
    cutCellPhysicalWidth c alpha h i = h := by
  simp [cutCellPhysicalWidth_def, hi]

/-- Local neighborhood physical-width mass conservation of two-cell merging over `{c - 1, c}`:
`h * (A_ℛ U)_{c - 1} + alpha * h * (A_ℛ U)_c = h * (A U)_{c - 1} + alpha * h * (A U)_c`. -/
theorem local_mass_conservation {N : ℕ} [NeZero N] (c : Fin N) {alpha : ℝ}
    (h1α : 1 + alpha ≠ 0) (h lam : ℝ) (U : Fin N → ℝ) :
    h * (cellMergingMatrix N c alpha lam).mulVec U (c - 1) +
        alpha * h * (cellMergingMatrix N c alpha lam).mulVec U c =
      h * (cutCellUpwindMatrix N c alpha lam).mulVec U (c - 1) +
        alpha * h * (cutCellUpwindMatrix N c alpha lam).mulVec U c := by
  rw [cellMergingMatrix_mulVec, cellMergingMatrix_mulVec]
  simp only [or_true, true_or, ↓reduceIte, mergedNeighborhoodValue_def]
  field_simp

/-- Global physical-width mass conservation for the periodic cut-cell upwind scheme. -/
theorem cutCellUpwindMatrix_mass_conservation {N : ℕ} [NeZero N] (c : Fin N) {alpha : ℝ}
    (hα : alpha ≠ 0) (h lam : ℝ) (U : Fin N → ℝ) :
    ∑ i : Fin N, cutCellPhysicalWidth c alpha h i * (cutCellUpwindMatrix N c alpha lam).mulVec U i =
      ∑ i : Fin N, cutCellPhysicalWidth c alpha h i * U i := by
  have hterm : ∀ i : Fin N,
      cutCellPhysicalWidth c alpha h i * (cutCellUpwindMatrix N c alpha lam).mulVec U i =
        cutCellPhysicalWidth c alpha h i * U i + h * lam * (U (i - 1) - U i) := fun i ↦ by
    rw [cutCellPhysicalWidth_def, cutCellUpwindMatrix_mulVec]
    by_cases hi : i = c
    · simp only [hi, ↓reduceIte]
      field_simp
      ring
    · simp only [hi, ↓reduceIte]
      ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hshift : ∑ i : Fin N, U (i - 1) = ∑ i : Fin N, U i :=
    Equiv.sum_comp (Equiv.subRight (1 : Fin N)) U
  rw [hshift, sub_self, mul_zero, add_zero]

/-- Global physical-width mass conservation for the full cell-merging operator `A_ℛ`. -/
theorem cellMergingMatrix_mass_conservation {N : ℕ} [NeZero N] (hN : 2 ≤ N) (c : Fin N)
    {alpha : ℝ} (h1α : 1 + alpha ≠ 0) (hα : alpha ≠ 0) (h lam : ℝ) (U : Fin N → ℝ) :
    ∑ i : Fin N, cutCellPhysicalWidth c alpha h i * (cellMergingMatrix N c alpha lam).mulVec U i =
      ∑ i : Fin N, cutCellPhysicalWidth c alpha h i * U i := by
  have hne : c - 1 ≠ c := sub_one_ne_self hN c
  have hmem : c - 1 ∈ Finset.univ.erase c := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  have hdecomp : ∀ f : Fin N → ℝ,
      ∑ i : Fin N, cutCellPhysicalWidth c alpha h i * f i =
        h * f (c - 1) + alpha * h * f c +
          ∑ i ∈ (Finset.univ.erase c).erase (c - 1), h * f i := fun f ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c),
      ← Finset.add_sum_erase _ _ hmem, cutCellPhysicalWidth_self,
      cutCellPhysicalWidth_of_ne hne]
    have hrest :
        ∑ i ∈ (Finset.univ.erase c).erase (c - 1), cutCellPhysicalWidth c alpha h i * f i =
          ∑ i ∈ (Finset.univ.erase c).erase (c - 1), h * f i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hic : i ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      rw [cutCellPhysicalWidth_of_ne hic]
    rw [hrest]
    ring
  have hother :
      ∑ i ∈ (Finset.univ.erase c).erase (c - 1),
          h * (cellMergingMatrix N c alpha lam).mulVec U i =
        ∑ i ∈ (Finset.univ.erase c).erase (c - 1),
          h * (cutCellUpwindMatrix N c alpha lam).mulVec U i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi1 : i ≠ c - 1 := (Finset.mem_erase.mp hi).1
    have hic : i ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    rw [cellMergingMatrix_mulVec,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hi1, hic⟩)]
  rw [hdecomp _, local_mass_conservation c h1α h lam U, hother, ← hdecomp _,
    cutCellUpwindMatrix_mass_conservation c hα h lam U]

/-- Global physical-width mass conservation for the scalar-blended redistribution operator `A_s`. -/
theorem blendedCellMergingMatrix_mass_conservation {N : ℕ} [NeZero N] (hN : 2 ≤ N) (c : Fin N)
    {alpha : ℝ} (h1α : 1 + alpha ≠ 0) (hα : alpha ≠ 0) (h lam s : ℝ) (U : Fin N → ℝ) :
    ∑ i : Fin N,
        cutCellPhysicalWidth c alpha h i * (blendedCellMergingMatrix N c alpha lam s).mulVec U i =
      ∑ i : Fin N, cutCellPhysicalWidth c alpha h i * U i := by
  simp_rw [blendedCellMergingMatrix_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib]
  have h1 :
      ∑ i : Fin N, cutCellPhysicalWidth c alpha h i *
          ((1 - s) * (cutCellUpwindMatrix N c alpha lam).mulVec U i) =
        (1 - s) * ∑ i : Fin N, cutCellPhysicalWidth c alpha h i * U i := by
    calc ∑ i : Fin N, cutCellPhysicalWidth c alpha h i *
            ((1 - s) * (cutCellUpwindMatrix N c alpha lam).mulVec U i)
        = (1 - s) * ∑ i : Fin N,
            cutCellPhysicalWidth c alpha h i * (cutCellUpwindMatrix N c alpha lam).mulVec U i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (1 - s) * ∑ i : Fin N, cutCellPhysicalWidth c alpha h i * U i := by
          rw [cutCellUpwindMatrix_mass_conservation c hα h lam U]
  have h2 :
      ∑ i : Fin N, cutCellPhysicalWidth c alpha h i *
          (s * (cellMergingMatrix N c alpha lam).mulVec U i) =
        s * ∑ i : Fin N, cutCellPhysicalWidth c alpha h i * U i := by
    calc ∑ i : Fin N, cutCellPhysicalWidth c alpha h i *
            (s * (cellMergingMatrix N c alpha lam).mulVec U i)
        = s * ∑ i : Fin N,
            cutCellPhysicalWidth c alpha h i * (cellMergingMatrix N c alpha lam).mulVec U i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = s * ∑ i : Fin N, cutCellPhysicalWidth c alpha h i * U i := by
          rw [cellMergingMatrix_mass_conservation hN c h1α hα h lam U]
  rw [h1, h2]
  ring

/-! ### Cell-merging correction `D(U)`, scalar amplitude `Delta(U)`, and rank-one structure -/

/-- One-step cell-merging correction `D(U) = A_ℛ U - A U`. -/
@[expose] def cellMergingCorrection (N : ℕ) [NeZero N] (c : Fin N) (alpha lam : ℝ)
    (U : Fin N → ℝ) : Fin N → ℝ :=
  (cellMergingMatrix N c alpha lam).mulVec U - (cutCellUpwindMatrix N c alpha lam).mulVec U

/-- Definitional equation for `cellMergingCorrection`. -/
theorem cellMergingCorrection_def (N : ℕ) [NeZero N] (c : Fin N) (alpha lam : ℝ)
    (U : Fin N → ℝ) :
    cellMergingCorrection N c alpha lam U =
      (cellMergingMatrix N c alpha lam).mulVec U - (cutCellUpwindMatrix N c alpha lam).mulVec U :=
  rfl

@[simp]
theorem cellMergingCorrection_apply (N : ℕ) [NeZero N] (c : Fin N) (alpha lam : ℝ)
    (U : Fin N → ℝ) (i : Fin N) :
    cellMergingCorrection N c alpha lam U i =
      (cellMergingMatrix N c alpha lam).mulVec U i -
        (cutCellUpwindMatrix N c alpha lam).mulVec U i :=
  rfl

/-- Scalar cell-merging amplitude `Delta(U) = ((A U)_c - (A U)_{c - 1}) / (1 + alpha)`. -/
@[expose] def cellMergingDelta (N : ℕ) [NeZero N] (c : Fin N) (alpha lam : ℝ)
    (U : Fin N → ℝ) : ℝ :=
  ((cutCellUpwindMatrix N c alpha lam).mulVec U c -
    (cutCellUpwindMatrix N c alpha lam).mulVec U (c - 1)) / (1 + alpha)

/-- Definitional equation for `cellMergingDelta`. -/
theorem cellMergingDelta_def (N : ℕ) [NeZero N] (c : Fin N) (alpha lam : ℝ)
    (U : Fin N → ℝ) :
    cellMergingDelta N c alpha lam U =
      ((cutCellUpwindMatrix N c alpha lam).mulVec U c -
        (cutCellUpwindMatrix N c alpha lam).mulVec U (c - 1)) / (1 + alpha) :=
  rfl

/-- Rank-one direction `alpha e_{c - 1} - e_c` of the two-cell merging correction. -/
@[expose] def cellMergingDirection (N : ℕ) [NeZero N] (c : Fin N) (alpha : ℝ) : Fin N → ℝ :=
  alpha • Pi.single (c - 1) 1 - Pi.single c 1

/-- Definitional equation for `cellMergingDirection`. -/
theorem cellMergingDirection_def (N : ℕ) [NeZero N] (c : Fin N) (alpha : ℝ) :
    cellMergingDirection N c alpha = alpha • Pi.single (c - 1) 1 - Pi.single c 1 :=
  rfl

@[simp]
theorem cellMergingDirection_self {N : ℕ} [NeZero N] (hN : 2 ≤ N) (c : Fin N) (alpha : ℝ) :
    cellMergingDirection N c alpha c = -1 := by
  have hne : c - 1 ≠ c := sub_one_ne_self hN c
  simp [cellMergingDirection_def, hne.symm]

@[simp]
theorem cellMergingDirection_sub_one {N : ℕ} [NeZero N] (hN : 2 ≤ N) (c : Fin N) (alpha : ℝ) :
    cellMergingDirection N c alpha (c - 1) = alpha := by
  have hne : c - 1 ≠ c := sub_one_ne_self hN c
  simp [cellMergingDirection_def, hne]

theorem cellMergingDirection_of_ne {N : ℕ} [NeZero N] {c i : Fin N} (hi1 : i ≠ c - 1)
    (hic : i ≠ c) (alpha : ℝ) :
    cellMergingDirection N c alpha i = 0 := by
  simp [cellMergingDirection_def, hi1, hic]

/-- Component of `cellMergingCorrection` at `c - 1`: `D_{c - 1}(U) = alpha * Delta(U)`. -/
theorem cellMergingCorrection_sub_one (N : ℕ) [NeZero N] (c : Fin N) {alpha : ℝ}
    (h1α : 1 + alpha ≠ 0) (lam : ℝ) (U : Fin N → ℝ) :
    cellMergingCorrection N c alpha lam U (c - 1) =
      alpha * cellMergingDelta N c alpha lam U := by
  rw [cellMergingCorrection_apply, cellMergingMatrix_mulVec,
    ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h,
    mergedNeighborhoodValue_def, cellMergingDelta_def]
  field_simp
  ring

/-- Component of `cellMergingCorrection` at `c`: `D_c(U) = -Delta(U)`. -/
theorem cellMergingCorrection_self (N : ℕ) [NeZero N] (c : Fin N) {alpha : ℝ}
    (h1α : 1 + alpha ≠ 0) (lam : ℝ) (U : Fin N → ℝ) :
    cellMergingCorrection N c alpha lam U c = -cellMergingDelta N c alpha lam U := by
  rw [cellMergingCorrection_apply, cellMergingMatrix_mulVec,
    ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr rfl) h,
    mergedNeighborhoodValue_def, cellMergingDelta_def]
  field_simp
  ring

/-- Components of `cellMergingCorrection` outside `{c - 1, c}` vanish identically. -/
theorem cellMergingCorrection_of_ne (N : ℕ) [NeZero N] {c i : Fin N} (hi1 : i ≠ c - 1)
    (hic : i ≠ c) (alpha lam : ℝ) (U : Fin N → ℝ) :
    cellMergingCorrection N c alpha lam U i = 0 := by
  rw [cellMergingCorrection_apply, cellMergingMatrix_mulVec,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hi1, hic⟩), sub_self]

/-- Exact rank-one decomposition `D(U) = Delta(U) • (alpha e_{c - 1} - e_c)`. -/
theorem cellMergingCorrection_eq_smul_direction {N : ℕ} [NeZero N] (hN : 2 ≤ N) (c : Fin N)
    {alpha : ℝ} (h1α : 1 + alpha ≠ 0) (lam : ℝ) (U : Fin N → ℝ) :
    cellMergingCorrection N c alpha lam U =
      cellMergingDelta N c alpha lam U • cellMergingDirection N c alpha := by
  ext i
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hi1 : i = c - 1
  · rw [hi1, cellMergingCorrection_sub_one N c h1α lam U, cellMergingDirection_sub_one hN c alpha]
    ring
  · by_cases hic : i = c
    · rw [hic, cellMergingCorrection_self N c h1α lam U, cellMergingDirection_self hN c alpha]
      ring
    · rw [cellMergingCorrection_of_ne N hi1 hic alpha lam U,
        cellMergingDirection_of_ne hi1 hic alpha, mul_zero]

/-- Neighboring-jump formula for the cell-merging scalar amplitude:
`Delta(U) = (lam * (U (c - 1) - U (c - 1 - 1)) +
  (1 - lam / alpha) * (U c - U (c - 1))) / (1 + alpha)`. -/
theorem cellMergingDelta_eq_jumps {N : ℕ} [NeZero N] (hN : 2 ≤ N) (c : Fin N)
    (alpha lam : ℝ) (U : Fin N → ℝ) :
    cellMergingDelta N c alpha lam U =
      (lam * (U (c - 1) - U (c - 1 - 1)) +
        (1 - lam / alpha) * (U c - U (c - 1))) / (1 + alpha) := by
  have hne : c - 1 ≠ c := sub_one_ne_self hN c
  rw [cellMergingDelta_def, cutCellUpwindMatrix_mulVec,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    cutCellUpwindMatrix_mulVec,
    ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  congr 1
  ring

/-! ### Volume-weighted inner product, norm, matrix norm, and alignment -/

/-- Real volume-weighted inner product `⟨x, y⟩_alpha = alpha * x c * y c + ∑ i ≠ c, x i * y i`. -/
@[expose] def volumeWeightedInner {N : ℕ} (c : Fin N) (alpha : ℝ)
    (x y : Fin N → ℝ) : ℝ :=
  alpha * x c * y c + ∑ i ∈ Finset.univ.erase c, x i * y i

/-- Definitional equation for `volumeWeightedInner`. -/
theorem volumeWeightedInner_def {N : ℕ} (c : Fin N) (alpha : ℝ) (x y : Fin N → ℝ) :
    volumeWeightedInner c alpha x y =
      alpha * x c * y c + ∑ i ∈ Finset.univ.erase c, x i * y i :=
  rfl

/-- Complex volume-weighted inner product
`⟨x, y⟩_alpha = alpha * x c * conj (y c) + ∑ i ≠ c, x i * conj (y i)`. -/
@[expose] def complexVolumeWeightedInner {N : ℕ} (c : Fin N) (alpha : ℝ)
    (x y : Fin N → ℂ) : ℂ :=
  (alpha : ℂ) * x c * starRingEnd ℂ (y c) +
    ∑ i ∈ Finset.univ.erase c, x i * starRingEnd ℂ (y i)

/-- Definitional equation for `complexVolumeWeightedInner`. -/
theorem complexVolumeWeightedInner_def {N : ℕ} (c : Fin N) (alpha : ℝ) (x y : Fin N → ℂ) :
    complexVolumeWeightedInner c alpha x y =
      (alpha : ℂ) * x c * starRingEnd ℂ (y c) +
        ∑ i ∈ Finset.univ.erase c, x i * starRingEnd ℂ (y i) :=
  rfl

/-- Compatibility of the complex and real volume-weighted inner products on real vectors. -/
theorem complexVolumeWeightedInner_ofReal {N : ℕ} (c : Fin N) (alpha : ℝ) (x y : Fin N → ℝ) :
    complexVolumeWeightedInner c alpha (fun i ↦ (x i : ℂ)) (fun i ↦ (y i : ℂ)) =
      (volumeWeightedInner c alpha x y : ℂ) := by
  simp [complexVolumeWeightedInner_def, volumeWeightedInner_def, Complex.conj_ofReal]

/-- Symmetry of the real volume-weighted inner product. -/
theorem volumeWeightedInner_comm {N : ℕ} (c : Fin N) (alpha : ℝ) (x y : Fin N → ℝ) :
    volumeWeightedInner c alpha x y = volumeWeightedInner c alpha y x := by
  simp only [volumeWeightedInner_def]
  have hsum :
      ∑ i ∈ Finset.univ.erase c, x i * y i = ∑ i ∈ Finset.univ.erase c, y i * x i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm (x i) (y i)
  rw [hsum]
  ring

@[simp]
theorem volumeWeightedInner_smul_left {N : ℕ} (c : Fin N) (alpha t : ℝ) (x y : Fin N → ℝ) :
    volumeWeightedInner c alpha (t • x) y = t * volumeWeightedInner c alpha x y := by
  simp only [volumeWeightedInner_def, Pi.smul_apply, smul_eq_mul]
  rw [mul_add, Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun i _ ↦ by ring

@[simp]
theorem volumeWeightedInner_smul_right {N : ℕ} (c : Fin N) (alpha t : ℝ) (x y : Fin N → ℝ) :
    volumeWeightedInner c alpha x (t • y) = t * volumeWeightedInner c alpha x y := by
  rw [volumeWeightedInner_comm, volumeWeightedInner_smul_left, volumeWeightedInner_comm]

/-- Squared volume-weighted norm `‖x‖_alpha^2 = ⟨x, x⟩_alpha`. -/
@[expose] def volumeWeightedNormSq {N : ℕ} (c : Fin N) (alpha : ℝ) (x : Fin N → ℝ) : ℝ :=
  volumeWeightedInner c alpha x x

/-- Definitional equation for `volumeWeightedNormSq`. -/
theorem volumeWeightedNormSq_def {N : ℕ} (c : Fin N) (alpha : ℝ) (x : Fin N → ℝ) :
    volumeWeightedNormSq c alpha x =
      alpha * x c * x c + ∑ i ∈ Finset.univ.erase c, x i * x i :=
  rfl

/-- Volume-weighted vector norm `‖x‖_alpha = sqrt ⟨x, x⟩_alpha`. -/
@[expose] def volumeWeightedNorm {N : ℕ} (c : Fin N) (alpha : ℝ) (x : Fin N → ℝ) : ℝ :=
  Real.sqrt (volumeWeightedNormSq c alpha x)

/-- Definitional equation for `volumeWeightedNorm`. -/
theorem volumeWeightedNorm_def {N : ℕ} (c : Fin N) (alpha : ℝ) (x : Fin N → ℝ) :
    volumeWeightedNorm c alpha x = Real.sqrt (volumeWeightedNormSq c alpha x) :=
  rfl

theorem volumeWeightedNorm_nonneg {N : ℕ} (c : Fin N) (alpha : ℝ) (x : Fin N → ℝ) :
    0 ≤ volumeWeightedNorm c alpha x :=
  Real.sqrt_nonneg _

theorem volumeWeightedNormSq_nonneg {N : ℕ} (c : Fin N) {alpha : ℝ} (hα : 0 ≤ alpha)
    (x : Fin N → ℝ) :
    0 ≤ volumeWeightedNormSq c alpha x := by
  rw [volumeWeightedNormSq_def]
  have h1 : 0 ≤ alpha * x c * x c := by
    calc 0 ≤ alpha * (x c * x c) := mul_nonneg hα (mul_self_nonneg _)
      _ = alpha * x c * x c := by ring
  have h2 : 0 ≤ ∑ i ∈ Finset.univ.erase c, x i * x i :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  linarith

@[simp]
theorem sq_volumeWeightedNorm {N : ℕ} (c : Fin N) {alpha : ℝ} (hα : 0 ≤ alpha)
    (x : Fin N → ℝ) :
    volumeWeightedNorm c alpha x ^ 2 = volumeWeightedNormSq c alpha x :=
  Real.sq_sqrt (volumeWeightedNormSq_nonneg c hα x)

/-- Positive definiteness of `volumeWeightedNorm` when `0 < alpha`. -/
theorem volumeWeightedNorm_eq_zero_iff {N : ℕ} (c : Fin N) {alpha : ℝ} (hα : 0 < alpha)
    (x : Fin N → ℝ) :
    volumeWeightedNorm c alpha x = 0 ↔ x = 0 := by
  constructor
  · intro h0
    have hsq : volumeWeightedNormSq c alpha x = 0 := by
      rw [← sq_volumeWeightedNorm c hα.le x, h0, sq, zero_mul]
    rw [volumeWeightedNormSq_def] at hsq
    have h1 : 0 ≤ alpha * x c * x c := by
      calc 0 ≤ alpha * (x c * x c) := mul_nonneg hα.le (mul_self_nonneg _)
        _ = alpha * x c * x c := by ring
    have h2 : 0 ≤ ∑ i ∈ Finset.univ.erase c, x i * x i :=
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    have hc : alpha * x c * x c = 0 := by linarith
    have hsum : ∑ i ∈ Finset.univ.erase c, x i * x i = 0 := by linarith
    ext i
    simp only [Pi.zero_apply]
    by_cases hi : i = c
    · rw [hi]
      have hmul : alpha * (x c * x c) = 0 := by
        linarith [show alpha * (x c * x c) = alpha * x c * x c by ring]
      rcases mul_eq_zero.mp hmul with hα0 | hxx
      · exact absurd hα0 hα.ne'
      · exact mul_self_eq_zero.mp hxx
    · have hi_mem : i ∈ Finset.univ.erase c := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
      have hxx : x i * x i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg _).mp hsum i hi_mem
      exact mul_self_eq_zero.mp hxx
  · intro hx
    rw [hx]
    simp [volumeWeightedNorm_def, volumeWeightedNormSq_def]

@[simp]
theorem volumeWeightedNorm_smul {N : ℕ} (c : Fin N) (alpha t : ℝ) (x : Fin N → ℝ) :
    volumeWeightedNorm c alpha (t • x) = |t| * volumeWeightedNorm c alpha x := by
  rw [volumeWeightedNorm_def, volumeWeightedNorm_def]
  have hsq : volumeWeightedNormSq c alpha (t • x) = t ^ 2 * volumeWeightedNormSq c alpha x := by
    rw [volumeWeightedNormSq, volumeWeightedInner_smul_left, volumeWeightedInner_smul_right,
      volumeWeightedNormSq]
    ring
  rw [hsq, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]

/-- Diagonal square-root weight matrix `W_alpha^{1/2}` with `(c, c)` entry `sqrt alpha` and `1`
elsewhere. -/
@[expose] def volumeWeightDiagSqrt {N : ℕ} (c : Fin N) (alpha : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i ↦ if i = c then Real.sqrt alpha else 1

/-- Definitional equation for `volumeWeightDiagSqrt`. -/
theorem volumeWeightDiagSqrt_def {N : ℕ} (c : Fin N) (alpha : ℝ) :
    volumeWeightDiagSqrt c alpha = Matrix.diagonal fun i ↦ if i = c then Real.sqrt alpha else 1 :=
  rfl

/-- Inverse diagonal square-root weight matrix `W_alpha^{-1/2}` with `(c, c)` entry
`(sqrt alpha)⁻¹` and `1` elsewhere. -/
@[expose] def volumeWeightDiagInvSqrt {N : ℕ} (c : Fin N) (alpha : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i ↦ if i = c then (Real.sqrt alpha)⁻¹ else 1

/-- Definitional equation for `volumeWeightDiagInvSqrt`. -/
theorem volumeWeightDiagInvSqrt_def {N : ℕ} (c : Fin N) (alpha : ℝ) :
    volumeWeightDiagInvSqrt c alpha =
      Matrix.diagonal fun i ↦ if i = c then (Real.sqrt alpha)⁻¹ else 1 :=
  rfl

/-- Left inverse identity `W_alpha^{1/2} * W_alpha^{-1/2} = 1` for `0 < alpha`. -/
theorem volumeWeightDiagSqrt_mul_invSqrt {N : ℕ} (c : Fin N) {alpha : ℝ} (hα : 0 < alpha) :
    volumeWeightDiagSqrt c alpha * volumeWeightDiagInvSqrt c alpha = 1 := by
  rw [volumeWeightDiagSqrt_def, volumeWeightDiagInvSqrt_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with i
  split_ifs with hi
  · exact mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hα)
  · exact mul_one 1

/-- Right inverse identity `W_alpha^{-1/2} * W_alpha^{1/2} = 1` for `0 < alpha`. -/
theorem volumeWeightDiagInvSqrt_mul_sqrt {N : ℕ} (c : Fin N) {alpha : ℝ} (hα : 0 < alpha) :
    volumeWeightDiagInvSqrt c alpha * volumeWeightDiagSqrt c alpha = 1 := by
  rw [volumeWeightDiagInvSqrt_def, volumeWeightDiagSqrt_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with i
  split_ifs with hi
  · exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hα)
  · exact mul_one 1

/-- Isometry between `⟨x, y⟩_alpha` and the Euclidean inner product of `W_alpha^{1/2} x` and
`W_alpha^{1/2} y` for `0 ≤ alpha`. -/
theorem euclidean_inner_toLp_volumeWeightDiagSqrt_mulVec {N : ℕ} (c : Fin N) {alpha : ℝ}
    (hα : 0 ≤ alpha) (x y : Fin N → ℝ) :
    inner ℝ (WithLp.toLp 2 ((volumeWeightDiagSqrt c alpha).mulVec x))
        (WithLp.toLp 2 ((volumeWeightDiagSqrt c alpha).mulVec y)) =
      volumeWeightedInner c alpha x y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, volumeWeightedInner_def,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
  simp only [star_trivial, volumeWeightDiagSqrt_def, Matrix.mulVec_diagonal, ↓reduceIte]
  congr 1
  · calc (Real.sqrt alpha * y c) * (Real.sqrt alpha * x c)
        = (Real.sqrt alpha * Real.sqrt alpha) * x c * y c := by ring
      _ = alpha * x c * y c := by rw [Real.mul_self_sqrt hα]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hic : i ≠ c := (Finset.mem_erase.mp hi).1
    simp only [hic, ↓reduceIte, one_mul]
    exact mul_comm (y i) (x i)

/-- Isometry between `‖x‖_alpha` and the Euclidean norm `‖W_alpha^{1/2} x‖_2` for `0 ≤ alpha`. -/
theorem norm_toLp_volumeWeightDiagSqrt_mulVec {N : ℕ} (c : Fin N) {alpha : ℝ} (hα : 0 ≤ alpha)
    (x : Fin N → ℝ) :
    ‖WithLp.toLp 2 ((volumeWeightDiagSqrt c alpha).mulVec x)‖ =
      volumeWeightedNorm c alpha x := by
  have hsq : ‖WithLp.toLp 2 ((volumeWeightDiagSqrt c alpha).mulVec x)‖ ^ 2 =
      volumeWeightedNormSq c alpha x := by
    rw [← real_inner_self_eq_norm_sq,
      euclidean_inner_toLp_volumeWeightDiagSqrt_mulVec c hα x x, volumeWeightedNormSq]
  rw [volumeWeightedNorm_def, ← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Cauchy–Schwarz inequality for the volume-weighted inner product when `0 ≤ alpha`. -/
theorem abs_volumeWeightedInner_le {N : ℕ} (c : Fin N) {alpha : ℝ} (hα : 0 ≤ alpha)
    (x y : Fin N → ℝ) :
    |volumeWeightedInner c alpha x y| ≤
      volumeWeightedNorm c alpha x * volumeWeightedNorm c alpha y := by
  rw [← euclidean_inner_toLp_volumeWeightDiagSqrt_mulVec c hα x y,
    ← norm_toLp_volumeWeightDiagSqrt_mulVec c hα x,
    ← norm_toLp_volumeWeightDiagSqrt_mulVec c hα y]
  exact abs_real_inner_le_norm _ _

/-- Volume-weighted induced matrix operator norm
`‖M‖_alpha = ‖W_alpha^{1/2} M W_alpha^{-1/2}‖_2`. -/
@[expose] def volumeWeightedMatrixNorm {N : ℕ} (c : Fin N) (alpha : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  open scoped Matrix.Norms.L2Operator in
  ‖((volumeWeightDiagSqrt c alpha * M * volumeWeightDiagInvSqrt c alpha).map
    Complex.ofReal)‖

/-- Definitional equation for `volumeWeightedMatrixNorm`. -/
theorem volumeWeightedMatrixNorm_def {N : ℕ} (c : Fin N) (alpha : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) :
    volumeWeightedMatrixNorm c alpha M =
      open scoped Matrix.Norms.L2Operator in
      ‖((volumeWeightDiagSqrt c alpha * M * volumeWeightDiagInvSqrt c alpha).map
        Complex.ofReal)‖ :=
  rfl

private lemma l2_opNorm_map_ofReal_eq_real {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    open scoped Matrix.Norms.L2Operator in
    ‖A.map Complex.ofReal‖ = ‖A‖ := by
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
  set Tℝ := (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin N) (n := Fin N)).trans
    LinearMap.toContinuousLinearMap A
  set Tℂ := (Matrix.toEuclideanLin (𝕜 := ℂ) (m := Fin N) (n := Fin N)).trans
    LinearMap.toContinuousLinearMap (A.map Complex.ofReal)
  have hTℝ_apply : ∀ (u : EuclideanSpace ℝ (Fin N)) (i : Fin N),
      Tℝ u i = ∑ j : Fin N, A i j * u j := fun u i ↦ by
    change Matrix.toEuclideanCLM (𝕜 := ℝ) A u i = _
    rw [Matrix.toEuclideanCLM_apply_apply]
  have hTℂ_apply : ∀ (z : EuclideanSpace ℂ (Fin N)) (i : Fin N),
      Tℂ z i = ∑ j : Fin N, (A i j : ℂ) * z j := fun z i ↦ by
    change Matrix.toEuclideanCLM (𝕜 := ℂ) (A.map Complex.ofReal) z i = _
    rw [Matrix.toEuclideanCLM_apply_apply]
    simp [Matrix.map_apply]
  refine le_antisymm ?_ ?_
  · rw [ContinuousLinearMap.opNorm_le_iff (norm_nonneg Tℝ)]
    intro z
    let u : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun i ↦ (z i).re
    let v : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun i ↦ (z i).im
    have hz_sq : ‖z‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : ‖z i‖ ^ 2 = Complex.normSq (z i) := Complex.sq_norm _
      have h2 : ‖u i‖ ^ 2 = (z i).re * (z i).re := by simp [u, Real.norm_eq_abs, sq]
      have h3 : ‖v i‖ ^ 2 = (z i).im * (z i).im := by simp [v, Real.norm_eq_abs, sq]
      rw [h1, h2, h3, Complex.normSq_apply]
    have hTz_sq : ‖Tℂ z‖ ^ 2 = ‖Tℝ u‖ ^ 2 + ‖Tℝ v‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hre : (Tℂ z i).re = Tℝ u i := by
        rw [hTℂ_apply, hTℝ_apply]
        simp [u]
      have him : (Tℂ z i).im = Tℝ v i := by
        rw [hTℂ_apply, hTℝ_apply]
        simp [v]
      have h1 : ‖Tℂ z i‖ ^ 2 = Complex.normSq (Tℂ z i) := Complex.sq_norm _
      have h2 : ‖Tℝ u i‖ ^ 2 = (Tℝ u i) * (Tℝ u i) := by simp [Real.norm_eq_abs, sq]
      have h3 : ‖Tℝ v i‖ ^ 2 = (Tℝ v i) * (Tℝ v i) := by simp [Real.norm_eq_abs, sq]
      rw [h1, h2, h3, Complex.normSq_apply, hre, him]
    have hu_sq : ‖Tℝ u‖ ^ 2 ≤ ‖Tℝ‖ ^ 2 * ‖u‖ ^ 2 := by
      have hu := ContinuousLinearMap.le_opNorm Tℝ u
      nlinarith [norm_nonneg (Tℝ u), norm_nonneg Tℝ, norm_nonneg u]
    have hv_sq : ‖Tℝ v‖ ^ 2 ≤ ‖Tℝ‖ ^ 2 * ‖v‖ ^ 2 := by
      have hv := ContinuousLinearMap.le_opNorm Tℝ v
      nlinarith [norm_nonneg (Tℝ v), norm_nonneg Tℝ, norm_nonneg v]
    have hbound_sq : ‖Tℂ z‖ ^ 2 ≤ (‖Tℝ‖ * ‖z‖) ^ 2 := by
      calc ‖Tℂ z‖ ^ 2 = ‖Tℝ u‖ ^ 2 + ‖Tℝ v‖ ^ 2 := hTz_sq
        _ ≤ ‖Tℝ‖ ^ 2 * ‖u‖ ^ 2 + ‖Tℝ‖ ^ 2 * ‖v‖ ^ 2 := add_le_add hu_sq hv_sq
        _ = ‖Tℝ‖ ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by ring
        _ = ‖Tℝ‖ ^ 2 * ‖z‖ ^ 2 := by rw [hz_sq]
        _ = (‖Tℝ‖ * ‖z‖) ^ 2 := by ring
    have hrhs : 0 ≤ ‖Tℝ‖ * ‖z‖ := mul_nonneg (norm_nonneg Tℝ) (norm_nonneg z)
    nlinarith [norm_nonneg (Tℂ z)]
  · rw [ContinuousLinearMap.opNorm_le_iff (norm_nonneg Tℂ)]
    intro u
    let z : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 fun i ↦ (u i : ℂ)
    have hz_norm : ‖z‖ = ‖u‖ := by
      rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [z]
    have hTz_norm : ‖Tℂ z‖ = ‖Tℝ u‖ := by
      rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : Tℂ z i = (Tℝ u i : ℂ) := by
        rw [hTℂ_apply, hTℝ_apply]
        simp [z, Complex.ofReal_sum, Complex.ofReal_mul]
      rw [hi, Complex.norm_real]
    rw [← hTz_norm, ← hz_norm]
    exact ContinuousLinearMap.le_opNorm Tℂ z

/-- Equivalence of `volumeWeightedMatrixNorm` with the real `ℓ²` operator norm of
`W_alpha^{1/2} M W_alpha^{-1/2}`. -/
theorem volumeWeightedMatrixNorm_eq_real_l2_opNorm {N : ℕ} (c : Fin N) (alpha : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) :
    volumeWeightedMatrixNorm c alpha M =
      open scoped Matrix.Norms.L2Operator in
      ‖volumeWeightDiagSqrt c alpha * M * volumeWeightDiagInvSqrt c alpha‖ :=
  l2_opNorm_map_ofReal_eq_real _

/-- Operator norm bound `‖M x‖_alpha ≤ ‖M‖_alpha * ‖x‖_alpha` for `0 < alpha`. -/
theorem volumeWeightedNorm_mulVec_le {N : ℕ} (c : Fin N) {alpha : ℝ} (hα : 0 < alpha)
    (M : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) :
    volumeWeightedNorm c alpha (M.mulVec x) ≤
      volumeWeightedMatrixNorm c alpha M * volumeWeightedNorm c alpha x := by
  open scoped Matrix.Norms.L2Operator in
  set A := volumeWeightDiagSqrt c alpha * M * volumeWeightDiagInvSqrt c alpha
  have hconj : A.mulVec ((volumeWeightDiagSqrt c alpha).mulVec x) =
      (volumeWeightDiagSqrt c alpha).mulVec (M.mulVec x) := by
    simp only [A, Matrix.mulVec_mulVec]
    rw [Matrix.mul_assoc, volumeWeightDiagInvSqrt_mul_sqrt c hα, Matrix.mul_one]
  let y : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 ((volumeWeightDiagSqrt c alpha).mulVec x)
  have hy_norm : ‖y‖ = volumeWeightedNorm c alpha x :=
    norm_toLp_volumeWeightDiagSqrt_mulVec c hα.le x
  have hAy_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A y‖ =
      volumeWeightedNorm c alpha (M.mulVec x) := by
    change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A
      (WithLp.toLp 2 ((volumeWeightDiagSqrt c alpha).mulVec x))‖ = _
    rw [Matrix.toEuclideanCLM_toLp, hconj, norm_toLp_volumeWeightDiagSqrt_mulVec c hα.le]
  rw [volumeWeightedMatrixNorm_eq_real_l2_opNorm, ← Matrix.l2_opNorm_toEuclideanCLM,
    ← hy_norm, ← hAy_norm]
  exact ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℝ) A) y

/-- Least-upper-bound characterization of the volume-weighted induced matrix norm for `0 < N`
and `0 < alpha`. -/
theorem isLUB_volumeWeightedMatrixNorm {N : ℕ} (hN : 0 < N) (c : Fin N) {alpha : ℝ}
    (hα : 0 < alpha) (M : Matrix (Fin N) (Fin N) ℝ) :
    IsLUB
      {r : ℝ | ∃ x : Fin N → ℝ, x ≠ 0 ∧
        r = volumeWeightedNorm c alpha (M.mulVec x) / volumeWeightedNorm c alpha x}
      (volumeWeightedMatrixNorm c alpha M) := by
  open scoped Matrix.Norms.L2Operator in
  set A := volumeWeightDiagSqrt c alpha * M * volumeWeightDiagInvSqrt c alpha
  refine ⟨?_, ?_⟩
  · rintro r ⟨x, hx, rfl⟩
    have hxpos : 0 < volumeWeightedNorm c alpha x :=
      lt_of_le_of_ne (volumeWeightedNorm_nonneg c alpha x)
        (Ne.symm (mt (volumeWeightedNorm_eq_zero_iff c hα x).mp hx))
    exact (div_le_iff₀ hxpos).mpr (volumeWeightedNorm_mulVec_le c hα M x)
  · intro b hb
    let i0 : Fin N := ⟨0, hN⟩
    have hx0_ne : (Pi.single i0 (1 : ℝ) : Fin N → ℝ) ≠ 0 := by
      intro h0
      have := congrFun h0 i0
      simp at this
    have hb_nonneg : 0 ≤ b := by
      have hr0_mem :
          volumeWeightedNorm c alpha (M.mulVec (Pi.single i0 (1 : ℝ))) /
              volumeWeightedNorm c alpha (Pi.single i0 (1 : ℝ)) ∈
            {r : ℝ | ∃ x : Fin N → ℝ, x ≠ 0 ∧
              r = volumeWeightedNorm c alpha (M.mulVec x) / volumeWeightedNorm c alpha x} :=
        ⟨Pi.single i0 (1 : ℝ), hx0_ne, rfl⟩
      exact le_trans (div_nonneg (volumeWeightedNorm_nonneg _ _ _)
        (volumeWeightedNorm_nonneg _ _ _)) (hb hr0_mem)
    rw [volumeWeightedMatrixNorm_eq_real_l2_opNorm, ← Matrix.l2_opNorm_toEuclideanCLM,
      ContinuousLinearMap.opNorm_le_iff hb_nonneg]
    intro y
    let x : Fin N → ℝ := (volumeWeightDiagInvSqrt c alpha).mulVec (WithLp.ofLp y)
    have hDx : (volumeWeightDiagSqrt c alpha).mulVec x = WithLp.ofLp y := by
      simp only [x, Matrix.mulVec_mulVec, volumeWeightDiagSqrt_mul_invSqrt c hα, Matrix.one_mulVec]
    have hy_eq : y = WithLp.toLp 2 ((volumeWeightDiagSqrt c alpha).mulVec x) := by
      rw [hDx, WithLp.toLp_ofLp]
    have hconj : A.mulVec ((volumeWeightDiagSqrt c alpha).mulVec x) =
        (volumeWeightDiagSqrt c alpha).mulVec (M.mulVec x) := by
      simp only [A, Matrix.mulVec_mulVec]
      rw [Matrix.mul_assoc, volumeWeightDiagInvSqrt_mul_sqrt c hα, Matrix.mul_one]
    have hy_norm : ‖y‖ = volumeWeightedNorm c alpha x := by
      rw [hy_eq, norm_toLp_volumeWeightDiagSqrt_mulVec c hα.le x]
    have hAy_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A y‖ =
        volumeWeightedNorm c alpha (M.mulVec x) := by
      rw [hy_eq, Matrix.toEuclideanCLM_toLp, hconj, norm_toLp_volumeWeightDiagSqrt_mulVec c hα.le]
    rw [hy_norm, hAy_norm]
    by_cases hx : x = 0
    · rw [hx]
      simp [volumeWeightedNorm_def, volumeWeightedNormSq_def]
    · have hxpos : 0 < volumeWeightedNorm c alpha x :=
        lt_of_le_of_ne (volumeWeightedNorm_nonneg c alpha x)
          (Ne.symm (mt (volumeWeightedNorm_eq_zero_iff c hα x).mp hx))
      have hr_mem :
          volumeWeightedNorm c alpha (M.mulVec x) / volumeWeightedNorm c alpha x ∈
            {r : ℝ | ∃ x' : Fin N → ℝ, x' ≠ 0 ∧
              r = volumeWeightedNorm c alpha (M.mulVec x') / volumeWeightedNorm c alpha x'} :=
        ⟨x, hx, rfl⟩
      exact (div_le_iff₀ hxpos).mp (hb hr_mem)

/-- Supremum formula for the volume-weighted induced matrix norm `‖M‖_alpha` when `0 < N` and
`0 < alpha`. -/
theorem volumeWeightedMatrixNorm_eq_sSup {N : ℕ} (hN : 0 < N) (c : Fin N) {alpha : ℝ}
    (hα : 0 < alpha) (M : Matrix (Fin N) (Fin N) ℝ) :
    volumeWeightedMatrixNorm c alpha M =
      sSup {r : ℝ | ∃ x : Fin N → ℝ, x ≠ 0 ∧
        r = volumeWeightedNorm c alpha (M.mulVec x) / volumeWeightedNorm c alpha x} := by
  let i0 : Fin N := ⟨0, hN⟩
  have hne : Set.Nonempty
      {r : ℝ | ∃ x : Fin N → ℝ, x ≠ 0 ∧
        r = volumeWeightedNorm c alpha (M.mulVec x) / volumeWeightedNorm c alpha x} := by
    refine ⟨_, Pi.single i0 (1 : ℝ), ?_, rfl⟩
    intro h0
    have := congrFun h0 i0
    simp at this
  exact ((isLUB_volumeWeightedMatrixNorm hN c hα M).csSup_eq hne).symm

/-- Volume-weighted alignment `𝒜_alpha(x, y) = |⟨x, y⟩_alpha| / (‖x‖_alpha * ‖y‖_alpha)`. -/
@[expose] def volumeWeightedAlignment {N : ℕ} (c : Fin N) (alpha : ℝ)
    (x y : Fin N → ℝ) : ℝ :=
  |volumeWeightedInner c alpha x y| /
    (volumeWeightedNorm c alpha x * volumeWeightedNorm c alpha y)

/-- Definitional equation for `volumeWeightedAlignment`. -/
theorem volumeWeightedAlignment_def {N : ℕ} (c : Fin N) (alpha : ℝ) (x y : Fin N → ℝ) :
    volumeWeightedAlignment c alpha x y =
      |volumeWeightedInner c alpha x y| /
        (volumeWeightedNorm c alpha x * volumeWeightedNorm c alpha y) :=
  rfl

/-- Symmetry of `volumeWeightedAlignment`. -/
theorem volumeWeightedAlignment_comm {N : ℕ} (c : Fin N) (alpha : ℝ) (x y : Fin N → ℝ) :
    volumeWeightedAlignment c alpha x y = volumeWeightedAlignment c alpha y x := by
  simp only [volumeWeightedAlignment_def, volumeWeightedInner_comm, mul_comm]

/-- Volume-weighted alignment lies in `[0, 1]` whenever `0 ≤ alpha`. -/
theorem volumeWeightedAlignment_mem_Icc {N : ℕ} (c : Fin N) {alpha : ℝ} (hα : 0 ≤ alpha)
    (x y : Fin N → ℝ) :
    volumeWeightedAlignment c alpha x y ∈ Set.Icc 0 1 := by
  refine ⟨?_, ?_⟩
  · rw [volumeWeightedAlignment_def]
    exact div_nonneg (abs_nonneg _)
      (mul_nonneg (volumeWeightedNorm_nonneg _ _ _) (volumeWeightedNorm_nonneg _ _ _))
  · rw [volumeWeightedAlignment_def]
    have hden_nonneg : 0 ≤ volumeWeightedNorm c alpha x * volumeWeightedNorm c alpha y :=
      mul_nonneg (volumeWeightedNorm_nonneg _ _ _) (volumeWeightedNorm_nonneg _ _ _)
    rcases eq_or_lt_of_le hden_nonneg with h0 | hpos
    · rw [← h0, div_zero]
      exact zero_le_one
    · exact (div_le_one hpos).mpr (abs_volumeWeightedInner_le c hα x y)

/-- Nonzero left scalar invariance of `volumeWeightedAlignment`. -/
theorem volumeWeightedAlignment_smul_left {N : ℕ} (c : Fin N) (alpha : ℝ) {t : ℝ} (ht : t ≠ 0)
    (x y : Fin N → ℝ) :
    volumeWeightedAlignment c alpha (t • x) y = volumeWeightedAlignment c alpha x y := by
  simp only [volumeWeightedAlignment_def, volumeWeightedInner_smul_left, abs_mul,
    volumeWeightedNorm_smul, mul_assoc]
  exact mul_div_mul_left _ _ (abs_ne_zero.mpr ht)

/-- Nonzero right scalar invariance of `volumeWeightedAlignment`. -/
theorem volumeWeightedAlignment_smul_right {N : ℕ} (c : Fin N) (alpha : ℝ) {t : ℝ} (ht : t ≠ 0)
    (x y : Fin N → ℝ) :
    volumeWeightedAlignment c alpha x (t • y) = volumeWeightedAlignment c alpha x y := by
  rw [volumeWeightedAlignment_comm, volumeWeightedAlignment_smul_left c alpha ht,
    volumeWeightedAlignment_comm]

/-! ### Alignment of the cell-merging correction with the localized unstable mode -/

private lemma forwardUpwindSteps_sub_one {N : ℕ} [NeZero N] (hN : 2 ≤ N) (c : Fin N) :
    forwardUpwindSteps c (c - 1) = N - 1 := by
  rw [forwardUpwindSteps_def]
  have hsub : c - 1 - c = (-1 : Fin N) := by abel
  rw [hsub]
  simp [Fin.val_neg, Nat.mod_eq_of_lt (by omega : 1 < N), show N ≠ 1 by omega]

private lemma localizedEigenvector_sub_one {N : ℕ} [NeZero N] (hN : 2 ≤ N) (c : Fin N)
    (alpha : ℝ) :
    localizedEigenvector N c alpha (c - 1) = localizedRoot N alpha ^ (N - 1) := by
  rw [localizedEigenvector_def, forwardUpwindSteps_sub_one hN c]

/-- Exact squared volume-weighted norm of `cellMergingDirection`:
`‖alpha e_{c - 1} - e_c‖_alpha^2 = alpha * (1 + alpha)`. -/
theorem volumeWeightedNormSq_cellMergingDirection {N : ℕ} [NeZero N] (hN : 2 ≤ N) (c : Fin N)
    (alpha : ℝ) :
    volumeWeightedNormSq c alpha (cellMergingDirection N c alpha) = alpha * (1 + alpha) := by
  have hne : c - 1 ≠ c := sub_one_ne_self hN c
  have hmem : c - 1 ∈ Finset.univ.erase c := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  rw [volumeWeightedNormSq_def, cellMergingDirection_self hN c alpha,
    ← Finset.add_sum_erase _ _ hmem, cellMergingDirection_sub_one hN c alpha]
  have hzero :
      ∑ i ∈ (Finset.univ.erase c).erase (c - 1),
          cellMergingDirection N c alpha i * cellMergingDirection N c alpha i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi1 : i ≠ c - 1 := (Finset.mem_erase.mp hi).1
    have hic : i ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    rw [cellMergingDirection_of_ne hi1 hic alpha, zero_mul]
  rw [hzero]
  ring

/-- Exact volume-weighted inner product of `cellMergingDirection` with `localizedEigenvector`:
`⟨alpha e_{c - 1} - e_c, v_u⟩_alpha = alpha * (q_u(alpha) ^ (N - 1) - 1)`. -/
theorem volumeWeightedInner_cellMergingDirection_localizedEigenvector {N : ℕ} [NeZero N]
    (hN : 2 ≤ N) (c : Fin N) (alpha : ℝ) :
    volumeWeightedInner c alpha (cellMergingDirection N c alpha)
        (localizedEigenvector N c alpha) =
      alpha * (localizedRoot N alpha ^ (N - 1) - 1) := by
  have hne : c - 1 ≠ c := sub_one_ne_self hN c
  have hmem : c - 1 ∈ Finset.univ.erase c := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  rw [volumeWeightedInner_def, cellMergingDirection_self hN c alpha, localizedEigenvector_self,
    ← Finset.add_sum_erase _ _ hmem, cellMergingDirection_sub_one hN c alpha,
    localizedEigenvector_sub_one hN c alpha]
  have hzero :
      ∑ i ∈ (Finset.univ.erase c).erase (c - 1),
          cellMergingDirection N c alpha i * localizedEigenvector N c alpha i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi1 : i ≠ c - 1 := (Finset.mem_erase.mp hi).1
    have hic : i ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    rw [cellMergingDirection_of_ne hi1 hic alpha, zero_mul]
  rw [hzero]
  ring

/-- Uniform quantitative `O(alpha)` bound on `1 - 𝒜_alpha(alpha e_{c - 1} - e_c, v_u)` for
`3 ≤ N` and `alpha ∈ (0, 1 / 5]`. -/
theorem alignment_cellMergingDirection_localizedEigenvector_uniform_bound {N : ℕ} [NeZero N]
    (hN : 3 ≤ N) (c : Fin N) {alpha : ℝ} (hα : alpha ∈ Set.Ioc 0 (1 / 5)) :
    |1 - volumeWeightedAlignment c alpha (cellMergingDirection N c alpha)
        (localizedEigenvector N c alpha)| ≤
      (3 * (N : ℝ) + 2) * alpha := by
  have hN2 : 2 ≤ N := by omega
  have hα_pos : 0 < alpha := hα.1
  have hα_le : alpha ≤ 1 / 5 := hα.2
  obtain ⟨_, _, hq_abs⟩ := localizedRoot_bounds hN ⟨hα_pos, hα_le⟩
  set q := localizedRoot N alpha
  set d := cellMergingDirection N c alpha
  set v := localizedEigenvector N c alpha
  have hq_le_one : |q| ≤ 1 := by linarith
  have hq_sq : |q| ^ 2 ≤ 3 * alpha ^ 2 := by
    have h1 : |q| ^ 2 ≤ ((185 / 128 : ℝ) * alpha) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hq_abs 2
    nlinarith [sq_nonneg alpha]
  have hq_N1 : |q ^ (N - 1)| ≤ 3 * alpha ^ 2 := by
    rw [abs_pow]
    exact (pow_le_pow_of_le_one (abs_nonneg _) hq_le_one (by omega : 2 ≤ N - 1)).trans hq_sq
  have hinner_lb : alpha * (1 - 3 * alpha ^ 2) ≤ |volumeWeightedInner c alpha d v| := by
    rw [volumeWeightedInner_cellMergingDirection_localizedEigenvector hN2 c alpha,
      abs_mul, abs_of_pos hα_pos]
    refine mul_le_mul_of_nonneg_left ?_ hα_pos.le
    have htri : (1 : ℝ) ≤ |q ^ (N - 1) - 1| + |q ^ (N - 1)| := by
      have h1 : (1 : ℝ) = |1 - q ^ (N - 1) + q ^ (N - 1)| := by
        rw [sub_add_cancel]
        norm_num
      calc (1 : ℝ) = |1 - q ^ (N - 1) + q ^ (N - 1)| := h1
        _ ≤ |1 - q ^ (N - 1)| + |q ^ (N - 1)| := abs_add_le _ _
        _ = |q ^ (N - 1) - 1| + |q ^ (N - 1)| := by rw [abs_sub_comm]
    linarith
  have hv_sq_ub : volumeWeightedNormSq c alpha v ≤ alpha * (1 + 3 * (N : ℝ) * alpha) := by
    rw [volumeWeightedNormSq_def]
    have hv_c : alpha * v c * v c = alpha := by simp [v]
    have hsum_ub : ∑ i ∈ Finset.univ.erase c, v i * v i ≤ (N : ℝ) * (3 * alpha ^ 2) := by
      have hterm : ∀ i ∈ Finset.univ.erase c, v i * v i ≤ 3 * alpha ^ 2 := fun i hi ↦ by
        have hic : i ≠ c := (Finset.mem_erase.mp hi).1
        have hpos : 0 < forwardUpwindSteps c i :=
          Nat.pos_of_ne_zero fun h0 ↦ hic (sub_eq_zero.mp (Fin.ext h0))
        have hstep : 2 ≤ 2 * forwardUpwindSteps c i := by omega
        have hv_eq : v i * v i = |q| ^ (2 * forwardUpwindSteps c i) := by
          calc v i * v i = (q ^ forwardUpwindSteps c i) ^ 2 := by
                simp [q, v, localizedEigenvector_def, sq]
            _ = (q ^ 2) ^ forwardUpwindSteps c i := by rw [← pow_mul, mul_comm, pow_mul]
            _ = (|q| ^ 2) ^ forwardUpwindSteps c i := by rw [sq_abs]
            _ = |q| ^ (2 * forwardUpwindSteps c i) := by rw [← pow_mul]
        rw [hv_eq]
        exact (pow_le_pow_of_le_one (abs_nonneg _) hq_le_one hstep).trans hq_sq
      calc ∑ i ∈ Finset.univ.erase c, v i * v i
          ≤ ∑ _i ∈ Finset.univ.erase c, 3 * alpha ^ 2 := Finset.sum_le_sum hterm
        _ = ((Finset.univ.erase c).card : ℝ) * (3 * alpha ^ 2) := by simp [nsmul_eq_mul]
        _ ≤ (N : ℝ) * (3 * alpha ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact Nat.cast_le.mpr ((Finset.card_le_univ _).trans (by simp))
    linarith [show (N : ℝ) * (3 * alpha ^ 2) = alpha * (3 * (N : ℝ) * alpha) by ring]
  have hv_sq_lb : alpha ≤ volumeWeightedNormSq c alpha v := by
    rw [volumeWeightedNormSq_def]
    have hv_c : alpha * v c * v c = alpha := by simp [v]
    have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.univ.erase c, v i * v i :=
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    linarith
  have hprod_ub : volumeWeightedNorm c alpha d * volumeWeightedNorm c alpha v ≤
      alpha * (1 + (3 * (N : ℝ) + 1) * alpha) := by
    have hrhs_nonneg : 0 ≤ alpha * (1 + (3 * (N : ℝ) + 1) * alpha) := by positivity
    have hsq_le : (volumeWeightedNorm c alpha d * volumeWeightedNorm c alpha v) ^ 2 ≤
        (alpha * (1 + (3 * (N : ℝ) + 1) * alpha)) ^ 2 := by
      rw [mul_pow, sq_volumeWeightedNorm c hα_pos.le d, sq_volumeWeightedNorm c hα_pos.le v,
        volumeWeightedNormSq_cellMergingDirection hN2 c alpha]
      have hdiff_poly :
          (1 + (3 * (N : ℝ) + 1) * alpha) ^ 2 - (1 + alpha) * (1 + 3 * (N : ℝ) * alpha) =
            (3 * (N : ℝ) + 1) * alpha + (9 * (N : ℝ) ^ 2 + 3 * (N : ℝ) + 1) * alpha ^ 2 := by
        ring
      have hpoly : (1 + alpha) * (1 + 3 * (N : ℝ) * alpha) ≤
          (1 + (3 * (N : ℝ) + 1) * alpha) ^ 2 := by
        have hpos_diff : 0 ≤ (3 * (N : ℝ) + 1) * alpha +
            (9 * (N : ℝ) ^ 2 + 3 * (N : ℝ) + 1) * alpha ^ 2 := by positivity
        linarith
      calc alpha * (1 + alpha) * volumeWeightedNormSq c alpha v
          ≤ alpha * (1 + alpha) * (alpha * (1 + 3 * (N : ℝ) * alpha)) :=
            mul_le_mul_of_nonneg_left hv_sq_ub (by positivity)
        _ = alpha ^ 2 * ((1 + alpha) * (1 + 3 * (N : ℝ) * alpha)) := by ring
        _ ≤ alpha ^ 2 * (1 + (3 * (N : ℝ) + 1) * alpha) ^ 2 :=
            mul_le_mul_of_nonneg_left hpoly (sq_nonneg alpha)
        _ = (alpha * (1 + (3 * (N : ℝ) + 1) * alpha)) ^ 2 := by ring
    nlinarith [volumeWeightedNorm_nonneg c alpha d, volumeWeightedNorm_nonneg c alpha v]
  have hden_pos : 0 < volumeWeightedNorm c alpha d * volumeWeightedNorm c alpha v := by
    have hd_pos : 0 < volumeWeightedNorm c alpha d := by
      rw [volumeWeightedNorm_def, volumeWeightedNormSq_cellMergingDirection hN2 c alpha]
      exact Real.sqrt_pos.mpr (by positivity)
    have hv_pos : 0 < volumeWeightedNorm c alpha v := by
      rw [volumeWeightedNorm_def]
      exact Real.sqrt_pos.mpr (lt_of_lt_of_le hα_pos hv_sq_lb)
    exact mul_pos hd_pos hv_pos
  have halign_lb : (1 - 3 * alpha ^ 2) / (1 + (3 * (N : ℝ) + 1) * alpha) ≤
      volumeWeightedAlignment c alpha d v := by
    rw [volumeWeightedAlignment_def]
    calc (1 - 3 * alpha ^ 2) / (1 + (3 * (N : ℝ) + 1) * alpha)
        = (alpha * (1 - 3 * alpha ^ 2)) / (alpha * (1 + (3 * (N : ℝ) + 1) * alpha)) :=
          (mul_div_mul_left _ _ hα_pos.ne').symm
      _ ≤ (alpha * (1 - 3 * alpha ^ 2)) /
            (volumeWeightedNorm c alpha d * volumeWeightedNorm c alpha v) :=
          div_le_div_of_nonneg_left (by nlinarith) hden_pos hprod_ub
      _ ≤ |volumeWeightedInner c alpha d v| /
            (volumeWeightedNorm c alpha d * volumeWeightedNorm c alpha v) :=
          div_le_div_of_nonneg_right hinner_lb hden_pos.le
  have halign_ub : volumeWeightedAlignment c alpha d v ≤ 1 :=
    (volumeWeightedAlignment_mem_Icc c hα_pos.le d v).2
  rw [abs_of_nonneg (sub_nonneg.mpr halign_ub)]
  have hden1_pos : 0 < 1 + (3 * (N : ℝ) + 1) * alpha := by positivity
  have hdiff : 1 - (1 - 3 * alpha ^ 2) / (1 + (3 * (N : ℝ) + 1) * alpha) ≤
      (3 * (N : ℝ) + 2) * alpha := by
    rw [one_sub_div hden1_pos.ne', div_le_iff₀ hden1_pos]
    nlinarith [sq_nonneg alpha]
  linarith

/-- Asymptotic `O(alpha)` alignment of `cellMergingDirection` with `localizedEigenvector`. -/
theorem alignment_cellMergingDirection_localizedEigenvector_isBigO {N : ℕ} [NeZero N]
    (hN : 3 ≤ N) (c : Fin N) :
    (fun alpha : ℝ ↦
        1 - volumeWeightedAlignment c alpha (cellMergingDirection N c alpha)
          (localizedEigenvector N c alpha)) =O[𝓝[>] 0] id := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨3 * (N : ℝ) + 2, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 5)] with alpha hα
  rw [Real.norm_eq_abs, id, Real.norm_eq_abs, abs_of_pos hα.1]
  exact alignment_cellMergingDirection_localizedEigenvector_uniform_bound hN c
    ⟨hα.1, hα.2.le⟩

/-- Uniform quantitative alignment theorem: for `3 ≤ N`, `alpha ∈ (0, 1 / 5]`, any CFL `lam`, and
any state `U` with nonzero merging amplitude `Delta(U) ≠ 0`,
`|1 - 𝒜_alpha(D(U), v_u)| ≤ (3 N + 2) * alpha`. -/
theorem cellMergingCorrection_alignment_uniform_bound {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    (c : Fin N) {alpha : ℝ} (hα : alpha ∈ Set.Ioc 0 (1 / 5)) (lam : ℝ) {U : Fin N → ℝ}
    (hdelta : cellMergingDelta N c alpha lam U ≠ 0) :
    |1 - volumeWeightedAlignment c alpha (cellMergingCorrection N c alpha lam U)
        (localizedEigenvector N c alpha)| ≤
      (3 * (N : ℝ) + 2) * alpha := by
  have h1α : 1 + alpha ≠ 0 := by linarith [hα.1]
  rw [cellMergingCorrection_eq_smul_direction (by omega : 2 ≤ N) c h1α lam U,
    volumeWeightedAlignment_smul_left c alpha hdelta]
  exact alignment_cellMergingDirection_localizedEigenvector_uniform_bound hN c hα

/-- Asymptotic alignment of the cell-merging correction `D(U)` with the unstable mode `v_u` as
`alpha → 0+` along any parameter schedule `lam : ℝ → ℝ` for which `Delta(U)` is eventually
nonzero. -/
theorem cellMergingCorrection_alignment_isBigO {N : ℕ} [NeZero N] (hN : 3 ≤ N) (c : Fin N)
    (lam : ℝ → ℝ) (U : Fin N → ℝ)
    (hdelta : ∀ᶠ alpha : ℝ in 𝓝[>] 0, cellMergingDelta N c alpha (lam alpha) U ≠ 0) :
    (fun alpha : ℝ ↦
        1 - volumeWeightedAlignment c alpha (cellMergingCorrection N c alpha (lam alpha) U)
          (localizedEigenvector N c alpha)) =O[𝓝[>] 0] id := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨3 * (N : ℝ) + 2, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 5), hdelta] with alpha hα hd
  rw [Real.norm_eq_abs, id, Real.norm_eq_abs, abs_of_pos hα.1]
  exact cellMergingCorrection_alignment_uniform_bound hN c ⟨hα.1, hα.2.le⟩ (lam alpha) hd

/-- For any fixed positive CFL `lam > 0` and any state `U` with a nonzero jump `U c ≠ U (c - 1)`
across the cut-cell left face, `Delta(U)` is nonzero for all sufficiently small `alpha > 0` and
`1 - 𝒜_alpha(D(U), v_u) = O(alpha)`. -/
theorem cellMergingCorrection_alignment_fixedLam_isBigO {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    (c : Fin N) {lam : ℝ} (hlam : 0 < lam) {U : Fin N → ℝ} (hjump : U c ≠ U (c - 1)) :
    (∀ᶠ alpha : ℝ in 𝓝[>] 0, cellMergingDelta N c alpha lam U ≠ 0) ∧
      (fun alpha : ℝ ↦
        1 - volumeWeightedAlignment c alpha (cellMergingCorrection N c alpha lam U)
          (localizedEigenvector N c alpha)) =O[𝓝[>] 0] id := by
  have hdelta : ∀ᶠ alpha : ℝ in 𝓝[>] 0, cellMergingDelta N c alpha lam U ≠ 0 := by
    set A := lam * (U (c - 1) - U (c - 1 - 1))
    set B := U c - U (c - 1)
    have hB_ne : B ≠ 0 := sub_ne_zero.mpr hjump
    have hB_pos : 0 < |B| := abs_pos.mpr hB_ne
    have hden_pos : 0 < |A| + |B| + 1 := by positivity
    have hδ_pos : 0 < lam * |B| / (|A| + |B| + 1) := div_pos (mul_pos hlam hB_pos) hden_pos
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with alpha hα
    rw [cellMergingDelta_eq_jumps (by omega : 2 ≤ N) c alpha lam U]
    have h1α : 1 + alpha ≠ 0 := by linarith [hα.1]
    refine div_ne_zero ?_ h1α
    have hlt : alpha * (|A| + |B| + 1) < lam * |B| := (lt_div_iff₀ hden_pos).mp hα.2
    have hA_lo : -|A| ≤ A := neg_abs_le A
    have hA_hi : A ≤ |A| := le_abs_self A
    intro hnum
    have hmul := congrArg (fun x : ℝ ↦ x * alpha) hnum
    simp only [zero_mul] at hmul
    have hrew : (A + (1 - lam / alpha) * B) * alpha = (A + B) * alpha - lam * B := by
      field_simp [hα.1.ne']
      ring
    rw [hrew] at hmul
    rcases abs_cases B with ⟨hBp, _⟩ | ⟨hBn, _⟩
    · nlinarith [hα.1]
    · nlinarith [hα.1]
  exact ⟨hdelta, cellMergingCorrection_alignment_isBigO hN c (fun _ ↦ lam) U hdelta⟩

/-! ### Non-vacuity instantiation -/

/-- Concrete `N = 4` non-vacuity witness for cell-merging alignment on `c = 0`, `lam = 1 / 2`, and
the unit cut-cell indicator `U = Pi.single 0 1`. -/
theorem concrete_four_cell_alignment :
    (∀ᶠ alpha : ℝ in 𝓝[>] 0, cellMergingDelta 4 0 alpha (1 / 2) (Pi.single 0 1) ≠ 0) ∧
      (fun alpha : ℝ ↦
        1 - volumeWeightedAlignment 0 alpha
          (cellMergingCorrection 4 0 alpha (1 / 2) (Pi.single 0 1))
          (localizedEigenvector 4 0 alpha)) =O[𝓝[>] 0] id := by
  refine cellMergingCorrection_alignment_fixedLam_isBigO (by decide : 3 ≤ 4) (0 : Fin 4)
    (by norm_num : (0 : ℝ) < 1 / 2) ?_
  simp

end Papers.arxiv_2607_28808
