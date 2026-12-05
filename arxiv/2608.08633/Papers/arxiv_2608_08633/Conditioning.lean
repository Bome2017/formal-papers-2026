module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonis Polemitis, Nicholas Christakis,
   Dimitris Drikakis, "Exact Finite-Horizon Memory, Conditioning, and Dissipative Decay in
   Coarse Upwind Finite-Volume Prediction", arXiv:2608.08633, https://arxiv.org/abs/2608.08633.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08633.Defs
public import PaperLib.Analysis.Matrix.Perturbation
public import TauCeti.Analysis.InnerProductSpace.SingularValues

import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
import PaperLib.Analysis.Matrix.OperatorNormSchur
import TauCeti.Analysis.Matrix.SingularValues
import Mathlib.Tactic

/-!
# Stable Observability, Queue Conditioning, and Gramian Monotonicity

This module formalizes the stable observability, operator-conditioning, effective-rank, and
observability-Gramian monotonicity results for the periodic scalar upwind hierarchy of Polemitis,
Christakis, and Drikakis (`arXiv:2608.08633`) under standard Lean axioms, inside
`namespace Papers.arxiv_2608_08633`:

1. **Collar-to-queue matrix conditioning**: `collarToQueueInvMatrix`, lower-triangularity and
   determinant `collarToQueueMatrix_det`, exact binomial-inversion inverse
   `collarToQueueMatrix_mul_inv` and `collarToQueueInvMatrix_mul`, induced `ℓ_∞` norms and
   condition number `collarToQueueMatrix_linfty_opNorm`, `collarToQueueMatrix_inv_linfty_opNorm`,
   `collarToQueueMatrix_linftyCondNumber`, and two-sided smallest singular-value bounds
   `collarToQueueMatrix_minSingularValue_bounds`.
2. **Spatial conditioning of periodic divergence**: kernel vector `periodicDiff_constOne`, unitary
   DFT singular-value characterization `periodicDiffMatrix_singularValues`, zero smallest singular
   value `periodicDiffMatrix_singularValues_last`, and smallest nonzero singular value
   `2 * sin (π / P)` via `periodicDiffMatrix_singularValues_penult` and
   `periodicDiff_isLeast_pos_singularValues`.
3. **Effective rank and Gramian monotonicity**: `effectiveRank_le_rank`,
   `effectiveRank_eq_card_singularValues_gt`, additive Gramian expansion `obsGramian_eq_sum`,
   `obsGramian_succ_eq`, Loewner monotonicity `obsGramian_posSemidef_sub`, singular-value
   monotonicity `obsMatrix_singularValues_mono`, and fixed-tolerance numerical rank monotonicity
   `numericalRank_obsMatrix_mono`.

## Source correspondence

- `sn-article.tex`, Section `\label{sec:stable-observability}`:
  - `\label{thm:conditioning}`: `collarToQueueInvMatrix`, `collarToQueueMatrix_upper_eq_zero`,
    `collarToQueueMatrix_diag`, `collarToQueueMatrix_det`, `collarToQueueMatrix_mul_inv`,
    `collarToQueueInvMatrix_mul`, `isUnit_collarToQueueMatrix`, `collarToQueueMatrix_inv`,
    `collarToQueueMatrix_linfty_opNorm`, `collarToQueueMatrix_inv_linfty_opNorm`,
    `collarToQueueMatrix_linftyCondNumber`, `collarToQueueMatrix_minSingularValue_bounds`.
  - `\label{prop:spatial-conditioning}`: `periodicDiff_constOne`,
    `periodicDiffMatrix_singularValues`, `periodicDiffMatrix_singularValues_last`,
    `periodicDiffMatrix_singularValues_penult`, `periodicDiff_isLeast_pos_singularValues`,
    `periodicDiff_spatial_conditioning`.
  - Effective rank definition: `effectiveRank_le_rank`, `effectiveRank_eq_card_singularValues_gt`.
- `sn-article.tex`, Section `\label{sec:num_exp}` (Gramian
  monotonicity): `obsGramian_eq_sum`, `obsGramian_succ_eq`, `obsGramian_posSemidef_sub`,
  `obsGramian_quadratic_mono`, `obsMatrix_singularValues_mono`, `numericalRank_obsMatrix_mono`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_08633

/-! ### Collar-to-queue matrix algebra, inverse, and determinant -/

section CollarToQueueAlgebra

open scoped Matrix

/-- Explicit inverse collar-to-queue matrix $T_q^{-1} \in \mathbb{R}^{q \times q}$ given by
$(T_q^{-1})_{t,j} = \lambda^{-(t+1)} \binom{t}{j} [-(1-\lambda)]^{t-j}$ for $j \le t$ and $0$ for
$j > t$. -/
noncomputable def collarToQueueInvMatrix (q : ℕ) (lam : ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun (t j : Fin q) ↦
    if (j : ℕ) ≤ (t : ℕ) then
      lam ^ (-((t : ℕ) + 1 : ℤ)) * (Nat.choose t j : ℝ) *
        (-(1 - lam)) ^ ((t : ℕ) - (j : ℕ))
    else 0

/-- Definitional unfolding of `collarToQueueInvMatrix`. -/
theorem collarToQueueInvMatrix_def (q : ℕ) (lam : ℝ) :
    collarToQueueInvMatrix q lam = Matrix.of fun (t j : Fin q) ↦
      if (j : ℕ) ≤ (t : ℕ) then
        lam ^ (-((t : ℕ) + 1 : ℤ)) * (Nat.choose t j : ℝ) *
          (-(1 - lam)) ^ ((t : ℕ) - (j : ℕ))
      else 0 := by rfl

/-- Entrywise formula for `collarToQueueInvMatrix` when `j ≤ t`. -/
@[simp, grind =]
theorem collarToQueueInvMatrix_apply_le {q : ℕ} (lam : ℝ) {t j : Fin q}
    (hjt : (j : ℕ) ≤ (t : ℕ)) :
    collarToQueueInvMatrix q lam t j =
      lam ^ (-((t : ℕ) + 1 : ℤ)) * (Nat.choose t j : ℝ) *
        (-(1 - lam)) ^ ((t : ℕ) - (j : ℕ)) := by
  rw [collarToQueueInvMatrix_def, Matrix.of_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hjt h

/-- Entrywise formula for `collarToQueueInvMatrix` when `t < j`. -/
@[simp, grind =]
theorem collarToQueueInvMatrix_apply_gt {q : ℕ} (lam : ℝ) {t j : Fin q}
    (htj : (t : ℕ) < (j : ℕ)) :
    collarToQueueInvMatrix q lam t j = 0 := by
  rw [collarToQueueInvMatrix_def, Matrix.of_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr htj)

/-- Strict upper triangular entries of `collarToQueueMatrix` vanish. -/
theorem collarToQueueMatrix_upper_eq_zero (q : ℕ) (lam : ℝ) {t j : Fin q}
    (htj : (t : ℕ) < (j : ℕ)) : collarToQueueMatrix q lam t j = 0 :=
  collarToQueueMatrix_apply_gt lam htj

/-- `collarToQueueMatrix q lam` is lower triangular (`Matrix.IsLowerTriangular`). -/
theorem collarToQueueMatrix_isLowerTriangular (q : ℕ) (lam : ℝ) :
    (collarToQueueMatrix q lam).IsLowerTriangular := fun _ _ h ↦
  collarToQueueMatrix_apply_gt lam (OrderDual.toDual_lt_toDual.mp h)

/-- `collarToQueueInvMatrix q lam` is lower triangular (`Matrix.IsLowerTriangular`). -/
theorem collarToQueueInvMatrix_isLowerTriangular (q : ℕ) (lam : ℝ) :
    (collarToQueueInvMatrix q lam).IsLowerTriangular := fun _ _ h ↦
  collarToQueueInvMatrix_apply_gt lam (OrderDual.toDual_lt_toDual.mp h)

/-- Diagonal entries of `collarToQueueMatrix q lam` are `lam ^ (t + 1)`. -/
theorem collarToQueueMatrix_diag (q : ℕ) (lam : ℝ) (t : Fin q) :
    collarToQueueMatrix q lam t t = lam ^ ((t : ℕ) + 1) := by
  rw [collarToQueueMatrix_apply_le lam le_rfl]
  simp

/-- Diagonal entries of `collarToQueueInvMatrix q lam` are `lam ^ (-(t + 1 : ℤ))`. -/
theorem collarToQueueInvMatrix_diag (q : ℕ) (lam : ℝ) (t : Fin q) :
    collarToQueueInvMatrix q lam t t = lam ^ (-((t : ℕ) + 1 : ℤ)) := by
  rw [collarToQueueInvMatrix_apply_le lam le_rfl]
  simp

private lemma sum_fin_add_one (q : ℕ) :
    ∑ t : Fin q, ((t : ℕ) + 1) = q * (q + 1) / 2 := by
  have h2 : 2 * ∑ t ∈ Finset.range q, (t + 1) = q * (q + 1) := by
    induction q with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hsum : ∑ t : Fin q, ((t : ℕ) + 1) = ∑ t ∈ Finset.range q, (t + 1) :=
    Fin.sum_univ_eq_sum_range (fun t ↦ t + 1) q
  omega

/-- Determinant formula for the collar-to-queue matrix:
`det T_q = \lambda^{q(q+1)/2}`. -/
theorem collarToQueueMatrix_det (q : ℕ) (lam : ℝ) :
    (collarToQueueMatrix q lam).det = lam ^ (q * (q + 1) / 2) := by
  rw [Matrix.det_of_isLowerTriangular _ (collarToQueueMatrix_isLowerTriangular q lam)]
  simp_rw [collarToQueueMatrix_diag, Finset.prod_pow_eq_pow_sum, sum_fin_add_one]

private lemma sum_choose_alternating_eq (d : ℕ) :
    ∑ k ∈ Finset.range (d + 1), (-1 : ℝ) ^ k * (d.choose k : ℝ) =
      if d = 0 then 1 else 0 := by
  have hz : ((∑ k ∈ Finset.range (d + 1), ((-1 : ℤ) ^ k * (d.choose k : ℤ)) : ℤ) : ℝ) =
      ((if d = 0 then (1 : ℤ) else 0 : ℤ) : ℝ) :=
    congrArg Int.cast Int.alternating_sum_range_choose
  push_cast at hz
  simpa only [apply_ite (Int.cast (R := ℝ)), Int.cast_one, Int.cast_zero] using hz

/-- Right inverse identity for `collarToQueueMatrix`: for `lam ≠ 0`,
`collarToQueueMatrix q lam * collarToQueueInvMatrix q lam = 1`. -/
theorem collarToQueueMatrix_mul_inv (q : ℕ) {lam : ℝ} (hlam : lam ≠ 0) :
    collarToQueueMatrix q lam * collarToQueueInvMatrix q lam = 1 := by
  ext t j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hjt : (j : ℕ) ≤ (t : ℕ)
  · have hzero : ∀ m : Fin q,
        collarToQueueMatrix q lam t m * collarToQueueInvMatrix q lam m j =
          if (j : ℕ) ≤ (m : ℕ) ∧ (m : ℕ) ≤ (t : ℕ) then
            (Nat.choose t j : ℝ) * (1 - lam) ^ ((t : ℕ) - (j : ℕ)) *
              ((-1 : ℝ) ^ ((m : ℕ) - (j : ℕ)) *
                ((Nat.choose ((t : ℕ) - (j : ℕ)) ((m : ℕ) - (j : ℕ))) : ℝ))
          else 0 := by
      intro m
      split_ifs with hm
      · rw [collarToQueueMatrix_apply_le lam hm.2, collarToQueueInvMatrix_apply_le lam hm.1]
        have hlam_mul : lam ^ ((m : ℕ) + 1) * lam ^ (-((m : ℕ) + 1 : ℤ)) = 1 := by
          rw [← zpow_natCast, ← zpow_add₀ hlam]
          push_cast
          simp
        have hneg_pow : (-(1 - lam)) ^ ((m : ℕ) - (j : ℕ)) =
            (-1 : ℝ) ^ ((m : ℕ) - (j : ℕ)) * (1 - lam) ^ ((m : ℕ) - (j : ℕ)) := by
          rw [neg_eq_neg_one_mul, mul_pow]
        have hpow_add : (1 - lam) ^ ((t : ℕ) - (m : ℕ)) * (1 - lam) ^ ((m : ℕ) - (j : ℕ)) =
            (1 - lam) ^ ((t : ℕ) - (j : ℕ)) := by
          rw [← pow_add]
          congr 1
          omega
        have hchoose : (Nat.choose t m : ℝ) * (Nat.choose m j : ℝ) =
            (Nat.choose t j : ℝ) *
              (Nat.choose ((t : ℕ) - (j : ℕ)) ((m : ℕ) - (j : ℕ)) : ℝ) := by
          exact_mod_cast Nat.choose_mul hm.1
        calc
          ((Nat.choose t m : ℝ) * (1 - lam) ^ ((t : ℕ) - (m : ℕ)) * lam ^ ((m : ℕ) + 1)) *
              (lam ^ (-((m : ℕ) + 1 : ℤ)) * (Nat.choose m j : ℝ) *
                (-(1 - lam)) ^ ((m : ℕ) - (j : ℕ)))
            = ((Nat.choose t m : ℝ) * (Nat.choose m j : ℝ)) *
                ((-1 : ℝ) ^ ((m : ℕ) - (j : ℕ)) *
                  ((1 - lam) ^ ((t : ℕ) - (m : ℕ)) * (1 - lam) ^ ((m : ℕ) - (j : ℕ)))) *
                (lam ^ ((m : ℕ) + 1) * lam ^ (-((m : ℕ) + 1 : ℤ))) := by
              rw [hneg_pow]
              ring
          _ = _ := by
              rw [hchoose, hpow_add, hlam_mul]
              ring
      · rw [not_and_or, not_le, not_le] at hm
        rcases hm with hmj | htm
        · rw [collarToQueueInvMatrix_apply_gt lam hmj, mul_zero]
        · rw [collarToQueueMatrix_apply_gt lam htm, zero_mul]
    simp_rw [hzero, ← Finset.sum_filter, ← Finset.mul_sum]
    have hreindex :
        (∑ m ∈ Finset.univ.filter (fun m : Fin q ↦ (j : ℕ) ≤ (m : ℕ) ∧ (m : ℕ) ≤ (t : ℕ)),
          (-1 : ℝ) ^ ((m : ℕ) - (j : ℕ)) *
            (Nat.choose ((t : ℕ) - (j : ℕ)) ((m : ℕ) - (j : ℕ)) : ℝ)) =
          ∑ k ∈ Finset.range ((t : ℕ) - (j : ℕ) + 1),
            (-1 : ℝ) ^ k * (Nat.choose ((t : ℕ) - (j : ℕ)) k : ℝ) := by
      refine Finset.sum_bij (fun m _ ↦ (m : ℕ) - (j : ℕ)) ?_ ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_filter] at hm
        rw [Finset.mem_range]
        omega
      · intro m₁ hm₁ m₂ hm₂ heq
        rw [Finset.mem_filter] at hm₁ hm₂
        exact Fin.ext (by omega)
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨⟨(j : ℕ) + k, by omega⟩, ?_, by simp⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
      · intro _ _; rfl
    rw [hreindex, sum_choose_alternating_eq]
    by_cases htj_eq : t = j
    · subst htj_eq
      simp
    · have hdiff_ne : (t : ℕ) - (j : ℕ) ≠ 0 := fun h ↦ htj_eq (Fin.ext (by omega))
      simp [htj_eq, hdiff_ne]
  · have htj : (t : ℕ) < (j : ℕ) := Nat.lt_of_not_ge hjt
    have hne : t ≠ j := fun h ↦ by subst h; exact Nat.lt_irrefl _ htj
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rcases le_or_gt (m : ℕ) (t : ℕ) with hmt | htm
    · rw [collarToQueueInvMatrix_apply_gt lam (lt_of_le_of_lt hmt htj), mul_zero]
    · rw [collarToQueueMatrix_apply_gt lam htm, zero_mul]

/-- Left inverse identity for `collarToQueueMatrix`: for `lam ≠ 0`,
`collarToQueueInvMatrix q lam * collarToQueueMatrix q lam = 1`. -/
theorem collarToQueueInvMatrix_mul (q : ℕ) {lam : ℝ} (hlam : lam ≠ 0) :
    collarToQueueInvMatrix q lam * collarToQueueMatrix q lam = 1 := by
  have hdet : IsUnit (collarToQueueMatrix q lam).det := by
    have h1 : (collarToQueueMatrix q lam).det * (collarToQueueInvMatrix q lam).det = 1 := by
      rw [← Matrix.det_mul, collarToQueueMatrix_mul_inv q hlam, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨(collarToQueueInvMatrix q lam).det, h1⟩
  rw [← Matrix.inv_eq_right_inv (collarToQueueMatrix_mul_inv q hlam)]
  exact Matrix.nonsing_inv_mul _ hdet

/-- For `lam ≠ 0`, `collarToQueueMatrix q lam` is invertible (`IsUnit`). -/
theorem isUnit_collarToQueueMatrix (q : ℕ) {lam : ℝ} (hlam : lam ≠ 0) :
    IsUnit (collarToQueueMatrix q lam) :=
  isUnit_iff_exists_inv.mpr ⟨collarToQueueInvMatrix q lam, collarToQueueMatrix_mul_inv q hlam⟩

/-- For `lam ≠ 0`, `(collarToQueueMatrix q lam)⁻¹ = collarToQueueInvMatrix q lam`. -/
theorem collarToQueueMatrix_inv (q : ℕ) {lam : ℝ} (hlam : lam ≠ 0) :
    (collarToQueueMatrix q lam)⁻¹ = collarToQueueInvMatrix q lam :=
  Matrix.inv_eq_right_inv (collarToQueueMatrix_mul_inv q hlam)

end CollarToQueueAlgebra

/-! ### `ℓ_∞` norms and condition number of `T_q` -/

section CollarToQueueLinfty

open scoped Matrix Matrix.Norms.Operator

private lemma collarToQueueMatrix_rowL1Norm {q : ℕ} {lam : ℝ} (hlam_pos : 0 < lam)
    (hlam_le : lam ≤ 1) (t : Fin q) :
    Matrix.rowL1Norm (collarToQueueMatrix q lam) t = lam := by
  have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam_le
  have hterm : ∀ j : Fin q,
      ‖collarToQueueMatrix q lam t j‖ =
        if (j : ℕ) ≤ (t : ℕ) then
          lam * ((Nat.choose t j : ℝ) * lam ^ (j : ℕ) * (1 - lam) ^ ((t : ℕ) - (j : ℕ)))
        else 0 := by
    intro j
    split_ifs with hj
    · rw [collarToQueueMatrix_apply_le lam hj, Real.norm_eq_abs, abs_of_nonneg]
      · rw [pow_succ']
        ring
      · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h1lam _))
          (pow_nonneg hlam_pos.le _)
    · rw [collarToQueueMatrix_apply_gt lam (Nat.lt_of_not_ge hj), norm_zero]
  rw [Matrix.rowL1Norm_def]
  simp_rw [hterm, ← Finset.sum_filter, ← Finset.mul_sum]
  have hreindex :
      (∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ (j : ℕ) ≤ (t : ℕ)),
        (Nat.choose t j : ℝ) * lam ^ (j : ℕ) * (1 - lam) ^ ((t : ℕ) - (j : ℕ))) =
        ∑ j ∈ Finset.range ((t : ℕ) + 1),
          lam ^ j * (1 - lam) ^ ((t : ℕ) - j) * (Nat.choose t j : ℝ) := by
    refine Finset.sum_bij (fun j _ ↦ (j : ℕ)) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_range]
      omega
    · intro j₁ _ j₂ _ heq
      exact Fin.ext heq
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨⟨k, by omega⟩, ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by dsimp; omega⟩
    · intro j _
      ring
  rw [hreindex, ← add_pow, add_sub_cancel, one_pow, mul_one]

private lemma collarToQueueInvMatrix_rowL1Norm {q : ℕ} {lam : ℝ} (hlam_pos : 0 < lam)
    (hlam_le : lam ≤ 1) (t : Fin q) :
    Matrix.rowL1Norm (collarToQueueInvMatrix q lam) t =
      lam ^ (-((t : ℕ) + 1 : ℤ)) * (2 - lam) ^ (t : ℕ) := by
  have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam_le
  have hterm : ∀ j : Fin q,
      ‖collarToQueueInvMatrix q lam t j‖ =
        if (j : ℕ) ≤ (t : ℕ) then
          lam ^ (-((t : ℕ) + 1 : ℤ)) *
            ((1 : ℝ) ^ (j : ℕ) * (1 - lam) ^ ((t : ℕ) - (j : ℕ)) * (Nat.choose t j : ℝ))
        else 0 := by
    intro j
    split_ifs with hj
    · rw [collarToQueueInvMatrix_apply_le lam hj, norm_mul, norm_mul, Real.norm_eq_abs,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (zpow_nonneg hlam_pos.le _),
        abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_neg, abs_of_nonneg h1lam, one_pow]
      ring
    · rw [collarToQueueInvMatrix_apply_gt lam (Nat.lt_of_not_ge hj), norm_zero]
  rw [Matrix.rowL1Norm_def]
  simp_rw [hterm, ← Finset.sum_filter, ← Finset.mul_sum]
  have hreindex :
      (∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ (j : ℕ) ≤ (t : ℕ)),
        (1 : ℝ) ^ (j : ℕ) * (1 - lam) ^ ((t : ℕ) - (j : ℕ)) * (Nat.choose t j : ℝ)) =
        ∑ j ∈ Finset.range ((t : ℕ) + 1),
          (1 : ℝ) ^ j * (1 - lam) ^ ((t : ℕ) - j) * (Nat.choose t j : ℝ) := by
    refine Finset.sum_bij (fun j _ ↦ (j : ℕ)) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_range]
      omega
    · intro j₁ _ j₂ _ heq
      exact Fin.ext heq
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨⟨k, by omega⟩, ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by dsimp; omega⟩
    · intro _ _; rfl
  rw [hreindex, ← add_pow]
  ring

private lemma collarToQueueInvMatrix_rowL1Norm_le_last {q : ℕ} [NeZero q] {lam : ℝ}
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1) (t : Fin q) :
    Matrix.rowL1Norm (collarToQueueInvMatrix q lam) t ≤
      lam ^ (-(q : ℤ)) * (2 - lam) ^ (q - 1) := by
  rw [collarToQueueInvMatrix_rowL1Norm hlam_pos hlam_le]
  have hq : 1 ≤ q := NeZero.pos q
  have ht1 : (t : ℕ) + 1 ≤ q := t.isLt
  have ht_sub : (t : ℕ) ≤ q - 1 := by omega
  have hinv_ge : 1 ≤ lam⁻¹ := (one_le_inv₀ hlam_pos).mpr hlam_le
  have h1 : lam ^ (-((t : ℕ) + 1 : ℤ)) ≤ lam ^ (-(q : ℤ)) := by
    rw [show (-((t : ℕ) + 1 : ℤ)) = -((((t : ℕ) + 1 : ℕ) : ℤ)) by push_cast; rfl,
      zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow]
    exact pow_le_pow_right₀ hinv_ge ht1
  have h2 : (2 - lam) ^ (t : ℕ) ≤ (2 - lam) ^ (q - 1) :=
    pow_le_pow_right₀ (by linarith) ht_sub
  exact mul_le_mul h1 h2 (pow_nonneg (by linarith) _) (zpow_nonneg hlam_pos.le _)

private lemma collarToQueueInvMatrix_maxRowL1Norm (q : ℕ) [NeZero q] {lam : ℝ}
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1) :
    Matrix.maxRowL1Norm (collarToQueueInvMatrix q lam) =
      lam ^ (-(q : ℤ)) * (2 - lam) ^ (q - 1) := by
  have hrhs_nn : 0 ≤ lam ^ (-(q : ℤ)) * (2 - lam) ^ (q - 1) :=
    mul_nonneg (zpow_nonneg hlam_pos.le _) (pow_nonneg (by linarith) _)
  refine le_antisymm ?_ ?_
  · exact (Matrix.maxRowL1Norm_le_iff _).mpr
      ⟨hrhs_nn, collarToQueueInvMatrix_rowL1Norm_le_last hlam_pos hlam_le⟩
  · let t_last : Fin q := ⟨q - 1, Nat.sub_lt (NeZero.pos q) Nat.one_pos⟩
    have hlast : Matrix.rowL1Norm (collarToQueueInvMatrix q lam) t_last =
        lam ^ (-(q : ℤ)) * (2 - lam) ^ (q - 1) := by
      rw [collarToQueueInvMatrix_rowL1Norm hlam_pos hlam_le]
      have hq1 : ((t_last : ℕ) + 1 : ℤ) = (q : ℤ) := by
        exact_mod_cast Nat.sub_add_cancel (NeZero.pos q)
      simp only [t_last] at hq1 ⊢
      rw [hq1]
    exact hlast ▸ Matrix.rowL1Norm_le_maxRowL1Norm (collarToQueueInvMatrix q lam) t_last

private lemma linfty_opNorm_eq_maxRowL1Norm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ = Matrix.maxRowL1Norm A := by
  rw [Matrix.linfty_opNorm_def, Matrix.maxRowL1Norm_def]
  congr 1
  refine Finset.sup_congr rfl fun i _ ↦ ?_
  exact Subtype.ext (by simp [Matrix.rowL1Norm_def, NNReal.coe_sum])

/-- Induced `ℓ_∞` operator norm of the collar-to-queue matrix: `‖T_q‖_∞ = λ`. -/
theorem collarToQueueMatrix_linfty_opNorm (q : ℕ) [NeZero q] {lam : ℝ}
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1) :
    ‖collarToQueueMatrix q lam‖ = lam := by
  rw [linfty_opNorm_eq_maxRowL1Norm]
  refine le_antisymm ?_ ?_
  · exact (Matrix.maxRowL1Norm_le_iff _).mpr
      ⟨hlam_pos.le, fun t ↦ (collarToQueueMatrix_rowL1Norm hlam_pos hlam_le t).le⟩
  · have h0 := Matrix.rowL1Norm_le_maxRowL1Norm (collarToQueueMatrix q lam) (0 : Fin q)
    rwa [collarToQueueMatrix_rowL1Norm hlam_pos hlam_le] at h0

/-- Induced `ℓ_∞` operator norm of the inverse collar-to-queue matrix:
`‖T_q⁻¹‖_∞ = λ^{-q} (2 - λ)^{q-1}`. -/
theorem collarToQueueMatrix_inv_linfty_opNorm (q : ℕ) [NeZero q] {lam : ℝ}
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1) :
    ‖(collarToQueueMatrix q lam)⁻¹‖ = lam ^ (-(q : ℤ)) * (2 - lam) ^ (q - 1) := by
  rw [collarToQueueMatrix_inv q hlam_pos.ne', linfty_opNorm_eq_maxRowL1Norm]
  exact collarToQueueInvMatrix_maxRowL1Norm q hlam_pos hlam_le

/-- Induced `ℓ_∞` condition number of the collar-to-queue matrix:
`κ_∞(T_q) = ((2 - λ) / λ)^{q-1}`. -/
theorem collarToQueueMatrix_linftyCondNumber (q : ℕ) [NeZero q] {lam : ℝ}
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1) :
    (collarToQueueMatrix q lam).linftyCondNumber = ((2 - lam) / lam) ^ (q - 1) := by
  rw [Matrix.linftyCondNumber_def, collarToQueueMatrix_linfty_opNorm q hlam_pos hlam_le,
    collarToQueueMatrix_inv_linfty_opNorm q hlam_pos hlam_le]
  have hq : q = (q - 1) + 1 := (Nat.sub_add_cancel (NeZero.pos q)).symm
  have hz : lam * lam ^ (-(q : ℤ)) = (lam ^ (q - 1))⁻¹ := by
    conv_lhs => rw [hq]
    push_cast
    rw [neg_add, zpow_add₀ hlam_pos.ne', zpow_neg, zpow_neg, zpow_one, zpow_natCast,
      ← mul_assoc, mul_right_comm lam _ lam⁻¹, mul_inv_cancel₀ hlam_pos.ne', one_mul]
  calc
    lam * (lam ^ (-(q : ℤ)) * (2 - lam) ^ (q - 1))
      = (lam * lam ^ (-(q : ℤ))) * (2 - lam) ^ (q - 1) := by ring
    _ = (lam ^ (q - 1))⁻¹ * (2 - lam) ^ (q - 1) := by rw [hz]
    _ = ((2 - lam) / lam) ^ (q - 1) := by rw [div_pow, div_eq_inv_mul]

end CollarToQueueLinfty

/-! ### Spectral conditioning and smallest singular value of `T_q` -/

section CollarToQueueL2

open scoped Matrix Matrix.Norms.L2Operator

private lemma l2_opNorm_le_sqrt_card_mul_maxRowL1Norm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) :
    ‖A‖ ≤ Real.sqrt (Fintype.card m) * Matrix.maxRowL1Norm A := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (Real.sqrt_nonneg _) (Matrix.maxRowL1Norm_nonneg A)) fun x ↦ ?_
  have hrow : ∀ i : m,
      ‖(A.toEuclideanLin x).ofLp i‖ ≤ Matrix.maxRowL1Norm A * ‖x‖ := fun i ↦ by
    calc
      ‖(A.toEuclideanLin x).ofLp i‖ = |∑ j : n, A i j * x.ofLp j| := rfl
      _ ≤ ∑ j : n, |A i j * x.ofLp j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : n, |A i j| * |x.ofLp j| := by simp_rw [abs_mul]
      _ ≤ ∑ j : n, |A i j| * ‖x‖ :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (abs_nonneg _)
      _ = Matrix.rowL1Norm A i * ‖x‖ := by
          rw [← Finset.sum_mul, Matrix.rowL1Norm_def]
          rfl
      _ ≤ Matrix.maxRowL1Norm A * ‖x‖ :=
          mul_le_mul_of_nonneg_right (Matrix.rowL1Norm_le_maxRowL1Norm A i) (norm_nonneg x)
  have hsq : ‖A.toEuclideanLin x‖ ^ 2 ≤
      (Real.sqrt (Fintype.card m) * Matrix.maxRowL1Norm A * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ i : m, ‖(A.toEuclideanLin x).ofLp i‖ ^ 2
        ≤ ∑ _i : m, (Matrix.maxRowL1Norm A * ‖x‖) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hrow i) 2
      _ = (Fintype.card m : ℝ) * (Matrix.maxRowL1Norm A * ‖x‖) ^ 2 := by simp
      _ = (Real.sqrt (Fintype.card m) * Matrix.maxRowL1Norm A * ‖x‖) ^ 2 := by
          rw [mul_assoc, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          ring
  exact le_of_sq_le_sq hsq
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Matrix.maxRowL1Norm_nonneg A)) (norm_nonneg x))

/-- Two-sided smallest singular-value bounds for `collarToQueueMatrix`: `λ^q / (√q (2 -
λ)^{q-1}) ≤ σ_{min}(T_q) ≤ λ^q`. -/
theorem collarToQueueMatrix_minSingularValue_bounds (q : ℕ) [NeZero q] {lam : ℝ}
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1) :
    lam ^ q / (Real.sqrt q * (2 - lam) ^ (q - 1)) ≤
        (Matrix.toEuclideanLin (collarToQueueMatrix q lam)).singularValues (q - 1) ∧
      (Matrix.toEuclideanLin (collarToQueueMatrix q lam)).singularValues (q - 1) ≤ lam ^ q := by
  let T := collarToQueueMatrix q lam
  have hT_unit : IsUnit T := isUnit_collarToQueueMatrix q hlam_pos.ne'
  have hσ_pos : 0 < (Matrix.toEuclideanLin T).singularValues (q - 1) :=
    Matrix.singularValues_pred_pos_of_isUnit hT_unit
  have hinv_norm : ‖T⁻¹‖ = ((Matrix.toEuclideanLin T).singularValues (q - 1))⁻¹ :=
    Matrix.l2_opNorm_inv_eq_inv_singularValues_pred hT_unit
  constructor
  · have hbound : ‖T⁻¹‖ ≤ Real.sqrt q * (lam ^ (-(q : ℤ)) * (2 - lam) ^ (q - 1)) := by
      have hTinv : T⁻¹ = collarToQueueInvMatrix q lam := collarToQueueMatrix_inv q hlam_pos.ne'
      rw [hTinv]
      have h1 := l2_opNorm_le_sqrt_card_mul_maxRowL1Norm (collarToQueueInvMatrix q lam)
      rwa [Fintype.card_fin, collarToQueueInvMatrix_maxRowL1Norm q hlam_pos hlam_le] at h1
    rw [hinv_norm] at hbound
    have hinv_le : (Real.sqrt q * (lam ^ (-(q : ℤ)) * (2 - lam) ^ (q - 1)))⁻¹ ≤
        (Matrix.toEuclideanLin T).singularValues (q - 1) := by
      simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hσ_pos) hbound
    have hrhs_eq : (Real.sqrt q * (lam ^ (-(q : ℤ)) * (2 - lam) ^ (q - 1)))⁻¹ =
        lam ^ q / (Real.sqrt q * (2 - lam) ^ (q - 1)) := by
      rw [zpow_neg, zpow_natCast, div_eq_mul_inv, mul_inv, mul_inv, inv_inv]
      ring
    exact hrhs_eq ▸ hinv_le
  · let i_last : Fin q := ⟨q - 1, Nat.sub_lt (NeZero.pos q) Nat.one_pos⟩
    let eVec : Fin q → ℝ := fun j ↦ if j = i_last then 1 else 0
    let e : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 eVec
    have he_norm : ‖e‖ = 1 := by
      have hsq : ‖e‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        rw [Finset.sum_eq_single i_last]
        · simp [e, eVec]
        · intro j _ hj; simp [e, eVec, hj]
        · intro hm; exact absurd (Finset.mem_univ i_last) hm
      nlinarith [norm_nonneg e]
    have hTe_coord : ∀ t : Fin q,
        (T.toEuclideanLin e).ofLp t = if t = i_last then lam ^ q else 0 := by
      intro t
      change (T *ᵥ e.ofLp) t = _
      rw [Matrix.mulVec, dotProduct]
      have hsingle : ∑ j : Fin q, T t j * eVec j = T t i_last := by
        rw [Finset.sum_eq_single i_last]
        · simp [eVec]
        · intro j _ hj; simp [eVec, hj]
        · intro hm; exact absurd (Finset.mem_univ i_last) hm
      rw [show e.ofLp = eVec from rfl, hsingle]
      split_ifs with ht
      · subst ht
        dsimp only [T]
        rw [collarToQueueMatrix_diag]
        have hq1 : (i_last : ℕ) + 1 = q := Nat.sub_add_cancel (NeZero.pos q)
        rw [hq1]
      · have hlt : (t : ℕ) < (i_last : ℕ) := by
          have h1 : (t : ℕ) ≠ (i_last : ℕ) := fun h ↦ ht (Fin.ext h)
          have h2 : (t : ℕ) < q := t.isLt
          dsimp [i_last] at h1 ⊢
          omega
        exact collarToQueueMatrix_apply_gt lam hlt
    have hTe_norm : ‖T.toEuclideanLin e‖ = lam ^ q := by
      have hsq : ‖T.toEuclideanLin e‖ ^ 2 = (lam ^ q) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp_rw [hTe_coord]
        rw [Finset.sum_eq_single i_last]
        · simp [Real.norm_eq_abs, abs_of_pos hlam_pos]
        · intro t _ ht; simp [ht]
        · intro hm; exact absurd (Finset.mem_univ i_last) hm
      have h1 : 0 ≤ ‖T.toEuclideanLin e‖ := norm_nonneg _
      have h2 : 0 ≤ lam ^ q := pow_nonneg hlam_pos.le q
      nlinarith
    have hinv_apply : T⁻¹.toEuclideanLin (T.toEuclideanLin e) = e := by
      apply WithLp.ofLp_injective 2
      change T⁻¹ *ᵥ (T *ᵥ e.ofLp) = e.ofLp
      rw [Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul T (T.isUnit_iff_isUnit_det.mp hT_unit), Matrix.one_mulVec]
    have hmul_le : ‖e‖ ≤ ‖T⁻¹‖ * ‖T.toEuclideanLin e‖ := by
      have h0 := T⁻¹.l2_opNorm_mulVec (T.toEuclideanLin e)
      have h_eq : (EuclideanSpace.equiv (Fin q) ℝ).symm (T⁻¹ *ᵥ (T.toEuclideanLin e).ofLp) =
          T⁻¹.toEuclideanLin (T.toEuclideanLin e) := rfl
      rwa [h_eq, hinv_apply] at h0
    rw [he_norm, hinv_norm, hTe_norm] at hmul_le
    exact (one_le_inv_mul₀ hσ_pos).mp hmul_le

end CollarToQueueL2

/-! ### Spatial conditioning of the periodic divergence -/

section SpatialConditioning

open scoped Matrix

/-- The all-ones vector lies in the kernel of `periodicDiff`: `B 1 = 0`. -/
theorem periodicDiff_constOne (P : ℕ) [NeZero P] :
    periodicDiff P (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) = 0 := by
  ext K
  simp [periodicDiff_apply]

private lemma dftCirculantEigenvalue_periodicDiff (P : ℕ) [NeZero P] (k : Fin P) :
    Matrix.dftCirculantEigenvalue
        (Complex.ofReal ∘ (Pi.single (0 : Fin P) (1 : ℝ) - Pi.single (-1 : Fin P) 1)) k =
      1 - Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (P : ℂ)) := by
  have hvec :
      Complex.ofReal ∘ (Pi.single (0 : Fin P) (1 : ℝ) - Pi.single (-1 : Fin P) 1) =
        Pi.single (0 : Fin P) (1 : ℂ) - Pi.single (-1 : Fin P) (1 : ℂ) := by
    ext j
    simp only [Function.comp_apply, Pi.sub_apply, Pi.single_apply]
    split_ifs <;> simp
  rw [hvec, Matrix.dftCirculantEigenvalue_sub, Matrix.dftCirculantEigenvalue_single_zero,
    Matrix.dftCirculantEigenvalue_single, one_mul]
  congr 1
  have hPne : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne P)
  rcases eq_or_ne P 1 with rfl | hP1
  · obtain rfl : k = 0 := Subsingleton.elim k 0
    simp
  · have hP_gt : 1 < P := lt_of_le_of_ne (NeZero.pos P) hP1.symm
    have hneg1 : ((-1 : Fin P) : ℂ) = (P : ℂ) - 1 := by
      have hval : ((-1 : Fin P) : ℕ) = P - 1 := by
        rw [Fin.val_neg', Fin.val_one' (n := P), Nat.mod_eq_of_lt hP_gt]
        exact Nat.mod_eq_of_lt (Nat.sub_lt (NeZero.pos P) Nat.one_pos)
      rw [← Complex.ofReal_natCast, hval, Nat.cast_sub (NeZero.pos P)]
      push_cast
      ring
    rw [hneg1, show -2 * Real.pi * Complex.I * (k : ℂ) * ((P : ℂ) - 1) / (P : ℂ) =
        2 * Real.pi * Complex.I * (k : ℂ) / (P : ℂ) +
          ((-(k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; field_simp [hPne]; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma norm_one_sub_exp_two_pi_I (P : ℕ) (k : Fin P) :
    ‖1 - Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (P : ℂ))‖ =
      2 * |Real.sin (Real.pi * (k : ℝ) / (P : ℝ))| := by
  let θ : ℝ := Real.pi * (k : ℝ) / (P : ℝ)
  have harg : 2 * Real.pi * Complex.I * (k : ℂ) / (P : ℂ) = ((2 * θ : ℝ) : ℂ) * Complex.I := by
    simp only [θ]
    push_cast
    ring
  rw [harg]
  have hsq :
      ‖1 - Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
        (2 * |Real.sin θ|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Complex.sub_im,
      Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_sub]
    have htrig : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
      rw [Real.cos_two_mul, ← Real.sin_sq_add_cos_sq θ]
      ring
    have hcs : Real.cos (2 * θ) ^ 2 + Real.sin (2 * θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    nlinarith [sq_abs (Real.sin θ)]
  exact le_antisymm
    (le_of_sq_le_sq hsq.le (mul_nonneg zero_le_two (abs_nonneg _)))
    (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))

private lemma map_ofReal_mem_unitaryGroup {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℝ) :
    U.map Complex.ofReal ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  have hstar : star (U.map Complex.ofReal) = (star U).map Complex.ofReal := by
    ext i j
    simp [Matrix.star_apply]
  rw [hstar]
  change RingHom.mapMatrix Complex.ofRealHom U *
      RingHom.mapMatrix Complex.ofRealHom (star U) = 1
  rw [← map_mul, hU, map_one]

private lemma singularValues_map_real_complex {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.toEuclideanLin (A.map Complex.ofReal)).singularValues =
      (Matrix.toEuclideanLin A).singularValues := by
  obtain ⟨U, V, hA⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary A
  let Uc : Matrix.unitaryGroup (Fin n) ℂ :=
    ⟨U.1.map Complex.ofReal, map_ofReal_mem_unitaryGroup U.2⟩
  let Vc : Matrix.unitaryGroup (Fin n) ℂ :=
    ⟨V.1.map Complex.ofReal, map_ofReal_mem_unitaryGroup V.2⟩
  have hAc : A.map Complex.ofReal = (Uc : Matrix (Fin n) (Fin n) ℂ) *
      Matrix.diagonal (fun j : Fin n ↦ (((Matrix.toEuclideanLin A).singularValues j : ℝ) : ℂ)) *
        Vc := by
    have hmap := congrArg (RingHom.mapMatrix Complex.ofRealHom) hA
    simp only [map_mul, RingHom.mapMatrix_apply] at hmap
    change A.map Complex.ofRealHom = _
    rw [hmap]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij]
  ext i
  by_cases hi : i < n
  · exact Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
      (A.map Complex.ofReal) (fun j : Fin n ↦ (Matrix.toEuclideanLin A).singularValues j)
      (fun j ↦ (Matrix.toEuclideanLin A).singularValues_nonneg j)
      (fun _ _ hab ↦ (Matrix.toEuclideanLin A).singularValues_antitone hab) Uc Vc hAc ⟨i, hi⟩
  · push Not at hi
    rw [(Matrix.toEuclideanLin (A.map Complex.ofReal)).singularValues_of_finrank_le
        (by simpa [finrank_euclideanSpace] using hi),
      (Matrix.toEuclideanLin A).singularValues_of_finrank_le
        (by simpa [finrank_euclideanSpace] using hi)]

private lemma permMatrix_mem_unitary {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Matrix.of fun i j : Fin n ↦ if i = σ j then (1 : ℂ) else 0) ∈
      Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ.symm a)]
  · simp [Matrix.star_apply, eq_comm]
  · intro k _ hk
    have hne : a ≠ σ k := fun h ↦ hk (by rw [h, Equiv.symm_apply_apply])
    simp [hne]
  · intro hm; exact absurd (Finset.mem_univ (σ.symm a)) hm

private lemma diagonal_eq_permMatrix_mul_diagonal_mul_star {n : ℕ} (σ : Equiv.Perm (Fin n))
    (f : Fin n → ℂ) :
    Matrix.diagonal f =
      (Matrix.of fun i j : Fin n ↦ if i = σ j then (1 : ℂ) else 0) *
        Matrix.diagonal (f ∘ σ) *
        star (Matrix.of fun i j : Fin n ↦ if i = σ j then (1 : ℂ) else 0) := by
  let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ if i = σ j then 1 else 0
  ext a b
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single (σ.symm a)]
  · simp only [Matrix.mul_diagonal, Matrix.of_apply, Equiv.apply_symm_apply, ↓reduceIte,
      Function.comp_apply, Matrix.star_apply, one_mul]
    split_ifs with hab hba hba
    · subst hab; simp
    · exact absurd hab.symm hba
    · exact absurd hba.symm hab
    · simp
  · intro k _ hk
    have hne : a ≠ σ k := fun h ↦ hk (by rw [h, Equiv.symm_apply_apply])
    simp [Matrix.mul_diagonal, hne]
  · intro hm; exact absurd (Finset.mem_univ (σ.symm a)) hm

/-- Full singular-value spectrum of `periodicDiffMatrix P`: there is a permutation
`σ : Equiv.Perm (Fin P)` ordering `k ↦ 2 * |sin (π k / P)|` in decreasing order such that the
singular values of `periodicDiffMatrix P` are `i ↦ 2 * |sin (π σ(i) / P)|`. -/
theorem periodicDiffMatrix_singularValues (P : ℕ) [NeZero P] :
    ∃ σ : Equiv.Perm (Fin P),
      Antitone (fun i : Fin P ↦ 2 * |Real.sin (Real.pi * (σ i : ℝ) / (P : ℝ))|) ∧
        ∀ i : Fin P,
          (Matrix.toEuclideanLin (periodicDiffMatrix P)).singularValues i =
            2 * |Real.sin (Real.pi * (σ i : ℝ) / (P : ℝ))| := by
  let d : Fin P → ℂ := fun k ↦ 1 - Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (P : ℂ))
  let s : Fin P → ℝ := fun k ↦ 2 * |Real.sin (Real.pi * (k : ℝ) / (P : ℝ))|
  let σ : Equiv.Perm (Fin P) := Tuple.sortDesc s
  have hanti : Antitone (s ∘ σ) := Tuple.antitone_sortDesc s
  have hs_norm : ∀ k : Fin P, ‖d k‖ = s k := fun k ↦ norm_one_sub_exp_two_pi_I P k
  let u : Fin P → ℂ := fun k ↦ if d k = 0 then 1 else d k / (s k : ℂ)
  have hd_eq : ∀ k : Fin P, d k = (s k : ℂ) * u k := fun k ↦ by
    by_cases hdk : d k = 0
    · simp [u, hdk, ← hs_norm k]
    · have hsk_ne : (s k : ℂ) ≠ 0 := by
        rw [← hs_norm k]
        exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hdk)
      simp only [u, hdk, ↓reduceIte]
      rw [mul_div_cancel₀ _ hsk_ne]
  have hu_norm : ∀ k : Fin P, ‖u k‖ = 1 := fun k ↦ by
    by_cases hdk : d k = 0
    · simp [u, hdk]
    · have hsk_pos : 0 < s k := by
        rw [← hs_norm k]
        exact norm_pos_iff.mpr hdk
      simp only [u, hdk, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hsk_pos, hs_norm k]
      exact div_self hsk_pos.ne'
  have hu_unitary : Matrix.diagonal u ∈ Matrix.unitaryGroup (Fin P) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single a]
    · simp only [Matrix.diagonal_apply_eq, Matrix.star_apply]
      by_cases hab : a = b
      · subst hab
        have hsq : u a * (starRingEnd ℂ) (u a) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm a, one_pow, Complex.ofReal_one]
        simp [hsq]
      · simp [Matrix.diagonal_apply_ne' _ hab, hab]
    · intro k _ hk
      simp [Matrix.diagonal_apply_ne' _ hk]
    · intro hm; exact absurd (Finset.mem_univ a) hm
  let M : Matrix (Fin P) (Fin P) ℂ := Matrix.of fun i j ↦ if i = σ j then 1 else 0
  let U_dft : Matrix.unitaryGroup (Fin P) ℂ :=
    ⟨Matrix.dftMatrix P, Matrix.dftMatrix_mem_unitaryGroup P⟩
  let U_perm : Matrix.unitaryGroup (Fin P) ℂ := ⟨M, permMatrix_mem_unitary σ⟩
  let U_phase : Matrix.unitaryGroup (Fin P) ℂ := ⟨Matrix.diagonal u, hu_unitary⟩
  let Uc : Matrix.unitaryGroup (Fin P) ℂ := U_dft * U_perm
  let Vc : Matrix.unitaryGroup (Fin P) ℂ := star U_perm * U_phase * star U_dft
  have hB_map : (periodicDiffMatrix P).map Complex.ofReal =
      (Uc : Matrix (Fin P) (Fin P) ℂ) * Matrix.diagonal (fun i ↦ (s (σ i) : ℂ)) * Vc := by
    have hcdt : (periodicDiffMatrix P).map Complex.ofReal =
        Matrix.dftMatrix P * Matrix.diagonal d * (Matrix.dftMatrix P)ᴴ := by
      rw [periodicDiffMatrix_eq_rowCirculant,
        Matrix.rowCirculant_ofReal_map_eq_dftMatrix_mul_diagonal]
      rw [show Matrix.dftCirculantEigenvalue
          (Complex.ofReal ∘ (Pi.single (0 : Fin P) (1 : ℝ) - Pi.single (-1 : Fin P) 1)) = d
        from funext (dftCirculantEigenvalue_periodicDiff P)]
    have hdiag_d : Matrix.diagonal d =
        Matrix.diagonal (fun k ↦ (s k : ℂ)) * Matrix.diagonal u := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext k
      exact hd_eq k
    rw [hcdt, hdiag_d, diagonal_eq_permMatrix_mul_diagonal_mul_star σ (fun k ↦ (s k : ℂ))]
    change Matrix.dftMatrix P * (M * Matrix.diagonal (fun i ↦ (s (σ i) : ℂ)) * star M *
        Matrix.diagonal u) * (Matrix.dftMatrix P)ᴴ =
      (Matrix.dftMatrix P * M) * Matrix.diagonal (fun i ↦ (s (σ i) : ℂ)) *
        (star M * Matrix.diagonal u * star (Matrix.dftMatrix P))
    simp only [Matrix.mul_assoc]
    rfl
  refine ⟨σ, hanti, fun i ↦ ?_⟩
  rw [← singularValues_map_real_complex]
  exact Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
    ((periodicDiffMatrix P).map Complex.ofReal) (s ∘ σ)
    (fun j ↦ mul_nonneg zero_le_two (abs_nonneg _)) hanti Uc Vc hB_map i

private lemma two_mul_sin_div_le_of_ne_zero {P : ℕ} [NeZero P] (hP : 2 ≤ P) {k : Fin P}
    (hk : k ≠ 0) :
    2 * Real.sin (Real.pi / (P : ℝ)) ≤
      2 * |Real.sin (Real.pi * (k : ℝ) / (P : ℝ))| := by
  have hP_pos : (0 : ℝ) < P := by positivity
  have hk_ge : 1 ≤ (k : ℕ) := Nat.pos_of_ne_zero fun h ↦ hk (Fin.ext h)
  have hk_lt : (k : ℕ) < P := k.isLt
  have hpi_ge : -(Real.pi / 2) ≤ Real.pi / (P : ℝ) :=
    (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ (0 : ℝ)).trans (by positivity)
  have hsin_le : Real.sin (Real.pi / (P : ℝ)) ≤ Real.sin (Real.pi * (k : ℝ) / (P : ℝ)) := by
    by_cases hmid : 2 * (k : ℕ) ≤ P
    · refine Real.sin_le_sin_of_le_of_le_pi_div_two hpi_ge ?_ ?_
      · have h2k : (2 : ℝ) * (k : ℝ) ≤ (P : ℝ) := by exact_mod_cast hmid
        rw [div_le_div_iff₀ hP_pos zero_lt_two]
        nlinarith [Real.pi_pos]
      · refine div_le_div_of_nonneg_right ?_ hP_pos.le
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
        nlinarith [Real.pi_pos]
    · push Not at hmid
      let m : ℕ := P - (k : ℕ)
      have hm_ge : 1 ≤ m := by omega
      have hm_2 : 2 * m ≤ P := by omega
      have hsin_eq : Real.sin (Real.pi * (k : ℝ) / (P : ℝ)) =
          Real.sin (Real.pi * (m : ℝ) / (P : ℝ)) := by
        have harg : Real.pi * (k : ℝ) / (P : ℝ) =
            Real.pi - Real.pi * (m : ℝ) / (P : ℝ) := by
          have hm_cast : (m : ℝ) = (P : ℝ) - (k : ℝ) := by
            dsimp only [m]
            rw [Nat.cast_sub (le_of_lt hk_lt)]
          rw [hm_cast]
          field_simp [hP_pos.ne']
          ring
        rw [harg, Real.sin_pi_sub]
      rw [hsin_eq]
      refine Real.sin_le_sin_of_le_of_le_pi_div_two hpi_ge ?_ ?_
      · have h2m : (2 : ℝ) * (m : ℝ) ≤ (P : ℝ) := by exact_mod_cast hm_2
        rw [div_le_div_iff₀ hP_pos zero_lt_two]
        nlinarith [Real.pi_pos]
      · refine div_le_div_of_nonneg_right ?_ hP_pos.le
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
        nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (Real.pi / (P : ℝ)) := by
    refine Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hP_pos) ?_
    exact (div_lt_self Real.pi_pos (by exact_mod_cast hP))
  have hsin_k_nonneg : 0 ≤ Real.sin (Real.pi * (k : ℝ) / (P : ℝ)) := hsin_pos.le.trans hsin_le
  rw [abs_of_nonneg hsin_k_nonneg]
  linarith

/-- The smallest singular value of `periodicDiffMatrix P` is `0`. -/
theorem periodicDiffMatrix_singularValues_last (P : ℕ) [NeZero P] :
    (Matrix.toEuclideanLin (periodicDiffMatrix P)).singularValues (P - 1) = 0 := by
  obtain ⟨σ, hanti, hσ⟩ := periodicDiffMatrix_singularValues P
  let iLast : Fin P := ⟨P - 1, Nat.sub_lt (NeZero.pos P) Nat.one_pos⟩
  change (Matrix.toEuclideanLin (periodicDiffMatrix P)).singularValues iLast = 0
  rw [hσ iLast]
  refine le_antisymm ?_ (mul_nonneg zero_le_two (abs_nonneg _))
  have hle : (2 * |Real.sin (Real.pi * (σ iLast : ℝ) / (P : ℝ))|) ≤
      2 * |Real.sin (Real.pi * (σ (σ.symm 0) : ℝ) / (P : ℝ))| :=
    hanti (by change (σ.symm 0 : ℕ) ≤ P - 1; omega)
  simpa using hle

/-- The smallest singular value of `periodicDiff P` is `0`. -/
theorem periodicDiff_singularValues_last (P : ℕ) [NeZero P] :
    (periodicDiff P).singularValues (P - 1) = 0 := by
  rw [periodicDiff_def]
  exact periodicDiffMatrix_singularValues_last P

/-- Positivity of `2 * sin (π / P)` for `2 ≤ P`. -/
theorem periodicDiff_minPosSingularValue_pos {P : ℕ} (hP : 2 ≤ P) :
    0 < 2 * Real.sin (Real.pi / (P : ℝ)) := by
  have hP_pos : (0 : ℝ) < P := by positivity
  refine mul_pos zero_lt_two (Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hP_pos) ?_)
  exact div_lt_self Real.pi_pos (by exact_mod_cast hP)

/-- Smallest nonzero singular value of `periodicDiffMatrix P`: for `2 ≤ P`,
`σ_{P-2}(B) = 2 sin(π / P)`. -/
theorem periodicDiffMatrix_singularValues_penult {P : ℕ} [NeZero P] (hP : 2 ≤ P) :
    (Matrix.toEuclideanLin (periodicDiffMatrix P)).singularValues (P - 2) =
      2 * Real.sin (Real.pi / (P : ℝ)) := by
  obtain ⟨σ, hanti, hσ⟩ := periodicDiffMatrix_singularValues P
  let s : Fin P → ℝ := fun k ↦ 2 * |Real.sin (Real.pi * (k : ℝ) / (P : ℝ))|
  let v₁ : ℝ := 2 * Real.sin (Real.pi / (P : ℝ))
  have hv₁_pos : 0 < v₁ := periodicDiff_minPosSingularValue_pos hP
  let iLast : Fin P := ⟨P - 1, by omega⟩
  let iPenult : Fin P := ⟨P - 2, by omega⟩
  change (Matrix.toEuclideanLin (periodicDiffMatrix P)).singularValues iPenult = v₁
  rw [hσ iPenult]
  have hlast0 : s (σ iLast) = 0 := by
    dsimp only [s]
    rw [← hσ iLast]
    exact periodicDiffMatrix_singularValues_last P
  have hupper : s (σ iPenult) ≤ v₁ := by
    let j₁ : Fin P := σ.symm ⟨1, by omega⟩
    have hj₁_val : s (σ j₁) = v₁ := by
      simp only [s, j₁, Equiv.apply_symm_apply, Nat.cast_one, mul_one, v₁]
      rw [abs_of_pos (by linarith)]
    have hj₁_ne : j₁ ≠ iLast := fun h ↦ by
      rw [h, hlast0] at hj₁_val
      linarith
    have hj₁_le : j₁ ≤ iPenult := by
      change (j₁ : ℕ) ≤ P - 2
      have hj₁_ne_nat : (j₁ : ℕ) ≠ P - 1 := fun h ↦ hj₁_ne (Fin.ext h)
      have hj₁_lt : (j₁ : ℕ) < P := j₁.isLt
      omega
    exact (hanti hj₁_le).trans_eq hj₁_val
  have hlower : v₁ ≤ s (σ iPenult) := by
    by_contra! hlt
    have hlt_last : s (σ iLast) < v₁ := (hanti (by change P - 2 ≤ P - 1; omega)).trans_lt hlt
    have hzero1 : σ iPenult = 0 := by
      by_contra hne
      exact hlt.not_ge (two_mul_sin_div_le_of_ne_zero hP hne)
    have hzero2 : σ iLast = 0 := by
      by_contra hne
      exact hlt_last.not_ge (two_mul_sin_div_le_of_ne_zero hP hne)
    have heq : iPenult = iLast := σ.injective (hzero1.trans hzero2.symm)
    have hnat : P - 2 = P - 1 := congrArg Fin.val heq
    omega
  exact le_antisymm hupper hlower

/-- Smallest nonzero singular value of `periodicDiff P`: for `2 ≤ P`,
`σ_{P-2}(B) = 2 sin(π / P)`. -/
theorem periodicDiff_singularValues_penult {P : ℕ} [NeZero P] (hP : 2 ≤ P) :
    (periodicDiff P).singularValues (P - 2) = 2 * Real.sin (Real.pi / (P : ℝ)) := by
  rw [periodicDiff_def]
  exact periodicDiffMatrix_singularValues_penult hP

/-- `2 sin (π / P)` is the least strictly positive singular value of `periodicDiff P`. -/
theorem periodicDiff_isLeast_pos_singularValues {P : ℕ} [NeZero P] (hP : 2 ≤ P) :
    IsLeast {x : ℝ | 0 < x ∧ ∃ i : ℕ, (periodicDiff P).singularValues i = x}
      (2 * Real.sin (Real.pi / (P : ℝ))) := by
  refine ⟨⟨periodicDiff_minPosSingularValue_pos hP, P - 2,
    periodicDiff_singularValues_penult hP⟩, ?_⟩
  rintro x ⟨hx_pos, i, rfl⟩
  rcases lt_or_ge i (P - 1) with hi | hi
  · rw [← periodicDiff_singularValues_penult hP]
    exact (periodicDiff P).singularValues_antitone (by omega)
  · have hzero : (periodicDiff P).singularValues i = 0 :=
      le_antisymm
        (((periodicDiff P).singularValues_antitone hi).trans_eq
          (periodicDiff_singularValues_last P))
        ((periodicDiff P).singularValues_nonneg i)
    linarith

/-- Bundled spatial conditioning proposition for the periodic divergence. -/
theorem periodicDiff_spatial_conditioning {P : ℕ} [NeZero P] (hP : 2 ≤ P) :
    periodicDiff P (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) = 0 ∧
      (∃ σ : Equiv.Perm (Fin P),
        Antitone (fun i : Fin P ↦ 2 * |Real.sin (Real.pi * (σ i : ℝ) / (P : ℝ))|) ∧
          ∀ i : Fin P,
            (periodicDiff P).singularValues i =
              2 * |Real.sin (Real.pi * (σ i : ℝ) / (P : ℝ))|) ∧
      (periodicDiff P).singularValues (P - 1) = 0 ∧
      (periodicDiff P).singularValues (P - 2) = 2 * Real.sin (Real.pi / (P : ℝ)) ∧
      0 < 2 * Real.sin (Real.pi / (P : ℝ)) := by
  refine ⟨periodicDiff_constOne P, ?_, periodicDiff_singularValues_last P,
    periodicDiff_singularValues_penult hP, periodicDiff_minPosSingularValue_pos hP⟩
  obtain ⟨σ, hanti, hσ⟩ := periodicDiffMatrix_singularValues P
  refine ⟨σ, hanti, fun i ↦ ?_⟩
  rw [periodicDiff_def]
  exact hσ i

end SpatialConditioning

/-! ### Effective rank and observability Gramian monotonicity -/

section EffectiveRankAndGramian

open scoped Matrix

/-- Effective numerical rank never exceeds the exact algebraic rank of `obsMatrix`:
`rank_τ(O_L) ≤ rank(O_L)`. -/
theorem effectiveRank_le_rank (P r L : ℕ) [NeZero P] [NeZero r] (lam C_svd eps_mach : ℝ) :
    effectiveRank P r L lam C_svd eps_mach ≤ (obsMatrix P r L lam).rank := by
  rw [effectiveRank_def]
  exact Matrix.numericalRank_le_rank _ _

/-- When `0 ≤ C_svd` and `0 ≤ eps_mach`, `effectiveRank` counts singular values of `obsMatrix`
strictly exceeding `τ = C_svd * eps_mach * max ((L + 1) * P) (P * r) * ‖O_L‖₂`. -/
theorem effectiveRank_eq_card_singularValues_gt (P r L : ℕ) [NeZero P] [NeZero r]
    (lam : ℝ) {C_svd eps_mach : ℝ} (hC : 0 ≤ C_svd) (heps : 0 ≤ eps_mach) :
    open scoped Matrix.Norms.L2Operator in
    let O := obsMatrix P r L lam
    let tau := C_svd * eps_mach * (max ((L + 1) * P) (P * r) : ℝ) * ‖O‖
    effectiveRank P r L lam C_svd eps_mach =
      (Finset.univ.filter (fun j : Fin (min (Fintype.card (Fin (P * r)))
          (Fintype.card (Fin ((L + 1) * P)))) ↦
        tau < (Matrix.toEuclideanLin O).singularValues j)).card := by
  open scoped Matrix.Norms.L2Operator in
  rw [effectiveRank_def]
  refine Matrix.numericalRank_eq_card_singularValues_gt _ ?_
  positivity

/-- Additive sum expansion of the finite-horizon observability Gramian:
`W_L = O_Lᵀ O_L = ∑_{t=0}^L (A_λ^t)ᵀ Rᵀ R A_λ^t`. -/
theorem obsGramian_eq_sum (P r L : ℕ) [NeZero P] [NeZero r] (lam : ℝ) :
    obsGramian P r L lam =
      ∑ t : Fin (L + 1),
        ((upwindMatrix (P * r) lam) ^ (t : ℕ))ᵀ * (parentAvgMatrix P r)ᵀ *
          parentAvgMatrix P r * ((upwindMatrix (P * r) lam) ^ (t : ℕ)) := by
  rw [obsGramian_def]
  ext a b
  rw [Matrix.mul_apply, Matrix.sum_apply]
  have hreindex :
      (∑ row : Fin ((L + 1) * P),
        (obsMatrix P r L lam)ᵀ a row * obsMatrix P r L lam row b) =
        ∑ p : Fin (L + 1) × Fin P,
          obsMatrix P r L lam (finProdFinEquiv p) a *
            obsMatrix P r L lam (finProdFinEquiv p) b :=
    (Fintype.sum_equiv finProdFinEquiv _ _ fun p ↦ rfl).symm
  rw [hreindex, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hblock :
      (∑ K : Fin P,
        obsMatrix P r L lam (finProdFinEquiv (t, K)) a *
          obsMatrix P r L lam (finProdFinEquiv (t, K)) b) =
        ((parentAvgMatrix P r * (upwindMatrix (P * r) lam) ^ (t : ℕ))ᵀ *
          (parentAvgMatrix P r * (upwindMatrix (P * r) lam) ^ (t : ℕ))) a b := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [obsMatrix_apply, obsMatrix_apply, Matrix.transpose_apply]
  rw [hblock, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- One-step recursion for the observability Gramian:
`W_{L+1} = W_L + (A_λ^{L+1})ᵀ Rᵀ R A_λ^{L+1}`. -/
theorem obsGramian_succ_eq (P r L : ℕ) [NeZero P] [NeZero r] (lam : ℝ) :
    obsGramian P r (L + 1) lam =
      obsGramian P r L lam +
        ((upwindMatrix (P * r) lam) ^ (L + 1))ᵀ * (parentAvgMatrix P r)ᵀ *
          parentAvgMatrix P r * ((upwindMatrix (P * r) lam) ^ (L + 1)) := by
  rw [obsGramian_eq_sum P r (L + 1) lam, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  rw [← obsGramian_eq_sum P r L lam]

/-- Loewner monotonicity of the observability Gramian: `W_{L+1} - W_L` is positive
semidefinite (`W_{L+1} ⪰ W_L`). -/
theorem obsGramian_posSemidef_sub (P r L : ℕ) [NeZero P] [NeZero r] (lam : ℝ) :
    (obsGramian P r (L + 1) lam - obsGramian P r L lam).PosSemidef := by
  rw [obsGramian_succ_eq, add_sub_cancel_left]
  let M : Matrix (Fin P) (Fin (P * r)) ℝ :=
    parentAvgMatrix P r * (upwindMatrix (P * r) lam) ^ (L + 1)
  have hM : Mᵀ * M =
      ((upwindMatrix (P * r) lam) ^ (L + 1))ᵀ * (parentAvgMatrix P r)ᵀ *
        parentAvgMatrix P r * ((upwindMatrix (P * r) lam) ^ (L + 1)) := by
    dsimp [M]
    rw [Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [← hM]
  have hHerm : (Mᵀ * M).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
  have hdot : star x ⬝ᵥ ((Mᵀ * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := by
    rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hdot]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

/-- Quadratic form monotonicity of the observability Gramian:
`x ⬝ᵥ (W_L *ᵥ x) ≤ x ⬝ᵥ (W_{L+1} *ᵥ x)`. -/
theorem obsGramian_quadratic_mono (P r L : ℕ) [NeZero P] [NeZero r] (lam : ℝ)
    (x : Fin (P * r) → ℝ) :
    x ⬝ᵥ (obsGramian P r L lam *ᵥ x) ≤ x ⬝ᵥ (obsGramian P r (L + 1) lam *ᵥ x) := by
  have hnonneg : 0 ≤ x ⬝ᵥ ((obsGramian P r (L + 1) lam - obsGramian P r L lam) *ᵥ x) := by
    have h := (obsGramian_posSemidef_sub P r L lam).dotProduct_mulVec_nonneg x
    simpa only [star_trivial] using h
  rw [Matrix.sub_mulVec, dotProduct_sub] at hnonneg
  linarith

private lemma norm_sq_obsMap_eq_quadratic (P r L : ℕ) [NeZero P] [NeZero r] (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin (P * r))) :
    ‖obsMap P r L lam x‖ ^ 2 = x.ofLp ⬝ᵥ (obsGramian P r L lam *ᵥ x.ofLp) := by
  rw [EuclideanSpace.norm_sq_eq]
  have hcoord : ∀ i : Fin ((L + 1) * P),
      ‖(obsMap P r L lam x).ofLp i‖ ^ 2 =
        (obsMatrix P r L lam *ᵥ x.ofLp) i * (obsMatrix P r L lam *ᵥ x.ofLp) i := fun i ↦ by
    rw [Real.norm_eq_abs, sq_abs, sq, obsMap_def]
    rfl
  simp_rw [hcoord]
  change (obsMatrix P r L lam *ᵥ x.ofLp) ⬝ᵥ (obsMatrix P r L lam *ᵥ x.ofLp) = _
  rw [obsGramian_def, ← Matrix.mulVec_mulVec]
  symm
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Observation map norms increase with horizon: `‖O_L x‖ ≤ ‖O_{L+1} x‖`. -/
theorem norm_obsMap_le_succ (P r L : ℕ) [NeZero P] [NeZero r] (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin (P * r))) :
    ‖obsMap P r L lam x‖ ≤ ‖obsMap P r (L + 1) lam x‖ := by
  have hsq : ‖obsMap P r L lam x‖ ^ 2 ≤ ‖obsMap P r (L + 1) lam x‖ ^ 2 := by
    rw [norm_sq_obsMap_eq_quadratic, norm_sq_obsMap_eq_quadratic]
    exact obsGramian_quadratic_mono P r L lam x.ofLp
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Every singular value of `obsMatrix` is nondecreasing in the horizon `L`:
`s_k(O_L) ≤ s_k(O_{L+1})`. -/
theorem obsMatrix_singularValues_mono (P r L : ℕ) [NeZero P] [NeZero r] (lam : ℝ) (k : ℕ) :
    (Matrix.toEuclideanLin (obsMatrix P r L lam)).singularValues k ≤
      (Matrix.toEuclideanLin (obsMatrix P r (L + 1) lam)).singularValues k := by
  have h := LinearMap.singularValues_le_mul_of_norm_apply_le
    (A := obsMap P r (L + 1) lam) (B := obsMap P r L lam) (c := 1)
    (fun x ↦ by simpa only [one_mul] using norm_obsMap_le_succ P r L lam x) k
  simpa only [obsMap_def, one_mul] using h

/-- For any fixed threshold `τ`, the numerical `τ`-rank of `obsMatrix` is nondecreasing in the
horizon `L`: `rank_τ(O_L) ≤ rank_τ(O_{L+1})`. -/
theorem numericalRank_obsMatrix_mono (P r L : ℕ) [NeZero P] [NeZero r] (lam τ : ℝ) :
    (obsMatrix P r L lam).numericalRank τ ≤ (obsMatrix P r (L + 1) lam).numericalRank τ := by
  by_cases hτ : τ < 0
  · rw [Matrix.numericalRank_of_neg _ hτ, Matrix.numericalRank_of_neg _ hτ]
  · push Not at hτ
    rw [Matrix.numericalRank_le_iff _ hτ]
    exact (obsMatrix_singularValues_mono P r L lam _).trans
      ((Matrix.numericalRank_le_iff _ hτ _).mp le_rfl)

end EffectiveRankAndGramian

end Papers.arxiv_2608_08633
