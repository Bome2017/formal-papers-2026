module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victory C. Obieke, Ameh Emmanuel Sunday,
   "An Energy Stable Approach for Learning Derivative Operators from Noisy Data for Maxwells
   Equations", arXiv:2601.01902 (v7), https://arxiv.org/abs/2601.01902. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01902.ADMM

/-!
# Finite-Difference Moment-Constraint Recovery

Formalization of the finite-difference moment-constraint recovery test in Section 4.1
(`subsec:fd-recovery`, `main_inline_references.tex:412-413`, `548-573`) of Victory C. Obieke
and Ameh Emmanuel Sunday, *An Energy-Stable Approach for Learning Derivative Operators from Noisy
Data for Maxwell's Equations* (`arXiv:2601.01902v7`, `main_inline_references.tex`).
Intended-domain solver and recovery witnesses are formalized in
`Papers.arxiv_2601_01902.FDRecoveryWitness`.

## Main declarations

* **Finite-difference moment-constraint recovery (`subsec:fd-recovery`, `R = 1`)**:
  `Papers.arxiv_2601_01902.fdMomentMatrix`, `Papers.arxiv_2601_01902.fdMomentRhs`,
  `Papers.arxiv_2601_01902.fdMomentMatrix_mul_transpose`,
  `Papers.arxiv_2601_01902.det_fdMomentMatrix_mul_transpose`,
  `Papers.arxiv_2601_01902.isUnit_det_fdMomentMatrix_mul_transpose`,
  `Papers.arxiv_2601_01902.rank_fdMomentMatrix`,
  `Papers.arxiv_2601_01902.fdMomentMatrix_mulVec_eq_iff`,
  `Papers.arxiv_2601_01902.fdMomentMatrix_mulVec_centeredDiffStencil`,
  `Papers.arxiv_2601_01902.eq_centeredDiffStencil_of_fdMomentMatrix_mulVec`,
  `Papers.arxiv_2601_01902.fdMomentMatrix_mulVec_eq_iff_eq_centeredDiffStencil`,
  `Papers.arxiv_2601_01902.existsUnique_fdMomentMatrix_mulVec`,
  `Papers.arxiv_2601_01902.isUnit_det_admmKKTMatrix_fdMoment`,
  `Papers.arxiv_2601_01902.admmKKTPrimal_fdMoment_eq_centeredDiffStencil`,
  `Papers.arxiv_2601_01902.admmKKT_fdMoment_recovery_at_lam_zero`,
  `Papers.arxiv_2601_01902.centeredDiffStencil_mem_boxSet_iff`,
  `Papers.arxiv_2601_01902.fdMoment_qp_recovery`, and
  `Papers.arxiv_2601_01902.fdMoment_admm_recovery_lam_zero`.

## Source correspondence

* Section 4.1 (`subsec:fd-recovery`, `main_inline_references.tex:412-413`, `548-573`):
  * Moment constraints and exact recovery of `centeredDiffStencil dx` for `R = 1`:
    `fdMomentMatrix`, `fdMomentRhs`, `isUnit_det_fdMomentMatrix_mul_transpose`,
    `fdMomentMatrix_mulVec_eq_iff`, `eq_centeredDiffStencil_of_fdMomentMatrix_mulVec`,
    `admmKKT_fdMoment_recovery_at_lam_zero`, `fdMoment_qp_recovery`, and
    `fdMoment_admm_recovery_lam_zero`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_01902

open Set
open scoped BigOperators Matrix

/-! ### Private Euclidean and Index Helpers -/

section PrivateHelpers

private lemma stencilIdx_one_cases (ℓ : StencilIdx 1) :
    ℓ = stencilNegNat 1 le_rfl ∨ ℓ = stencilZero ∨ ℓ = stencilOfNat 1 le_rfl := by
  have h1 := stencilIdx_lower_le ℓ; have h2 := stencilIdx_le_upper ℓ
  have hcases : ℓ.1 = -1 ∨ ℓ.1 = 0 ∨ ℓ.1 = 1 := by omega
  rcases hcases with hm | h0 | hp
  · exact Or.inl (Subtype.ext (hm.trans (coe_stencilNegNat 1 le_rfl).symm))
  · exact Or.inr (Or.inl (Subtype.ext (h0.trans (coe_stencilZero 1).symm)))
  · exact Or.inr (Or.inr (Subtype.ext (hp.trans (coe_stencilOfNat 1 le_rfl).symm)))

private lemma fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  rcases k with ⟨k, hk⟩
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma sum_stencilIdx_one (f : StencilIdx 1 → ℝ) :
    (∑ ℓ : StencilIdx 1, f ℓ) =
      f (stencilNegNat 1 le_rfl) + f stencilZero + f (stencilOfNat 1 le_rfl) := by
  have h0 : stencilEquivFin 1 0 = stencilNegNat 1 le_rfl := by ext; simp
  have h1 : stencilEquivFin 1 1 = stencilZero := by ext; simp
  have h2 : stencilEquivFin 1 2 = stencilOfNat 1 le_rfl := by ext; simp
  rw [← Equiv.sum_comp (stencilEquivFin 1), Fin.sum_univ_three, h0, h1, h2]

private lemma stencilNegNat_one_cast_real :
    ((stencilNegNat 1 le_rfl : StencilIdx 1).1 : ℝ) = -1 := by
  rw [coe_stencilNegNat]; push_cast; norm_num

private lemma stencilZero_one_cast_real :
    ((stencilZero : StencilIdx 1).1 : ℝ) = 0 := by
  rw [coe_stencilZero]; push_cast; norm_num

private lemma stencilOfNat_one_cast_real :
    ((stencilOfNat 1 le_rfl : StencilIdx 1).1 : ℝ) = 1 := by
  rw [coe_stencilOfNat]; push_cast; norm_num

end PrivateHelpers

/-! ### Finite-Difference Moment Constraints and Recovery (`Section 4.1`, `subsec:fd-recovery`) -/

section FDRecovery

/-- Finite-difference moment-constraint matrix `G ∈ ℝ^{3 × 3}` for `R = 1`
(`Section 3.2`, `main_inline_references.tex:412-413`; `Section 4.1`, `subsec:fd-recovery`):
row `0` encodes zero-sum consistency `∑ w_ℓ`, row `1` encodes second-order central symmetry
`∑ ℓ^2 * w_ℓ`, and row `2` encodes first-moment derivative consistency `∑ ℓ * w_ℓ`. Together
with `fdMomentRhs dx = ![0, 0, 1 / dx]`, this enforces the three Taylor moment conditions uniquely
determining `centeredDiffStencil dx` while keeping `G * Gᵀ` unconditionally invertible. -/
def fdMomentMatrix : Matrix (Fin 3) (StencilIdx 1) ℝ :=
  Matrix.of fun k ℓ ↦
    if k = 0 then 1
    else if k = 1 then (ℓ.1 : ℝ) ^ 2
    else (ℓ.1 : ℝ)

/-- Definitional formula for `fdMomentMatrix`. -/
theorem fdMomentMatrix_def :
    fdMomentMatrix = Matrix.of fun (k : Fin 3) (ℓ : StencilIdx 1) ↦
      if k = 0 then (1 : ℝ)
      else if k = 1 then (ℓ.1 : ℝ) ^ 2
      else (ℓ.1 : ℝ) := by rfl

/-- Entrywise evaluation of `fdMomentMatrix`. -/
@[simp, grind =] theorem fdMomentMatrix_apply (k : Fin 3) (ℓ : StencilIdx 1) :
    fdMomentMatrix k ℓ =
      if k = 0 then (1 : ℝ)
      else if k = 1 then (ℓ.1 : ℝ) ^ 2
      else (ℓ.1 : ℝ) := by rfl

private lemma fdMomentMatrix_row0 (ℓ : StencilIdx 1) : fdMomentMatrix 0 ℓ = 1 := by
  simp [fdMomentMatrix_apply]

private lemma fdMomentMatrix_row1 (ℓ : StencilIdx 1) :
    fdMomentMatrix 1 ℓ = (ℓ.1 : ℝ) ^ 2 := by
  simp [fdMomentMatrix_apply]

private lemma fdMomentMatrix_row2 (ℓ : StencilIdx 1) : fdMomentMatrix 2 ℓ = (ℓ.1 : ℝ) := by
  simp [fdMomentMatrix_apply]

/-- Right-hand side vector `![0, 0, 1 / dx]` for the `R = 1` finite-difference moment equations
(`Section 4.1`, `subsec:fd-recovery`). -/
noncomputable def fdMomentRhs (dx : ℝ) : Fin 3 → ℝ := ![0, 0, 1 / dx]

/-- Definitional formula for `fdMomentRhs`. -/
theorem fdMomentRhs_def (dx : ℝ) : fdMomentRhs dx = ![0, 0, 1 / dx] := by rfl

/-- Zeroth entry of `fdMomentRhs dx` is `0`. -/
@[simp, grind =] theorem fdMomentRhs_zero (dx : ℝ) : fdMomentRhs dx 0 = 0 := by rfl

/-- First entry of `fdMomentRhs dx` is `0`. -/
@[simp, grind =] theorem fdMomentRhs_one (dx : ℝ) : fdMomentRhs dx 1 = 0 := by rfl

/-- Second entry of `fdMomentRhs dx` is `1 / dx`. -/
theorem fdMomentRhs_two (dx : ℝ) : fdMomentRhs dx 2 = 1 / dx := by rfl

/-- Zeroth row of `fdMomentMatrix *ᵥ w` computes the zero-sum moment `∑ ℓ, w ℓ`. -/
@[simp, grind =] theorem fdMomentMatrix_mulVec_zero (w : StencilIdx 1 → ℝ) :
    (fdMomentMatrix *ᵥ w) 0 = ∑ ℓ : StencilIdx 1, w ℓ := by
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [fdMomentMatrix_row0, one_mul]

/-- First row of `fdMomentMatrix *ᵥ w` computes the second-order moment `∑ ℓ, (ℓ.1 : ℝ)^2 * w ℓ`.
-/
@[simp, grind =] theorem fdMomentMatrix_mulVec_one (w : StencilIdx 1 → ℝ) :
    (fdMomentMatrix *ᵥ w) 1 = ∑ ℓ : StencilIdx 1, (ℓ.1 : ℝ) ^ 2 * w ℓ := by
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [fdMomentMatrix_row1]

/-- Second row of `fdMomentMatrix *ᵥ w` computes the first-moment derivative sum
`∑ ℓ, (ℓ.1 : ℝ) * w ℓ`. -/
@[simp, grind =] theorem fdMomentMatrix_mulVec_two (w : StencilIdx 1 → ℝ) :
    (fdMomentMatrix *ᵥ w) 2 = ∑ ℓ : StencilIdx 1, (ℓ.1 : ℝ) * w ℓ := by
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [fdMomentMatrix_row2]

private lemma fdMomentMatrix_mulVec_zero_expand (w : StencilIdx 1 → ℝ) :
    (fdMomentMatrix *ᵥ w) 0 =
      w (stencilNegNat 1 le_rfl) + w stencilZero + w (stencilOfNat 1 le_rfl) := by
  rw [fdMomentMatrix_mulVec_zero, sum_stencilIdx_one]

private lemma fdMomentMatrix_mulVec_one_expand (w : StencilIdx 1 → ℝ) :
    (fdMomentMatrix *ᵥ w) 1 =
      w (stencilNegNat 1 le_rfl) + w (stencilOfNat 1 le_rfl) := by
  rw [fdMomentMatrix_mulVec_one, sum_stencilIdx_one, stencilNegNat_one_cast_real,
    stencilZero_one_cast_real, stencilOfNat_one_cast_real]
  ring

private lemma fdMomentMatrix_mulVec_two_expand (w : StencilIdx 1 → ℝ) :
    (fdMomentMatrix *ᵥ w) 2 =
      w (stencilOfNat 1 le_rfl) - w (stencilNegNat 1 le_rfl) := by
  rw [fdMomentMatrix_mulVec_two, sum_stencilIdx_one, stencilNegNat_one_cast_real,
    stencilZero_one_cast_real, stencilOfNat_one_cast_real]
  ring

/-- Gram matrix identity `fdMomentMatrix * fdMomentMatrixᵀ = !![3, 2, 0; 2, 2, 0; 0, 0, 2]`. -/
theorem fdMomentMatrix_mul_transpose :
    fdMomentMatrix * fdMomentMatrixᵀ = !![(3 : ℝ), 2, 0; 2, 2, 0; 0, 0, 2] := by
  ext i j
  rw [Matrix.mul_apply, sum_stencilIdx_one]
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    simp only [Matrix.transpose_apply, fdMomentMatrix_row0, fdMomentMatrix_row1,
      fdMomentMatrix_row2, stencilNegNat_one_cast_real, stencilZero_one_cast_real,
      stencilOfNat_one_cast_real]
  · change (1 : ℝ) * 1 + 1 * 1 + 1 * 1 = 3; norm_num
  · change (1 : ℝ) * (-1) ^ 2 + 1 * 0 ^ 2 + 1 * 1 ^ 2 = 2; norm_num
  · change (1 : ℝ) * (-1) + 1 * 0 + 1 * 1 = 0; norm_num
  · change ((-1 : ℝ) ^ 2) * 1 + (0 : ℝ) ^ 2 * 1 + (1 : ℝ) ^ 2 * 1 = 2; norm_num
  · change ((-1 : ℝ) ^ 2) * (-1) ^ 2 + (0 : ℝ) ^ 2 * 0 ^ 2 + (1 : ℝ) ^ 2 * 1 ^ 2 = 2; norm_num
  · change ((-1 : ℝ) ^ 2) * (-1) + (0 : ℝ) ^ 2 * 0 + (1 : ℝ) ^ 2 * 1 = 0; norm_num
  · change (-1 : ℝ) * 1 + (0 : ℝ) * 1 + (1 : ℝ) * 1 = 0; norm_num
  · change (-1 : ℝ) * (-1) ^ 2 + (0 : ℝ) * 0 ^ 2 + (1 : ℝ) * 1 ^ 2 = 0; norm_num
  · change (-1 : ℝ) * (-1) + (0 : ℝ) * 0 + (1 : ℝ) * 1 = 2; norm_num

/-- Explicit determinant `(fdMomentMatrix * fdMomentMatrixᵀ).det = 4`. -/
theorem det_fdMomentMatrix_mul_transpose :
    (fdMomentMatrix * fdMomentMatrixᵀ).det = 4 := by
  rw [fdMomentMatrix_mul_transpose, Matrix.det_fin_three]
  change (3 : ℝ) * 2 * 2 - 3 * 0 * 0 - 2 * 2 * 2 + 2 * 0 * 0 + 0 * 2 * 0 - 0 * 2 * 0 = 4
  norm_num

/-- Invertibility of the finite-difference moment Gram matrix `(G * Gᵀ).det`. -/
theorem isUnit_det_fdMomentMatrix_mul_transpose :
    IsUnit (fdMomentMatrix * fdMomentMatrixᵀ).det := by
  rw [det_fdMomentMatrix_mul_transpose]
  exact (by norm_num : (4 : ℝ) ≠ 0).isUnit

/-- Full row rank of `fdMomentMatrix`: `fdMomentMatrix.rank = 3`. -/
@[simp, grind =] theorem rank_fdMomentMatrix : fdMomentMatrix.rank = 3 := by
  rw [← Matrix.rank_self_mul_transpose,
    Matrix.rank_of_det_ne_zero (isUnit_iff_ne_zero.mp isUnit_det_fdMomentMatrix_mul_transpose),
    Fintype.card_fin]

/-- Equivalence between `fdMomentMatrix *ᵥ w = fdMomentRhs dx` and skew-symmetry `IsSkewStencil w`
together with the first-moment consistency condition `w 1 - w (-1) = 1 / dx`. -/
theorem fdMomentMatrix_mulVec_eq_iff (dx : ℝ) (w : StencilIdx 1 → ℝ) :
    fdMomentMatrix *ᵥ w = fdMomentRhs dx ↔
      IsSkewStencil w ∧ w (stencilOfNat 1 le_rfl) - w (stencilNegNat 1 le_rfl) = 1 / dx := by
  have hvec : fdMomentMatrix *ᵥ w = fdMomentRhs dx ↔
      (fdMomentMatrix *ᵥ w) 0 = 0 ∧ (fdMomentMatrix *ᵥ w) 1 = 0 ∧
        (fdMomentMatrix *ᵥ w) 2 = 1 / dx := by
    constructor
    · intro h
      exact ⟨by rw [h, fdMomentRhs_zero], by rw [h, fdMomentRhs_one], by rw [h, fdMomentRhs_two]⟩
    · rintro ⟨h0, h1, h2⟩; ext k
      rcases fin3_cases k with rfl | rfl | rfl
      · rw [fdMomentRhs_zero]; exact h0
      · rw [fdMomentRhs_one]; exact h1
      · rw [fdMomentRhs_two]; exact h2
  rw [hvec, fdMomentMatrix_mulVec_zero_expand, fdMomentMatrix_mulVec_one_expand,
    fdMomentMatrix_mulVec_two_expand, isSkewStencil_def]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨⟨by linarith, fun k hk1 hkR ↦ ?_⟩, h2⟩
    have hk_eq : k = 1 := by omega
    subst hk_eq
    linarith
  · rintro ⟨⟨hw0, hwk⟩, h2⟩
    have hneg := hwk 1 le_rfl le_rfl
    exact ⟨by linarith, by linarith, h2⟩

/-- `centeredDiffStencil dx` satisfies `fdMomentMatrix *ᵥ w = fdMomentRhs dx`
(`Section 4.1`, `subsec:fd-recovery`). -/
theorem fdMomentMatrix_mulVec_centeredDiffStencil (dx : ℝ) :
    fdMomentMatrix *ᵥ centeredDiffStencil dx = fdMomentRhs dx := by
  rw [fdMomentMatrix_mulVec_eq_iff]
  refine ⟨isSkewStencil_centeredDiffStencil dx, ?_⟩
  simp only [centeredDiffStencil_apply, stencilOfNat_one_cast_real, stencilNegNat_one_cast_real]
  ring

/-- Any stencil satisfying `fdMomentMatrix *ᵥ w = fdMomentRhs dx` coincides identically with
`centeredDiffStencil dx` (`Section 4.1`, `subsec:fd-recovery`). -/
theorem eq_centeredDiffStencil_of_fdMomentMatrix_mulVec (dx : ℝ) {w : StencilIdx 1 → ℝ}
    (hw : fdMomentMatrix *ᵥ w = fdMomentRhs dx) : w = centeredDiffStencil dx := by
  obtain ⟨hskew, hfirst⟩ := (fdMomentMatrix_mulVec_eq_iff dx w).mp hw
  have h0 : w stencilZero = 0 := hskew.zero_apply
  have hsym : w (stencilNegNat 1 le_rfl) = -w (stencilOfNat 1 le_rfl) := by
    have h := hskew.neg_apply (stencilOfNat 1 le_rfl)
    rwa [stencilNeg_stencilOfNat] at h
  have hp : w (stencilOfNat 1 le_rfl) = 1 / (2 * dx) := by
    have h2 : 2 * w (stencilOfNat 1 le_rfl) = 1 / dx := by linarith
    calc w (stencilOfNat 1 le_rfl) = (2 * w (stencilOfNat 1 le_rfl)) / 2 := by ring
      _ = (1 / dx) / 2 := by rw [h2]
      _ = 1 / (2 * dx) := by rw [div_div, mul_comm]
  have hm : w (stencilNegNat 1 le_rfl) = -(1 / (2 * dx)) := by rw [hsym, hp]
  ext ℓ
  rcases stencilIdx_one_cases ℓ with rfl | rfl | rfl
  · rw [hm, centeredDiffStencil_apply, stencilNegNat_one_cast_real]; ring
  · rw [h0, centeredDiffStencil_apply, stencilZero_one_cast_real]; ring
  · rw [hp, centeredDiffStencil_apply, stencilOfNat_one_cast_real]

/-- Characterization of `fdMomentMatrix *ᵥ w = fdMomentRhs dx` as equality with
`centeredDiffStencil dx`. -/
theorem fdMomentMatrix_mulVec_eq_iff_eq_centeredDiffStencil (dx : ℝ) (w : StencilIdx 1 → ℝ) :
    fdMomentMatrix *ᵥ w = fdMomentRhs dx ↔ w = centeredDiffStencil dx :=
  ⟨eq_centeredDiffStencil_of_fdMomentMatrix_mulVec dx,
    fun h ↦ h ▸ fdMomentMatrix_mulVec_centeredDiffStencil dx⟩

/-- Existence and uniqueness of the solution to `fdMomentMatrix *ᵥ w = fdMomentRhs dx`. -/
theorem existsUnique_fdMomentMatrix_mulVec (dx : ℝ) :
    ∃! w : StencilIdx 1 → ℝ, fdMomentMatrix *ᵥ w = fdMomentRhs dx :=
  ⟨centeredDiffStencil dx, fdMomentMatrix_mulVec_centeredDiffStencil dx,
    fun _ hw ↦ eq_centeredDiffStencil_of_fdMomentMatrix_mulVec dx hw⟩

/-- Invertibility of the moment-constrained ADMM KKT matrix (`\eqref{eq:kkt}`) whenever
`0 < lam + rho`. -/
theorem isUnit_det_admmKKTMatrix_fdMoment {m : Type*} [Fintype m]
    (A : Matrix m (StencilIdx 1) ℝ) {lam rho : ℝ} (hpos : 0 < lam + rho) :
    IsUnit (admmKKTMatrix A fdMomentMatrix lam rho).det :=
  isUnit_det_admmKKTMatrix A isUnit_det_fdMomentMatrix_mul_transpose hpos

/-- Unconditional moment-constrained ADMM primal recovery (`Section 4.1`, `subsec:fd-recovery`):
for any design matrix `A`, target `b`, `0 < lam + rho`, and iterates `(z, u)`, the KKT primal
solution `admmKKTPrimal A b fdMomentMatrix (fdMomentRhs dx) lam rho z u` equals
`centeredDiffStencil dx`. -/
theorem admmKKTPrimal_fdMoment_eq_centeredDiffStencil {m : Type*} [Fintype m]
    (A : Matrix m (StencilIdx 1) ℝ) (b : m → ℝ) (dx : ℝ) {lam rho : ℝ}
    (hpos : 0 < lam + rho) (z u : StencilIdx 1 → ℝ) :
    admmKKTPrimal A b fdMomentMatrix (fdMomentRhs dx) lam rho z u = centeredDiffStencil dx :=
  eq_centeredDiffStencil_of_fdMomentMatrix_mulVec dx
    (admmKKTPrimal_mem_affine A b isUnit_det_fdMomentMatrix_mul_transpose (fdMomentRhs dx) hpos z u)

/-- Exact moment-constrained ADMM KKT recovery at `lam = 0` when training data comes from
`centeredDiffStencil dx` (`b = A *ᵥ centeredDiffStencil dx`) at `(z, u) = (w_FD, 0)`
(`Section 4.1`, `subsec:fd-recovery`): the KKT system `\eqref{eq:kkt}` recovers `w_FD` with
vanishing dual multiplier `μ = 0`. -/
theorem admmKKT_fdMoment_recovery_at_lam_zero {m : Type*} [Fintype m]
    (A : Matrix m (StencilIdx 1) ℝ) (dx : ℝ) {rho : ℝ} (hrho : 0 < rho) :
    let wFD := centeredDiffStencil dx
    admmKKTPrimal A (A *ᵥ wFD) fdMomentMatrix (fdMomentRhs dx) 0 rho wFD 0 = wFD ∧
      admmKKTDual A (A *ᵥ wFD) fdMomentMatrix (fdMomentRhs dx) 0 rho wFD 0 = 0 := by
  intro wFD
  have hpos : (0 : ℝ) < 0 + rho := by linarith
  have hw : admmKKTPrimal A (A *ᵥ wFD) fdMomentMatrix (fdMomentRhs dx) 0 rho wFD 0 = wFD :=
    admmKKTPrimal_fdMoment_eq_centeredDiffStencil A (A *ᵥ wFD) dx hpos wFD 0
  refine ⟨hw, ?_⟩
  have hstat := admmKKTPrimal_kkt_stationarity A (A *ᵥ wFD)
    isUnit_det_fdMomentMatrix_mul_transpose (fdMomentRhs dx) hpos wFD 0
  rw [hw] at hstat
  have hgrad0 : lsGrad A (A *ᵥ wFD) 0 wFD = 0 := by
    rw [lsGrad_def, sub_self, Matrix.mulVec_zero, zero_smul, add_zero]
  have hpen0 : rho • (wFD - wFD + 0) = 0 := by simp
  rw [hgrad0, hpen0, zero_add, zero_add] at hstat
  have hGG : (fdMomentMatrix * fdMomentMatrixᵀ) *ᵥ
      admmKKTDual A (A *ᵥ wFD) fdMomentMatrix (fdMomentRhs dx) 0 rho wFD 0 = 0 := by
    rw [← Matrix.mulVec_mulVec, hstat, Matrix.mulVec_zero]
  have hinv := congrArg ((fdMomentMatrix * fdMomentMatrixᵀ)⁻¹ *ᵥ ·) hGG
  rwa [Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ isUnit_det_fdMomentMatrix_mul_transpose,
    Matrix.one_mulVec, Matrix.mulVec_zero] at hinv

/-- Exact box-feasibility characterization for `centeredDiffStencil dx`:
`centeredDiffStencil dx ∈ boxSet 1 M ↔ 1 / (2 * |dx|) ≤ M`. -/
theorem centeredDiffStencil_mem_boxSet_iff (dx M : ℝ) :
    centeredDiffStencil dx ∈ boxSet 1 M ↔ 1 / (2 * |dx|) ≤ M := by
  rw [mem_boxSet_iff_abs_le]
  have habs_pos : |centeredDiffStencil dx (stencilOfNat 1 le_rfl)| = 1 / (2 * |dx|) := by
    rw [centeredDiffStencil_apply, stencilOfNat_one_cast_real, abs_div, abs_one, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have habs_neg : |centeredDiffStencil dx (stencilNegNat 1 le_rfl)| = 1 / (2 * |dx|) := by
    rw [centeredDiffStencil_apply, stencilNegNat_one_cast_real, abs_div, abs_neg, abs_one, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have habs_zero : |centeredDiffStencil dx stencilZero| = 0 := by
    rw [centeredDiffStencil_apply, stencilZero_one_cast_real, zero_div, abs_zero]
  constructor
  · intro h; exact habs_pos ▸ h (stencilOfNat 1 le_rfl)
  · intro hM ℓ
    rcases stencilIdx_one_cases ℓ with rfl | rfl | rfl
    · exact habs_neg.symm ▸ hM
    · exact habs_zero.symm ▸ (by positivity : (0 : ℝ) ≤ 1 / (2 * |dx|)).trans hM
    · exact habs_pos.symm ▸ hM

/-- Moment-constrained QP recovery (`Section 4.1`, `subsec:fd-recovery`): whenever
`1 / (2 * |dx|) ≤ M`, `centeredDiffStencil dx` is the unique minimizer of `lsObj A b lam` on
`{w | fdMomentMatrix *ᵥ w = fdMomentRhs dx} ∩ boxSet 1 M` for every `lam : ℝ` and is fixed by
box projection `projBox M`. -/
theorem fdMoment_qp_recovery {m : Type*} [Fintype m]
    (A : Matrix m (StencilIdx 1) ℝ) (b : m → ℝ) (dx lam M : ℝ)
    (hM : 1 / (2 * |dx|) ≤ M) :
    let S : Set (StencilIdx 1 → ℝ) :=
      {w | fdMomentMatrix *ᵥ w = fdMomentRhs dx} ∩ boxSet 1 M
    let wFD := centeredDiffStencil dx
    wFD ∈ S ∧
      (∃! wStar ∈ S, ∀ w ∈ S, lsObj A b lam wStar ≤ lsObj A b lam w) ∧
      (∀ w ∈ S, lsObj A b lam wFD ≤ lsObj A b lam w) ∧
      projBox M wFD = wFD := by
  intro S wFD
  have hmem : wFD ∈ S :=
    ⟨fdMomentMatrix_mulVec_centeredDiffStencil dx,
      (centeredDiffStencil_mem_boxSet_iff dx M).mpr hM⟩
  have huniq : ∀ w ∈ S, w = wFD := fun w hw ↦
    eq_centeredDiffStencil_of_fdMomentMatrix_mulVec dx hw.1
  have hmin : ∀ w ∈ S, lsObj A b lam wFD ≤ lsObj A b lam w := fun w hw ↦ by
    rw [huniq w hw]
  refine ⟨hmem, ⟨wFD, ⟨hmem, hmin⟩, fun w hw ↦ huniq w hw.1⟩, hmin,
    projBox_eq_self_of_mem_boxSet hmem.2⟩

/-- Exact finite-difference recovery from noiseless data `b = A *ᵥ centeredDiffStencil dx` under
moment-constrained ADMM (`lam = 0`, `0 < rho`, `1 / (2 * |dx|) ≤ M`; `Section 4.1`,
`subsec:fd-recovery`): starting at `(z, u) = (w_FD, 0)`, the KKT primal/dual update, box
projection, and dual update return `(w_FD, w_FD, 0)` with `μ' = 0`, zero objective value, and
unique QP optimality on `{w | fdMomentMatrix *ᵥ w = fdMomentRhs dx} ∩ boxSet 1 M`. -/
theorem fdMoment_admm_recovery_lam_zero {m : Type*} [Fintype m]
    (A : Matrix m (StencilIdx 1) ℝ) (dx : ℝ) {rho M : ℝ} (hrho : 0 < rho)
    (hM : 1 / (2 * |dx|) ≤ M) :
    let wFD := centeredDiffStencil dx
    let b := A *ᵥ wFD
    let S : Set (StencilIdx 1 → ℝ) :=
      {w | fdMomentMatrix *ᵥ w = fdMomentRhs dx} ∩ boxSet 1 M
    let w' := admmKKTPrimal A b fdMomentMatrix (fdMomentRhs dx) 0 rho wFD 0
    let μ' := admmKKTDual A b fdMomentMatrix (fdMomentRhs dx) 0 rho wFD 0
    let z' := projBox M (w' + 0)
    let u' := (0 : StencilIdx 1 → ℝ) + (w' - z')
    w' = wFD ∧ μ' = 0 ∧ z' = wFD ∧ u' = 0 ∧
      lsObj A b 0 wFD = 0 ∧
      (∃! wStar ∈ S, ∀ w ∈ S, lsObj A b 0 wStar ≤ lsObj A b 0 w) := by
  intro wFD b S w' μ' z' u'
  obtain ⟨hw', hμ'⟩ := admmKKT_fdMoment_recovery_at_lam_zero A dx hrho
  obtain ⟨_, huniq, _, hbox⟩ := fdMoment_qp_recovery A b dx 0 M hM
  have hw'' : w' = wFD := hw'
  have hz' : z' = wFD := by dsimp only [z']; rw [hw'', add_zero, hbox]
  have hu' : u' = 0 := by dsimp only [u']; rw [hw'', hz', sub_self, zero_add]
  have hls : lsObj A b 0 wFD = 0 := by
    rw [lsObj_apply, sub_self, dotProduct_zero, mul_zero, zero_div, zero_mul, add_zero]
  exact ⟨hw', hμ', hz', hu', hls, huniq⟩

end FDRecovery

end Papers.arxiv_2601_01902
