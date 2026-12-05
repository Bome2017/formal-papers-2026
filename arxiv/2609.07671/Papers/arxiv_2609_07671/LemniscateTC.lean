module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Grimmer, Sunghyeon Jo, Chanwoo
   Park, "On Minimax Optimality and Uniqueness of Fixed-Step First-Order Methods for Smooth
   Convex Optimization", arXiv:2609.07671, https://arxiv.org/abs/2609.07671. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07671.MMatrixFactor
public import Papers.arxiv_2609_07671.MMatrixInverseBound
public import Papers.arxiv_2609_07671.StrongDuality

import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Positivity
import Papers.arxiv_2609_07671.DualPeps
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Triangular (`TC`) Reformulation and Step-Size Elimination for Distance-to-Gradient Guarantees

Triangular factor reformulation (`eq:lemni-TC-problem`) of the compact distance-to-gradient dual
Performance Estimation Program and elimination of the step-size matrix `W` via Schur complement
and triangular positive-semidefinite completion (`lem:lemni-eliminate-W`,
`eq:lemni-diagonal-conditions`) for Lemniscate acceleration (`arXiv:2609.07671`) under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2609_07671.IsLemniAdmissibleFactors`,
  `Papers.arxiv_2609_07671.IsLemniTCFeasible`,
  `Papers.arxiv_2609_07671.IsLemniDualPEPFeasible.exists_lemniTCFeasible`,
  `Papers.arxiv_2609_07671.IsLemniTCFeasible.isLemniDualPEPFeasible`,
  `Papers.arxiv_2609_07671.lemni_tc_reformulation`: Lemma 5.3 (`lem:lemni-TC`,
  `eq:lemni-TC-problem`).
* `Papers.arxiv_2609_07671.lemni_eliminate_W`,
  `Papers.arxiv_2609_07671.lemni_eliminate_W_unique`: Lemma 5.4 (`lem:lemni-eliminate-W`,
  `eq:lemni-diagonal-conditions`).

## Source correspondence

Formalizes Subsections 5.2 from `contents/lemniscate.tex`
(`arXiv:2609.07671`):
* `\label{lem:lemni-TC}`, `\label{eq:lemni-TC-problem}`: `IsLemniAdmissibleFactors`,
  `IsLemniTCFeasible`, `IsLemniDualPEPFeasible.exists_lemniTCFeasible`,
  `IsLemniTCFeasible.isLemniDualPEPFeasible`, `lemni_tc_reformulation`.
* `\label{lem:lemni-eliminate-W}`, `\label{eq:lemni-diagonal-conditions}`: `lemni_eliminate_W`,
  `lemni_eliminate_W_unique`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_07671

open Matrix Set

/-! ### 1. Triangular (`TC`) reformulation of the distance-to-gradient PEP -/

section TCReformulation

/-- Admissibility of triangular multiplier factors `(T, C)` in the distance-to-gradient `TC`
reformulation: `T` is upper triangular with nonnegative diagonal and nonpositive strict-upper
entries, `C` is unit lower triangular with nonpositive strict-lower entries, and `T * C` has
nonpositive off-diagonal entries and nonnegative row and column sums. -/
def IsLemniAdmissibleFactors {N : ℕ} (T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : Prop :=
  T.IsUpperTriangular ∧ (∀ i, 0 ≤ T i i) ∧ (∀ i j, i < j → T i j ≤ 0) ∧
  C.IsUnitLowerTriangular ∧ (∀ i j, j < i → C i j ≤ 0) ∧ HasNonposOffDiag (T * C) ∧
  (∀ i, 0 ≤ ((T * C).mulVec (onesVec (Fin (N + 1)))) i) ∧
  (∀ j, 0 ≤ ((Cᵀ * Tᵀ).mulVec (onesVec (Fin (N + 1)))) j)

theorem isLemniAdmissibleFactors_def {N : ℕ} (T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    IsLemniAdmissibleFactors T C ↔
      T.IsUpperTriangular ∧ (∀ i, 0 ≤ T i i) ∧ (∀ i j, i < j → T i j ≤ 0) ∧
      C.IsUnitLowerTriangular ∧ (∀ i j, j < i → C i j ≤ 0) ∧ HasNonposOffDiag (T * C) ∧
      (∀ i, 0 ≤ ((T * C).mulVec (onesVec (Fin (N + 1)))) i) ∧
      (∀ j, 0 ≤ ((Cᵀ * Tᵀ).mulVec (onesVec (Fin (N + 1)))) j) := by rfl

/-- Joint feasibility of `(W, T, C, r)` in the distance-to-gradient `TC` reformulation. -/
def IsLemniTCFeasible {N : ℕ} (W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (r : ℝ) : Prop :=
  W.IsUnitLowerTriangular ∧ IsLemniAdmissibleFactors T C ∧
  (scalarTopLeftBlock (Real.sqrt r / 2)
    (-(1 / 2 : ℝ) • ((Cᵀ * Tᵀ).mulVec (onesVec (Fin (N + 1)))))
    (symMatrix (Wᵀ * (T * C)) - (1 / (2 * Real.sqrt r)) •
      vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N)))).PosSemidef ∧
  0 < r

theorem isLemniTCFeasible_def {N : ℕ}
    (W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (r : ℝ) :
    IsLemniTCFeasible W T C r ↔
      W.IsUnitLowerTriangular ∧ IsLemniAdmissibleFactors T C ∧
      (scalarTopLeftBlock (Real.sqrt r / 2)
        (-(1 / 2 : ℝ) • ((Cᵀ * Tᵀ).mulVec (onesVec (Fin (N + 1)))))
        (symMatrix (Wᵀ * (T * C)) - (1 / (2 * Real.sqrt r)) •
          vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N)))).PosSemidef ∧
      0 < r := by rfl

/-- For admissible `(T, C)`, the product `T * C` has nonnegative row and column sums. -/
theorem IsLemniAdmissibleFactors.isRowColSumNonneg {N : ℕ}
    {T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (h : IsLemniAdmissibleFactors T C) :
    IsRowColSumNonneg (T * C) := by
  rw [isRowColSumNonneg_iff]
  refine ⟨fun i ↦ by simpa only [mulVec_onesVec] using h.2.2.2.2.2.2.1 i, fun j ↦ ?_⟩
  have hj := h.2.2.2.2.2.2.2 j
  rwa [← transpose_mul, transpose_mulVec_onesVec] at hj

/-- For admissible `(T, C)`, the inverse matrix `C⁻¹` is entrywise nonnegative. -/
theorem IsLemniAdmissibleFactors.inv_C_nonneg {N : ℕ}
    {T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (h : IsLemniAdmissibleFactors T C) :
    ∀ i j, 0 ≤ C⁻¹ i j :=
  inv_nonneg_of_isUnitLowerTriangular_nonpos h.2.2.2.1 h.2.2.2.2.1

/-- For admissible `(T, C)`, every column sum of `T` is nonnegative. -/
theorem IsLemniAdmissibleFactors.colSum_T_nonneg {N : ℕ}
    {T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (h : IsLemniAdmissibleFactors T C) :
    ∀ i, 0 ≤ (Tᵀ.mulVec (onesVec (Fin (N + 1)))) i := fun i ↦ by
  have hId : (C⁻¹)ᵀ * Cᵀ = 1 := by rw [← transpose_mul, h.2.2.2.1.mul_inv, transpose_one]
  have heq : Tᵀ.mulVec (onesVec (Fin (N + 1))) =
      (C⁻¹)ᵀ.mulVec ((Cᵀ * Tᵀ).mulVec (onesVec (Fin (N + 1)))) := by
    rw [mulVec_mulVec, ← Matrix.mul_assoc, hId, Matrix.one_mul]
  rw [heq]; simp only [mulVec, dotProduct, transpose_apply]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (h.inv_C_nonneg k i) (h.2.2.2.2.2.2.2 k)

theorem IsLemniAdmissibleFactors.isUpperTriangular {N : ℕ}
    {T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (h : IsLemniAdmissibleFactors T C) :
    T.IsUpperTriangular := h.1

theorem IsLemniAdmissibleFactors.diag_nonneg {N : ℕ}
    {T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (h : IsLemniAdmissibleFactors T C)
    (i : Fin (N + 1)) : 0 ≤ T i i := h.2.1 i

theorem IsLemniAdmissibleFactors.strictUpper_nonpos {N : ℕ}
    {T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (h : IsLemniAdmissibleFactors T C)
    {i j : Fin (N + 1)} (hij : i < j) : T i j ≤ 0 := h.2.2.1 i j hij

theorem IsLemniAdmissibleFactors.isUnitLowerTriangular_C {N : ℕ}
    {T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (h : IsLemniAdmissibleFactors T C) :
    C.IsUnitLowerTriangular := h.2.2.2.1

theorem IsLemniAdmissibleFactors.strictLower_C_nonpos {N : ℕ}
    {T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (h : IsLemniAdmissibleFactors T C)
    {i j : Fin (N + 1)} (hji : j < i) : C i j ≤ 0 := h.2.2.2.2.1 i j hji

theorem IsLemniAdmissibleFactors.hasNonposOffDiag {N : ℕ}
    {T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (h : IsLemniAdmissibleFactors T C) :
    HasNonposOffDiag (T * C) := h.2.2.2.2.2.1

theorem IsLemniAdmissibleFactors.rowSum_nonneg {N : ℕ}
    {T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (h : IsLemniAdmissibleFactors T C)
    (i : Fin (N + 1)) : 0 ≤ ((T * C).mulVec (onesVec (Fin (N + 1)))) i := h.2.2.2.2.2.2.1 i

theorem IsLemniAdmissibleFactors.colSum_nonneg {N : ℕ}
    {T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (h : IsLemniAdmissibleFactors T C)
    (j : Fin (N + 1)) : 0 ≤ ((Cᵀ * Tᵀ).mulVec (onesVec (Fin (N + 1)))) j := h.2.2.2.2.2.2.2 j

theorem IsLemniTCFeasible.isUnitLowerTriangular_W {N : ℕ}
    {W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {r : ℝ} (h : IsLemniTCFeasible W T C r) :
    W.IsUnitLowerTriangular := h.1

theorem IsLemniTCFeasible.admissibleFactors {N : ℕ}
    {W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {r : ℝ} (h : IsLemniTCFeasible W T C r) :
    IsLemniAdmissibleFactors T C := h.2.1

theorem IsLemniTCFeasible.posSemidef {N : ℕ}
    {W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {r : ℝ} (h : IsLemniTCFeasible W T C r) :
    (scalarTopLeftBlock (Real.sqrt r / 2)
      (-(1 / 2 : ℝ) • ((Cᵀ * Tᵀ).mulVec (onesVec (Fin (N + 1)))))
      (symMatrix (Wᵀ * (T * C)) - (1 / (2 * Real.sqrt r)) •
        vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N)))).PosSemidef := h.2.2.1

theorem IsLemniTCFeasible.pos {N : ℕ}
    {W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {r : ℝ} (h : IsLemniTCFeasible W T C r) :
    0 < r := h.2.2.2

private lemma dualBlock_eq_sqrt_smul_tcBlock {N : ℕ}
    (W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) {r : ℝ} (hr : 0 < r) :
    let Λ := -Real.sqrt r • (T * C)
    scalarTopLeftBlock (r / 2) ((1 / 2 : ℝ) • (Λᵀ.mulVec (onesVec (Fin (N + 1)))))
      (-symMatrix (Λᵀ * W) -
        (1 / 2 : ℝ) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N))) =
    Real.sqrt r • scalarTopLeftBlock (Real.sqrt r / 2)
      (-(1 / 2 : ℝ) • ((Cᵀ * Tᵀ).mulVec (onesVec (Fin (N + 1)))))
      (symMatrix (Wᵀ * (T * C)) - (1 / (2 * Real.sqrt r)) •
        vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N))) := by
  have hs_ne : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have hs_sq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr.le
  have hsym : symMatrix ((Cᵀ * Tᵀ) * W) = symMatrix (Wᵀ * (T * C)) := by
    rw [← symMatrix_transpose ((Cᵀ * Tᵀ) * W)]; congr 1; simp [transpose_mul, Matrix.mul_assoc]
  ext x y
  rcases x with ⟨⟨⟩⟩ | i <;> rcases y with ⟨⟨⟩⟩ | j
  · simp only [scalarTopLeftBlock_inl_inl, Matrix.smul_apply, smul_eq_mul]; nlinarith [hs_sq]
  · simp only [scalarTopLeftBlock_inl_inr, Matrix.smul_apply, Pi.smul_apply,
      transpose_smul, transpose_mul, smul_mulVec, smul_eq_mul]; ring
  · simp only [scalarTopLeftBlock_inr_inl, Matrix.smul_apply, Pi.smul_apply,
      transpose_smul, transpose_mul, smul_eq_mul, smul_mulVec]; ring
  · have hsym_smul : symMatrix ((-Real.sqrt r • (T * C))ᵀ * W) i j =
        (-Real.sqrt r) * symMatrix (Wᵀ * (T * C)) i j := by
      rw [transpose_smul, transpose_mul, smul_mul_assoc, ← hsym]
      simp only [symMatrix_apply, Matrix.smul_apply, smul_eq_mul]; ring
    simp only [scalarTopLeftBlock_inr_inr, Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply,
      hsym_smul, smul_eq_mul]
    field_simp [hs_ne]

/-- Every positive-rate compact dual PEP solution `(Λ, r)` for unit lower triangular `W` factors
as `-(Real.sqrt r)⁻¹ • Λ = T * C` for an admissible feasible `TC` tuple `(W, T, C, r)`. -/
theorem IsLemniDualPEPFeasible.exists_lemniTCFeasible {N : ℕ}
    {W Λ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {r : ℝ}
    (hW : W.IsUnitLowerTriangular) (hr : 0 < r) (h : IsLemniDualPEPFeasible W Λ r) :
    ∃ T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ,
      -(Real.sqrt r)⁻¹ • Λ = T * C ∧ IsLemniTCFeasible W T C r := by
  rcases (isLemniDualPEPFeasible_def W Λ r).mp h with ⟨hoff, hcol, hrow, hZ⟩
  have hs_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  let A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := -(Real.sqrt r)⁻¹ • Λ
  have hsinv_nn : 0 ≤ (Real.sqrt r)⁻¹ := inv_nonneg.mpr hs_pos.le
  have hA_off : HasNonposOffDiag A := hasNonposOffDiag_iff.mpr fun i j hij ↦ by
    simp only [A, Matrix.smul_apply, smul_eq_mul]; nlinarith [hoff i j hij]
  have hA_row : ∀ i, 0 ≤ (A.mulVec (onesVec (Fin (N + 1)))) i := fun i ↦ by
    simp only [A, smul_mulVec, Pi.smul_apply, smul_eq_mul]; nlinarith [hrow i]
  have hA_col : ∀ j, 0 ≤ (Aᵀ.mulVec (onesVec (Fin (N + 1)))) j := fun j ↦ by
    simp only [A, transpose_smul, smul_mulVec, Pi.smul_apply, smul_eq_mul]; nlinarith [hcol j]
  have hA_sum : IsRowColSumNonneg A := isRowColSumNonneg_iff.mpr
    ⟨fun i ↦ by simpa only [mulVec_onesVec] using hA_row i,
      fun j ↦ by simpa only [transpose_mulVec_onesVec] using hA_col j⟩
  obtain ⟨T, C, hEq, hTu, hTd, hTn, hCu, hCn, _, _⟩ :=
    exists_upper_unitLower_factorization hA_off hA_sum
  have hΛ_eq : Λ = -Real.sqrt r • (T * C) := by
    rw [← hEq]; simp [A, smul_smul, mul_inv_cancel₀ hs_pos.ne']
  rw [hΛ_eq, dualBlock_eq_sqrt_smul_tcBlock W T C hr] at hZ
  have hpsd_tc := hZ.smul hsinv_nn
  rw [smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul] at hpsd_tc
  refine ⟨T, C, hEq, hW, ⟨hTu, hTd, hTn, hCu, hCn, hEq ▸ hA_off, hEq ▸ hA_row, fun j ↦ ?_⟩,
    hpsd_tc, hr⟩
  simpa only [← transpose_mul, ← hEq] using hA_col j

/-- Every feasible tuple `(W, T, C, r)` in `IsLemniTCFeasible` induces a compact dual PEP solution
`(-Real.sqrt r • (T * C), r)`. -/
theorem IsLemniTCFeasible.isLemniDualPEPFeasible {N : ℕ}
    {W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {r : ℝ} (h : IsLemniTCFeasible W T C r) :
    IsLemniDualPEPFeasible W (-Real.sqrt r • (T * C)) r := by
  rcases h with ⟨_, hTC, hpsd, hr⟩
  have hs_nn : 0 ≤ Real.sqrt r := Real.sqrt_nonneg r
  rw [isLemniDualPEPFeasible_def]
  refine ⟨fun i j hij ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, ?_⟩
  · simp only [Matrix.smul_apply, smul_eq_mul]
    nlinarith [hasNonposOffDiag_iff.mp hTC.2.2.2.2.2.1 i j hij]
  · simp only [transpose_smul, transpose_mul, smul_mulVec, Pi.smul_apply, smul_eq_mul]
    nlinarith [hTC.2.2.2.2.2.2.2 j]
  · simp only [smul_mulVec, Pi.smul_apply, smul_eq_mul]; nlinarith [hTC.2.2.2.2.2.2.1 i]
  · rw [dualBlock_eq_sqrt_smul_tcBlock W T C hr]; exact hpsd.smul hs_nn

/-- Minimax distance-to-gradient rate reformulated as the infimum over all `TC`-feasible tuples
`(W, T, C, r)` when `N + 2 ≤ d`. -/
theorem lemni_tc_reformulation {N d : ℕ} (hd : N + 2 ≤ d) :
    minimaxDistToGrad N d =
      sInf {r : ℝ | ∃ W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ, IsLemniTCFeasible W T C r} := by
  rw [minimaxDistToGrad_eq_sInf_dual hd]; congr 1; ext r; constructor
  · rintro ⟨hr, W, hW, Λ, hdual⟩
    obtain ⟨T, C, _, htc⟩ := hdual.exists_lemniTCFeasible (mem_fixedStepMethods_iff.mp hW) hr
    exact ⟨W, T, C, htc⟩
  · rintro ⟨W, T, C, htc⟩
    exact ⟨htc.2.2.2, W, mem_fixedStepMethods_iff.mpr htc.1,
      -Real.sqrt r • (T * C), htc.isLemniDualPEPFeasible⟩

end TCReformulation

/-! ### 2. Eliminating `W` via Schur complement and triangular PSD completion -/

section EliminatingW

/-- Schur complement equivalence for top-left scalar bordered real matrices with `0 < s`. -/
theorem posSemidef_scalarTopLeftBlock_iff {N : ℕ}
    {s : ℝ} (hs : 0 < s) (b : Fin (N + 1) → ℝ) (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    (scalarTopLeftBlock s b D).PosSemidef ↔ (D - (1 / s) • vecMulVec b b).PosSemidef := by
  have hvv_symm : ((1 / s) • vecMulVec b b).IsSymm := by ext i j; simp [vecMulVec_apply, mul_comm]
  have hquad : ∀ z : Unit ⊕ Fin (N + 1) → ℝ,
      let t := z (.inl ())
      let x : Fin (N + 1) → ℝ := fun i ↦ z (.inr i)
      star z ⬝ᵥ ((scalarTopLeftBlock s b D) *ᵥ z) =
        s * (t + (b ⬝ᵥ x) / s) ^ 2 + star x ⬝ᵥ ((D - (1 / s) • vecMulVec b b) *ᵥ x) := by
    intro z t x
    have hinl : ((scalarTopLeftBlock s b D) *ᵥ z) (.inl ()) = s * t + b ⬝ᵥ x := by
      simp [mulVec, dotProduct, Fintype.sum_sum_type, t, x]
    have hinr : ∀ i, ((scalarTopLeftBlock s b D) *ᵥ z) (.inr i) = b i * t + (D *ᵥ x) i := fun i ↦ by
      simp [mulVec, dotProduct, Fintype.sum_sum_type, t, x]
    have hlhs : star z ⬝ᵥ ((scalarTopLeftBlock s b D) *ᵥ z) =
        s * t ^ 2 + 2 * t * (b ⬝ᵥ x) + x ⬝ᵥ (D *ᵥ x) := by
      rw [star_trivial, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
        PUnit.default_eq_unit, hinl]
      have hsum : (∑ i : Fin (N + 1), z (.inr i) * ((scalarTopLeftBlock s b D) *ᵥ z) (.inr i)) =
          t * (b ⬝ᵥ x) + x ⬝ᵥ (D *ᵥ x) := by
        rw [show (∑ i, z (.inr i) * ((scalarTopLeftBlock s b D) *ᵥ z) (.inr i)) =
          ∑ i, (t * (b i * x i) + x i * (D *ᵥ x) i) from
            Finset.sum_congr rfl fun i _ ↦ by rw [hinr i]; change x i * _ = _; ring,
          Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
      rw [hsum]; change t * (s * t + b ⬝ᵥ x) + _ = _; ring
    have hrhs : star x ⬝ᵥ ((D - (1 / s) • vecMulVec b b) *ᵥ x) =
        x ⬝ᵥ (D *ᵥ x) - (1 / s) * (b ⬝ᵥ x) ^ 2 := by
      simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul]
      have hvv : x ⬝ᵥ ((vecMulVec b b) *ᵥ x) = (b ⬝ᵥ x) ^ 2 := by
        simp only [dotProduct, mulVec, vecMulVec_apply, Finset.mul_sum]
        rw [show (∑ i, ∑ j, x i * (b i * b j * x j)) = (∑ i, b i * x i) * ∑ j, b j * x j by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, sq]
      rw [hvv]
    rw [hlhs, hrhs]; field_simp [hs.ne']; ring
  rw [posSemidef_iff_dotProduct_mulVec, posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨hherm, hnn⟩ ↦ ?_, fun ⟨hherm, hnn⟩ ↦ ?_⟩
  · have hDsymm : D.IsSymm := isSymm_scalarTopLeftBlock_iff.mp (isHermitian_iff_isSymm.mp hherm)
    refine ⟨isHermitian_iff_isSymm.mpr (hDsymm.sub hvv_symm), fun x ↦ ?_⟩
    let z : Unit ⊕ Fin (N + 1) → ℝ := Sum.elim (fun _ ↦ -(b ⬝ᵥ x) / s) x
    have hz := hnn z; rw [hquad z] at hz
    have hzero : z (.inl ()) + (b ⬝ᵥ fun i ↦ z (.inr i)) / s = 0 := by
      change -(b ⬝ᵥ x) / s + (b ⬝ᵥ x) / s = 0; ring
    rw [hzero] at hz
    change 0 ≤ s * 0 ^ 2 + star x ⬝ᵥ ((D - (1 / s) • vecMulVec b b) *ᵥ x) at hz
    nlinarith
  · have hDsymm : D.IsSymm := by
      simpa only [sub_add_cancel] using (isHermitian_iff_isSymm.mp hherm).add hvv_symm
    refine ⟨isHermitian_iff_isSymm.mpr (isSymm_scalarTopLeftBlock_iff.mpr hDsymm), fun z ↦ ?_⟩
    rw [hquad z]; exact add_nonneg (mul_nonneg hs.le (sq_nonneg _)) (hnn _)

private lemma mul_vecMulVec_mul_transpose {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    B * vecMulVec v v * Bᵀ = vecMulVec (B *ᵥ v) (B *ᵥ v) := by
  ext i j; simp only [Matrix.mul_apply, vecMulVec_apply, transpose_apply, mulVec, dotProduct]
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private noncomputable def lemniSlackMatrix {N : ℕ}
    (W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (r : ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  symMatrix (Tᵀ * W * C⁻¹) -
    (1 / (2 * Real.sqrt r)) •
      vecMulVec (fun i ↦ C⁻¹ (Fin.last N) i) (fun i ↦ C⁻¹ (Fin.last N) i) -
    (1 / (2 * Real.sqrt r)) •
      vecMulVec (Tᵀ.mulVec (onesVec (Fin (N + 1)))) (Tᵀ.mulVec (onesVec (Fin (N + 1))))

private lemma tcBlock_posSemidef_iff_lemniSlackMatrix {N : ℕ}
    (W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) {r : ℝ}
    (hC : C.IsUnitLowerTriangular) (hr : 0 < r) :
    (scalarTopLeftBlock (Real.sqrt r / 2)
      (-(1 / 2 : ℝ) • ((Cᵀ * Tᵀ).mulVec (onesVec (Fin (N + 1)))))
      (symMatrix (Wᵀ * (T * C)) - (1 / (2 * Real.sqrt r)) •
        vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N)))).PosSemidef ↔
      (lemniSlackMatrix W T C r).PosSemidef := by
  rw [posSemidef_scalarTopLeftBlock_iff (half_pos (Real.sqrt_pos.mpr hr))]
  have hs_ne : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have hCC : C * C⁻¹ = 1 := hC.mul_inv
  have hCt : (C⁻¹)ᵀ * Cᵀ = 1 := by rw [← transpose_mul, hCC, transpose_one]
  set S₀ := symMatrix (Wᵀ * (T * C)) -
    (1 / (2 * Real.sqrt r)) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N)) -
    (1 / (Real.sqrt r / 2)) •
      vecMulVec (-(1 / 2 : ℝ) • ((Cᵀ * Tᵀ).mulVec (onesVec (Fin (N + 1)))))
        (-(1 / 2 : ℝ) • ((Cᵀ * Tᵀ).mulVec (onesVec (Fin (N + 1)))))
  have hcongr : (C⁻¹)ᵀ * S₀ * C⁻¹ = lemniSlackMatrix W T C r := by
    have hprod : (C⁻¹)ᵀ * (Wᵀ * (T * C)) * C⁻¹ = (Tᵀ * W * C⁻¹)ᵀ := by
      calc
        (C⁻¹)ᵀ * (Wᵀ * (T * C)) * C⁻¹ = (C⁻¹)ᵀ * Wᵀ * T * (C * C⁻¹) := by simp [Matrix.mul_assoc]
        _ = (Tᵀ * W * C⁻¹)ᵀ := by rw [hCC, Matrix.mul_one]; simp [transpose_mul, Matrix.mul_assoc]
    have htr : (C⁻¹)ᵀ * (Wᵀ * (T * C))ᵀ * C⁻¹ = Tᵀ * W * C⁻¹ := by
      simpa only [transpose_mul, transpose_transpose, Matrix.mul_assoc] using
        congrArg transpose hprod
    have h1 : (C⁻¹)ᵀ * symMatrix (Wᵀ * (T * C)) * C⁻¹ = symMatrix (Tᵀ * W * C⁻¹) := by
      rw [symMatrix_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
        hprod, htr]
      ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, transpose_apply, symMatrix_apply,
        smul_eq_mul]; ring
    have h2 : (C⁻¹)ᵀ * vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N)) * C⁻¹ =
        vecMulVec (fun i ↦ C⁻¹ (Fin.last N) i) (fun i ↦ C⁻¹ (Fin.last N) i) := by
      have h := mul_vecMulVec_mul_transpose (C⁻¹)ᵀ (stdBasis (Fin.last N))
      rw [transpose_transpose] at h
      rw [h, show (C⁻¹)ᵀ *ᵥ stdBasis (Fin.last N) = fun i ↦ C⁻¹ (Fin.last N) i by
        ext; simp [mulVec]]
    have h3 : (C⁻¹)ᵀ *
          vecMulVec (-(1 / 2 : ℝ) • ((Cᵀ * Tᵀ).mulVec (onesVec (Fin (N + 1)))))
            (-(1 / 2 : ℝ) • ((Cᵀ * Tᵀ).mulVec (onesVec (Fin (N + 1))))) * C⁻¹ =
        (1 / 4 : ℝ) •
          vecMulVec (Tᵀ.mulVec (onesVec (Fin (N + 1)))) (Tᵀ.mulVec (onesVec (Fin (N + 1)))) := by
      have h := mul_vecMulVec_mul_transpose (C⁻¹)ᵀ
        (-(1 / 2 : ℝ) • ((Cᵀ * Tᵀ).mulVec (onesVec (Fin (N + 1)))))
      rw [transpose_transpose] at h
      have hv : (C⁻¹)ᵀ *ᵥ (-(1 / 2 : ℝ) • ((Cᵀ * Tᵀ).mulVec (onesVec (Fin (N + 1))))) =
          -(1 / 2 : ℝ) • (Tᵀ.mulVec (onesVec (Fin (N + 1)))) := by
        rw [mulVec_smul, mulVec_mulVec, ← Matrix.mul_assoc, hCt, Matrix.one_mul]
      rw [h, hv]; ext i j; simp [vecMulVec_apply]; ring
    dsimp only [S₀]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [h1, h2, h3, smul_smul, show (1 / (Real.sqrt r / 2)) * (1 / 4 : ℝ) =
      1 / (2 * Real.sqrt r) by field_simp [hs_ne]; ring]; rfl
  rw [← hcongr]
  refine ⟨fun hS₀ ↦ by simpa only [conjTranspose_eq_transpose_of_trivial] using
    hS₀.conjTranspose_mul_mul_same C⁻¹, fun hc ↦ ?_⟩
  have h1 : Cᵀ * (C⁻¹)ᵀ = 1 := by rw [← transpose_mul, hC.inv_mul, transpose_one]
  have hback : Cᵀ * ((C⁻¹)ᵀ * S₀ * C⁻¹) * C = S₀ := by
    calc
      Cᵀ * ((C⁻¹)ᵀ * S₀ * C⁻¹) * C = (Cᵀ * (C⁻¹)ᵀ) * S₀ * (C⁻¹ * C) := by simp [Matrix.mul_assoc]
      _ = S₀ := by rw [h1, hC.inv_mul, Matrix.one_mul, Matrix.mul_one]
  rw [← hback]
  simpa only [conjTranspose_eq_transpose_of_trivial] using hc.conjTranspose_mul_mul_same C

private lemma mul_diag_of_lower_unitLower {N : ℕ} {T W C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hTu : T.IsUpperTriangular) (hW : W.IsUnitLowerTriangular) (hC : C.IsUnitLowerTriangular) :
    (Tᵀ * W * C⁻¹).IsLowerTriangular ∧ ∀ i, (Tᵀ * W * C⁻¹) i i = T i i := by
  have hTt : Tᵀ.IsLowerTriangular := fun i j hij ↦ hTu hij
  have hWC : (W * C⁻¹).IsUnitLowerTriangular := hW.mul hC.inv
  refine ⟨by rw [Matrix.mul_assoc]; exact hTt.mul hWC.1, fun i ↦ ?_⟩
  rw [Matrix.mul_assoc, mul_apply_diag_of_isLowerTriangular hTt hWC.1 i, hWC.2 i,
    transpose_apply, mul_one]

/-- Forward-substitution solver for `Tᵀ * x = q` (setting `x i = 0` when `T i i = 0`). -/
noncomputable def solveLowerTt {N : ℕ}
    (T : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (q : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ
  | ⟨m, hm⟩ =>
    if T ⟨m, hm⟩ ⟨m, hm⟩ = 0 then 0
    else (q ⟨m, hm⟩ - ∑ k : Fin m,
      T ⟨k.1, k.2.trans hm⟩ ⟨m, hm⟩ * solveLowerTt T q ⟨k.1, k.2.trans hm⟩) / T ⟨m, hm⟩ ⟨m, hm⟩
termination_by n => n.1

private lemma solveLowerTt_eq {N : ℕ}
    (T : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (q : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    solveLowerTt T q i = if T i i = 0 then 0 else
      (q i - ∑ k ∈ Finset.Iio i, T k i * solveLowerTt T q k) / T i i := by
  rcases i with ⟨m, hm⟩; rw [solveLowerTt]
  by_cases hT0 : T ⟨m, hm⟩ ⟨m, hm⟩ = 0
  · simp [hT0]
  · simp only [hT0, ↓reduceIte]; congr 2
    exact Finset.sum_bij (fun (k : Fin m) _ ↦ (⟨k.1, k.2.trans hm⟩ : Fin (N + 1)))
      (fun k _ ↦ by simp [Fin.lt_def, k.2]) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun b hb ↦ ⟨⟨b.1, Fin.lt_def.mp (Finset.mem_Iio.mp hb)⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)

/-- Forward-substitution satisfies `Tᵀ * (solveLowerTt T q) = q` whenever zero diagonal columns of
`T` vanish and `q` vanishes on those indices. -/
theorem mulVec_solveLowerTt {N : ℕ} {T : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hTu : T.IsUpperTriangular) (hCol0 : ∀ i, T i i = 0 → ∀ k, T k i = 0)
    {q : Fin (N + 1) → ℝ} (hq0 : ∀ i, T i i = 0 → q i = 0) :
    Tᵀ.mulVec (solveLowerTt T q) = q := by
  ext i; rw [mulVec, dotProduct]
  change (∑ k : Fin (N + 1), T k i * solveLowerTt T q k) = q i
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.Iic i))
    (fun k _ hki ↦ by rw [hTu (not_le.mp (mt Finset.mem_Iic.mpr hki)), zero_mul]),
    show Finset.Iic i = insert i (Finset.Iio i) by ext k; simp [le_iff_eq_or_lt],
    Finset.sum_insert Finset.notMem_Iio_self, add_comm, solveLowerTt_eq]
  by_cases hT0 : T i i = 0
  · have hs0 : ∑ k ∈ Finset.Iio i, T k i * solveLowerTt T q k = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [hCol0 i hT0 k, zero_mul]
    simp [hT0, hs0, hq0 i hT0]
  · simp only [hT0, ↓reduceIte]; rw [mul_div_cancel₀ _ hT0]; ring

private lemma solveLowerTt_eq_zero_of_le {N : ℕ}
    (T : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) {q : Fin (N + 1) → ℝ} {j : Fin (N + 1)}
    (hq : ∀ k ≤ j, q k = 0) : ∀ i ≤ j, solveLowerTt T q i = 0 := by
  suffices ∀ (m : ℕ) (i : Fin (N + 1)), i.1 = m → i ≤ j → solveLowerTt T q i = 0 from
    fun i hij ↦ this i.1 i rfl hij
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro i him hij; rw [solveLowerTt_eq]
    by_cases hT0 : T i i = 0
    · simp [hT0]
    · have hs0 : ∑ k ∈ Finset.Iio i, T k i * solveLowerTt T q k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hki := Finset.mem_Iio.mp hk
          rw [ih k.1 (him ▸ Fin.lt_def.mp hki) k rfl (hki.le.trans hij), mul_zero]
      simp [hT0, hq i hij, hs0]

/-- Eliminating `W`: for admissible `(T, C)` and `0 < r`, there exists a unit lower triangular
matrix `W` making `(W, T, C, r)` feasible if and only if every diagonal inequality
`((Tᵀ *ᵥ 1)_i)² + ((C⁻¹)_{N, i})² ≤ 2 √r T_{i, i}` holds. -/
theorem lemni_eliminate_W {N : ℕ} {T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {r : ℝ}
    (hTC : IsLemniAdmissibleFactors T C) (hr : 0 < r) :
    (∃ W, IsLemniTCFeasible W T C r) ↔
      ∀ i : Fin (N + 1),
        ((Tᵀ.mulVec (onesVec (Fin (N + 1)))) i) ^ 2 + (C⁻¹ (Fin.last N) i) ^ 2 ≤
          2 * Real.sqrt r * T i i := by
  have hTu := hTC.1
  have hTn := hTC.2.2.1
  have hC := hTC.2.2.2.1
  have hs_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  let p := Tᵀ.mulVec (onesVec (Fin (N + 1)))
  let q : Fin (N + 1) → ℝ := fun i ↦ C⁻¹ (Fin.last N) i
  constructor
  · rintro ⟨W, hW, _, hpsd, _⟩ i
    have hS := (tcBlock_posSemidef_iff_lemniSlackMatrix W T C hC hr).mp hpsd
    have hdiag_nn := hS.diag_nonneg (i := i)
    have hLdiag := (mul_diag_of_lower_unitLower hTu hW hC).2 i
    have hSii : lemniSlackMatrix W T C r i i =
        T i i - (1 / (2 * Real.sqrt r)) * (q i ^ 2 + p i ^ 2) := by
      simp only [lemniSlackMatrix, Matrix.sub_apply, Matrix.smul_apply, symMatrix_apply,
        vecMulVec_apply, smul_eq_mul, hLdiag, p, q]; ring
    rw [hSii, sub_nonneg, one_div_mul_eq_div, div_le_iff₀ (mul_pos two_pos hs_pos)] at hdiag_nn
    linarith
  · intro hdiag
    have hCol0 : ∀ i, T i i = 0 → ∀ k, T k i = 0 := fun i hi ↦
      col_eq_zero_of_diag_eq_zero hTu hTn (hTC.colSum_T_nonneg i) hi
    let L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := Matrix.of fun i j ↦
      if j < i then (p i * p j + q i * q j) / Real.sqrt r else if i = j then T i i else 0
    let Y : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
      Matrix.of fun i j ↦ solveLowerTt T (fun k ↦ L k j - T j k) i
    have hY_le : ∀ {i j : Fin (N + 1)}, i ≤ j → Y i j = 0 := fun {i j} hij ↦
      solveLowerTt_eq_zero_of_le T (fun k hkj ↦ by
        rcases eq_or_lt_of_le hkj with rfl | hlt
        · simp [L]
        · simp [L, not_lt_of_gt hlt, ne_of_lt hlt, hTu hlt]) i hij
    have hX_unit : (1 + Y).IsUnitLowerTriangular :=
      ⟨fun i j hij ↦ by
        have hij' : i < j := hij
        simp [one_apply_ne (ne_of_lt hij'), hY_le hij'.le],
        fun i ↦ by simp [hY_le le_rfl]⟩
    have hTtY : Tᵀ * Y = L - Tᵀ := by
      ext i j
      have hcol := congrFun (mulVec_solveLowerTt hTu hCol0
        (q := fun k ↦ L k j - T j k) fun k hk0 ↦ by
          have hpq0 : p k ^ 2 + q k ^ 2 ≤ 0 := by simpa only [hk0, mul_zero] using hdiag k
          have hpk : p k = 0 := by nlinarith [sq_nonneg (p k), sq_nonneg (q k)]
          have hqk : q k = 0 := by nlinarith [sq_nonneg (p k), sq_nonneg (q k)]
          simp only [L, of_apply, hCol0 k hk0 j, sub_zero]
          split_ifs <;> simp [hk0, hpk, hqk]) i
      simpa only [Matrix.mul_apply, mulVec, dotProduct, Y, of_apply, Matrix.sub_apply,
        transpose_apply] using hcol
    let W := (1 + Y) * C
    have hL_eq : Tᵀ * W * C⁻¹ = L := by
      calc
        Tᵀ * ((1 + Y) * C) * C⁻¹ = (Tᵀ * (1 + Y)) * (C * C⁻¹) := by simp only [Matrix.mul_assoc]
        _ = (Tᵀ + Tᵀ * Y) * (C * C⁻¹) := by rw [Matrix.mul_add, Matrix.mul_one]
        _ = L := by rw [hTtY, hC.mul_inv, Matrix.mul_one, add_sub_cancel]
    have hslack_eq : lemniSlackMatrix W T C r =
        diagonal fun i ↦ T i i - (p i ^ 2 + q i ^ 2) / (2 * Real.sqrt r) := by
      ext i j
      simp only [lemniSlackMatrix, hL_eq, Matrix.sub_apply, Matrix.smul_apply, symMatrix_apply,
        vecMulVec_apply, smul_eq_mul, L, of_apply]
      rcases lt_trichotomy i j with hij | rfl | hji
      · rw [diagonal_apply_ne _ hij.ne]
        simp only [hij, not_lt_of_gt hij, ne_of_lt hij, ↓reduceIte]
        field_simp [hs_pos.ne']; ring
      · rw [diagonal_apply_eq]; simp only [lt_irrefl, ↓reduceIte]; field_simp [hs_pos.ne']; ring
      · rw [diagonal_apply_ne _ hji.ne']
        simp only [hji, not_lt_of_gt hji, ne_of_lt hji, ↓reduceIte]
        field_simp [hs_pos.ne']; ring
    have hslack_psd : (lemniSlackMatrix W T C r).PosSemidef := by
      rw [hslack_eq]; refine PosSemidef.diagonal fun i ↦ ?_
      rw [Pi.zero_apply, sub_nonneg, div_le_iff₀ (mul_pos two_pos hs_pos)]; linarith [hdiag i]
    exact ⟨W, hX_unit.mul hC, hTC,
      (tcBlock_posSemidef_iff_lemniSlackMatrix W T C hC hr).mpr hslack_psd, hr⟩

/-- Uniqueness in eliminating `W`: when `T` is nonsingular and every diagonal inequality holds
with equality, at most one unit lower triangular matrix `W` can be `TC`-feasible for `(T, C, r)`. -/
theorem lemni_eliminate_W_unique {N : ℕ} {W₁ W₂ T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {r : ℝ} (hT : IsUnit T.det)
    (htight : ∀ i : Fin (N + 1),
      ((Tᵀ.mulVec (onesVec (Fin (N + 1)))) i) ^ 2 + (C⁻¹ (Fin.last N) i) ^ 2 =
        2 * Real.sqrt r * T i i)
    (h₁ : IsLemniTCFeasible W₁ T C r) (h₂ : IsLemniTCFeasible W₂ T C r) :
    W₁ = W₂ := by
  have hTu := h₁.2.1.1
  have hC := h₁.2.1.2.2.2.1
  have hr := h₁.2.2.2
  have hs_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hslack_zero : ∀ {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ},
      IsLemniTCFeasible W T C r → lemniSlackMatrix W T C r = 0 := fun {W} hWfeas ↦ by
    have hS := (tcBlock_posSemidef_iff_lemniSlackMatrix W T C hC hr).mp hWfeas.2.2.1
    have hLdiag := (mul_diag_of_lower_unitLower hTu hWfeas.1 hC).2
    ext i j
    have hdiag0 : star (stdBasis j) ⬝ᵥ (lemniSlackMatrix W T C r *ᵥ stdBasis j) = 0 := by
      rw [star_trivial, dotProduct_stdBasis_left, show (lemniSlackMatrix W T C r *ᵥ stdBasis j) j =
        lemniSlackMatrix W T C r j j by simp [mulVec]]
      simp only [lemniSlackMatrix, Matrix.sub_apply, Matrix.smul_apply, symMatrix_apply,
        vecMulVec_apply, smul_eq_mul, hLdiag j]
      have hj := htight j; field_simp [hs_pos.ne']; linarith
    simpa [mulVec] using congrFun (hS.dotProduct_mulVec_zero_iff.mp hdiag0) i
  have hsym_eq : symMatrix (Tᵀ * W₁ * C⁻¹) = symMatrix (Tᵀ * W₂ * C⁻¹) := by
    ext i j
    have heq : lemniSlackMatrix W₁ T C r i j = lemniSlackMatrix W₂ T C r i j := by
      rw [hslack_zero h₁, hslack_zero h₂]
    simp only [lemniSlackMatrix, Matrix.sub_apply] at heq; linarith
  have hlow₁ := (mul_diag_of_lower_unitLower hTu h₁.1 hC).1
  have hlow₂ := (mul_diag_of_lower_unitLower hTu h₂.1 hC).1
  have hL_eq : Tᵀ * W₁ * C⁻¹ = Tᵀ * W₂ * C⁻¹ := by
    ext i j
    have hij_sym := congrFun (congrFun hsym_eq i) j
    simp only [symMatrix_apply] at hij_sym
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [hlow₁ hij, hlow₂ hij]
    · linarith
    · rw [hlow₁ hji, hlow₂ hji] at hij_sym; linarith
  have hTt_det : IsUnit Tᵀ.det := by rwa [det_transpose]
  calc
    W₁ = ((Tᵀ)⁻¹ * Tᵀ) * W₁ * (C⁻¹ * C) := by
      rw [nonsing_inv_mul Tᵀ hTt_det, hC.inv_mul, Matrix.one_mul, Matrix.mul_one]
    _ = (Tᵀ)⁻¹ * (Tᵀ * W₁ * C⁻¹) * C := by simp only [Matrix.mul_assoc]
    _ = (Tᵀ)⁻¹ * (Tᵀ * W₂ * C⁻¹) * C := by rw [hL_eq]
    _ = ((Tᵀ)⁻¹ * Tᵀ) * W₂ * (C⁻¹ * C) := by simp only [Matrix.mul_assoc]
    _ = W₂ := by rw [nonsing_inv_mul Tᵀ hTt_det, hC.inv_mul, Matrix.one_mul, Matrix.mul_one]

end EliminatingW

end Papers.arxiv_2609_07671
