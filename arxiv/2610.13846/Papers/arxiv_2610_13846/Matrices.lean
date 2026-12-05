module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Drnovšek, Damjana Kokol Bukovšek,
   Nik Stopar, "On diagonal sections of Markov products of copulas", arXiv:2610.13846,
   https://arxiv.org/abs/2610.13846. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Dependence.Chatterjee
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2610_13846.Prelims

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Matrices Associated to Checkerboard Copulas

This module formalizes Section 3 (`\label{sec:matrices}`,
`Diagonal_sections_of_Markov_products.tex:194-315`) of `arXiv:2610.13846` (*On diagonal sections
of Markov products of copulas* by Roman Drnovšek, Damjana Kokol Bukovšek, and Nik Stopar).

## Main declarations

* `Papers.arxiv_2610_13846.valMatrix`, `Papers.arxiv_2610_13846.massMatrix`,
  `Papers.arxiv_2610_13846.densityMatrix`: value matrix `S_A`, mass matrix `M_A`, and mixed
  partial derivative density matrix `G_A` (Definition 3.1).
* `Papers.arxiv_2610_13846.densityMatrix_apply_of_isCheckerboardOn`,
  `Papers.arxiv_2610_13846.checkerboard_firstPartial_eq_sum`,
  `Papers.arxiv_2610_13846.deriv_firstPartial_eq`: mixed partial and first partial derivative
  evaluations on interior checkerboard rectangles.
* `Papers.arxiv_2610_13846.JMat`, `Papers.arxiv_2610_13846.JInvMat`,
  `Papers.arxiv_2610_13846.counterDiagMat`, `Papers.arxiv_2610_13846.pieceVec`,
  `Papers.arxiv_2610_13846.onesVec`, `Papers.arxiv_2610_13846.diagPieceMat`,
  `Papers.arxiv_2610_13846.diagInvPieceMat`: finite-difference, counter-diagonal, piece-length,
  and diagonal scaling matrices.
* `Papers.arxiv_2610_13846.massMatrix_eq_JMat_transpose_mul_valMatrix_mul_JMat`,
  `Papers.arxiv_2610_13846.massMatrix_eq_diagPieceMat_mul_densityMatrix_mul_diagPieceMat`,
  `Papers.arxiv_2610_13846.densityMatrix_eq_diagInvPieceMat_mul_massMatrix`: connections
  between value, mass, and density matrices (`prop:connection`).
* `Papers.arxiv_2610_13846.IsCheckerboardOn.survival`,
  `Papers.arxiv_2610_13846.massMatrix_survival`,
  `Papers.arxiv_2610_13846.densityMatrix_survival`,
  `Papers.arxiv_2610_13846.valMatrix_survival`: checkerboard survival duality
  (`lem:checkerboard_hat`).
* `Papers.arxiv_2610_13846.isMassMatrix_iff`, `Papers.arxiv_2610_13846.isDensityMatrix_iff`,
  `Papers.arxiv_2610_13846.isValMatrix_iff`, `Papers.arxiv_2610_13846.eq_of_massMatrix_eq`,
  `Papers.arxiv_2610_13846.eq_of_valMatrix_eq`,
  `Papers.arxiv_2610_13846.eq_of_densityMatrix_eq`: characterization and uniqueness of
  checkerboard copulas via their associated matrices (`prop:matrices`).

## Source correspondence

* Definition 3.1 (`Diagonal_sections_of_Markov_products.tex:198-205`):
  `valMatrix`, `massMatrix`, `densityMatrix`, `densityMatrix_apply_of_isCheckerboardOn`.
* Auxiliary matrices and vectors (`Diagonal_sections_of_Markov_products.tex:210-235`):
  `JMat`, `JInvMat`, `counterDiagMat`, `pieceVec`, `onesVec`, `diagPieceMat`, `diagInvPieceMat`.
* Proposition `prop:connection` (`Diagonal_sections_of_Markov_products.tex:239-257`):
  `massMatrix_eq_JMat_transpose_mul_valMatrix_mul_JMat`,
  `massMatrix_eq_diagPieceMat_mul_densityMatrix_mul_diagPieceMat`.
* Lemma `lem:checkerboard_hat` (`Diagonal_sections_of_Markov_products.tex:261-282`):
  `IsCheckerboardOn.survival`, `densityMatrix_survival`, `massMatrix_survival`,
  `valMatrix_survival`.
* Proposition `prop:matrices` (`Diagonal_sections_of_Markov_products.tex:286-313`):
  `isMassMatrix_iff`, `isDensityMatrix_iff`, `isValMatrix_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function ProbabilityTheory Set Topology
open scoped Matrix

namespace Papers.arxiv_2610_13846

private lemma fin_sum_eq_two {n : ℕ} (f : Fin n → ℝ) {a b : Fin n} (hab : a ≠ b)
    (h0 : ∀ k : Fin n, k ≠ a → k ≠ b → f k = 0) :
    (∑ k : Fin n, f k) = f a + f b := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
  have hzero : ∑ k ∈ (Finset.univ.erase a).erase b, f k = 0 :=
    Finset.sum_eq_zero fun k hk ↦
      h0 k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk)
  rw [hzero, add_zero]

private lemma fin_sum_sub_univ {m : ℕ} (f : Fin (m + 1) → ℝ) :
    (∑ i : Fin m, (f i.succ - f i.castSucc)) = f (Fin.last m) - f 0 := by
  cases m with
  | zero => simp
  | succ k =>
    have huniv : (Finset.univ : Finset (Fin (k + 1))) = Finset.Iic (Fin.last k) := by
      ext i; simp [Fin.le_last]
    rw [huniv, Fin.sum_Iic_sub]
    rfl

private lemma strictPartition_pieceLen_rev {n : ℕ} (P : StrictUnitPartition n) (i : Fin n) :
    P.rev.pieceLen i = P.pieceLen i.rev := by
  rw [UnitPartition.pieceLen_apply, UnitPartition.pieceLen_apply, P.pts_rev, P.pts_rev,
    unitInterval.coe_symm_eq, unitInterval.coe_symm_eq, Fin.rev_succ, Fin.rev_castSucc]
  ring

/-! ### 1. Value, Mass, and Density Matrices -/

section MatricesDef

/-- The **value matrix** `S_A` of a copula `A` on a strict mesh `P × Q`, with entries
`A (P.pts i.succ) (Q.pts j.succ)`. -/
def valMatrix (A : Copula) {m n : ℕ} (P : StrictUnitPartition m)
    (Q : StrictUnitPartition n) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ A (P.pts i.succ) (Q.pts j.succ)

/-- Definitional unfolding of `valMatrix`. -/
theorem valMatrix_def (A : Copula) {m n : ℕ} (P : StrictUnitPartition m)
    (Q : StrictUnitPartition n) :
    valMatrix A P Q = Matrix.of fun i j ↦ A (P.pts i.succ) (Q.pts j.succ) := (rfl)

/-- Entrywise evaluation of `valMatrix`. -/
@[simp, grind =]
theorem valMatrix_apply (A : Copula) {m n : ℕ} (P : StrictUnitPartition m)
    (Q : StrictUnitPartition n) (i : Fin m) (j : Fin n) :
    valMatrix A P Q i j = A (P.pts i.succ) (Q.pts j.succ) := (rfl)

/-- Every entry of `valMatrix A P Q` lies in `[0, 1]`. -/
theorem valMatrix_mem_Icc (A : Copula) {m n : ℕ} (P : StrictUnitPartition m)
    (Q : StrictUnitPartition n) (i : Fin m) (j : Fin n) :
    valMatrix A P Q i j ∈ Set.Icc (0 : ℝ) 1 :=
  A.mem_Icc _ _

/-- Swapping coordinates transposes the value matrix. -/
theorem valMatrix_swap (A : Copula) {m n : ℕ} (P : StrictUnitPartition m)
    (Q : StrictUnitPartition n) :
    valMatrix A.swap Q P = (valMatrix A P Q)ᵀ := by
  ext j i
  simp [Copula.swap_apply]

/-- The **mass matrix** `M_A` of a copula `A` on a strict mesh `P × Q`, whose `(i, j)` entry is
the `A`-volume of the `(i, j)`-th mesh cell. -/
def massMatrix (A : Copula) {m n : ℕ} (P : StrictUnitPartition m)
    (Q : StrictUnitPartition n) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    A.rectVol (P.pts i.castSucc) (P.pts i.succ) (Q.pts j.castSucc) (Q.pts j.succ)

/-- Definitional unfolding of `massMatrix`. -/
theorem massMatrix_def (A : Copula) {m n : ℕ} (P : StrictUnitPartition m)
    (Q : StrictUnitPartition n) :
    massMatrix A P Q = Matrix.of fun i j ↦
      A.rectVol (P.pts i.castSucc) (P.pts i.succ) (Q.pts j.castSucc) (Q.pts j.succ) := (rfl)

/-- Entrywise evaluation of `massMatrix`. -/
@[simp, grind =]
theorem massMatrix_apply (A : Copula) {m n : ℕ} (P : StrictUnitPartition m)
    (Q : StrictUnitPartition n) (i : Fin m) (j : Fin n) :
    massMatrix A P Q i j =
      A.rectVol (P.pts i.castSucc) (P.pts i.succ) (Q.pts j.castSucc) (Q.pts j.succ) := (rfl)

/-- Every entry of `massMatrix A P Q` is nonnegative. -/
theorem massMatrix_nonneg (A : Copula) {m n : ℕ} (P : StrictUnitPartition m)
    (Q : StrictUnitPartition n) (i : Fin m) (j : Fin n) :
    0 ≤ massMatrix A P Q i j :=
  A.rectVol_nonneg (P.mono (Fin.castSucc_le_succ i)) (Q.mono (Fin.castSucc_le_succ j))

/-- Swapping coordinates transposes the mass matrix. -/
theorem massMatrix_swap (A : Copula) {m n : ℕ} (P : StrictUnitPartition m)
    (Q : StrictUnitPartition n) :
    massMatrix A.swap Q P = (massMatrix A P Q)ᵀ := by
  ext j i
  simp only [massMatrix_apply, Matrix.transpose_apply, Copula.rectVol_def, Copula.swap_apply]
  ring

/-- The **density matrix** `G_A` of a copula `A` on a strict mesh `P × Q`, whose `(i, j)` entry
is the mixed partial derivative `∂₁ ∂₂ A` evaluated at the cell midpoint
`((a_{i-1} + a_i)/2, (b_{j-1} + b_j)/2)`. -/
def densityMatrix (A : Copula) {m n : ℕ} (P : StrictUnitPartition m)
    (Q : StrictUnitPartition n) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    deriv (fun u ↦ deriv (fun v ↦ A.cdf u v) (((Q.pts j.castSucc : ℝ) + Q.pts j.succ) / 2))
      (((P.pts i.castSucc : ℝ) + P.pts i.succ) / 2)

/-- Definitional unfolding of `densityMatrix`. -/
theorem densityMatrix_def (A : Copula) {m n : ℕ} (P : StrictUnitPartition m)
    (Q : StrictUnitPartition n) :
    densityMatrix A P Q = Matrix.of fun i j ↦
      deriv (fun u ↦ deriv (fun v ↦ A.cdf u v) (((Q.pts j.castSucc : ℝ) + Q.pts j.succ) / 2))
        (((P.pts i.castSucc : ℝ) + P.pts i.succ) / 2) := (rfl)

/-- Entrywise evaluation of `densityMatrix`. -/
@[simp, grind =]
theorem densityMatrix_apply (A : Copula) {m n : ℕ} (P : StrictUnitPartition m)
    (Q : StrictUnitPartition n) (i : Fin m) (j : Fin n) :
    densityMatrix A P Q i j =
      deriv (fun u ↦ deriv (fun v ↦ A.cdf u v) (((Q.pts j.castSucc : ℝ) + Q.pts j.succ) / 2))
        (((P.pts i.castSucc : ℝ) + P.pts i.succ) / 2) := (rfl)

end MatricesDef

section CalculusBridge

private lemma IsCheckerboardOn.cdf_eq_sum {A : Copula} {m n : ℕ} {P : StrictUnitPartition m}
    {Q : StrictUnitPartition n} (hA : IsCheckerboardOn A P Q) (x y : ℝ) :
    A.cdf x y = ∑ i : Fin m, ∑ j : Fin n,
      massMatrix A P Q i j *
        (P.cellCov i (Set.projIcc 0 1 zero_le_one x) : ℝ) *
        (Q.cellCov j (Set.projIcc 0 1 zero_le_one y) : ℝ) := by
  rw [Copula.cdf_def, hA.apply_eq_sum]
  rfl

private lemma hasDerivAt_cdf_right_of_isCheckerboardOn {A : Copula} {m n : ℕ}
    {P : StrictUnitPartition m} {Q : StrictUnitPartition n} (hA : IsCheckerboardOn A P Q)
    {j : Fin n} (u : ℝ) {y : ℝ}
    (hy : y ∈ Set.Ioo (Q.pts j.castSucc : ℝ) (Q.pts j.succ : ℝ)) :
    HasDerivAt (fun v ↦ A.cdf u v)
      (∑ p : Fin m,
        massMatrix A P Q p j * (P.cellCov p (Set.projIcc 0 1 zero_le_one u) : ℝ) *
          (Q.pieceLen j)⁻¹) y := by
  have heq : (fun v ↦ A.cdf u v) = fun v ↦
      ∑ p : Fin m, ∑ q : Fin n,
        (massMatrix A P Q p q * (P.cellCov p (Set.projIcc 0 1 zero_le_one u) : ℝ)) *
          (Q.cellCov q (Set.projIcc 0 1 zero_le_one v) : ℝ) := by
    ext v
    exact hA.cdf_eq_sum u v
  rw [heq]
  have hsum : HasDerivAt
      (fun v ↦ ∑ p : Fin m, ∑ q : Fin n,
        (massMatrix A P Q p q * (P.cellCov p (Set.projIcc 0 1 zero_le_one u) : ℝ)) *
          (Q.cellCov q (Set.projIcc 0 1 zero_le_one v) : ℝ))
      (∑ p : Fin m, ∑ q : Fin n,
        (massMatrix A P Q p q * (P.cellCov p (Set.projIcc 0 1 zero_le_one u) : ℝ)) *
          (if q = j then (Q.pieceLen j)⁻¹ else 0)) y :=
    HasDerivAt.fun_sum fun p _ ↦ HasDerivAt.fun_sum fun q _ ↦
      (Q.hasDerivAt_cellCov_of_mem_Ioo hy).const_mul _
  convert hsum using 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hterm (q : Fin n) :
      massMatrix A P Q p q * (P.cellCov p (Set.projIcc 0 1 zero_le_one u) : ℝ) *
        (if q = j then (Q.pieceLen j)⁻¹ else 0) =
      if q = j then
        massMatrix A P Q p j * (P.cellCov p (Set.projIcc 0 1 zero_le_one u) : ℝ) *
          (Q.pieceLen j)⁻¹
      else 0 := by
    split_ifs with h
    · subst h; rfl
    · ring
  simp_rw [hterm]
  simp

/-- Mixed partial differentiability of `A.cdf` on any interior checkerboard cell
`(P.pts i.castSucc, P.pts i.succ) × (Q.pts j.castSucc, Q.pts j.succ)`. -/
theorem hasDerivAt_deriv_cdf_of_isCheckerboardOn {A : Copula} {m n : ℕ}
    {P : StrictUnitPartition m} {Q : StrictUnitPartition n} (hA : IsCheckerboardOn A P Q)
    {i : Fin m} {j : Fin n} {x y : ℝ}
    (hx : x ∈ Set.Ioo (P.pts i.castSucc : ℝ) (P.pts i.succ : ℝ))
    (hy : y ∈ Set.Ioo (Q.pts j.castSucc : ℝ) (Q.pts j.succ : ℝ)) :
    HasDerivAt (fun u ↦ deriv (fun v ↦ A.cdf u v) y)
      (massMatrix A P Q i j / (P.pieceLen i * Q.pieceLen j)) x := by
  have hfun : (fun u ↦ deriv (fun v ↦ A.cdf u v) y) = fun u ↦
      ∑ p : Fin m, (massMatrix A P Q p j * (Q.pieceLen j)⁻¹) *
        (P.cellCov p (Set.projIcc 0 1 zero_le_one u) : ℝ) := by
    ext u
    rw [(hasDerivAt_cdf_right_of_isCheckerboardOn hA u hy).deriv]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hfun]
  have hsum : HasDerivAt
      (fun u ↦ ∑ p : Fin m, (massMatrix A P Q p j * (Q.pieceLen j)⁻¹) *
        (P.cellCov p (Set.projIcc 0 1 zero_le_one u) : ℝ))
      (∑ p : Fin m, (massMatrix A P Q p j * (Q.pieceLen j)⁻¹) *
        (if p = i then (P.pieceLen i)⁻¹ else 0)) x :=
    HasDerivAt.fun_sum fun p _ ↦ (P.hasDerivAt_cellCov_of_mem_Ioo hx).const_mul _
  convert hsum using 1
  have hterm (p : Fin m) :
      massMatrix A P Q p j * (Q.pieceLen j)⁻¹ * (if p = i then (P.pieceLen i)⁻¹ else 0) =
        if p = i then massMatrix A P Q i j / (P.pieceLen i * Q.pieceLen j) else 0 := by
    split_ifs with h
    · subst h; rw [div_eq_mul_inv, mul_inv]; ring
    · ring
  simp_rw [hterm]
  simp

/-- On any interior checkerboard cell, the mixed partial derivative equals
`massMatrix A P Q i j / (P.pieceLen i * Q.pieceLen j)`. -/
theorem deriv_deriv_cdf_eq_of_isCheckerboardOn {A : Copula} {m n : ℕ}
    {P : StrictUnitPartition m} {Q : StrictUnitPartition n} (hA : IsCheckerboardOn A P Q)
    {i : Fin m} {j : Fin n} {x y : ℝ}
    (hx : x ∈ Set.Ioo (P.pts i.castSucc : ℝ) (P.pts i.succ : ℝ))
    (hy : y ∈ Set.Ioo (Q.pts j.castSucc : ℝ) (Q.pts j.succ : ℝ)) :
    deriv (fun u ↦ deriv (fun v ↦ A.cdf u v) y) x =
      massMatrix A P Q i j / (P.pieceLen i * Q.pieceLen j) :=
  (hasDerivAt_deriv_cdf_of_isCheckerboardOn hA hx hy).deriv

private lemma midpoint_mem_Ioo_pts {n : ℕ} (P : StrictUnitPartition n) (i : Fin n) :
    (((P.pts i.castSucc : ℝ) + P.pts i.succ) / 2) ∈
      Set.Ioo (P.pts i.castSucc : ℝ) (P.pts i.succ : ℝ) := by
  have hlt := P.coe_pts_lt_coe_pts (Fin.castSucc_lt_succ (i := i))
  exact ⟨by linarith, by linarith⟩

/-- For any checkerboard copula `A` on `P × Q`, the `(i, j)` density entry equals the cell mass
divided by the cell area `P.pieceLen i * Q.pieceLen j`. -/
theorem densityMatrix_apply_of_isCheckerboardOn {A : Copula} {m n : ℕ}
    {P : StrictUnitPartition m} {Q : StrictUnitPartition n} (hA : IsCheckerboardOn A P Q)
    (i : Fin m) (j : Fin n) :
    densityMatrix A P Q i j = massMatrix A P Q i j / (P.pieceLen i * Q.pieceLen j) := by
  rw [densityMatrix_apply]
  exact deriv_deriv_cdf_eq_of_isCheckerboardOn hA (midpoint_mem_Ioo_pts P i)
    (midpoint_mem_Ioo_pts Q j)

/-- For any checkerboard copula `A` on `P × Q`, every entry of `densityMatrix A P Q` is
nonnegative. -/
theorem densityMatrix_nonneg_of_isCheckerboardOn {A : Copula} {m n : ℕ}
    {P : StrictUnitPartition m} {Q : StrictUnitPartition n} (hA : IsCheckerboardOn A P Q)
    (i : Fin m) (j : Fin n) :
    0 ≤ densityMatrix A P Q i j := by
  rw [densityMatrix_apply_of_isCheckerboardOn hA i j]
  exact div_nonneg (massMatrix_nonneg A P Q i j)
    (mul_nonneg (P.pieceLen_pos i).le (Q.pieceLen_pos j).le)

/-- Swapping coordinates transposes the density matrix of a checkerboard copula. -/
theorem densityMatrix_swap {A : Copula} {m n : ℕ} {P : StrictUnitPartition m}
    {Q : StrictUnitPartition n} (hA : IsCheckerboardOn A P Q) :
    densityMatrix A.swap Q P = (densityMatrix A P Q)ᵀ := by
  ext j i
  rw [densityMatrix_apply_of_isCheckerboardOn hA.swap j i, Matrix.transpose_apply,
    densityMatrix_apply_of_isCheckerboardOn hA i j, massMatrix_swap, Matrix.transpose_apply,
    mul_comm (Q.pieceLen j)]

private lemma hasDerivAt_cdf_left_of_isCheckerboardOn {A : Copula} {m n : ℕ}
    {P : StrictUnitPartition m} {Q : StrictUnitPartition n} (hA : IsCheckerboardOn A P Q)
    {k : Fin m} {t : ℝ} (ht : t ∈ Set.Ioo (P.pts k.castSucc : ℝ) (P.pts k.succ : ℝ)) (y : ℝ) :
    HasDerivAt (fun s ↦ A.cdf s y)
      (∑ j : Fin n,
        densityMatrix A P Q k j * Q.pieceLen j *
          (Q.cellCov j (Set.projIcc 0 1 zero_le_one y) : ℝ)) t := by
  have heq : (fun s ↦ A.cdf s y) = fun s ↦
      ∑ i : Fin m, ∑ j : Fin n,
        (massMatrix A P Q i j * (Q.cellCov j (Set.projIcc 0 1 zero_le_one y) : ℝ)) *
          (P.cellCov i (Set.projIcc 0 1 zero_le_one s) : ℝ) := by
    ext s
    rw [hA.cdf_eq_sum s y]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq]
  have hsum : HasDerivAt
      (fun s ↦ ∑ i : Fin m, ∑ j : Fin n,
        (massMatrix A P Q i j * (Q.cellCov j (Set.projIcc 0 1 zero_le_one y) : ℝ)) *
          (P.cellCov i (Set.projIcc 0 1 zero_le_one s) : ℝ))
      (∑ i : Fin m, ∑ j : Fin n,
        (massMatrix A P Q i j * (Q.cellCov j (Set.projIcc 0 1 zero_le_one y) : ℝ)) *
          (if i = k then (P.pieceLen k)⁻¹ else 0)) t :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      (P.hasDerivAt_cellCov_of_mem_Ioo ht).const_mul _
  convert hsum using 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm (i : Fin m) :
      massMatrix A P Q i j * (Q.cellCov j (Set.projIcc 0 1 zero_le_one y) : ℝ) *
        (if i = k then (P.pieceLen k)⁻¹ else 0) =
      if i = k then
        densityMatrix A P Q k j * Q.pieceLen j *
          (Q.cellCov j (Set.projIcc 0 1 zero_le_one y) : ℝ)
      else 0 := by
    split_ifs with h
    · subst h
      rw [densityMatrix_apply_of_isCheckerboardOn hA i j]
      have hp := P.pieceLen_ne_zero i
      have hq := Q.pieceLen_ne_zero j
      field_simp [hp, hq]
    · ring
  simp_rw [hterm]
  simp

/-- Real-argument formula for `A.firstPartial t y` on any open vertical strip
`t ∈ (P.pts k.castSucc, P.pts k.succ)` of a checkerboard copula `A`. -/
theorem IsCheckerboardOn.firstPartial_eq_sum_real {A : Copula} {m n : ℕ}
    {P : StrictUnitPartition m} {Q : StrictUnitPartition n} (hA : IsCheckerboardOn A P Q)
    {k : Fin m} {t : ℝ} (ht : t ∈ Set.Ioo (P.pts k.castSucc : ℝ) (P.pts k.succ : ℝ)) (y : ℝ) :
    A.firstPartial t y =
      ∑ j : Fin n,
        densityMatrix A P Q k j * Q.pieceLen j *
          (Q.cellCov j (Set.projIcc 0 1 zero_le_one y) : ℝ) := by
  rw [Copula.firstPartial_apply]
  exact (hasDerivAt_cdf_left_of_isCheckerboardOn hA ht y).deriv

/-- Formula for `A.firstPartial t v` on any open vertical strip
`t ∈ (P.pts k.castSucc, P.pts k.succ)` of a checkerboard copula `A` and `v : unitInterval`. -/
theorem checkerboard_firstPartial_eq_sum {A : Copula} {m n : ℕ}
    {P : StrictUnitPartition m} {Q : StrictUnitPartition n} (hA : IsCheckerboardOn A P Q)
    {k : Fin m} {t : ℝ} (ht : t ∈ Set.Ioo (P.pts k.castSucc : ℝ) (P.pts k.succ : ℝ))
    (v : unitInterval) :
    A.firstPartial t v =
      ∑ j : Fin n, densityMatrix A P Q k j * Q.pieceLen j * (Q.cellCov j v : ℝ) := by
  rw [hA.firstPartial_eq_sum_real ht (v : ℝ)]
  simp [Set.projIcc_of_mem zero_le_one v.2]

/-- Differentiability of `v ↦ A.firstPartial u v` on any interior checkerboard cell. -/
theorem hasDerivAt_firstPartial_of_mem_Ioo {A : Copula} {m n : ℕ}
    {P : StrictUnitPartition m} {Q : StrictUnitPartition n} (hA : IsCheckerboardOn A P Q)
    {i : Fin m} {j : Fin n} {u v : ℝ}
    (hu : u ∈ Set.Ioo (P.pts i.castSucc : ℝ) (P.pts i.succ : ℝ))
    (hv : v ∈ Set.Ioo (Q.pts j.castSucc : ℝ) (Q.pts j.succ : ℝ)) :
    HasDerivAt (fun y ↦ A.firstPartial u y) (densityMatrix A P Q i j) v := by
  have heq : (fun y ↦ A.firstPartial u y) = fun y ↦
      ∑ q : Fin n,
        (densityMatrix A P Q i q * Q.pieceLen q) *
          (Q.cellCov q (Set.projIcc 0 1 zero_le_one y) : ℝ) := by
    ext y
    exact hA.firstPartial_eq_sum_real hu y
  rw [heq]
  have hsum : HasDerivAt
      (fun y ↦ ∑ q : Fin n,
        (densityMatrix A P Q i q * Q.pieceLen q) *
          (Q.cellCov q (Set.projIcc 0 1 zero_le_one y) : ℝ))
      (∑ q : Fin n,
        (densityMatrix A P Q i q * Q.pieceLen q) * (if q = j then (Q.pieceLen j)⁻¹ else 0)) v :=
    HasDerivAt.fun_sum fun q _ ↦ (Q.hasDerivAt_cellCov_of_mem_Ioo hv).const_mul _
  convert hsum using 1
  have hterm (q : Fin n) :
      densityMatrix A P Q i q * Q.pieceLen q * (if q = j then (Q.pieceLen j)⁻¹ else 0) =
        if q = j then densityMatrix A P Q i j else 0 := by
    split_ifs with h
    · subst h; rw [mul_assoc, mul_inv_cancel₀ (Q.pieceLen_ne_zero q), mul_one]
    · ring
  simp_rw [hterm]
  simp

/-- On any interior checkerboard cell, `deriv (fun y ↦ A.firstPartial u y) v` equals
`densityMatrix A P Q i j`. -/
theorem deriv_firstPartial_eq {A : Copula} {m n : ℕ}
    {P : StrictUnitPartition m} {Q : StrictUnitPartition n} (hA : IsCheckerboardOn A P Q)
    {i : Fin m} {j : Fin n} {u v : ℝ}
    (hu : u ∈ Set.Ioo (P.pts i.castSucc : ℝ) (P.pts i.succ : ℝ))
    (hv : v ∈ Set.Ioo (Q.pts j.castSucc : ℝ) (Q.pts j.succ : ℝ)) :
    deriv (fun y ↦ A.firstPartial u y) v = densityMatrix A P Q i j :=
  (hasDerivAt_firstPartial_of_mem_Ioo hA hu hv).deriv

end CalculusBridge

/-! ### 2. Auxiliary Matrices and Vectors -/

section AuxMatrices

/-- The `n × n` upper-bidiagonal difference matrix `J_n` with `1` on the diagonal, `-1` on the
first superdiagonal, and `0` elsewhere. -/
def JMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else if j.1 = i.1 + 1 then -1 else 0

/-- Definitional unfolding of `JMat`. -/
theorem JMat_def (n : ℕ) :
    JMat n = Matrix.of fun i j ↦ if i = j then 1 else if j.1 = i.1 + 1 then -1 else 0 := (rfl)

/-- Entrywise evaluation of `JMat`. -/
@[simp, grind =]
theorem JMat_apply (n : ℕ) (i j : Fin n) :
    JMat n i j = if i = j then 1 else if j.1 = i.1 + 1 then -1 else 0 := (rfl)

private lemma JMat_mulVec_apply {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    (JMat n *ᵥ v) i = v i - if hi : i.1 + 1 < n then v ⟨i.1 + 1, hi⟩ else 0 := by
  rw [Matrix.mulVec_apply_eq_sum]
  by_cases hi : i.1 + 1 < n
  · let i1 : Fin n := ⟨i.1 + 1, hi⟩
    have hne : i ≠ i1 := Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp [i1]; omega))
    have hsum := fin_sum_eq_two (fun k ↦ JMat n i k * v k) hne fun k hki hki1 ↦ by
      have hne' : ¬ i = k := hki.symm
      have hsucc : ¬ k.1 = i.1 + 1 := fun h ↦ hki1 (Fin.ext (by dsimp [i1]; exact h))
      simp [JMat_apply, hne', hsucc]
    rw [hsum]
    have h1 : JMat n i i = 1 := by simp [JMat_apply]
    have h2 : JMat n i i1 = -1 := by simp [JMat_apply, hne, i1]
    rw [h1, h2, one_mul, neg_one_mul, dite_eq_left hi]
    ring
  · have h0 : ∀ k ∈ (Finset.univ : Finset (Fin n)), k ≠ i → JMat n i k * v k = 0 := by
      intro k _ hki
      have hne' : ¬ i = k := hki.symm
      have hsucc : ¬ k.1 = i.1 + 1 := by omega
      simp [JMat_apply, hne', hsucc]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) h0, dite_eq_right hi, sub_zero]
    have h1 : JMat n i i = 1 := by simp [JMat_apply]
    rw [h1, one_mul]

private lemma JMat_transpose_mulVec_apply {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    ((JMat n)ᵀ *ᵥ v) i = v i - if hi : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ else 0 := by
  rw [Matrix.mulVec_apply_eq_sum]
  by_cases hi : 0 < i.1
  · let i0 : Fin n := ⟨i.1 - 1, by omega⟩
    have hne : i ≠ i0 := Fin.ne_of_gt (Fin.lt_def.mpr (by dsimp [i0]; omega))
    have hsum := fin_sum_eq_two (fun k ↦ (JMat n)ᵀ i k * v k) hne fun k hki hki0 ↦ by
      have hsucc : ¬ i.1 = k.1 + 1 := fun h ↦ hki0 (Fin.ext (by dsimp [i0]; omega))
      simp [Matrix.transpose_apply, JMat_apply, hki, hsucc]
    rw [hsum]
    have h1 : (JMat n)ᵀ i i = 1 := by simp [Matrix.transpose_apply, JMat_apply]
    have h2 : (JMat n)ᵀ i i0 = -1 := by
      have hne' : i0 ≠ i := hne.symm
      have hsucc : i.1 = i0.1 + 1 := by dsimp [i0]; omega
      simp [Matrix.transpose_apply, JMat_apply, hne', hsucc]
    rw [h1, h2, one_mul, neg_one_mul, dite_eq_left hi]
    ring
  · have hi0 : i.1 = 0 := by omega
    have h0 : ∀ k ∈ (Finset.univ : Finset (Fin n)), k ≠ i → (JMat n)ᵀ i k * v k = 0 := by
      intro k _ hki
      have hsucc : ¬ i.1 = k.1 + 1 := by omega
      simp [Matrix.transpose_apply, JMat_apply, hki, hsucc]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) h0, dite_eq_right hi, sub_zero]
    have h1 : (JMat n)ᵀ i i = 1 := by simp [Matrix.transpose_apply, JMat_apply]
    rw [h1, one_mul]

/-- The upper-triangular inverse matrix `J_n⁻¹` with `1` on and above the diagonal (`i ≤ j`) and
`0` below. -/
def JInvMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i ≤ j then 1 else 0

/-- Definitional unfolding of `JInvMat`. -/
theorem JInvMat_def (n : ℕ) :
    JInvMat n = Matrix.of fun i j ↦ if i ≤ j then 1 else 0 := (rfl)

/-- Entrywise evaluation of `JInvMat`. -/
@[simp, grind =]
theorem JInvMat_apply (n : ℕ) (i j : Fin n) :
    JInvMat n i j = if i ≤ j then 1 else 0 := (rfl)

/-- `JInvMat n` is a right inverse of `JMat n`. -/
@[simp]
theorem JMat_mul_JInvMat (n : ℕ) : JMat n * JInvMat n = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hcol : (∑ k : Fin n, JMat n i k * JInvMat n k j) = (JMat n *ᵥ fun k ↦ JInvMat n k j) i :=
    rfl
  rw [hcol, JMat_mulVec_apply]
  by_cases hi : i.1 + 1 < n
  · rw [dite_eq_left hi, JInvMat_apply, JInvMat_apply]
    rcases lt_trichotomy i j with hij | rfl | hij
    · have hi1j : (⟨i.1 + 1, hi⟩ : Fin n) ≤ j := Fin.le_def.mpr (by dsimp; omega)
      simp [hij.ne, hij.le, hi1j]
    · have hi1j : ¬ (⟨i.1 + 1, hi⟩ : Fin n) ≤ i := mt Fin.le_def.mp (by dsimp; omega)
      simp [hi1j]
    · have hij' : ¬ i ≤ j := not_le.mpr hij
      have hi1j : ¬ (⟨i.1 + 1, hi⟩ : Fin n) ≤ j := mt Fin.le_def.mp (by dsimp; omega)
      simp [hij.ne', hij', hi1j]
  · rw [dite_eq_right hi, sub_zero, JInvMat_apply]
    have hiff : i ≤ j ↔ i = j := ⟨fun h ↦ Fin.ext (by omega), fun h ↦ h ▸ le_rfl⟩
    simp [hiff]

/-- `JInvMat n` is a left inverse of `JMat n`. -/
@[simp]
theorem JInvMat_mul_JMat (n : ℕ) : JInvMat n * JMat n = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hrow : (∑ k : Fin n, JInvMat n i k * JMat n k j) =
      ((JMat n)ᵀ *ᵥ fun k ↦ JInvMat n i k) j := by
    rw [Matrix.mulVec_apply_eq_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.transpose_apply, mul_comm]
  rw [hrow, JMat_transpose_mulVec_apply]
  by_cases hj : 0 < j.1
  · rw [dite_eq_left hj, JInvMat_apply, JInvMat_apply]
    rcases lt_trichotomy i j with hij | rfl | hij
    · have hij0 : i ≤ (⟨j.1 - 1, by omega⟩ : Fin n) := Fin.le_def.mpr (by dsimp; omega)
      simp [hij.ne, hij.le, hij0]
    · have hij0 : ¬ i ≤ (⟨i.1 - 1, by omega⟩ : Fin n) := mt Fin.le_def.mp (by dsimp; omega)
      simp [hij0]
    · have hij' : ¬ i ≤ j := not_le.mpr hij
      have hij0 : ¬ i ≤ (⟨j.1 - 1, by omega⟩ : Fin n) := mt Fin.le_def.mp (by dsimp; omega)
      simp [hij.ne', hij', hij0]
  · rw [dite_eq_right hj, sub_zero, JInvMat_apply]
    have hiff : i ≤ j ↔ i = j := ⟨fun h ↦ Fin.ext (by omega), fun h ↦ h ▸ le_rfl⟩
    simp [hiff]

/-- Transpose version of `JMat_mul_JInvMat`: `(JInvMat n)ᵀ * (JMat n)ᵀ = 1`. -/
@[simp]
theorem JInvMat_transpose_mul_JMat_transpose (n : ℕ) : (JInvMat n)ᵀ * (JMat n)ᵀ = 1 := by
  rw [← Matrix.transpose_mul, JMat_mul_JInvMat, Matrix.transpose_one]

/-- Transpose version of `JInvMat_mul_JMat`: `(JMat n)ᵀ * (JInvMat n)ᵀ = 1`. -/
@[simp]
theorem JMat_transpose_mul_JInvMat_transpose (n : ℕ) : (JMat n)ᵀ * (JInvMat n)ᵀ = 1 := by
  rw [← Matrix.transpose_mul, JInvMat_mul_JMat, Matrix.transpose_one]

/-- The `n × n` counter-diagonal reversal matrix `P_n`, with `1` at `(i, i.rev)` and `0`
elsewhere. -/
def counterDiagMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if j = i.rev then 1 else 0

/-- Definitional unfolding of `counterDiagMat`. -/
theorem counterDiagMat_def (n : ℕ) :
    counterDiagMat n = Matrix.of fun i j ↦ if j = i.rev then 1 else 0 := (rfl)

/-- Entrywise evaluation of `counterDiagMat`. -/
@[simp, grind =]
theorem counterDiagMat_apply (n : ℕ) (i j : Fin n) :
    counterDiagMat n i j = if j = i.rev then 1 else 0 := (rfl)

/-- `counterDiagMat n` is symmetric. -/
@[simp]
theorem counterDiagMat_transpose (n : ℕ) : (counterDiagMat n)ᵀ = counterDiagMat n := by
  ext i j
  simp only [Matrix.transpose_apply, counterDiagMat_apply]
  have hiff : i = j.rev ↔ j = i.rev := ⟨fun h ↦ by simp [h], fun h ↦ by simp [h]⟩
  simp [hiff]

/-- `counterDiagMat n` is an involution. -/
@[simp]
theorem counterDiagMat_mul_self (n : ℕ) : counterDiagMat n * counterDiagMat n = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h0 : ∀ k ∈ (Finset.univ : Finset (Fin n)), k ≠ i.rev →
      counterDiagMat n i k * counterDiagMat n k j = 0 := by
    intro k _ hk
    simp [counterDiagMat_apply, hk]
  rw [Finset.sum_eq_single_of_mem i.rev (Finset.mem_univ i.rev) h0]
  simp [counterDiagMat_apply, eq_comm]

/-- Left multiplication by `counterDiagMat m` reverses row order. -/
@[simp]
theorem counterDiagMat_mul_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    (counterDiagMat m * M) i j = M i.rev j := by
  rw [Matrix.mul_apply]
  have h0 : ∀ k ∈ (Finset.univ : Finset (Fin m)), k ≠ i.rev →
      counterDiagMat m i k * M k j = 0 := by
    intro k _ hk
    simp [counterDiagMat_apply, hk]
  rw [Finset.sum_eq_single_of_mem i.rev (Finset.mem_univ i.rev) h0]
  simp [counterDiagMat_apply]

/-- Right multiplication by `counterDiagMat n` reverses column order. -/
@[simp]
theorem mul_counterDiagMat_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    (M * counterDiagMat n) i j = M i j.rev := by
  rw [Matrix.mul_apply]
  have h0 : ∀ k ∈ (Finset.univ : Finset (Fin n)), k ≠ j.rev →
      M i k * counterDiagMat n k j = 0 := by
    intro k _ hk
    have hk' : ¬ j = k.rev := fun h ↦ hk (by simp [h])
    simp [counterDiagMat_apply, hk']
  rw [Finset.sum_eq_single_of_mem j.rev (Finset.mem_univ j.rev) h0]
  simp [counterDiagMat_apply]

/-- The vector `v_δ` of subinterval lengths `P.pieceLen`. -/
def pieceVec {m : ℕ} (P : StrictUnitPartition m) : Fin m → ℝ :=
  P.pieceLen

/-- Definitional unfolding of `pieceVec`. -/
theorem pieceVec_def {m : ℕ} (P : StrictUnitPartition m) : pieceVec P = P.pieceLen := (rfl)

/-- Entrywise evaluation of `pieceVec`. -/
@[simp, grind =]
theorem pieceVec_apply {m : ℕ} (P : StrictUnitPartition m) (i : Fin m) :
    pieceVec P i = P.pieceLen i := (rfl)

/-- The all-ones vector `1_m : Fin m → ℝ`. -/
def onesVec (m : ℕ) : Fin m → ℝ :=
  fun _ ↦ 1

/-- Definitional unfolding of `onesVec`. -/
theorem onesVec_def (m : ℕ) : onesVec m = fun _ ↦ 1 := (rfl)

/-- Entrywise evaluation of `onesVec`. -/
@[simp, grind =]
theorem onesVec_apply (m : ℕ) (i : Fin m) : onesVec m i = 1 := (rfl)

/-- The diagonal matrix `D_δ` with subinterval lengths `P.pieceLen` on the diagonal. -/
def diagPieceMat {m : ℕ} (P : StrictUnitPartition m) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal P.pieceLen

/-- Definitional unfolding of `diagPieceMat`. -/
theorem diagPieceMat_def {m : ℕ} (P : StrictUnitPartition m) :
    diagPieceMat P = Matrix.diagonal P.pieceLen := (rfl)

/-- Entrywise evaluation of `diagPieceMat`. -/
@[simp, grind =]
theorem diagPieceMat_apply {m : ℕ} (P : StrictUnitPartition m) (i j : Fin m) :
    diagPieceMat P i j = if i = j then P.pieceLen i else 0 := (rfl)

/-- `diagPieceMat P` is symmetric. -/
@[simp]
theorem diagPieceMat_transpose {m : ℕ} (P : StrictUnitPartition m) :
    (diagPieceMat P)ᵀ = diagPieceMat P :=
  Matrix.diagonal_transpose P.pieceLen

/-- The inverse diagonal piece-length matrix `D_δ⁻¹`. -/
def diagInvPieceMat {m : ℕ} (P : StrictUnitPartition m) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal fun i ↦ (P.pieceLen i)⁻¹

/-- Definitional unfolding of `diagInvPieceMat`. -/
theorem diagInvPieceMat_def {m : ℕ} (P : StrictUnitPartition m) :
    diagInvPieceMat P = Matrix.diagonal fun i ↦ (P.pieceLen i)⁻¹ := (rfl)

/-- Entrywise evaluation of `diagInvPieceMat`. -/
@[simp, grind =]
theorem diagInvPieceMat_apply {m : ℕ} (P : StrictUnitPartition m) (i j : Fin m) :
    diagInvPieceMat P i j = if i = j then (P.pieceLen i)⁻¹ else 0 := (rfl)

/-- `diagInvPieceMat P` is symmetric. -/
@[simp]
theorem diagInvPieceMat_transpose {m : ℕ} (P : StrictUnitPartition m) :
    (diagInvPieceMat P)ᵀ = diagInvPieceMat P :=
  Matrix.diagonal_transpose _

/-- `diagInvPieceMat P` is a right inverse of `diagPieceMat P`. -/
@[simp]
theorem diagPieceMat_mul_diagInvPieceMat {m : ℕ} (P : StrictUnitPartition m) :
    diagPieceMat P * diagInvPieceMat P = 1 := by
  rw [diagPieceMat_def, diagInvPieceMat_def, Matrix.diagonal_mul_diagonal]
  ext i j
  rw [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs
  · exact mul_inv_cancel₀ (P.pieceLen_ne_zero i)
  · rfl

/-- `diagInvPieceMat P` is a left inverse of `diagPieceMat P`. -/
@[simp]
theorem diagInvPieceMat_mul_diagPieceMat {m : ℕ} (P : StrictUnitPartition m) :
    diagInvPieceMat P * diagPieceMat P = 1 := by
  rw [diagPieceMat_def, diagInvPieceMat_def, Matrix.diagonal_mul_diagonal]
  ext i j
  rw [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs
  · exact inv_mul_cancel₀ (P.pieceLen_ne_zero i)
  · rfl

/-- Multiplying `diagPieceMat P` by `onesVec` yields `pieceVec P`. -/
@[simp]
theorem diagPieceMat_mulVec_onesVec {m : ℕ} (P : StrictUnitPartition m) :
    diagPieceMat P *ᵥ onesVec m = pieceVec P := by
  ext i
  rw [diagPieceMat_def, Matrix.mulVec_diagonal, onesVec_apply, mul_one, pieceVec_apply]

/-- Multiplying `diagInvPieceMat P` by `pieceVec P` yields `onesVec`. -/
@[simp]
theorem diagInvPieceMat_mulVec_pieceVec {m : ℕ} (P : StrictUnitPartition m) :
    diagInvPieceMat P *ᵥ pieceVec P = onesVec m := by
  ext i
  rw [diagInvPieceMat_def, Matrix.mulVec_diagonal, pieceVec_apply,
    inv_mul_cancel₀ (P.pieceLen_ne_zero i), onesVec_apply]

/-- Conjugating `diagPieceMat P` by `counterDiagMat m` gives `diagPieceMat P.rev`. -/
theorem diagPieceMat_rev {m : ℕ} (P : StrictUnitPartition m) :
    diagPieceMat P.rev = counterDiagMat m * diagPieceMat P * counterDiagMat m := by
  ext i j
  rw [mul_counterDiagMat_apply, counterDiagMat_mul_apply, diagPieceMat_apply, diagPieceMat_apply]
  have hiff : i = j ↔ i.rev = j.rev := Fin.rev_inj.symm
  split_ifs with h1 h2 h2
  · exact strictPartition_pieceLen_rev P i
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rfl

/-- Commutation relation `P_m D_P = D_{P.rev} P_m`. -/
theorem counterDiagMat_mul_diagPieceMat {m : ℕ} (P : StrictUnitPartition m) :
    counterDiagMat m * diagPieceMat P = diagPieceMat P.rev * counterDiagMat m := by
  rw [diagPieceMat_rev, Matrix.mul_assoc, Matrix.mul_assoc, counterDiagMat_mul_self, Matrix.mul_one]

/-- `J_n * 1_n` equals the last standard basis vector. -/
theorem JMat_mulVec_onesVec (n : ℕ) :
    JMat n *ᵥ onesVec n = fun i : Fin n ↦ if i.1 + 1 = n then 1 else 0 := by
  ext i
  rw [JMat_mulVec_apply]
  by_cases hi : i.1 + 1 < n
  · rw [dite_eq_left hi, onesVec_apply, onesVec_apply, sub_self,
      ite_eq_right (fun h ↦ absurd h hi.ne)]
  · have heq : i.1 + 1 = n := by omega
    rw [dite_eq_right hi, onesVec_apply, sub_zero, ite_eq_left heq]

/-- Multiplying `(JMat m)ᵀ` by `(P.pts i.succ : ℝ)` yields `pieceVec P`. -/
theorem JMat_transpose_mulVec_pts_succ {m : ℕ} (P : StrictUnitPartition m) :
    (JMat m)ᵀ *ᵥ (fun i : Fin m ↦ (P.pts i.succ : ℝ)) = pieceVec P := by
  ext i
  rw [JMat_transpose_mulVec_apply, pieceVec_apply, UnitPartition.pieceLen_apply]
  by_cases hi : 0 < i.1
  · have hi0 : (⟨i.1 - 1, by omega⟩ : Fin m).succ = i.castSucc := Fin.ext (by simp; omega)
    rw [dite_eq_left hi, hi0]
  · have hcast : i.castSucc = 0 := Fin.ext (by simp; omega)
    rw [dite_eq_right hi, sub_zero, hcast, P.pts_zero_eq, Icc.coe_zero, sub_zero]

/-- Entrywise formula for `(JInvMat m)ᵀ * M * JInvMat n` as prefix double sums. -/
theorem JInvMat_transpose_mul_mul_JInvMat_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    ((JInvMat m)ᵀ * M * JInvMat n) i j =
      ∑ k : Fin m with k ≤ i, ∑ l : Fin n with l ≤ j, M k l := by
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, JInvMat_apply]
  have hrow (l : Fin n) :
      (∑ k : Fin m, (if k ≤ i then (1 : ℝ) else 0) * M k l) * (if l ≤ j then 1 else 0) =
        if l ≤ j then ∑ k : Fin m with k ≤ i, M k l else 0 := by
    split_ifs with hl
    · rw [mul_one, Finset.sum_filter]
      exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
    · rw [mul_zero]
  simp_rw [hrow, ← Finset.sum_filter]
  exact Finset.sum_comm

end AuxMatrices

/-! ### 3. Connections Between Checkerboard Matrices -/

section Connection

/-- For any copula `A` on any strict mesh `P × Q`, `M_A = J_mᵀ * S_A * J_n`. -/
theorem massMatrix_eq_JMat_transpose_mul_valMatrix_mul_JMat (A : Copula) {m n : ℕ}
    (P : StrictUnitPartition m) (Q : StrictUnitPartition n) :
    massMatrix A P Q = (JMat m)ᵀ * valMatrix A P Q * JMat n := by
  have hcol (l : Fin n) (i : Fin m) :
      ((JMat m)ᵀ * valMatrix A P Q) i l =
        A (P.pts i.succ) (Q.pts l.succ) - A (P.pts i.castSucc) (Q.pts l.succ) := by
    have hmul : ((JMat m)ᵀ * valMatrix A P Q) i l =
        ((JMat m)ᵀ *ᵥ fun k ↦ valMatrix A P Q k l) i := rfl
    rw [hmul, JMat_transpose_mulVec_apply]
    by_cases hi : 0 < i.1
    · have hi0 : (⟨i.1 - 1, by omega⟩ : Fin m).succ = i.castSucc := Fin.ext (by simp; omega)
      rw [dite_eq_left hi, valMatrix_apply, valMatrix_apply, hi0]
    · have hcast : i.castSucc = 0 := Fin.ext (by simp; omega)
      rw [dite_eq_right hi, sub_zero, valMatrix_apply, hcast, P.pts_zero_eq, A.zero_left, sub_zero]
  ext i j
  rw [massMatrix_apply, Copula.rectVol_def]
  have hrow : (((JMat m)ᵀ * valMatrix A P Q) * JMat n) i j =
      ((JMat n)ᵀ *ᵥ fun l ↦ ((JMat m)ᵀ * valMatrix A P Q) i l) j := by
    rw [Matrix.mul_apply, Matrix.mulVec_apply_eq_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [Matrix.transpose_apply, mul_comm]
  rw [hrow, JMat_transpose_mulVec_apply]
  by_cases hj : 0 < j.1
  · have hj0 : (⟨j.1 - 1, by omega⟩ : Fin n).succ = j.castSucc := Fin.ext (by simp; omega)
    rw [dite_eq_left hj, hcol j i, hcol ⟨j.1 - 1, by omega⟩ i, hj0]
    ring
  · have hcast : j.castSucc = 0 := Fin.ext (by simp; omega)
    rw [dite_eq_right hj, sub_zero, hcol j i, hcast, Q.pts_zero_eq, A.zero_right, A.zero_right]
    ring

/-- Inverse relation `S_A = J_m⁻ᵀ * M_A * J_n⁻¹` valid for any copula `A` on `P × Q`. -/
theorem valMatrix_eq_JInvMat_transpose_mul_massMatrix_mul_JInvMat (A : Copula) {m n : ℕ}
    (P : StrictUnitPartition m) (Q : StrictUnitPartition n) :
    valMatrix A P Q = (JInvMat m)ᵀ * massMatrix A P Q * JInvMat n := by
  rw [massMatrix_eq_JMat_transpose_mul_valMatrix_mul_JMat A P Q, Matrix.mul_assoc]
  conv_lhs =>
    rw [← Matrix.one_mul (valMatrix A P Q), ← Matrix.mul_one (valMatrix A P Q),
      ← JInvMat_transpose_mul_JMat_transpose m, ← JMat_mul_JInvMat n]
  simp only [Matrix.mul_assoc]

/-- For a checkerboard copula `A` on `P × Q`, `M_A = D_P * G_A * D_Q`. -/
theorem massMatrix_eq_diagPieceMat_mul_densityMatrix_mul_diagPieceMat {A : Copula} {m n : ℕ}
    {P : StrictUnitPartition m} {Q : StrictUnitPartition n} (hA : IsCheckerboardOn A P Q) :
    massMatrix A P Q = diagPieceMat P * densityMatrix A P Q * diagPieceMat Q := by
  ext i j
  rw [diagPieceMat_def, diagPieceMat_def, Matrix.mul_diagonal, Matrix.diagonal_mul,
    densityMatrix_apply_of_isCheckerboardOn hA i j]
  have hp := P.pieceLen_ne_zero i
  have hq := Q.pieceLen_ne_zero j
  field_simp [hp, hq]

/-- For a checkerboard copula `A` on `P × Q`, `G_A = D_P⁻¹ * M_A * D_Q⁻¹`. -/
theorem densityMatrix_eq_diagInvPieceMat_mul_massMatrix {A : Copula} {m n : ℕ}
    {P : StrictUnitPartition m} {Q : StrictUnitPartition n} (hA : IsCheckerboardOn A P Q) :
    densityMatrix A P Q = diagInvPieceMat P * massMatrix A P Q * diagInvPieceMat Q := by
  ext i j
  rw [diagInvPieceMat_def, diagInvPieceMat_def, Matrix.mul_diagonal, Matrix.diagonal_mul,
    densityMatrix_apply_of_isCheckerboardOn hA i j, div_eq_mul_inv, mul_inv]
  ring

/-- A checkerboard copula on `P × Q` is uniquely determined by its mass matrix. -/
theorem eq_of_massMatrix_eq {A B : Copula} {m n : ℕ} {P : StrictUnitPartition m}
    {Q : StrictUnitPartition n} (hA : IsCheckerboardOn A P Q) (hB : IsCheckerboardOn B P Q)
    (hM : massMatrix A P Q = massMatrix B P Q) : A = B := by
  ext u v
  rw [hA.apply_eq_sum, hB.apply_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : A.rectVol (P.pts i.castSucc) (P.pts i.succ) (Q.pts j.castSucc) (Q.pts j.succ) =
      B.rectVol (P.pts i.castSucc) (P.pts i.succ) (Q.pts j.castSucc) (Q.pts j.succ) := by
    simpa only [massMatrix_apply] using congrFun₂ hM i j
  rw [hij]

/-- A checkerboard copula on `P × Q` is uniquely determined by its value matrix. -/
theorem eq_of_valMatrix_eq {A B : Copula} {m n : ℕ} {P : StrictUnitPartition m}
    {Q : StrictUnitPartition n} (hA : IsCheckerboardOn A P Q) (hB : IsCheckerboardOn B P Q)
    (hS : valMatrix A P Q = valMatrix B P Q) : A = B := by
  refine eq_of_massMatrix_eq hA hB ?_
  rw [massMatrix_eq_JMat_transpose_mul_valMatrix_mul_JMat,
    massMatrix_eq_JMat_transpose_mul_valMatrix_mul_JMat, hS]

/-- A checkerboard copula on `P × Q` is uniquely determined by its density matrix. -/
theorem eq_of_densityMatrix_eq {A B : Copula} {m n : ℕ} {P : StrictUnitPartition m}
    {Q : StrictUnitPartition n} (hA : IsCheckerboardOn A P Q) (hB : IsCheckerboardOn B P Q)
    (hG : densityMatrix A P Q = densityMatrix B P Q) : A = B := by
  refine eq_of_massMatrix_eq hA hB ?_
  rw [massMatrix_eq_diagPieceMat_mul_densityMatrix_mul_diagPieceMat hA,
    massMatrix_eq_diagPieceMat_mul_densityMatrix_mul_diagPieceMat hB, hG]

end Connection

/-! ### 4. Checkerboard Survival Copulas -/

section Survival

private lemma rectVol_survival (A : Copula) (u₁ u₂ v₁ v₂ : unitInterval) :
    A.survival.rectVol u₁ u₂ v₁ v₂ =
      A.rectVol (unitInterval.symm u₂) (unitInterval.symm u₁)
        (unitInterval.symm v₂) (unitInterval.symm v₁) := by
  simp only [Copula.rectVol_def, Copula.survival_apply]
  ring

/-- For any copula `A`, `M_{\widehat{A}} = P_m * M_A * P_n` on the reversed mesh `P.rev × Q.rev`. -/
theorem massMatrix_survival (A : Copula) {m n : ℕ} (P : StrictUnitPartition m)
    (Q : StrictUnitPartition n) :
    massMatrix A.survival P.rev Q.rev = counterDiagMat m * massMatrix A P Q * counterDiagMat n := by
  ext i j
  rw [mul_counterDiagMat_apply, counterDiagMat_mul_apply, massMatrix_apply, massMatrix_apply,
    rectVol_survival]
  simp only [StrictUnitPartition.pts_rev, Fin.rev_castSucc, Fin.rev_succ, unitInterval.symm_symm]

/-- Every copula `A` satisfies `M_A *ᵥ 1_n = v_P`. -/
theorem massMatrix_mulVec_onesVec (A : Copula) {m n : ℕ} (P : StrictUnitPartition m)
    (Q : StrictUnitPartition n) :
    massMatrix A P Q *ᵥ onesVec n = pieceVec P := by
  ext i
  rw [Matrix.mulVec_apply_eq_sum, pieceVec_apply]
  have hterm (j : Fin n) :
      massMatrix A P Q i j * onesVec n j =
        (A (P.pts i.succ) (Q.pts j.succ) - A (P.pts i.castSucc) (Q.pts j.succ)) -
          (A (P.pts i.succ) (Q.pts j.castSucc) - A (P.pts i.castSucc) (Q.pts j.castSucc)) := by
    rw [onesVec_apply, mul_one, massMatrix_apply, Copula.rectVol_def]; ring
  simp_rw [hterm]
  rw [fin_sum_sub_univ
    (fun q : Fin (n + 1) ↦ A (P.pts i.succ) (Q.pts q) - A (P.pts i.castSucc) (Q.pts q)),
    Q.pts_last_eq, Q.pts_zero_eq, A.one_right, A.one_right, A.zero_right, A.zero_right,
    sub_zero, sub_zero, UnitPartition.pieceLen_apply]

/-- Every copula `A` satisfies `M_Aᵀ *ᵥ 1_m = v_Q`. -/
theorem massMatrix_transpose_mulVec_onesVec (A : Copula) {m n : ℕ} (P : StrictUnitPartition m)
    (Q : StrictUnitPartition n) :
    (massMatrix A P Q)ᵀ *ᵥ onesVec m = pieceVec Q := by
  rw [← massMatrix_swap A P Q]
  exact massMatrix_mulVec_onesVec A.swap Q P

/-- The entries of `massMatrix A P Q` sum to `1` for any copula `A`. -/
theorem sum_massMatrix_eq_one (A : Copula) {m n : ℕ} (P : StrictUnitPartition m)
    (Q : StrictUnitPartition n) :
    ∑ i : Fin m, ∑ j : Fin n, massMatrix A P Q i j = 1 := by
  have hsum (i : Fin m) : (∑ j : Fin n, massMatrix A P Q i j) = P.pieceLen i := by
    simpa only [Matrix.mulVec_apply_eq_sum, onesVec_apply, mul_one, pieceVec_apply] using
      congrFun (massMatrix_mulVec_onesVec A P Q) i
  simp_rw [hsum]
  exact P.sum_pieceLen

/-- The survival copula of a checkerboard copula on `P × Q` is a checkerboard copula on
`P.rev × Q.rev`. -/
theorem IsCheckerboardOn.survival {A : Copula} {m n : ℕ} {P : StrictUnitPartition m}
    {Q : StrictUnitPartition n} (hA : IsCheckerboardOn A P Q) :
    IsCheckerboardOn A.survival P.rev Q.rev := by
  rw [isCheckerboardOn_def]
  ext u v
  rw [checkerboardExtend_apply, checkerboardExtendFun_def]
  have hterm (i : Fin m) (j : Fin n) :
      discreteCellMass (fun p q ↦ A.survival (P.rev.pts p) (Q.rev.pts q)) i j *
          (P.rev.cellCov i u : ℝ) * (Q.rev.cellCov j v : ℝ) =
        massMatrix A P Q i.rev j.rev *
          (1 - (P.cellCov i.rev (unitInterval.symm u) : ℝ)) *
          (1 - (Q.cellCov j.rev (unitInterval.symm v) : ℝ)) := by
    have hmass :
        discreteCellMass (fun p q ↦ A.survival (P.rev.pts p) (Q.rev.pts q)) i j =
          massMatrix A P Q i.rev j.rev := by
      rw [discreteCellMass_def]
      simpa only [Copula.rectVol_def, massMatrix_apply, mul_counterDiagMat_apply,
        counterDiagMat_mul_apply] using congrFun₂ (massMatrix_survival A P Q) i j
    have hcellP : (P.rev.cellCov i u : ℝ) = 1 - (P.cellCov i.rev (unitInterval.symm u) : ℝ) := by
      have h := congrArg Subtype.val (P.cellCov_symm i (unitInterval.symm u))
      simpa only [unitInterval.symm_symm, unitInterval.coe_symm_eq] using h
    have hcellQ : (Q.rev.cellCov j v : ℝ) = 1 - (Q.cellCov j.rev (unitInterval.symm v) : ℝ) := by
      have h := congrArg Subtype.val (Q.cellCov_symm j (unitInterval.symm v))
      simpa only [unitInterval.symm_symm, unitInterval.coe_symm_eq] using h
    rw [hmass, hcellP, hcellQ]
  simp_rw [hterm]
  have hswap :
      (∑ i : Fin m, ∑ j : Fin n,
        massMatrix A P Q i.rev j.rev *
          (1 - (P.cellCov i.rev (unitInterval.symm u) : ℝ)) *
          (1 - (Q.cellCov j.rev (unitInterval.symm v) : ℝ))) =
        ∑ i : Fin m, ∑ j : Fin n,
          massMatrix A P Q i j *
            (1 - (P.cellCov i (unitInterval.symm u) : ℝ)) *
            (1 - (Q.cellCov j (unitInterval.symm v) : ℝ)) := by
    calc
      (∑ i : Fin m, ∑ j : Fin n,
        massMatrix A P Q i.rev j.rev *
          (1 - (P.cellCov i.rev (unitInterval.symm u) : ℝ)) *
          (1 - (Q.cellCov j.rev (unitInterval.symm v) : ℝ))) =
          ∑ i : Fin m, ∑ j : Fin n,
            massMatrix A P Q i j.rev *
              (1 - (P.cellCov i (unitInterval.symm u) : ℝ)) *
              (1 - (Q.cellCov j.rev (unitInterval.symm v) : ℝ)) :=
        Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl
      _ = ∑ i : Fin m, ∑ j : Fin n,
            massMatrix A P Q i j *
              (1 - (P.cellCov i (unitInterval.symm u) : ℝ)) *
              (1 - (Q.cellCov j (unitInterval.symm v) : ℝ)) :=
        Finset.sum_congr rfl fun i _ ↦ Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl
  rw [hswap]
  have hexp :
      (∑ i : Fin m, ∑ j : Fin n,
        massMatrix A P Q i j * (1 - (P.cellCov i (unitInterval.symm u) : ℝ)) *
          (1 - (Q.cellCov j (unitInterval.symm v) : ℝ))) =
        (∑ i : Fin m, ∑ j : Fin n, massMatrix A P Q i j) -
          (∑ i : Fin m, (∑ j : Fin n, massMatrix A P Q i j) *
            (P.cellCov i (unitInterval.symm u) : ℝ)) -
          (∑ j : Fin n, (∑ i : Fin m, massMatrix A P Q i j) *
            (Q.cellCov j (unitInterval.symm v) : ℝ)) +
          (∑ i : Fin m, ∑ j : Fin n,
            massMatrix A P Q i j * (P.cellCov i (unitInterval.symm u) : ℝ) *
              (Q.cellCov j (unitInterval.symm v) : ℝ)) := by
    simp only [Finset.sum_mul, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j i ↦
      massMatrix A P Q i j * (Q.cellCov j (unitInterval.symm v) : ℝ))]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hrow (i : Fin m) : (∑ j : Fin n, massMatrix A P Q i j) = P.pieceLen i := by
    simpa only [Matrix.mulVec_apply_eq_sum, onesVec_apply, mul_one, pieceVec_apply] using
      congrFun (massMatrix_mulVec_onesVec A P Q) i
  have hcol (j : Fin n) : (∑ i : Fin m, massMatrix A P Q i j) = Q.pieceLen j := by
    simpa only [Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply, onesVec_apply, mul_one,
      pieceVec_apply] using congrFun (massMatrix_transpose_mulVec_onesVec A P Q) j
  rw [hexp, sum_massMatrix_eq_one A P Q]
  simp_rw [hrow, hcol]
  simp_rw [massMatrix_apply]
  rw [P.sum_pieceLen_mul_cellCov, Q.sum_pieceLen_mul_cellCov, ← hA.apply_eq_sum,
    Copula.survival_apply, unitInterval.coe_symm_eq, unitInterval.coe_symm_eq]
  ring

/-- For a checkerboard copula `A` on `P × Q`, `G_{\widehat{A}} = P_m * G_A * P_n`. -/
theorem densityMatrix_survival {A : Copula} {m n : ℕ} {P : StrictUnitPartition m}
    {Q : StrictUnitPartition n} (hA : IsCheckerboardOn A P Q) :
    densityMatrix A.survival P.rev Q.rev =
      counterDiagMat m * densityMatrix A P Q * counterDiagMat n := by
  ext i j
  rw [mul_counterDiagMat_apply, counterDiagMat_mul_apply,
    densityMatrix_apply_of_isCheckerboardOn hA.survival i j,
    densityMatrix_apply_of_isCheckerboardOn hA i.rev j.rev,
    strictPartition_pieceLen_rev P i, strictPartition_pieceLen_rev Q j]
  have hmass : massMatrix A.survival P.rev Q.rev i j = massMatrix A P Q i.rev j.rev := by
    simpa only [mul_counterDiagMat_apply, counterDiagMat_mul_apply] using
      congrFun₂ (massMatrix_survival A P Q) i j
  rw [hmass]

/-- Value matrix transformation for survival copulas on `P.rev × Q.rev`:
`S_{\widehat{A}} = J_m⁻ᵀ * P_m * J_mᵀ * S_A * J_n * P_n * J_n⁻¹`. -/
theorem valMatrix_survival (A : Copula) {m n : ℕ} (P : StrictUnitPartition m)
    (Q : StrictUnitPartition n) :
    valMatrix A.survival P.rev Q.rev =
      (JInvMat m)ᵀ * counterDiagMat m * (JMat m)ᵀ * valMatrix A P Q * JMat n *
        counterDiagMat n * JInvMat n := by
  rw [valMatrix_eq_JInvMat_transpose_mul_massMatrix_mul_JInvMat A.survival P.rev Q.rev,
    massMatrix_survival A P Q, massMatrix_eq_JMat_transpose_mul_valMatrix_mul_JMat A P Q]
  simp only [Matrix.mul_assoc]

end Survival

/-! ### 5. Characterization of Checkerboard Matrices -/

section Characterization

/-- Characterization of checkerboard mass matrices. -/
theorem isMassMatrix_iff {m n : ℕ} (P : StrictUnitPartition m) (Q : StrictUnitPartition n)
    (M : Matrix (Fin m) (Fin n) ℝ) :
    (∃ A : Copula, IsCheckerboardOn A P Q ∧ massMatrix A P Q = M) ↔
      (∀ i j, 0 ≤ M i j) ∧ M *ᵥ onesVec n = pieceVec P ∧ Mᵀ *ᵥ onesVec m = pieceVec Q := by
  refine ⟨?_, ?_⟩
  · rintro ⟨A, _, rfl⟩
    exact ⟨massMatrix_nonneg A P Q, massMatrix_mulVec_onesVec A P Q,
      massMatrix_transpose_mulVec_onesVec A P Q⟩
  · rintro ⟨hnn, hrow, hcol⟩
    let Ctilde : Fin (m + 1) → Fin (n + 1) → ℝ :=
      fun p q ↦ ∑ i : Fin m with i.1 < p.1, ∑ j : Fin n with j.1 < q.1, M i j
    have hrow_sum (i : Fin m) : ∑ j : Fin n, M i j = P.pieceLen i := by
      simpa only [Matrix.mulVec_apply_eq_sum, onesVec_apply, mul_one, pieceVec_apply] using
        congrFun hrow i
    have hcol_sum (j : Fin n) : ∑ i : Fin m, M i j = Q.pieceLen j := by
      simpa only [Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply, onesVec_apply, mul_one,
        pieceVec_apply] using congrFun hcol j
    have hcell (i : Fin m) (j : Fin n) :
        Ctilde i.succ j.succ - Ctilde i.succ j.castSucc -
          Ctilde i.castSucc j.succ + Ctilde i.castSucc j.castSucc = M i j := by
      have hi : Finset.univ.filter (fun k : Fin m ↦ k.1 < i.succ.1) =
          insert i (Finset.univ.filter (fun k : Fin m ↦ k.1 < i.castSucc.1)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
        omega
      have hj : Finset.univ.filter (fun l : Fin n ↦ l.1 < j.succ.1) =
          insert j (Finset.univ.filter (fun l : Fin n ↦ l.1 < j.castSucc.1)) := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
        omega
      have hdiff (q : Fin (n + 1)) :
          Ctilde i.succ q - Ctilde i.castSucc q = ∑ l : Fin n with l.1 < q.1, M i l := by
        dsimp only [Ctilde]
        rw [hi, Finset.sum_insert (by simp)]
        ring
      have h1 : Ctilde i.succ j.succ - Ctilde i.castSucc j.succ -
          (Ctilde i.succ j.castSucc - Ctilde i.castSucc j.castSucc) = M i j := by
        rw [hdiff j.succ, hdiff j.castSucc, hj, Finset.sum_insert (by simp)]
        ring
      linarith
    have hC : IsDiscreteCopula P Q Ctilde := by
      rw [isDiscreteCopula_iff]
      have hlast_n (p : Fin (m + 1)) : Ctilde p (Fin.last n) = (P.pts p : ℝ) := by
        dsimp only [Ctilde]
        have hfilt : (Finset.univ.filter fun j : Fin n ↦ j.1 < (Fin.last n).1) = Finset.univ := by
          ext j; simp
        simp_rw [hfilt, hrow_sum]
        exact P.sum_pieceLen_lt p
      have hlast_m (q : Fin (n + 1)) : Ctilde (Fin.last m) q = (Q.pts q : ℝ) := by
        dsimp only [Ctilde]
        have hfilt : (Finset.univ.filter fun i : Fin m ↦ i.1 < (Fin.last m).1) = Finset.univ := by
          ext i; simp
        rw [hfilt]
        have hswap : (∑ i : Fin m, ∑ j : Fin n with j.1 < q.1, M i j) =
            ∑ j : Fin n with j.1 < q.1, ∑ i : Fin m, M i j := Finset.sum_comm
        rw [hswap]
        simp_rw [hcol_sum]
        exact Q.sum_pieceLen_lt q
      refine ⟨fun p q ↦ ⟨?_, ?_⟩, fun p ↦ ?_, fun q ↦ ?_, hlast_n, hlast_m, fun i j ↦ ?_⟩
      · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hnn i j
      · have hle : Ctilde p q ≤ Ctilde p (Fin.last n) := by
          dsimp only [Ctilde]
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
            (fun j hj ↦ ?_) (fun j _ _ ↦ hnn i j)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last]
          exact j.isLt
        exact hle.trans ((hlast_n p).symm ▸ unitInterval.le_one (P.pts p))
      · simp [Ctilde]
      · simp [Ctilde]
      · rw [hcell i j]; exact hnn i j
    refine ⟨checkerboardExtend P Q Ctilde hC, isCheckerboardOn_checkerboardExtend P Q Ctilde hC, ?_⟩
    ext i j
    rw [massMatrix_apply, Copula.rectVol_def, checkerboardExtend_pts, checkerboardExtend_pts,
      checkerboardExtend_pts, checkerboardExtend_pts, hcell i j]

/-- Characterization of checkerboard density matrices. -/
theorem isDensityMatrix_iff {m n : ℕ} (P : StrictUnitPartition m) (Q : StrictUnitPartition n)
    (G : Matrix (Fin m) (Fin n) ℝ) :
    (∃ A : Copula, IsCheckerboardOn A P Q ∧ densityMatrix A P Q = G) ↔
      (∀ i j, 0 ≤ G i j) ∧ G *ᵥ pieceVec Q = onesVec m ∧ Gᵀ *ᵥ pieceVec P = onesVec n := by
  refine ⟨?_, ?_⟩
  · rintro ⟨A, hA, rfl⟩
    have hnn := densityMatrix_nonneg_of_isCheckerboardOn hA
    have hM := massMatrix_eq_diagPieceMat_mul_densityMatrix_mul_diagPieceMat hA
    have hrow : densityMatrix A P Q *ᵥ pieceVec Q = onesVec m := by
      rw [← diagPieceMat_mulVec_onesVec Q]
      have h1 := congrArg (diagInvPieceMat P *ᵥ ·) (massMatrix_mulVec_onesVec A P Q)
      rw [diagInvPieceMat_mulVec_pieceVec, hM, Matrix.mulVec_mulVec,
        ← Matrix.mul_assoc (diagInvPieceMat P), ← Matrix.mul_assoc (diagInvPieceMat P),
        diagInvPieceMat_mul_diagPieceMat, Matrix.one_mul, ← Matrix.mulVec_mulVec] at h1
      exact h1
    have hcol : (densityMatrix A P Q)ᵀ *ᵥ pieceVec P = onesVec n := by
      rw [← diagPieceMat_mulVec_onesVec P]
      have h1 := congrArg (diagInvPieceMat Q *ᵥ ·) (massMatrix_transpose_mulVec_onesVec A P Q)
      rw [diagInvPieceMat_mulVec_pieceVec, hM, Matrix.transpose_mul, Matrix.transpose_mul,
        diagPieceMat_transpose, diagPieceMat_transpose, Matrix.mulVec_mulVec,
        ← Matrix.mul_assoc (diagInvPieceMat Q),
        diagInvPieceMat_mul_diagPieceMat, Matrix.one_mul, ← Matrix.mulVec_mulVec] at h1
      exact h1
    exact ⟨hnn, hrow, hcol⟩
  · rintro ⟨hnn, hrow, hcol⟩
    let M : Matrix (Fin m) (Fin n) ℝ := diagPieceMat P * G * diagPieceMat Q
    have hM_nn (i : Fin m) (j : Fin n) : 0 ≤ M i j := by
      dsimp only [M]
      rw [diagPieceMat_def, diagPieceMat_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
      exact mul_nonneg (mul_nonneg (P.pieceLen_pos i).le (hnn i j)) (Q.pieceLen_pos j).le
    have hM_row : M *ᵥ onesVec n = pieceVec P := by
      dsimp only [M]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        diagPieceMat_mulVec_onesVec, hrow, diagPieceMat_mulVec_onesVec]
    have hM_col : Mᵀ *ᵥ onesVec m = pieceVec Q := by
      dsimp only [M]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, diagPieceMat_transpose,
        diagPieceMat_transpose, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        diagPieceMat_mulVec_onesVec, hcol, diagPieceMat_mulVec_onesVec]
    obtain ⟨A, hA, hMA⟩ := (isMassMatrix_iff P Q M).mpr ⟨hM_nn, hM_row, hM_col⟩
    refine ⟨A, hA, ?_⟩
    rw [densityMatrix_eq_diagInvPieceMat_mul_massMatrix hA, hMA]
    dsimp only [M]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, diagInvPieceMat_mul_diagPieceMat, Matrix.one_mul,
      Matrix.mul_assoc, diagPieceMat_mul_diagInvPieceMat, Matrix.mul_one]

/-- Characterization of checkerboard value matrices. -/
theorem isValMatrix_iff {m n : ℕ} (P : StrictUnitPartition m) (Q : StrictUnitPartition n)
    (S : Matrix (Fin m) (Fin n) ℝ) :
    (∃ A : Copula, IsCheckerboardOn A P Q ∧ valMatrix A P Q = S) ↔
      (∀ i j, 0 ≤ ((JMat m)ᵀ * S * JMat n) i j) ∧
        (∀ i : Fin m, S i ⟨n - 1, Nat.sub_lt Q.pos zero_lt_one⟩ = (P.pts i.succ : ℝ)) ∧
        (∀ j : Fin n, S ⟨m - 1, Nat.sub_lt P.pos zero_lt_one⟩ j = (Q.pts j.succ : ℝ)) := by
  let mLast : Fin m := ⟨m - 1, Nat.sub_lt P.pos zero_lt_one⟩
  let nLast : Fin n := ⟨n - 1, Nat.sub_lt Q.pos zero_lt_one⟩
  have hmLast : mLast.succ = Fin.last m := Fin.ext (by dsimp [mLast]; have := P.pos; omega)
  have hnLast : nLast.succ = Fin.last n := Fin.ext (by dsimp [nLast]; have := Q.pos; omega)
  refine ⟨?_, ?_⟩
  · rintro ⟨A, _, rfl⟩
    refine ⟨?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [← massMatrix_eq_JMat_transpose_mul_valMatrix_mul_JMat]
      exact massMatrix_nonneg A P Q
    · rw [valMatrix_apply, hnLast, Q.pts_last_eq, A.one_right]
    · rw [valMatrix_apply, hmLast, P.pts_last_eq, A.one_left]
  · rintro ⟨hnn, hlast_col, hlast_row⟩
    let M : Matrix (Fin m) (Fin n) ℝ := (JMat m)ᵀ * S * JMat n
    have hSJn : S *ᵥ (JMat n *ᵥ onesVec n) = fun i : Fin m ↦ (P.pts i.succ : ℝ) := by
      ext i
      rw [JMat_mulVec_onesVec, Matrix.mulVec_apply_eq_sum]
      have h0 : ∀ j ∈ (Finset.univ : Finset (Fin n)), j ≠ nLast →
          S i j * (if j.1 + 1 = n then (1 : ℝ) else 0) = 0 := by
        intro j _ hjn
        have hne : ¬ j.1 + 1 = n := fun h ↦ hjn (Fin.ext (by dsimp [nLast]; omega))
        simp [hne]
      rw [Finset.sum_eq_single_of_mem nLast (Finset.mem_univ nLast) h0]
      have hn1 : nLast.1 + 1 = n := by dsimp [nLast]; have := Q.pos; omega
      rw [ite_eq_left hn1, mul_one]
      exact hlast_col i
    have hSTJm : Sᵀ *ᵥ (JMat m *ᵥ onesVec m) = fun j : Fin n ↦ (Q.pts j.succ : ℝ) := by
      ext j
      rw [JMat_mulVec_onesVec, Matrix.mulVec_apply_eq_sum]
      have h0 : ∀ i ∈ (Finset.univ : Finset (Fin m)), i ≠ mLast →
          Sᵀ j i * (if i.1 + 1 = m then (1 : ℝ) else 0) = 0 := by
        intro i _ him
        have hne : ¬ i.1 + 1 = m := fun h ↦ him (Fin.ext (by dsimp [mLast]; omega))
        simp [hne]
      rw [Finset.sum_eq_single_of_mem mLast (Finset.mem_univ mLast) h0]
      have hm1 : mLast.1 + 1 = m := by dsimp [mLast]; have := P.pos; omega
      rw [ite_eq_left hm1, mul_one, Matrix.transpose_apply]
      exact hlast_row j
    have hM_row : M *ᵥ onesVec n = pieceVec P := by
      dsimp only [M]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hSJn,
        JMat_transpose_mulVec_pts_succ]
    have hM_col : Mᵀ *ᵥ onesVec m = pieceVec Q := by
      dsimp only [M]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hSTJm, JMat_transpose_mulVec_pts_succ]
    obtain ⟨A, hA, hMA⟩ := (isMassMatrix_iff P Q M).mpr ⟨hnn, hM_row, hM_col⟩
    refine ⟨A, hA, ?_⟩
    rw [valMatrix_eq_JInvMat_transpose_mul_massMatrix_mul_JInvMat A P Q, hMA]
    dsimp only [M]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, JInvMat_transpose_mul_JMat_transpose,
      Matrix.one_mul, Matrix.mul_assoc, JMat_mul_JInvMat, Matrix.mul_one]

/-- The mass matrix of the independence copula `Copula.indep` on `P × Q` has `(i, j)` entry
`P.pieceLen i * Q.pieceLen j`. -/
theorem massMatrix_indep {m n : ℕ} (P : StrictUnitPartition m) (Q : StrictUnitPartition n) :
    massMatrix Copula.indep P Q = Matrix.of fun i j ↦ P.pieceLen i * Q.pieceLen j := by
  ext i j
  rw [massMatrix_apply, Copula.rectVol_def, Copula.indep_apply, Copula.indep_apply,
    Copula.indep_apply, Copula.indep_apply, Matrix.of_apply, UnitPartition.pieceLen_apply,
    UnitPartition.pieceLen_apply]
  ring

/-- The density matrix of the independence copula `Copula.indep` on any mesh `P × Q` is the
all-ones matrix. -/
theorem densityMatrix_indep {m n : ℕ} (P : StrictUnitPartition m) (Q : StrictUnitPartition n) :
    densityMatrix Copula.indep P Q = Matrix.of fun _ _ ↦ 1 := by
  ext i j
  rw [densityMatrix_apply_of_isCheckerboardOn (isCheckerboardOn_indep P Q) i j, massMatrix_indep,
    Matrix.of_apply, Matrix.of_apply]
  exact div_self (mul_ne_zero (P.pieceLen_ne_zero i) (Q.pieceLen_ne_zero j))

end Characterization

end Papers.arxiv_2610_13846
