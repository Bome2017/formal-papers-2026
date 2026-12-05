module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Yaqubi and Madjid Mirzavaziri,
   "Riordan Arrays and Shifted Hankel Determinants of OEIS A005773", arXiv:2610.00775 (v1,
   2026-09-30), https://arxiv.org/abs/2610.00775. Original paper copyright (c) 2026 Daniel Yaqubi
   and Madjid Mirzavaziri, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.Condensation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2610_00775.ProductionAndPeriodThree

/-!
# Unified Factorization and Closed-Form Shifted Hankel Determinants of OEIS A005773

Unified Cholesky-type factorizations of all shifted infinite Hankel matrices
$H^{(r)} = (a_{i + j + r})_{i, j \ge 0}$ of the OEIS A005773 sequence $(a_n)_{n \ge 0}$, reduction
of their finite principal minors $\Delta_n^{(r)}$ to principal minors of powers of the symmetric
Motzkin-prefix production matrix $P_{\mathcal{MP}}$ and the boundary-corrected matrix
$1 \oplus T$, trigonometric and periodic evaluations for $r \in \{0, 1, 2\}$, higher-shift
Desnanot–Jacobi condensation recurrences, and explicit closed-form formulas for the third and
fourth shifted Hankel determinants $\Delta_n^{(3)}$ and $\Delta_n^{(4)}$ studied in Subsection 2.1
of Yaqubi and Mirzavaziri (`arXiv:2610.00775v1`). All results are proved under standard Lean
axioms.

## Main definitions

- `shiftedHankelInfinite`: infinite $r$-th shifted Hankel matrix
  $H^{(r)} = (a_{i + j + r})_{i, j \ge 0}$ over a commutative ring `R`.
- `shiftedHankelMatrix`: leading $n \times n$ principal submatrix
  $H^{(r)}_n = (a_{i + j + r})_{0 \le i, j < n}$.
- `shiftedHankelDet`: shifted Hankel determinant $\Delta_n^{(r)} = \det H^{(r)}_n$.
- `cornerUnitRowFinite`: rank-$1$ top-left unit matrix $e_0 e_0^T$ in `Matrix.RowFinite ℕ R`.
- `tridiagonalOnesRowFinite`: symmetric all-ones tridiagonal row-finite matrix
  $T = P_{\mathcal{MP}} - e_0 e_0^T$.
- `oneDirectSumInfinite`: infinite block-diagonal matrix $1 \oplus M$ placing $1$ at $(0, 0)$ and
  `M` on positive rows and columns.
- `productionMinorDet`: principal production minor determinant $\delta_n = \det P_n$ of
  $P_{\mathcal{MP}}$.

## Main results

- **Unified infinite Hankel factorizations**:
  `shiftedHankelInfinite_succ`, `shiftedHankelInfinite_of_one_le`,
  `shiftedHankelInfinite_of_one_le_assoc`, `shiftedHankelInfinite_zero`,
  `shiftedHankelInfinite_zero_assoc`.
- **Principal minor reductions and low-shift evaluations ($r = 0, 1, 2$)**:
  `shiftedHankelDet_zero_shift_eq_det_oneDirectSumInfinite`,
  `shiftedHankelDet_zero_shift_of_one_le`, `det_leadPrincipalSubmatrix_tridiagonalOnesRowFinite`,
  `shiftedHankelDet_zero_shift_closed`, `shiftedHankelDet_of_one_le`, `shiftedHankelDet_one`,
  `shiftedHankelDet_two_eq_productionMinorDet`, `productionMinorDet_add_two`,
  `productionMinorDet_sub`, `productionMinorDet_closed`, `productionMinorDet_real_eq_two_mul_cos`,
  `shiftedHankelDet_real_two_eq_two_mul_cos`, `shiftedHankelDet_int_two_ne_zero`.
- **Desnanot–Jacobi higher-shift condensation recurrence**:
  `shiftedHankelDet_add_two_mul`, `shiftedHankelDet_mul_sub_two`.
- **Explicit third shifted Hankel determinant ($r = 3$)**:
  `shiftedHankelDet_three_succ`, `shiftedHankelDet_three_eq_one_add_sum_Icc`,
  `shiftedHankelDet_two_sq`, `shiftedHankelDet_three_eq_card_mod3`, `shiftedHankelDet_three`.
- **Explicit fourth shifted Hankel determinant ($r = 4$)**:
  `shiftedHankelDet_four_dj_recurrence`, `shiftedHankelDet_int_four_unique`,
  `shiftedHankelDet_four_mod_six_system`,
  `shiftedHankelDet_four_mul_six`..`shiftedHankelDet_four_mul_six_add_five`,
  `shiftedHankelDet_four_initial_tuple`, `three_mul_shiftedHankelDet_four`,
  `shiftedHankelDet_rat_four`, `shiftedHankelDet_field_four`, `shiftedHankelDet_algebra_rat_four`.

## Source correspondence

Source:
`Generating_functions_for_I_m_n_,_D_m_n,k_,_and_D_n_n,n_.tex`
(`arXiv:2610.00775v1`, Subsection 2.1 `\label{sec:unified-hankel-factorization}`, lines 676–859):
- Definitions of $H^{(r)}$, $T = P - e_0 e_0^T$, $1 \oplus T$, $\Delta_n^{(r)}$, and $\delta_n$
  (lines 678–686, 716–717, 755): `shiftedHankelInfinite`, `shiftedHankelMatrix`,
  `shiftedHankelDet`, `cornerUnitRowFinite`, `tridiagonalOnesRowFinite`,
  `tridiagonalOnesRowFinite_eq_productionMatrix_sub`, `oneDirectSumInfinite`,
  `det_leadPrincipalSubmatrix_oneDirectSumInfinite_succ`, `productionMinorDet`.
- Theorem 2.27 (`\label{thm:unified-factorization}`, lines 687–712) and Remark 2.28 (lines
  713–715): `shiftedHankelInfinite_zero`, `shiftedHankelInfinite_zero_assoc`,
  `shiftedHankelInfinite_of_one_le`, `shiftedHankelInfinite_of_one_le_assoc`.
- Corollary 2.29 (`\label{cor:unified-hankel-determinants}`, lines 718–732) and $\delta_n$ /
  cosine discussion (lines 755–770): `shiftedHankelDet_zero_shift_eq_det_oneDirectSumInfinite`,
  `shiftedHankelDet_zero_shift_of_one_le`, `det_leadPrincipalSubmatrix_tridiagonalOnesRowFinite`,
  `shiftedHankelDet_zero_shift_closed`, `shiftedHankelDet_of_one_le`, `shiftedHankelDet_one`,
  `shiftedHankelDet_two_eq_productionMinorDet`, `productionMinorDet_zero`,
  `productionMinorDet_one`, `productionMinorDet_add_two`, `productionMinorDet_sub`,
  `productionMinorDet_real_eq_two_mul_cos`, `shiftedHankelDet_real_two_eq_two_mul_cos`.
- Desnanot–Jacobi identity (`\label{eq:desnanot-jacobi}`, lines 772–776) and Lemma 2.31
  (`\label{lem:higher-shift-DJ}`, lines 813–823): `Matrix.det_interiorCore_mul_det`,
  `shiftedHankelDet_add_two_mul`, `shiftedHankelDet_mul_sub_two`.
- Theorem 2.30 (`\label{thm:four-shifts}`, lines 777–812): `shiftedHankelDet_three_zero`,
  `shiftedHankelDet_three_one`, `shiftedHankelDet_three_succ`,
  `shiftedHankelDet_three_eq_one_add_sum_Icc`, `shiftedHankelDet_two_sq`,
  `shiftedHankelDet_three_eq_card_mod3`, `shiftedHankelDet_three`.
- Theorem 2.32 (`\label{thm:D4-explicit}`, lines 824–859): `shiftedHankelDet_four_dj_recurrence`,
  `shiftedHankelDet_int_two_ne_zero`, `shiftedHankelDet_int_four_unique`,
  `shiftedHankelDet_four_mod_six_system`,
  `shiftedHankelDet_four_mul_six`..`shiftedHankelDet_four_mul_six_add_five`,
  `shiftedHankelDet_four_initial_tuple`, `three_mul_shiftedHankelDet_four`,
  `shiftedHankelDet_rat_four`, `shiftedHankelDet_field_four`,
  `shiftedHankelDet_algebra_rat_four`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_00775

open Combinatorics Matrix

/-! ### 1. Shifted Hankel Matrices, Boundary Tridiagonal Matrix, and $1 \oplus M$ -/

/-- Infinite $r$-th shifted Hankel matrix $H^{(r)} = (a_{i + j + r})_{i, j \ge 0}$ of the OEIS
A005773 sequence over a commutative ring `R`. -/
def shiftedHankelInfinite (R : Type*) [CommRing R] (r : ℕ) : Matrix ℕ ℕ R :=
  Matrix.of fun i j ↦ (perfectLatticeCount (i + j + r) : R)

/-- Unfolding formula for `shiftedHankelInfinite`. -/
theorem shiftedHankelInfinite_def (R : Type*) [CommRing R] (r : ℕ) :
    shiftedHankelInfinite R r = Matrix.of fun i j ↦ (perfectLatticeCount (i + j + r) : R) := by
  rfl

/-- Entrywise evaluation of `shiftedHankelInfinite`. -/
@[simp, grind =]
theorem shiftedHankelInfinite_apply (R : Type*) [CommRing R] (r i j : ℕ) :
    shiftedHankelInfinite R r i j = (perfectLatticeCount (i + j + r) : R) := by
  rfl

/-- Symmetry $(H^{(r)})^T = H^{(r)}$ of every shifted infinite Hankel matrix. -/
@[simp]
theorem shiftedHankelInfinite_transpose (R : Type*) [CommRing R] (r : ℕ) :
    (shiftedHankelInfinite R r)ᵀ = shiftedHankelInfinite R r := by
  ext i j; simp [add_comm i j]

/-- Leading $n \times n$ principal submatrix $H^{(r)}_n = (a_{i + j + r})_{0 \le i, j < n}$ of
`shiftedHankelInfinite R r`. -/
def shiftedHankelMatrix (R : Type*) [CommRing R] (r n : ℕ) : Matrix (Fin n) (Fin n) R :=
  (shiftedHankelInfinite R r).leadPrincipalSubmatrix n

/-- Unfolding formula for `shiftedHankelMatrix`. -/
theorem shiftedHankelMatrix_def (R : Type*) [CommRing R] (r n : ℕ) :
    shiftedHankelMatrix R r n = (shiftedHankelInfinite R r).leadPrincipalSubmatrix n := by
  rfl

/-- Entrywise evaluation of `shiftedHankelMatrix`. -/
@[simp, grind =]
theorem shiftedHankelMatrix_apply (R : Type*) [CommRing R] (r n : ℕ) (i j : Fin n) :
    shiftedHankelMatrix R r n i j = (perfectLatticeCount (i.val + j.val + r) : R) := by
  rfl

/-- Symmetry $(H^{(r)}_n)^T = H^{(r)}_n$ of every finite shifted Hankel matrix. -/
@[simp]
theorem shiftedHankelMatrix_transpose (R : Type*) [CommRing R] (r n : ℕ) :
    (shiftedHankelMatrix R r n)ᵀ = shiftedHankelMatrix R r n := by
  ext i j; simp [add_comm i.val j.val]

/-- Ring homomorphisms preserve `shiftedHankelMatrix` under entrywise `Matrix.map`. -/
@[simp]
theorem map_shiftedHankelMatrix {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (r n : ℕ) :
    (shiftedHankelMatrix R r n).map φ = shiftedHankelMatrix S r n := by
  ext i j; simp

/-- Bundled `RingHom.mapMatrix` naturality of `shiftedHankelMatrix`. -/
theorem mapMatrix_shiftedHankelMatrix {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (r n : ℕ) :
    φ.mapMatrix (shiftedHankelMatrix R r n) = shiftedHankelMatrix S r n := by
  simp

/-- The $r$-th shifted Hankel determinant $\Delta_n^{(r)} = \det (a_{i + j + r})_{0 \le i, j < n}$
over a commutative ring `R`. -/
def shiftedHankelDet (R : Type*) [CommRing R] (r n : ℕ) : R :=
  (shiftedHankelMatrix R r n).det

/-- Unfolding formula for `shiftedHankelDet`. -/
theorem shiftedHankelDet_def (R : Type*) [CommRing R] (r n : ℕ) :
    shiftedHankelDet R r n = (shiftedHankelMatrix R r n).det := by
  rfl

/-- Empty-matrix normalization $\Delta_0^{(r)} = 1$ for every shift $r \in \mathbb{N}$. -/
@[simp, grind =]
theorem shiftedHankelDet_zero (R : Type*) [CommRing R] (r : ℕ) :
    shiftedHankelDet R r 0 = 1 := by
  simp [shiftedHankelDet_def]

/-- Order-$1$ evaluation $\Delta_1^{(r)} = a_r$ for every shift $r \in \mathbb{N}$. -/
@[simp]
theorem shiftedHankelDet_one_size (R : Type*) [CommRing R] (r : ℕ) :
    shiftedHankelDet R r 1 = (perfectLatticeCount r : R) := by
  rw [shiftedHankelDet_def, det_fin_one]; simp

/-- Ring homomorphisms preserve `shiftedHankelDet`. -/
@[simp]
theorem map_shiftedHankelDet {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (r n : ℕ) :
    φ (shiftedHankelDet R r n) = shiftedHankelDet S r n := by
  rw [shiftedHankelDet_def, RingHom.map_det, mapMatrix_shiftedHankelMatrix, shiftedHankelDet_def]

/-- Canonical integer cast identity $\Delta_n^{(r)}(R) = (\Delta_n^{(r)}(\mathbb{Z}) : R)$ over
any commutative ring `R`. -/
theorem shiftedHankelDet_eq_intCast (R : Type*) [CommRing R] (r n : ℕ) :
    shiftedHankelDet R r n = (shiftedHankelDet ℤ r n : R) := by
  simpa using (map_shiftedHankelDet (Int.castRingHom R) r n).symm

/-- Rank-$1$ top-left unit matrix $e_0 e_0^T$ in `Matrix.RowFinite ℕ R`, with `(0, 0)`-entry `1`
and `0` elsewhere. -/
noncomputable def cornerUnitRowFinite (R : Type*) [Ring R] : Matrix.RowFinite ℕ R :=
  Matrix.RowFinite.diagonal fun i ↦ if i = 0 then 1 else 0

/-- Unfolding formula for `cornerUnitRowFinite`. -/
theorem cornerUnitRowFinite_def (R : Type*) [Ring R] :
    cornerUnitRowFinite R = Matrix.RowFinite.diagonal fun i ↦ if i = 0 then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `cornerUnitRowFinite`. -/
@[simp, grind =]
theorem cornerUnitRowFinite_apply (R : Type*) [Ring R] (i j : ℕ) :
    (cornerUnitRowFinite R).val i j = if i = 0 ∧ j = 0 then 1 else 0 := by
  rw [cornerUnitRowFinite_def]
  rcases eq_or_ne i j with rfl | hij
  · rw [RowFinite.diagonal_val_apply_same]
    rcases eq_or_ne i 0 with rfl | hi
    · simp
    · simp [hi]
  · rw [RowFinite.diagonal_val_apply_ne _ hij]
    have hnot : ¬(i = 0 ∧ j = 0) := fun h ↦ hij (h.1.trans h.2.symm)
    simp [hnot]

/-- Symmetric all-ones tridiagonal row-finite matrix $T = P_{\mathcal{MP}} - e_0 e_0^T$ over `R`.
-/
noncomputable def tridiagonalOnesRowFinite (R : Type*) [CommRing R] : Matrix.RowFinite ℕ R :=
  (motzkinPrefixRiordan R).productionMatrix - cornerUnitRowFinite R

/-- Unfolding formula for `tridiagonalOnesRowFinite`. -/
theorem tridiagonalOnesRowFinite_def (R : Type*) [CommRing R] :
    tridiagonalOnesRowFinite R =
      (motzkinPrefixRiordan R).productionMatrix - cornerUnitRowFinite R := by
  rfl

/-- Rank-$1$ corner decomposition $T = P_{\mathcal{MP}} - e_0 e_0^T$ in `Matrix.RowFinite ℕ R`. -/
theorem tridiagonalOnesRowFinite_eq_productionMatrix_sub (R : Type*) [CommRing R] :
    tridiagonalOnesRowFinite R =
      (motzkinPrefixRiordan R).productionMatrix - cornerUnitRowFinite R :=
  tridiagonalOnesRowFinite_def R

/-- Entrywise evaluation of `tridiagonalOnesRowFinite`: `1` when $|i - j| \le 1$ and `0`
otherwise. -/
@[simp, grind =]
theorem tridiagonalOnesRowFinite_apply (R : Type*) [CommRing R] (i j : ℕ) :
    (tridiagonalOnesRowFinite R).val i j = if i ≤ j + 1 ∧ j ≤ i + 1 then 1 else 0 := by
  rw [tridiagonalOnesRowFinite_def, RowFinite.sub_val_apply,
    productionMatrix_motzkinPrefixRiordan_apply, cornerUnitRowFinite_apply]
  by_cases h0 : i = 0 ∧ j = 0
  · rcases h0 with ⟨rfl, rfl⟩; norm_num
  · simp [h0]

/-- Symmetry $T^T = T$ of the infinite matrix underlying `tridiagonalOnesRowFinite R`. -/
@[simp]
theorem tridiagonalOnesRowFinite_transpose (R : Type*) [CommRing R] :
    (tridiagonalOnesRowFinite R).valᵀ = (tridiagonalOnesRowFinite R).val := by
  ext i j
  simp only [transpose_apply, tridiagonalOnesRowFinite_apply]
  split_ifs <;> first | rfl | omega

/-- Infinite block-diagonal matrix $1 \oplus M$, placing `1` in the `(0, 0)` corner, `0` along the
remaining entries of row `0` and column `0`, and `M` on positive rows and columns. -/
def oneDirectSumInfinite {R : Type*} [Zero R] [One R] (M : Matrix ℕ ℕ R) : Matrix ℕ ℕ R :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, _ + 1 => 0
    | _ + 1, 0 => 0
    | i + 1, j + 1 => M i j

/-- Unfolding formula for `oneDirectSumInfinite`. -/
theorem oneDirectSumInfinite_def {R : Type*} [Zero R] [One R] (M : Matrix ℕ ℕ R) :
    oneDirectSumInfinite M = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | _ + 1, 0 => 0
      | i + 1, j + 1 => M i j := by
  rfl

/-- Top-left corner `(1 ⊕ M) 0 0 = 1`. -/
@[simp, grind =]
theorem oneDirectSumInfinite_zero_zero {R : Type*} [Zero R] [One R] (M : Matrix ℕ ℕ R) :
    oneDirectSumInfinite M 0 0 = 1 := by rfl

/-- Vanishing along row `0` away from column `0` in `oneDirectSumInfinite M`. -/
@[simp, grind =]
theorem oneDirectSumInfinite_zero_succ {R : Type*} [Zero R] [One R] (M : Matrix ℕ ℕ R) (j : ℕ) :
    oneDirectSumInfinite M 0 (j + 1) = 0 := by rfl

/-- Vanishing along column `0` away from row `0` in `oneDirectSumInfinite M`. -/
@[simp, grind =]
theorem oneDirectSumInfinite_succ_zero {R : Type*} [Zero R] [One R] (M : Matrix ℕ ℕ R) (i : ℕ) :
    oneDirectSumInfinite M (i + 1) 0 = 0 := by rfl

/-- Interior shift `(1 ⊕ M) (i + 1) (j + 1) = M i j`. -/
@[simp, grind =]
theorem oneDirectSumInfinite_succ_succ {R : Type*} [Zero R] [One R] (M : Matrix ℕ ℕ R) (i j : ℕ) :
    oneDirectSumInfinite M (i + 1) (j + 1) = M i j := by rfl

/-- Deleting row `0` and column `0` of `(oneDirectSumInfinite M).leadPrincipalSubmatrix (n + 1)`
yields `M.leadPrincipalSubmatrix n`. -/
@[simp]
theorem submatrix_succ_leadPrincipalSubmatrix_oneDirectSumInfinite {R : Type*} [Zero R] [One R]
    (M : Matrix ℕ ℕ R) (n : ℕ) :
    ((oneDirectSumInfinite M).leadPrincipalSubmatrix (n + 1)).submatrix Fin.succ Fin.succ =
      M.leadPrincipalSubmatrix n := by
  ext i j; rfl

/-- Principal minor reduction $\det((1 \oplus M)_{n + 1}) = \det(M_n)$ for every infinite matrix
`M` over a commutative ring `R`. -/
theorem det_leadPrincipalSubmatrix_oneDirectSumInfinite_succ {R : Type*} [CommRing R]
    (M : Matrix ℕ ℕ R) (n : ℕ) :
    ((oneDirectSumInfinite M).leadPrincipalSubmatrix (n + 1)).det =
      (M.leadPrincipalSubmatrix n).det := by
  rw [det_succ_row_zero, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj0
    obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero hj0
    simp
  · simp

/-- Leading $n \times n$ principal minor determinant $\delta_n = \det P_n$ of the symmetric
Motzkin-prefix production matrix $P_{\mathcal{MP}}$. -/
noncomputable def productionMinorDet (R : Type*) [CommRing R] (n : ℕ) : R :=
  ((motzkinPrefixRiordan R).productionMatrix.val.leadPrincipalSubmatrix n).det

/-- Unfolding formula for `productionMinorDet`. -/
theorem productionMinorDet_def (R : Type*) [CommRing R] (n : ℕ) :
    productionMinorDet R n =
      ((motzkinPrefixRiordan R).productionMatrix.val.leadPrincipalSubmatrix n).det := by
  rfl

/-- Empty principal minor $\delta_0 = 1$. -/
@[simp, grind =]
theorem productionMinorDet_zero (R : Type*) [CommRing R] : productionMinorDet R 0 = 1 := by
  simp [productionMinorDet_def]

/-- Order-$1$ principal minor $\delta_1 = 2$. -/
@[simp]
theorem productionMinorDet_one (R : Type*) [CommRing R] : productionMinorDet R 1 = 2 := by
  rw [productionMinorDet_def, det_fin_one]
  simp [productionMatrix_motzkinPrefixRiordan_apply]

/-- Ring homomorphisms preserve `productionMinorDet`. -/
@[simp]
theorem map_productionMinorDet {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) :
    φ (productionMinorDet R n) = productionMinorDet S n := by
  rw [productionMinorDet_def, productionMinorDet_def, RingHom.map_det]
  congr 1; ext i j
  simp only [RingHom.mapMatrix_apply, map_apply, leadPrincipalSubmatrix_apply,
    productionMatrix_motzkinPrefixRiordan_apply]
  split_ifs <;> first | exact map_ofNat φ 2 | exact map_one φ | exact map_zero φ

/-- Integer cast identity $\delta_n(R) = (\delta_n(\mathbb{Z}) : R)$ over any commutative ring
`R`. -/
theorem productionMinorDet_eq_intCast (R : Type*) [CommRing R] (n : ℕ) :
    productionMinorDet R n = (productionMinorDet ℤ n : R) := by
  simpa using (map_productionMinorDet (Int.castRingHom R) n).symm

/-! ### 2. Unified Factorization of Shifted Infinite Hankel Matrices -/

private theorem motzkinPrefixRiordan_finsumMul_productionMatrix_pow_apply (R : Type*) [CommRing R]
    (s i k : ℕ) :
    ((motzkinPrefixRiordan R).toMatrix.finsumMul
        (((motzkinPrefixRiordan R).productionMatrix ^ s).val)) i k =
      ((motzkinPrefixRiordan R).productionMatrix ^ (i + s)).val 0 k := by
  let D := motzkinPrefixRiordan R
  let P := D.productionMatrix
  have hrow : (fun l : ℕ ↦ D.toMatrix i l * ((P ^ s).val l k)) =
      fun l : ℕ ↦ (P ^ i).val 0 l * (P ^ s).val l k := by
    ext l
    rw [RiordanArray.toMatrix_apply, motzkinPrefixRiordan_entry_eq_productionMatrix_pow]
  rw [finsumMul_apply, hrow, ← RowFinite.mul_val_apply (P ^ i) (P ^ s) 0 k, ← pow_add]

/-- **Unified infinite Hankel factorization for positive shifts ($r = s + 1$):**
$H^{(s + 1)} = (D_{\mathcal{MP}} P_{\mathcal{MP}}^s) D_{\mathcal{MP}}^T$. -/
theorem shiftedHankelInfinite_succ (R : Type*) [CommRing R] (s : ℕ) :
    shiftedHankelInfinite R (s + 1) =
      ((motzkinPrefixRiordan R).toMatrix.finsumMul
        (((motzkinPrefixRiordan R).productionMatrix ^ s).val)).finsumMul
        (motzkinPrefixRiordan R).toMatrixᵀ := by
  let D := motzkinPrefixRiordan R
  let P := D.productionMatrix
  ext i j
  have hsymm : ∀ k : ℕ, (P ^ j).val 0 k = (P ^ j).val k 0 := fun k ↦ by
    have hT := congrArg (fun M : Matrix ℕ ℕ R ↦ M k 0)
      (RowFinite.val_pow_transpose_eq_self
        (productionMatrix_motzkinPrefixRiordan_transpose R) j)
    simpa [transpose_apply] using hT
  have hterm : (fun k : ℕ ↦ (D.toMatrix.finsumMul (P ^ s).val) i k * D.toMatrixᵀ k j) =
      fun k : ℕ ↦ (P ^ (i + s)).val 0 k * (P ^ j).val k 0 := by
    ext k
    rw [motzkinPrefixRiordan_finsumMul_productionMatrix_pow_apply, transpose_apply,
      RiordanArray.toMatrix_apply, motzkinPrefixRiordan_entry_eq_productionMatrix_pow, hsymm k]
  rw [shiftedHankelInfinite_apply, finsumMul_apply, hterm,
    ← RowFinite.mul_val_apply (P ^ (i + s)) (P ^ j) 0 0, ← pow_add,
    productionMatrix_motzkinPrefixRiordan_pow_zero_zero,
    show i + j + (s + 1) = (i + s + j) + 1 by omega, perfectLatticeCount_succ]

/-- **Unified infinite Hankel factorization for $r \ge 1$ (left-associated):**
$H^{(r)} = (D_{\mathcal{MP}} P_{\mathcal{MP}}^{r - 1}) D_{\mathcal{MP}}^T$. -/
theorem shiftedHankelInfinite_of_one_le (R : Type*) [CommRing R] {r : ℕ} (hr : 1 ≤ r) :
    shiftedHankelInfinite R r =
      ((motzkinPrefixRiordan R).toMatrix.finsumMul
        (((motzkinPrefixRiordan R).productionMatrix ^ (r - 1)).val)).finsumMul
        (motzkinPrefixRiordan R).toMatrixᵀ := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
  simpa using shiftedHankelInfinite_succ R s

/-- **Unified infinite Hankel factorization for $r \ge 1$ (right-associated):**
$H^{(r)} = D_{\mathcal{MP}} (P_{\mathcal{MP}}^{r - 1} D_{\mathcal{MP}}^T)$. -/
theorem shiftedHankelInfinite_of_one_le_assoc (R : Type*) [CommRing R] {r : ℕ} (hr : 1 ≤ r) :
    shiftedHankelInfinite R r =
      (motzkinPrefixRiordan R).toMatrix.finsumMul
        ((((motzkinPrefixRiordan R).productionMatrix ^ (r - 1)).val).finsumMul
          (motzkinPrefixRiordan R).toMatrixᵀ) := by
  rw [shiftedHankelInfinite_of_one_le R hr,
    finsumMul_assoc_of_isRowFinite_isColFinite
      (motzkinPrefixRiordan R).isLowerTriangular_toMatrix.isRowFinite'
      (motzkinPrefixRiordan R).isLowerTriangular_toMatrix.transpose_isColFinite]

private theorem perfectLatticeRiordan_finsumMul_oneDirectSum_zero_left (R : Type*) [CommRing R]
    (M : Matrix ℕ ℕ R) (k : ℕ) :
    ((perfectLatticeRiordan R).toMatrix.finsumMul (oneDirectSumInfinite M)) 0 k =
      if k = 0 then 1 else 0 := by
  rw [finsumMul_apply_eq_sum_finset_left _ _ 0 k (s := {0})]
  · rw [Finset.sum_singleton, RiordanArray.toMatrix_apply, perfectLatticeRiordan_entry_diag,
      one_mul]
    cases k <;> rfl
  · intro l hl
    rw [Finset.mem_singleton]
    by_contra hl0
    exact hl ((perfectLatticeRiordan R).entry_eq_zero_of_lt (Nat.pos_of_ne_zero hl0))

private theorem perfectLatticeRiordan_finsumMul_oneDirectSum_succ_zero (R : Type*) [CommRing R]
    (M : Matrix ℕ ℕ R) (i : ℕ) :
    ((perfectLatticeRiordan R).toMatrix.finsumMul (oneDirectSumInfinite M)) (i + 1) 0 =
      (motzkinPrefixRiordan R).entry i 0 := by
  rw [finsumMul_apply_eq_sum_finset_right _ _ (i + 1) 0 (s := {0})]
  · rw [Finset.sum_singleton, RiordanArray.toMatrix_apply, oneDirectSumInfinite_zero_zero,
      mul_one, perfectLatticeRiordan_entry_succ_zero]
  · intro l hl
    rw [Finset.mem_singleton]
    cases l with
    | zero => rfl
    | succ l' => exact absurd (oneDirectSumInfinite_succ_zero M l') hl

private theorem perfectLatticeRiordan_finsumMul_oneDirectSum_succ_succ (R : Type*) [CommRing R]
    (M : Matrix ℕ ℕ R) (i k : ℕ) :
    ((perfectLatticeRiordan R).toMatrix.finsumMul (oneDirectSumInfinite M)) (i + 1) (k + 1) =
      ((motzkinPrefixRiordan R).toMatrix.finsumMul M) i k := by
  rw [finsumMul_apply_eq_sum_finset_left _ _ (i + 1) (k + 1) (s := Finset.range (i + 2)),
    finsumMul_apply_eq_sum_finset_left _ _ i k (s := Finset.range (i + 1))]
  · rw [Finset.sum_range_succ']
    simp only [RiordanArray.toMatrix_apply, oneDirectSumInfinite_zero_succ, mul_zero, add_zero,
      perfectLatticeRiordan_entry_succ_succ, oneDirectSumInfinite_succ_succ]
  · intro l hl; rw [Finset.mem_range]; by_contra hli
    exact hl ((motzkinPrefixRiordan R).entry_eq_zero_of_lt (by omega))
  · intro l hl; rw [Finset.mem_range]; by_contra hli
    exact hl ((perfectLatticeRiordan R).entry_eq_zero_of_lt (by omega))

/-- **Unified infinite Hankel factorization for $r = 0$ (left-associated):**
$H^{(0)} = (\widehat{D} (1 \oplus T)) \widehat{D}^T$, where $T = P_{\mathcal{MP}} - e_0 e_0^T$. -/
theorem shiftedHankelInfinite_zero (R : Type*) [CommRing R] :
    shiftedHankelInfinite R 0 =
      ((perfectLatticeRiordan R).toMatrix.finsumMul
        (oneDirectSumInfinite (tridiagonalOnesRowFinite R).val)).finsumMul
        (perfectLatticeRiordan R).toMatrixᵀ := by
  let Dhat := perfectLatticeRiordan R
  let D := motzkinPrefixRiordan R
  let P := D.productionMatrix
  let T := tridiagonalOnesRowFinite R
  ext i j
  cases i with
  | zero =>
    rw [shiftedHankelInfinite_apply, zero_add, add_zero,
      finsumMul_apply_eq_sum_finset_left _ _ 0 j (s := {0})]
    · rw [Finset.sum_singleton, perfectLatticeRiordan_finsumMul_oneDirectSum_zero_left]
      simp
    · intro k hk; rw [Finset.mem_singleton]; by_contra hk0
      rw [perfectLatticeRiordan_finsumMul_oneDirectSum_zero_left,
        ite_eq_right_iff.mpr fun h ↦ absurd h hk0] at hk
      exact hk rfl
  | succ i' =>
    cases j with
    | zero =>
      rw [shiftedHankelInfinite_apply, add_zero, add_zero, perfectLatticeCount_succ,
        finsumMul_apply_eq_sum_finset_right _ _ (i' + 1) 0 (s := {0})]
      · rw [Finset.sum_singleton, perfectLatticeRiordan_finsumMul_oneDirectSum_succ_zero,
          transpose_apply, RiordanArray.toMatrix_apply, perfectLatticeRiordan_entry_diag,
          mul_one, motzkinPrefixRiordan_entry_zero_right]
      · intro k hk; rw [Finset.mem_singleton]; by_contra hk0
        rw [transpose_apply, RiordanArray.toMatrix_apply] at hk
        exact hk (Dhat.entry_eq_zero_of_lt (Nat.pos_of_ne_zero hk0))
    | succ j' =>
      rw [finsumMul_apply_eq_sum_finset_right _ _ (i' + 1) (j' + 1) (s := Finset.range (j' + 2))]
      · rw [Finset.sum_range_succ', perfectLatticeRiordan_finsumMul_oneDirectSum_succ_zero,
          transpose_apply, RiordanArray.toMatrix_apply, perfectLatticeRiordan_entry_succ_zero]
        have hsum :
            (∑ k ∈ Finset.range (j' + 1),
              (Dhat.toMatrix.finsumMul (oneDirectSumInfinite T.val)) (i' + 1) (k + 1) *
                Dhat.toMatrixᵀ (k + 1) (j' + 1)) +
              D.entry i' 0 * D.entry j' 0 =
            ∑ k ∈ Finset.range (j' + 1),
              (D.toMatrix.finsumMul P.val) i' k * D.toMatrixᵀ k j' := by
          have hcorner : ∀ k : ℕ,
              (D.toMatrix.finsumMul P.val) i' k =
                (D.toMatrix.finsumMul T.val) i' k +
                  if k = 0 then D.entry i' 0 else 0 := fun k ↦ by
            rw [finsumMul_apply_eq_sum_finset_left _ _ i' k (s := Finset.range (i' + 1)),
              finsumMul_apply_eq_sum_finset_left _ _ i' k (s := Finset.range (i' + 1))]
            · have hPeq : P = T + cornerUnitRowFinite R := by
                dsimp only [P, D, T]
                rw [tridiagonalOnesRowFinite_def, sub_add_cancel]
              have hsplit :
                  ∑ l ∈ Finset.range (i' + 1), D.toMatrix i' l * P.val l k =
                    (∑ l ∈ Finset.range (i' + 1), D.toMatrix i' l * T.val l k) +
                      ∑ l ∈ Finset.range (i' + 1),
                        D.toMatrix i' l * (cornerUnitRowFinite R).val l k := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun l _ ↦ ?_
                rw [hPeq, RowFinite.add_val, Matrix.add_apply, mul_add]
              rw [hsplit]; congr 1; rw [Finset.sum_range_succ']
              have htail : ∑ l ∈ Finset.range i',
                  D.toMatrix i' (l + 1) * (cornerUnitRowFinite R).val (l + 1) k = 0 :=
                Finset.sum_eq_zero fun l _ ↦ by simp
              rw [htail, zero_add, RiordanArray.toMatrix_apply, cornerUnitRowFinite_apply]
              rcases eq_or_ne k 0 with rfl | hk0
              · simp
              · simp [hk0]
            · intro l hl; rw [Finset.mem_range]; by_contra hli
              exact hl (D.entry_eq_zero_of_lt (by omega))
            · intro l hl; rw [Finset.mem_range]; by_contra hli
              exact hl (D.entry_eq_zero_of_lt (by omega))
          have hstep :
              ∑ k ∈ Finset.range (j' + 1),
                (D.toMatrix.finsumMul P.val) i' k * D.toMatrixᵀ k j' =
              (∑ k ∈ Finset.range (j' + 1),
                (D.toMatrix.finsumMul T.val) i' k * D.toMatrixᵀ k j') +
                D.entry i' 0 * D.entry j' 0 := by
            simp_rw [hcorner, add_mul, Finset.sum_add_distrib]; congr 1
            rw [Finset.sum_range_succ']
            have htail : ∑ k ∈ Finset.range j',
                (if k + 1 = 0 then D.entry i' 0 else 0) * D.toMatrixᵀ (k + 1) j' = 0 :=
              Finset.sum_eq_zero fun _ _ ↦ by simp
            rw [htail, zero_add]; simp
          rw [hstep]; congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp only [Dhat, D]
          rw [perfectLatticeRiordan_finsumMul_oneDirectSum_succ_succ]
          simp [transpose_apply, RiordanArray.toMatrix_apply]
        rw [hsum, ← finsumMul_apply_eq_sum_finset_right (D.toMatrix.finsumMul P.val)
          D.toMatrixᵀ i' j' (s := Finset.range (j' + 1))]
        · have h2 := congrArg (fun M : Matrix ℕ ℕ R ↦ M i' j') (shiftedHankelInfinite_succ R 1)
          rw [pow_one] at h2
          rw [← h2, shiftedHankelInfinite_apply, shiftedHankelInfinite_apply,
            show i' + 1 + (j' + 1) + 0 = i' + j' + 2 by omega]
        · intro k hk; rw [Finset.mem_range]
          rw [transpose_apply, RiordanArray.toMatrix_apply] at hk
          by_contra hkj; exact hk (D.entry_eq_zero_of_lt (by omega))
      · intro k hk; rw [Finset.mem_range]
        rw [transpose_apply, RiordanArray.toMatrix_apply] at hk
        by_contra hkj; exact hk (Dhat.entry_eq_zero_of_lt (by omega))

/-- **Unified infinite Hankel factorization for $r = 0$ (right-associated):**
$H^{(0)} = \widehat{D} ((1 \oplus T) \widehat{D}^T)$. -/
theorem shiftedHankelInfinite_zero_assoc (R : Type*) [CommRing R] :
    shiftedHankelInfinite R 0 =
      (perfectLatticeRiordan R).toMatrix.finsumMul
        ((oneDirectSumInfinite (tridiagonalOnesRowFinite R).val).finsumMul
          (perfectLatticeRiordan R).toMatrixᵀ) := by
  rw [shiftedHankelInfinite_zero R,
    finsumMul_assoc_of_isRowFinite_isColFinite
      (perfectLatticeRiordan R).isLowerTriangular_toMatrix.isRowFinite'
      (perfectLatticeRiordan R).isLowerTriangular_toMatrix.transpose_isColFinite]

/-! ### 3. Principal Minor Reductions, Period-6 Minors, and the Cosine Formula -/

private theorem det_leadPrincipalSubmatrix_motzkinPrefixRiordan (R : Type*) [CommRing R] (n : ℕ) :
    ((motzkinPrefixRiordan R).toMatrix.leadPrincipalSubmatrix n).det = 1 := by
  rw [(motzkinPrefixRiordan R).isLowerTriangular_toMatrix.det_leadPrincipalSubmatrix n]
  exact Finset.prod_eq_one fun i _ ↦ motzkinPrefixRiordan_entry_diag R i.val

private theorem det_leadPrincipalSubmatrix_perfectLatticeRiordan (R : Type*) [CommRing R] (n : ℕ) :
    ((perfectLatticeRiordan R).toMatrix.leadPrincipalSubmatrix n).det = 1 := by
  rw [(perfectLatticeRiordan R).isLowerTriangular_toMatrix.det_leadPrincipalSubmatrix n]
  exact Finset.prod_eq_one fun i _ ↦ perfectLatticeRiordan_entry_diag R i.val

/-- Finite principal submatrix factorization
$H^{(0)}_n = \widehat{D}_n (1 \oplus T)_n \widehat{D}_n^T$ for every $n \in \mathbb{N}$. -/
theorem shiftedHankelMatrix_zero_eq_mul (R : Type*) [CommRing R] (n : ℕ) :
    shiftedHankelMatrix R 0 n =
      (perfectLatticeRiordan R).toMatrix.leadPrincipalSubmatrix n *
        (oneDirectSumInfinite (tridiagonalOnesRowFinite R).val).leadPrincipalSubmatrix n *
        ((perfectLatticeRiordan R).toMatrix.leadPrincipalSubmatrix n)ᵀ := by
  rw [shiftedHankelMatrix_def, shiftedHankelInfinite_zero R]
  exact
    (perfectLatticeRiordan R).isLowerTriangular_toMatrix.finsumMul_transpose_leadPrincipalSubmatrix
      (oneDirectSumInfinite (tridiagonalOnesRowFinite R).val) n

/-- Finite principal submatrix factorization
$H^{(r)}_n = D_{\mathcal{MP}, n} (P_{\mathcal{MP}}^{r - 1})_n D_{\mathcal{MP}, n}^T$ for
$r \ge 1$. -/
theorem shiftedHankelMatrix_of_one_le_eq_mul (R : Type*) [CommRing R] {r : ℕ} (hr : 1 ≤ r)
    (n : ℕ) :
    shiftedHankelMatrix R r n =
      (motzkinPrefixRiordan R).toMatrix.leadPrincipalSubmatrix n *
        ((motzkinPrefixRiordan R).productionMatrix ^ (r - 1)).val.leadPrincipalSubmatrix n *
        ((motzkinPrefixRiordan R).toMatrix.leadPrincipalSubmatrix n)ᵀ := by
  rw [shiftedHankelMatrix_def, shiftedHankelInfinite_of_one_le R hr]
  exact
    (motzkinPrefixRiordan R).isLowerTriangular_toMatrix.finsumMul_transpose_leadPrincipalSubmatrix
      ((motzkinPrefixRiordan R).productionMatrix ^ (r - 1)).val n

/-- Unshifted Hankel determinant reduction $\Delta_n^{(0)} = \det((1 \oplus T)_n)$ valid for every
$n \in \mathbb{N}$ (including $n = 0$). -/
theorem shiftedHankelDet_zero_shift_eq_det_oneDirectSumInfinite (R : Type*) [CommRing R] (n : ℕ) :
    shiftedHankelDet R 0 n =
      ((oneDirectSumInfinite (tridiagonalOnesRowFinite R).val).leadPrincipalSubmatrix n).det :=
  by
  rw [shiftedHankelDet_def, shiftedHankelMatrix_zero_eq_mul R n, det_mul, det_mul, det_transpose,
    det_leadPrincipalSubmatrix_perfectLatticeRiordan, one_mul, mul_one]

/-- Successor reduction $\Delta_{n + 1}^{(0)} = \det T_n$ for every $n \in \mathbb{N}$. -/
theorem shiftedHankelDet_zero_shift_succ (R : Type*) [CommRing R] (n : ℕ) :
    shiftedHankelDet R 0 (n + 1) =
      ((tridiagonalOnesRowFinite R).val.leadPrincipalSubmatrix n).det := by
  rw [shiftedHankelDet_zero_shift_eq_det_oneDirectSumInfinite,
    det_leadPrincipalSubmatrix_oneDirectSumInfinite_succ]

/-- **Unshifted Hankel determinant reduction ($n \ge 1$):** $\Delta_n^{(0)} = \det T_{n - 1}$. -/
theorem shiftedHankelDet_zero_shift_of_one_le (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    shiftedHankelDet R 0 n =
      ((tridiagonalOnesRowFinite R).val.leadPrincipalSubmatrix (n - 1)).det := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using shiftedHankelDet_zero_shift_succ R m

/-- **Shifted Hankel determinant reduction ($r \ge 1$):**
$\Delta_n^{(r)} = \det((P_{\mathcal{MP}}^{r - 1})_n)$ for all $n \in \mathbb{N}$. -/
theorem shiftedHankelDet_of_one_le (R : Type*) [CommRing R] {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    shiftedHankelDet R r n =
      (((motzkinPrefixRiordan R).productionMatrix ^ (r - 1)).val.leadPrincipalSubmatrix n).det :=
  by
  rw [shiftedHankelDet_def, shiftedHankelMatrix_of_one_le_eq_mul R hr n, det_mul, det_mul,
    det_transpose, det_leadPrincipalSubmatrix_motzkinPrefixRiordan, one_mul, mul_one]

/-- **First shifted Hankel determinant ($r = 1$):** $\Delta_n^{(1)} = 1$ for every
$n \in \mathbb{N}$. -/
@[simp]
theorem shiftedHankelDet_one (R : Type*) [CommRing R] (n : ℕ) : shiftedHankelDet R 1 n = 1 := by
  rw [shiftedHankelDet_of_one_le R le_rfl n, Nat.sub_self, pow_zero, RowFinite.val_one,
    leadPrincipalSubmatrix_one, det_one]

/-- **Second shifted Hankel determinant ($r = 2$):** $\Delta_n^{(2)} = \delta_n = \det P_n$ for
every $n \in \mathbb{N}$. -/
theorem shiftedHankelDet_two_eq_productionMinorDet (R : Type*) [CommRing R] (n : ℕ) :
    shiftedHankelDet R 2 n = productionMinorDet R n := by
  rw [shiftedHankelDet_of_one_le R (by decide : 1 ≤ 2) n, show 2 - 1 = 1 by rfl, pow_one,
    productionMinorDet_def]

/-- Every leading principal submatrix of $P_{\mathcal{MP}}$ satisfies `Matrix.IsTridiagonal`. -/
theorem isTridiagonal_leadPrincipalSubmatrix_productionMatrix_motzkinPrefix (R : Type*) [CommRing R]
    (n : ℕ) :
    ((motzkinPrefixRiordan R).productionMatrix.val.leadPrincipalSubmatrix n).IsTridiagonal := by
  intro i j hij
  simp only [leadPrincipalSubmatrix_apply, productionMatrix_motzkinPrefixRiordan_apply]
  split_ifs <;> first | rfl | omega

/-- Every leading principal submatrix of `tridiagonalOnesRowFinite R` satisfies
`Matrix.IsTridiagonal`. -/
theorem isTridiagonal_leadPrincipalSubmatrix_tridiagonalOnesRowFinite (R : Type*) [CommRing R]
    (n : ℕ) :
    ((tridiagonalOnesRowFinite R).val.leadPrincipalSubmatrix n).IsTridiagonal := by
  intro i j hij
  simp only [leadPrincipalSubmatrix_apply, tridiagonalOnesRowFinite_apply]
  split_ifs <;> first | rfl | omega

private theorem det_leadPrincipalSubmatrix_tridiagonal_add_two {R : Type*} [CommRing R]
    (B : Matrix ℕ ℕ R) (hB : ∀ i j : ℕ, (i + 1 < j ∨ j + 1 < i) → B i j = 0) (n : ℕ) :
    (B.leadPrincipalSubmatrix (n + 2)).det =
      B (n + 1) (n + 1) * (B.leadPrincipalSubmatrix (n + 1)).det -
        B (n + 1) n * B n (n + 1) * (B.leadPrincipalSubmatrix n).det := by
  let A := B.leadPrincipalSubmatrix (n + 2)
  let j₁ : Fin (n + 2) := Fin.last (n + 1)
  let j₀ : Fin (n + 2) := (Fin.last n).castSucc
  have hjne : j₀ ≠ j₁ := fun h ↦ by have hv := congrArg Fin.val h; simp [j₀, j₁] at hv
  rw [show (B.leadPrincipalSubmatrix (n + 2)).det = A.det by rfl, det_succ_row A j₁]
  have hsum :
      (∑ j : Fin (n + 2), (-1 : R) ^ (j₁.val + j.val) * A j₁ j *
        (A.submatrix j₁.succAbove j.succAbove).det) =
      ((-1 : R) ^ (j₁.val + j₁.val) * A j₁ j₁ * (A.submatrix j₁.succAbove j₁.succAbove).det) +
      ((-1 : R) ^ (j₁.val + j₀.val) * A j₁ j₀ * (A.submatrix j₁.succAbove j₀.succAbove).det) := by
    refine (Finset.sum_subset (Finset.subset_univ ({j₁, j₀} : Finset (Fin (n + 2))))
      fun j _ hj ↦ ?_).symm.trans (Finset.sum_pair hjne.symm)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have hjlt : j.val + 1 < n + 1 := by
      have h1 : j.val ≠ n + 1 := fun h ↦ hj.1 (Fin.ext (by simpa [j₁] using h))
      have h0 : j.val ≠ n := fun h ↦ hj.2 (Fin.ext (by simpa [j₀] using h))
      omega
    rw [show A j₁ j = 0 from hB (n + 1) j.val (Or.inr hjlt), mul_zero, zero_mul]
  rw [hsum]
  have hsign1 : (-1 : R) ^ (j₁.val + j₁.val) = 1 := by
    simp only [j₁, Fin.val_last]
    rw [show n + 1 + (n + 1) = 2 * (n + 1) by omega, pow_mul]; norm_num
  have hsign0 : (-1 : R) ^ (j₁.val + j₀.val) = -1 := by
    simp only [j₁, j₀, Fin.val_last, Fin.val_castSucc]
    rw [show n + 1 + n = 2 * n + 1 by omega, pow_add, pow_mul]; norm_num
  have hsub1 : A.submatrix j₁.succAbove j₁.succAbove = B.leadPrincipalSubmatrix (n + 1) := by
    ext r s; simp [A, j₁, Fin.succAbove_last, leadPrincipalSubmatrix_apply]
  let C : Matrix (Fin (n + 1)) (Fin (n + 1)) R := A.submatrix j₁.succAbove j₀.succAbove
  have hsucc_last : j₀.succAbove (Fin.last n) = Fin.last (n + 1) := by
    rw [Fin.succAbove, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (by simp [j₀])]
    rfl
  have hdetC : C.det = B n (n + 1) * (B.leadPrincipalSubmatrix n).det := by
    rw [det_succ_column C (Fin.last n), Finset.sum_eq_single (Fin.last n)]
    · have hsignC : (-1 : R) ^ ((Fin.last n : Fin (n + 1)).val + (Fin.last n : Fin (n + 1)).val) =
          1 := by
        simp only [Fin.val_last]; rw [show n + n = 2 * n by omega, pow_mul]; norm_num
      have hentryC : C (Fin.last n) (Fin.last n) = B n (n + 1) := by
        simp [C, A, j₁, Fin.succAbove_last, hsucc_last, leadPrincipalSubmatrix_apply]
      have hsubC : C.submatrix (Fin.last n).succAbove (Fin.last n).succAbove =
          B.leadPrincipalSubmatrix n := by
        ext r s
        have hsucc_s : j₀.succAbove s.castSucc = s.castSucc.castSucc := by
          rw [Fin.succAbove, ite_eq_left_iff.mpr]
          intro hnot; exact absurd (by simp [j₀, Fin.lt_def, s.isLt]) hnot
        simp only [C, A, submatrix_apply, j₁, Fin.succAbove_last, hsucc_s,
          leadPrincipalSubmatrix_apply, Fin.val_castSucc]
      rw [hsignC, one_mul, hentryC, hsubC]
    · intro i _ hi
      have hilt : i.val < n := by
        have hne : i.val ≠ n := fun h ↦ hi (Fin.ext (by simpa using h))
        omega
      have hC0 : C i (Fin.last n) = 0 := by
        simp only [C, A, submatrix_apply, j₁, Fin.succAbove_last, hsucc_last,
          leadPrincipalSubmatrix_apply, Fin.val_castSucc, Fin.val_last]
        exact hB i.val (n + 1) (Or.inl (by omega))
      rw [hC0, mul_zero, zero_mul]
    · simp
  rw [hsign1, hsign0, hsub1, show (A.submatrix j₁.succAbove j₀.succAbove).det = C.det by rfl,
    hdetC]
  simp only [A, j₁, j₀, leadPrincipalSubmatrix_apply, Fin.val_last, Fin.val_castSucc]
  ring

private theorem periodSix_of_add_two {R : Type*} [CommRing R] (u : ℕ → R)
    (hrec : ∀ k : ℕ, u (k + 2) = u (k + 1) - u k) (m : ℕ) :
    u m = u (m % 6) := by
  have hper : ∀ k : ℕ, u (k + 6) = u k := fun k ↦ by
    have h2 := hrec k; have h3 := hrec (k + 1); have h4 := hrec (k + 2)
    have h5 := hrec (k + 3); have h6 := hrec (k + 4)
    rw [show k + 4 + 2 = k + 6 by omega, show k + 4 + 1 = k + 5 by omega] at h6
    rw [show k + 3 + 2 = k + 5 by omega, show k + 3 + 1 = k + 4 by omega] at h5
    rw [show k + 2 + 2 = k + 4 by omega, show k + 2 + 1 = k + 3 by omega] at h4
    rw [show k + 1 + 2 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega] at h3
    rw [h6, h5, h4, h3, h2]; ring
  conv_lhs => rw [← Nat.div_add_mod m 6]
  induction m / 6 with
  | zero => simp
  | succ q ih => rw [show 6 * (q + 1) + m % 6 = (6 * q + m % 6) + 6 by omega, hper, ih]

/-- **Three-term recurrence for $\delta_n = \det P_n$ (shift-free form):**
$\delta_{n + 2} = \delta_{n + 1} - \delta_n$ for all $n \in \mathbb{N}$. -/
theorem productionMinorDet_add_two (R : Type*) [CommRing R] (n : ℕ) :
    productionMinorDet R (n + 2) = productionMinorDet R (n + 1) - productionMinorDet R n := by
  simp only [productionMinorDet_def]
  rw [det_leadPrincipalSubmatrix_tridiagonal_add_two
    (motzkinPrefixRiordan R).productionMatrix.val]
  · have h11 : (motzkinPrefixRiordan R).productionMatrix.val (n + 1) (n + 1) = 1 := by
      simp [productionMatrix_motzkinPrefixRiordan_apply]
    have h10 : (motzkinPrefixRiordan R).productionMatrix.val (n + 1) n = 1 := by
      simp [productionMatrix_motzkinPrefixRiordan_apply, show n ≤ n + 2 by omega]
    have h01 : (motzkinPrefixRiordan R).productionMatrix.val n (n + 1) = 1 := by
      simp [productionMatrix_motzkinPrefixRiordan_apply, show n ≤ n + 2 by omega]
    rw [h11, h10, h01]; ring
  · intro i j hij
    rw [productionMatrix_motzkinPrefixRiordan_apply]
    split_ifs <;> first | rfl | omega

/-- **Three-term recurrence for $\delta_n = \det P_n$ ($n \ge 2$ form):**
$\delta_n = \delta_{n - 1} - \delta_{n - 2}$ for all $n \ge 2$. -/
theorem productionMinorDet_sub (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    productionMinorDet R n = productionMinorDet R (n - 1) - productionMinorDet R (n - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using productionMinorDet_add_two R m

/-- Period-$6$ periodicity $\delta_{n + 6} = \delta_n$ of `productionMinorDet`. -/
@[simp]
theorem productionMinorDet_add_six (R : Type*) [CommRing R] (n : ℕ) :
    productionMinorDet R (n + 6) = productionMinorDet R n := by
  rw [periodSix_of_add_two (productionMinorDet R) (productionMinorDet_add_two R) (n + 6),
    periodSix_of_add_two (productionMinorDet R) (productionMinorDet_add_two R) n,
    Nat.add_mod_right]

/-- Period-$6$ closed-form evaluation of $\delta_n = \det P_n$: $(1, 2, 1, -1, -2, -1)$ for
$n \equiv 0, 1, 2, 3, 4, 5 \pmod 6$. -/
theorem productionMinorDet_closed (R : Type*) [CommRing R] (n : ℕ) :
    productionMinorDet R n =
      if n % 6 = 0 then 1
      else if n % 6 = 1 then 2
      else if n % 6 = 2 then 1
      else if n % 6 = 3 then -1
      else if n % 6 = 4 then -2
      else -1 := by
  rw [periodSix_of_add_two (productionMinorDet R) (productionMinorDet_add_two R) n]
  have h2 : productionMinorDet R 2 = 1 := by
    rw [show (2 : ℕ) = 0 + 2 by rfl, productionMinorDet_add_two, productionMinorDet_one,
      productionMinorDet_zero]; norm_num
  have h3 : productionMinorDet R 3 = -1 := by
    rw [show (3 : ℕ) = 1 + 2 by rfl, productionMinorDet_add_two, h2, productionMinorDet_one]; ring
  have h4 : productionMinorDet R 4 = -2 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, productionMinorDet_add_two, h3, h2]; ring
  have h5 : productionMinorDet R 5 = -1 := by
    rw [show (5 : ℕ) = 3 + 2 by rfl, productionMinorDet_add_two, h4, h3]; ring
  rcases (show n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 by omega)
    with h | h | h | h | h | h <;> simp [h, h2, h3, h4, h5]

/-- Period-$6$ closed-form evaluation of $\Delta_n^{(2)}$ over any commutative ring `R`. -/
theorem shiftedHankelDet_two_closed (R : Type*) [CommRing R] (n : ℕ) :
    shiftedHankelDet R 2 n =
      if n % 6 = 0 then 1
      else if n % 6 = 1 then 2
      else if n % 6 = 2 then 1
      else if n % 6 = 3 then -1
      else if n % 6 = 4 then -2
      else -1 := by
  rw [shiftedHankelDet_two_eq_productionMinorDet, productionMinorDet_closed]

/-- **Cosine formula for $\delta_n = \det P_n$ over $\mathbb{R}$:**
$\delta_n = 2 \cos\left(\frac{(n - 1)\pi}{3}\right)$ for every $n \in \mathbb{N}$. -/
theorem productionMinorDet_real_eq_two_mul_cos (n : ℕ) :
    productionMinorDet ℝ n = 2 * Real.cos (((n : ℝ) - 1) * Real.pi / 3) := by
  rw [productionMinorDet_closed ℝ n]
  have hcos_per : ∀ m : ℕ,
      Real.cos (((m : ℝ) - 1) * Real.pi / 3) =
        Real.cos ((((m % 6 : ℕ) : ℝ) - 1) * Real.pi / 3) := fun m ↦ by
    conv_lhs => rw [← Nat.div_add_mod m 6]
    induction m / 6 with
    | zero => simp
    | succ q ih =>
      have harg : ((((6 * (q + 1) + m % 6 : ℕ) : ℝ) - 1) * Real.pi / 3) =
          ((((6 * q + m % 6 : ℕ) : ℝ) - 1) * Real.pi / 3) + 2 * Real.pi := by push_cast; ring
      rw [harg, Real.cos_add_two_pi, ih]
  rw [hcos_per n]
  rcases (show n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 by omega)
    with h | h | h | h | h | h
  · rw [h]; simp only [↓reduceIte, Nat.cast_zero, zero_sub, neg_mul, neg_div, Real.cos_neg,
      one_mul, Real.cos_pi_div_three]; norm_num
  · rw [h]; simp
  · rw [h]; simp only [Nat.reduceEqDiff, ↓reduceIte]
    rw [show (((2 : ℕ) : ℝ) - 1) * Real.pi / 3 = Real.pi / 3 by norm_num, Real.cos_pi_div_three]
    norm_num
  · rw [h]; simp only [Nat.reduceEqDiff, ↓reduceIte]
    rw [show (((3 : ℕ) : ℝ) - 1) * Real.pi / 3 = Real.pi - Real.pi / 3 by push_cast; ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  · rw [h]; simp only [Nat.reduceEqDiff, ↓reduceIte]
    rw [show (((4 : ℕ) : ℝ) - 1) * Real.pi / 3 = Real.pi by push_cast; ring, Real.cos_pi]
    norm_num
  · rw [h]; simp only [Nat.reduceEqDiff, ↓reduceIte]
    rw [show (((5 : ℕ) : ℝ) - 1) * Real.pi / 3 = Real.pi / 3 + Real.pi by push_cast; ring,
      Real.cos_add_pi, Real.cos_pi_div_three]; norm_num

/-- **Cosine formula for the second shifted Hankel determinant over $\mathbb{R}$:**
$\Delta_n^{(2)} = 2 \cos\left(\frac{(n - 1)\pi}{3}\right)$ for every $n \in \mathbb{N}$. -/
theorem shiftedHankelDet_real_two_eq_two_mul_cos (n : ℕ) :
    shiftedHankelDet ℝ 2 n = 2 * Real.cos (((n : ℝ) - 1) * Real.pi / 3) := by
  rw [shiftedHankelDet_two_eq_productionMinorDet, productionMinorDet_real_eq_two_mul_cos]

/-- Three-term recurrence $\det T_{n + 2} = \det T_{n + 1} - \det T_n$ for the leading principal
minors of `tridiagonalOnesRowFinite R`. -/
theorem det_leadPrincipalSubmatrix_tridiagonalOnesRowFinite_add_two (R : Type*) [CommRing R]
    (n : ℕ) :
    ((tridiagonalOnesRowFinite R).val.leadPrincipalSubmatrix (n + 2)).det =
      ((tridiagonalOnesRowFinite R).val.leadPrincipalSubmatrix (n + 1)).det -
        ((tridiagonalOnesRowFinite R).val.leadPrincipalSubmatrix n).det := by
  rw [det_leadPrincipalSubmatrix_tridiagonal_add_two (tridiagonalOnesRowFinite R).val]
  · have h11 : (tridiagonalOnesRowFinite R).val (n + 1) (n + 1) = 1 := by simp
    have h10 : (tridiagonalOnesRowFinite R).val (n + 1) n = 1 := by
      simp [show n ≤ n + 2 by omega]
    have h01 : (tridiagonalOnesRowFinite R).val n (n + 1) = 1 := by
      simp [show n ≤ n + 2 by omega]
    rw [h11, h10, h01]; ring
  · intro i j hij
    rw [tridiagonalOnesRowFinite_apply]
    split_ifs <;> first | rfl | omega

/-- Period-$6$ closed-form evaluation of $\det T_m$: $(1, 1, 0, -1, -1, 0)$ for
$m \equiv 0, 1, 2, 3, 4, 5 \pmod 6$. -/
theorem det_leadPrincipalSubmatrix_tridiagonalOnesRowFinite (R : Type*) [CommRing R] (m : ℕ) :
    ((tridiagonalOnesRowFinite R).val.leadPrincipalSubmatrix m).det =
      if m % 6 = 0 ∨ m % 6 = 1 then 1
      else if m % 6 = 3 ∨ m % 6 = 4 then -1
      else 0 := by
  let t : ℕ → R := fun k ↦ ((tridiagonalOnesRowFinite R).val.leadPrincipalSubmatrix k).det
  have hrec : ∀ k : ℕ, t (k + 2) = t (k + 1) - t k :=
    det_leadPrincipalSubmatrix_tridiagonalOnesRowFinite_add_two R
  change t m = _
  rw [periodSix_of_add_two t hrec m]
  have ht0 : t 0 = 1 := by simp [t]
  have ht1 : t 1 = 1 := by simp [t]
  have ht2 : t 2 = 0 := by rw [show (2 : ℕ) = 0 + 2 by rfl, hrec, ht1, ht0, sub_self]
  have ht3 : t 3 = -1 := by rw [show (3 : ℕ) = 1 + 2 by rfl, hrec, ht2, ht1, zero_sub]
  have ht4 : t 4 = -1 := by rw [show (4 : ℕ) = 2 + 2 by rfl, hrec, ht3, ht2, sub_zero]
  have ht5 : t 5 = 0 := by rw [show (5 : ℕ) = 3 + 2 by rfl, hrec, ht4, ht3, sub_self]
  rcases (show m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 by omega)
    with h | h | h | h | h | h <;> simp [h, ht0, ht1, ht2, ht3, ht4, ht5]

/-- Complete closed-form evaluation of the unshifted Hankel determinant $\Delta_n^{(0)}$: equal to
`1` at $n = 0$, and periodic of period $6$ for $n \ge 1$ with values $(1, 1, 0, -1, -1, 0)$ for
$n \equiv 1, 2, 3, 4, 5, 0 \pmod 6$. -/
theorem shiftedHankelDet_zero_shift_closed (R : Type*) [CommRing R] (n : ℕ) :
    shiftedHankelDet R 0 n =
      if n = 0 then 1
      else if n % 6 = 1 ∨ n % 6 = 2 then 1
      else if n % 6 = 4 ∨ n % 6 = 5 then -1
      else 0 := by
  cases n with
  | zero => simp
  | succ m =>
    rw [shiftedHankelDet_zero_shift_succ, det_leadPrincipalSubmatrix_tridiagonalOnesRowFinite]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rcases (show m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 by omega)
      with h | h | h | h | h | h
    · simp [h, show (m + 1) % 6 = 1 by omega]
    · simp [h, show (m + 1) % 6 = 2 by omega]
    · simp [h, show (m + 1) % 6 = 3 by omega]
    · simp [h, show (m + 1) % 6 = 4 by omega]
    · simp [h, show (m + 1) % 6 = 5 by omega]
    · simp [h, show (m + 1) % 6 = 0 by omega]

/-! ### 4. Desnanot–Jacobi Condensation for Shifted Hankel Determinants -/

/-- **Higher-shift Desnanot–Jacobi condensation (shift-free form):**
$\Delta_{m + 2}^{(r)} \Delta_m^{(r + 2)} =
\Delta_{m + 1}^{(r)} \Delta_{m + 1}^{(r + 2)} - (\Delta_{m + 1}^{(r + 1)})^2$ for all
$r, m \in \mathbb{N}$. -/
theorem shiftedHankelDet_add_two_mul (R : Type*) [CommRing R] (r m : ℕ) :
    shiftedHankelDet R r (m + 2) * shiftedHankelDet R (r + 2) m =
      shiftedHankelDet R r (m + 1) * shiftedHankelDet R (r + 2) (m + 1) -
        shiftedHankelDet R (r + 1) (m + 1) ^ 2 := by
  let A := shiftedHankelMatrix R r (m + 2)
  have hdj := Matrix.det_interiorCore_mul_det A
  have hcore : Matrix.interiorCore A = shiftedHankelMatrix R (r + 2) m := by
    ext i j
    simp only [Matrix.interiorCore_apply, A, shiftedHankelMatrix_apply, Fin.val_succ,
      Fin.val_castSucc]
    congr 2; omega
  have hll : A.submatrix (Fin.last (m + 1)).succAbove (Fin.last (m + 1)).succAbove =
      shiftedHankelMatrix R r (m + 1) := by
    ext i j; simp [A, Fin.succAbove_last]
  have h00 : A.submatrix (0 : Fin (m + 2)).succAbove (0 : Fin (m + 2)).succAbove =
      shiftedHankelMatrix R (r + 2) (m + 1) := by
    ext i j
    simp only [submatrix_apply, Fin.zero_succAbove, A, shiftedHankelMatrix_apply, Fin.val_succ]
    congr 2; omega
  have hl0 : A.submatrix (Fin.last (m + 1)).succAbove (0 : Fin (m + 2)).succAbove =
      shiftedHankelMatrix R (r + 1) (m + 1) := by
    ext i j
    simp only [submatrix_apply, Fin.succAbove_last, Fin.zero_succAbove, A,
      shiftedHankelMatrix_apply, Fin.val_castSucc, Fin.val_succ]
    congr 2; omega
  have h0l : A.submatrix (0 : Fin (m + 2)).succAbove (Fin.last (m + 1)).succAbove =
      shiftedHankelMatrix R (r + 1) (m + 1) := by
    ext i j
    simp only [submatrix_apply, Fin.zero_succAbove, Fin.succAbove_last, A,
      shiftedHankelMatrix_apply, Fin.val_succ, Fin.val_castSucc]
    congr 2; omega
  rw [hcore, hll, h00, hl0, h0l, ← sq] at hdj
  simpa only [A, shiftedHankelDet_def, mul_comm] using hdj

/-- **Higher-shift Desnanot–Jacobi condensation ($n \ge 2$ form):**
$\Delta_n^{(r)} \Delta_{n - 2}^{(r + 2)} =
\Delta_{n - 1}^{(r)} \Delta_{n - 1}^{(r + 2)} - (\Delta_{n - 1}^{(r + 1)})^2$ for all
$r \in \mathbb{N}$ and $n \ge 2$. -/
theorem shiftedHankelDet_mul_sub_two (R : Type*) [CommRing R] (r : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    shiftedHankelDet R r n * shiftedHankelDet R (r + 2) (n - 2) =
      shiftedHankelDet R r (n - 1) * shiftedHankelDet R (r + 2) (n - 1) -
        shiftedHankelDet R (r + 1) (n - 1) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using shiftedHankelDet_add_two_mul R r m

/-! ### 5. Explicit Evaluation of the Third Shifted Hankel Determinant ($\Delta_n^{(3)}$) -/

/-- Base value $\Delta_0^{(3)} = 1$. -/
theorem shiftedHankelDet_three_zero (R : Type*) [CommRing R] : shiftedHankelDet R 3 0 = 1 :=
  shiftedHankelDet_zero R 3

/-- Base value $\Delta_1^{(3)} = a_3 = 5$. -/
theorem shiftedHankelDet_three_one (R : Type*) [CommRing R] : shiftedHankelDet R 3 1 = 5 := by
  rw [shiftedHankelDet_one_size, perfectLatticeCount_three]; norm_num

/-- Additive Desnanot–Jacobi recurrence
$\Delta_{m + 1}^{(3)} = \Delta_m^{(3)} + (\Delta_{m + 1}^{(2)})^2$ for all $m \in \mathbb{N}$. -/
theorem shiftedHankelDet_three_succ (R : Type*) [CommRing R] (m : ℕ) :
    shiftedHankelDet R 3 (m + 1) = shiftedHankelDet R 3 m + shiftedHankelDet R 2 (m + 1) ^ 2 := by
  have h := shiftedHankelDet_add_two_mul R 1 m
  simp only [shiftedHankelDet_one, one_mul, show 1 + 2 = 3 by rfl, show 1 + 1 = 2 by rfl] at h
  linear_combination -h

/-- Telescoped sum representation $\Delta_n^{(3)} = 1 + \sum_{m = 1}^n (\Delta_m^{(2)})^2$ for all
$n \in \mathbb{N}$. -/
theorem shiftedHankelDet_three_eq_one_add_sum_Icc (R : Type*) [CommRing R] (n : ℕ) :
    shiftedHankelDet R 3 n = 1 + ∑ m ∈ Finset.Icc 1 n, shiftedHankelDet R 2 m ^ 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [shiftedHankelDet_three_succ, ih,
      Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m)), add_assoc]

/-- Period-$3$ evaluation of $(\Delta_m^{(2)})^2$: equal to `4` when $m \equiv 1 \pmod 3$ and `1`
otherwise. -/
theorem shiftedHankelDet_two_sq (R : Type*) [CommRing R] (m : ℕ) :
    shiftedHankelDet R 2 m ^ 2 = if m % 3 = 1 then 4 else 1 := by
  rw [shiftedHankelDet_two_closed]
  rcases (show m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 by omega)
    with h | h | h | h | h | h
  · simp [h, show m % 3 = 0 by omega]
  · simp only [h, Nat.reduceEqDiff, ↓reduceIte, show m % 3 = 1 by omega]; norm_num
  · simp [h, show m % 3 = 2 by omega]
  · simp [h, show m % 3 = 0 by omega]
  · simp only [h, Nat.reduceEqDiff, ↓reduceIte, show m % 3 = 1 by omega]; norm_num
  · simp [h, show m % 3 = 2 by omega]

/-- Residue-counting representation
$\Delta_n^{(3)} = 1 + n + 3 \cdot \#\{1 \le m \le n : m \equiv 1 \pmod 3\}$ over any commutative
ring `R`. -/
theorem shiftedHankelDet_three_eq_card_mod3 (R : Type*) [CommRing R] (n : ℕ) :
    shiftedHankelDet R 3 n =
      1 + (n : R) +
        3 * (((Finset.Icc 1 n).filter (fun m ↦ m % 3 = 1)).card : R) := by
  rw [shiftedHankelDet_three_eq_one_add_sum_Icc]
  have hrewrite :
      ∑ m ∈ Finset.Icc 1 n, shiftedHankelDet R 2 m ^ 2 =
        ∑ m ∈ Finset.Icc 1 n, ((1 : R) + if m % 3 = 1 then 3 else 0) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [shiftedHankelDet_two_sq]; split_ifs <;> norm_num
  rw [hrewrite, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
    show n + 1 - 1 = n by omega, nsmul_one, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  ring

/-- **Explicit formula for the third shifted Hankel determinant ($\Delta_n^{(3)}$):** equal to
$2n + 1$ if $n \equiv 0 \pmod 3$, $2n + 3$ if $n \equiv 1 \pmod 3$, and $2n + 2$ if
$n \equiv 2 \pmod 3$, over any commutative ring `R`. -/
theorem shiftedHankelDet_three (R : Type*) [CommRing R] (n : ℕ) :
    shiftedHankelDet R 3 n =
      if n % 3 = 0 then 2 * (n : R) + 1
      else if n % 3 = 1 then 2 * (n : R) + 3
      else 2 * (n : R) + 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [shiftedHankelDet_three_succ, ih, shiftedHankelDet_two_sq]
    rcases (show m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 by omega) with h | h | h
    · simp only [h, ↓reduceIte, show (m + 1) % 3 = 1 by omega, Nat.reduceEqDiff, Nat.cast_add,
        Nat.cast_one]; ring
    · simp only [h, Nat.reduceEqDiff, ↓reduceIte, show (m + 1) % 3 = 2 by omega, Nat.cast_add,
        Nat.cast_one]; ring
    · simp only [h, Nat.reduceEqDiff, ↓reduceIte, show (m + 1) % 3 = 0 by omega, Nat.cast_add,
        Nat.cast_one]; ring

/-! ### 6. Explicit Evaluation of the Fourth Shifted Hankel Determinant ($\Delta_n^{(4)}$) -/

/-- Desnanot–Jacobi recurrence at $r = 2$:
$\Delta_n^{(2)} \Delta_{n - 2}^{(4)} =
\Delta_{n - 1}^{(2)} \Delta_{n - 1}^{(4)} - (\Delta_{n - 1}^{(3)})^2$ for all $n \ge 2$. -/
theorem shiftedHankelDet_four_dj_recurrence (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    shiftedHankelDet R 2 n * shiftedHankelDet R 4 (n - 2) =
      shiftedHankelDet R 2 (n - 1) * shiftedHankelDet R 4 (n - 1) -
        shiftedHankelDet R 3 (n - 1) ^ 2 :=
  shiftedHankelDet_mul_sub_two R 2 hn

/-- Membership $\Delta_n^{(2)}(\mathbb{Z}) \in \{1, 2, -1, -2\}$ for every $n \in \mathbb{N}$. -/
theorem shiftedHankelDet_int_two_mem (n : ℕ) :
    shiftedHankelDet ℤ 2 n ∈ ({1, 2, -1, -2} : Finset ℤ) := by
  rw [shiftedHankelDet_two_closed]; split_ifs <;> decide

/-- Non-vanishing $\Delta_n^{(2)}(\mathbb{Z}) \ne 0$ for every $n \in \mathbb{N}$. -/
theorem shiftedHankelDet_int_two_ne_zero (n : ℕ) :
    shiftedHankelDet ℤ 2 n ≠ 0 := by
  have hmem := shiftedHankelDet_int_two_mem n
  intro h0; rw [h0] at hmem; revert hmem; decide

/-- Base evaluation $\Delta_1^{(4)} = a_4 = 13$ over any commutative ring `R`. -/
theorem shiftedHankelDet_four_one (R : Type*) [CommRing R] :
    shiftedHankelDet R 4 1 = 13 := by
  rw [shiftedHankelDet_one_size, perfectLatticeCount_four]; norm_num

/-- **Uniqueness of the $r = 4$ Desnanot–Jacobi recurrence over $\mathbb{Z}$:** any integer
sequence satisfying $\Delta_n^{(2)} u_{n - 2} = \Delta_{n - 1}^{(2)} u_{n - 1} -
(\Delta_{n - 1}^{(3)})^2$ for all $n \ge 2$ with $u_0 = 1$ equals `shiftedHankelDet ℤ 4`. -/
theorem shiftedHankelDet_int_four_unique {u : ℕ → ℤ} (hu0 : u 0 = 1)
    (hrec : ∀ n : ℕ, 2 ≤ n →
      shiftedHankelDet ℤ 2 n * u (n - 2) =
        shiftedHankelDet ℤ 2 (n - 1) * u (n - 1) - shiftedHankelDet ℤ 3 (n - 1) ^ 2) :
    ∀ n : ℕ, u n = shiftedHankelDet ℤ 4 n := by
  intro n
  induction n with
  | zero => rw [hu0, shiftedHankelDet_zero]
  | succ m ih =>
    have hu_step := hrec (m + 2) (by omega)
    have hD_step := shiftedHankelDet_four_dj_recurrence ℤ (n := m + 2) (by omega)
    simp only [show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega] at hu_step hD_step
    rw [ih] at hu_step
    exact mul_left_cancel₀ (shiftedHankelDet_int_two_ne_zero (m + 1)) (by linarith)

/-- Six-fold interlaced Desnanot–Jacobi system for $F_s(k) = \Delta_{6k + s}^{(4)}$ over any
commutative ring `R`. -/
theorem shiftedHankelDet_four_mod_six_system (R : Type*) [CommRing R] (k : ℕ) :
    shiftedHankelDet R 4 (6 * k) =
        2 * shiftedHankelDet R 4 (6 * k + 1) - (12 * (k : R) + 5) ^ 2 ∧
      shiftedHankelDet R 4 (6 * k + 1) =
        -shiftedHankelDet R 4 (6 * k + 2) + (12 * (k : R) + 6) ^ 2 ∧
      2 * shiftedHankelDet R 4 (6 * k + 2) =
        shiftedHankelDet R 4 (6 * k + 3) + (12 * (k : R) + 7) ^ 2 ∧
      shiftedHankelDet R 4 (6 * k + 3) =
        2 * shiftedHankelDet R 4 (6 * k + 4) + (12 * (k : R) + 11) ^ 2 ∧
      shiftedHankelDet R 4 (6 * k + 4) =
        -shiftedHankelDet R 4 (6 * k + 5) - (12 * (k : R) + 12) ^ 2 ∧
      2 * shiftedHankelDet R 4 (6 * k + 5) =
        shiftedHankelDet R 4 (6 * (k + 1)) - (12 * (k : R) + 13) ^ 2 := by
  have eq0 := shiftedHankelDet_add_two_mul R 2 (6 * k)
  have eq1 := shiftedHankelDet_add_two_mul R 2 (6 * k + 1)
  have eq2 := shiftedHankelDet_add_two_mul R 2 (6 * k + 2)
  have eq3 := shiftedHankelDet_add_two_mul R 2 (6 * k + 3)
  have eq4 := shiftedHankelDet_add_two_mul R 2 (6 * k + 4)
  have eq5 := shiftedHankelDet_add_two_mul R 2 (6 * k + 5)
  dsimp only [Nat.reduceAdd] at eq0 eq1 eq2 eq3 eq4 eq5
  rw [show 6 * k + 1 + 2 = 6 * k + 3 by omega, show 6 * k + 1 + 1 = 6 * k + 2 by omega] at eq1
  rw [show 6 * k + 2 + 2 = 6 * k + 4 by omega, show 6 * k + 2 + 1 = 6 * k + 3 by omega] at eq2
  rw [show 6 * k + 3 + 2 = 6 * k + 5 by omega, show 6 * k + 3 + 1 = 6 * k + 4 by omega] at eq3
  rw [show 6 * k + 4 + 2 = 6 * (k + 1) by omega, show 6 * k + 4 + 1 = 6 * k + 5 by omega] at eq4
  rw [show 6 * k + 5 + 2 = 6 * (k + 1) + 1 by omega,
    show 6 * k + 5 + 1 = 6 * (k + 1) by omega] at eq5
  simp only [shiftedHankelDet_two_closed, shiftedHankelDet_three,
    show (6 * k + 2) % 6 = 2 by omega, show (6 * k + 1) % 6 = 1 by omega,
    show (6 * k + 1) % 3 = 1 by omega, show (6 * k + 2) % 3 = 2 by omega,
    show (6 * k + 3) % 6 = 3 by omega, show (6 * k + 3) % 3 = 0 by omega,
    show (6 * k + 4) % 6 = 4 by omega, show (6 * k + 4) % 3 = 1 by omega,
    show (6 * k + 5) % 6 = 5 by omega, show (6 * k + 5) % 3 = 2 by omega,
    show (6 * (k + 1)) % 6 = 0 by omega, show (6 * (k + 1)) % 3 = 0 by omega,
    show (6 * (k + 1) + 1) % 6 = 1 by omega,
    Nat.reduceEqDiff, ↓reduceIte] at eq0 eq1 eq2 eq3 eq4 eq5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · push_cast at eq0; linear_combination eq0
  · push_cast at eq1; linear_combination -eq1
  · push_cast at eq2; linear_combination -eq2
  · push_cast at eq3; linear_combination -eq3
  · push_cast at eq4; linear_combination eq4
  · push_cast at eq5; linear_combination eq5

private theorem shiftedHankelDet_int_four_mod_six_all (k : ℕ) :
    shiftedHankelDet ℤ 4 (6 * k) = 4 * (k : ℤ) + 1 ∧
      shiftedHankelDet ℤ 4 (6 * k + 1) = 72 * (k : ℤ) ^ 2 + 62 * (k : ℤ) + 13 ∧
      shiftedHankelDet ℤ 4 (6 * k + 2) = 72 * (k : ℤ) ^ 2 + 82 * (k : ℤ) + 23 ∧
      shiftedHankelDet ℤ 4 (6 * k + 3) = -(4 * (k : ℤ) + 3) ∧
      shiftedHankelDet ℤ 4 (6 * k + 4) = -(72 * (k : ℤ) ^ 2 + 134 * (k : ℤ) + 62) ∧
      shiftedHankelDet ℤ 4 (6 * k + 5) = -(72 * (k : ℤ) ^ 2 + 154 * (k : ℤ) + 82) := by
  have hv0 : ∀ m : ℕ, shiftedHankelDet ℤ 4 (6 * m) = 4 * (m : ℤ) + 1 := fun m ↦ by
    induction m with
    | zero => simp
    | succ q ih =>
      obtain ⟨h0, h1, h2, h3, h4, h5⟩ := shiftedHankelDet_four_mod_six_system ℤ q
      push_cast; linarith
  obtain ⟨h0, h1, h2, h3, h4, _⟩ := shiftedHankelDet_four_mod_six_system ℤ k
  have v0 := hv0 k
  refine ⟨v0, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Residue-class $0 \pmod 6$ evaluation $\Delta_{6k}^{(4)} = 4k + 1$ over any commutative ring
`R`. -/
theorem shiftedHankelDet_four_mul_six (R : Type*) [CommRing R] (k : ℕ) :
    shiftedHankelDet R 4 (6 * k) = 4 * (k : R) + 1 := by
  rw [shiftedHankelDet_eq_intCast R, (shiftedHankelDet_int_four_mod_six_all k).1]; push_cast; rfl

/-- Residue-class $1 \pmod 6$ evaluation $\Delta_{6k + 1}^{(4)} = 72k^2 + 62k + 13$ over any
commutative ring `R`. -/
theorem shiftedHankelDet_four_mul_six_add_one (R : Type*) [CommRing R] (k : ℕ) :
    shiftedHankelDet R 4 (6 * k + 1) = 72 * (k : R) ^ 2 + 62 * (k : R) + 13 := by
  rw [shiftedHankelDet_eq_intCast R, (shiftedHankelDet_int_four_mod_six_all k).2.1]
  push_cast; rfl

/-- Residue-class $2 \pmod 6$ evaluation $\Delta_{6k + 2}^{(4)} = 72k^2 + 82k + 23$ over any
commutative ring `R`. -/
theorem shiftedHankelDet_four_mul_six_add_two (R : Type*) [CommRing R] (k : ℕ) :
    shiftedHankelDet R 4 (6 * k + 2) = 72 * (k : R) ^ 2 + 82 * (k : R) + 23 := by
  rw [shiftedHankelDet_eq_intCast R, (shiftedHankelDet_int_four_mod_six_all k).2.2.1]
  push_cast; rfl

/-- Residue-class $3 \pmod 6$ evaluation $\Delta_{6k + 3}^{(4)} = -(4k + 3)$ over any commutative
ring `R`. -/
theorem shiftedHankelDet_four_mul_six_add_three (R : Type*) [CommRing R] (k : ℕ) :
    shiftedHankelDet R 4 (6 * k + 3) = -(4 * (k : R) + 3) := by
  rw [shiftedHankelDet_eq_intCast R, (shiftedHankelDet_int_four_mod_six_all k).2.2.2.1]
  push_cast; rfl

/-- Residue-class $4 \pmod 6$ evaluation $\Delta_{6k + 4}^{(4)} = -(72k^2 + 134k + 62)$ over any
commutative ring `R`. -/
theorem shiftedHankelDet_four_mul_six_add_four (R : Type*) [CommRing R] (k : ℕ) :
    shiftedHankelDet R 4 (6 * k + 4) = -(72 * (k : R) ^ 2 + 134 * (k : R) + 62) := by
  rw [shiftedHankelDet_eq_intCast R, (shiftedHankelDet_int_four_mod_six_all k).2.2.2.2.1]
  push_cast; rfl

/-- Residue-class $5 \pmod 6$ evaluation $\Delta_{6k + 5}^{(4)} = -(72k^2 + 154k + 82)$ over any
commutative ring `R`. -/
theorem shiftedHankelDet_four_mul_six_add_five (R : Type*) [CommRing R] (k : ℕ) :
    shiftedHankelDet R 4 (6 * k + 5) = -(72 * (k : R) ^ 2 + 154 * (k : R) + 82) := by
  rw [shiftedHankelDet_eq_intCast R, (shiftedHankelDet_int_four_mod_six_all k).2.2.2.2.2]
  push_cast; rfl

/-- Initial tuple $(\Delta_0^{(4)}, \Delta_1^{(4)}, \Delta_2^{(4)}, \Delta_3^{(4)},
\Delta_4^{(4)}, \Delta_5^{(4)}) = (1, 13, 23, -3, -62, -82)$ over any commutative ring `R`. -/
theorem shiftedHankelDet_four_initial_tuple (R : Type*) [CommRing R] :
    shiftedHankelDet R 4 0 = 1 ∧
      shiftedHankelDet R 4 1 = 13 ∧
      shiftedHankelDet R 4 2 = 23 ∧
      shiftedHankelDet R 4 3 = -3 ∧
      shiftedHankelDet R 4 4 = -62 ∧
      shiftedHankelDet R 4 5 = -82 := by
  refine ⟨shiftedHankelDet_zero R 4, shiftedHankelDet_four_one R, ?_, ?_, ?_, ?_⟩
  · simpa using shiftedHankelDet_four_mul_six_add_two R 0
  · simpa using shiftedHankelDet_four_mul_six_add_three R 0
  · simpa using shiftedHankelDet_four_mul_six_add_four R 0
  · simpa using shiftedHankelDet_four_mul_six_add_five R 0

/-- **Denominator-cleared closed form for $3 \Delta_n^{(4)}$** over any commutative ring `R` and
every $n \in \mathbb{N}$. -/
theorem three_mul_shiftedHankelDet_four (R : Type*) [CommRing R] (n : ℕ) :
    3 * shiftedHankelDet R 4 n =
      if n % 6 = 0 then 2 * (n : R) + 3
      else if n % 6 = 1 then 6 * (n : R) ^ 2 + 19 * (n : R) + 14
      else if n % 6 = 2 then 6 * (n : R) ^ 2 + 17 * (n : R) + 11
      else if n % 6 = 3 then -(2 * (n : R)) - 3
      else if n % 6 = 4 then -(6 * (n : R) ^ 2) - 19 * (n : R) - 14
      else -(6 * (n : R) ^ 2) - 17 * (n : R) - 11 := by
  let k := n / 6
  have hdiv : n = 6 * k + n % 6 := (Nat.div_add_mod n 6).symm
  rcases (show n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 by omega)
    with h | h | h | h | h | h
  · rw [h, add_zero] at hdiv; simp only [h, ↓reduceIte]
    rw [hdiv, shiftedHankelDet_four_mul_six]; push_cast; ring
  · rw [h] at hdiv; simp only [h, Nat.reduceEqDiff, ↓reduceIte]
    rw [hdiv, shiftedHankelDet_four_mul_six_add_one]; push_cast; ring
  · rw [h] at hdiv; simp only [h, Nat.reduceEqDiff, ↓reduceIte]
    rw [hdiv, shiftedHankelDet_four_mul_six_add_two]; push_cast; ring
  · rw [h] at hdiv; simp only [h, Nat.reduceEqDiff, ↓reduceIte]
    rw [hdiv, shiftedHankelDet_four_mul_six_add_three]; push_cast; ring
  · rw [h] at hdiv; simp only [h, Nat.reduceEqDiff, ↓reduceIte]
    rw [hdiv, shiftedHankelDet_four_mul_six_add_four]; push_cast; ring
  · rw [h] at hdiv; simp only [h, Nat.reduceEqDiff, ↓reduceIte]
    rw [hdiv, shiftedHankelDet_four_mul_six_add_five]; push_cast; ring

/-- **Explicit closed-form evaluation of the fourth shifted Hankel determinant $\Delta_n^{(4)}$
over $\mathbb{Q}$** for every $n \in \mathbb{N}$. -/
theorem shiftedHankelDet_rat_four (n : ℕ) :
    shiftedHankelDet ℚ 4 n =
      if n % 6 = 0 then 2 * (n : ℚ) / 3 + 1
      else if n % 6 = 1 then 2 * (n : ℚ) ^ 2 + 19 * (n : ℚ) / 3 + 14 / 3
      else if n % 6 = 2 then 2 * (n : ℚ) ^ 2 + 17 * (n : ℚ) / 3 + 11 / 3
      else if n % 6 = 3 then -(2 * (n : ℚ) / 3) - 1
      else if n % 6 = 4 then -(2 * (n : ℚ) ^ 2) - 19 * (n : ℚ) / 3 - 14 / 3
      else -(2 * (n : ℚ) ^ 2) - 17 * (n : ℚ) / 3 - 11 / 3 := by
  have h3 := three_mul_shiftedHankelDet_four ℚ n
  split_ifs at h3 ⊢ <;> linarith

/-- **Explicit closed-form evaluation of $\Delta_n^{(4)}$ over any characteristic-zero field `K`**
for every $n \in \mathbb{N}$. -/
theorem shiftedHankelDet_field_four (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    shiftedHankelDet K 4 n =
      if n % 6 = 0 then 2 * (n : K) / 3 + 1
      else if n % 6 = 1 then 2 * (n : K) ^ 2 + 19 * (n : K) / 3 + 14 / 3
      else if n % 6 = 2 then 2 * (n : K) ^ 2 + 17 * (n : K) / 3 + 11 / 3
      else if n % 6 = 3 then -(2 * (n : K) / 3) - 1
      else if n % 6 = 4 then -(2 * (n : K) ^ 2) - 19 * (n : K) / 3 - 14 / 3
      else -(2 * (n : K) ^ 2) - 17 * (n : K) / 3 - 11 / 3 := by
  have hrat := congrArg (Rat.castHom K) (shiftedHankelDet_rat_four n)
  rw [map_shiftedHankelDet] at hrat
  rw [hrat]
  split_ifs <;> simp

/-- **Explicit evaluation of $\Delta_n^{(4)}$ over any commutative $\mathbb{Q}$-algebra `R`** via
`algebraMap ℚ R` for every $n \in \mathbb{N}$. -/
theorem shiftedHankelDet_algebra_rat_four (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    shiftedHankelDet R 4 n = algebraMap ℚ R (shiftedHankelDet ℚ 4 n) :=
  (map_shiftedHankelDet (algebraMap ℚ R) 4 n).symm

end Papers.arxiv_2610_00775
