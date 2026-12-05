module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Grigorian, "The two-step spectral
   locus of the octonionic structure operator", arXiv:2610.26613,
   https://arxiv.org/abs/2610.26613v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2610_26613.FixedSectorSchur

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# Fixed-Sector Polynomial Matrix, $Q_{14}$, and Spectral Example

Pole decomposition of the fixed-sector Schur matrix $\mathcal{S}(\mathbf{a})$, the polynomial
matrix $M_{\mathrm{pol}}(\mathbf{a})$ clearing all denominators, the explicit degree-$14$
invariant polynomial $Q_{14}(a_0, x, y)$ with its monicity in $\mathbb{Q}[x, y][a_0]$ and global
determinant factorization $\det(P_{\mathbf{a}}|_{W_{\mathbf{1}}}) = N Q_{14}$, the one-step
specialization $y = 0$, and the genuinely two-step spectral point
$\mathbf{a}_* = (-3/2, \sqrt{6}/4, 0, \sqrt{22}/4)$, proved under standard Lean axioms.

## Main declarations

* `Spol`, `BN`, `Ups`, `diagD`, `diagDInv`, `Delta`, `UpsTilde`, `Mpol`, `diagD_mul_diagDInv`,
  `Ups_mul_transpose`, `det_Ups`, `det_UpsTilde`, `schurMat_pole_decomp`,
  `Mpol_eq_mul_schurMat`, `Mpol_zero`: pole decomposition and polynomial matrix clearing all
  Schur denominators.
* `Q14Poly`, `det_Mpol_eq_schur`, `det_Mpol_eq_Q14`, `Q14Poly_eq_schur`,
  `det_fixedSectorBlockOp`, `Q14PolyInA0`, `Q14PolyInA0_monic`, `Q14PolyInA0_natDegree`,
  `eval_Q14PolyInA0`: explicit degree-$14$ polynomial $Q_{14}$, global fixed-sector determinant
  factorization, and monicity in $\mathbb{Q}[x, y][a_0]$.
* `Q14Poly_y_zero`, `aStar`, `invX_aStar`, `invY_aStar`, `invN_aStar`, `invN3_aStar`,
  `schurMat_aStar`, `Q14Poly_aStar`, `etaStar`, `ker_schurOp_aStar`, `finrank_ker_schurOp_aStar`,
  `finrank_ker_fixedSectorBlockOp_aStar`, `p1Poly_aStar_imNorm`: $y = 0$ one-step factorization
  and explicit kernel analysis at $\mathbf{a}_*$.

## Source correspondence

* `sections/B-block-1-16.tex`:
  - `lem:fixed-sector-polynomial-matrix`, `prop:fixed-sector-q14-determinant`: `Spol`, `BN`,
    `Ups`, `diagD`, `Delta`, `UpsTilde`, `Mpol`, `Ups_mul_transpose`, `det_Ups`,
    `schurMat_pole_decomp`, `Mpol_eq_mul_schurMat`, `Mpol_zero`, `det_Mpol_eq_Q14`,
    `det_fixedSectorBlockOp`.
* `sections/04-determinant-and-locus.tex`:
  - `thm:fixed-sector-determinant`: `Q14Poly`, `det_fixedSectorBlockOp`, `Q14Poly_eq_schur`,
    `Q14PolyInA0`, `Q14PolyInA0_monic`, `Q14PolyInA0_natDegree`, `eval_Q14PolyInA0`.
  - `rem:one-step-specialization`: `Q14Poly_y_zero`.
  - `rem:new-spectrum-point`: `aStar`, `schurMat_aStar`, `Q14Poly_aStar`, `etaStar`,
    `ker_schurOp_aStar`, `finrank_ker_schurOp_aStar`, `finrank_ker_fixedSectorBlockOp_aStar`,
    `p1Poly_aStar_imNorm`.

## Formalization Notes

None.
-/

public section

open scoped Quaternion Matrix

namespace Papers.arxiv_2610_26613

/-! ### Pole decomposition and polynomial matrix $M_{\mathrm{pol}}$ -/

section PolynomialMatrix

/-- Polynomial part $\mathcal{S}_{\mathrm{pol}}(\mathbf{a})$ of the Schur matrix. -/
def Spol (a : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagPlusSkew4 (-4 - a 0) (-a 0) (-pVec a) (pVec a)

/-- Defining formula for `Spol`. -/
theorem Spol_def (a : Fin 4 → ℝ) :
    Spol a = Matrix.diagPlusSkew4 (-4 - a 0) (-a 0) (-pVec a) (pVec a) := (rfl)

/-- Residue matrix $B_N(\mathbf{a})$ of the $1/N$ pole. -/
def BN (a : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagPlusSkew4 0 (2 * a 0) 0 (mVec a)

/-- Defining formula for `BN`. -/
theorem BN_def (a : Fin 4 → ℝ) : BN a = Matrix.diagPlusSkew4 0 (2 * a 0) 0 (mVec a) := (rfl)

/-- Quaternionic factor matrix $\Upsilon(\mathbf{a})$. -/
def Ups (a : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagPlusSkew4 (a 0 + 3) (a 0 + 3) (mVec a) (-mVec a)

/-- Defining formula for `Ups`. -/
theorem Ups_def (a : Fin 4 → ℝ) :
    Ups a = Matrix.diagPlusSkew4 (a 0 + 3) (a 0 + 3) (mVec a) (-mVec a) := (rfl)

/-- Scaling matrix $D = \mathrm{diag}(3, 1, 1, 1)$. -/
def diagD : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![3, 1, 1, 1]

/-- Defining formula for `diagD`. -/
theorem diagD_def : diagD = Matrix.diagonal ![3, 1, 1, 1] := (rfl)

/-- Inverse scaling matrix $D^{-1} = \mathrm{diag}(1/3, 1, 1, 1)$. -/
noncomputable def diagDInv : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1 / 3, 1, 1, 1]

/-- Defining formula for `diagDInv`. -/
theorem diagDInv_def : diagDInv = Matrix.diagonal ![1 / 3, 1, 1, 1] := (rfl)

/-- Clearing matrix $\Delta(\mathbf{a}) = \mathrm{diag}(1, N, N, N)$. -/
def Delta (a : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, invN a, invN a, invN a]

/-- Defining formula for `Delta`. -/
theorem Delta_def (a : Fin 4 → ℝ) :
    Delta a = Matrix.diagonal ![1, invN a, invN a, invN a] := (rfl)

/-- Conjugated transpose factor
$\widetilde{\Upsilon}(\mathbf{a}) = D^{-1}\Upsilon^{\mathsf{T}}D$. -/
noncomputable def UpsTilde (a : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  diagDInv * (Ups a)ᵀ * diagD

/-- Defining formula for `UpsTilde`. -/
theorem UpsTilde_def (a : Fin 4 → ℝ) : UpsTilde a = diagDInv * (Ups a)ᵀ * diagD := (rfl)

/-- Polynomial $4 \times 4$ matrix $M_{\mathrm{pol}}(\mathbf{a})$ clearing all Schur poles. -/
noncomputable def Mpol (a : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (Delta a * Spol a + (16 / 3 : ℝ) • BN a) * UpsTilde a +
    (4 / 3 : ℝ) • Matrix.diagonal ![9, invN a, invN a, invN a]

/-- Defining formula for `Mpol`. -/
theorem Mpol_def (a : Fin 4 → ℝ) :
    Mpol a = (Delta a * Spol a + (16 / 3 : ℝ) • BN a) * UpsTilde a +
      (4 / 3 : ℝ) • Matrix.diagonal ![9, invN a, invN a, invN a] := (rfl)

/-- Matrix inverse identity $D D^{-1} = I_4$. -/
theorem diagD_mul_diagDInv : diagD * diagDInv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [diagD, diagDInv, Matrix.mul_apply, Fin.sum_univ_four]

/-- Orthogonality identity $\Upsilon(\mathbf{a})\Upsilon(\mathbf{a})^{\mathsf{T}} = N_3 I_4$. -/
theorem Ups_mul_transpose (a : Fin 4 → ℝ) :
    Ups a * (Ups a)ᵀ = invN3 a • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Ups, Matrix.diagPlusSkew4_def, mVec_def, invN3_def, invN_def, invX_def, invY_def,
      Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- Determinant of the quaternionic factor: $\det\Upsilon(\mathbf{a}) = N_3^2$. -/
theorem det_Ups (a : Fin 4 → ℝ) : (Ups a).det = (invN3 a) ^ 2 := by
  rw [Ups_def, Matrix.det_diagPlusSkew4]
  simp [dotProduct, Fin.sum_univ_three, mVec_def, invN3_def, invN_def, invX_def, invY_def]; ring

/-- Determinant of the conjugated transpose factor:
$\det\widetilde{\Upsilon}(\mathbf{a}) = N_3^2$. -/
theorem det_UpsTilde (a : Fin 4 → ℝ) : (UpsTilde a).det = (invN3 a) ^ 2 := by
  rw [UpsTilde_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_Ups, diagDInv_def,
    diagD_def, Matrix.det_diagonal, Matrix.det_diagonal, Fin.prod_univ_four, Fin.prod_univ_four]
  simp; ring

/-- Pole decomposition $\mathcal{S} = \mathcal{S}_{\mathrm{pol}} + \frac{16}{3 N} B_N +
\frac{4}{3 N_3} D \Upsilon D$ on $N N_3 \ne 0$. -/
theorem schurMat_pole_decomp (a : Fin 4 → ℝ) (hN : invN a ≠ 0) (hN3 : invN3 a ≠ 0) :
    schurMat a =
      Spol a + (16 / (3 * invN a)) • BN a + (4 / (3 * invN3 a)) • (diagD * Ups a * diagD) := by
  rw [schurMat_eq_diagPlusSkew4 a hN hN3]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Spol, BN, Ups, diagD, Matrix.diagPlusSkew4_def, d0_def, d1_def, wVec_def, kVec_def,
      nuCoeff_def, pVec_def, mVec_def, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- Polynomial clearing identity $M_{\mathrm{pol}} = \Delta \mathcal{S} \widetilde{\Upsilon}$ on
$N N_3 \ne 0$. -/
theorem Mpol_eq_mul_schurMat (a : Fin 4 → ℝ) (hN : invN a ≠ 0) (hN3 : invN3 a ≠ 0) :
    Mpol a = Delta a * schurMat a * UpsTilde a := by
  have hDBN : Delta a * BN a = invN a • BN a := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Delta, BN, Matrix.diagPlusSkew4_def, mVec_def, Matrix.mul_apply, Fin.sum_univ_four]
  have hDD : Delta a * (diagD * diagD) = Matrix.diagonal ![9, invN a, invN a, invN a] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Delta, diagD, Matrix.mul_apply, Fin.sum_univ_four]
    norm_num
  have hprod : diagD * Ups a * diagD * (diagDInv * (Ups a)ᵀ * diagD) =
      invN3 a • (diagD * diagD) := by
    calc
      diagD * Ups a * diagD * (diagDInv * (Ups a)ᵀ * diagD)
          = diagD * Ups a * (diagD * diagDInv) * (Ups a)ᵀ * diagD := by
            simp only [Matrix.mul_assoc]
      _ = diagD * (Ups a * (Ups a)ᵀ) * diagD := by
            rw [diagD_mul_diagDInv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = invN3 a • (diagD * diagD) := by
            rw [Ups_mul_transpose, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have hterm3 : Delta a * ((4 / (3 * invN3 a)) • (diagD * Ups a * diagD)) * UpsTilde a =
      (4 / 3 : ℝ) • Matrix.diagonal ![9, invN a, invN a, invN a] := by
    rw [UpsTilde_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc (Delta a), hprod,
      Matrix.mul_smul, smul_smul, hDD]; congr 1; field_simp [hN3]
  have hterm2 : Delta a * ((16 / (3 * invN a)) • BN a) = (16 / 3 : ℝ) • BN a := by
    rw [Matrix.mul_smul, hDBN, smul_smul]; congr 1; field_simp [hN]
  rw [schurMat_pole_decomp a hN hN3, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul,
    Matrix.add_mul, hterm2, hterm3, Mpol_def, Matrix.add_mul]

/-- The polynomial matrix vanishes at the origin: $M_{\mathrm{pol}}(0) = 0$. -/
theorem Mpol_zero : Mpol 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Mpol, Delta, Spol, BN, UpsTilde, diagDInv, diagD, Ups, Matrix.diagPlusSkew4_def,
      pVec_def, mVec_def, invN_def, invX_def, invY_def, Matrix.mul_apply, Fin.sum_univ_four]
  norm_num

end PolynomialMatrix

/-! ### Explicit polynomial $Q_{14}$, global factorization, and degree-$14$ monicity -/

section Q14Polynomial

private def Q14OfNT (a₀ N t : ℝ) : ℝ :=
  256 * N * (2 * a₀ + 3) ^ 2 * t ^ 2 +
    N * (96 * (a₀ + 1) * N ^ 3 + 32 * (26 * a₀ ^ 2 + 37 * a₀ + 23) * N ^ 2 +
      128 * (4 * a₀ ^ 3 - 36 * a₀ ^ 2 - 55 * a₀ - 16) * N -
      1024 * a₀ ^ 2 * (2 * a₀ + 3) * (2 * a₀ + 9)) * t +
    (N ^ 7 + 2 * (8 * a₀ + 9) * N ^ 6 + 3 * (2 * a₀ + 1) * (6 * a₀ + 11) * N ^ 5 -
      4 * (108 * a₀ ^ 3 + 192 * a₀ ^ 2 + 159 * a₀ + 92) * N ^ 4 -
      32 * a₀ * (54 * a₀ ^ 3 + 29 * a₀ ^ 2 - 52 * a₀ - 30) * N ^ 3 +
      256 * a₀ * (4 * a₀ ^ 4 + 74 * a₀ ^ 3 + 88 * a₀ ^ 2 - 21 * a₀ - 52) * N ^ 2 +
      256 * a₀ ^ 2 * (7 * a₀ + 8) * (4 * a₀ ^ 3 + 12 * a₀ ^ 2 - 31 * a₀ - 28) * N -
      8192 * a₀ ^ 4 * (2 * a₀ + 3) * (2 * a₀ + 7))

/-- Explicit invariant polynomial $Q_{14}(a_0, x, y)$ written in terms of $N = a_0^2 + x + y$ and
$t = x - y$. -/
def Q14Poly (a₀ x y : ℝ) : ℝ := Q14OfNT a₀ (a₀ ^ 2 + x + y) (x - y)

/-- Defining formula for `Q14Poly`. -/
theorem Q14Poly_def (a₀ x y : ℝ) :
    Q14Poly a₀ x y =
      let N := a₀ ^ 2 + x + y
      let t := x - y
      256 * N * (2 * a₀ + 3) ^ 2 * t ^ 2 +
        N * (96 * (a₀ + 1) * N ^ 3 + 32 * (26 * a₀ ^ 2 + 37 * a₀ + 23) * N ^ 2 +
          128 * (4 * a₀ ^ 3 - 36 * a₀ ^ 2 - 55 * a₀ - 16) * N -
          1024 * a₀ ^ 2 * (2 * a₀ + 3) * (2 * a₀ + 9)) * t +
        (N ^ 7 + 2 * (8 * a₀ + 9) * N ^ 6 + 3 * (2 * a₀ + 1) * (6 * a₀ + 11) * N ^ 5 -
          4 * (108 * a₀ ^ 3 + 192 * a₀ ^ 2 + 159 * a₀ + 92) * N ^ 4 -
          32 * a₀ * (54 * a₀ ^ 3 + 29 * a₀ ^ 2 - 52 * a₀ - 30) * N ^ 3 +
          256 * a₀ * (4 * a₀ ^ 4 + 74 * a₀ ^ 3 + 88 * a₀ ^ 2 - 21 * a₀ - 52) * N ^ 2 +
          256 * a₀ ^ 2 * (7 * a₀ + 8) * (4 * a₀ ^ 3 + 12 * a₀ ^ 2 - 31 * a₀ - 28) * N -
          8192 * a₀ ^ 4 * (2 * a₀ + 3) * (2 * a₀ + 7)) := (rfl)

private theorem schur_cleared_identity (a₀ N t : ℝ) :
    let N₃ := N + 6 * a₀ + 9; let S := N - a₀ ^ 2
    let D₀ := (-4 - a₀) * N₃ + 12 * (a₀ + 3)
    let D₁ := -3 * a₀ * N * N₃ + 32 * a₀ * N₃ + 4 * (a₀ + 3) * N
    let W₂ := S * (N₃ ^ 2 + 16) - 8 * t * N₃
    let νN := 4 * (4 * N₃ - N)
    let K₂ := S * ((3 * N * N₃) ^ 2 + νN ^ 2) + 2 * (3 * N * N₃) * νN * t
    let WK := -S * (3 * N * N₃ ^ 2) + (12 * N * N₃ - N₃ * νN) * t + 4 * νN * S
    D₀ * D₁ ^ 3 + 3 * N * D₁ ^ 2 * W₂ + D₀ * D₁ * K₂ + 3 * N * WK ^ 2 =
      27 * N₃ ^ 2 * Q14OfNT a₀ N t := by
  dsimp only [Q14OfNT]; ring

/-- Determinant of $M_{\mathrm{pol}}$ in terms of $\mathcal{S}$ on $N N_3 \ne 0$. -/
theorem det_Mpol_eq_schur (a : Fin 4 → ℝ) (hN : invN a ≠ 0) (hN3 : invN3 a ≠ 0) :
    (Mpol a).det = (invN a) ^ 3 * (invN3 a) ^ 2 * LinearMap.det (schurOp a) := by
  rw [Mpol_eq_mul_schurMat a hN hN3, Matrix.det_mul, Matrix.det_mul, det_UpsTilde,
    schurMat_def, LinearMap.det_toMatrix, Delta_def, Matrix.det_diagonal, Fin.prod_univ_four]
  simp; ring

private theorem det_Mpol_eq_Q14_of_ne_zero (a : Fin 4 → ℝ) (hN : invN a ≠ 0) (hN3 : invN3 a ≠ 0) :
    (Mpol a).det = Q14Poly (a 0) (invX a) (invY a) := by
  rw [det_Mpol_eq_schur a hN hN3, det_schurOp_eq a hN hN3]
  set N := invN a; set N₃ := invN3 a; set t := invT a; set S := N - a 0 ^ 2
  have hN' : N ≠ 0 := hN; have hN3' : N₃ ≠ 0 := hN3
  have hS : invX a + invY a = S := by simp only [S, N, invN_def]; ring
  have hd0 : d0 a = ((-4 - a 0) * N₃ + 12 * (a 0 + 3)) / N₃ := by
    rw [d0_def]; change -4 - a 0 + 12 * (a 0 + 3) / N₃ = _; field_simp [hN3']
  have hd1 : d1 a = (-3 * a 0 * N * N₃ + 32 * a 0 * N₃ + 4 * (a 0 + 3) * N) / (3 * N * N₃) := by
    rw [d1_def]; change -a 0 + 32 * a 0 / (3 * N) + 4 * (a 0 + 3) / (3 * N₃) = _
    field_simp [hN', hN3']
  have hnu : nuCoeff a = 4 * (4 * N₃ - N) / (3 * N * N₃) := by
    rw [nuCoeff_def]; change (4 / 3 : ℝ) * (4 / N - 1 / N₃) = _; field_simp [hN', hN3']
  have hw2 : wVec a ⬝ᵥ wVec a = (S * (N₃ ^ 2 + 16) - 8 * t * N₃) / N₃ ^ 2 := by
    have hdot : wVec a ⬝ᵥ wVec a = (pVec a ⬝ᵥ pVec a) - 2 * (4 / N₃) * (pVec a ⬝ᵥ mVec a) +
        (4 / N₃) ^ 2 * (mVec a ⬝ᵥ mVec a) := by
      simp only [wVec_def, dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.neg_apply,
        Pi.smul_apply, smul_eq_mul]; ring
    rw [hdot, pVec_dot_pVec, mVec_dot_mVec, pVec_dot_mVec, hS]; field_simp [hN3']; ring
  have hk2 : kVec a ⬝ᵥ kVec a = (S * ((3 * N * N₃) ^ 2 + (4 * (4 * N₃ - N)) ^ 2) +
      2 * (3 * N * N₃) * (4 * (4 * N₃ - N)) * t) / (3 * N * N₃) ^ 2 := by
    have hdot : kVec a ⬝ᵥ kVec a = (pVec a ⬝ᵥ pVec a) + 2 * nuCoeff a * (pVec a ⬝ᵥ mVec a) +
        (nuCoeff a) ^ 2 * (mVec a ⬝ᵥ mVec a) := by
      simp only [kVec_def, dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]; ring
    rw [hdot, pVec_dot_pVec, mVec_dot_mVec, pVec_dot_mVec, hS, hnu]; field_simp [hN', hN3']; ring
  have hwk : wVec a ⬝ᵥ kVec a =
      (-S * (3 * N * N₃ ^ 2) + (12 * N * N₃ - N₃ * (4 * (4 * N₃ - N))) * t +
        4 * (4 * (4 * N₃ - N)) * S) / (3 * N * N₃ ^ 2) := by
    have hdot : wVec a ⬝ᵥ kVec a = -(pVec a ⬝ᵥ pVec a) +
        (4 / N₃ - nuCoeff a) * (pVec a ⬝ᵥ mVec a) + (4 / N₃) * nuCoeff a * (mVec a ⬝ᵥ mVec a) := by
      simp only [wVec_def, kVec_def, dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.neg_apply,
        Pi.smul_apply, smul_eq_mul]; ring
    rw [hdot, pVec_dot_pVec, mVec_dot_mVec, pVec_dot_mVec, hS, hnu]; field_simp [hN', hN3']; ring
  have hN3_eq : N₃ = N + 6 * a 0 + 9 := invN3_def a
  have hQ14 := (schur_cleared_identity (a 0) N t).symm
  have hPoly : Q14Poly (a 0) (invX a) (invY a) = Q14OfNT (a 0) N t := by
    rw [Q14Poly, show a 0 ^ 2 + invX a + invY a = N from (invN_def a).symm,
      show invX a - invY a = t from (invT_def a).symm]
  rw [← hN3_eq, ← hPoly] at hQ14
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (27 : ℝ) ≠ 0) (pow_ne_zero 2 hN3'))
  rw [hQ14, hd0, hd1, hw2, hk2, hwk]
  field_simp [hN', hN3']
  simp only [S, hN3_eq]
  ring

private theorem eq_of_continuous_of_invN_invN3_ne_zero {f g : (Fin 4 → ℝ) → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ a, invN a ≠ 0 → invN3 a ≠ 0 → f a = g a) (a : Fin 4 → ℝ) : f a = g a := by
  let γ : ℝ → (Fin 4 → ℝ) := fun ε ↦ ![a 0 + ε, a 1, a 2, a 3]
  have hγ_cont : Continuous γ := continuous_pi fun i ↦ by
    fin_cases i
    · simp only [γ, Fin.zero_eta, Matrix.cons_val_zero]; fun_prop
    · simp only [γ, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; fun_prop
    · simp only [γ, Fin.reduceFinMk, Matrix.cons_val_two]; fun_prop
    · simp only [γ, Fin.reduceFinMk, Matrix.cons_val_three]; fun_prop
  have hγ0 : γ 0 = a := funext fun i ↦ by fin_cases i <;> simp [γ]
  let u : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hu : Filter.Tendsto u Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hpos : ∀ n : ℕ, 0 < u n := fun n ↦ by positivity
  have hne0 : ∀ᶠ n in Filter.atTop, a 0 + u n ≠ 0 := by
    by_cases h0 : a 0 = 0
    · exact Filter.Eventually.of_forall fun n ↦ by rw [h0, zero_add]; exact (hpos n).ne'
    · exact (by simpa using tendsto_const_nhds.add hu :
        Filter.Tendsto (fun n ↦ a 0 + u n) Filter.atTop (nhds (a 0))).eventually
        (isOpen_ne.mem_nhds h0)
  have hne3 : ∀ᶠ n in Filter.atTop, a 0 + u n + 3 ≠ 0 := by
    by_cases h3 : a 0 + 3 = 0
    · exact Filter.Eventually.of_forall fun n ↦ by
        rw [show a 0 + u n + 3 = u n by linarith]; exact (hpos n).ne'
    · exact ((by simpa using tendsto_const_nhds.add hu :
          Filter.Tendsto (fun n ↦ a 0 + u n) Filter.atTop (nhds (a 0))).add
        tendsto_const_nhds).eventually (isOpen_ne.mem_nhds h3)
  have hev : ∀ᶠ n in Filter.atTop, f (γ (u n)) = g (γ (u n)) := by
    filter_upwards [hne0, hne3] with n hn0 hn3
    refine hfg (γ (u n)) ?_ ?_
    · have := sq_pos_of_ne_zero hn0
      have h1 : invN (γ (u n)) = (a 0 + u n) ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 := by
        simp [invN_def, invX_def, invY_def, γ]; ring
      nlinarith
    · have := sq_pos_of_ne_zero hn3
      have h1 : invN3 (γ (u n)) = (a 0 + u n + 3) ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 := by
        simp [invN3_def, invN_def, invX_def, invY_def, γ]; ring
      nlinarith
  have htf : Filter.Tendsto (fun n ↦ f (γ (u n))) Filter.atTop (nhds (f a)) := by
    rw [← hγ0]; exact (hf.comp hγ_cont).continuousAt.tendsto.comp hu
  have htg : Filter.Tendsto (fun n ↦ g (γ (u n))) Filter.atTop (nhds (g a)) := by
    rw [← hγ0]; exact (hg.comp hγ_cont).continuousAt.tendsto.comp hu
  exact tendsto_nhds_unique htf (htg.congr' (hev.mono fun _ h ↦ h.symm))

private theorem continuous_diagPlusSkew4 {d₀ d₁ : (Fin 4 → ℝ) → ℝ}
    {w k : (Fin 4 → ℝ) → Fin 3 → ℝ} (hd0 : Continuous d₀) (hd1 : Continuous d₁)
    (hw : Continuous w) (hk : Continuous k) :
    Continuous (fun a ↦ Matrix.diagPlusSkew4 (d₀ a) (d₁ a) (w a) (k a)) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ by
    fin_cases i <;> fin_cases j <;> simp only [Matrix.diagPlusSkew4_def, Matrix.of_apply] <;>
      fun_prop

private theorem continuous_diagonal_fin4 {v : (Fin 4 → ℝ) → Fin 4 → ℝ} (hv : Continuous v) :
    Continuous (fun a ↦ Matrix.diagonal (v a)) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ by
    by_cases h : i = j
    · subst h; simp only [Matrix.diagonal_apply_eq]; exact (continuous_apply i).comp hv
    · simp only [Matrix.diagonal_apply_ne _ h]; exact continuous_const

private theorem continuous_invN : Continuous invN := by
  have h : invN = fun a : Fin 4 → ℝ ↦ a 0 ^ 2 + (a 1 ^ 2 + a 2 ^ 2) + a 3 ^ 2 :=
    funext fun a ↦ by rw [invN_def, invX_def, invY_def]
  rw [h]; fun_prop

private theorem continuous_pVec : Continuous pVec := by
  have h : pVec = fun a : Fin 4 → ℝ ↦ ![a 1, a 2, a 3] := funext pVec_def
  rw [h]
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · simpa using (continuous_apply (1 : Fin 4) : Continuous fun a : Fin 4 → ℝ ↦ a 1)
  · simpa using (continuous_apply (2 : Fin 4) : Continuous fun a : Fin 4 → ℝ ↦ a 2)
  · simpa using (continuous_apply (3 : Fin 4) : Continuous fun a : Fin 4 → ℝ ↦ a 3)

private theorem continuous_mVec : Continuous mVec := by
  have h : mVec = fun a : Fin 4 → ℝ ↦ ![a 1, a 2, -a 3] := funext mVec_def
  rw [h]
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · simpa using (continuous_apply (1 : Fin 4) : Continuous fun a : Fin 4 → ℝ ↦ a 1)
  · simpa using (continuous_apply (2 : Fin 4) : Continuous fun a : Fin 4 → ℝ ↦ a 2)
  · simpa using (continuous_apply (3 : Fin 4) : Continuous fun a : Fin 4 → ℝ ↦ a 3).neg

private theorem continuous_Mpol : Continuous Mpol := by
  have hD : Continuous Delta := continuous_diagonal_fin4 <| continuous_pi fun i ↦ by
    fin_cases i
    · simpa [Matrix.cons_val_zero] using (continuous_const : Continuous fun _ : Fin 4 → ℝ ↦ (1 : ℝ))
    all_goals simpa using continuous_invN
  have hR : Continuous (fun a ↦ Matrix.diagonal ![9, invN a, invN a, invN a]) :=
    continuous_diagonal_fin4 <| continuous_pi fun i ↦ by
      fin_cases i
      · simpa [Matrix.cons_val_zero] using
          (continuous_const : Continuous fun _ : Fin 4 → ℝ ↦ (9 : ℝ))
      all_goals simpa using continuous_invN
  have hS : Continuous Spol :=
    continuous_diagPlusSkew4 (by fun_prop) (by fun_prop) continuous_pVec.neg continuous_pVec
  have hB : Continuous BN :=
    continuous_diagPlusSkew4 continuous_const (by fun_prop) continuous_const continuous_mVec
  have hU : Continuous Ups :=
    continuous_diagPlusSkew4 (by fun_prop) (by fun_prop) continuous_mVec continuous_mVec.neg
  have hUT : Continuous UpsTilde :=
    (continuous_const.matrix_mul hU.matrix_transpose).matrix_mul continuous_const
  exact (((hD.matrix_mul hS).add
      ((continuous_const : Continuous fun _ : Fin 4 → ℝ ↦ (16 / 3 : ℝ)).smul hB)).matrix_mul
    hUT).add ((continuous_const : Continuous fun _ : Fin 4 → ℝ ↦ (4 / 3 : ℝ)).smul hR)

private theorem continuous_Q14Poly_pullback :
    Continuous (fun a : Fin 4 → ℝ ↦ Q14Poly (a 0) (invX a) (invY a)) := by
  simp only [Q14Poly, Q14OfNT, invX_def, invY_def]; fun_prop

private theorem continuous_det_fixedSectorBlockOp :
    Continuous (fun a : Fin 4 → ℝ ↦ LinearMap.det (fixedSectorBlockOp a)) := by
  have heq : (fun a ↦ LinearMap.det (fixedSectorBlockOp a)) =
      fun a ↦ (LinearMap.toMatrix w1RealBasis w1RealBasis (fixedSectorBlockOp a)).det :=
    funext fun a ↦ (LinearMap.det_toMatrix w1RealBasis (fixedSectorBlockOp a)).symm
  rw [heq]
  refine Continuous.matrix_det (continuous_pi fun r ↦ continuous_pi fun s ↦ ?_)
  let op0 := fixedSectorBlockOp 0
  let opR (q : ℍ[ℝ]) : ((Fin 3 → ℍ[ℝ]) × ℍ[ℝ]) →ₗ[ℝ] ((Fin 3 → ℍ[ℝ]) × ℍ[ℝ]) :=
    { toFun := fun x ↦ (fun i ↦ -(x.1 i * q), -(x.2 * q))
      map_add' := fun _ _ ↦ Prod.ext (funext fun _ ↦ by simp [add_mul]; abel)
        (by simp [add_mul]; abel)
      map_smul' := fun _ _ ↦ Prod.ext (funext fun _ ↦ by simp) (by simp) }
  have hsplit : ∀ a : Fin 4 → ℝ,
      fixedSectorBlockOp a = op0 + a 0 • opR 1 + a 1 • opR qi + a 2 • opR qj + a 3 • opR qk := by
    intro a
    have hq : qHatQuat a = (a 0 : ℝ) • (1 : ℍ[ℝ]) + a 1 • qi + a 2 • qj + a 3 • qk := by
      ext <;> simp [qHatQuat_def, qi_def, qj_def, qk_def]
    have hq0 : qHatQuat 0 = 0 := by ext <;> simp [qHatQuat_def]
    refine LinearMap.ext fun ⟨θ, η⟩ ↦ Prod.ext (funext fun i ↦ ?_) ?_
    · simp only [fixedSectorBlockOp_apply, op0, opR, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
        Pi.sub_apply, hq0, mul_zero, sub_zero]
      rw [hq]; simp only [mul_add, mul_smul_comm]; module
    · simp only [fixedSectorBlockOp_apply, op0, opR, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_add, Prod.smul_snd, hq0, mul_zero, sub_zero]
      rw [hq]; simp only [mul_add, mul_smul_comm]; module
  have hcoord : ∀ a : Fin 4 → ℝ,
      LinearMap.toMatrix w1RealBasis w1RealBasis (fixedSectorBlockOp a) r s =
        LinearMap.toMatrix w1RealBasis w1RealBasis op0 r s +
        a 0 * LinearMap.toMatrix w1RealBasis w1RealBasis (opR 1) r s +
        a 1 * LinearMap.toMatrix w1RealBasis w1RealBasis (opR qi) r s +
        a 2 * LinearMap.toMatrix w1RealBasis w1RealBasis (opR qj) r s +
        a 3 * LinearMap.toMatrix w1RealBasis w1RealBasis (opR qk) r s := fun a ↦ by
    rw [hsplit a]; simp only [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  simp_rw [hcoord]; fun_prop

/-- Global polynomial determinant identity: $\det M_{\mathrm{pol}}(\mathbf{a}) =
Q_{14}(a_0, x(\mathbf{a}), y(\mathbf{a}))$ for every $\mathbf{a} \in \mathbb{R}^4$. -/
theorem det_Mpol_eq_Q14 (a : Fin 4 → ℝ) : (Mpol a).det = Q14Poly (a 0) (invX a) (invY a) :=
  eq_of_continuous_of_invN_invN3_ne_zero
    continuous_Mpol.matrix_det continuous_Q14Poly_pullback det_Mpol_eq_Q14_of_ne_zero a

/-- Schur normalization of $Q_{14}$ on $N N_3 \ne 0$:
$Q_{14}(a_0, x, y) = N^3 N_3^2 \det_{\mathbb{R}} \mathcal{S}(\mathbf{a})$. -/
theorem Q14Poly_eq_schur (a : Fin 4 → ℝ) (hN : invN a ≠ 0) (hN3 : invN3 a ≠ 0) :
    Q14Poly (a 0) (invX a) (invY a) =
      (invN a) ^ 3 * (invN3 a) ^ 2 * LinearMap.det (schurOp a) := by
  rw [← det_Mpol_eq_Q14, det_Mpol_eq_schur a hN hN3]

/-- Global fixed-sector determinant factorization:
$\det(P_{\mathbf{a}}|_{W_{\mathbf{1}}}) = N(\mathbf{a}) Q_{14}(a_0, x(\mathbf{a}),
y(\mathbf{a}))$ for every $\mathbf{a} \in \mathbb{R}^4$. -/
theorem det_fixedSectorBlockOp (a : Fin 4 → ℝ) :
    LinearMap.det (fixedSectorBlockOp a) = invN a * Q14Poly (a 0) (invX a) (invY a) := by
  refine eq_of_continuous_of_invN_invN3_ne_zero
    continuous_det_fixedSectorBlockOp
    (continuous_invN.mul continuous_Q14Poly_pullback)
    (fun b hN hN3 ↦ ?_) a
  dsimp only [Pi.mul_apply]
  rw [det_fixedSectorBlockOp_eq_schur b hN hN3, Q14Poly_eq_schur b hN hN3]; ring

/-- The polynomial $Q_{14}$ viewed as an element of $\mathbb{Q}[x, y][a_0]$. -/
noncomputable def Q14PolyInA0 : Polynomial (MvPolynomial (Fin 2) ℚ) :=
  let a₀ : Polynomial (MvPolynomial (Fin 2) ℚ) := Polynomial.X
  let x : Polynomial (MvPolynomial (Fin 2) ℚ) := Polynomial.C (MvPolynomial.X 0)
  let y : Polynomial (MvPolynomial (Fin 2) ℚ) := Polynomial.C (MvPolynomial.X 1)
  let N := a₀ ^ 2 + x + y; let t := x - y
  256 * N * (2 * a₀ + 3) ^ 2 * t ^ 2 +
    N * (96 * (a₀ + 1) * N ^ 3 + 32 * (26 * a₀ ^ 2 + 37 * a₀ + 23) * N ^ 2 +
      128 * (4 * a₀ ^ 3 - 36 * a₀ ^ 2 - 55 * a₀ - 16) * N -
      1024 * a₀ ^ 2 * (2 * a₀ + 3) * (2 * a₀ + 9)) * t +
    (N ^ 7 + 2 * (8 * a₀ + 9) * N ^ 6 + 3 * (2 * a₀ + 1) * (6 * a₀ + 11) * N ^ 5 -
      4 * (108 * a₀ ^ 3 + 192 * a₀ ^ 2 + 159 * a₀ + 92) * N ^ 4 -
      32 * a₀ * (54 * a₀ ^ 3 + 29 * a₀ ^ 2 - 52 * a₀ - 30) * N ^ 3 +
      256 * a₀ * (4 * a₀ ^ 4 + 74 * a₀ ^ 3 + 88 * a₀ ^ 2 - 21 * a₀ - 52) * N ^ 2 +
      256 * a₀ ^ 2 * (7 * a₀ + 8) * (4 * a₀ ^ 3 + 12 * a₀ ^ 2 - 31 * a₀ - 28) * N -
      8192 * a₀ ^ 4 * (2 * a₀ + 3) * (2 * a₀ + 7))

private theorem NPoly_monic :
    (Polynomial.X ^ 2 + Polynomial.C (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) +
      Polynomial.C (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ)).Monic := by
  have hC : (Polynomial.C (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ)).degree <
      (Polynomial.X ^ 2 : Polynomial (MvPolynomial (Fin 2) ℚ)).degree := by
    rw [Polynomial.degree_X_pow]; exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  simpa [add_assoc, map_add] using (Polynomial.monic_X_pow 2).add_of_left hC

private theorem NPoly_natDegree :
    (Polynomial.X ^ 2 + Polynomial.C (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) +
      Polynomial.C (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ)).natDegree = 2 := by
  rw [add_assoc, ← map_add, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; decide

private theorem Q14PolyInA0_split :
    ∃ R : Polynomial (MvPolynomial (Fin 2) ℚ),
      Q14PolyInA0 =
        (Polynomial.X ^ 2 + Polynomial.C (MvPolynomial.X 0) +
          Polynomial.C (MvPolynomial.X 1)) ^ 7 + R ∧
      R.natDegree ≤ 13 := by
  set a₀ : Polynomial (MvPolynomial (Fin 2) ℚ) := Polynomial.X
  set x : Polynomial (MvPolynomial (Fin 2) ℚ) := Polynomial.C (MvPolynomial.X 0)
  set y : Polynomial (MvPolynomial (Fin 2) ℚ) := Polynomial.C (MvPolynomial.X 1)
  set N := a₀ ^ 2 + x + y; set t := x - y
  set q₁ := N * (96 * (a₀ + 1) * N ^ 3 + 32 * (26 * a₀ ^ 2 + 37 * a₀ + 23) * N ^ 2 +
    128 * (4 * a₀ ^ 3 - 36 * a₀ ^ 2 - 55 * a₀ - 16) * N -
    1024 * a₀ ^ 2 * (2 * a₀ + 3) * (2 * a₀ + 9))
  set q₀R := 2 * (8 * a₀ + 9) * N ^ 6 + 3 * (2 * a₀ + 1) * (6 * a₀ + 11) * N ^ 5 -
    4 * (108 * a₀ ^ 3 + 192 * a₀ ^ 2 + 159 * a₀ + 92) * N ^ 4 -
    32 * a₀ * (54 * a₀ ^ 3 + 29 * a₀ ^ 2 - 52 * a₀ - 30) * N ^ 3 +
    256 * a₀ * (4 * a₀ ^ 4 + 74 * a₀ ^ 3 + 88 * a₀ ^ 2 - 21 * a₀ - 52) * N ^ 2 +
    256 * a₀ ^ 2 * (7 * a₀ + 8) * (4 * a₀ ^ 3 + 12 * a₀ ^ 2 - 31 * a₀ - 28) * N -
    8192 * a₀ ^ 4 * (2 * a₀ + 3) * (2 * a₀ + 7)
  refine ⟨256 * N * (2 * a₀ + 3) ^ 2 * t ^ 2 + q₁ * t + q₀R,
    by unfold Q14PolyInA0; dsimp only; ring, ?_⟩
  have hN : N.natDegree ≤ 2 := by rw [NPoly_natDegree]
  have ht : t.natDegree ≤ 0 := by
    rw [show t = Polynomial.C (MvPolynomial.X 0 - MvPolynomial.X 1) by simp [t, x, y],
      Polynomial.natDegree_C]
  have hpow : ∀ k : ℕ, (N ^ k).natDegree ≤ 2 * k := fun k ↦
    le_trans Polynomial.natDegree_pow_le (by nlinarith)
  have hX1 : a₀.natDegree ≤ 1 := by simp [a₀]
  have hX : ∀ k : ℕ, (a₀ ^ k).natDegree ≤ k := fun k ↦ by simp [a₀]
  have hC : ∀ n : ℕ, ((n : Polynomial (MvPolynomial (Fin 2) ℚ))).natDegree ≤ 0 := fun n ↦ by
    rw [← Polynomial.C_eq_natCast, Polynomial.natDegree_C]
  have hadd : ∀ {p q : Polynomial (MvPolynomial (Fin 2) ℚ)} {d : ℕ},
      p.natDegree ≤ d → q.natDegree ≤ d → (p + q).natDegree ≤ d := fun hp hq ↦
    le_trans (Polynomial.natDegree_add_le _ _) (max_le hp hq)
  have hsub : ∀ {p q : Polynomial (MvPolynomial (Fin 2) ℚ)} {d : ℕ},
      p.natDegree ≤ d → q.natDegree ≤ d → (p - q).natDegree ≤ d := fun hp hq ↦
    le_trans (Polynomial.natDegree_sub_le _ _) (max_le hp hq)
  have hmul : ∀ {p q : Polynomial (MvPolynomial (Fin 2) ℚ)} {d₁ d₂ : ℕ},
      p.natDegree ≤ d₁ → q.natDegree ≤ d₂ → (p * q).natDegree ≤ d₁ + d₂ := fun hp hq ↦
    le_trans Polynomial.natDegree_mul_le (Nat.add_le_add hp hq)
  have hlin : ∀ c₁ c₀ : ℕ, (c₁ * a₀ + c₀).natDegree ≤ 1 := fun c₁ c₀ ↦
    hadd (hmul (hC c₁) hX1) (le_trans (hC c₀) (Nat.zero_le 1))
  have hmX : ∀ (c k : ℕ), (c * a₀ ^ k).natDegree ≤ k := fun c k ↦ by
    simpa using hmul (hC c) (hX k)
  have hA : (256 * N * (2 * a₀ + 3) ^ 2 * t ^ 2).natDegree ≤ 13 := by
    have h23 : (2 * a₀ + 3).natDegree ≤ 1 := by simpa using hlin 2 3
    have h1 : ((2 * a₀ + 3) ^ 2).natDegree ≤ 2 := le_trans Polynomial.natDegree_pow_le (by omega)
    have h2 : (t ^ 2).natDegree ≤ 0 := le_trans Polynomial.natDegree_pow_le (by omega)
    exact le_trans (hmul (hmul (hmul (hC 256) hN) h1) h2) (by decide)
  have hQ1 : (q₁ * t).natDegree ≤ 13 := by
    have hb1 := hmul (hmul (hC 96) (hadd hX1 (le_trans (hC 1) (Nat.zero_le 1)))) (hpow 3)
    have hb2 := hmul (hmul (hC 32) (hadd (hadd (hmX 26 2) (le_trans (hmul (hC 37) hX1)
      (by decide))) (le_trans (hC 23) (by decide)))) (hpow 2)
    have hb3 := hmul (hmul (hC 128) (hsub (hsub (hsub (hmX 4 3) (le_trans (hmX 36 2) (by decide)))
      (le_trans (hmul (hC 55) hX1) (by decide))) (le_trans (hC 16) (by decide)))) hN
    have hb4 := hmul (hmul (hmX 1024 2) (hlin 2 3)) (hlin 2 9)
    have hbr := hsub (hadd (hadd hb1 (le_trans hb2 (by decide))) (le_trans hb3 (by decide)))
      (le_trans hb4 (by decide))
    exact le_trans (hmul (hmul hN hbr) ht) (by decide)
  have hQ0 : q₀R.natDegree ≤ 13 := by
    have hc6 := hmul (hmul (hC 2) (hlin 8 9)) (hpow 6)
    have hc5 := hmul (hmul (hmul (hC 3) (hlin 2 1)) (hlin 6 11)) (hpow 5)
    have hc4 := hmul (hmul (hC 4) (hadd (hadd (hadd (hmX 108 3) (le_trans (hmX 192 2) (by decide)))
      (le_trans (hmul (hC 159) hX1) (by decide))) (le_trans (hC 92) (by decide)))) (hpow 4)
    have hc3 := hmul (hmul (hmul (hC 32) hX1) (hsub (hsub (hadd (hmX 54 3)
      (le_trans (hmX 29 2) (by decide))) (le_trans (hmul (hC 52) hX1) (by decide)))
      (le_trans (hC 30) (by decide)))) (hpow 3)
    have hc2 := hmul (hmul (hmul (hC 256) hX1) (hsub (hsub (hadd (hadd (hmX 4 4)
      (le_trans (hmX 74 3) (by decide))) (le_trans (hmX 88 2) (by decide)))
      (le_trans (hmul (hC 21) hX1) (by decide))) (le_trans (hC 52) (by decide)))) (hpow 2)
    have hc1 := hmul (hmul (hmul (hmX 256 2) (hlin 7 8)) (hsub (hsub (hadd (hmX 4 3)
      (le_trans (hmX 12 2) (by decide))) (le_trans (hmul (hC 31) hX1) (by decide)))
      (le_trans (hC 28) (by decide)))) hN
    have hc0 := hmul (hmul (hmX 8192 4) (hlin 2 3)) (hlin 2 7)
    exact hsub (hadd (hadd (hsub (hsub (hadd hc6 (le_trans hc5 (by decide)))
      (le_trans hc4 (by decide))) (le_trans hc3 (by decide))) (le_trans hc2 (by decide)))
      (le_trans hc1 (by decide))) (le_trans hc0 (by decide))
  exact hadd (hadd hA hQ1) hQ0

/-- As an element of $\mathbb{Q}[x, y][a_0]$, $Q_{14}$ is monic. -/
theorem Q14PolyInA0_monic : Q14PolyInA0.Monic := by
  obtain ⟨R, hR, hRdeg⟩ := Q14PolyInA0_split
  rw [hR]
  have hlead := NPoly_monic.pow 7
  have hndeg : ((Polynomial.X ^ 2 + Polynomial.C (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) +
      Polynomial.C (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ)) ^ 7).natDegree = 14 := by
    rw [NPoly_monic.natDegree_pow, NPoly_natDegree]
  refine hlead.add_of_left ?_
  rw [Polynomial.degree_eq_natDegree hlead.ne_zero, hndeg]
  have hlt : R.natDegree < 14 := by omega
  exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hlt)

/-- As an element of $\mathbb{Q}[x, y][a_0]$, $Q_{14}$ has degree $14$ in $a_0$. -/
theorem Q14PolyInA0_natDegree : Q14PolyInA0.natDegree = 14 := by
  obtain ⟨R, hR, hRdeg⟩ := Q14PolyInA0_split
  rw [hR]
  have hndeg : ((Polynomial.X ^ 2 + Polynomial.C (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) +
      Polynomial.C (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ)) ^ 7).natDegree = 14 := by
    rw [NPoly_monic.natDegree_pow, NPoly_natDegree]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hndeg]

/-- Evaluating `Q14PolyInA0` at $(a_0, x, y) \in \mathbb{R}^3$ recovers `Q14Poly a₀ x y`. -/
theorem eval_Q14PolyInA0 (a₀ x y : ℝ) :
    Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) ![x, y]) a₀ Q14PolyInA0 =
      Q14Poly a₀ x y := by
  simp only [Q14PolyInA0, Q14Poly, Q14OfNT, Polynomial.eval₂_add, Polynomial.eval₂_sub,
    Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
    Polynomial.eval₂_one, Polynomial.eval₂_ofNat, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero,
    Matrix.cons_val_one]

end Q14Polynomial

/-! ### One-step specialization $y = 0$ and the genuinely two-step point $\mathbf{a}_*$ -/

section OneStepAndExample

/-- Specialization of $Q_{14}$ to $y = 0$:
$Q_{14}(a_0, x, 0) = (a_0^2 + x + 4 a_0)\,\widetilde{p}_{\mathbf{1}}(a_0, x)\,E_8(a_0, x)$. -/
theorem Q14Poly_y_zero (a₀ x : ℝ) :
    Q14Poly a₀ x 0 = (a₀ ^ 2 + x + 4 * a₀) * p1Tilde a₀ x * E8Poly a₀ x := by
  simp only [Q14Poly, Q14OfNT, p1Tilde_def, E8Poly_def]; ring

/-- Genuinely two-step reduced spectral point
$\mathbf{a}_* = (-3/2, \sqrt{6}/4, 0, \sqrt{22}/4)$. -/
noncomputable def aStar : Fin 4 → ℝ := ![-3 / 2, Real.sqrt 6 / 4, 0, Real.sqrt 22 / 4]

/-- Defining formula for `aStar`. -/
theorem aStar_def : aStar = ![-3 / 2, Real.sqrt 6 / 4, 0, Real.sqrt 22 / 4] := (rfl)

/-- Transverse invariant $x(\mathbf{a}_*) = 3/8$. -/
theorem invX_aStar : invX aStar = 3 / 8 := by
  simp [invX_def, aStar, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]; norm_num

/-- Axial invariant $y(\mathbf{a}_*) = 11/8$. -/
theorem invY_aStar : invY aStar = 11 / 8 := by
  simp [invY_def, aStar, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 22)]; norm_num

/-- Norm-squared invariant $N(\mathbf{a}_*) = 4$. -/
theorem invN_aStar : invN aStar = 4 := by
  rw [invN_def, invX_aStar, invY_aStar]; simp [aStar]; norm_num

/-- Shifted norm-squared invariant $N_3(\mathbf{a}_*) = 4$. -/
theorem invN3_aStar : invN3 aStar = 4 := by
  rw [invN3_def, invN_aStar]; simp [aStar]; norm_num

/-- Explicit $4 \times 4$ Schur complement matrix at $\mathbf{a}_*$. -/
theorem schurMat_aStar :
    schurMat aStar =
      Matrix.of
        ![![2, 0, 0, 2 * (Real.sqrt 22 / 4)],
          ![0, -2, 0, 0],
          ![0, 0, -2, -2 * (Real.sqrt 6 / 4)],
          ![-2 * (Real.sqrt 22 / 4), 0, 2 * (Real.sqrt 6 / 4), -2]] := by
  have hN : invN aStar ≠ 0 := by rw [invN_aStar]; norm_num
  have hN3 : invN3 aStar ≠ 0 := by rw [invN3_aStar]; norm_num
  rw [schurMat_eq_diagPlusSkew4 aStar hN hN3]
  have hd0 : d0 aStar = 2 := by rw [d0_def, invN3_aStar]; simp [aStar]; norm_num
  have hd1 : d1 aStar = -2 := by rw [d1_def, invN_aStar, invN3_aStar]; simp [aStar]; norm_num
  have hnu : nuCoeff aStar = 1 := by rw [nuCoeff_def, invN_aStar, invN3_aStar]; norm_num
  have hw : wVec aStar = ![0, 0, -(2 * (Real.sqrt 22 / 4))] := by
    rw [wVec_def, invN3_aStar]
    funext i; fin_cases i <;> simp [pVec_def, mVec_def, aStar]; ring
  have hk : kVec aStar = ![2 * (Real.sqrt 6 / 4), 0, 0] := by
    rw [kVec_def, hnu]
    funext i; fin_cases i <;> simp [pVec_def, mVec_def, aStar]; ring
  rw [hd0, hd1, hw, hk]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagPlusSkew4_def]

/-- Vanishing of $Q_{14}$ at $\mathbf{a}_*$. -/
theorem Q14Poly_aStar : Q14Poly (aStar 0) (invX aStar) (invY aStar) = 0 := by
  rw [invX_aStar, invY_aStar]; simp [aStar, Q14Poly, Q14OfNT]; norm_num

/-- Explicit kernel generator $\eta_* = (-\sqrt{22}/4, 0, -\sqrt{6}/4, 1)$ of
$\mathcal{S}(\mathbf{a}_*)$. -/
noncomputable def etaStar : ℍ[ℝ] := ⟨-(Real.sqrt 22 / 4), 0, -(Real.sqrt 6 / 4), 1⟩

/-- Defining formula for `etaStar`. -/
theorem etaStar_def : etaStar = ⟨-(Real.sqrt 22 / 4), 0, -(Real.sqrt 6 / 4), 1⟩ := (rfl)

/-- The kernel of $\mathcal{S}(\mathbf{a}_*)$ is the one-dimensional line spanned by `etaStar`. -/
theorem ker_schurOp_aStar : LinearMap.ker (schurOp aStar) = Submodule.span ℝ {etaStar} := by
  have hcb : (Real.sqrt 22 / 4) ^ 2 - (Real.sqrt 6 / 4) ^ 2 = 1 := by
    rw [div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 22),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]; norm_num
  have hcoord : ∀ η : ℍ[ℝ],
      ⇑(qRealBasis.repr (schurOp aStar η)) = schurMat aStar *ᵥ ⇑(qRealBasis.repr η) := fun η ↦ by
    rw [schurMat_def]
    exact (LinearMap.toMatrix_mulVec_repr qRealBasis qRealBasis (schurOp aStar) η).symm
  have hker_iff : ∀ η : ℍ[ℝ],
      η ∈ LinearMap.ker (schurOp aStar) ↔ schurMat aStar *ᵥ ⇑(qRealBasis.repr η) = 0 := fun η ↦ by
    rw [LinearMap.mem_ker, ← LinearEquiv.map_eq_zero_iff qRealBasis.repr]
    constructor
    · intro h; rw [← hcoord η, h]; rfl
    · intro h; exact DFunLike.coe_injective (by rw [hcoord η, h, Finsupp.coe_zero])
  have hrepr : ∀ q : ℍ[ℝ], qRealBasis.repr q 0 = q.re ∧ qRealBasis.repr q 1 = q.imI ∧
      qRealBasis.repr q 2 = q.imJ ∧ qRealBasis.repr q 3 = q.imK := fun q ↦ by
    simp [qRealBasis_def, QuaternionAlgebra.coe_basisOneIJK_repr]
  ext η; rw [hker_iff, Submodule.mem_span_singleton]
  constructor
  · intro hmul
    have h0 := congr_fun hmul 0; have h1 := congr_fun hmul 1; have h2 := congr_fun hmul 2
    simp [schurMat_aStar, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      (hrepr η).1, (hrepr η).2.1, (hrepr η).2.2.1, (hrepr η).2.2.2] at h0 h1 h2
    refine ⟨η.imK, ?_⟩
    ext <;> simp [etaStar] <;> linarith
  · rintro ⟨t, rfl⟩
    have hrt : ⇑(qRealBasis.repr (t • etaStar)) =
        ![-(t * (Real.sqrt 22 / 4)), 0, -(t * (Real.sqrt 6 / 4)), t] := funext fun i ↦ by
      fin_cases i <;> simp [qRealBasis_def, QuaternionAlgebra.coe_basisOneIJK_repr, etaStar]
    rw [hrt]
    funext i
    fin_cases i
    · simp [schurMat_aStar, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
    · simp [schurMat_aStar, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · simp [schurMat_aStar, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
    · simp [schurMat_aStar, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      linear_combination 2 * t * hcb

/-- The Schur complement $\mathcal{S}(\mathbf{a}_*)$ has one-dimensional real kernel. -/
theorem finrank_ker_schurOp_aStar : Module.finrank ℝ (LinearMap.ker (schurOp aStar)) = 1 := by
  rw [ker_schurOp_aStar]
  refine finrank_span_singleton fun h0 ↦ ?_
  have h1 := congrArg QuaternionAlgebra.imK h0; simp [etaStar] at h1

/-- The fixed-sector block operator $P_{\mathbf{a}_*}|_{W_{\mathbf{1}}}$ has one-dimensional real
kernel. -/
theorem finrank_ker_fixedSectorBlockOp_aStar :
    Module.finrank ℝ (LinearMap.ker (fixedSectorBlockOp aStar)) = 1 := by
  have hN : invN aStar ≠ 0 := by rw [invN_aStar]; norm_num
  have hN3 : invN3 aStar ≠ 0 := by rw [invN3_aStar]; norm_num
  rw [LinearEquiv.finrank_eq (kerFixedSectorEquivKerSchur aStar hN hN3),
    finrank_ker_schurOp_aStar]

/-- Evaluation of the one-step singlet quartic at $(-3/2, \sqrt{7}/2)$. -/
theorem p1Poly_aStar_imNorm : p1Poly (-3 / 2) (Real.sqrt 7 / 2) = 32 := by
  rw [p1Poly_def]
  have hsq : (Real.sqrt 7 / 2) ^ 2 = 7 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]; norm_num
  have h4 : (Real.sqrt 7 / 2) ^ 4 = 49 / 16 := by
    rw [show (Real.sqrt 7 / 2) ^ 4 = ((Real.sqrt 7 / 2) ^ 2) ^ 2 by ring, hsq]; norm_num
  rw [hsq, h4]; norm_num

end OneStepAndExample

end Papers.arxiv_2610_26613
