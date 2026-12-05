module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janina Reuter, "Computing the Determinant
   via the Generalized Euclidean Algorithm", arXiv:2608.21932, https://arxiv.org/abs/2608.21932.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Exponent
public import CslibFrontier.Computability.RAM.Cost
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import PaperLib.LinearAlgebra.Matrix.IntegerLattice
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.NineQuarters
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.StrassenRank
import CslibFrontier.Computability.Circuit.Arithmetic.Synthesis
import CslibFrontier.Computability.Circuit.Inputization
import CslibFrontier.Computability.Circuit.Synthesis
import CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.RootBound
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue

/-!
# Foundations for Determinant Computation via the Generalized Euclidean Algorithm

Core algebraic, geometric, and complexity-theoretic foundations for Janina Reuter,
"Computing the Determinant via the Generalized Euclidean Algorithm" (`arXiv:2608.21932`).

## Main definitions

* `matInfNorm`, `matBitSize`: matrix infinity norm `‖A‖_∞` and bit-length `⌊log₂ ‖A‖_∞⌋ + 1 ≥ 1`
  via `Cslib.RAM.bitLength`.
* `ratMatrixDenLcm`, `clearRatMatrixDen`: least common multiple of denominators of a rational
  matrix and its denominator-cleared integer scaling.
* `colLattice`, `colConcat`, `IsUnimodular`: integer column lattice `ℒ(A)`, horizontal column
  concatenation `A ∪ B`, and unimodularity `|det U| = 1`.
* `ComputesRectMatMul`, `AdmissibleRectExponent`, `rectOmega`: rectangular matrix multiplication
  exponent `ω(k)` for multiplying `n × n` by `n × n^k` matrices, extending
  `Cslib.Circuits.Arithmetic.MatrixMultiplication.omega`.
* `IsSoftO`, `IsSoftO2`, `IsSoftO3`: soft-O (`Õ`) complexity bounds hiding polylogarithmic
  factors.

## Main results

* `hadamard_det_sq_le_int`, `natAbs_det_le_pow_mul_infNorm`: Hadamard's determinant inequality
  and the explicit bound `|det B| ≤ (d · ‖B‖_∞)^d` (§1, §2.1).
* `cramer_rule_rat`: Cramer's rule over `ℚ` for nonsingular integer matrices (Fact 1, §2.2).
* `ratMatrixDenLcm_inv_dvd_det`, `ratMatrixDenLcm_inv_le_hadamard`,
  `matInfNorm_clearRatMatrixDen_inv_le_hadamard`, `mul_eq_one_iff_clearRatMatrixDen`:
  Cramer/Hadamard denominator and numerator bounds for `B⁻¹` (used in Lemma 3, §2.1).
* `colLattice_fromCols_one_eq_top`, `isUnimodular_of_colLattice_eq_top`,
  `volume_parallelepiped_eq_abs_det`: lattice generation `ℒ(B ∪ I_d) = ℤ^d`, unimodularity of
  integer lattice bases, and parallelepiped volume `vol(Π(B)) = |det B|` (§1, §2).
* `rectOmega_one_eq_omega`, `three_le_rectOmega_two`, `omega_le_rectOmega_two`,
  `rectOmega_two_le_omega_add_one`, `rectOmega_two_rat_le_thirteen_quarters`: fundamental
  inequalities for `ω(2)` and `ω`.
-/

public section

namespace Papers.arxiv_2608_21932

open Matrix Finset Cslib.Circuits Cslib.Circuits.Arithmetic.MatrixMultiplication
open scoped BigOperators

/-! ### Matrix Infinity Norm and Bit-Length -/

/-- The infinity norm `‖A‖_∞ = max_{i,j} |A_{ij}|` of an integer matrix `A ∈ ℤ^{d × m}`. -/
@[expose] def matInfNorm {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℤ) : ℕ :=
  Finset.univ.sup fun p : Fin d × Fin m ↦ (A p.1 p.2).natAbs

/-- Every entry of `A` has absolute value at most `matInfNorm A`. -/
theorem natAbs_entry_le_matInfNorm {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℤ)
    (i : Fin d) (j : Fin m) : (A i j).natAbs ≤ matInfNorm A :=
  Finset.le_sup (f := fun p : Fin d × Fin m ↦ (A p.1 p.2).natAbs) (Finset.mem_univ (i, j))

/-- Every entry of `A` satisfies `|A i j| ≤ (matInfNorm A : ℤ)`. -/
theorem abs_entry_le_matInfNorm {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℤ)
    (i : Fin d) (j : Fin m) : |A i j| ≤ (matInfNorm A : ℤ) := by
  have h := natAbs_entry_le_matInfNorm A i j
  have habs : |A i j| = ((A i j).natAbs : ℤ) := Int.abs_eq_natAbs (A i j)
  rw [habs]
  exact_mod_cast h

/-- If every entry of `A` has `natAbs ≤ B`, then `matInfNorm A ≤ B`. -/
theorem matInfNorm_le_of_forall {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℤ) {B : ℕ}
    (h : ∀ i j, (A i j).natAbs ≤ B) : matInfNorm A ≤ B :=
  Finset.sup_le fun p _ ↦ h p.1 p.2

/-- The infinity norm of the `d × d` identity matrix is at most `1`. -/
theorem matInfNorm_one_le (d : ℕ) : matInfNorm (1 : Matrix (Fin d) (Fin d) ℤ) ≤ 1 := by
  refine matInfNorm_le_of_forall _ fun i j ↦ ?_
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- The infinity norm of the `d × d` identity matrix equals `1` for `d ≥ 1`. -/
theorem matInfNorm_one {d : ℕ} (hd : 1 ≤ d) : matInfNorm (1 : Matrix (Fin d) (Fin d) ℤ) = 1 := by
  apply le_antisymm (matInfNorm_one_le d)
  let i0 : Fin d := ⟨0, hd⟩
  have h := natAbs_entry_le_matInfNorm (1 : Matrix (Fin d) (Fin d) ℤ) i0 i0
  simpa [Matrix.one_apply] using h

/-- Bit-length `⌊log₂ ‖A‖_∞⌋ + 1 ≥ 1` of the largest entry of `A`, using `Cslib.RAM.bitLength`. -/
@[expose] def matBitSize {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℤ) : ℕ :=
  Cslib.RAM.bitLength (matInfNorm A)

/-- The matrix bit-size is always at least `1`. -/
theorem one_le_matBitSize {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℤ) : 1 ≤ matBitSize A :=
  Cslib.RAM.one_le_bitLength _

/-- `matInfNorm A < 2 ^ matBitSize A`. -/
theorem matInfNorm_lt_two_pow_matBitSize {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℤ) :
    matInfNorm A < 2 ^ matBitSize A :=
  Cslib.RAM.lt_two_pow_bitLength _

/-- `matBitSize A` equals `Cslib.RAM.bitLength (matInfNorm A)`. -/
theorem matBitSize_eq_bitLength {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℤ) :
    matBitSize A = Cslib.RAM.bitLength (matInfNorm A) :=
  rfl

/-- `matBitSize (1 : Matrix (Fin d) (Fin d) ℤ) = 1` for `d ≥ 1`. -/
theorem matBitSize_one {d : ℕ} (hd : 1 ≤ d) :
    matBitSize (1 : Matrix (Fin d) (Fin d) ℤ) = 1 := by
  rw [matBitSize_eq_bitLength, matInfNorm_one hd]
  decide

/-- Monotonicity of `matBitSize` with respect to an upper bound on `matInfNorm`. -/
theorem matBitSize_le_bitLength_of_infNorm_le {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℤ) {B : ℕ}
    (h : matInfNorm A ≤ B) : matBitSize A ≤ Cslib.RAM.bitLength B :=
  Cslib.RAM.bitLength_mono h

/-! ### Hadamard's Determinant Bound -/

/-- **Hadamard's inequality** (§1, `main.tex:211-212`) for integer matrices:
`det(B)^2 ≤ ∏_j ∑_i B_{ij}^2` (equivalently `|det(B)| ≤ ∏_j ‖b_j‖₂`). -/
theorem hadamard_det_sq_le_int {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) :
    (B.det : ℝ) ^ 2 ≤ ∏ j : Fin d, ∑ i : Fin d, (B i j : ℝ) ^ 2 := by
  let Bℂ : Matrix (Fin d) (Fin d) ℂ := Bᵀ.map (Int.cast : ℤ → ℂ)
  have hhad := Matrix.hadamard_det_sq_le Bℂ
  have hdet : Bℂ.det = (B.det : ℂ) := by
    have h1 : Bℂ.det = (Bᵀ.det : ℂ) := by
      simpa [Bℂ] using (RingHom.map_det (Int.castRingHom ℂ) Bᵀ).symm
    rw [h1, Matrix.det_transpose]
  rw [hdet] at hhad
  have hlhs : ‖(B.det : ℂ)‖ ^ 2 = (B.det : ℝ) ^ 2 := by
    rw [Complex.norm_intCast, sq_abs]
  rw [hlhs] at hhad
  refine hhad.trans_eq ?_
  refine Finset.prod_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Bℂ, Matrix.map_apply, Matrix.transpose_apply, Complex.norm_intCast, sq_abs]

/-- **Explicit Hadamard / row-sum bound** (§1.1 `main.tex:268`, §2.1 `main.tex:417`):
for `B ∈ ℤ^{d × d}`, `|det B| ≤ (d · ‖B‖_∞)^d`. -/
theorem natAbs_det_le_pow_mul_infNorm {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) :
    B.det.natAbs ≤ (d * matInfNorm B) ^ d := by
  have htau : |B.det| ≤ ∏ i : Fin d, ∑ j : Fin d, |B i j| :=
    Matrix.abs_det_le_prod_sum_abs B
  have hprod : (∏ i : Fin d, ∑ j : Fin d, |B i j|) ≤ ((d * matInfNorm B : ℕ) : ℤ) ^ d := by
    have hrow : ∀ i : Fin d, ∑ j : Fin d, |B i j| ≤ ((d * matInfNorm B : ℕ) : ℤ) := fun i ↦ by
      calc ∑ j : Fin d, |B i j|
          ≤ ∑ _j : Fin d, (matInfNorm B : ℤ) :=
            Finset.sum_le_sum fun j _ ↦ abs_entry_le_matInfNorm B i j
        _ = (d : ℤ) * (matInfNorm B : ℤ) := by
            simp [Finset.sum_const, Finset.card_univ]
        _ = ((d * matInfNorm B : ℕ) : ℤ) := by push_cast; rfl
    calc ∏ i : Fin d, ∑ j : Fin d, |B i j|
        ≤ ∏ _i : Fin d, ((d * matInfNorm B : ℕ) : ℤ) :=
          Finset.prod_le_prod₀ (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _)
            (fun i _ ↦ hrow i)
      _ = ((d * matInfNorm B : ℕ) : ℤ) ^ d := by
          simp [Finset.prod_const, Finset.card_univ]
  have hle : (B.det.natAbs : ℤ) ≤ (((d * matInfNorm B) ^ d : ℕ) : ℤ) := by
    rw [← Int.abs_eq_natAbs]
    calc |B.det| ≤ ((d * matInfNorm B : ℕ) : ℤ) ^ d := htau.trans hprod
      _ = (((d * matInfNorm B) ^ d : ℕ) : ℤ) := by push_cast; rfl
  exact_mod_cast hle

/-- Bound on every entry of the adjugate matrix `adj(B)` for nonzero `B`:
`|adj(B)_{ij}| ≤ (d · ‖B‖_∞)^d`. -/
theorem natAbs_adjugate_entry_le_hadamard {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ)
    (hnorm : matInfNorm B ≠ 0) (i j : Fin d) :
    (B.adjugate i j).natAbs ≤ (d * matInfNorm B) ^ d := by
  have hval : B.adjugate i j = (B.updateCol i (Pi.single j 1)).det := by
    have h1 : B.cramer (Pi.single j 1) i = (B.updateCol i (Pi.single j 1)).det :=
      Matrix.cramer_apply B (Pi.single j 1) i
    rw [Matrix.cramer_eq_adjugate_mulVec] at h1
    simpa [Matrix.mulVec_single] using h1
  rw [hval]
  let M : Matrix (Fin d) (Fin d) ℤ := B.updateCol i (Pi.single j 1)
  have htau : |M.det| ≤ ∏ c : Fin d, ∑ r : Fin d, |M r c| :=
    Matrix.abs_det_le_prod_sum_abs' M
  have hcol : ∀ c : Fin d, ∑ r : Fin d, |M r c| ≤ ((d * matInfNorm B : ℕ) : ℤ) := fun c ↦ by
    by_cases hc : c = i
    · subst hc
      have hsum : ∑ r : Fin d, |M r c| = 1 := by
        simp [M, Matrix.updateCol_self, Pi.single_apply, apply_ite abs]
      rw [hsum]
      have hd1 : 1 ≤ d := Fin.pos j
      have h1 : 1 ≤ d * matInfNorm B := Nat.mul_pos hd1 (Nat.pos_of_ne_zero hnorm)
      exact_mod_cast h1
    · calc ∑ r : Fin d, |M r c|
          = ∑ r : Fin d, |B r c| := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp [M, Matrix.updateCol_ne hc]
        _ ≤ ∑ _r : Fin d, (matInfNorm B : ℤ) :=
            Finset.sum_le_sum fun r _ ↦ abs_entry_le_matInfNorm B r c
        _ = ((d * matInfNorm B : ℕ) : ℤ) := by
            simp [Finset.sum_const, Finset.card_univ]
  have hprod : (∏ c : Fin d, ∑ r : Fin d, |M r c|) ≤ ((d * matInfNorm B : ℕ) : ℤ) ^ d := by
    calc ∏ c : Fin d, ∑ r : Fin d, |M r c|
        ≤ ∏ _c : Fin d, ((d * matInfNorm B : ℕ) : ℤ) :=
          Finset.prod_le_prod₀ (fun c _ ↦ Finset.sum_nonneg fun r _ ↦ abs_nonneg _)
            (fun c _ ↦ hcol c)
      _ = ((d * matInfNorm B : ℕ) : ℤ) ^ d := by
          simp [Finset.prod_const, Finset.card_univ]
  have hle : (M.det.natAbs : ℤ) ≤ (((d * matInfNorm B) ^ d : ℕ) : ℤ) := by
    rw [← Int.abs_eq_natAbs]
    calc |M.det| ≤ ((d * matInfNorm B : ℕ) : ℤ) ^ d := htau.trans hprod
      _ = (((d * matInfNorm B) ^ d : ℕ) : ℤ) := by push_cast; rfl
  exact_mod_cast hle

/-! ### Fact 1: Cramer's Rule and Rational Matrix Denominator Clearing -/

/-- **Fact 1 (Cramer's rule, §2.2 `main.tex:429-432`)**: for a nonsingular integer matrix
`A ∈ ℤ^{d × d}` (`A.det ≠ 0`) and right-hand side `b ∈ ℤ^d`, the unique rational solution
`x = A⁻¹ b ∈ ℚ^d` has individual entries `x_i = det(A \ a_i ∪ b) / det(A)`. -/
theorem cramer_rule_rat {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0)
    (b : Fin d → ℤ) (i : Fin d) :
    ((A.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ (fun k ↦ (b k : ℚ))) i =
      ((A.updateCol i b).det : ℚ) / (A.det : ℚ) := by
  let AQ : Matrix (Fin d) (Fin d) ℚ := A.map (Int.cast : ℤ → ℚ)
  let bQ : Fin d → ℚ := fun k ↦ (b k : ℚ)
  have hdetQ : AQ.det = (A.det : ℚ) := by
    simpa [AQ] using (RingHom.map_det (Int.castRingHom ℚ) A).symm
  have hdet_ne : AQ.det ≠ 0 := by rw [hdetQ]; exact_mod_cast hA
  have hinv : AQ⁻¹ = AQ.det⁻¹ • AQ.adjugate := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [show ((A.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ fun k ↦ (b k : ℚ)) i = (AQ⁻¹ *ᵥ bQ) i from rfl]
  rw [hinv, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← Matrix.cramer_eq_adjugate_mulVec,
    Matrix.cramer_apply, hdetQ, inv_mul_eq_div]
  congr 1
  have hupd : AQ.updateCol i bQ = (A.updateCol i b).map (Int.cast : ℤ → ℚ) := by
    ext r c
    by_cases hc : c = i
    · subst hc; simp [AQ, bQ, Matrix.updateCol_self]
    · simp [AQ, Matrix.updateCol_ne hc]
  rw [hupd]
  simpa using (RingHom.map_det (Int.castRingHom ℚ) (A.updateCol i b)).symm

/-- Uniqueness form of Cramer's rule: if `A x = b` over `ℚ` with `A.det ≠ 0`, then
`x_i = det(A \ a_i ∪ b) / det(A)`. -/
theorem cramer_rule_of_mulVec {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0)
    (b : Fin d → ℤ) (x : Fin d → ℚ)
    (hx : (A.map (Int.cast : ℤ → ℚ)) *ᵥ x = fun k ↦ (b k : ℚ)) (i : Fin d) :
    x i = ((A.updateCol i b).det : ℚ) / (A.det : ℚ) := by
  let AQ : Matrix (Fin d) (Fin d) ℚ := A.map (Int.cast : ℤ → ℚ)
  have hdetQ : AQ.det ≠ 0 := by
    have h1 : AQ.det = (A.det : ℚ) := by
      simpa [AQ] using (RingHom.map_det (Int.castRingHom ℚ) A).symm
    rw [h1]; exact_mod_cast hA
  have hunit : IsUnit AQ.det := isUnit_iff_ne_zero.mpr hdetQ
  have hxinv : x = AQ⁻¹ *ᵥ (fun k ↦ (b k : ℚ)) := by
    rw [← hx, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul AQ hunit, Matrix.one_mulVec]
  rw [hxinv]
  exact cramer_rule_rat A hA b i

/-- Least common multiple of the reduced denominators of all entries of a rational matrix. -/
@[expose] def ratMatrixDenLcm {d m : ℕ} (X : Matrix (Fin d) (Fin m) ℚ) : ℕ :=
  Finset.univ.lcm fun p : Fin d × Fin m ↦ (X p.1 p.2).den

/-- The lcm of denominators of a rational matrix is always strictly positive. -/
theorem ratMatrixDenLcm_pos {d m : ℕ} (X : Matrix (Fin d) (Fin m) ℚ) :
    0 < ratMatrixDenLcm X := by
  refine Nat.pos_of_ne_zero ?_
  intro h0
  rw [ratMatrixDenLcm, Finset.lcm_eq_zero_iff] at h0
  obtain ⟨p, _, hp⟩ := h0
  exact (X p.1 p.2).den_nz hp

/-- Every entry denominator divides `ratMatrixDenLcm X`. -/
theorem den_dvd_ratMatrixDenLcm {d m : ℕ} (X : Matrix (Fin d) (Fin m) ℚ)
    (i : Fin d) (j : Fin m) : (X i j).den ∣ ratMatrixDenLcm X :=
  Finset.dvd_lcm (f := fun p : Fin d × Fin m ↦ (X p.1 p.2).den) (Finset.mem_univ (i, j))

/-- The integer matrix `L · X` obtained by multiplying `X` by `L = ratMatrixDenLcm X`. -/
@[expose] def clearRatMatrixDen {d m : ℕ} (X : Matrix (Fin d) (Fin m) ℚ) :
    Matrix (Fin d) (Fin m) ℤ :=
  Matrix.of fun i j ↦ (X i j).num * ((ratMatrixDenLcm X / (X i j).den : ℕ) : ℤ)

/-- Casting `clearRatMatrixDen X` to `ℚ` equals `(ratMatrixDenLcm X : ℚ) • X`. -/
theorem clearRatMatrixDen_map_rat {d m : ℕ} (X : Matrix (Fin d) (Fin m) ℚ) :
    (clearRatMatrixDen X).map (Int.cast : ℤ → ℚ) = (ratMatrixDenLcm X : ℚ) • X := by
  ext i j
  simp only [clearRatMatrixDen, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul, Int.cast_mul, Int.cast_natCast]
  have hdvd : (X i j).den ∣ ratMatrixDenLcm X := den_dvd_ratMatrixDenLcm X i j
  have hden0 : ((X i j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (X i j).den_nz
  have hmul : ((ratMatrixDenLcm X / (X i j).den : ℕ) : ℚ) * ((X i j).den : ℚ) =
      (ratMatrixDenLcm X : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  calc ((X i j).num : ℚ) * ((ratMatrixDenLcm X / (X i j).den : ℕ) : ℚ)
      = ((X i j).num : ℚ) * ((ratMatrixDenLcm X / (X i j).den : ℕ) : ℚ) *
          ((X i j).den : ℚ) / ((X i j).den : ℚ) := by
            rw [mul_div_cancel_right₀ _ hden0]
    _ = ((X i j).num : ℚ) * (((ratMatrixDenLcm X / (X i j).den : ℕ) : ℚ) *
          ((X i j).den : ℚ)) / ((X i j).den : ℚ) := by ring
    _ = ((X i j).num : ℚ) * (ratMatrixDenLcm X : ℚ) / ((X i j).den : ℚ) := by rw [hmul]
    _ = (ratMatrixDenLcm X : ℚ) * (((X i j).num : ℚ) / ((X i j).den : ℚ)) := by ring
    _ = (ratMatrixDenLcm X : ℚ) * X i j := by rw [Rat.num_div_den]

/-- Checking `B * X = I_d` over `ℚ` is equivalent to checking the integer matrix product
`B * clearRatMatrixDen X = (ratMatrixDenLcm X : ℤ) • I_d`. -/
theorem mul_eq_one_iff_clearRatMatrixDen {d : ℕ}
    (B : Matrix (Fin d) (Fin d) ℤ) (X : Matrix (Fin d) (Fin d) ℚ) :
    (B.map (Int.cast : ℤ → ℚ)) * X = 1 ↔
      B * clearRatMatrixDen X = (ratMatrixDenLcm X : ℤ) • (1 : Matrix (Fin d) (Fin d) ℤ) := by
  have hLpos : (ratMatrixDenLcm X : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ratMatrixDenLcm_pos X).ne'
  have hmap : ((B * clearRatMatrixDen X).map (Int.cast : ℤ → ℚ)) =
      (ratMatrixDenLcm X : ℚ) • ((B.map (Int.cast : ℤ → ℚ)) * X) := by
    have hmul : (B * clearRatMatrixDen X).map (Int.cast : ℤ → ℚ) =
        (B.map (Int.cast : ℤ → ℚ)) * ((clearRatMatrixDen X).map (Int.cast : ℤ → ℚ)) := by
      ext i j
      simpa using RingHom.map_matrix_mul B (clearRatMatrixDen X) i j (Int.castRingHom ℚ)
    rw [hmul, clearRatMatrixDen_map_rat, Matrix.mul_smul]
  constructor
  · intro hBX
    apply Matrix.ext
    intro i j
    have hq : ((B * clearRatMatrixDen X) i j : ℚ) =
        (((ratMatrixDenLcm X : ℤ) • (1 : Matrix (Fin d) (Fin d) ℤ)) i j : ℚ) := by
      have := congrFun (congrFun hmap i) j
      simp only [Matrix.map_apply, hBX, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply] at this ⊢
      rw [this]
      split_ifs <;> simp
    exact_mod_cast hq
  · intro hBN
    have hq : (ratMatrixDenLcm X : ℚ) • ((B.map (Int.cast : ℤ → ℚ)) * X) =
        (ratMatrixDenLcm X : ℚ) • (1 : Matrix (Fin d) (Fin d) ℚ) := by
      rw [← hmap, hBN]
      ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> simp
    exact smul_right_injective (Matrix (Fin d) (Fin d) ℚ) hLpos hq

/-- For a nonsingular integer matrix `B`, the lcm of denominators of `B⁻¹` divides `|det B|`. -/
theorem ratMatrixDenLcm_inv_dvd_det {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) (hB : B.det ≠ 0) :
    ratMatrixDenLcm (B.map (Int.cast : ℤ → ℚ))⁻¹ ∣ B.det.natAbs := by
  refine Finset.lcm_dvd fun p _ ↦ ?_
  have h1 : (B.map (Int.cast : ℤ → ℚ))⁻¹ p.1 p.2 =
      ((B.adjugate p.1 p.2 : ℚ) / (B.det : ℚ)) := by
    have hdet : (B.map (Int.cast : ℤ → ℚ)).det = (B.det : ℚ) := by
      simpa using (RingHom.map_det (Int.castRingHom ℚ) B).symm
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, hdet, inv_mul_eq_div]
    congr 1
    have hadj : (B.map (Int.cast : ℤ → ℚ)).adjugate = B.adjugate.map (Int.cast : ℤ → ℚ) := by
      simpa using (RingHom.map_adjugate (Int.castRingHom ℚ) B).symm
    rw [hadj, Matrix.map_apply]
  rw [h1]
  have hmul : ((B.adjugate p.1 p.2 : ℚ) / (B.det : ℚ)) * (B.det : ℚ) = (B.adjugate p.1 p.2 : ℚ) :=
    div_mul_cancel₀ _ (Int.cast_ne_zero.mpr hB)
  have hdvdZ : (((B.adjugate p.1 p.2 : ℚ) / (B.det : ℚ)).den : ℤ) ∣ B.det := by
    have hq := Rat.mul_den_eq_num ((B.adjugate p.1 p.2 : ℚ) / (B.det : ℚ))
    have hEq : (((B.adjugate p.1 p.2 : ℚ) / (B.det : ℚ)).num : ℚ) * (B.det : ℚ) =
        (B.adjugate p.1 p.2 : ℚ) *
          (((B.adjugate p.1 p.2 : ℚ) / (B.det : ℚ)).den : ℚ) := by
      calc (((B.adjugate p.1 p.2 : ℚ) / (B.det : ℚ)).num : ℚ) * (B.det : ℚ)
          = (((B.adjugate p.1 p.2 : ℚ) / (B.det : ℚ)) *
              (((B.adjugate p.1 p.2 : ℚ) / (B.det : ℚ)).den : ℚ)) * (B.det : ℚ) := by
                rw [hq]
        _ = (((B.adjugate p.1 p.2 : ℚ) / (B.det : ℚ)) * (B.det : ℚ)) *
              (((B.adjugate p.1 p.2 : ℚ) / (B.det : ℚ)).den : ℚ) := by ring
        _ = (B.adjugate p.1 p.2 : ℚ) *
              (((B.adjugate p.1 p.2 : ℚ) / (B.det : ℚ)).den : ℚ) := by rw [hmul]
    have hEqZ : ((B.adjugate p.1 p.2 : ℚ) / (B.det : ℚ)).num * B.det =
        B.adjugate p.1 p.2 * (((B.adjugate p.1 p.2 : ℚ) / (B.det : ℚ)).den : ℤ) := by
      exact_mod_cast hEq
    have hcop : IsCoprime (((B.adjugate p.1 p.2 : ℚ) / (B.det : ℚ)).den : ℤ)
        ((B.adjugate p.1 p.2 : ℚ) / (B.det : ℚ)).num := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm, Int.gcd, Int.natAbs_natCast]
      exact ((B.adjugate p.1 p.2 : ℚ) / (B.det : ℚ)).reduced
    exact hcop.dvd_of_dvd_mul_left ⟨B.adjugate p.1 p.2, by linarith⟩
  exact Int.natCast_dvd.mp hdvdZ

/-- Cramer/Hadamard bound on the denominator lcm of `B⁻¹` (used in Lemma 3, `main.tex:417`):
`ratMatrixDenLcm (B⁻¹) ≤ (d · ‖B‖_∞)^d`. -/
theorem ratMatrixDenLcm_inv_le_hadamard {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) (hB : B.det ≠ 0) :
    ratMatrixDenLcm (B.map (Int.cast : ℤ → ℚ))⁻¹ ≤ (d * matInfNorm B) ^ d := by
  have hdvd := ratMatrixDenLcm_inv_dvd_det B hB
  have hpos : 0 < B.det.natAbs := Int.natAbs_pos.mpr hB
  exact (Nat.le_of_dvd hpos hdvd).trans (natAbs_det_le_pow_mul_infNorm B)

/-- Cramer/Hadamard bound on the denominator-cleared integer inverse `L · B⁻¹` (used in Lemma 3,
`main.tex:417`): `‖clearRatMatrixDen (B⁻¹)‖_∞ ≤ (d · ‖B‖_∞)^d` for every nonsingular `B`. -/
theorem matInfNorm_clearRatMatrixDen_inv_le_hadamard {d : ℕ}
    (B : Matrix (Fin d) (Fin d) ℤ) (hB : B.det ≠ 0) :
    matInfNorm (clearRatMatrixDen (B.map (Int.cast : ℤ → ℚ))⁻¹) ≤ (d * matInfNorm B) ^ d := by
  refine matInfNorm_le_of_forall _ fun i j ↦ ?_
  have hclear := clearRatMatrixDen_map_rat (B.map (Int.cast : ℤ → ℚ))⁻¹
  have hL_le : ratMatrixDenLcm (B.map (Int.cast : ℤ → ℚ))⁻¹ ≤ B.det.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hB) (ratMatrixDenLcm_inv_dvd_det B hB)
  have hdet : (B.map (Int.cast : ℤ → ℚ)).det = (B.det : ℚ) := by
    simpa using (RingHom.map_det (Int.castRingHom ℚ) B).symm
  have hadj : (B.map (Int.cast : ℤ → ℚ)).adjugate = B.adjugate.map (Int.cast : ℤ → ℚ) := by
    simpa using (RingHom.map_adjugate (Int.castRingHom ℚ) B).symm
  have hq : ((clearRatMatrixDen (B.map (Int.cast : ℤ → ℚ))⁻¹ i j : ℤ) : ℚ) * (B.det : ℚ) =
      (ratMatrixDenLcm (B.map (Int.cast : ℤ → ℚ))⁻¹ : ℚ) * (B.adjugate i j : ℚ) := by
    have h1 := congrFun (congrFun hclear i) j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h1
    rw [h1, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, hdet, hadj,
      Matrix.map_apply]
    have hB0 : (B.det : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hB
    field_simp [hB0]
  have hz : clearRatMatrixDen (B.map (Int.cast : ℤ → ℚ))⁻¹ i j * B.det =
      (ratMatrixDenLcm (B.map (Int.cast : ℤ → ℚ))⁻¹ : ℤ) * B.adjugate i j := by
    exact_mod_cast hq
  have hnat : (clearRatMatrixDen (B.map (Int.cast : ℤ → ℚ))⁻¹ i j).natAbs * B.det.natAbs =
      ratMatrixDenLcm (B.map (Int.cast : ℤ → ℚ))⁻¹ * (B.adjugate i j).natAbs := by
    have := congrArg Int.natAbs hz
    simpa [Int.natAbs_mul] using this
  have hle_adj : (clearRatMatrixDen (B.map (Int.cast : ℤ → ℚ))⁻¹ i j).natAbs ≤
      (B.adjugate i j).natAbs := by
    have hpos : 0 < B.det.natAbs := Int.natAbs_pos.mpr hB
    have hmul_le : (clearRatMatrixDen (B.map (Int.cast : ℤ → ℚ))⁻¹ i j).natAbs * B.det.natAbs ≤
        (B.adjugate i j).natAbs * B.det.natAbs := by
      rw [hnat, mul_comm (B.adjugate i j).natAbs]
      exact Nat.mul_le_mul_right _ hL_le
    exact Nat.le_of_mul_le_mul_right hmul_le hpos
  have hnorm_ne : matInfNorm B ≠ 0 := by
    intro h0
    have hB0 : B = 0 := by
      ext r s
      have hr : (B r s).natAbs = 0 := Nat.eq_zero_of_le_zero (h0 ▸ natAbs_entry_le_matInfNorm B r s)
      exact Int.natAbs_eq_zero.mp hr
    have : Nonempty (Fin d) := ⟨i⟩
    rw [hB0, Matrix.det_zero] at hB
    exact hB rfl
  exact hle_adj.trans (natAbs_adjugate_entry_le_hadamard B hnorm_ne i j)

/-! ### Column Lattices, Unimodularity, and Parallelepiped Volume -/

/-- The integer lattice `ℒ(A) = {A x | x ∈ ℤ^n}` generated by the columns of `A ∈ ℤ^{d × n}`
(§1.2, `main.tex:288-291`). -/
@[expose] def colLattice {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℤ) : AddSubgroup (Fin d → ℤ) :=
  (LinearMap.range A.mulVecLin).toAddSubgroup

/-- Membership characterization `v ∈ ℒ(A) ↔ ∃ x, A x = v`. -/
theorem mem_colLattice_iff {d n : ℕ} {A : Matrix (Fin d) (Fin n) ℤ} {v : Fin d → ℤ} :
    v ∈ colLattice A ↔ ∃ x : Fin n → ℤ, A *ᵥ x = v :=
  Iff.rfl

/-- For a square integer matrix `B`, `colLattice B` coincides with `PaperLib`'s
`Matrix.intLatticeSubgroup B`. -/
theorem colLattice_eq_intLatticeSubgroup {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) :
    colLattice B = Matrix.intLatticeSubgroup B :=
  rfl

/-- Column concatenation `A ∪ B` of two matrices with `d` rows (`main.tex:297`), indexed by
`Fin (n + m)`. -/
@[expose] def colConcat {d n m : ℕ} (A : Matrix (Fin d) (Fin n) ℤ)
    (B : Matrix (Fin d) (Fin m) ℤ) : Matrix (Fin d) (Fin (n + m)) ℤ :=
  Matrix.of fun i k ↦ Sum.elim (A i) (B i) (finSumFinEquiv.symm k)

/-- Every vector in `ℒ(B)` belongs to `ℒ(B ∪ C)`. -/
theorem colLattice_le_colConcat_left {d n m : ℕ} (B : Matrix (Fin d) (Fin n) ℤ)
    (C : Matrix (Fin d) (Fin m) ℤ) : colLattice B ≤ colLattice (colConcat B C) := by
  intro v ⟨x, hx⟩
  refine ⟨fun k ↦ Sum.elim x 0 (finSumFinEquiv.symm k), ?_⟩
  rw [← hx]
  ext i
  simp only [colConcat, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [← Equiv.sum_comp finSumFinEquiv]
  simp

/-- Every vector in `ℒ(C)` belongs to `ℒ(B ∪ C)`. -/
theorem colLattice_le_colConcat_right {d n m : ℕ} (B : Matrix (Fin d) (Fin n) ℤ)
    (C : Matrix (Fin d) (Fin m) ℤ) : colLattice C ≤ colLattice (colConcat B C) := by
  intro v ⟨y, hy⟩
  refine ⟨fun k ↦ Sum.elim 0 y (finSumFinEquiv.symm k), ?_⟩
  rw [← hy]
  ext i
  simp only [colConcat, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [← Equiv.sum_comp finSumFinEquiv]
  simp

/-- `ℒ(B ∪ C) = ℒ(B) ⊔ ℒ(C)`. -/
theorem colLattice_colConcat {d n m : ℕ} (B : Matrix (Fin d) (Fin n) ℤ)
    (C : Matrix (Fin d) (Fin m) ℤ) :
    colLattice (colConcat B C) = colLattice B ⊔ colLattice C := by
  apply le_antisymm
  · intro v ⟨z, hz⟩
    rw [← hz]
    have hsplit : (colConcat B C).mulVecLin z =
        B *ᵥ (fun j ↦ z (finSumFinEquiv (Sum.inl j))) +
        C *ᵥ (fun k ↦ z (finSumFinEquiv (Sum.inr k))) := by
      ext i
      simp only [colConcat, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Pi.add_apply]
      rw [← Equiv.sum_comp finSumFinEquiv]
      simp
    rw [hsplit]
    exact AddSubgroup.add_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩
  · exact sup_le (colLattice_le_colConcat_left B C) (colLattice_le_colConcat_right B C)

/-- `ℒ(B ∪ I_d) = ℤ^d` (§2 `main.tex:364`, §2.4 `main.tex:531`). -/
theorem colLattice_colConcat_one_eq_top {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) :
    colLattice (colConcat B (1 : Matrix (Fin d) (Fin d) ℤ)) = ⊤ := by
  rw [colLattice_colConcat, colLattice_eq_intLatticeSubgroup, colLattice_eq_intLatticeSubgroup,
    Matrix.intLatticeSubgroup_one, sup_top_eq]

/-- A square integer matrix `U ∈ ℤ^{d × d}` is unimodular if `|det U| = 1` (§1.1, §2.3). -/
@[expose] def IsUnimodular {d : ℕ} (U : Matrix (Fin d) (Fin d) ℤ) : Prop :=
  |U.det| = 1

/-- Unimodularity means `det U = 1 ∨ det U = -1`. -/
theorem isUnimodular_iff_det_eq {d : ℕ} {U : Matrix (Fin d) (Fin d) ℤ} :
    IsUnimodular U ↔ U.det = 1 ∨ U.det = -1 :=
  abs_eq (by norm_num : (0 : ℤ) ≤ 1)

/-- Unimodularity is equivalent to `U.det.natAbs = 1`. -/
theorem isUnimodular_iff_natAbs_det {d : ℕ} {U : Matrix (Fin d) (Fin d) ℤ} :
    IsUnimodular U ↔ U.det.natAbs = 1 := by
  rw [IsUnimodular, Int.abs_eq_natAbs]
  omega

/-- Any square integer matrix `S` generating `ℤ^d` (`ℒ(S) = ℤ^d`) is unimodular (§2 `main.tex:366`,
§2.2 `main.tex:451`, §2.3 `main.tex:489`). -/
theorem isUnimodular_of_colLattice_eq_top {d : ℕ} {S : Matrix (Fin d) (Fin d) ℤ}
    (hS : colLattice S = ⊤) : IsUnimodular S := by
  have htop : ∀ j : Fin d, ∃ x : Fin d → ℤ, S *ᵥ x = Pi.single j 1 := fun j ↦ by
    have : Pi.single j (1 : ℤ) ∈ colLattice S := by rw [hS]; trivial
    exact this
  choose T hT using htop
  have hST : S * (Matrix.of T)ᵀ = 1 := by
    ext i j
    have hij := congrFun (hT j) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply,
      eq_comm] using hij
  have hdet : S.det * (Matrix.of T)ᵀ.det = 1 := by
    rw [← Matrix.det_mul, hST, Matrix.det_one]
  exact isUnimodular_iff_det_eq.mpr (Int.eq_one_or_neg_one_of_mul_eq_one hdet)

/-- **Parallelepiped volume identity** (§1 `main.tex:221`, §2 `main.tex:366`):
the Lebesgue measure of the parallelepiped `Π(B)` spanned by the columns of `B ∈ ℤ^{d × d}`
equals `|det B|`. -/
theorem volume_parallelepiped_eq_abs_det {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) :
    MeasureTheory.volume (parallelepiped fun j : Fin d ↦ fun i : Fin d ↦ (B i j : ℝ)) =
      ENNReal.ofReal |(B.det : ℝ)| := by
  have hhaar := MeasureTheory.Measure.addHaar_parallelepiped (Pi.basisFun ℝ (Fin d))
    (fun j : Fin d ↦ fun i : Fin d ↦ (B i j : ℝ))
  have hvol : (Pi.basisFun ℝ (Fin d)).addHaar = MeasureTheory.volume := by
    rw [Module.Basis.addHaar_def, Module.Basis.parallelepiped_basisFun,
      MeasureTheory.addHaarMeasure_eq_volume_pi]
  rw [hvol] at hhaar
  rw [hhaar]
  congr 2
  have hdet : (Pi.basisFun ℝ (Fin d)).det (fun j i ↦ (B i j : ℝ)) =
      (B.map (Int.cast : ℤ → ℝ)).det := by
    rw [Module.Basis.det_apply]
    congr 1
  rw [hdet]
  simpa using (RingHom.map_det (Int.castRingHom ℝ) B).symm

/-! ### Rectangular Matrix Multiplication Exponent `ω(k)` and Soft-O Bounds -/

section RectMatMulExponent

variable (K : Type*) [CommSemiring K]

/-- Row-major entry extraction for an `m × p` matrix. -/
@[expose] def rectEntry {m p : ℕ} (A : Matrix (Fin m) (Fin p) K) (t : Fin (m * p)) : K :=
  A (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2

/-- Input vector for multiplying an `n × n` matrix `A` by an `n × n^k` matrix `B`. -/
@[expose] def rectMatrixInputs {n k : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin n) (Fin (n ^ k)) K) : Fin (n * n + n * n ^ k) → K :=
  Fin.append (rectEntry K A) (rectEntry K B)

/-- An arithmetic circuit computes `n × n` by `n × n^k` rectangular matrix multiplication. -/
@[expose] def ComputesRectMatMul {n k : ℕ}
    (C : Circuit (arithSignature K) (n * n + n * n ^ k) (n * n ^ k)) : Prop :=
  ∀ (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin (n ^ k)) K),
    C.eval (arithInterpretation K) (rectMatrixInputs K A B) = rectEntry K (A * B)

/-- `τ` is an admissible exponent for `n × n` by `n × n^k` rectangular matrix multiplication:
for every `ε > 0`, circuits of size `O(n^(τ + ε))` compute the product for all `n ≥ 1`. -/
@[expose] def AdmissibleRectExponent (k : ℕ) (τ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    ∃ C : Circuit (arithSignature K) (n * n + n * n ^ k) (n * n ^ k),
      ComputesRectMatMul K C ∧ (C.size : ℝ) ≤ c * (n : ℝ) ^ (τ + ε)

/-- **The rectangular matrix multiplication exponent `ω(k)`** (`main.tex:206, 253, 370`):
the infimum of admissible exponents for multiplying `n × n` by `n × n^k` matrices. -/
noncomputable def rectOmega (k : ℕ) : ℝ :=
  sInf {τ : ℝ | AdmissibleRectExponent K k τ}

variable {K}

private def rectLeftMatrix {n k : ℕ} (x : Fin (n * n + n * n ^ k) → K) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦ x (Fin.castAdd (n * n ^ k) (finProdFinEquiv (i, j)))

private def rectRightMatrix {n k : ℕ} (x : Fin (n * n + n * n ^ k) → K) :
    Matrix (Fin n) (Fin (n ^ k)) K :=
  Matrix.of fun i j ↦ x (Fin.natAdd (n * n) (finProdFinEquiv (i, j)))

private def rectMatMulFun (n k : ℕ) (t : Fin (n * n ^ k)) (x : Fin (n * n + n * n ^ k) → K) : K :=
  rectEntry K (rectLeftMatrix x * rectRightMatrix x) t

omit [CommSemiring K] in
private theorem rectLeftMatrix_inputs {n k : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin n) (Fin (n ^ k)) K) :
    rectLeftMatrix (rectMatrixInputs K A B) = A := by
  ext i j
  simp only [rectLeftMatrix, Matrix.of_apply, rectMatrixInputs, Fin.append_left, rectEntry,
    Equiv.symm_apply_apply]

omit [CommSemiring K] in
private theorem rectRightMatrix_inputs {n k : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin n) (Fin (n ^ k)) K) :
    rectRightMatrix (rectMatrixInputs K A B) = B := by
  ext i j
  simp only [rectRightMatrix, Matrix.of_apply, rectMatrixInputs, Fin.append_right, rectEntry,
    Equiv.symm_apply_apply]

omit [CommSemiring K] in
private theorem rectMatrixInputs_left_right {n k : ℕ} (x : Fin (n * n + n * n ^ k) → K) :
    rectMatrixInputs K (rectLeftMatrix x) (rectRightMatrix x) = x := by
  funext i
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
  · simp only [rectMatrixInputs, Fin.append_left, rectEntry, rectLeftMatrix, Matrix.of_apply,
      Prod.mk.eta, Equiv.apply_symm_apply]
  · simp only [rectMatrixInputs, Fin.append_right, rectEntry, rectRightMatrix, Matrix.of_apply,
      Prod.mk.eta, Equiv.apply_symm_apply]

private theorem rectMatMulFun_injective [Nontrivial K] {n k : ℕ} :
    Function.Injective (rectMatMulFun (K := K) n k) := by
  intro t t' htt'
  by_contra hne
  have key (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin (n ^ k)) K) :
      rectEntry K (A * B) t = rectEntry K (A * B) t' := by
    simpa [rectMatMulFun, rectLeftMatrix_inputs, rectRightMatrix_inputs] using
      congrFun htt' (rectMatrixInputs K A B)
  have := key 1 (Matrix.of fun a b ↦ if (a, b) = finProdFinEquiv.symm t then 1 else 0)
  have hne' : finProdFinEquiv.symm t' ≠ finProdFinEquiv.symm t :=
    fun h ↦ hne (finProdFinEquiv.symm.injective h).symm
  rw [Matrix.one_mul] at this
  simp only [rectEntry, Matrix.of_apply, Prod.mk.eta, ite_true, hne', ite_false] at this
  exact one_ne_zero this

private theorem rectMatMulFun_ne_input [Nontrivial K] {n k : ℕ} (t : Fin (n * n ^ k))
    (i : Fin (n * n + n * n ^ k)) :
    rectMatMulFun (K := K) n k t ≠ fun x ↦ x i := by
  intro h
  have key (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin (n ^ k)) K) :
      rectEntry K (A * B) t = rectMatrixInputs K A B i := by
    simpa [rectMatMulFun, rectLeftMatrix_inputs, rectRightMatrix_inputs] using
      congrFun h (rectMatrixInputs K A B)
  revert key
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i <;> intro key
  · have := key (Matrix.of fun _ _ ↦ 1) 0
    simp only [Matrix.mul_zero, rectEntry, Matrix.zero_apply, rectMatrixInputs, Fin.append_left,
      Matrix.of_apply] at this
    exact zero_ne_one this
  · have := key 0 (Matrix.of fun _ _ ↦ 1)
    simp only [Matrix.zero_mul, rectEntry, Matrix.zero_apply, rectMatrixInputs, Fin.append_right,
      Matrix.of_apply] at this
    exact zero_ne_one this

private theorem mul_pow_le_rect_size [Nontrivial K] {n k : ℕ}
    {C : Circuit (arithSignature K) (n * n + n * n ^ k) (n * n ^ k)}
    (hC : ComputesRectMatMul K C) : n * n ^ k ≤ C.size := by
  have hcomp : C.Computes (arithInterpretation K) fun x t ↦ rectMatMulFun n k t x := fun x ↦ by
    rw [← rectMatrixInputs_left_right x, hC]
    funext t
    simp [rectMatMulFun, rectLeftMatrix_inputs, rectRightMatrix_inputs]
  have h := (card_nonInputComponents_le_ecomplexity (arithInterpretation K)
    fun x t ↦ rectMatMulFun n k t x).trans (ecomplexity_le_of_computes C hcomp)
  rw [card_nonInputComponents_eq rectMatMulFun_injective rectMatMulFun_ne_input] at h
  exact_mod_cast h

/-- Every admissible exponent for `n × n` by `n × n^k` matrix multiplication is at least `k + 1`. -/
theorem add_one_le_of_admissibleRectExponent [Nontrivial K] {k : ℕ} {τ : ℝ}
    (h : AdmissibleRectExponent K k τ) : (k + 1 : ℝ) ≤ τ := by
  by_contra hτ
  set ε : ℝ := ((k + 1 : ℝ) - τ) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨c, hc, hC⟩ := h ε hε0
  have hle (n : ℕ) (hn : 1 ≤ n) : (n : ℝ) ^ ε ≤ c := by
    obtain ⟨C, hC, hsize⟩ := hC n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hpow : (n : ℝ) ^ ε * (n : ℝ) ^ (τ + ε) ≤ c * (n : ℝ) ^ (τ + ε) := by
      rw [← Real.rpow_add hn']
      have hk1 : ε + (τ + ε) = ((k + 1 : ℕ) : ℝ) := by rw [hε]; push_cast; ring
      rw [hk1, Real.rpow_natCast]
      calc (n : ℝ) ^ (k + 1) = ((n * n ^ k : ℕ) : ℝ) := by
            push_cast; rw [pow_succ']
        _ ≤ (C.size : ℝ) := by exact_mod_cast mul_pow_le_rect_size hC
        _ ≤ c * (n : ℝ) ^ (τ + ε) := hsize
    exact le_of_mul_le_mul_right hpow (Real.rpow_pos_of_pos hn' _)
  set n : ℕ := ⌈c ^ (1 / ε)⌉₊ + 1 with hn
  have hcn : c ^ (1 / ε) < n := by
    rw [hn, Nat.cast_add, Nat.cast_one]; exact (Nat.le_ceil _).trans_lt (lt_add_one _)
  have hlt : c < (n : ℝ) ^ ε := by
    calc c = (c ^ (1 / ε)) ^ ε := by
          rw [← Real.rpow_mul hc.le, one_div_mul_cancel hε0.ne', Real.rpow_one]
      _ < (n : ℝ) ^ ε := Real.rpow_lt_rpow (Real.rpow_nonneg hc.le _) hcn hε0
  exact absurd (hle n (by omega)) (not_le.mpr hlt)

/-- Splitting an `n × n^(k + 1)` matrix into `n^k` square `n × n` blocks gives an admissible
rectangular exponent `τ + k` from any admissible square exponent `τ`. -/
theorem admissibleRectExponent_add_of_admissibleExponent {k : ℕ} {τ : ℝ}
    (hτ : AdmissibleExponent K τ) : AdmissibleRectExponent K (k + 1) (τ + k) := by
  intro ε hε
  obtain ⟨c, hc, hC⟩ := hτ ε hε
  refine ⟨c, hc, fun n hn ↦ ?_⟩
  obtain ⟨C, hCcomp, hCsize⟩ := hC n hn
  let e : Fin (n ^ (k + 1)) ≃ Fin (n ^ k) × Fin n :=
    (finCongr (pow_succ n k)).trans finProdFinEquiv.symm
  have hblock (b : Fin (n ^ k)) :
      Synthesis (arithInterpretation K) (inputs (n * n + n * n ^ (k + 1)))
        (Set.range fun j : Fin (n * n) ↦ fun x : Fin (n * n + n * n ^ (k + 1)) → K ↦
          rectMatMulFun n (k + 1)
            (finProdFinEquiv ((finProdFinEquiv.symm j).1, e.symm (b, (finProdFinEquiv.symm j).2)))
            x)
        C.size := by
    let g : Fin (n * n + n * n) → (Fin (n * n + n * n ^ (k + 1)) → K) → K :=
      Fin.addCases
        (fun i x ↦ x (Fin.castAdd (n * n ^ (k + 1)) i))
        (fun j x ↦ x (Fin.natAdd (n * n)
          (finProdFinEquiv ((finProdFinEquiv.symm j).1, e.symm (b, (finProdFinEquiv.symm j).2)))))
    have hg : ∀ i, g i ∈ inputs (n * n + n * n ^ (k + 1)) := fun i ↦ by
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) i
      · exact ⟨Fin.castAdd _ i, by funext x; simp only [g, Fin.addCases_left]⟩
      · refine ⟨Fin.natAdd _ (finProdFinEquiv
            ((finProdFinEquiv.symm j).1, e.symm (b, (finProdFinEquiv.symm j).2))), ?_⟩
        funext x
        simp only [g, Fin.addCases_right]
    have hsyn := Synthesis.circuit (I := arithInterpretation K) C g hg
    refine hsyn.mono Set.Subset.rfl ?_ le_rfl
    rintro _ ⟨j, rfl⟩
    refine ⟨j, ?_⟩
    funext x
    let A := rectLeftMatrix x
    let B := rectRightMatrix x
    let Bb : Matrix (Fin n) (Fin n) K := Matrix.of fun r c ↦ B r (e.symm (b, c))
    have hgx : (fun i ↦ g i x) = matrixInputs K A Bb := by
      funext i
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) i
      · simp only [g, Fin.addCases_left, matrixInputs, Fin.append_left, entry, A, rectLeftMatrix,
          Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply]
      · simp only [g, Fin.addCases_right, matrixInputs, Fin.append_right, entry, Bb,
          Matrix.of_apply, B, rectRightMatrix]
    change C.eval (arithInterpretation K) (fun i ↦ g i x) j = _
    rw [hgx, hCcomp A Bb]
    simp only [entry, rectMatMulFun, rectEntry, A, B, Bb, Equiv.symm_apply_apply,
      Matrix.mul_apply, Matrix.of_apply]
  have hfam := Synthesis.biUnion (I := arithInterpretation K)
    (Finset.univ : Finset (Fin (n ^ k))) _ (fun _ ↦ C.size) fun b _ ↦ hblock b
  have hrange : Set.range (rectMatMulFun (K := K) n (k + 1)) ⊆
      ⋃ b ∈ (Finset.univ : Finset (Fin (n ^ k))),
        Set.range fun j : Fin (n * n) ↦ fun x : Fin (n * n + n * n ^ (k + 1)) → K ↦
          rectMatMulFun n (k + 1)
            (finProdFinEquiv ((finProdFinEquiv.symm j).1, e.symm (b, (finProdFinEquiv.symm j).2)))
            x := by
    rintro _ ⟨t, rfl⟩
    let p := finProdFinEquiv.symm t
    let bc := e p.2
    refine Set.mem_biUnion (Finset.mem_univ bc.1) ⟨finProdFinEquiv (p.1, bc.2), ?_⟩
    funext x
    simp only [Equiv.symm_apply_apply, bc, Prod.mk.eta, p, Equiv.apply_symm_apply]
  have hsynAll := hfam.mono Set.Subset.rfl hrange le_rfl
  obtain ⟨Crect, hCrect, hCrectSize⟩ := hsynAll.exists_circuit_outputs
  refine ⟨Crect, fun A B ↦ ?_, ?_⟩
  · rw [hCrect]
    funext t
    simp only [rectMatMulFun, rectLeftMatrix_inputs, rectRightMatrix_inputs]
  · have hsum : (∑ _b : Fin (n ^ k), C.size) = n ^ k * C.size := by
      simp [Finset.sum_const, Finset.card_univ]
    rw [hsum] at hCrectSize
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    calc (Crect.size : ℝ) ≤ ((n ^ k * C.size : ℕ) : ℝ) := by exact_mod_cast hCrectSize
      _ = (n : ℝ) ^ k * (C.size : ℝ) := by push_cast; rfl
      _ ≤ (n : ℝ) ^ k * (c * (n : ℝ) ^ (τ + ε)) :=
          mul_le_mul_of_nonneg_left hCsize (by positivity)
      _ = c * ((n : ℝ) ^ (k : ℝ) * (n : ℝ) ^ (τ + ε)) := by
          rw [Real.rpow_natCast]; ring
      _ = c * (n : ℝ) ^ (τ + (k : ℝ) + ε) := by
          rw [← Real.rpow_add hn']; congr 2; ring

/-- `AdmissibleRectExponent K 1 τ` is equivalent to `AdmissibleExponent K τ`. -/
theorem admissibleRectExponent_one_iff (τ : ℝ) :
    AdmissibleRectExponent K 1 τ ↔ AdmissibleExponent K τ := by
  constructor
  · intro h ε hε
    obtain ⟨c, hc, hC⟩ := h ε hε
    refine ⟨c, hc, fun n hn ↦ ?_⟩
    obtain ⟨C, hCcomp, hCsize⟩ := hC n hn
    let e : Fin (n ^ 1) ≃ Fin n := finCongr (pow_one n)
    let g : Fin (n * n + n * n ^ 1) → (Fin (n * n + n * n) → K) → K :=
      Fin.addCases
        (fun i x ↦ x (Fin.castAdd (n * n) i))
        (fun j x ↦ x (Fin.natAdd (n * n)
          (finProdFinEquiv ((finProdFinEquiv.symm j).1, e (finProdFinEquiv.symm j).2))))
    have hg : ∀ i, g i ∈ inputs (n * n + n * n) := fun i ↦ by
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) i
      · exact ⟨Fin.castAdd _ i, by funext x; simp only [g, Fin.addCases_left]⟩
      · refine ⟨Fin.natAdd _ (finProdFinEquiv
            ((finProdFinEquiv.symm j).1, e (finProdFinEquiv.symm j).2)), ?_⟩
        funext x
        simp only [g, Fin.addCases_right]
    let t : Fin (n * n) → Fin (n * n ^ 1) := fun j ↦
      finProdFinEquiv ((finProdFinEquiv.symm j).1, e.symm (finProdFinEquiv.symm j).2)
    have hsyn : Synthesis (arithInterpretation K) (inputs (n * n + n * n))
        (Set.range fun j : Fin (n * n) ↦ fun x ↦
          C.eval (arithInterpretation K) (fun i ↦ g i x) (t j)) C.size :=
      (Synthesis.circuit (I := arithInterpretation K) C g hg).mono
        Set.Subset.rfl
        (by rintro _ ⟨j, rfl⟩; exact ⟨t j, rfl⟩)
        le_rfl
    obtain ⟨C', hC', hC'size⟩ := hsyn.exists_circuit_outputs
    refine ⟨C', fun A B ↦ ?_, (by exact_mod_cast hC'size : (C'.size : ℝ) ≤ C.size).trans hCsize⟩
    rw [hC']
    funext j
    let B' : Matrix (Fin n) (Fin (n ^ 1)) K := Matrix.of fun r c ↦ B r (e c)
    have hgx : (fun i ↦ g i (matrixInputs K A B)) = rectMatrixInputs K A B' := by
      funext i
      refine Fin.addCases (fun i ↦ ?_) (fun j' ↦ ?_) i
      · simp only [g, Fin.addCases_left, matrixInputs, rectMatrixInputs, Fin.append_left,
          entry, rectEntry]
      · simp only [g, Fin.addCases_right, matrixInputs, rectMatrixInputs, Fin.append_right,
          entry, rectEntry, Equiv.symm_apply_apply, B', Matrix.of_apply]
    change C.eval (arithInterpretation K) (fun i ↦ g i (matrixInputs K A B)) (t j) = _
    rw [hgx, hCcomp A B']
    simp only [t, rectEntry, entry, Equiv.symm_apply_apply, Matrix.mul_apply, B', Matrix.of_apply,
      Equiv.apply_symm_apply]
  · intro h
    simpa using admissibleRectExponent_add_of_admissibleExponent (k := 0) h

end RectMatMulExponent

/-- `ω(1) = ω` (`main.tex:206`). -/
theorem rectOmega_one_eq_omega (K : Type*) [CommSemiring K] : rectOmega K 1 = omega K := by
  simp only [rectOmega, omega, admissibleRectExponent_one_iff]

/-- Every admissible exponent for `n × n` by `n × n^2` multiplication is at least `3`, so
`3 ≤ ω(2)`. -/
theorem three_le_rectOmega_two (K : Type*) [CommSemiring K] [Nontrivial K] :
    (3 : ℝ) ≤ rectOmega K 2 := by
  refine le_csInf ⟨4, ?_⟩ fun τ hτ ↦ ?_
  · have h3 := admissibleRectExponent_add_of_admissibleExponent (k := 1)
      (admissibleExponent_three (K := K))
    have h4 : (3 : ℝ) + ((1 : ℕ) : ℝ) = 4 := by norm_num
    rw [h4] at h3
    exact h3
  · simpa [show (2 + 1 : ℝ) = 3 by norm_num] using add_one_le_of_admissibleRectExponent hτ

/-- `ω(2) ≤ ω + 1` (`main.tex:253-254`). -/
theorem rectOmega_two_le_omega_add_one (K : Type*) [CommSemiring K] [Nontrivial K] :
    rectOmega K 2 ≤ omega K + 1 := by
  have hbdd : BddBelow {τ : ℝ | AdmissibleRectExponent K 2 τ} :=
    ⟨3, fun τ hτ ↦ by
      simpa [show (2 + 1 : ℝ) = 3 by norm_num] using add_one_le_of_admissibleRectExponent hτ⟩
  have hle : ∀ τ, AdmissibleExponent K τ → rectOmega K 2 ≤ τ + 1 := fun τ hτ ↦ by
    have h2 : AdmissibleRectExponent K 2 (τ + 1) := by
      simpa using admissibleRectExponent_add_of_admissibleExponent (k := 1) hτ
    exact csInf_le hbdd h2
  have hsub : rectOmega K 2 - 1 ≤ omega K := by
    refine le_csInf ⟨3, admissibleExponent_three (K := K)⟩ fun τ hτ ↦ ?_
    linarith [hle τ hτ]
  linarith

/-- `ω ≤ ω(2)` (since `ω ≤ 3 ≤ ω(2)`). -/
theorem omega_le_rectOmega_two (K : Type*) [CommSemiring K] [Nontrivial K] :
    omega K ≤ rectOmega K 2 := by
  have h1 : omega K ≤ 3 := omega_le_of_admissibleExponent (admissibleExponent_three (K := K))
  exact h1.trans (three_le_rectOmega_two K)

/-- Over `ℚ`, `ω(2) ≤ 13 / 4` (from `CslibFrontier`'s `omega_le_nine_quarters`). -/
theorem rectOmega_two_rat_le_thirteen_quarters : rectOmega ℚ 2 ≤ 13 / 4 := by
  have h1 := rectOmega_two_le_omega_add_one ℚ
  have h2 := omega_le_nine_quarters ℚ
  linarith

/-! ### Soft-O (`Õ`) Complexity Bounds -/

/-- Polylogarithmic factor `(log₂(m + 2))^k` with base-2 logarithm `Real.logb 2`, guaranteed
`≥ 1` for all `m : ℕ` so totalization at `0` never occurs. -/
noncomputable def polylogFactor (k : ℕ) (m : ℕ) : ℝ :=
  (Real.logb 2 ((m : ℝ) + 2)) ^ k

/-- `1 ≤ Real.logb 2 (m + 2)` for every `m : ℕ`. -/
theorem one_le_logb_two_add_two (m : ℕ) : 1 ≤ Real.logb 2 ((m : ℝ) + 2) := by
  have h2 : (2 : ℝ) ≤ (m : ℝ) + 2 := le_add_of_nonneg_left (Nat.cast_nonneg m)
  calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
    _ ≤ Real.logb 2 ((m : ℝ) + 2) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2

/-- `1 ≤ polylogFactor k m` for all `k, m : ℕ`. -/
theorem one_le_polylogFactor (k m : ℕ) : 1 ≤ polylogFactor k m :=
  one_le_pow₀ (one_le_logb_two_add_two m)

/-- `polylogFactor k` is monotone in `m`. -/
theorem polylogFactor_mono_right (k : ℕ) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    polylogFactor k m₁ ≤ polylogFactor k m₂ := by
  refine pow_le_pow_left₀ (by linarith [one_le_logb_two_add_two m₁]) ?_ k
  refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
  have : (m₁ : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast h
  linarith

/-- `polylogFactor` is monotone in its exponent `k`. -/
theorem polylogFactor_mono_left {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (m : ℕ) :
    polylogFactor k₁ m ≤ polylogFactor k₂ m :=
  pow_le_pow_right₀ (one_le_logb_two_add_two m) h

/-- Product of two `polylogFactor`s adds exponents. -/
theorem polylogFactor_mul (k₁ k₂ m : ℕ) :
    polylogFactor k₁ m * polylogFactor k₂ m = polylogFactor (k₁ + k₂) m := by
  simp only [polylogFactor, ← pow_add]

/-- `polylogFactor 0 m = 1`. -/
@[simp] theorem polylogFactor_zero (m : ℕ) : polylogFactor 0 m = 1 := by
  simp [polylogFactor]

/-- `polylogFactor 1 m = Real.logb 2 (m + 2)`. -/
theorem polylogFactor_one (m : ℕ) : polylogFactor 1 m = Real.logb 2 ((m : ℝ) + 2) := by
  simp [polylogFactor]

/-- Scaling bound on `polylogFactor`: if `log₂(n + 2) ≤ c * log₂(m + 2)` with `0 ≤ c`, then
`polylogFactor k n ≤ c ^ k * polylogFactor k m`. -/
theorem polylogFactor_le_mul_pow_of_log_le {c : ℝ} {k n m : ℕ}
    (hlog : Real.logb 2 ((n : ℝ) + 2) ≤ c * Real.logb 2 ((m : ℝ) + 2)) :
    polylogFactor k n ≤ c ^ k * polylogFactor k m := by
  unfold polylogFactor
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by linarith [one_le_logb_two_add_two n]) hlog k

/-- `polylogFactor k (3 * m) ≤ 3 ^ k * polylogFactor k m` for `1 ≤ m`. -/
theorem polylogFactor_three_mul_le (k : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    polylogFactor k (3 * m) ≤ (3 : ℝ) ^ k * polylogFactor k m := by
  refine polylogFactor_le_mul_pow_of_log_le ?_
  have hle : ((3 * m : ℕ) : ℝ) + 2 ≤ ((m : ℝ) + 2) ^ 3 := by
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    push_cast
    nlinarith [sq_nonneg ((m : ℝ) - 1)]
  calc Real.logb 2 (((3 * m : ℕ) : ℝ) + 2)
      ≤ Real.logb 2 (((m : ℝ) + 2) ^ 3) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hle
    _ = 3 * Real.logb 2 ((m : ℝ) + 2) := by rw [Real.logb_pow]; norm_num

/-- Polynomial-argument absorption: if `m ≤ 8 * (d + L)^2` with `1 ≤ d` and `1 ≤ L`, then
`polylogFactor k m ≤ 4 ^ k * polylogFactor k (d + L)`. -/
theorem polylogFactor_le_four_pow_of_sq_bound (k : ℕ) {m d L : ℕ}
    (hd : 1 ≤ d) (hL : 1 ≤ L) (hm : m ≤ 8 * (d + L) ^ 2) :
    polylogFactor k m ≤ (4 : ℝ) ^ k * polylogFactor k (d + L) := by
  refine polylogFactor_le_mul_pow_of_log_le ?_
  have hS : (2 : ℝ) ≤ ((d + L : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ d + L by omega)
  have hle : (m : ℝ) + 2 ≤ (((d + L : ℕ) : ℝ) + 2) ^ 4 := by
    have hm' : (m : ℝ) ≤ 8 * ((d + L : ℕ) : ℝ) ^ 2 := by exact_mod_cast hm
    nlinarith [sq_nonneg (((d + L : ℕ) : ℝ))]
  calc Real.logb 2 ((m : ℝ) + 2)
      ≤ Real.logb 2 ((((d + L : ℕ) : ℝ) + 2) ^ 4) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hle
    _ = 4 * Real.logb 2 (((d + L : ℕ) : ℝ) + 2) := by rw [Real.logb_pow]; norm_num

/-- `Cslib.RAM.bitLength d ≤ 2 * polylogFactor 1 (d + L)`. -/
theorem bitLength_le_two_mul_polylogFactor_one (d L : ℕ) :
    (Cslib.RAM.bitLength d : ℝ) ≤ 2 * polylogFactor 1 (d + L) := by
  rw [polylogFactor_one]
  have hlog : (Nat.log 2 d : ℝ) ≤ Real.logb 2 (((d + L : ℕ) : ℝ) + 2) := by
    by_cases hd : d = 0
    · subst hd
      have := one_le_logb_two_add_two L
      simp only [Nat.log_zero_right, Nat.cast_zero, zero_add]
      linarith
    · have hpow : (2 : ℝ) ^ (Nat.log 2 d) ≤ ((d + L : ℕ) : ℝ) + 2 := by
        have h1 : 2 ^ Nat.log 2 d ≤ d := Nat.pow_log_le_self 2 hd
        have h2 : ((2 ^ Nat.log 2 d : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast h1
        push_cast at h2 ⊢
        linarith
      calc (Nat.log 2 d : ℝ)
          = Real.logb 2 ((2 : ℝ) ^ (Nat.log 2 d)) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
        _ ≤ Real.logb 2 (((d + L : ℕ) : ℝ) + 2) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow
  have h1 := one_le_logb_two_add_two (d + L)
  simp only [Cslib.RAM.bitLength, Nat.cast_add, Nat.cast_one] at hlog h1 ⊢
  linarith

/-- Soft-O bound `T(d, L) ∈ Õ(f(d, L))` over dimension `d ≥ 1` and bit-size `L ≥ 1`:
there exist `C > 0` and `k : ℕ` such that for all `d ≥ 1` and `L ≥ 1`,
`T d L ≤ C * f d L * (log₂(d + L + 2))^k`. -/
@[expose] def IsSoftO2 (T f : ℕ → ℕ → ℝ) : Prop :=
  ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ d L : ℕ, 1 ≤ d → 1 ≤ L →
    T d L ≤ C * f d L * polylogFactor k (d + L)

/-- Soft-O bound `T(d, L, b) ∈ Õ(f(d, L, b))` over three parameters `d, L, b ≥ 1` (e.g.
dimension `d`, matrix entry bit-size `L`, and bound bit-size `b = bitLength Δ`). -/
@[expose] def IsSoftO3 (T f : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ d L b : ℕ, 1 ≤ d → 1 ≤ L → 1 ≤ b →
    T d L b ≤ C * f d L b * polylogFactor k (d + L + b)

/-- Reflexivity of `IsSoftO2`. -/
theorem isSoftO2_refl {f : ℕ → ℕ → ℝ} : IsSoftO2 f f := by
  refine ⟨1, 0, one_pos, fun d L _ _ ↦ ?_⟩
  simp [polylogFactor]

/-- Closure of `IsSoftO2` under pointwise addition. -/
theorem isSoftO2_add {T₁ T₂ f : ℕ → ℕ → ℝ} (h₁ : IsSoftO2 T₁ f) (h₂ : IsSoftO2 T₂ f)
    (hf : ∀ d L, 1 ≤ d → 1 ≤ L → 0 ≤ f d L) :
    IsSoftO2 (fun d L ↦ T₁ d L + T₂ d L) f := by
  obtain ⟨C₁, k₁, hC₁, hb₁⟩ := h₁
  obtain ⟨C₂, k₂, hC₂, hb₂⟩ := h₂
  refine ⟨C₁ + C₂, max k₁ k₂, by linarith, fun d L hd hL ↦ ?_⟩
  have h1 := hb₁ d L hd hL
  have h2 := hb₂ d L hd hL
  have hf0 := hf d L hd hL
  have hp1 := polylogFactor_mono_left (le_max_left k₁ k₂) (d + L)
  have hp2 := polylogFactor_mono_left (le_max_right k₁ k₂) (d + L)
  have hm1 : C₁ * f d L * polylogFactor k₁ (d + L) ≤
      C₁ * f d L * polylogFactor (max k₁ k₂) (d + L) :=
    mul_le_mul_of_nonneg_left hp1 (mul_nonneg hC₁.le hf0)
  have hm2 : C₂ * f d L * polylogFactor k₂ (d + L) ≤
      C₂ * f d L * polylogFactor (max k₁ k₂) (d + L) :=
    mul_le_mul_of_nonneg_left hp2 (mul_nonneg hC₂.le hf0)
  linarith

/-- Monotonicity of `IsSoftO2` in the upper bound `f`. -/
theorem isSoftO2_mono_right {T f g : ℕ → ℕ → ℝ} (h : IsSoftO2 T f)
    (hfg : ∀ d L, 1 ≤ d → 1 ≤ L → f d L ≤ g d L) : IsSoftO2 T g := by
  obtain ⟨C, k, hC, hb⟩ := h
  refine ⟨C, k, hC, fun d L hd hL ↦ ?_⟩
  have hp : 0 ≤ polylogFactor k (d + L) := by linarith [one_le_polylogFactor k (d + L)]
  calc T d L ≤ C * f d L * polylogFactor k (d + L) := hb d L hd hL
    _ ≤ C * g d L * polylogFactor k (d + L) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hfg d L hd hL) hC.le) hp

/-- Transitivity / domination for `IsSoftO2`. -/
theorem isSoftO2_of_le {T₁ T₂ f : ℕ → ℕ → ℝ}
    (hle : ∀ d L, 1 ≤ d → 1 ≤ L → T₁ d L ≤ T₂ d L) (h₂ : IsSoftO2 T₂ f) :
    IsSoftO2 T₁ f := by
  obtain ⟨C, k, hC, hb⟩ := h₂
  exact ⟨C, k, hC, fun d L hd hL ↦ (hle d L hd hL).trans (hb d L hd hL)⟩

/-- Closure of `IsSoftO3` under pointwise addition. -/
theorem isSoftO3_add {T₁ T₂ f : ℕ → ℕ → ℕ → ℝ} (h₁ : IsSoftO3 T₁ f) (h₂ : IsSoftO3 T₂ f)
    (hf : ∀ d L b, 1 ≤ d → 1 ≤ L → 1 ≤ b → 0 ≤ f d L b) :
    IsSoftO3 (fun d L b ↦ T₁ d L b + T₂ d L b) f := by
  obtain ⟨C₁, k₁, hC₁, hb₁⟩ := h₁
  obtain ⟨C₂, k₂, hC₂, hb₂⟩ := h₂
  refine ⟨C₁ + C₂, max k₁ k₂, by linarith, fun d L b hd hL hb ↦ ?_⟩
  have h1 := hb₁ d L b hd hL hb
  have h2 := hb₂ d L b hd hL hb
  have hf0 := hf d L b hd hL hb
  have hp1 := polylogFactor_mono_left (le_max_left k₁ k₂) (d + L + b)
  have hp2 := polylogFactor_mono_left (le_max_right k₁ k₂) (d + L + b)
  have hm1 : C₁ * f d L b * polylogFactor k₁ (d + L + b) ≤
      C₁ * f d L b * polylogFactor (max k₁ k₂) (d + L + b) :=
    mul_le_mul_of_nonneg_left hp1 (mul_nonneg hC₁.le hf0)
  have hm2 : C₂ * f d L b * polylogFactor k₂ (d + L + b) ≤
      C₂ * f d L b * polylogFactor (max k₁ k₂) (d + L + b) :=
    mul_le_mul_of_nonneg_left hp2 (mul_nonneg hC₂.le hf0)
  linarith

/-- Monotonicity of `IsSoftO3` in the upper bound `f`. -/
theorem isSoftO3_mono_right {T f g : ℕ → ℕ → ℕ → ℝ} (h : IsSoftO3 T f)
    (hfg : ∀ d L b, 1 ≤ d → 1 ≤ L → 1 ≤ b → f d L b ≤ g d L b) : IsSoftO3 T g := by
  obtain ⟨C, k, hC, hb⟩ := h
  refine ⟨C, k, hC, fun d L b hd hL hb' ↦ ?_⟩
  have hp : 0 ≤ polylogFactor k (d + L + b) := by linarith [one_le_polylogFactor k (d + L + b)]
  calc T d L b ≤ C * f d L b * polylogFactor k (d + L + b) := hb d L b hd hL hb'
    _ ≤ C * g d L b * polylogFactor k (d + L + b) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hfg d L b hd hL hb') hC.le) hp

/-- Specializing an `IsSoftO3` bound to `b = 1` gives an `IsSoftO2` bound. -/
theorem isSoftO2_of_isSoftO3_one {T f : ℕ → ℕ → ℕ → ℝ} (h : IsSoftO3 T f)
    (hf : ∀ d L, 1 ≤ d → 1 ≤ L → 0 ≤ f d L 1) :
    IsSoftO2 (fun d L ↦ T d L 1) (fun d L ↦ f d L 1) := by
  obtain ⟨C, k, hC, hb⟩ := h
  refine ⟨C * (2 : ℝ) ^ k, k, by positivity, fun d L hd hL ↦ ?_⟩
  have h1 := hb d L 1 hd hL le_rfl
  have hlog : Real.logb 2 (((d + L + 1 : ℕ) : ℝ) + 2) ≤
    2 * Real.logb 2 (((d + L : ℕ) : ℝ) + 2) := by
    have hle : ((d + L + 1 : ℕ) : ℝ) + 2 ≤ (((d + L : ℕ) : ℝ) + 2) ^ 2 := by
      push_cast; nlinarith
    calc Real.logb 2 (((d + L + 1 : ℕ) : ℝ) + 2)
        ≤ Real.logb 2 ((((d + L : ℕ) : ℝ) + 2) ^ 2) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hle
      _ = 2 * Real.logb 2 (((d + L : ℕ) : ℝ) + 2) := by
          rw [Real.logb_pow]; norm_num
  have hp : polylogFactor k (d + L + 1) ≤ (2 : ℝ) ^ k * polylogFactor k (d + L) := by
    unfold polylogFactor
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith [one_le_logb_two_add_two (d + L + 1)]) hlog k
  calc T d L 1 ≤ C * f d L 1 * polylogFactor k (d + L + 1) := h1
    _ ≤ C * f d L 1 * ((2 : ℝ) ^ k * polylogFactor k (d + L)) :=
        mul_le_mul_of_nonneg_left hp (mul_nonneg hC.le (hf d L hd hL))
    _ = C * (2 : ℝ) ^ k * f d L 1 * polylogFactor k (d + L) := by ring

/-- `bitLength ((d * B) ^ d) ≤ d * (bitLength d + bitLength B) + 1` for all `d, B : ℕ`. -/
theorem bitLength_pow_mul_le (d B : ℕ) :
    Cslib.RAM.bitLength ((d * B) ^ d) ≤
      d * (Cslib.RAM.bitLength d + Cslib.RAM.bitLength B) + 1 := by
  have hpow : ∀ n m : ℕ, Cslib.RAM.bitLength (m ^ n) ≤ n * Cslib.RAM.bitLength m + 1 := by
    intro n m
    induction n with
    | zero => simp [Cslib.RAM.bitLength]
    | succ t ih =>
      rw [pow_succ, Nat.succ_mul]
      have h1 := Cslib.RAM.bitLength_mul_le (m ^ t) m
      omega
  have h1 := hpow d (d * B)
  have h2 := Cslib.RAM.bitLength_mul_le d B
  have h3 : d * Cslib.RAM.bitLength (d * B) ≤
      d * (Cslib.RAM.bitLength d + Cslib.RAM.bitLength B) :=
    Nat.mul_le_mul_left d h2
  omega

/-- `Cslib.RAM.bitLength d ≤ 2 * Real.logb 2 (d + 2)`. -/
theorem bitLength_le_two_mul_logb_two (d : ℕ) :
    (Cslib.RAM.bitLength d : ℝ) ≤ 2 * Real.logb 2 ((d : ℝ) + 2) := by
  have hlog : (Nat.log 2 d : ℝ) ≤ Real.logb 2 ((d : ℝ) + 2) := by
    by_cases hd : d = 0
    · subst hd
      have := one_le_logb_two_add_two 0
      simp only [Nat.log_zero_right, Nat.cast_zero] at this ⊢
      linarith
    · have hpow : (2 : ℝ) ^ (Nat.log 2 d) ≤ (d : ℝ) + 2 := by
        have h1 : 2 ^ Nat.log 2 d ≤ d := Nat.pow_log_le_self 2 hd
        have h2 : ((2 ^ Nat.log 2 d : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast h1
        push_cast at h2
        linarith
      calc (Nat.log 2 d : ℝ)
          = Real.logb 2 ((2 : ℝ) ^ (Nat.log 2 d)) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
        _ ≤ Real.logb 2 ((d : ℝ) + 2) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow
  have h1 := one_le_logb_two_add_two d
  simp only [Cslib.RAM.bitLength, Nat.cast_add, Nat.cast_one]
  linarith

end Papers.arxiv_2608_21932
