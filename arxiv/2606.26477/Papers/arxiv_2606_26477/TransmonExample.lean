module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonel Bixano, Guillermo López-Alvarez,
   Victor Alberto Cruz-Barriguete, V. G. Ibarra-Sierra, José Luis Cardoso, Juan Carlos
   Sandoval-Santana, Alejandro Kunold, "Algebraic structures of the Lindblad equation",
   arXiv:2606.26477 (v1), https://arxiv.org/abs/2606.26477v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26477.LiouvillianAlgebra
public import Papers.arxiv_2606_26477.PauliRecursion
public import PaperLib.LinearAlgebra.QuantumInformation.BosonicLadder
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FinCases

/-!
# Multi-Level and One-Qubit Transmon Example

This module formalizes Section 8 (`seq:examples`, lines 1480--1724) of `arXiv:2606.26477v1`,
covering the multi-level transmon Hamiltonian, jump operators, and rotating-frame unitary, the
explicit `4 × 4` structure-constant superoperators `Z_0, Z_1, Z_2, Z_3` of the one-qubit Pauli
basis `pauliBasis1`, and the repaired one-qubit transmon Hamiltonian coordinates, transformed rate
matrix `Γ`, algebraic coefficient matrix `Λ`, and Liouville superoperator matrix `L`, together with
counterexamples to the explicit Section 8 errata.

## Main declarations

* `Papers.arxiv_2606_26477.transmonLowering`, `Papers.arxiv_2606_26477.transmonFullH`,
  `Papers.arxiv_2606_26477.transmonRotUnitary`, `Papers.arxiv_2606_26477.transmonRotH`,
  `Papers.arxiv_2606_26477.transmonJumpOp`: truncated `N`-level transmon operators, unitarity
  of `U_0`, rotating-frame conjugation for `N = 2`, and dissipator invariance.
* `Papers.arxiv_2606_26477.pauliBasis1_eq_explicit`,
  `Papers.arxiv_2606_26477.ZMat_pauliBasis1_0`, `Papers.arxiv_2606_26477.ZMat_pauliBasis1_1`,
  `Papers.arxiv_2606_26477.ZMat_pauliBasis1_2`, `Papers.arxiv_2606_26477.ZMat_pauliBasis1_3`,
  `Papers.arxiv_2606_26477.CMat_pauliBasis1_0`, `Papers.arxiv_2606_26477.CMat_pauliBasis1_1`,
  `Papers.arxiv_2606_26477.CMat_pauliBasis1_2`, `Papers.arxiv_2606_26477.CMat_pauliBasis1_3`:
  explicit `2 × 2` Pauli basis matrices and `4 × 4` structure-constant matrices.
* `Papers.arxiv_2606_26477.transmonQubitH`, `Papers.arxiv_2606_26477.transmonQubitH_coord`,
  `Papers.arxiv_2606_26477.transmonQubitA`, `Papers.arxiv_2606_26477.transmonQubitGammaMat`,
  `Papers.arxiv_2606_26477.transmonQubitGammaBasis_eq`,
  `Papers.arxiv_2606_26477.transmonQubitLambda_eq`,
  `Papers.arxiv_2606_26477.transmonQubitL_algebraic_eq_direct`,
  `Papers.arxiv_2606_26477.transmonQubitL_eq_explicit`,
  `Papers.arxiv_2606_26477.transmonQubitL_im_eq_zero`: repaired one-qubit transmon matrices and
  agreement of the algebraic and direct Liouvillian computations.
* `Papers.arxiv_2606_26477.erratum_transmon_H_vec_paper_counterexample`,
  `Papers.arxiv_2606_26477.erratum_transmon_lambda_paper_counterexample`,
  `Papers.arxiv_2606_26477.erratum_transmon_L_paper_counterexample`,
  `Papers.arxiv_2606_26477.erratum_transmon_rot_frame_sign_counterexample`,
  `Papers.arxiv_2606_26477.erratum_transmon_rot_anharmonicity_counterexample`: counterexamples to
  the missing `1 / √2` normalization factor in `H` (L1654), the propagated sign errors on `Ω` in
  `Λ` (L1685) and `L` (L1700), and the rotating-frame conjugation/anharmonicity signs (L1522,
  L1544).

## Source correspondence

* Section 8 (`seq:examples`, lines 1480--1724): multi-level transmon model (L1488--1548),
  one-qubit Pauli basis and `Z_k` matrices (L1565--1623), and one-qubit transmon example
  (L1643--1714).

## Formalization Notes

* In L1654, the paper omits the `1 / √2` normalization from `h_k = (1 / √2) σ_k`, writing
  `Ω / 2` instead of `Ω / √2`.
* In L1685 and L1700, the printed `Λ` and `L` matrices invert the signs of all `Ω`-dependent
  entries, propagating the Section 4 sign error in `L_H` and `Λ`.
* In L1522 and L1544, the paper writes `U_0 = exp(i t [-(ω_0 + α/2) a†a + (α/2)(a†a)^2])` with
  `ρ(t) = U_0 ρ_S(t) U_0†`; for `N = 2` levels, `U_0† H U_0 + ℏ G` recovers `H_R` with
  `Δ = ω - ω_0` (corresponding to `ρ(t) = U_0† ρ_S(t) U_0`), whereas `N ≥ 3` anharmonicity
  cancellation in `U_0† H U_0 + ℏ G` requires `G = -(ω_0 - α/2) a†a - (α/2)(a†a)^2`.
-/

public section
noncomputable section

namespace Papers.arxiv_2606_26477

open Complex Matrix

section MultiLevelTransmon

/-- Truncated `N`-level bosonic lowering operator `a |j⟩ = √j |j - 1⟩` (reusing
`QuantumInformation.bosonAnnihilate`). -/
def transmonLowering (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  QuantumInformation.bosonAnnihilate N

/-- Definitional formula for `transmonLowering`. -/
theorem transmonLowering_def (N : ℕ) :
    transmonLowering N = QuantumInformation.bosonAnnihilate N := by
  rfl

/-- Entrywise formula for `transmonLowering`. -/
@[simp]
theorem transmonLowering_apply (N : ℕ) (i j : Fin N) :
    transmonLowering N i j = if i.val + 1 = j.val then (Real.sqrt j.val : ℂ) else 0 :=
  QuantumInformation.bosonAnnihilate_apply N i j

/-- Number operator identity `aᴴ a = diag(0, 1, ..., N - 1)` for `transmonLowering N`. -/
theorem transmonLowering_conjTranspose_mul (N : ℕ) :
    (transmonLowering N)ᴴ * transmonLowering N =
      Matrix.diagonal fun k : Fin N ↦ (k.val : ℂ) := by
  rw [transmonLowering_def, ← QuantumInformation.bosonCreate_def,
    ← QuantumInformation.bosonNumber_def, QuantumInformation.bosonNumber_eq_diagonal]

/-- For two levels (`N = 2`), `transmonLowering 2` equals the matrix unit `|0⟩⟨1|`. -/
theorem transmonLowering_two : transmonLowering 2 = matrixUnit (0 : Fin 2) 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [transmonLowering_apply, matrixUnit_apply]

/-- Full laboratory-frame `N`-level driven transmon Hamiltonian (Paper Eq. L1488). -/
def transmonFullH (N : ℕ) (ℏ ω₀ α Ω ω t : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  let a := transmonLowering N
  ((ℏ * ω₀ : ℝ) : ℂ) • (aᴴ * a) +
    ((ℏ * α / 2 : ℝ) : ℂ) • (aᴴ ^ 2 * a ^ 2) +
    ((ℏ * Ω / 2 : ℝ) : ℂ) •
      (Complex.exp (Complex.I * (ω * t)) • a +
        Complex.exp (-(Complex.I * (ω * t))) • aᴴ)

/-- Definitional formula for `transmonFullH`. -/
theorem transmonFullH_def (N : ℕ) (ℏ ω₀ α Ω ω t : ℝ) :
    transmonFullH N ℏ ω₀ α Ω ω t =
      ((ℏ * ω₀ : ℝ) : ℂ) • ((transmonLowering N)ᴴ * transmonLowering N) +
        ((ℏ * α / 2 : ℝ) : ℂ) • ((transmonLowering N)ᴴ ^ 2 * (transmonLowering N) ^ 2) +
        ((ℏ * Ω / 2 : ℝ) : ℂ) •
          (Complex.exp (Complex.I * (ω * t)) • transmonLowering N +
            Complex.exp (-(Complex.I * (ω * t))) • (transmonLowering N)ᴴ) := by
  rfl

private lemma conjTranspose_ofReal_smul_hermitian {κ : Type*}
    (r : ℝ) {M : Matrix κ κ ℂ} (hM : M.IsHermitian) :
    ((r : ℂ) • M)ᴴ = (r : ℂ) • M := by
  rw [Matrix.conjTranspose_smul, hM.eq, Complex.star_def, Complex.conj_ofReal]

private lemma star_cexp_I_mul_self_conj (z : ℂ) (hz : star z = z) :
    star (Complex.exp (Complex.I * z)) = Complex.exp (-(Complex.I * z)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_I, ← Complex.star_def, hz]
  ring

private lemma conjTranspose_drive {κ : Type*} (M : Matrix κ κ ℂ)
    (z : ℂ) (hz : star z = z) :
    (Complex.exp (Complex.I * z) • M + Complex.exp (-(Complex.I * z)) • Mᴴ)ᴴ =
      Complex.exp (Complex.I * z) • M + Complex.exp (-(Complex.I * z)) • Mᴴ := by
  have h1 := star_cexp_I_mul_self_conj z hz
  have h2 : star (Complex.exp (-(Complex.I * z))) = Complex.exp (Complex.I * z) := by
    rw [← h1, star_star]
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_conjTranspose, h1, h2, add_comm]

/-- `transmonFullH` is Hermitian for all real parameters. -/
theorem transmonFullH_isHermitian (N : ℕ) (ℏ ω₀ α Ω ω t : ℝ) :
    (transmonFullH N ℏ ω₀ α Ω ω t).IsHermitian := by
  rw [transmonFullH_def, Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_add]
  have h1 : ((transmonLowering N)ᴴ * transmonLowering N).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have h2 : ((transmonLowering N)ᴴ ^ 2 * (transmonLowering N) ^ 2).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, pow_two, pow_two,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hreal : star ((ω : ℂ) * (t : ℂ)) = (ω : ℂ) * (t : ℂ) := by simp
  rw [conjTranspose_ofReal_smul_hermitian (ℏ * ω₀) h1,
    conjTranspose_ofReal_smul_hermitian (ℏ * α / 2) h2,
    Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    conjTranspose_drive (transmonLowering N) ((ω : ℂ) * (t : ℂ)) hreal]

/-- When the microwave drive vanishes (`Ω = 0`), `transmonFullH` equals
`ℏ • QuantumInformation.transmonHamiltonian N ω₀ (-α)`. -/
theorem transmonFullH_zero_drive (N : ℕ) (ℏ ω₀ α ω t : ℝ) :
    transmonFullH N ℏ ω₀ α 0 ω t =
      (ℏ : ℂ) • QuantumInformation.transmonHamiltonian N ω₀ (-α) := by
  rw [transmonFullH_def, QuantumInformation.transmonHamiltonian_def]
  simp only [mul_zero, zero_div, Complex.ofReal_zero, zero_smul, add_zero]
  rw [transmonLowering_def, ← QuantumInformation.bosonCreate_def,
    ← QuantumInformation.bosonNumber_def]
  have hkerr : (QuantumInformation.bosonCreate N) ^ 2 * (QuantumInformation.bosonAnnihilate N) ^ 2 =
      QuantumInformation.bosonSelfKerr N := by
    simp only [QuantumInformation.bosonSelfKerr_def, pow_two, Matrix.mul_assoc]
  rw [hkerr, smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
  push_cast
  ring_nf

/-- Rotating-frame unitary transformation `U_0` (Paper Eq. L1522). -/
def transmonRotUnitary (N : ℕ) (ω₀ α t : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  NormedSpace.exp (Matrix.diagonal fun k : Fin N ↦
    Complex.I * (t * (-(ω₀ + α / 2) * k.val + (α / 2) * (k.val : ℝ) ^ 2)))

/-- Definitional formula for `transmonRotUnitary`. -/
theorem transmonRotUnitary_def (N : ℕ) (ω₀ α t : ℝ) :
    transmonRotUnitary N ω₀ α t =
      NormedSpace.exp (Matrix.diagonal fun k : Fin N ↦
        Complex.I * (t * (-(ω₀ + α / 2) * k.val + (α / 2) * (k.val : ℝ) ^ 2))) := by
  rfl

/-- Explicit diagonal form of `transmonRotUnitary` in terms of `Complex.exp`. -/
theorem transmonRotUnitary_eq_diagonal (N : ℕ) (ω₀ α t : ℝ) :
    transmonRotUnitary N ω₀ α t =
      Matrix.diagonal fun k : Fin N ↦
        Complex.exp (Complex.I * (t * (-(ω₀ + α / 2) * k.val + (α / 2) * (k.val : ℝ) ^ 2))) := by
  rw [transmonRotUnitary_def, Matrix.exp_diagonal]
  congr 1
  ext k
  rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]

private lemma diagonal_conjTranspose {κ : Type*} [DecidableEq κ] (v : κ → ℂ) :
    (Matrix.diagonal v)ᴴ = Matrix.diagonal fun k ↦ star (v k) := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.conjTranspose_apply, h, eq_comm]

private lemma transmonRotUnitary_conjTranspose_eq_exp_neg (N : ℕ) (ω₀ α t : ℝ) :
    (transmonRotUnitary N ω₀ α t)ᴴ =
      NormedSpace.exp (-(Matrix.diagonal fun k : Fin N ↦
        Complex.I * (t * (-(ω₀ + α / 2) * k.val + (α / 2) * (k.val : ℝ) ^ 2)))) := by
  rw [transmonRotUnitary_def, ← Matrix.exp_conjTranspose, diagonal_conjTranspose]
  congr 1
  ext i j
  simp only [Matrix.neg_apply, Matrix.diagonal_apply]
  split_ifs with hij
  · subst hij
    simp only [Complex.star_def, map_mul, map_add, map_neg, map_div₀, map_pow,
      Complex.conj_ofReal, Complex.conj_natCast, map_ofNat, Complex.conj_I]
    ring
  · simp

/-- `transmonRotUnitary` is right-unitary (`U_0 * U_0ᴴ = 1`). -/
theorem transmonRotUnitary_mul_conjTranspose (N : ℕ) (ω₀ α t : ℝ) :
    transmonRotUnitary N ω₀ α t * (transmonRotUnitary N ω₀ α t)ᴴ = 1 := by
  let A : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun k : Fin N ↦
    Complex.I * (t * (-(ω₀ + α / 2) * k.val + (α / 2) * (k.val : ℝ) ^ 2))
  rw [transmonRotUnitary_conjTranspose_eq_exp_neg, transmonRotUnitary_def]
  change NormedSpace.exp A * NormedSpace.exp (-A) = 1
  rw [← Matrix.exp_add_of_commute A (-A) (Commute.neg_right (Commute.refl A)), add_neg_cancel,
    NormedSpace.exp_zero]

/-- `transmonRotUnitary` is left-unitary (`U_0ᴴ * U_0 = 1`). -/
theorem transmonRotUnitary_conjTranspose_mul (N : ℕ) (ω₀ α t : ℝ) :
    (transmonRotUnitary N ω₀ α t)ᴴ * transmonRotUnitary N ω₀ α t = 1 := by
  let A : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun k : Fin N ↦
    Complex.I * (t * (-(ω₀ + α / 2) * k.val + (α / 2) * (k.val : ℝ) ^ 2))
  rw [transmonRotUnitary_conjTranspose_eq_exp_neg, transmonRotUnitary_def]
  change NormedSpace.exp (-A) * NormedSpace.exp A = 1
  rw [← Matrix.exp_add_of_commute (-A) A (Commute.neg_left (Commute.refl A)), neg_add_cancel,
    NormedSpace.exp_zero]

/-- Rotating-frame `N`-level transmon Hamiltonian `H_R` (Paper Eq. L1537). -/
def transmonRotH (N : ℕ) (ℏ Ω Δ t : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  ((ℏ * Ω / 2 : ℝ) : ℂ) •
    (Complex.exp (Complex.I * (Δ * t)) • transmonLowering N +
      Complex.exp (-(Complex.I * (Δ * t))) • (transmonLowering N)ᴴ)

/-- Definitional formula for `transmonRotH`. -/
theorem transmonRotH_def (N : ℕ) (ℏ Ω Δ t : ℝ) :
    transmonRotH N ℏ Ω Δ t =
      ((ℏ * Ω / 2 : ℝ) : ℂ) •
        (Complex.exp (Complex.I * (Δ * t)) • transmonLowering N +
          Complex.exp (-(Complex.I * (Δ * t))) • (transmonLowering N)ᴴ) := by
  rfl

/-- `transmonRotH` is Hermitian for all real parameters. -/
theorem transmonRotH_isHermitian (N : ℕ) (ℏ Ω Δ t : ℝ) :
    (transmonRotH N ℏ Ω Δ t).IsHermitian := by
  have hreal : star ((Δ : ℂ) * (t : ℂ)) = (Δ : ℂ) * (t : ℂ) := by simp
  rw [transmonRotH_def, Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, conjTranspose_drive (transmonLowering N) ((Δ : ℂ) * (t : ℂ)) hreal]

/-- Nearest-neighbor transmon jump operator `A_k = |k⟩⟨k + 1|` (Paper Eq. L1506). -/
def transmonJumpOp (N : ℕ) (k : Fin (N - 1)) : Matrix (Fin N) (Fin N) ℂ :=
  matrixUnit ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩

/-- Definitional formula for `transmonJumpOp`. -/
theorem transmonJumpOp_def (N : ℕ) (k : Fin (N - 1)) :
    transmonJumpOp N k = matrixUnit ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ := by
  rfl

/-- Entrywise formula for `transmonJumpOp`. -/
@[simp]
theorem transmonJumpOp_apply (N : ℕ) (k : Fin (N - 1)) (r s : Fin N) :
    transmonJumpOp N k r s = if k.val = r.val ∧ k.val + 1 = s.val then 1 else 0 := by
  simp only [transmonJumpOp_def, matrixUnit_apply, Fin.ext_iff]

/-- Hilbert--Schmidt orthonormality of the nearest-neighbor jump operators `A_k`. -/
theorem trace_conjTranspose_transmonJumpOp_mul (N : ℕ) (j k : Fin (N - 1)) :
    ((transmonJumpOp N j)ᴴ * transmonJumpOp N k).trace = if j = k then 1 else 0 := by
  rw [transmonJumpOp_def, transmonJumpOp_def, trace_conjTranspose_matrixUnit_mul]
  have hiff : (⟨j.val, by omega⟩ : Fin N) = ⟨k.val, by omega⟩ ∧
      (⟨j.val + 1, by omega⟩ : Fin N) = ⟨k.val + 1, by omega⟩ ↔ j = k := by
    simp [Fin.ext_iff]
  split_ifs with h1 h2 h2 <;> simp_all

private lemma diagonal_mul_matrixUnit {κ : Type*} [Fintype κ] [DecidableEq κ]
    (u : κ → ℂ) (a b : κ) :
    Matrix.diagonal u * matrixUnit a b = u a • matrixUnit a b := by
  ext r s
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.smul_apply, matrixUnit_apply,
    smul_eq_mul, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  split_ifs with h1 <;> simp_all

private lemma matrixUnit_mul_diagonal {κ : Type*} [Fintype κ] [DecidableEq κ]
    (u : κ → ℂ) (a b : κ) :
    matrixUnit a b * Matrix.diagonal u = u b • matrixUnit a b := by
  ext r s
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.smul_apply, matrixUnit_apply,
    smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  split_ifs with h1 <;> simp_all

private lemma diagonal_mul_matrixUnit_mul_diagonal {κ : Type*} [Fintype κ] [DecidableEq κ]
    (u₁ u₂ : κ → ℂ) (a b : κ) :
    Matrix.diagonal u₁ * matrixUnit a b * Matrix.diagonal u₂ = (u₁ a * u₂ b) • matrixUnit a b := by
  rw [diagonal_mul_matrixUnit, Matrix.smul_mul, matrixUnit_mul_diagonal, smul_smul]

/-- For `N = 2`, conjugating `transmonFullH` by `transmonRotUnitary` (in the picture
`ρ(t) = U_0† ρ_S(t) U_0`) yields `transmonRotH 2 ℏ Ω (ω - ω₀) t` with detuning `Δ = ω - ω₀`. -/
theorem transmonFullH_conj_transmonRotUnitary_two (ℏ ω₀ α Ω ω t : ℝ) :
    (transmonRotUnitary 2 ω₀ α t)ᴴ * transmonFullH 2 ℏ ω₀ α Ω ω t *
        transmonRotUnitary 2 ω₀ α t +
      (ℏ : ℂ) • Matrix.diagonal (fun k : Fin 2 ↦
        ((-(ω₀ + α / 2) * k.val + (α / 2) * (k.val : ℝ) ^ 2 : ℝ) : ℂ)) =
      transmonRotH 2 ℏ Ω (ω - ω₀) t := by
  have hsq0 : (matrixUnit (0 : Fin 2) 1) ^ 2 = 0 := by
    rw [pow_two]
    ext r s
    fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, matrixUnit_apply]
  have hanh0 : (matrixUnit (0 : Fin 2) 1)ᴴ ^ 2 * (matrixUnit (0 : Fin 2) 1) ^ 2 = 0 := by
    rw [hsq0, Matrix.mul_zero]
  have hE01_adj : (matrixUnit (0 : Fin 2) 1)ᴴ = matrixUnit 1 0 := by
    ext r s
    fin_cases r <;> fin_cases s <;> simp [matrixUnit_apply]
  have hE11 : (matrixUnit (0 : Fin 2) 1)ᴴ * matrixUnit 0 1 = matrixUnit 1 1 := by
    ext r s
    fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, matrixUnit_apply]
  let u : Fin 2 → ℂ := ![1, Complex.exp (-(Complex.I * ((ω₀ : ℂ) * (t : ℂ))))]
  let uH : Fin 2 → ℂ := ![1, Complex.exp (Complex.I * ((ω₀ : ℂ) * (t : ℂ)))]
  have hU_eq : transmonRotUnitary 2 ω₀ α t = Matrix.diagonal u := by
    rw [transmonRotUnitary_eq_diagonal]
    congr 1
    ext k
    fin_cases k
    · simp [u]
    · simp only [Nat.cast_one, u]
      congr 1
      push_cast
      ring
  have hUh_eq : (transmonRotUnitary 2 ω₀ α t)ᴴ = Matrix.diagonal uH := by
    rw [hU_eq, diagonal_conjTranspose]
    congr 1
    ext k
    fin_cases k
    · simp [u, uH]
    · have hreal : star (-((ω₀ : ℂ) * (t : ℂ))) = -((ω₀ : ℂ) * (t : ℂ)) := by simp
      have hstar : star (Complex.exp (-(Complex.I * ((ω₀ : ℂ) * (t : ℂ))))) =
          Complex.exp (Complex.I * ((ω₀ : ℂ) * (t : ℂ))) := by
        simpa [mul_neg] using star_cexp_I_mul_self_conj (-((ω₀ : ℂ) * (t : ℂ))) hreal
      simpa [u, uH] using hstar
  have hdiag_eq : (ℏ : ℂ) • Matrix.diagonal (fun k : Fin 2 ↦
      ((-(ω₀ + α / 2) * k.val + (α / 2) * (k.val : ℝ) ^ 2 : ℝ) : ℂ)) =
      (-((ℏ : ℂ) * (ω₀ : ℂ))) • matrixUnit (1 : Fin 2) 1 := by
    ext r s
    fin_cases r <;> fin_cases s <;> simp [matrixUnit_apply]
  have hphase1 : Complex.exp (Complex.I * ((ω : ℂ) * (t : ℂ))) *
      Complex.exp (-(Complex.I * ((ω₀ : ℂ) * (t : ℂ)))) =
      Complex.exp (Complex.I * (((ω - ω₀ : ℝ) : ℂ) * (t : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hphase2 : Complex.exp (Complex.I * ((ω₀ : ℂ) * (t : ℂ))) *
      Complex.exp (-(Complex.I * ((ω : ℂ) * (t : ℂ)))) =
      Complex.exp (-(Complex.I * (((ω - ω₀ : ℝ) : ℂ) * (t : ℂ)))) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h1mul : Complex.exp (Complex.I * ((ω₀ : ℂ) * (t : ℂ))) *
      Complex.exp (-(Complex.I * ((ω₀ : ℂ) * (t : ℂ)))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [hUh_eq, hU_eq, hdiag_eq, transmonFullH_def, transmonRotH_def, transmonLowering_two,
    hanh0, smul_zero, add_zero, hE11, hE01_adj]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    diagonal_mul_matrixUnit_mul_diagonal]
  have hc11 : uH 1 * u 1 = 1 := by simpa [u, uH] using h1mul
  have hc01 : uH 0 * u 1 = Complex.exp (-(Complex.I * ((ω₀ : ℂ) * (t : ℂ)))) := by
    simp [u, uH]
  have hc10 : uH 1 * u 0 = Complex.exp (Complex.I * ((ω₀ : ℂ) * (t : ℂ))) := by
    simp [u, uH]
  rw [hc11, hc01, hc10, one_smul]
  have hdrive1 : Complex.exp (Complex.I * ((ω : ℂ) * (t : ℂ))) •
      (Complex.exp (-(Complex.I * ((ω₀ : ℂ) * (t : ℂ)))) • matrixUnit (0 : Fin 2) 1) =
      Complex.exp (Complex.I * (((ω - ω₀ : ℝ) : ℂ) * (t : ℂ))) • matrixUnit 0 1 := by
    rw [smul_smul, hphase1]
  have hdrive2 : Complex.exp (-(Complex.I * ((ω : ℂ) * (t : ℂ)))) •
      (Complex.exp (Complex.I * ((ω₀ : ℂ) * (t : ℂ))) • matrixUnit (1 : Fin 2) 0) =
      Complex.exp (-(Complex.I * (((ω - ω₀ : ℝ) : ℂ) * (t : ℂ)))) • matrixUnit 1 0 := by
    rw [smul_smul, mul_comm, hphase2]
  rw [hdrive1, hdrive2]
  ext r s
  simp only [Matrix.add_apply, Matrix.smul_apply, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_ofNat, Complex.ofReal_sub, smul_eq_mul]
  ring

/-- The uniform-rate nearest-neighbor Lindbladian commutes with conjugation by
`transmonRotUnitary` (Paper Eq. L1528--1532). -/
theorem transmonRotUnitary_conj_liouvilleL (N : ℕ) (ω₀ α t γRate : ℝ)
    (ρ : Matrix (Fin N) (Fin N) ℂ) :
    let U := transmonRotUnitary N ω₀ α t
    let γ : Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ := (γRate : ℂ) • 1
    U * liouvilleL γ (transmonJumpOp N) ρ * Uᴴ =
      liouvilleL γ (transmonJumpOp N) (U * ρ * Uᴴ) := by
  intro U γ
  let u : Fin N → ℂ := fun k ↦
    Complex.exp (Complex.I * (t * (-(ω₀ + α / 2) * k.val + (α / 2) * (k.val : ℝ) ^ 2)))
  have hU : U = Matrix.diagonal u := transmonRotUnitary_eq_diagonal N ω₀ α t
  have hu_mul : ∀ k : Fin N, u k * star (u k) = 1 := fun k ↦ by
    have hr : star ((t : ℂ) * (-(ω₀ + α / 2 : ℂ) * k.val + (α / 2 : ℂ) * (k.val : ℂ) ^ 2)) =
        (t : ℂ) * (-(ω₀ + α / 2 : ℂ) * k.val + (α / 2 : ℂ) * (k.val : ℂ) ^ 2) := by simp
    dsimp only [u]
    push_cast
    rw [star_cexp_I_mul_self_conj _ hr, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hconj_jump : ∀ (k : Fin (N - 1)) (σ : Matrix (Fin N) (Fin N) ℂ),
      U * (transmonJumpOp N k * σ * (transmonJumpOp N k)ᴴ) * Uᴴ =
        transmonJumpOp N k * (U * σ * Uᴴ) * (transmonJumpOp N k)ᴴ := fun k σ ↦ by
    let a : Fin N := ⟨k.val, by omega⟩
    let b : Fin N := ⟨k.val + 1, by omega⟩
    have hUA : U * transmonJumpOp N k = u a • transmonJumpOp N k := by
      rw [hU, transmonJumpOp_def, diagonal_mul_matrixUnit]
    have hAU : transmonJumpOp N k * U = u b • transmonJumpOp N k := by
      rw [hU, transmonJumpOp_def, matrixUnit_mul_diagonal]
    have hAUH : (transmonJumpOp N k)ᴴ * Uᴴ = star (u a) • (transmonJumpOp N k)ᴴ := by
      simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul] using
        congrArg Matrix.conjTranspose hUA
    have hUAH : Uᴴ * (transmonJumpOp N k)ᴴ = star (u b) • (transmonJumpOp N k)ᴴ := by
      simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul] using
        congrArg Matrix.conjTranspose hAU
    calc
      U * (transmonJumpOp N k * σ * (transmonJumpOp N k)ᴴ) * Uᴴ
          = (U * transmonJumpOp N k) * σ * ((transmonJumpOp N k)ᴴ * Uᴴ) := by
              simp only [Matrix.mul_assoc]
      _ = (u a * star (u a)) • (transmonJumpOp N k * σ * (transmonJumpOp N k)ᴴ) := by
            rw [hUA, hAUH]
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
      _ = (u b * star (u b)) • (transmonJumpOp N k * σ * (transmonJumpOp N k)ᴴ) := by
            rw [hu_mul a, hu_mul b]
      _ = (transmonJumpOp N k * U) * σ * (Uᴴ * (transmonJumpOp N k)ᴴ) := by
            rw [hAU, hUAH]
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
      _ = transmonJumpOp N k * (U * σ * Uᴴ) * (transmonJumpOp N k)ᴴ := by
            simp only [Matrix.mul_assoc]
  have hcomm_diag : ∀ k : Fin (N - 1),
      U * ((transmonJumpOp N k)ᴴ * transmonJumpOp N k) =
        ((transmonJumpOp N k)ᴴ * transmonJumpOp N k) * U := fun k ↦ by
    have hdiag : (transmonJumpOp N k)ᴴ * transmonJumpOp N k =
        matrixUnit ⟨k.val + 1, by omega⟩ ⟨k.val + 1, by omega⟩ := by
      ext r s
      simp only [transmonJumpOp_def, Matrix.mul_apply, Matrix.conjTranspose_apply, matrixUnit_apply]
      rw [Finset.sum_eq_single ⟨k.val, by omega⟩]
      · by_cases hr : (⟨k.val + 1, by omega⟩ : Fin N) = r <;>
          by_cases hs : (⟨k.val + 1, by omega⟩ : Fin N) = s <;>
          simp [hr, hs, eq_comm]
      · intro m _ hm
        have hne : (⟨k.val, by omega⟩ : Fin N) ≠ m := fun h ↦ hm h.symm
        simp [hne]
      · intro hm
        exact False.elim (hm (Finset.mem_univ _))
    rw [hdiag, hU, diagonal_mul_matrixUnit, matrixUnit_mul_diagonal]
  have hcomm_diag' : ∀ k : Fin (N - 1),
      Uᴴ * ((transmonJumpOp N k)ᴴ * transmonJumpOp N k) =
        ((transmonJumpOp N k)ᴴ * transmonJumpOp N k) * Uᴴ := fun k ↦ by
    have h := congrArg Matrix.conjTranspose (hcomm_diag k)
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using h.symm
  simp only [liouvilleL_apply, γ, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_add, Matrix.add_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    congr 1
    have hterm1 : U * (transmonJumpOp N i * ρ * (transmonJumpOp N i)ᴴ) * Uᴴ =
        transmonJumpOp N i * (U * ρ * Uᴴ) * (transmonJumpOp N i)ᴴ :=
      hconj_jump i ρ
    have hterm2 : U * ((transmonJumpOp N i)ᴴ * transmonJumpOp N i * ρ) * Uᴴ =
        (transmonJumpOp N i)ᴴ * transmonJumpOp N i * (U * ρ * Uᴴ) := by
      calc
        U * ((transmonJumpOp N i)ᴴ * transmonJumpOp N i * ρ) * Uᴴ
            = (U * ((transmonJumpOp N i)ᴴ * transmonJumpOp N i)) * ρ * Uᴴ := by
                simp only [Matrix.mul_assoc]
        _ = (((transmonJumpOp N i)ᴴ * transmonJumpOp N i) * U) * ρ * Uᴴ := by
              rw [hcomm_diag i]
        _ = (transmonJumpOp N i)ᴴ * transmonJumpOp N i * (U * ρ * Uᴴ) := by
              simp only [Matrix.mul_assoc]
    have hterm3 : U * (ρ * ((transmonJumpOp N i)ᴴ * transmonJumpOp N i)) * Uᴴ =
        (U * ρ * Uᴴ) * ((transmonJumpOp N i)ᴴ * transmonJumpOp N i) := by
      calc
        U * (ρ * ((transmonJumpOp N i)ᴴ * transmonJumpOp N i)) * Uᴴ
            = U * ρ * (((transmonJumpOp N i)ᴴ * transmonJumpOp N i) * Uᴴ) := by
                simp only [Matrix.mul_assoc]
        _ = U * ρ * (Uᴴ * ((transmonJumpOp N i)ᴴ * transmonJumpOp N i)) := by
              rw [← hcomm_diag' i]
        _ = (U * ρ * Uᴴ) * ((transmonJumpOp N i)ᴴ * transmonJumpOp N i) := by
              simp only [Matrix.mul_assoc]
    rw [hterm1, hterm2, hterm3]
  · simp [hij]

end MultiLevelTransmon

section ExplicitPauliStructureConstants

private lemma inv_sqrt_two_mul_inv_sqrt_two :
    ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = (1 / 2 : ℂ) := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

private lemma inv_sqrt_two_eq_sqrt_two_div_two :
    ((Real.sqrt 2)⁻¹ : ℂ) = (Real.sqrt 2 : ℂ) * (1 / 2 : ℂ) := by
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  apply mul_left_cancel₀ hne
  rw [mul_inv_cancel₀ hne, ← mul_assoc, hsq]
  norm_num

/-- Explicit `2 × 2` matrix forms of the one-qubit orthonormal Pauli basis `pauliBasis1`
(Paper Eqs. L1566--1586). -/
theorem pauliBasis1_eq_explicit :
    pauliBasis1 0 = ((Real.sqrt 2)⁻¹ : ℂ) • !![1, 0; 0, 1] ∧
      pauliBasis1 1 = ((Real.sqrt 2)⁻¹ : ℂ) • !![0, 1; 1, 0] ∧
      pauliBasis1 2 = ((Real.sqrt 2)⁻¹ : ℂ) • !![0, -Complex.I; Complex.I, 0] ∧
      pauliBasis1 3 = ((Real.sqrt 2)⁻¹ : ℂ) • !![1, 0; 0, -1] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pauliBasis1_apply, pauliMatrix_zero, Matrix.one_fin_two]
  · rw [pauliBasis1_apply, pauliMatrix_one_eq_matrix]
  · rw [pauliBasis1_apply, pauliMatrix_two_eq_matrix]
  · rw [pauliBasis1_apply, pauliMatrix_three_eq_matrix]

private lemma zConst_pauliBasis1_eq (k i j : Fin 4) :
    zConst pauliBasis1 k i j =
      (Real.sqrt 2 : ℂ) *
        ((1 / 2 : ℂ) * (pauliMatrix k * pauliMatrix i * pauliMatrix j).trace) := by
  simp only [zConst_def, pauliBasis1_apply, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul]
  calc
    2 * (((Real.sqrt 2)⁻¹ : ℂ) * (((Real.sqrt 2)⁻¹ : ℂ) * (((Real.sqrt 2)⁻¹ : ℂ) *
        (pauliMatrix k * pauliMatrix i * pauliMatrix j).trace)))
      = 2 * (((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ)) * ((Real.sqrt 2)⁻¹ : ℂ) *
          (pauliMatrix k * pauliMatrix i * pauliMatrix j).trace := by ring
    _ = (Real.sqrt 2 : ℂ) *
          ((1 / 2 : ℂ) * (pauliMatrix k * pauliMatrix i * pauliMatrix j).trace) := by
        rw [inv_sqrt_two_mul_inv_sqrt_two, inv_sqrt_two_eq_sqrt_two_div_two]; ring

private lemma ZMat_pauliBasis1_eq_of_matrix (k : Fin 4) (M : Matrix (Fin 4) (Fin 4) ℂ)
    (hM : ∀ i j : Fin 4,
      (1 / 2 : ℂ) * (pauliMatrix k * pauliMatrix i * pauliMatrix j).trace = M i j) :
    ZMat pauliBasis1 k = (Real.sqrt 2 : ℂ) • M := by
  ext i j
  rw [ZMat_apply, zConst_pauliBasis1_eq, hM i j, Matrix.smul_apply, smul_eq_mul]

/-- Explicit `4 × 4` matrix form of `ZMat pauliBasis1 0` (Paper Eq. L1591). -/
theorem ZMat_pauliBasis1_0 :
    ZMat pauliBasis1 0 =
      (Real.sqrt 2 : ℂ) • !![(1 : ℂ), 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
  rw [ZMat_eq_smul_one_of_eq_inv_sqrt_one pauliBasis1 pauliBasis1_zero]
  have hfac : (2 / (Real.sqrt (Fintype.card (Fin 2)) : ℂ)) = (Real.sqrt 2 : ℂ) := by
    simp only [Fintype.card_fin, Nat.cast_ofNat, div_eq_mul_inv, inv_sqrt_two_eq_sqrt_two_div_two]
    ring
  rw [hfac]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit `4 × 4` matrix form of `ZMat pauliBasis1 1` (Paper Eq. L1599). -/
theorem ZMat_pauliBasis1_1 :
    ZMat pauliBasis1 1 =
      (Real.sqrt 2 : ℂ) •
        !![(0 : ℂ), 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, Complex.I; 0, 0, -Complex.I, 0] := by
  refine ZMat_pauliBasis1_eq_of_matrix 1 _ fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [TauCeti.pauli_apply, Matrix.trace_fin_two] <;>
    ring

/-- Explicit `4 × 4` matrix form of `ZMat pauliBasis1 2` (Paper Eq. L1607). -/
theorem ZMat_pauliBasis1_2 :
    ZMat pauliBasis1 2 =
      (Real.sqrt 2 : ℂ) •
        !![(0 : ℂ), 0, 1, 0; 0, 0, 0, -Complex.I; 1, 0, 0, 0; 0, Complex.I, 0, 0] := by
  refine ZMat_pauliBasis1_eq_of_matrix 2 _ fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [TauCeti.pauli_apply, Matrix.trace_fin_two] <;>
    ring

/-- Explicit `4 × 4` matrix form of `ZMat pauliBasis1 3` (Paper Eq. L1615). -/
theorem ZMat_pauliBasis1_3 :
    ZMat pauliBasis1 3 =
      (Real.sqrt 2 : ℂ) •
        !![(0 : ℂ), 0, 0, 1; 0, 0, Complex.I, 0; 0, -Complex.I, 0, 0; 1, 0, 0, 0] := by
  refine ZMat_pauliBasis1_eq_of_matrix 3 _ fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [TauCeti.pauli_apply, Matrix.trace_fin_two] <;>
    ring

private lemma CMat_eq_im_ZMat {κ ι : Type*} [Fintype κ] [Fintype ι]
    (b : HermitianBasis κ ι) (k i j : ι) :
    CMat b k i j = ((ZMat b k i j).im : ℂ) := by
  rw [CMat_apply, ZMat_apply, zConst_eq_bConst_add_I_mul_cConst]
  simp

private lemma BMat_eq_re_ZMat {κ ι : Type*} [Fintype κ] [Fintype ι]
    (b : HermitianBasis κ ι) (k i j : ι) :
    BMat b k i j = ((ZMat b k i j).re : ℂ) := by
  rw [BMat_apply, ZMat_apply, zConst_eq_bConst_add_I_mul_cConst]
  simp

/-- Explicit `4 × 4` Lie structure-constant matrix `CMat pauliBasis1 0 = 0`. -/
theorem CMat_pauliBasis1_0 : CMat pauliBasis1 0 = 0 :=
  CMat_eq_zero_of_eq_inv_sqrt_one pauliBasis1 pauliBasis1_zero

/-- Explicit `4 × 4` Lie structure-constant matrix `CMat pauliBasis1 1`. -/
theorem CMat_pauliBasis1_1 :
    CMat pauliBasis1 1 =
      (Real.sqrt 2 : ℂ) • !![(0 : ℂ), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0] := by
  ext i j
  rw [CMat_eq_im_ZMat, ZMat_pauliBasis1_1]
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit `4 × 4` Lie structure-constant matrix `CMat pauliBasis1 2`. -/
theorem CMat_pauliBasis1_2 :
    CMat pauliBasis1 2 =
      (Real.sqrt 2 : ℂ) • !![(0 : ℂ), 0, 0, 0; 0, 0, 0, -1; 0, 0, 0, 0; 0, 1, 0, 0] := by
  ext i j
  rw [CMat_eq_im_ZMat, ZMat_pauliBasis1_2]
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit `4 × 4` Lie structure-constant matrix `CMat pauliBasis1 3`. -/
theorem CMat_pauliBasis1_3 :
    CMat pauliBasis1 3 =
      (Real.sqrt 2 : ℂ) • !![(0 : ℂ), 0, 0, 0; 0, 0, 1, 0; 0, -1, 0, 0; 0, 0, 0, 0] := by
  ext i j
  rw [CMat_eq_im_ZMat, ZMat_pauliBasis1_3]
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit `4 × 4` Jordan structure-constant matrix `BMat pauliBasis1 0`. -/
theorem BMat_pauliBasis1_0 :
    BMat pauliBasis1 0 =
      (Real.sqrt 2 : ℂ) • !![(1 : ℂ), 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
  ext i j
  rw [BMat_eq_re_ZMat, ZMat_pauliBasis1_0]
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit `4 × 4` Jordan structure-constant matrix `BMat pauliBasis1 1`. -/
theorem BMat_pauliBasis1_1 :
    BMat pauliBasis1 1 =
      (Real.sqrt 2 : ℂ) • !![(0 : ℂ), 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
  ext i j
  rw [BMat_eq_re_ZMat, ZMat_pauliBasis1_1]
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit `4 × 4` Jordan structure-constant matrix `BMat pauliBasis1 2`. -/
theorem BMat_pauliBasis1_2 :
    BMat pauliBasis1 2 =
      (Real.sqrt 2 : ℂ) • !![(0 : ℂ), 0, 1, 0; 0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0] := by
  ext i j
  rw [BMat_eq_re_ZMat, ZMat_pauliBasis1_2]
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit `4 × 4` Jordan structure-constant matrix `BMat pauliBasis1 3`. -/
theorem BMat_pauliBasis1_3 :
    BMat pauliBasis1 3 =
      (Real.sqrt 2 : ℂ) • !![(0 : ℂ), 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0] := by
  ext i j
  rw [BMat_eq_re_ZMat, ZMat_pauliBasis1_3]
  fin_cases i <;> fin_cases j <;> simp

end ExplicitPauliStructureConstants

section OneQubitTransmon

/-- Truncated one-qubit interaction-picture transmon Hamiltonian `H_i` (Paper Eq. L1643). -/
def transmonQubitH (Ω Δ t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Ω / 2 : ℝ) : ℂ) •
    !![0, Complex.exp (Complex.I * (Δ * t)); Complex.exp (-(Complex.I * (Δ * t))), 0]

/-- Definitional formula for `transmonQubitH`. -/
theorem transmonQubitH_def (Ω Δ t : ℝ) :
    transmonQubitH Ω Δ t =
      ((Ω / 2 : ℝ) : ℂ) •
        !![0, Complex.exp (Complex.I * (Δ * t)); Complex.exp (-(Complex.I * (Δ * t))), 0] := by
  rfl

/-- `transmonQubitH Ω Δ t` is Hermitian for all real `Ω, Δ, t`. -/
theorem transmonQubitH_isHermitian (Ω Δ t : ℝ) : (transmonQubitH Ω Δ t).IsHermitian := by
  have hreal : star ((Δ : ℂ) * (t : ℂ)) = (Δ : ℂ) * (t : ℂ) := by simp
  have h1 := star_cexp_I_mul_self_conj ((Δ : ℂ) * (t : ℂ)) hreal
  have h2 : star (Complex.exp (-(Complex.I * ((Δ : ℂ) * (t : ℂ))))) =
      Complex.exp (Complex.I * ((Δ : ℂ) * (t : ℂ))) := by
    rw [← h1, star_star]
  rw [transmonQubitH_def, Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h1, h2]

/-- The `N = 2`, `ℏ = 1` rotating-frame Hamiltonian `transmonRotH 2 1 Ω Δ t` coincides with
`transmonQubitH Ω Δ t`. -/
theorem transmonRotH_two_one_eq_transmonQubitH (Ω Δ t : ℝ) :
    transmonRotH 2 1 Ω Δ t = transmonQubitH Ω Δ t := by
  rw [transmonRotH_def, transmonQubitH_def, transmonLowering_two, one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixUnit_apply]

private lemma cexp_I_mul_real (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

private lemma cexp_neg_I_mul_real (θ : ℝ) :
    Complex.exp (-(Complex.I * (θ : ℂ))) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
  rw [show -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
    Complex.ofReal_cos, Complex.ofReal_sin]
  ring

/-- Repaired Hamiltonian coordinate vector in `pauliBasis1` (correcting the `Ω / 2` factor in
Paper Eq. L1654 to `Ω / √2`). -/
theorem transmonQubitH_coord (Ω Δ t : ℝ) :
    pauliBasis1.coord (transmonQubitH Ω Δ t) 0 = 0 ∧
      pauliBasis1.coord (transmonQubitH Ω Δ t) 1 = ((Ω / Real.sqrt 2 * Real.cos (Δ * t) : ℝ) : ℂ) ∧
      pauliBasis1.coord (transmonQubitH Ω Δ t) 2 =
        ((-(Ω / Real.sqrt 2 * Real.sin (Δ * t)) : ℝ) : ℂ) ∧
      pauliBasis1.coord (transmonQubitH Ω Δ t) 3 = 0 := by
  have h1 : pauliBasis1.coord (transmonQubitH Ω Δ t) 1 =
      ((Ω / Real.sqrt 2 * Real.cos (Δ * t) : ℝ) : ℂ) := by
    rw [pauliBasis1.coord_apply, transmonQubitH_def, pauliBasis1_eq_explicit.2.1,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
      smul_eq_mul, Matrix.trace_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [← Complex.ofReal_mul (Δ : ℝ) t, cexp_I_mul_real, cexp_neg_I_mul_real]
    push_cast
    simp_rw [div_eq_mul_inv, inv_sqrt_two_eq_sqrt_two_div_two]
    ring
  have h2 : pauliBasis1.coord (transmonQubitH Ω Δ t) 2 =
      ((-(Ω / Real.sqrt 2 * Real.sin (Δ * t)) : ℝ) : ℂ) := by
    rw [pauliBasis1.coord_apply, transmonQubitH_def, pauliBasis1_eq_explicit.2.2.1,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
      smul_eq_mul, Matrix.trace_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [← Complex.ofReal_mul (Δ : ℝ) t, cexp_I_mul_real, cexp_neg_I_mul_real]
    push_cast
    simp_rw [div_eq_mul_inv, inv_sqrt_two_eq_sqrt_two_div_two]
    ring_nf
    simp only [Complex.I_sq]
    ring
  refine ⟨?_, h1, h2, ?_⟩
  · rw [pauliBasis1.coord_apply, transmonQubitH_def, pauliBasis1_eq_explicit.1]
    simp [Matrix.trace_fin_two]
  · rw [pauliBasis1.coord_apply, transmonQubitH_def, pauliBasis1_eq_explicit.2.2.2]
    simp [Matrix.trace_fin_two]

/-- Single jump operator `A = |0⟩⟨1|` for the one-qubit transmon (Paper Eq. L1664). -/
def transmonQubitA : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun _ ↦ matrixUnit 0 1

/-- Definitional formula for `transmonQubitA`. -/
theorem transmonQubitA_def :
    transmonQubitA = fun _ : Fin 1 ↦ matrixUnit (0 : Fin 2) 1 := by
  rfl

/-- Componentwise evaluation of `transmonQubitA`. -/
@[simp]
theorem transmonQubitA_apply (i : Fin 1) : transmonQubitA i = matrixUnit 0 1 := by
  rfl

/-- `transmonQubitA` agrees with `transmonJumpOp 2`. -/
theorem transmonQubitA_eq_transmonJumpOp : transmonQubitA = transmonJumpOp 2 := by
  ext i r s
  fin_cases i
  simp [transmonQubitA_apply, transmonJumpOp_apply, matrixUnit_apply, Fin.ext_iff]

/-- Coordinates of the one-qubit jump operator `transmonQubitA 0` in `pauliBasis1`. -/
theorem transmonQubitA_coord :
    pauliBasis1.coord (transmonQubitA 0) 0 = 0 ∧
      pauliBasis1.coord (transmonQubitA 0) 1 = ((Real.sqrt 2)⁻¹ : ℂ) ∧
      pauliBasis1.coord (transmonQubitA 0) 2 = Complex.I * ((Real.sqrt 2)⁻¹ : ℂ) ∧
      pauliBasis1.coord (transmonQubitA 0) 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pauliBasis1.coord_apply, transmonQubitA_apply, pauliBasis1_eq_explicit.1]
    simp [Matrix.trace_fin_two, Matrix.mul_apply, matrixUnit_apply]
  · rw [pauliBasis1.coord_apply, transmonQubitA_apply, pauliBasis1_eq_explicit.2.1]
    simp [Matrix.trace_fin_two, Matrix.mul_apply, matrixUnit_apply]
  · rw [pauliBasis1.coord_apply, transmonQubitA_apply, pauliBasis1_eq_explicit.2.2.1]
    simp [Matrix.trace_fin_two, Matrix.mul_apply, matrixUnit_apply, mul_comm]
  · rw [pauliBasis1.coord_apply, transmonQubitA_apply, pauliBasis1_eq_explicit.2.2.2]
    simp [Matrix.trace_fin_two, Matrix.mul_apply, matrixUnit_apply]

/-- `1 × 1` decay-rate matrix `![![γRate]]` for the one-qubit transmon. -/
def transmonQubitGammaMat (γRate : ℝ) : Matrix (Fin 1) (Fin 1) ℂ :=
  !![(γRate : ℂ)]

/-- Definitional formula for `transmonQubitGammaMat`. -/
theorem transmonQubitGammaMat_def (γRate : ℝ) :
    transmonQubitGammaMat γRate = !![(γRate : ℂ)] := by
  rfl

/-- Entrywise evaluation of `transmonQubitGammaMat`. -/
@[simp]
theorem transmonQubitGammaMat_apply (γRate : ℝ) (i j : Fin 1) :
    transmonQubitGammaMat γRate i j = (γRate : ℂ) := by
  fin_cases i; fin_cases j; rfl

/-- `transmonQubitGammaMat γRate` is Hermitian for every real `γRate`. -/
theorem transmonQubitGammaMat_isHermitian (γRate : ℝ) :
    (transmonQubitGammaMat γRate).IsHermitian := by
  ext i j
  fin_cases i; fin_cases j
  simp

/-- Explicit `4 × 4` transformed rate matrix `Γ` for the one-qubit transmon (Paper Eq. L1669). -/
theorem transmonQubitGammaBasis_eq (γRate : ℝ) :
    gammaBasis pauliBasis1 (transmonQubitGammaMat γRate) transmonQubitA =
      ((γRate / 2 : ℝ) : ℂ) •
        !![0, 0, 0, 0; 0, 1, Complex.I, 0; 0, -Complex.I, 1, 0; 0, 0, 0, 0] := by
  have hc := transmonQubitA_coord
  have hcoord : ∀ k : Fin 4, pauliBasis1.coord (transmonQubitA 0) k =
      match k with
      | 0 => 0
      | 1 => ((Real.sqrt 2)⁻¹ : ℂ)
      | 2 => Complex.I * ((Real.sqrt 2)⁻¹ : ℂ)
      | 3 => 0 := fun k ↦ by
    fin_cases k
    · exact hc.1
    · exact hc.2.1
    · exact hc.2.2.1
    · exact hc.2.2.2
  have hsq_pow : ((Real.sqrt 2)⁻¹ : ℂ) ^ 2 = (1 / 2 : ℂ) := by
    rw [pow_two, inv_sqrt_two_mul_inv_sqrt_two]
  ext k l
  rw [gammaBasis_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Finset.sum_singleton, transmonQubitGammaMat_apply, hcoord k, hcoord l]
  fin_cases k <;> fin_cases l
  all_goals simp
  · ring_nf; rw [hsq_pow]; ring
  · ring_nf; rw [hsq_pow]; ring
  · ring_nf; rw [hsq_pow]; ring
  · ring_nf; rw [hsq_pow, Complex.I_sq]; ring

/-- Explicit contracted dissipative vector `gammaZTrace` for the one-qubit transmon. -/
theorem transmonQubitGammaZTrace_eq (γRate : ℝ) :
    gammaZTrace pauliBasis1 (transmonQubitGammaMat γRate) transmonQubitA 0 =
        (Real.sqrt 2 : ℂ) * (γRate : ℂ) ∧
      gammaZTrace pauliBasis1 (transmonQubitGammaMat γRate) transmonQubitA 1 = 0 ∧
      gammaZTrace pauliBasis1 (transmonQubitGammaMat γRate) transmonQubitA 2 = 0 ∧
      gammaZTrace pauliBasis1 (transmonQubitGammaMat γRate) transmonQubitA 3 =
        -((Real.sqrt 2 : ℂ) * (γRate : ℂ)) := by
  have hG : ∀ k l : Fin 4,
      gammaBasis pauliBasis1 (transmonQubitGammaMat γRate) transmonQubitA k l =
        match k, l with
        | 1, 1 => ((γRate / 2 : ℝ) : ℂ)
        | 1, 2 => ((γRate / 2 : ℝ) : ℂ) * Complex.I
        | 2, 1 => -(((γRate / 2 : ℝ) : ℂ) * Complex.I)
        | 2, 2 => ((γRate / 2 : ℝ) : ℂ)
        | _, _ => 0 := by
    intro k l
    rw [transmonQubitGammaBasis_eq]
    fin_cases k <;> fin_cases l <;> simp
  have hgen : ∀ p : Fin 4,
      gammaZTrace pauliBasis1 (transmonQubitGammaMat γRate) transmonQubitA p =
        ((γRate / 2 : ℝ) : ℂ) *
          (ZMat pauliBasis1 1 1 p + Complex.I * ZMat pauliBasis1 1 2 p -
            Complex.I * ZMat pauliBasis1 2 1 p + ZMat pauliBasis1 2 2 p) := fun p ↦ by
    rw [gammaZTrace_apply, Fin.sum_univ_four]
    simp only [Fin.sum_univ_four, hG, ZMat_apply, zero_mul, add_zero, zero_add]
    ring
  have hZ1 : ∀ i j : Fin 4, ZMat pauliBasis1 1 i j = (Real.sqrt 2 : ℂ) *
      match i, j with
      | 0, 1 => 1
      | 1, 0 => 1
      | 2, 3 => Complex.I
      | 3, 2 => -Complex.I
      | _, _ => 0 := fun i j ↦ by
    rw [ZMat_pauliBasis1_1]
    fin_cases i <;> fin_cases j <;> simp
  have hZ2 : ∀ i j : Fin 4, ZMat pauliBasis1 2 i j = (Real.sqrt 2 : ℂ) *
      match i, j with
      | 0, 2 => 1
      | 2, 0 => 1
      | 1, 3 => -Complex.I
      | 3, 1 => Complex.I
      | _, _ => 0 := fun i j ↦ by
    rw [ZMat_pauliBasis1_2]
    fin_cases i <;> fin_cases j <;> simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hgen 0, hZ1, hZ1, hZ2, hZ2]
    push_cast
    ring
  · rw [hgen 1, hZ1, hZ1, hZ2, hZ2]
    simp
  · rw [hgen 2, hZ1, hZ1, hZ2, hZ2]
    simp
  · rw [hgen 3, hZ1, hZ1, hZ2, hZ2]
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring

/-- Repaired `4 × 4` coefficient matrix `Λ` for the one-qubit transmon (correcting the signs of
all `Ω` entries printed in Paper Eq. L1685). -/
theorem transmonQubitLambda_eq (Ω Δ t γRate : ℝ) :
    lambdaMatrix pauliBasis1 0 1 (transmonQubitH Ω Δ t) (transmonQubitGammaMat γRate)
        transmonQubitA =
      !![-(γRate : ℂ), -(Complex.I * (Ω * Real.cos (Δ * t))),
          Complex.I * (Ω * Real.sin (Δ * t)), (γRate / 2 : ℂ);
        Complex.I * (Ω * Real.cos (Δ * t)), (γRate / 2 : ℂ), Complex.I * (γRate / 2 : ℂ), 0;
        -(Complex.I * (Ω * Real.sin (Δ * t))), -(Complex.I * (γRate / 2 : ℂ)), (γRate / 2 : ℂ), 0;
        (γRate / 2 : ℂ), 0, 0, 0] := by
  have hH := transmonQubitH_coord Ω Δ t
  have hZ := transmonQubitGammaZTrace_eq γRate
  have hH_val : ∀ k : Fin 4, pauliBasis1.coord (transmonQubitH Ω Δ t) k =
      match k with
      | 0 => 0
      | 1 => ((Ω / Real.sqrt 2 * Real.cos (Δ * t) : ℝ) : ℂ)
      | 2 => ((-(Ω / Real.sqrt 2 * Real.sin (Δ * t)) : ℝ) : ℂ)
      | 3 => 0 := fun k ↦ by
    fin_cases k
    · exact hH.1
    · exact hH.2.1
    · exact hH.2.2.1
    · exact hH.2.2.2
  have hZ_val : ∀ k : Fin 4, gammaZTrace pauliBasis1 (transmonQubitGammaMat γRate)
      transmonQubitA k =
      match k with
      | 0 => (Real.sqrt 2 : ℂ) * (γRate : ℂ)
      | 1 => 0
      | 2 => 0
      | 3 => -((Real.sqrt 2 : ℂ) * (γRate : ℂ)) := fun k ↦ by
    fin_cases k
    · exact hZ.1
    · exact hZ.2.1
    · exact hZ.2.2.1
    · exact hZ.2.2.2
  have hG : ∀ k l : Fin 4,
      gammaBasis pauliBasis1 (transmonQubitGammaMat γRate) transmonQubitA k l =
        match k, l with
        | 1, 1 => ((γRate / 2 : ℝ) : ℂ)
        | 1, 2 => ((γRate / 2 : ℝ) : ℂ) * Complex.I
        | 2, 1 => -(((γRate / 2 : ℝ) : ℂ) * Complex.I)
        | 2, 2 => ((γRate / 2 : ℝ) : ℂ)
        | _, _ => 0 := by
    intro k l
    rw [transmonQubitGammaBasis_eq]
    fin_cases k <;> fin_cases l <;> simp
  have hcard2 : (Real.sqrt (Fintype.card (Fin 2)) : ℂ) = (Real.sqrt 2 : ℂ) := by
    simp
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  ext k l
  rw [lambdaMatrix_apply, hG, hH_val, hH_val, hZ_val, hZ_val, hcard2]
  fin_cases k <;> fin_cases l
  all_goals simp
  · ring_nf; rw [hsq2]; ring
  · field_simp [hsqrt_ne]
  · field_simp [hsqrt_ne]
  · ring_nf; rw [hsq2]; ring
  · field_simp [hsqrt_ne]
  · ring
  · field_simp [hsqrt_ne]
  · ring
  · ring_nf; rw [hsq2]; ring

/-- Equivalence between the direct Pauli-basis Liouvillian superoperator matrix and its algebraic
`∑ k l, Λ_{k,l} X_{k,l}` expansion for the one-qubit transmon (Paper L1713). -/
theorem transmonQubitL_algebraic_eq_direct (Ω Δ t γRate : ℝ) :
    pauliBasis1.superopMatrix
        (liouvillian 1 (transmonQubitH Ω Δ t) (transmonQubitGammaMat γRate) transmonQubitA) =
      ∑ k, ∑ l,
        lambdaMatrix pauliBasis1 0 1 (transmonQubitH Ω Δ t) (transmonQubitGammaMat γRate)
          transmonQubitA k l • XMat pauliBasis1 k l :=
  superopMatrix_liouvillian_eq_lambdaMatrix pauliBasis1 (i0 := 0) pauliBasis1_zero 1
    (transmonQubitH Ω Δ t) (transmonQubitGammaMat γRate) transmonQubitA

private lemma transmonQubitA_zero_eq : transmonQubitA 0 = !![(0 : ℂ), 1; 0, 0] := by
  ext r s
  fin_cases r <;> fin_cases s <;> simp [matrixUnit_apply]

private lemma transmonQubitA_zero_adj :
    (transmonQubitA 0)ᴴ = !![(0 : ℂ), 0; 1, 0] := by
  rw [transmonQubitA_zero_eq]
  ext r s
  fin_cases r <;> fin_cases s <;> simp

private lemma transmonQubitA_zero_adj_mul :
    (transmonQubitA 0)ᴴ * transmonQubitA 0 = !![(0 : ℂ), 0; 0, 1] := by
  rw [transmonQubitA_zero_adj, transmonQubitA_zero_eq]
  ext r s
  fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply]

private lemma transmonQubitL_matrix (Ω Δ t γRate : ℝ) (a b c d : ℂ) :
    let eP : ℂ := (Real.cos (Δ * t) : ℂ) + (Real.sin (Δ * t) : ℂ) * Complex.I
    let eM : ℂ := (Real.cos (Δ * t) : ℂ) - (Real.sin (Δ * t) : ℂ) * Complex.I
    liouvillian 1 (transmonQubitH Ω Δ t) (transmonQubitGammaMat γRate) transmonQubitA
        !![a, b; c, d] =
      !![(γRate : ℂ) * d - Complex.I * ((Ω / 2 : ℝ) : ℂ) * (eP * c - eM * b),
         -(γRate / 2 : ℂ) * b - Complex.I * ((Ω / 2 : ℝ) : ℂ) * eP * (d - a);
         -(γRate / 2 : ℂ) * c - Complex.I * ((Ω / 2 : ℝ) : ℂ) * eM * (a - d),
         -(γRate : ℂ) * d - Complex.I * ((Ω / 2 : ℝ) : ℂ) * (eM * b - eP * c)] := by
  rw [liouvillian_apply, liouvilleH_apply, liouvilleL_apply, transmonQubitH_def,
    transmonQubitGammaMat_def, ← Complex.ofReal_mul (Δ : ℝ) t, cexp_I_mul_real,
    cexp_neg_I_mul_real]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Matrix.of_apply, Matrix.cons_val_fin_one, Complex.ofReal_one, div_one]
  rw [transmonQubitA_zero_adj_mul, transmonQubitA_zero_adj, transmonQubitA_zero_eq]
  ext r s
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, smul_eq_mul]
  fin_cases r <;> fin_cases s <;> simp <;> ring

private lemma transmonQubitL_action_zero (Ω Δ t γRate : ℝ) :
    liouvillian 1 (transmonQubitH Ω Δ t) (transmonQubitGammaMat γRate) transmonQubitA
        (pauliBasis1 0) =
      (γRate : ℂ) • pauliBasis1 3 := by
  rw [pauliBasis1_eq_explicit.1, pauliBasis1_eq_explicit.2.2.2, map_smul,
    smul_comm (γRate : ℂ) ((Real.sqrt 2)⁻¹ : ℂ), transmonQubitL_matrix]
  congr 1
  ext r s
  fin_cases r <;> fin_cases s <;> simp

private lemma transmonQubitL_action_one (Ω Δ t γRate : ℝ) :
    liouvillian 1 (transmonQubitH Ω Δ t) (transmonQubitGammaMat γRate) transmonQubitA
        (pauliBasis1 1) =
      (-(γRate / 2 : ℂ)) • pauliBasis1 1 +
        ((Ω * Real.sin (Δ * t) : ℝ) : ℂ) • pauliBasis1 3 := by
  rw [pauliBasis1_eq_explicit.2.1, pauliBasis1_eq_explicit.2.2.2, map_smul,
    smul_comm (-(γRate / 2 : ℂ)) ((Real.sqrt 2)⁻¹ : ℂ),
    smul_comm ((Ω * Real.sin (Δ * t) : ℝ) : ℂ) ((Real.sqrt 2)⁻¹ : ℂ), ← smul_add,
    transmonQubitL_matrix]
  congr 1
  ext r s
  fin_cases r <;> fin_cases s <;> apply Complex.ext <;> simp <;> ring

private lemma transmonQubitL_action_two (Ω Δ t γRate : ℝ) :
    liouvillian 1 (transmonQubitH Ω Δ t) (transmonQubitGammaMat γRate) transmonQubitA
        (pauliBasis1 2) =
      (-(γRate / 2 : ℂ)) • pauliBasis1 2 +
        ((Ω * Real.cos (Δ * t) : ℝ) : ℂ) • pauliBasis1 3 := by
  rw [pauliBasis1_eq_explicit.2.2.1, pauliBasis1_eq_explicit.2.2.2, map_smul,
    smul_comm (-(γRate / 2 : ℂ)) ((Real.sqrt 2)⁻¹ : ℂ),
    smul_comm ((Ω * Real.cos (Δ * t) : ℝ) : ℂ) ((Real.sqrt 2)⁻¹ : ℂ), ← smul_add,
    transmonQubitL_matrix]
  congr 1
  ext r s
  fin_cases r <;> fin_cases s <;> apply Complex.ext <;> simp <;> ring

private lemma transmonQubitL_action_three (Ω Δ t γRate : ℝ) :
    liouvillian 1 (transmonQubitH Ω Δ t) (transmonQubitGammaMat γRate) transmonQubitA
        (pauliBasis1 3) =
      (-((Ω * Real.sin (Δ * t) : ℝ) : ℂ)) • pauliBasis1 1 +
        (-((Ω * Real.cos (Δ * t) : ℝ) : ℂ)) • pauliBasis1 2 +
        (-(γRate : ℂ)) • pauliBasis1 3 := by
  rw [pauliBasis1_eq_explicit.2.2.2, pauliBasis1_eq_explicit.2.1, pauliBasis1_eq_explicit.2.2.1,
    map_smul, smul_comm (-((Ω * Real.sin (Δ * t) : ℝ) : ℂ)) ((Real.sqrt 2)⁻¹ : ℂ),
    smul_comm (-((Ω * Real.cos (Δ * t) : ℝ) : ℂ)) ((Real.sqrt 2)⁻¹ : ℂ),
    smul_comm (-(γRate : ℂ)) ((Real.sqrt 2)⁻¹ : ℂ), ← smul_add, ← smul_add,
    transmonQubitL_matrix]
  congr 1
  ext r s
  fin_cases r <;> fin_cases s <;> apply Complex.ext <;> simp <;> ring

/-- Explicit repaired `4 × 4` Liouville superoperator matrix `L` for the one-qubit transmon
(correcting the signs of the four `Ω`-dependent entries printed in Paper Eq. L1700). -/
theorem transmonQubitL_eq_explicit (Ω Δ t γRate : ℝ) :
    pauliBasis1.superopMatrix
        (liouvillian 1 (transmonQubitH Ω Δ t) (transmonQubitGammaMat γRate) transmonQubitA) =
      !![0, 0, 0, 0;
         0, -(γRate / 2 : ℂ), 0, -(Ω * Real.sin (Δ * t) : ℂ);
         0, 0, -(γRate / 2 : ℂ), -(Ω * Real.cos (Δ * t) : ℂ);
         (γRate : ℂ), (Ω * Real.sin (Δ * t) : ℂ), (Ω * Real.cos (Δ * t) : ℂ), -(γRate : ℂ)] := by
  ext i j
  rw [pauliBasis1.superopMatrix_apply]
  fin_cases j <;> dsimp
  · rw [transmonQubitL_action_zero]
    simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, pauliBasis1.trace_mul]
    fin_cases i <;> simp
  · rw [transmonQubitL_action_one]
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      pauliBasis1.trace_mul]
    fin_cases i <;> simp
  · rw [transmonQubitL_action_two]
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      pauliBasis1.trace_mul]
    fin_cases i <;> simp
  · rw [transmonQubitL_action_three]
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      pauliBasis1.trace_mul]
    fin_cases i <;> simp

/-- Every entry of the one-qubit transmon Liouville superoperator matrix is purely real
(Paper L1707). -/
theorem transmonQubitL_im_eq_zero (Ω Δ t γRate : ℝ) (i j : Fin 4) :
    (pauliBasis1.superopMatrix
      (liouvillian 1 (transmonQubitH Ω Δ t) (transmonQubitGammaMat γRate) transmonQubitA)
      i j).im = 0 :=
  pauliBasis1.superopMatrix_liouvillian_im_eq_zero 1
    (transmonQubitH_isHermitian Ω Δ t) (transmonQubitGammaMat_isHermitian γRate) transmonQubitA
    i j

end OneQubitTransmon

section Section8Errata

/-- Counterexample refuting the `Ω / 2` coefficient printed in Paper Eq. L1654 for the one-qubit
transmon Hamiltonian coordinate vector: for `Ω = 1, Δ = 0, t = 0`, the true first coordinate is
`1 / √2 ≠ 1 / 2`. -/
theorem erratum_transmon_H_vec_paper_counterexample :
    pauliBasis1.coord (transmonQubitH 1 0 0) 1 = ((1 / Real.sqrt 2 : ℝ) : ℂ) ∧
      pauliBasis1.coord (transmonQubitH 1 0 0) 1 ≠ (1 / 2 : ℂ) := by
  have hcoord := (transmonQubitH_coord 1 0 0).2.1
  simp only [mul_zero, Real.cos_zero, mul_one] at hcoord
  refine ⟨hcoord, fun hhalf ↦ ?_⟩
  have h12 : ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    simpa using hcoord.symm.trans hhalf
  have hreal : (1 / Real.sqrt 2 : ℝ) = 1 / 2 := Complex.ofReal_injective h12
  have hsqrt : Real.sqrt 2 = 2 := by
    have hpos : (0 : ℝ) < Real.sqrt 2 := by positivity
    field_simp at hreal
    linarith
  have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hsqrt
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- Counterexample refuting the `Λ` matrix printed in Paper Eq. L1685: for `Ω = 1, Δ = 0, t = 0,
γ = 0`, the true `(0, 1)` entry is `-i ≠ i`. -/
theorem erratum_transmon_lambda_paper_counterexample :
    lambdaMatrix pauliBasis1 0 1 (transmonQubitH 1 0 0) (transmonQubitGammaMat 0)
        transmonQubitA ≠
      !![0, Complex.I, 0, 0; -Complex.I, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] ∧
      lambdaMatrix pauliBasis1 0 1 (transmonQubitH 1 0 0) (transmonQubitGammaMat 0)
        transmonQubitA 0 1 = -Complex.I := by
  have hlam := transmonQubitLambda_eq 1 0 0 0
  have h01 : lambdaMatrix pauliBasis1 0 1 (transmonQubitH 1 0 0) (transmonQubitGammaMat 0)
      transmonQubitA 0 1 = -Complex.I := by
    rw [hlam]
    simp
  refine ⟨fun hprint ↦ ?_, h01⟩
  have heq := congrFun₂ hprint 0 1
  rw [h01] at heq
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.isValue] at heq
  have him := congrArg Complex.im heq
  norm_num at him

/-- Counterexample refuting the `L` matrix printed in Paper Eq. L1700: for `Ω = 1, Δ = 0, t = 0,
γ = 0`, the true `(2, 3)` entry (1-indexed `(3, 4)`) is `-1 ≠ 1`. -/
theorem erratum_transmon_L_paper_counterexample :
    pauliBasis1.superopMatrix
        (liouvillian 1 (transmonQubitH 1 0 0) (transmonQubitGammaMat 0) transmonQubitA) ≠
      !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0] ∧
      pauliBasis1.superopMatrix
        (liouvillian 1 (transmonQubitH 1 0 0) (transmonQubitGammaMat 0) transmonQubitA) 2 3 =
        -1 := by
  have hL := transmonQubitL_eq_explicit 1 0 0 0
  have h23 : pauliBasis1.superopMatrix
      (liouvillian 1 (transmonQubitH 1 0 0) (transmonQubitGammaMat 0) transmonQubitA) 2 3 = -1 := by
    rw [hL]
    simp
  refine ⟨fun hprint ↦ ?_, h23⟩
  have heq := congrFun₂ hprint 2 3
  rw [h23] at heq
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_fin_one, Fin.isValue] at heq
  norm_num at heq

/-- Counterexample showing that the literal rotating-frame density convention
`ρ(t) = U_0 ρ_S(t) U_0†` printed in Paper L1544 induces the transformed Hamiltonian
`U_0 H U_0† - ℏ G` rather than `H_R`, already differing from `transmonRotH 2 ℏ Ω (ω - ω₀) t`
for `N = 2` levels (`ℏ = 1, ω₀ = 1, α = 0, Ω = 0, ω = 0, t = 0`). -/
theorem erratum_transmon_rot_frame_sign_counterexample :
    (transmonRotUnitary 2 1 0 0) * transmonFullH 2 1 1 0 0 0 0 *
        (transmonRotUnitary 2 1 0 0)ᴴ -
      (1 : ℂ) • Matrix.diagonal (fun k : Fin 2 ↦
        ((-(1 + 0 / 2) * k.val + (0 / 2) * (k.val : ℝ) ^ 2 : ℝ) : ℂ)) ≠
      transmonRotH 2 1 0 (0 - 1) 0 := by
  intro h
  have h11 := congrFun₂ h 1 1
  simp [transmonRotUnitary_eq_diagonal, transmonFullH_def, transmonRotH_def,
    transmonLowering_two, Matrix.mul_apply] at h11

/-- Counterexample showing that for `N ≥ 3` levels (`N = 3`), the rotating-frame generator
`U_0 = exp(i t [-(ω_0 + α/2) a†a + (α/2)(a†a)^2])` printed in Paper L1522 fails to cancel the
anharmonic diagonal term `(α/2) a†²a²` under `U_0† H U_0 + ℏ G`: for `ℏ = 1, ω₀ = 1, α = 1,
Ω = 1, ω = 1, t = 0`, the `(2, 2)` diagonal entry is `2 ≠ 0` for every detuning `Δ`. -/
theorem erratum_transmon_rot_anharmonicity_counterexample (Δ : ℝ) :
    (transmonRotUnitary 3 1 1 0)ᴴ * transmonFullH 3 1 1 1 1 1 0 *
        transmonRotUnitary 3 1 1 0 +
      (1 : ℂ) • Matrix.diagonal (fun k : Fin 3 ↦
        ((-(1 + 1 / 2) * k.val + (1 / 2) * (k.val : ℝ) ^ 2 : ℝ) : ℂ)) ≠
      transmonRotH 3 1 1 Δ 0 := by
  intro h
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have h22 : (2 : ℂ) + 1 + ((-2⁻¹ + -1) * 2 + 2) = 0 := by
    simpa [transmonRotUnitary_eq_diagonal, transmonFullH_def, transmonRotH_def,
      transmonLowering_apply, Matrix.mul_apply, Fin.sum_univ_three, pow_two, hsq] using
      congrFun₂ h 2 2
  norm_num at h22

end Section8Errata

end Papers.arxiv_2606_26477
