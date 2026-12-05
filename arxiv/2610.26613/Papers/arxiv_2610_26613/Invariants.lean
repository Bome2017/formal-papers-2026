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

public import Mathlib.Algebra.Quaternion
public import Mathlib.Algebra.QuaternionBasis
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Quaternionic Basis, Frame Invariants, and One-Step Polynomials

Shared quaternionic units, real basis of $\mathbb{H}[\mathbb{R}]$, frame invariants
$(x, y, N, N_3, t)$, associated quaternions $(\hat{q}, \check{q})$, and the one-step polynomials
$p_{\mathbf{1}}$, $\widetilde{p}_{\mathbf{1}}$, and $E_8$ used across the fixed-, three-, and
four-sector analyses of the two-step octonionic structure operator pencil, proved under standard
Lean axioms.

## Main declarations

* `qi`, `qj`, `qk`, `qBasis`, `qImagBasis`, `qRealBasis`: standard quaternion units and bases.
* `qHatQuat`, `qCheckQuat`, `invX`, `invY`, `invN`, `invN3`, `invT`, `pVec`, `mVec`: reduced-point
  quaternions and $O(2)$-invariants.
* `p1Poly`, `p1Tilde`, `p1Poly_eq_p1Tilde`, `E8Poly`, `E8Poly_pos`: one-step singlet quartic and
  the positive octic factor $E_8$.

## Source correspondence

* `sections/02-one-step-spectrum.tex`:
  - `eq:p1`: `p1Poly`.
* `sections/03-two-step-pencil.tex`:
  - `eq:invariants`, `eq:normal-reversed`: `invX`, `invY`, `invN`, `qHatQuat`, `qCheckQuat`.
* `sections/04-determinant-and-locus.tex`:
  - `rem:one-step-specialization`: `p1Tilde`, `E8Poly`, `E8Poly_pos`.
* `sections/B-block-1-16.tex`:
  - `invN3`, `invT`, `pVec`, `mVec`, `sum_qImagBasis_mul_mul`.

## Formalization Notes

None.
-/

public section

open scoped Quaternion Matrix

namespace Papers.arxiv_2610_26613

/-! ### Standard quaternion frame and real invariants -/

section FrameAndInvariants

/-- Imaginary quaternion unit $\mathbf{i} \in \mathbb{H}[\mathbb{R}]$. -/
def qi : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
/-- Imaginary quaternion unit $\mathbf{j} \in \mathbb{H}[\mathbb{R}]$. -/
def qj : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
/-- Imaginary quaternion unit $\mathbf{k} \in \mathbb{H}[\mathbb{R}]$. -/
def qk : ℍ[ℝ] := ⟨0, 0, 0, 1⟩

/-- Defining formula for `qi`. -/
theorem qi_def : qi = (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) := (rfl)
/-- Defining formula for `qj`. -/
theorem qj_def : qj = (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) := (rfl)
/-- Defining formula for `qk`. -/
theorem qk_def : qk = (⟨0, 0, 0, 1⟩ : ℍ[ℝ]) := (rfl)

@[simp, grind =] theorem star_qi : star qi = -qi := by ext <;> simp [qi]
@[simp, grind =] theorem star_qj : star qj = -qj := by ext <;> simp [qj]
@[simp, grind =] theorem star_qk : star qk = -qk := by ext <;> simp [qk]
@[simp, grind =] theorem qi_mul_qi : qi * qi = -1 := by ext <;> simp [qi]
@[simp, grind =] theorem qj_mul_qj : qj * qj = -1 := by ext <;> simp [qj]
@[simp, grind =] theorem qk_mul_qk : qk * qk = -1 := by ext <;> simp [qk]

/-- Standard real basis tuple $(1, \mathbf{i}, \mathbf{j}, \mathbf{k})$ of
$\mathbb{H}[\mathbb{R}]$. -/
def qBasis : Fin 4 → ℍ[ℝ] := ![1, qi, qj, qk]
/-- Defining formula for `qBasis`. -/
theorem qBasis_def : qBasis = ![1, qi, qj, qk] := (rfl)

@[simp, grind =] theorem qBasis_zero : qBasis 0 = 1 := (rfl)
@[simp, grind =] theorem qBasis_one : qBasis 1 = qi := (rfl)
@[simp, grind =] theorem qBasis_two : qBasis 2 = qj := (rfl)
@[simp, grind =] theorem qBasis_three : qBasis 3 = qk := (rfl)

/-- Imaginary unit frame $(\mathbf{i}, \mathbf{j}, \mathbf{k})$ of $\mathbb{H}[\mathbb{R}]$. -/
def qImagBasis : Fin 3 → ℍ[ℝ] := ![qi, qj, qk]
/-- Defining formula for `qImagBasis`. -/
theorem qImagBasis_def : qImagBasis = ![qi, qj, qk] := (rfl)

@[simp, grind =] theorem star_qImagBasis (i : Fin 3) : star (qImagBasis i) = -qImagBasis i := by
  fin_cases i <;> simp [qImagBasis]

@[simp, grind =] theorem qImagBasis_mul_self (i : Fin 3) :
    qImagBasis i * qImagBasis i = -1 := by
  fin_cases i <;> simp [qImagBasis]

@[grind =] theorem star_qImagBasis_mul_self (i : Fin 3) :
    star (qImagBasis i) * qImagBasis i = 1 := by
  simp

/-- Standard $\mathbb{R}$-basis $(1, \mathbf{i}, \mathbf{j}, \mathbf{k})$ of
$\mathbb{H}[\mathbb{R}]$. -/
noncomputable def qRealBasis : Module.Basis (Fin 4) ℝ ℍ[ℝ] :=
  QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1)
/-- Defining formula for `qRealBasis`. -/
theorem qRealBasis_def : qRealBasis = QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1) := (rfl)

@[simp, grind =] theorem qRealBasis_apply (i : Fin 4) : qRealBasis i = qBasis i := by
  fin_cases i <;> ext <;> simp [qRealBasis, QuaternionAlgebra.basisOneIJK, qBasis, qi, qj, qk]

/-- Forward quaternion $\hat{q}(\mathbf{a}) = a_0 + a_1\mathbf{i} + a_2\mathbf{j} + a_3\mathbf{k}$.
-/
def qHatQuat (a : Fin 4 → ℝ) : ℍ[ℝ] := ⟨a 0, a 1, a 2, a 3⟩
/-- Defining formula for `qHatQuat`. -/
theorem qHatQuat_def (a : Fin 4 → ℝ) : qHatQuat a = ⟨a 0, a 1, a 2, a 3⟩ := (rfl)

/-- Reversed quaternion
$\check{q}(\mathbf{a}) = a_0 + a_1\mathbf{i} + a_2\mathbf{j} - a_3\mathbf{k}$. -/
def qCheckQuat (a : Fin 4 → ℝ) : ℍ[ℝ] := ⟨a 0, a 1, a 2, -a 3⟩
/-- Defining formula for `qCheckQuat`. -/
theorem qCheckQuat_def (a : Fin 4 → ℝ) : qCheckQuat a = ⟨a 0, a 1, a 2, -a 3⟩ := (rfl)

/-- Transverse invariant $x(\mathbf{a}) = a_1^2 + a_2^2$. -/
def invX (a : Fin 4 → ℝ) : ℝ := a 1 ^ 2 + a 2 ^ 2
/-- Defining formula for `invX`. -/
theorem invX_def (a : Fin 4 → ℝ) : invX a = a 1 ^ 2 + a 2 ^ 2 := (rfl)

/-- Axial invariant $y(\mathbf{a}) = a_3^2$. -/
def invY (a : Fin 4 → ℝ) : ℝ := a 3 ^ 2
/-- Defining formula for `invY`. -/
theorem invY_def (a : Fin 4 → ℝ) : invY a = a 3 ^ 2 := (rfl)

/-- Norm-squared invariant $N(\mathbf{a}) = a_0^2 + x(\mathbf{a}) + y(\mathbf{a})$. -/
def invN (a : Fin 4 → ℝ) : ℝ := a 0 ^ 2 + invX a + invY a
/-- Defining formula for `invN`. -/
theorem invN_def (a : Fin 4 → ℝ) : invN a = a 0 ^ 2 + invX a + invY a := (rfl)

/-- Shifted norm-squared invariant $N_3(\mathbf{a}) = |\hat{q}(\mathbf{a}) + 3|^2$. -/
def invN3 (a : Fin 4 → ℝ) : ℝ := invN a + 6 * a 0 + 9
/-- Defining formula for `invN3`. -/
theorem invN3_def (a : Fin 4 → ℝ) : invN3 a = invN a + 6 * a 0 + 9 := (rfl)

/-- Difference invariant $t(\mathbf{a}) = x(\mathbf{a}) - y(\mathbf{a})$. -/
def invT (a : Fin 4 → ℝ) : ℝ := invX a - invY a
/-- Defining formula for `invT`. -/
theorem invT_def (a : Fin 4 → ℝ) : invT a = invX a - invY a := (rfl)

/-- Imaginary vector $\mathbf{p}(\mathbf{a}) = (a_1, a_2, a_3)$ of $\hat{q}(\mathbf{a})$. -/
def pVec (a : Fin 4 → ℝ) : Fin 3 → ℝ := ![a 1, a 2, a 3]
/-- Defining formula for `pVec`. -/
theorem pVec_def (a : Fin 4 → ℝ) : pVec a = ![a 1, a 2, a 3] := (rfl)

/-- Imaginary vector $\mathbf{m}(\mathbf{a}) = (a_1, a_2, -a_3)$ of $\check{q}(\mathbf{a})$. -/
def mVec (a : Fin 4 → ℝ) : Fin 3 → ℝ := ![a 1, a 2, -a 3]
/-- Defining formula for `mVec`. -/
theorem mVec_def (a : Fin 4 → ℝ) : mVec a = ![a 1, a 2, -a 3] := (rfl)

/-- Squared norm of `qHatQuat a` equals `invN a`. -/
theorem normSq_qHatQuat (a : Fin 4 → ℝ) : Quaternion.normSq (qHatQuat a) = invN a := by
  simp only [Quaternion.normSq_def', qHatQuat, invN, invX, invY]; ring

/-- Squared norm of `qCheckQuat a` equals `invN a`. -/
theorem normSq_qCheckQuat (a : Fin 4 → ℝ) : Quaternion.normSq (qCheckQuat a) = invN a := by
  simp only [Quaternion.normSq_def', qCheckQuat, invN, invX, invY]; ring

/-- Squared norm of `qHatQuat a + 3` equals `invN3 a`. -/
theorem normSq_qHatQuat_add_three (a : Fin 4 → ℝ) :
    Quaternion.normSq (qHatQuat a + 3) = invN3 a := by
  have h3 : (3 : ℍ[ℝ]) = ⟨3, 0, 0, 0⟩ := by
    rw [show (3 : ℍ[ℝ]) = ((3 : ℝ) : ℍ[ℝ]) by norm_cast]; ext <;> simp
  rw [h3, Quaternion.normSq_def']; simp [qHatQuat, invN3, invN, invX, invY]; ring

/-- Nonvanishing of `qHatQuat a` when `invN a ≠ 0`. -/
theorem qHatQuat_ne_zero_of_invN_ne_zero {a : Fin 4 → ℝ} (hN : invN a ≠ 0) : qHatQuat a ≠ 0 :=
  fun h0 ↦ hN (by rw [← normSq_qHatQuat, h0, map_zero])

/-- Nonvanishing of `qHatQuat a + 3` when `invN3 a ≠ 0`. -/
theorem qHatQuat_add_three_ne_zero_of_invN3_ne_zero {a : Fin 4 → ℝ} (hN3 : invN3 a ≠ 0) :
    qHatQuat a + 3 ≠ 0 :=
  fun h0 ↦ hN3 (by rw [← normSq_qHatQuat_add_three, h0, map_zero])

/-- Squared norm `pVec a ⬝ᵥ pVec a = invX a + invY a`. -/
theorem pVec_dot_pVec (a : Fin 4 → ℝ) : pVec a ⬝ᵥ pVec a = invX a + invY a := by
  simp [dotProduct, Fin.sum_univ_three, pVec, invX, invY]; ring

/-- Squared norm `mVec a ⬝ᵥ mVec a = invX a + invY a`. -/
theorem mVec_dot_mVec (a : Fin 4 → ℝ) : mVec a ⬝ᵥ mVec a = invX a + invY a := by
  simp [dotProduct, Fin.sum_univ_three, mVec, invX, invY]; ring

/-- Inner product `pVec a ⬝ᵥ mVec a = invT a`. -/
theorem pVec_dot_mVec (a : Fin 4 → ℝ) : pVec a ⬝ᵥ mVec a = invT a := by
  simp [dotProduct, Fin.sum_univ_three, pVec, mVec, invT, invX, invY]; ring

/-- Quaternion imaginary-unit sum: $\sum_{j=1}^3 \hat\rho_j q \hat\rho_j = -q - 2\bar q$. -/
theorem sum_qImagBasis_mul_mul (q : ℍ[ℝ]) :
    ∑ j : Fin 3, qImagBasis j * q * qImagBasis j = -q - (2 : ℝ) • star q := by
  ext <;> simp [Fin.sum_univ_three, qImagBasis, qi, qj, qk] <;> ring

/-- Conjugation of `qHatQuat a` by $\mathbf{k}$. -/
theorem qk_mul_qHatQuat_mul_star_qk (a : Fin 4 → ℝ) :
    qk * qHatQuat a * star qk = ⟨a 0, -a 1, -a 2, a 3⟩ := by ext <;> simp [qk, qHatQuat]

/-- Inverse of $\mathbf{k} \hat{q}(\mathbf{a}) \bar{\mathbf{k}}$. -/
theorem inv_qk_mul_qHatQuat_mul_star_qk (a : Fin 4 → ℝ) :
    (qk * qHatQuat a * star qk)⁻¹ = (invN a)⁻¹ • qCheckQuat a := by
  rw [Quaternion.inv_def, qk_mul_qHatQuat_mul_star_qk]
  have hnorm : Quaternion.normSq (⟨a 0, -a 1, -a 2, a 3⟩ : ℍ[ℝ]) = invN a := by
    simp only [Quaternion.normSq_def', invN, invX, invY]; ring
  rw [hnorm]; congr 1; ext <;> simp [qCheckQuat]

/-- Inverse of $3 + \mathbf{k} \hat{q}(\mathbf{a}) \bar{\mathbf{k}}$. -/
theorem inv_three_add_qk_mul_qHatQuat_mul_star_qk (a : Fin 4 → ℝ) :
    (3 + qk * qHatQuat a * star qk)⁻¹ = (invN3 a)⁻¹ • (qCheckQuat a + 3) := by
  have h3 : (3 : ℍ[ℝ]) = ⟨3, 0, 0, 0⟩ := by
    rw [show (3 : ℍ[ℝ]) = ((3 : ℝ) : ℍ[ℝ]) by norm_cast]; ext <;> simp
  rw [Quaternion.inv_def, qk_mul_qHatQuat_mul_star_qk, h3]
  have hnorm : Quaternion.normSq ((⟨3, 0, 0, 0⟩ : ℍ[ℝ]) + ⟨a 0, -a 1, -a 2, a 3⟩) = invN3 a := by
    simp [Quaternion.normSq_def', invN3, invN, invX, invY]; ring
  rw [hnorm]; congr 1; ext <;> simp [qCheckQuat]; ring

end FrameAndInvariants

/-! ### One-step singlet quartic and the positive octic factor $E_8$ -/

section OneStepPolynomials

/-- One-step singlet quartic
$p_{\mathbf{1}}(\mu, Q) = \mu^4 + 6\mu^3 + (2 Q^2 - 15)\mu^2 + (6 Q^2 - 56)\mu + Q^4 + Q^2$. -/
def p1Poly (μ Q : ℝ) : ℝ :=
  μ ^ 4 + 6 * μ ^ 3 + (2 * Q ^ 2 - 15) * μ ^ 2 + (6 * Q ^ 2 - 56) * μ + Q ^ 4 + Q ^ 2

/-- Defining formula for `p1Poly`. -/
theorem p1Poly_def (μ Q : ℝ) :
    p1Poly μ Q =
      μ ^ 4 + 6 * μ ^ 3 + (2 * Q ^ 2 - 15) * μ ^ 2 + (6 * Q ^ 2 - 56) * μ + Q ^ 4 + Q ^ 2 := (rfl)

/-- Invariant pullback $\widetilde{p}_{\mathbf{1}}(a_0, x) = p_{\mathbf{1}}(a_0, \sqrt{x})$. -/
def p1Tilde (a₀ x : ℝ) : ℝ :=
  a₀ ^ 4 + 6 * a₀ ^ 3 + (2 * x - 15) * a₀ ^ 2 + (6 * x - 56) * a₀ + x ^ 2 + x

/-- Defining formula for `p1Tilde`. -/
theorem p1Tilde_def (a₀ x : ℝ) :
    p1Tilde a₀ x =
      a₀ ^ 4 + 6 * a₀ ^ 3 + (2 * x - 15) * a₀ ^ 2 + (6 * x - 56) * a₀ + x ^ 2 + x := (rfl)

/-- Pullback relation `p1Poly μ Q = p1Tilde μ (Q ^ 2)`. -/
theorem p1Poly_eq_p1Tilde (μ Q : ℝ) : p1Poly μ Q = p1Tilde μ (Q ^ 2) := by
  simp only [p1Poly, p1Tilde]; ring

/-- Degree-$8$ norm-squared factor $E_8(a_0, x) = |p_{\mathbf{6}}(a_0, \sqrt{x})|^2$ occurring in
the one-step specializations of both $Q_{14}$ and $Q_{12}$. -/
def E8Poly (a₀ x : ℝ) : ℝ :=
  let N₀ := a₀ ^ 2 + x
  (N₀ ^ 2 + (3 * a₀ + 4) * N₀ - 16 * a₀ * (a₀ + 2)) ^ 2 + x * (3 * N₀ + 16 * a₀ + 16) ^ 2

/-- Defining formula for `E8Poly`. -/
theorem E8Poly_def (a₀ x : ℝ) :
    E8Poly a₀ x =
      ((a₀ ^ 2 + x) ^ 2 + (3 * a₀ + 4) * (a₀ ^ 2 + x) - 16 * a₀ * (a₀ + 2)) ^ 2 +
        x * (3 * (a₀ ^ 2 + x) + 16 * a₀ + 16) ^ 2 := (rfl)

/-- Strict positivity of the octic factor $E_8(a_0, x)$ for all real $a_0$ and $x > 0$. -/
theorem E8Poly_pos {a₀ x : ℝ} (hx : 0 < x) : 0 < E8Poly a₀ x := by
  rw [E8Poly_def]
  let N₀ : ℝ := a₀ ^ 2 + x
  let A : ℝ := N₀ ^ 2 + (3 * a₀ + 4) * N₀ - 16 * a₀ * (a₀ + 2)
  let B : ℝ := 3 * N₀ + 16 * a₀ + 16
  change 0 < A ^ 2 + x * B ^ 2
  refine lt_of_le_of_ne (by positivity) fun h0 ↦ ?_
  have hA : A = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg B])
  have hB : B = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp (by nlinarith [sq_nonneg A])).resolve_left hx.ne')
  have hB_eq : B = 3 * x + (3 * a₀ + 4) * (a₀ + 4) := by simp only [B, N₀]; ring
  have hA_eq : 9 * A = B * (3 * N₀ - 7 * a₀ - 4) - 16 * (2 * a₀ - 1) * (a₀ + 4) := by
    simp only [A, B, N₀]; ring
  rw [hA, hB] at hA_eq
  have hfac : (2 * a₀ - 1) * (a₀ + 4) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with ha | ha <;> linarith

end OneStepPolynomials

end Papers.arxiv_2610_26613
