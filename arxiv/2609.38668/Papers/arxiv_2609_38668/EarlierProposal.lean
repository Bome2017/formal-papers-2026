module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Rondelli, "Z-Sigil: A Public-Key
   Cryptosystem with Chained Selection over a Fiber Bundle of Module-Lattice Keys",
   arXiv:2609.38668 (v1), https://arxiv.org/abs/2609.38668. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Earlier Geometric Proposal and Linear-Algebraic Exposure (`arXiv:2609.38668v1`)

This module formalizes Section 2 (`\label{sec:earlier}`) and the accompanying noiseless linear
recovery remark of Section 4.2 of Andrea Rondelli, *"Z-Sigil: A Public-Key Cryptosystem with
Chained Selection over a Fiber Bundle of Module-Lattice Keys"* (`arXiv:2609.38668v1`).

In the earlier tangent-bundle construction, block `i` is encrypted as
`c_i = (m_i * N_{i-1}) • e_i` (`earlierCipher`, `\eqref{eq:old}`), where `m_i` is the
plaintext scalar, `N_{i-1}` is a chaining coefficient, and `e_i` is a public ambient vector.
Because `c_i` is collinear with `e_i`, every nonzero coordinate ratio recovers `m_i * N_{i-1}`
from public data alone (`earlierCipher_coord_ratio`), independently of any change of basis or
coordinate functional (`earlierCipher_basis_invariant`). For the first block `N_{-1} = 1`,
any nonzero coordinate reveals `m_0` (`earlierCipher_first_block_ratio`), and over integer
coordinates the coordinate gcd scales by `|m_0|` (`earlierCipher_int_gcd`,
`earlierCipher_int_gcd_primitive`). More generally, scaling one argument of a bilinear
operation still produces a public scalar multiple (`public_scalar_exposure`,
`bilinear_scalar_exposure`), point-dependent factors cancel in diagonal realizations
(`diagonal_point_cancellation`, `diagonal_point_cancellation_units`), and dropping
additive key-generation noise permits matrix inversion recovery (`noiseless_key_recovery`,
`noiseless_key_recovery_of_isUnit_det`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2609.38668»`.

* `earlierCipher`, `earlierCipher_def`, `earlierCipher_apply`:
  the unmasked scalar-multiple ciphertext `c = (m * N_prev) • e` (`\eqref{eq:old}`) and its
  definitional and coordinate-evaluation lemmas.
* `earlierCipher_coord_ratio`, `earlierCipher_basis_invariant`:
  collinearity coordinate recovery and basis-invariance (`\label{prop:collinear}`).
* `earlierCipher_first_block_ratio`, `earlierCipher_int_gcd`,
  `earlierCipher_int_gcd_primitive`:
  first-block (`N_prev = 1`) field ratio and integer coordinate gcd scaling.
* `public_scalar_exposure`, `bilinear_scalar_exposure`:
  public scalar exposure under collinearity and bilinear maps (`\label{crit:scalar}`).
* `diagonal_point_cancellation`, `diagonal_point_cancellation_units`:
  cancellation of point-dependent factors in diagonal realizations (Section 2, line 277).
* `noiseless_key_recovery`, `noiseless_key_recovery_of_isUnit_det`:
  secret recovery `A⁻¹ *ᵥ b = s` when key-generation noise is omitted (Section 4.2, line 428).

## Source correspondence

* Section 2 (`\label{sec:earlier}`, `\eqref{eq:old}`): `earlierCipher`,
  `earlierCipher_def`, `earlierCipher_apply`.
* Section 2, Proposition 2.1 (`\label{prop:collinear}`): `earlierCipher_coord_ratio`,
  `earlierCipher_basis_invariant`, `earlierCipher_first_block_ratio`,
  `earlierCipher_int_gcd`, `earlierCipher_int_gcd_primitive`.
* Section 2, Criterion 2.2 (`\label{crit:scalar}`): `public_scalar_exposure`,
  `bilinear_scalar_exposure`.
* Section 2 (diagonal realization cancellation, line 277): `diagonal_point_cancellation`,
  `diagonal_point_cancellation_units`.
* Section 4.2 (noiseless linear key recovery, line 428): `noiseless_key_recovery`,
  `noiseless_key_recovery_of_isUnit_det`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_38668

open scoped Matrix

/-- Earlier tangent-bundle ciphertext `c = (m * N_prev) • e` (`\eqref{eq:old}` of
`arXiv:2609.38668v1`), where `m` is the plaintext scalar, `N_prev` is the chaining coefficient, and
`e` is the public ambient vector. -/
@[expose]
def earlierCipher {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    (m N_prev : R) (e : V) : V :=
  (m * N_prev) • e

/-- Definitional unfolding of `earlierCipher`. -/
theorem earlierCipher_def {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    (m N_prev : R) (e : V) :
    earlierCipher m N_prev e = (m * N_prev) • e := rfl

/-- Coordinate evaluation of `earlierCipher` on `ι → R`. -/
@[simp]
theorem earlierCipher_apply {R ι : Type*} [CommSemiring R]
    (m N_prev : R) (e : ι → R) (j : ι) :
    earlierCipher m N_prev e j = (m * N_prev) * e j := by
  rw [earlierCipher_def, Pi.smul_apply, smul_eq_mul]

/-- Collinearity coordinate ratio (`\label{prop:collinear}` of `arXiv:2609.38668v1`): over a field
`F`, every coordinate `j` with `e j ≠ 0` recovers `m * N_prev = earlierCipher m N_prev e j / e j`
from public data alone. -/
theorem earlierCipher_coord_ratio {F ι : Type*} [Field F]
    (m N_prev : F) (e : ι → F) {j : ι} (hj : e j ≠ 0) :
    m * N_prev = earlierCipher m N_prev e j / e j := by
  rw [earlierCipher_apply, mul_div_cancel_right₀ _ hj]

/-- Change-of-basis invariance of collinearity (`\label{prop:collinear}` proof in
`arXiv:2609.38668v1`): for any linear equivalence `φ : V ≃ₗ[F] W` and coordinate linear functional
`α : W →ₗ[F] F` with `α (φ e) ≠ 0`, `α (φ (earlierCipher m N_prev e)) / α (φ e) = m * N_prev`,
independent of `φ` and `α`. -/
theorem earlierCipher_basis_invariant {F V W : Type*} [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (φ : V ≃ₗ[F] W) (α : W →ₗ[F] F) (m N_prev : F) (e : V) (hα : α (φ e) ≠ 0) :
    α (φ (earlierCipher m N_prev e)) / α (φ e) = m * N_prev := by
  rw [earlierCipher_def, map_smul, map_smul, smul_eq_mul, mul_div_cancel_right₀ _ hα]

/-- First-block exposure (`N_prev = 1` in Section 2 of `arXiv:2609.38668v1`): any nonzero public
coordinate `e₀ j ≠ 0` reveals `m₀ = earlierCipher m₀ 1 e₀ j / e₀ j`. -/
theorem earlierCipher_first_block_ratio {F ι : Type*} [Field F]
    (m₀ : F) (e₀ : ι → F) {j : ι} (hj : e₀ j ≠ 0) :
    m₀ = earlierCipher m₀ 1 e₀ j / e₀ j := by
  simpa using earlierCipher_coord_ratio m₀ 1 e₀ hj

/-- Integer-coordinate gcd scaling on the first block (`N_prev = 1` in Section 2 of
`arXiv:2609.38668v1`): the gcd of `|(earlierCipher m₀ 1 e₀ j)|` equals
`m₀.natAbs * Finset.univ.gcd (fun j ↦ (e₀ j).natAbs)`. -/
theorem earlierCipher_int_gcd {d : ℕ} (m₀ : ℤ) (e₀ : Fin d → ℤ) :
    Finset.univ.gcd (fun j ↦ (earlierCipher m₀ 1 e₀ j).natAbs) =
      m₀.natAbs * Finset.univ.gcd (fun j ↦ (e₀ j).natAbs) := by
  simp [Int.natAbs_mul, Finset.gcd_mul_left]

/-- Primitive-vector integer gcd exposure: when `Finset.univ.gcd (fun j ↦ (e₀ j).natAbs) = 1`,
the gcd of `|(earlierCipher m₀ 1 e₀ j)|` equals `m₀.natAbs` directly. -/
theorem earlierCipher_int_gcd_primitive {d : ℕ} (m₀ : ℤ) (e₀ : Fin d → ℤ)
    (hprim : Finset.univ.gcd (fun j ↦ (e₀ j).natAbs) = 1) :
    Finset.univ.gcd (fun j ↦ (earlierCipher m₀ 1 e₀ j).natAbs) = m₀.natAbs := by
  rw [earlierCipher_int_gcd, hprim, mul_one]

/-- Public scalar exposure (`\label{crit:scalar}` of `arXiv:2609.38668v1`): if `c = m • w` for a
nonzero vector `w : Fin d → F` over a field `F`, then some coordinate `j` satisfies `w j ≠ 0` and
recovers `m = c j / w j`. -/
theorem public_scalar_exposure {F : Type*} {d : ℕ} [Field F]
    {c w : Fin d → F} {m : F} (hc : c = m • w) (hw : w ≠ 0) :
    ∃ j : Fin d, w j ≠ 0 ∧ m = c j / w j := by
  have hex : ∃ j : Fin d, w j ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (funext h)
  obtain ⟨j, hj⟩ := hex
  refine ⟨j, hj, ?_⟩
  rw [hc, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hj]

/-- Bilinear scalar exposure (`\label{crit:scalar}` of `arXiv:2609.38668v1`): for a bilinear map
`op : V₁ →ₗ[F] V₂ →ₗ[F] (Fin d → F)`, scaling `u` by `m` pulls out as
`op e (m • u) = m • op e u`, and whenever `op e u ≠ 0`, a nonzero public coordinate ratio recovers
`m = op e (m • u) j / op e u j`. -/
theorem bilinear_scalar_exposure {F V₁ V₂ : Type*} {d : ℕ} [Field F]
    [AddCommGroup V₁] [Module F V₁] [AddCommGroup V₂] [Module F V₂]
    (op : V₁ →ₗ[F] V₂ →ₗ[F] (Fin d → F)) (e : V₁) (u : V₂) (m : F) :
    op e (m • u) = m • op e u ∧
      (op e u ≠ 0 → ∃ j : Fin d, op e u j ≠ 0 ∧ m = op e (m • u) j / op e u j) :=
  ⟨map_smul (op e) m u, fun hne ↦ public_scalar_exposure (map_smul (op e) m u) hne⟩

/-- Diagonal realization cancellation over a field `F` (Section 2, line 277 of
`arXiv:2609.38668v1`): when `q_p ≠ 0` and `e_a ≠ 0`, the point-dependent factor `q_p` cancels in
decryption as `(x_a * q_p) / (e_a * q_p) = x_a / e_a`. -/
theorem diagonal_point_cancellation {F : Type*} [Field F]
    (x_a : F) {e_a q_p : F} (hq : q_p ≠ 0) (he : e_a ≠ 0) :
    (x_a * q_p) / (e_a * q_p) = x_a / e_a := by
  rw [div_eq_div_iff (mul_ne_zero he hq) he]
  ring

/-- Diagonal realization cancellation over a commutative ring `R` (Section 2, line 277 of
`arXiv:2609.38668v1`): for units `q_p` and `e_a`,
`(x_a * q_p) * ↑(he.mul hq).unit⁻¹ = x_a * ↑he.unit⁻¹`. -/
theorem diagonal_point_cancellation_units {R : Type*} [CommRing R]
    (x_a : R) {e_a q_p : R} (hq : IsUnit q_p) (he : IsUnit e_a) :
    (x_a * q_p) * ↑(he.mul hq).unit⁻¹ = x_a * ↑he.unit⁻¹ := by
  rw [IsUnit.unit_mul he hq, mul_inv_rev, Units.val_mul]
  calc
    (x_a * q_p) * (↑hq.unit⁻¹ * ↑he.unit⁻¹)
      = x_a * (q_p * ↑hq.unit⁻¹) * ↑he.unit⁻¹ := by ring
    _ = x_a * ↑he.unit⁻¹ := by rw [hq.mul_val_inv, mul_one]

/-- Noiseless linear key recovery (Section 4.2, line 428 of `arXiv:2609.38668v1`): if
`b = A *ᵥ s` without error and `A : Matrix (Fin k) (Fin k) R` is invertible over a commutative
ring `R`, then `A⁻¹ *ᵥ b = s`. -/
theorem noiseless_key_recovery {R : Type*} {k : ℕ} [CommRing R]
    {A : Matrix (Fin k) (Fin k) R} [Invertible A] {b s : Fin k → R}
    (hb : b = A *ᵥ s) : A⁻¹ *ᵥ b = s :=
  Matrix.inv_mulVec_eq_vec hb

/-- Noiseless linear key recovery from a unit determinant (`IsUnit A.det`): if `b = A *ᵥ s` over
a commutative ring `R`, then `A⁻¹ *ᵥ b = s`. -/
theorem noiseless_key_recovery_of_isUnit_det {R : Type*} {k : ℕ} [CommRing R]
    {A : Matrix (Fin k) (Fin k) R} (hA : IsUnit A.det) {b s : Fin k → R}
    (hb : b = A *ᵥ s) : A⁻¹ *ᵥ b = s := by
  rw [hb, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec]

end Papers.arxiv_2609_38668
