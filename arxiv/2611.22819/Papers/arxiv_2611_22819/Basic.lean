module

/- Source paper attribution (adapted work):
   Authors: Ding Lu, Tom Werner, and Zhaojun Bai
   Title: Anderson Acceleration of SCF Iteration and Newton's Method for Solving Nonlinear
     Eigenvector Problems
   Source: arXiv:2611.22819 (v1), https://arxiv.org/abs/2611.22819
   Copyright © 2026 Ding Lu, Tom Werner, and Zhaojun Bai
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
   Legalcode: https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer: Provided without warranties (CC BY 4.0 Section 5).
   Modifications: This Lean 4 file is an AI-generated formalization adapted from the source.
   Non-endorsement: Neither the authors nor the licensor endorse this formalization. -/

public import Papers.arxiv_2611_22819.EigenprojectionSmooth

import TauCeti.Analysis.Matrix.Frobenius

/-!
# Unitarily Invariant NEPv, Euclidean Anderson Acceleration, and Parameterized SCF

This module formalizes the core definitions and regularity lemmas for unitarily invariant
nonlinear eigenvector problems (NEPv), Euclidean Anderson acceleration $\mathrm{AA}(m)$, and
unitarily invariant parameterizations over `[RCLike 𝕜]`.

## Main declarations

* `Matrix.IsHermitianValued`, `Matrix.IsRightUnitaryInvariant`: Hermitian-valued and right
  unitarily invariant matrix functions `H`.
* `Matrix.IsNEPvSol`, `Matrix.isNEPvSol_mul_unitary`, `Matrix.IsNEPvSol.rayleigh_eq`:
  NEPv solutions `(X, Λ)` on `Matrix.stiefelSet`, unitary orbit invariance, and the Rayleigh
  quotient identity `Λ = Xᴴ * H X * X`.
* `Matrix.IsLowestNEPvSol`, `Matrix.isLowestNEPvSol_isNEPvSol`,
  `Matrix.isLowestNEPvSol_mul_unitary`: lowest-`k` NEPv solutions and unitary equivariance.
* `Matrix.nepvResd`, `Matrix.nepvResd_mul_unitary`, `Matrix.nepvResd_eq_zero_iff_isNEPvSol`:
  the Frobenius NEPv residual norm, unitary invariance, and zero-residual characterization.
* `Matrix.aaMixed`, `Matrix.aaMixedDiff`, `Matrix.aaAlphaOfBeta`, `Matrix.aaBetaOfAlpha`,
  `Matrix.sum_aaAlphaOfBeta`, `Matrix.aaAlphaOfBeta_aaBetaOfAlpha`,
  `Matrix.aaBetaOfAlpha_aaAlphaOfBeta`, `Matrix.aaMixed_aaAlphaOfBeta_eq_aaMixedDiff`,
  `Matrix.aaResidual_aaAlphaOfBeta_eq_diff`, `Matrix.aa_residual_expansion`:
  equivalence between the constrained and unconstrained difference forms of $\mathrm{AA}(m)$ and
  the first-order residual linearization bound.
* `Matrix.IsUIParam`, `Matrix.exists_tril_uiParam`, `Matrix.paramSCFSet`,
  `Matrix.param_scf_singleValued`, `Matrix.param_scf_continuousAt_and_differentiableAt`,
  `Matrix.param_scf_continuousOn_and_differentiableOn`:
  unitarily invariant parameterizations, the canonical lower-triangular instantiation, and
  single-valuedness, continuity, and differentiability of the parameterized SCF fixed-point map
  under an eigengap.

## Source correspondence

`local_acceleration_uiNEPv.tex` (`arXiv:2611.22819v1`):
* Section 1 (`\label{eq:nepv}`, `\label{eq:uinepv}`): `Matrix.IsHermitianValued`,
  `Matrix.IsRightUnitaryInvariant`, `Matrix.IsNEPvSol`, `Matrix.IsLowestNEPvSol`.
* Section 2.1 (`\label{eq:aa}`, `\label{eq:resd}`, `\label{eq:aa:inc}`): `Matrix.aaMixed`,
  `Matrix.aaMixedDiff`, `Matrix.aaAlphaOfBeta`, `Matrix.aaBetaOfAlpha`,
  `Matrix.aa_residual_expansion`.
* Section 2.2 (`\label{def:uiparam}`, `\label{eq:parah}`, `\label{eq:scfpf}`,
  `\label{lem:param_scf_smooth}`): `Matrix.IsUIParam`, `Matrix.exists_tril_uiParam`,
  `Matrix.paramSCFSet`, `Matrix.param_scf_singleValued`,
  `Matrix.param_scf_continuousAt_and_differentiableAt`,
  `Matrix.param_scf_continuousOn_and_differentiableOn`.
* Section 4 (`\label{eq:nepvresidual}`): `Matrix.nepvResd`.

-/

@[expose] public section

noncomputable section

open scoped ComplexOrder InnerProductSpace MatrixOrder Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2611_22819

open Matrix

/-! ### NEPv, Unitary Invariance, and Residual -/

section NEPv

variable {𝕜 : Type*} [RCLike 𝕜]

/-- A matrix-valued map `H` is Hermitian-valued if `H X` is Hermitian for every `X`. -/
def IsHermitianValued {n k : ℕ}
    (H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜) : Prop :=
  ∀ X, (H X).IsHermitian

/-- Definitional unfolding of `Matrix.IsHermitianValued`. -/
theorem isHermitianValued_def {n k : ℕ}
    (H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜) :
    IsHermitianValued H ↔ ∀ X, (H X).IsHermitian :=
  Iff.rfl

/-- Characterization of `Matrix.IsHermitianValued`. -/
@[simp]
theorem isHermitianValued_iff {n k : ℕ}
    (H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜) :
    IsHermitianValued H ↔ ∀ X, (H X).IsHermitian :=
  Iff.rfl

/-- A matrix-valued map `H` is right unitarily invariant if `H (X * Q) = H X` for every
`Q ∈ unitaryGroup (Fin k) 𝕜`. -/
def IsRightUnitaryInvariant {n k : ℕ}
    (H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜) : Prop :=
  ∀ X (Q : Matrix (Fin k) (Fin k) 𝕜), Q ∈ unitaryGroup (Fin k) 𝕜 → H (X * Q) = H X

/-- Definitional unfolding of `Matrix.IsRightUnitaryInvariant`. -/
theorem isRightUnitaryInvariant_def {n k : ℕ}
    (H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜) :
    IsRightUnitaryInvariant H ↔
      ∀ X (Q : Matrix (Fin k) (Fin k) 𝕜), Q ∈ unitaryGroup (Fin k) 𝕜 → H (X * Q) = H X :=
  Iff.rfl

/-- Characterization of `Matrix.IsRightUnitaryInvariant`. -/
@[simp]
theorem isRightUnitaryInvariant_iff {n k : ℕ}
    (H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜) :
    IsRightUnitaryInvariant H ↔
      ∀ X (Q : Matrix (Fin k) (Fin k) 𝕜), Q ∈ unitaryGroup (Fin k) 𝕜 → H (X * Q) = H X :=
  Iff.rfl

/-- `(X, Λ)` solves the NEPv `H(X) * X = X * Λ` with `X ∈ stiefelSet 𝕜 n k`. -/
def IsNEPvSol {n k : ℕ} (H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜)
    (X : Matrix (Fin n) (Fin k) 𝕜) (Λ : Matrix (Fin k) (Fin k) 𝕜) : Prop :=
  X ∈ stiefelSet 𝕜 n k ∧ H X * X = X * Λ

/-- Definitional unfolding of `Matrix.IsNEPvSol`. -/
theorem isNEPvSol_def {n k : ℕ} (H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜)
    (X : Matrix (Fin n) (Fin k) 𝕜) (Λ : Matrix (Fin k) (Fin k) 𝕜) :
    IsNEPvSol H X Λ ↔ X ∈ stiefelSet 𝕜 n k ∧ H X * X = X * Λ :=
  Iff.rfl

/-- Characterization of `Matrix.IsNEPvSol`. -/
theorem isNEPvSol_iff {n k : ℕ} (H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜)
    (X : Matrix (Fin n) (Fin k) 𝕜) (Λ : Matrix (Fin k) (Fin k) 𝕜) :
    IsNEPvSol H X Λ ↔ X ∈ stiefelSet 𝕜 n k ∧ H X * X = X * Λ :=
  Iff.rfl

/-- For any NEPv solution `(X, Λ)`, `Λ` equals the Rayleigh quotient `Xᴴ * H X * X`. -/
theorem IsNEPvSol.rayleigh_eq {n k : ℕ}
    {H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜}
    {X : Matrix (Fin n) (Fin k) 𝕜} {Λ : Matrix (Fin k) (Fin k) 𝕜}
    (hsol : IsNEPvSol H X Λ) :
    Λ = Xᴴ * H X * X := by
  rw [isNEPvSol_def] at hsol
  calc Λ = 1 * Λ := (Matrix.one_mul Λ).symm
    _ = (Xᴴ * X) * Λ := by rw [conjTranspose_mul_self_of_mem_stiefelSet hsol.1]
    _ = Xᴴ * (X * Λ) := Matrix.mul_assoc Xᴴ X Λ
    _ = Xᴴ * (H X * X) := by rw [hsol.2]
    _ = Xᴴ * H X * X := (Matrix.mul_assoc Xᴴ (H X) X).symm

/-- Right unitary invariance of `H` implies that `(X * Q, Qᴴ * Λ * Q)` is an NEPv solution
whenever `(X, Λ)` is. -/
theorem isNEPvSol_mul_unitary {n k : ℕ}
    {H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜}
    (hInv : IsRightUnitaryInvariant H) {X : Matrix (Fin n) (Fin k) 𝕜}
    {Λ Q : Matrix (Fin k) (Fin k) 𝕜} (hQ : Q ∈ unitaryGroup (Fin k) 𝕜)
    (hsol : IsNEPvSol H X Λ) :
    IsNEPvSol H (X * Q) (Qᴴ * Λ * Q) := by
  rw [isNEPvSol_def] at hsol ⊢
  have hQmul : Q * Qᴴ = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hQ
  refine ⟨mul_mem_stiefelSet hsol.1 hQ, ?_⟩
  rw [hInv X Q hQ]
  calc H X * (X * Q) = (H X * X) * Q := (Matrix.mul_assoc (H X) X Q).symm
    _ = (X * Λ) * Q := by rw [hsol.2]
    _ = X * (Q * Qᴴ) * Λ * Q := by rw [hQmul, Matrix.mul_one]
    _ = (X * Q) * (Qᴴ * Λ * Q) := by simp only [Matrix.mul_assoc]

/-- `(X, Λ)` is a lowest-`k` NEPv solution if `X` is a lowest-`k` orthonormal eigenbasis of `H X`
and `Λ = Xᴴ * H X * X`. -/
def IsLowestNEPvSol {n k : ℕ} (H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜)
    (hH : IsHermitianValued H) (X : Matrix (Fin n) (Fin k) 𝕜)
    (Λ : Matrix (Fin k) (Fin k) 𝕜) : Prop :=
  IsEigenbasisLowestK (H X) (hH X) X ∧ Λ = Xᴴ * H X * X

/-- Definitional unfolding of `Matrix.IsLowestNEPvSol`. -/
theorem isLowestNEPvSol_def {n k : ℕ}
    (H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜) (hH : IsHermitianValued H)
    (X : Matrix (Fin n) (Fin k) 𝕜) (Λ : Matrix (Fin k) (Fin k) 𝕜) :
    IsLowestNEPvSol H hH X Λ ↔ IsEigenbasisLowestK (H X) (hH X) X ∧ Λ = Xᴴ * H X * X :=
  Iff.rfl

/-- Characterization of `Matrix.IsLowestNEPvSol`. -/
theorem isLowestNEPvSol_iff {n k : ℕ}
    (H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜) (hH : IsHermitianValued H)
    (X : Matrix (Fin n) (Fin k) 𝕜) (Λ : Matrix (Fin k) (Fin k) 𝕜) :
    IsLowestNEPvSol H hH X Λ ↔ IsEigenbasisLowestK (H X) (hH X) X ∧ Λ = Xᴴ * H X * X :=
  Iff.rfl

/-- Every lowest-`k` NEPv solution is an NEPv solution. -/
theorem isLowestNEPvSol_isNEPvSol {n k : ℕ}
    {H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜} {hH : IsHermitianValued H}
    {X : Matrix (Fin n) (Fin k) 𝕜} {Λ : Matrix (Fin k) (Fin k) 𝕜}
    (hsol : IsLowestNEPvSol H hH X Λ) :
    IsNEPvSol H X Λ := by
  rw [isLowestNEPvSol_def] at hsol
  rcases (isEigenbasisLowestK_def (hH X)).mp hsol.1 with ⟨hXst, hXinv, _⟩
  rw [isNEPvSol_def, hsol.2]
  exact ⟨hXst, hXinv⟩

private lemma isEigenbasisLowestK_congr {n k : ℕ} {A B : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hEq : A = B)
    {Y : Matrix (Fin n) (Fin k) 𝕜} (hY : IsEigenbasisLowestK A hA Y) :
    IsEigenbasisLowestK B hB Y := by
  subst hEq
  exact hY

/-- Right unitary invariance of `H` preserves lowest-`k` NEPv solutions via
`(X * Q, Qᴴ * Λ * Q)`. -/
theorem isLowestNEPvSol_mul_unitary {n k : ℕ}
    {H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜} {hH : IsHermitianValued H}
    (hInv : IsRightUnitaryInvariant H) {X : Matrix (Fin n) (Fin k) 𝕜}
    {Λ Q : Matrix (Fin k) (Fin k) 𝕜} (hQ : Q ∈ unitaryGroup (Fin k) 𝕜)
    (hsol : IsLowestNEPvSol H hH X Λ) :
    IsLowestNEPvSol H hH (X * Q) (Qᴴ * Λ * Q) := by
  rw [isLowestNEPvSol_def] at hsol ⊢
  have hrot := isEigenbasisLowestK_mul_unitary (hH X) hsol.1 hQ
  have hEq : H X = H (X * Q) := (hInv X Q hQ).symm
  refine ⟨isEigenbasisLowestK_congr (hH X) (hH (X * Q)) hEq hrot, ?_⟩
  rw [hsol.2, ← hEq, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- The Frobenius NEPv residual norm `‖H X * X - X * (Xᴴ * H X * X)‖`. -/
def nepvResd {n k : ℕ} (H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜)
    (X : Matrix (Fin n) (Fin k) 𝕜) : ℝ :=
  ‖H X * X - X * (Xᴴ * H X * X)‖

/-- Definitional unfolding of `Matrix.nepvResd`. -/
theorem nepvResd_def {n k : ℕ} (H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜)
    (X : Matrix (Fin n) (Fin k) 𝕜) :
    nepvResd H X = ‖H X * X - X * (Xᴴ * H X * X)‖ :=
  rfl

private lemma frobenius_norm_mul_unitary {n k : ℕ} (A : Matrix (Fin n) (Fin k) 𝕜)
    {Q : Matrix (Fin k) (Fin k) 𝕜} (hQ : Q ∈ unitaryGroup (Fin k) 𝕜) :
    ‖A * Q‖ = ‖A‖ := by
  have hQmul : Q * Qᴴ = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hQ
  have hinner : (⟪A * Q, A * Q⟫_𝕜 : 𝕜) = (⟪A, A⟫_𝕜 : 𝕜) := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_mul, Matrix.mul_assoc Qᴴ Aᴴ (A * Q), trace_mul_comm Qᴴ (Aᴴ * (A * Q)),
      Matrix.mul_assoc Aᴴ (A * Q) Qᴴ, Matrix.mul_assoc A Q Qᴴ, hQmul, Matrix.mul_one]
  have hsq : ((‖A * Q‖ ^ 2 : ℝ) : 𝕜) = ((‖A‖ ^ 2 : ℝ) : 𝕜) := by
    simpa [← inner_self_eq_norm_sq_to_K] using hinner
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (RCLike.ofReal_injective hsq)

/-- Right multiplication by a unitary matrix leaves `nepvResd H` invariant when `H` is right
unitarily invariant. -/
theorem nepvResd_mul_unitary {n k : ℕ}
    {H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜}
    (hInv : IsRightUnitaryInvariant H) (X : Matrix (Fin n) (Fin k) 𝕜)
    {Q : Matrix (Fin k) (Fin k) 𝕜} (hQ : Q ∈ unitaryGroup (Fin k) 𝕜) :
    nepvResd H (X * Q) = nepvResd H X := by
  have hQmul : Q * Qᴴ = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hQ
  have hmat : H (X * Q) * (X * Q) - (X * Q) * ((X * Q)ᴴ * H (X * Q) * (X * Q)) =
      (H X * X - X * (Xᴴ * H X * X)) * Q := by
    rw [hInv X Q hQ, conjTranspose_mul, Matrix.sub_mul]
    congr 1
    · exact (Matrix.mul_assoc (H X) X Q).symm
    · calc (X * Q) * (Qᴴ * Xᴴ * H X * (X * Q))
          = X * (Q * Qᴴ) * (Xᴴ * H X * X) * Q := by simp only [Matrix.mul_assoc]
        _ = X * (Xᴴ * H X * X) * Q := by rw [hQmul, Matrix.mul_one]
  rw [nepvResd_def, hmat, frobenius_norm_mul_unitary _ hQ, nepvResd_def]

/-- For `X ∈ stiefelSet 𝕜 n k`, vanishing of `nepvResd H X` is equivalent to `X` solving the
NEPv with `Λ = Xᴴ * H X * X`. -/
theorem nepvResd_eq_zero_iff_isNEPvSol {n k : ℕ}
    (H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜)
    {X : Matrix (Fin n) (Fin k) 𝕜} (hX : X ∈ stiefelSet 𝕜 n k) :
    nepvResd H X = 0 ↔ IsNEPvSol H X (Xᴴ * H X * X) := by
  rw [nepvResd_def, norm_eq_zero, sub_eq_zero, isNEPvSol_def]
  exact ⟨fun h ↦ ⟨hX, h⟩, fun h ↦ h.2⟩

end NEPv

/-! ### Euclidean Anderson Acceleration AA(m) -/

section AndersonAcceleration

/-- Constrained affine-combination update of Anderson acceleration $\mathrm{AA}(m)$:
`∑ ℓ : Fin (m + 1), α ℓ • g (x (i - m + ℓ.1))`. -/
def aaMixed {E : Type*} [AddCommGroup E] [Module ℝ E] (g : E → E) (x : ℤ → E) (i : ℤ)
    (m : ℕ) (α : Fin (m + 1) → ℝ) : E :=
  ∑ ℓ : Fin (m + 1), α ℓ • g (x (i - m + ℓ.1))

/-- Difference-form update of Anderson acceleration $\mathrm{AA}(m)$:
`g (x i) - ∑ ℓ : Fin m, β ℓ • (g (x (i - m + ℓ.1 + 1)) - g (x (i - m + ℓ.1)))`. -/
def aaMixedDiff {E : Type*} [AddCommGroup E] [Module ℝ E] (g : E → E) (x : ℤ → E) (i : ℤ)
    (m : ℕ) (β : Fin m → ℝ) : E :=
  g (x i) - ∑ ℓ : Fin m, β ℓ • (g (x (i - m + ℓ.1 + 1)) - g (x (i - m + ℓ.1)))

/-- Conversion from unconstrained difference coefficients `β : Fin m → ℝ` to affine mixing
coefficients `α : Fin (m + 1) → ℝ` (`α_0 = β_0`, `α_ℓ = β_ℓ - β_{ℓ-1}`, `α_m = 1 - β_{m-1}`,
and `fun _ ↦ 1` for `m = 0`). -/
def aaAlphaOfBeta (m : ℕ) (β : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  fun ℓ ↦
    (if hlt : ℓ.1 < m then β ⟨ℓ.1, hlt⟩ else 1) -
      (if h0 : 0 < ℓ.1 then β ⟨ℓ.1 - 1, by omega⟩ else 0)

/-- Conversion from affine mixing coefficients `α : Fin (m + 1) → ℝ` to difference coefficients
`β_ℓ = ∑_{j ≤ ℓ} α_j`. -/
def aaBetaOfAlpha (m : ℕ) (α : Fin (m + 1) → ℝ) : Fin m → ℝ :=
  fun ℓ ↦ ∑ j : Fin (m + 1), if j.1 ≤ ℓ.1 then α j else 0

private def aaBetaExt (m : ℕ) (β : Fin m → ℝ) (j : Fin (m + 2)) : ℝ :=
  if j.1 = 0 then 0 else if h : j.1 - 1 < m then β ⟨j.1 - 1, h⟩ else 1

private lemma aaAlphaOfBeta_eq_sub_aaBetaExt (m : ℕ) (β : Fin m → ℝ) (ℓ : Fin (m + 1)) :
    aaAlphaOfBeta m β ℓ = aaBetaExt m β ℓ.succ - aaBetaExt m β ℓ.castSucc := by
  dsimp [aaAlphaOfBeta, aaBetaExt]
  congr 1
  by_cases h0 : 0 < ℓ.1
  · have hne : ℓ.1 ≠ 0 := Nat.ne_of_gt h0
    have hlt : ℓ.1 - 1 < m := by omega
    simp [h0, hne, hlt]
  · have heq : ℓ.1 = 0 := by omega
    simp [heq]

private lemma sum_fin_succ_sub {R : Type*} [AddCommGroup R] (n : ℕ) (f : Fin (n + 1) → R) :
    ∑ ℓ : Fin n, (f ℓ.succ - f ℓ.castSucc) = f (Fin.last n) - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hih : ∑ k : Fin n, (f k.castSucc.succ - f k.castSucc.castSucc) =
        f (Fin.last n).castSucc - f 0 := by
      simpa [Fin.castSucc_succ, Fin.castSucc_zero] using ih (fun k ↦ f k.castSucc)
    rw [hih]
    have hlast : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
    rw [hlast]
    abel

/-- The mixing coefficients `aaAlphaOfBeta m β` always sum to `1`. -/
theorem sum_aaAlphaOfBeta (m : ℕ) (β : Fin m → ℝ) :
    ∑ ℓ : Fin (m + 1), aaAlphaOfBeta m β ℓ = 1 := by
  simp_rw [aaAlphaOfBeta_eq_sub_aaBetaExt]
  rw [sum_fin_succ_sub (m + 1) (aaBetaExt m β)]
  simp [aaBetaExt]

/-- `aaBetaOfAlpha` is a left inverse to `aaAlphaOfBeta`. -/
theorem aaBetaOfAlpha_aaAlphaOfBeta (m : ℕ) (β : Fin m → ℝ) :
    aaBetaOfAlpha m (aaAlphaOfBeta m β) = β := by
  ext ℓ
  dsimp [aaBetaOfAlpha]
  have hsum : (∑ j : Fin (m + 1), if j.1 ≤ ℓ.1 then aaAlphaOfBeta m β j else 0) =
      ∑ j : Fin (ℓ.1 + 1), aaAlphaOfBeta m β ⟨j.1, by omega⟩ := by
    have hfilt : (∑ j : Fin (m + 1), if j.1 ≤ ℓ.1 then aaAlphaOfBeta m β j else 0) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j.1 ≤ ℓ.1),
          aaAlphaOfBeta m β j := by
      rw [← Finset.sum_filter]
    rw [hfilt]
    refine Finset.sum_nbij'
      (fun (j : Fin (m + 1)) ↦
        (⟨min j.1 ℓ.1, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (ℓ.1 + 1)))
      (fun (j : Fin (ℓ.1 + 1)) ↦ Fin.castLE (by omega) j) ?_ ?_ ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_univ _
    · intro j _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castLE]
      exact Nat.lt_succ_iff.mp j.2
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      ext
      simp [min_eq_left hj]
    · intro j _
      ext
      simp [min_eq_left (Nat.lt_succ_iff.mp j.2)]
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      congr 1
      ext
      simp [min_eq_left hj]
  rw [hsum]
  have hsub : ∀ j : Fin (ℓ.1 + 1),
      aaAlphaOfBeta m β ⟨j.1, by omega⟩ =
        aaBetaExt m β ⟨j.1 + 1, by omega⟩ - aaBetaExt m β ⟨j.1, by omega⟩ := fun j ↦
    aaAlphaOfBeta_eq_sub_aaBetaExt m β ⟨j.1, by omega⟩
  simp_rw [hsub]
  have htel := sum_fin_succ_sub (ℓ.1 + 1)
    (fun k : Fin (ℓ.1 + 2) ↦ aaBetaExt m β ⟨k.1, by omega⟩)
  exact htel.trans (by simp [aaBetaExt, Fin.last])

/-- `aaAlphaOfBeta` is a left inverse to `aaBetaOfAlpha` on affine weights `∑ ℓ, α ℓ = 1`. -/
theorem aaAlphaOfBeta_aaBetaOfAlpha (m : ℕ) (α : Fin (m + 1) → ℝ)
    (hsum : ∑ ℓ : Fin (m + 1), α ℓ = 1) :
    aaAlphaOfBeta m (aaBetaOfAlpha m α) = α := by
  ext ℓ
  dsimp [aaAlphaOfBeta, aaBetaOfAlpha]
  rcases eq_or_lt_of_le (Nat.le_of_lt_succ ℓ.2) with hlast | hlt
  · have hnot : ¬ ℓ.1 < m := by omega
    simp only [hnot, ↓reduceDIte]
    rcases eq_or_ne m 0 with rfl | hm
    · have h0 : ¬ 0 < ℓ.1 := by omega
      simp only [h0, ↓reduceDIte, sub_zero]
      have hℓ0 : ℓ = 0 := Fin.ext (by omega)
      simpa [hℓ0] using hsum.symm
    · have h0 : 0 < ℓ.1 := by omega
      simp only [h0, ↓reduceDIte]
      rw [← hsum]
      have hsplit : ∑ j : Fin (m + 1), α j =
          (∑ j : Fin (m + 1), if j.1 ≤ ℓ.1 - 1 then α j else 0) + α ℓ := by
        rw [← Finset.add_sum_erase _ α (Finset.mem_univ ℓ), add_comm]
        congr 1
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext j
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
        constructor
        · intro hj
          have hj_le : j.1 ≤ m := Nat.lt_succ_iff.mp j.2
          have hj_ne : j.1 ≠ m := fun h ↦ hj (Fin.ext (by omega))
          omega
        · intro hj hjeq
          have : j.1 = ℓ.1 := congrArg Fin.val hjeq
          omega
      linarith
  · simp only [hlt, ↓reduceDIte]
    by_cases h0 : 0 < ℓ.1
    · simp only [h0, ↓reduceDIte]
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ j : Fin (m + 1),
          (if j.1 ≤ ℓ.1 then α j else 0) - (if j.1 ≤ ℓ.1 - 1 then α j else 0) =
            if j = ℓ then α j else 0 := by
        intro j
        by_cases hj : j = ℓ
        · subst hj
          have h2 : ¬ j.1 ≤ j.1 - 1 := by omega
          simp [h2]
        · have hne : j.1 ≠ ℓ.1 := fun h ↦ hj (Fin.ext h)
          by_cases hle : j.1 ≤ ℓ.1
          · have hle' : j.1 ≤ ℓ.1 - 1 := by omega
            simp [hj, hle, hle']
          · have hle' : ¬ j.1 ≤ ℓ.1 - 1 := by omega
            simp [hj, hle, hle']
      simp_rw [hterm]
      simp [Finset.sum_ite_eq']
    · have hℓ0 : ℓ.1 = 0 := by omega
      simp only [h0, ↓reduceDIte, sub_zero]
      have hterm : ∀ j : Fin (m + 1),
          (if j.1 ≤ ℓ.1 then α j else 0) = if j = ℓ then α j else 0 := by
        intro j
        by_cases hj : j = ℓ
        · subst hj; simp
        · have hne : j.1 ≠ 0 := fun h ↦ hj (Fin.ext (by omega))
          have hnot : ¬ j.1 ≤ ℓ.1 := by omega
          simp [hj, hnot]
      simp_rw [hterm]
      simp [Finset.sum_ite_eq']

private lemma sum_by_parts_fin {E : Type*} [AddCommGroup E] [Module ℝ E] (m : ℕ)
    (B : Fin (m + 2) → ℝ) (hB0 : B 0 = 0) (hBlast : B (Fin.last (m + 1)) = 1)
    (u : Fin (m + 1) → E) :
    ∑ ℓ : Fin (m + 1), (B ℓ.succ - B ℓ.castSucc) • u ℓ =
      u (Fin.last m) - ∑ ℓ : Fin m, B ℓ.castSucc.succ • (u ℓ.succ - u ℓ.castSucc) := by
  simp_rw [sub_smul, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_castSucc (n := m) (fun ℓ : Fin (m + 1) ↦ B ℓ.succ • u ℓ)]
  rw [Fin.sum_univ_succ (n := m) (fun ℓ : Fin (m + 1) ↦ B ℓ.castSucc • u ℓ)]
  have h0 : B (0 : Fin (m + 1)).castSucc • u 0 = 0 := by
    rw [Fin.castSucc_zero, hB0, zero_smul]
  have h1 : B (Fin.last m).succ • u (Fin.last m) = u (Fin.last m) := by
    have hsucc : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
    rw [hsucc, hBlast, one_smul]
  rw [h0, h1, zero_add]
  simp_rw [smul_sub, Finset.sum_sub_distrib]
  have hcast : ∀ ℓ : Fin m, B ℓ.castSucc.succ = B ℓ.succ.castSucc := by
    intro ℓ
    congr 1
  simp_rw [hcast]
  abel

/-- Equivalence between the constrained mixing form `aaMixed` and the unconstrained difference form
`aaMixedDiff` under `α = aaAlphaOfBeta m β`. -/
theorem aaMixed_aaAlphaOfBeta_eq_aaMixedDiff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → E) (x : ℤ → E) (i : ℤ) (m : ℕ) (β : Fin m → ℝ) :
    aaMixed g x i m (aaAlphaOfBeta m β) = aaMixedDiff g x i m β := by
  dsimp [aaMixed, aaMixedDiff]
  simp_rw [aaAlphaOfBeta_eq_sub_aaBetaExt]
  rw [sum_by_parts_fin m (aaBetaExt m β) (by simp [aaBetaExt]) (by simp [aaBetaExt])
    (fun ℓ ↦ g (x (i - m + ℓ.1)))]
  congr 1
  · congr 2
    simp [Fin.last]
  · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hB : aaBetaExt m β ℓ.castSucc.succ = β ℓ := by
      simp [aaBetaExt]
    have hidx : (i - (m : ℤ) + ((ℓ.succ : Fin (m + 1)).1 : ℤ)) = i - (m : ℤ) + (ℓ.1 : ℤ) + 1 := by
      simp [Fin.val_succ]
      ring
    rw [hB, hidx]
    rfl

/-- Equivalence between the constrained residual combination and the difference-form residual
combination under `α = aaAlphaOfBeta m β`. -/
theorem aaResidual_aaAlphaOfBeta_eq_diff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → E) (x : ℤ → E) (i : ℤ) (m : ℕ) (β : Fin m → ℝ) :
    (∑ ℓ : Fin (m + 1), aaAlphaOfBeta m β ℓ • (g (x (i - m + ℓ.1)) - x (i - m + ℓ.1))) =
      (g (x i) - x i) -
        ∑ ℓ : Fin m, β ℓ •
          ((g (x (i - m + ℓ.1 + 1)) - x (i - m + ℓ.1 + 1)) -
            (g (x (i - m + ℓ.1)) - x (i - m + ℓ.1))) :=
  aaMixed_aaAlphaOfBeta_eq_aaMixedDiff (fun y ↦ g y - y) x i m β

/-- First-order linearization of the Anderson acceleration residual around `x_i` (`eq:resd`). -/
theorem aa_residual_expansion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → E) (x_i : E) (m : ℕ) (hr : DifferentiableAt ℝ (fun x ↦ g x - x) x_i)
    (M : ℝ) (hM : 0 ≤ M) :
    ∀ ε > 0, ∃ δ > 0, ∀ (x_hist : Fin (m + 1) → E) (α : Fin (m + 1) → ℝ),
      x_hist ⟨m, Nat.lt_succ_self m⟩ = x_i →
      (∑ ℓ, α ℓ = 1) →
      (∀ ℓ, |α ℓ| ≤ M) →
      (∀ ℓ, ‖x_hist ℓ - x_i‖ < δ) →
      ‖(fun x ↦ g x - x) (∑ ℓ, α ℓ • x_hist ℓ) -
        ∑ ℓ, α ℓ • (fun x ↦ g x - x) (x_hist ℓ)‖ ≤
        ε * ((Finset.univ : Finset (Fin (m + 1))).sup' Finset.univ_nonempty
          fun ℓ ↦ ‖x_hist ℓ - x_i‖) := by
  intro ε hε
  set r : E → E := fun x ↦ g x - x
  set D : E →L[ℝ] E := fderiv ℝ r x_i
  set C : ℝ := ((m : ℝ) + 1) * M
  have hC : 0 ≤ C := mul_nonneg (by positivity) hM
  have hC1 : 0 < C + 1 := by linarith
  set ε₁ : ℝ := ε / (2 * (C + 1))
  have hε₁ : 0 < ε₁ := div_pos hε (by positivity)
  have ho := hr.hasFDerivAt.isLittleO.bound hε₁
  rw [Filter.Eventually, Metric.mem_nhds_iff] at ho
  obtain ⟨δ₁, hδ₁, hbound_o⟩ := ho
  refine ⟨δ₁ / (C + 1), div_pos hδ₁ hC1, fun x_hist α _ hsum hα hnear ↦ ?_⟩
  set R : ℝ := (Finset.univ : Finset (Fin (m + 1))).sup' Finset.univ_nonempty
    fun ℓ ↦ ‖x_hist ℓ - x_i‖
  have hR_nonneg : 0 ≤ R :=
    le_trans (norm_nonneg _)
      (Finset.le_sup' (fun ℓ : Fin (m + 1) ↦ ‖x_hist ℓ - x_i‖) (Finset.mem_univ 0))
  set y : E := ∑ ℓ : Fin (m + 1), α ℓ • x_hist ℓ
  set err : E → E := fun z ↦ r z - r x_i - D (z - x_i)
  have hy_sub : y - x_i = ∑ ℓ : Fin (m + 1), α ℓ • (x_hist ℓ - x_i) := by
    calc y - x_i = (∑ ℓ, α ℓ • x_hist ℓ) - (∑ ℓ, α ℓ) • x_i := by rw [hsum, one_smul]
      _ = ∑ ℓ, (α ℓ • x_hist ℓ - α ℓ • x_i) := by
        rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
      _ = ∑ ℓ, α ℓ • (x_hist ℓ - x_i) := by
        refine Finset.sum_congr rfl fun ℓ _ ↦ (smul_sub (α ℓ) (x_hist ℓ) x_i).symm
  have herr_id : r y - ∑ ℓ : Fin (m + 1), α ℓ • r (x_hist ℓ) =
      err y - ∑ ℓ : Fin (m + 1), α ℓ • err (x_hist ℓ) := by
    have hconst : ∑ ℓ : Fin (m + 1), α ℓ • r x_i = r x_i := by
      rw [← Finset.sum_smul, hsum, one_smul]
    have hlin : ∑ ℓ : Fin (m + 1), α ℓ • D (x_hist ℓ - x_i) = D (y - x_i) := by
      rw [hy_sub, map_sum]
      refine Finset.sum_congr rfl fun ℓ _ ↦ (map_smul D (α ℓ) (x_hist ℓ - x_i)).symm
    have hsum_err : ∑ ℓ : Fin (m + 1), α ℓ • err (x_hist ℓ) =
        (∑ ℓ, α ℓ • r (x_hist ℓ)) - r x_i - D (y - x_i) := by
      simp_rw [err, smul_sub, Finset.sum_sub_distrib, hconst, hlin]
    rw [hsum_err]
    dsimp [err]
    abel
  have hnorm_split : ‖r y - ∑ ℓ : Fin (m + 1), α ℓ • r (x_hist ℓ)‖ ≤
      ‖err y‖ + ∑ ℓ : Fin (m + 1), |α ℓ| * ‖err (x_hist ℓ)‖ := by
    rw [herr_id]
    refine (norm_sub_le _ _).trans ?_
    refine add_le_add_right ?_ _
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
  have hy_norm_R : ‖y - x_i‖ ≤ C * R := by
    rw [hy_sub]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ ℓ : Fin (m + 1), ‖α ℓ • (x_hist ℓ - x_i)‖
        = ∑ ℓ : Fin (m + 1), |α ℓ| * ‖x_hist ℓ - x_i‖ := by
          refine Finset.sum_congr rfl fun ℓ _ ↦ by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ _ℓ : Fin (m + 1), M * R := by
          refine Finset.sum_le_sum fun ℓ _ ↦ ?_
          exact mul_le_mul (hα ℓ)
            (Finset.le_sup' (fun j : Fin (m + 1) ↦ ‖x_hist j - x_i‖) (Finset.mem_univ ℓ))
            (norm_nonneg _) hM
      _ = C * R := by
          simp [C, Finset.card_univ, Fintype.card_fin]
          ring
  have hy_norm_δ : ‖y - x_i‖ ≤ C * (δ₁ / (C + 1)) := by
    rw [hy_sub]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ ℓ : Fin (m + 1), ‖α ℓ • (x_hist ℓ - x_i)‖
        = ∑ ℓ : Fin (m + 1), |α ℓ| * ‖x_hist ℓ - x_i‖ := by
          refine Finset.sum_congr rfl fun ℓ _ ↦ by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ _ℓ : Fin (m + 1), M * (δ₁ / (C + 1)) := by
          refine Finset.sum_le_sum fun ℓ _ ↦ ?_
          exact mul_le_mul (hα ℓ) (hnear ℓ).le (norm_nonneg _) hM
      _ = C * (δ₁ / (C + 1)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp [C]
          push_cast
          ring
  have hy_ball : y ∈ Metric.ball x_i δ₁ := by
    rw [Metric.mem_ball, dist_eq_norm]
    refine hy_norm_δ.trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ hC1]
    nlinarith [hδ₁]
  have herr_y : ‖err y‖ ≤ ε₁ * (C * R) := by
    have hb : ‖err y‖ ≤ ε₁ * ‖y - x_i‖ := hbound_o hy_ball
    exact hb.trans (mul_le_mul_of_nonneg_left hy_norm_R hε₁.le)
  have herr_hist : ∀ ℓ : Fin (m + 1), ‖err (x_hist ℓ)‖ ≤ ε₁ * R := by
    intro ℓ
    have hx_ball : x_hist ℓ ∈ Metric.ball x_i δ₁ := by
      rw [Metric.mem_ball, dist_eq_norm]
      refine (hnear ℓ).trans_le ?_
      exact div_le_self hδ₁.le (by linarith)
    have hb : ‖err (x_hist ℓ)‖ ≤ ε₁ * ‖x_hist ℓ - x_i‖ := hbound_o hx_ball
    exact hb.trans (mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun j : Fin (m + 1) ↦ ‖x_hist j - x_i‖) (Finset.mem_univ ℓ)) hε₁.le)
  have hsum_hist : ∑ ℓ : Fin (m + 1), |α ℓ| * ‖err (x_hist ℓ)‖ ≤ C * (ε₁ * R) := by
    calc ∑ ℓ : Fin (m + 1), |α ℓ| * ‖err (x_hist ℓ)‖
        ≤ ∑ _ℓ : Fin (m + 1), M * (ε₁ * R) := by
          refine Finset.sum_le_sum fun ℓ _ ↦ ?_
          exact mul_le_mul (hα ℓ) (herr_hist ℓ) (norm_nonneg _) hM
      _ = C * (ε₁ * R) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp [C]
          push_cast
          ring
  refine hnorm_split.trans ((add_le_add herr_y hsum_hist).trans ?_)
  have hcoeff : 2 * C * ε₁ ≤ ε := by
    dsimp [ε₁]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [hε]
  calc ε₁ * (C * R) + C * (ε₁ * R) = (2 * C * ε₁) * R := by ring
    _ ≤ ε * R := mul_le_mul_of_nonneg_right hcoeff hR_nonneg

end AndersonAcceleration

/-! ### Unitary-Invariant Parameterization and Lemma 1 -/

section UIParam

variable {𝕜 : Type*} [RCLike 𝕜]

/-- A unitarily invariant parameterization `(ρ, Hhat)` of `H` (`def:uiparam`, `eq:parah`):
`ρ` is invariant under right unitary multiplication on `stiefelSet 𝕜 n k`, `Hhat` is everywhere
Hermitian-valued, and `H X = Hhat (ρ X)` on `stiefelSet 𝕜 n k`. -/
def IsUIParam {n k p : ℕ} (H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜)
    (ρ : Matrix (Fin n) (Fin k) 𝕜 → (Fin p → 𝕜))
    (Hhat : (Fin p → 𝕜) → Matrix (Fin n) (Fin n) 𝕜) : Prop :=
  (∀ X ∈ stiefelSet 𝕜 n k, ∀ Q ∈ unitaryGroup (Fin k) 𝕜, ρ (X * Q) = ρ X) ∧
    (∀ y, (Hhat y).IsHermitian) ∧
    (∀ X ∈ stiefelSet 𝕜 n k, H X = Hhat (ρ X))

/-- Definitional unfolding of `Matrix.IsUIParam`. -/
theorem isUIParam_def {n k p : ℕ}
    (H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜)
    (ρ : Matrix (Fin n) (Fin k) 𝕜 → (Fin p → 𝕜))
    (Hhat : (Fin p → 𝕜) → Matrix (Fin n) (Fin n) 𝕜) :
    IsUIParam H ρ Hhat ↔
      (∀ X ∈ stiefelSet 𝕜 n k, ∀ Q ∈ unitaryGroup (Fin k) 𝕜, ρ (X * Q) = ρ X) ∧
        (∀ y, (Hhat y).IsHermitian) ∧
        (∀ X ∈ stiefelSet 𝕜 n k, H X = Hhat (ρ X)) :=
  Iff.rfl

/-- Characterization of `Matrix.IsUIParam`. -/
@[simp]
theorem isUIParam_iff {n k p : ℕ}
    (H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜)
    (ρ : Matrix (Fin n) (Fin k) 𝕜 → (Fin p → 𝕜))
    (Hhat : (Fin p → 𝕜) → Matrix (Fin n) (Fin n) 𝕜) :
    IsUIParam H ρ Hhat ↔
      (∀ X ∈ stiefelSet 𝕜 n k, ∀ Q ∈ unitaryGroup (Fin k) 𝕜, ρ (X * Q) = ρ X) ∧
        (∀ y, (Hhat y).IsHermitian) ∧
        (∀ X ∈ stiefelSet 𝕜 n k, H X = Hhat (ρ X)) :=
  Iff.rfl

/-- Extract Hermitian-valuedness of `Hhat` from `IsUIParam H ρ Hhat`. -/
theorem IsUIParam.isHermitian {n k p : ℕ}
    {H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜}
    {ρ : Matrix (Fin n) (Fin k) 𝕜 → (Fin p → 𝕜)}
    {Hhat : (Fin p → 𝕜) → Matrix (Fin n) (Fin n) 𝕜}
    (hUI : IsUIParam H ρ Hhat) (y : Fin p → 𝕜) :
    (Hhat y).IsHermitian :=
  hUI.2.1 y

/-- Canonical lower-triangular parameterization of a Hermitian matrix-valued map `H`:
every Hermitian-valued, right unitarily invariant `H` admits an `IsUIParam` with `p = n * n`
whose parameter records the lower-triangular entries of `H X` and whose reconstruction builds the
unique Hermitian matrix with those lower-triangular entries. -/
theorem exists_tril_uiParam {n k : ℕ}
    {H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜}
    (hH : IsHermitianValued H) (hInv : IsRightUnitaryInvariant H) :
    ∃ (ρ : Matrix (Fin n) (Fin k) 𝕜 → (Fin (n * n) → 𝕜))
      (Hhat : (Fin (n * n) → 𝕜) → Matrix (Fin n) (Fin n) 𝕜),
      IsUIParam H ρ Hhat := by
  let ρ : Matrix (Fin n) (Fin k) 𝕜 → (Fin (n * n) → 𝕜) := fun X idx ↦
    let ij := finProdFinEquiv.symm idx
    if ij.2 ≤ ij.1 then H X ij.1 ij.2 else 0
  let Hhat : (Fin (n * n) → 𝕜) → Matrix (Fin n) (Fin n) 𝕜 := fun y ↦
    Matrix.of fun i j ↦
      if j < i then y (finProdFinEquiv (i, j))
      else if i < j then star (y (finProdFinEquiv (j, i)))
      else ((RCLike.re (y (finProdFinEquiv (i, i))) : ℝ) : 𝕜)
  refine ⟨ρ, Hhat, ?_, ?_, ?_⟩
  · intro X _ Q hQ
    ext idx
    dsimp [ρ]
    split_ifs <;> simp [hInv X Q hQ]
  · intro y
    ext i j
    simp only [conjTranspose_apply, Hhat, Matrix.of_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hnot1 : ¬ j < i := not_lt.mpr hij.le
      have hnot2 : ¬ j < j := lt_irrefl j
      simp [hij, hnot1]
    · simp [RCLike.star_def, RCLike.conj_ofReal]
    · have hnot1 : ¬ i < j := not_lt.mpr hji.le
      simp [hji, hnot1]
  · intro X _
    have hHX : (H X).IsHermitian := hH X
    ext i j
    simp only [Hhat, Matrix.of_apply, ρ, Equiv.symm_apply_apply]
    rcases lt_trichotomy j i with hji | rfl | hij
    · have hle : j ≤ i := hji.le
      simp [hji, hle]
    · have hself : star (H X j j) = H X j j := by
        simpa [conjTranspose_apply] using congrFun (congrFun hHX.eq j) j
      have him : RCLike.im (H X j j) = 0 := by
        have := congrArg RCLike.im hself
        simp only [RCLike.star_def, RCLike.conj_im] at this
        linarith
      simp only [lt_irrefl j, ↓reduceIte, le_refl]
      exact (RCLike.re_add_im (H X j j)).symm.trans (by simp [him])
    · have hnot : ¬ j < i := not_lt.mpr hij.le
      have hle : i ≤ j := hij.le
      simp only [hnot, hij, ↓reduceIte, hle]
      simpa [conjTranspose_apply] using (congrFun (congrFun hHX.eq i) j).symm

/-- The set-valued parameterized SCF fixed-point map `g(y)` (`eq:scfpf`): all parameter vectors
`ρ Y` where `Y` is a lowest-`k` orthonormal eigenbasis of `Hhat y`. -/
def paramSCFSet {n k p : ℕ} (ρ : Matrix (Fin n) (Fin k) 𝕜 → (Fin p → 𝕜))
    (Hhat : (Fin p → 𝕜) → Matrix (Fin n) (Fin n) 𝕜)
    (hHhat : ∀ y, (Hhat y).IsHermitian) (y : Fin p → 𝕜) : Set (Fin p → 𝕜) :=
  {z | ∃ Y : Matrix (Fin n) (Fin k) 𝕜, IsEigenbasisLowestK (Hhat y) (hHhat y) Y ∧ z = ρ Y}

/-- Definitional unfolding of `Matrix.paramSCFSet`. -/
theorem paramSCFSet_def {n k p : ℕ} (ρ : Matrix (Fin n) (Fin k) 𝕜 → (Fin p → 𝕜))
    (Hhat : (Fin p → 𝕜) → Matrix (Fin n) (Fin n) 𝕜)
    (hHhat : ∀ y, (Hhat y).IsHermitian) (y : Fin p → 𝕜) :
    paramSCFSet ρ Hhat hHhat y =
      {z | ∃ Y : Matrix (Fin n) (Fin k) 𝕜, IsEigenbasisLowestK (Hhat y) (hHhat y) Y ∧ z = ρ Y} :=
  rfl

/-- Membership characterization for `Matrix.paramSCFSet`. -/
@[simp]
theorem mem_paramSCFSet_iff {n k p : ℕ} {ρ : Matrix (Fin n) (Fin k) 𝕜 → (Fin p → 𝕜)}
    {Hhat : (Fin p → 𝕜) → Matrix (Fin n) (Fin n) 𝕜}
    {hHhat : ∀ y, (Hhat y).IsHermitian} {y z : Fin p → 𝕜} :
    z ∈ paramSCFSet ρ Hhat hHhat y ↔
      ∃ Y : Matrix (Fin n) (Fin k) 𝕜, IsEigenbasisLowestK (Hhat y) (hHhat y) Y ∧ z = ρ Y :=
  Iff.rfl

/-- **Lemma 1 (i)** (`lem:param_scf_smooth`): under an eigengap `λ_{k-1}(Hhat y) < λ_k(Hhat y)`,
the parameterized SCF set `paramSCFSet ρ Hhat hHhat y` is the singleton `{ρ Y}`. -/
theorem param_scf_singleValued {n k p : ℕ} (hk₀ : 0 < k) (hk : k < n)
    {H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜}
    {ρ : Matrix (Fin n) (Fin k) 𝕜 → (Fin p → 𝕜)}
    {Hhat : (Fin p → 𝕜) → Matrix (Fin n) (Fin n) 𝕜}
    (hUI : IsUIParam H ρ Hhat) {y : Fin p → 𝕜}
    (hgap : IsHermitian.eigengap (hUI.isHermitian y) hk₀ hk)
    {Y : Matrix (Fin n) (Fin k) 𝕜}
    (hY : IsEigenbasisLowestK (Hhat y) (hUI.isHermitian y) Y) :
    paramSCFSet ρ Hhat hUI.isHermitian y = {ρ Y} := by
  ext z
  simp only [mem_paramSCFSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨Y', hY', rfl⟩
    obtain ⟨Q, hQ, rfl⟩ :=
      isEigenbasisLowestK_eq_mul_unitary_of_eigengap hk₀ hk (hUI.isHermitian y) hgap hY hY'
    have hYst : Y ∈ stiefelSet 𝕜 n k := ((isEigenbasisLowestK_def (hUI.isHermitian y)).mp hY).1
    exact hUI.1 Y hYst Q hQ
  · rintro rfl
    exact ⟨Y, hY, rfl⟩

/-- **Lemma 1 (ii), pointwise form** (`lem:param_scf_smooth`): if `Hhat y₀` has an eigengap with
lowest-`k` orthonormal eigenbasis `Y₀`, and `Hhat`, `ρ` are continuous at `y₀`, `Y₀` respectively,
then on an open neighborhood `V` of `y₀` the parameterized SCF map is single-valued and agrees
with a map `g` that is continuous at `y₀`, and `ℝ`-differentiable at `y₀` when `Hhat` and `ρ` are
`ℝ`-differentiable at `y₀` and `Y₀`. -/
theorem param_scf_continuousAt_and_differentiableAt {n k p : ℕ} (hk₀ : 0 < k) (hk : k < n)
    {H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜}
    {ρ : Matrix (Fin n) (Fin k) 𝕜 → (Fin p → 𝕜)}
    {Hhat : (Fin p → 𝕜) → Matrix (Fin n) (Fin n) 𝕜}
    (hUI : IsUIParam H ρ Hhat) {y₀ : Fin p → 𝕜}
    (hgap : IsHermitian.eigengap (hUI.isHermitian y₀) hk₀ hk)
    {Y₀ : Matrix (Fin n) (Fin k) 𝕜}
    (hY₀ : IsEigenbasisLowestK (Hhat y₀) (hUI.isHermitian y₀) Y₀)
    (hH_cont : ContinuousAt Hhat y₀) (hρ_cont : ContinuousAt ρ Y₀) :
    ∃ V : Set (Fin p → 𝕜), IsOpen V ∧ y₀ ∈ V ∧
      ∃ g : (Fin p → 𝕜) → (Fin p → 𝕜),
        (∀ y ∈ V, IsHermitian.eigengap (hUI.isHermitian y) hk₀ hk ∧
          paramSCFSet ρ Hhat hUI.isHermitian y = {g y}) ∧
        g y₀ = ρ Y₀ ∧
        ContinuousAt g y₀ ∧
        (DifferentiableAt ℝ Hhat y₀ → DifferentiableAt ℝ ρ Y₀ → DifferentiableAt ℝ g y₀) := by
  obtain ⟨U, hU_open, hHy₀_U, Ysel, hYsel_smooth, hYsel_y₀, hYsel_spec⟩ :=
    exists_nhds_contDiff_eigenbasis hk₀ hk (hUI.isHermitian y₀) hgap hY₀
  have hpre : Hhat ⁻¹' U ∈ 𝓝 y₀ := hH_cont.preimage_mem_nhds (hU_open.mem_nhds hHy₀_U)
  rw [mem_nhds_iff] at hpre
  obtain ⟨V, hVU, hV_open, hy₀_V⟩ := hpre
  let g : (Fin p → 𝕜) → (Fin p → 𝕜) := fun y ↦ ρ (Ysel (Hhat y))
  have hYsel_diff : DifferentiableAt ℝ Ysel (Hhat y₀) :=
    (hYsel_smooth.contDiffAt (hU_open.mem_nhds hHy₀_U)).differentiableAt (by simp)
  have hYsel_cont : ContinuousAt Ysel (Hhat y₀) := hYsel_diff.continuousAt
  refine ⟨V, hV_open, hy₀_V, g, ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨hgap_y, hY_y⟩ := hYsel_spec (Hhat y) (hVU hy) (hUI.isHermitian y)
    exact ⟨hgap_y, param_scf_singleValued hk₀ hk hUI hgap_y hY_y⟩
  · dsimp [g]
    rw [hYsel_y₀]
  · have hρ_cont' : ContinuousAt ρ (Ysel (Hhat y₀)) := by simpa [hYsel_y₀] using hρ_cont
    exact (hρ_cont'.comp hYsel_cont).comp hH_cont
  · intro hH_diff hρ_diff
    have hρ_diff' : DifferentiableAt ℝ ρ (Ysel (Hhat y₀)) := by simpa [hYsel_y₀] using hρ_diff
    exact hρ_diff'.comp y₀ (hYsel_diff.comp y₀ hH_diff)

/-- **Lemma 1 (ii), neighborhood form** (`lem:param_scf_smooth`): if `Hhat y₀` has an eigengap
with lowest-`k` orthonormal eigenbasis `Y₀`, and `Hhat`, `ρ` are continuous on open neighborhoods
`W_y` of `y₀` and `W_Y` of `Y₀` respectively, then on an open neighborhood `V ⊆ W_y` of `y₀` the
parameterized SCF map is single-valued and agrees with a map `g` that is `ContinuousOn` `V`, and
`DifferentiableOn ℝ` on `V` when `Hhat` and `ρ` are `DifferentiableOn ℝ` on `W_y` and `W_Y`. -/
theorem param_scf_continuousOn_and_differentiableOn {n k p : ℕ} (hk₀ : 0 < k) (hk : k < n)
    {H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜}
    {ρ : Matrix (Fin n) (Fin k) 𝕜 → (Fin p → 𝕜)}
    {Hhat : (Fin p → 𝕜) → Matrix (Fin n) (Fin n) 𝕜}
    (hUI : IsUIParam H ρ Hhat) {y₀ : Fin p → 𝕜}
    (hgap : IsHermitian.eigengap (hUI.isHermitian y₀) hk₀ hk)
    {Y₀ : Matrix (Fin n) (Fin k) 𝕜}
    (hY₀ : IsEigenbasisLowestK (Hhat y₀) (hUI.isHermitian y₀) Y₀)
    {W_y : Set (Fin p → 𝕜)} (hWy_open : IsOpen W_y) (hy₀_Wy : y₀ ∈ W_y)
    {W_Y : Set (Matrix (Fin n) (Fin k) 𝕜)} (hWY_open : IsOpen W_Y) (hY₀_WY : Y₀ ∈ W_Y)
    (hH_cont : ContinuousOn Hhat W_y) (hρ_cont : ContinuousOn ρ W_Y) :
    ∃ V : Set (Fin p → 𝕜), IsOpen V ∧ y₀ ∈ V ∧ V ⊆ W_y ∧
      ∃ g : (Fin p → 𝕜) → (Fin p → 𝕜),
        (∀ y ∈ V, IsHermitian.eigengap (hUI.isHermitian y) hk₀ hk ∧
          paramSCFSet ρ Hhat hUI.isHermitian y = {g y}) ∧
        g y₀ = ρ Y₀ ∧
        ContinuousOn g V ∧
        (DifferentiableOn ℝ Hhat W_y → DifferentiableOn ℝ ρ W_Y → DifferentiableOn ℝ g V) := by
  obtain ⟨U, hU_open, hHy₀_U, Ysel, hYsel_smooth, hYsel_y₀, hYsel_spec⟩ :=
    exists_nhds_contDiff_eigenbasis hk₀ hk (hUI.isHermitian y₀) hgap hY₀
  have hH_at : ContinuousAt Hhat y₀ := hH_cont.continuousAt (hWy_open.mem_nhds hy₀_Wy)
  have hYsel_at : ContinuousAt Ysel (Hhat y₀) :=
    hYsel_smooth.continuousOn.continuousAt (hU_open.mem_nhds hHy₀_U)
  have hcomp_at : ContinuousAt (fun y ↦ Ysel (Hhat y)) y₀ := hYsel_at.comp hH_at
  have hpre_U : Hhat ⁻¹' U ∈ 𝓝 y₀ := hH_at.preimage_mem_nhds (hU_open.mem_nhds hHy₀_U)
  have hpre_WY : (fun y ↦ Ysel (Hhat y)) ⁻¹' W_Y ∈ 𝓝 y₀ :=
    hcomp_at.preimage_mem_nhds (hWY_open.mem_nhds (by simpa [hYsel_y₀] using hY₀_WY))
  have hnhd : W_y ∩ Hhat ⁻¹' U ∩ (fun y ↦ Ysel (Hhat y)) ⁻¹' W_Y ∈ 𝓝 y₀ :=
    Filter.inter_mem (Filter.inter_mem (hWy_open.mem_nhds hy₀_Wy) hpre_U) hpre_WY
  rw [mem_nhds_iff] at hnhd
  obtain ⟨V, hV_sub, hV_open, hy₀_V⟩ := hnhd
  have hV_Wy : V ⊆ W_y := fun y hy ↦ (hV_sub hy).1.1
  have hV_U : Set.MapsTo Hhat V U := fun y hy ↦ (hV_sub hy).1.2
  have hV_WY : Set.MapsTo (fun y ↦ Ysel (Hhat y)) V W_Y := fun y hy ↦ (hV_sub hy).2
  let g : (Fin p → 𝕜) → (Fin p → 𝕜) := fun y ↦ ρ (Ysel (Hhat y))
  have hYsel_diff : DifferentiableOn ℝ Ysel U :=
    hYsel_smooth.differentiableOn (by simp)
  refine ⟨V, hV_open, hy₀_V, hV_Wy, g, ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨hgap_y, hY_y⟩ := hYsel_spec (Hhat y) (hV_U hy) (hUI.isHermitian y)
    exact ⟨hgap_y, param_scf_singleValued hk₀ hk hUI hgap_y hY_y⟩
  · dsimp [g]
    rw [hYsel_y₀]
  · exact hρ_cont.comp (hYsel_smooth.continuousOn.comp (hH_cont.mono hV_Wy) hV_U) hV_WY
  · intro hH_diff hρ_diff
    exact hρ_diff.comp (hYsel_diff.comp (hH_diff.mono hV_Wy) hV_U) hV_WY

end UIParam

end Papers.arxiv_2611_22819

end
