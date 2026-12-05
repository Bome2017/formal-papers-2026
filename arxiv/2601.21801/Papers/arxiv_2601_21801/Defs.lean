module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Yang, Satoya Imai, Luca Pezzè, "A
   geometric criterion for optimal measurements in multiparameter quantum metrology",
   arXiv:2601.21801, https://arxiv.org/abs/2601.21801. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.POVM
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.MeasureTheory.Measure.HermitianMatrix.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Multiparameter Quantum Metrology

Core mathematical carriers and definitions for the formalization of
*A geometric criterion for optimal measurements in multiparameter quantum metrology*
(`arXiv:2601.21801`, J. Yang, S. Imai, L. Pezzè).

All Hilbert-space states live in `EuclideanSpace ℂ (Fin d)` (with inner-product/dot-product bridge
`inner_eq_star_dotProduct`), density matrices satisfy `Cslib.Quantum.IsDensityMatrix`, POVMs embed
into `Cslib.Quantum.POVM`, and Hermitian operators live in the real inner-product space
`selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℂ)` equipped with the real trace inner product
`⟪A, B⟫_ℝ = (B * A).trace.re` from `TauCeti.MeasureTheory.Measure.HermitianMatrix.Basic`.

## Main definitions

* `Papers.arxiv_2601_21801.HermMat`: alias for the real inner-product space
  `selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℂ)`.
* `Papers.arxiv_2601_21801.MetrologyModel`: finite-dimensional spectral density matrix
  `ρ = ∑ a, p a • |ψ a⟩⟨ψ a|` together with Hermitian symmetric logarithmic derivatives `L i`.
* `Papers.arxiv_2601_21801.HasSpectralDerivatives`: spectral derivative data `(pDeriv, psiDeriv)`
  satisfying the SLD equation `(L_i ρ + ρ L_i) / 2 = ∂_i ρ`.
* `Papers.arxiv_2601_21801.RankOnePOVM`: finite family of rank-one effects `|π_ω⟩⟨π_ω|` summing
  to the identity, coercing to `Cslib.Quantum.POVM`.
* `Papers.arxiv_2601_21801.outcomeQFIM`, `Papers.arxiv_2601_21801.outcomeCFIM`,
  `Papers.arxiv_2601_21801.qfim`: outcome-wise and total quantum and classical Fisher
  information matrices.
* `Papers.arxiv_2601_21801.IsOutcomeOptimal`, `Papers.arxiv_2601_21801.IsOptimalRankOnePOVM`,
  `Papers.arxiv_2601_21801.IsQCRBSaturable`, `Papers.arxiv_2601_21801.IsProjectivelySaturable`,
  `Papers.arxiv_2601_21801.SatisfiesPCC`: optimality, saturability, and partial commutativity.
* `Papers.arxiv_2601_21801.wOp`, `Papers.arxiv_2601_21801.mOp`,
  `Papers.arxiv_2601_21801.SupportBasisIdx`, `Papers.arxiv_2601_21801.sigmaBasis`,
  `Papers.arxiv_2601_21801.hollowSubspace`, `Papers.arxiv_2601_21801.hollowOrtho`:
  simultaneous hollowization operators and the geometric subspaces `𝒱` and `𝒱_⊥`.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_21801

open Matrix Finset Complex
open scoped ComplexOrder ComplexConjugate InnerProductSpace

/-! ### Basic Hilbert-space and Hermitian-matrix helpers -/

/-- The real inner-product space of `d × d` complex Hermitian matrices with trace inner product
`⟪A, B⟫_ℝ = (B * A).trace.re`. -/
abbrev HermMat (d : ℕ) : Type :=
  selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℂ)

/-- Dirac matrix element `⟨u | A | v⟩ = u† A v` on `EuclideanSpace ℂ (Fin d)`. -/
def braKet {d : ℕ} (u : EuclideanSpace ℂ (Fin d)) (A : Matrix (Fin d) (Fin d) ℂ)
    (v : EuclideanSpace ℂ (Fin d)) : ℂ :=
  star u.ofLp ⬝ᵥ (A *ᵥ v.ofLp)

/-- Rank-one outer product `|u⟩⟨v|` as a `d × d` complex matrix. -/
def ketBra {d : ℕ} (u v : EuclideanSpace ℂ (Fin d)) : Matrix (Fin d) (Fin d) ℂ :=
  vecMulVec u.ofLp (star v.ofLp)

/-- Matrix commutator `[A, B] = A B - B A`. -/
def matComm {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  A * B - B * A

/-- `matComm A B` equals `A * B - B * A`. -/
theorem matComm_eq_sub {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    matComm A B = A * B - B * A := by
  rfl

/-- The identity matrix as an element of `HermMat d`. -/
def oneHerm (d : ℕ) : HermMat d :=
  ⟨1, Matrix.isHermitian_iff_isSelfAdjoint.mp Matrix.isHermitian_one⟩

/-- The rank-one positive semidefinite matrix `|u⟩⟨u|` as an element of `HermMat d`. -/
def pureStateHerm {d : ℕ} (u : EuclideanSpace ℂ (Fin d)) : HermMat d :=
  ⟨Cslib.Quantum.pureState u,
    Matrix.isHermitian_iff_isSelfAdjoint.mp (Cslib.Quantum.posSemidef_pureState u).isHermitian⟩

/-- Lift a Hermitian matrix to `HermMat d`. -/
def toHermMat {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) : HermMat d :=
  ⟨A, Matrix.isHermitian_iff_isSelfAdjoint.mp hA⟩

/-- Lift `I • A` to `HermMat d` when `A` is anti-Hermitian (`Aᴴ = -A`). -/
def iMulHerm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (hA : Aᴴ = -A) : HermMat d :=
  ⟨Complex.I • A, Matrix.isHermitian_iff_isSelfAdjoint.mp <| by
    change (Complex.I • A)ᴴ = Complex.I • A
    rw [Matrix.conjTranspose_smul, hA, Complex.star_def, Complex.conj_I, smul_neg, neg_smul,
      neg_neg]⟩

/-- The vector inner product `⟨u | v⟩ = ∑ k, conj (u k) * v k` agrees with `inner ℂ u v`. -/
theorem inner_eq_star_dotProduct {d : ℕ} (u v : EuclideanSpace ℂ (Fin d)) :
    ⟪u, v⟫_ℂ = star u.ofLp ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

/-- `braKet u 1 v` is the inner product `⟨u | v⟩`. -/
@[simp] theorem braKet_one {d : ℕ} (u v : EuclideanSpace ℂ (Fin d)) :
    braKet u 1 v = ⟪u, v⟫_ℂ := by
  rw [braKet, one_mulVec, inner_eq_star_dotProduct]

/-- `braKet u A v` equals `⟪u, WithLp.toLp 2 (A *ᵥ v.ofLp)⟫_ℂ`. -/
theorem braKet_eq_inner_mulVec {d : ℕ} (u v : EuclideanSpace ℂ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℂ) :
    braKet u A v = ⟪u, WithLp.toLp 2 (A *ᵥ v.ofLp)⟫_ℂ := by
  rw [braKet, inner_eq_star_dotProduct]

/-- Entrywise formula for `ketBra u v`. -/
@[simp] theorem ketBra_apply {d : ℕ} (u v : EuclideanSpace ℂ (Fin d)) (i j : Fin d) :
    ketBra u v i j = u.ofLp i * star (v.ofLp j) := by
  rfl

/-- `ketBra u u` is `Cslib.Quantum.pureState u`. -/
@[simp] theorem ketBra_self {d : ℕ} (u : EuclideanSpace ℂ (Fin d)) :
    ketBra u u = Cslib.Quantum.pureState u := by
  ext i j
  rw [ketBra_apply, Cslib.Quantum.pureState_apply]

/-- Underlying matrix of `oneHerm d`. -/
@[simp] theorem coe_oneHerm (d : ℕ) : (oneHerm d : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  rfl

/-- Underlying matrix of `pureStateHerm u`. -/
@[simp] theorem coe_pureStateHerm {d : ℕ} (u : EuclideanSpace ℂ (Fin d)) :
    (pureStateHerm u : Matrix (Fin d) (Fin d) ℂ) = Cslib.Quantum.pureState u := by
  rfl

/-- Underlying matrix of `toHermMat A hA`. -/
@[simp] theorem coe_toHermMat {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) :
    (toHermMat A hA : Matrix (Fin d) (Fin d) ℂ) = A := by
  rfl

/-- Underlying matrix of `iMulHerm A hA`. -/
@[simp] theorem coe_iMulHerm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (hA : Aᴴ = -A) :
    (iMulHerm A hA : Matrix (Fin d) (Fin d) ℂ) = Complex.I • A := by
  rfl

/-- Coercion of `HermMat d` to `Matrix (Fin d) (Fin d) ℂ` is Hermitian. -/
theorem isHermitian_coe {d : ℕ} (A : HermMat d) : (A : Matrix (Fin d) (Fin d) ℂ).IsHermitian :=
  Matrix.isHermitian_iff_isSelfAdjoint.mpr A.2

/-- Adjoint of `ketBra u v` is `ketBra v u`. -/
@[simp] theorem conjTranspose_ketBra {d : ℕ} (u v : EuclideanSpace ℂ (Fin d)) :
    (ketBra u v)ᴴ = ketBra v u := by
  ext i j
  simp [ketBra_apply, mul_comm]

/-- Left multiplication of `ketBra u v` by `A` gives `ketBra (A u) v`. -/
theorem mul_ketBra {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (u v : EuclideanSpace ℂ (Fin d)) :
    A * ketBra u v = ketBra (WithLp.toLp 2 (A *ᵥ u.ofLp)) v := by
  ext i j
  simp only [Matrix.mul_apply, ketBra_apply, mulVec, dotProduct, Finset.sum_mul, mul_assoc]

/-- Right multiplication of `ketBra u v` by `A` gives `ketBra u (Aᴴ v)`. -/
theorem ketBra_mul {d : ℕ} (u v : EuclideanSpace ℂ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℂ) :
    ketBra u v * A = ketBra u (WithLp.toLp 2 (Aᴴ *ᵥ v.ofLp)) := by
  ext i j
  simp only [Matrix.mul_apply, ketBra_apply, mulVec, dotProduct, conjTranspose_apply,
    star_sum, star_mul', star_star, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Product of two rank-one operators `|u⟩⟨v| * |w⟩⟨z| = ⟨v | w⟩ • |u⟩⟨z|`. -/
theorem ketBra_mul_ketBra {d : ℕ} (u v w z : EuclideanSpace ℂ (Fin d)) :
    ketBra u v * ketBra w z = ⟪v, w⟫_ℂ • ketBra u z := by
  ext i j
  simp only [Matrix.mul_apply, ketBra_apply, Matrix.smul_apply, smul_eq_mul,
    inner_eq_star_dotProduct, dotProduct, Pi.star_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- `ketBra u v` acting on a vector `w` gives `⟨v | w⟩ • u`. -/
theorem ketBra_mulVec {d : ℕ} (u v w : EuclideanSpace ℂ (Fin d)) :
    ketBra u v *ᵥ w.ofLp = ⟪v, w⟫_ℂ • u.ofLp := by
  ext i
  simp only [mulVec, dotProduct, ketBra_apply, Pi.smul_apply, smul_eq_mul,
    inner_eq_star_dotProduct, Pi.star_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Matrix element `⟨x | (|u⟩⟨v|) | y⟩ = ⟨x | u⟩ * ⟨v | y⟩`. -/
@[simp] theorem braKet_ketBra {d : ℕ} (x u v y : EuclideanSpace ℂ (Fin d)) :
    braKet x (ketBra u v) y = ⟪x, u⟫_ℂ * ⟪v, y⟫_ℂ := by
  simp only [braKet, ketBra_mulVec, dotProduct_smul, smul_eq_mul, inner_eq_star_dotProduct]
  ring

/-- Matrix element of `A * |u⟩⟨v| * B` is `⟨x | A | u⟩ * ⟨v | B | y⟩`. -/
theorem braKet_mul_ketBra_mul {d : ℕ} (x u v y : EuclideanSpace ℂ (Fin d))
    (A B : Matrix (Fin d) (Fin d) ℂ) :
    braKet x (A * ketBra u v * B) y = braKet x A u * braKet v B y := by
  rw [mul_ketBra, ketBra_mul, braKet_ketBra]
  congr 1
  · rw [inner_eq_star_dotProduct, braKet]
  · rw [inner_eq_star_dotProduct, braKet, star_mulVec, dotProduct_mulVec]
    simp only [conjTranspose_conjTranspose]

/-- Trace of `|u⟩⟨v|` is `⟨v | u⟩`. -/
@[simp] theorem trace_ketBra {d : ℕ} (u v : EuclideanSpace ℂ (Fin d)) :
    (ketBra u v).trace = ⟪v, u⟫_ℂ := by
  simp only [Matrix.trace, Matrix.diag_apply, ketBra_apply, inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Trace of `A * |u⟩⟨v|` is `⟨v | A | u⟩`. -/
@[simp] theorem trace_mul_ketBra {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (u v : EuclideanSpace ℂ (Fin d)) :
    (A * ketBra u v).trace = braKet v A u := by
  rw [mul_ketBra, trace_ketBra, inner_eq_star_dotProduct, braKet]

/-- Trace of `|u⟩⟨v| * A` is `⟨v | A | u⟩`. -/
@[simp] theorem trace_ketBra_mul {d : ℕ} (u v : EuclideanSpace ℂ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℂ) :
    (ketBra u v * A).trace = braKet v A u := by
  rw [Matrix.trace_mul_comm, trace_mul_ketBra]

/-- Trace of `A * pureState u` is `⟨u | A | u⟩`. -/
@[simp] theorem trace_mul_pureState {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (u : EuclideanSpace ℂ (Fin d)) :
    (A * Cslib.Quantum.pureState u).trace = braKet u A u := by
  rw [← ketBra_self, trace_mul_ketBra]

/-- `braKet` is conjugate-symmetric under adjoint: `star ⟨u | A | v⟩ = ⟨v | Aᴴ | u⟩`. -/
theorem star_braKet {d : ℕ} (u v : EuclideanSpace ℂ (Fin d)) (A : Matrix (Fin d) (Fin d) ℂ) :
    star (braKet u A v) = braKet v Aᴴ u := by
  simp only [braKet, dotProduct, mulVec, conjTranspose_apply, Pi.star_apply,
    star_sum, star_mul', star_star, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- For Hermitian `A`, `star ⟨u | A | v⟩ = ⟨v | A | u⟩`. -/
theorem star_braKet_of_isHermitian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (u v : EuclideanSpace ℂ (Fin d)) :
    star (braKet u A v) = braKet v A u := by
  rw [star_braKet, hA.eq]

/-- `braKet u (A + B) v = braKet u A v + braKet u B v`. -/
theorem braKet_add {d : ℕ} (u v : EuclideanSpace ℂ (Fin d)) (A B : Matrix (Fin d) (Fin d) ℂ) :
    braKet u (A + B) v = braKet u A v + braKet u B v := by
  simp [braKet, add_mulVec, dotProduct_add]

/-- `braKet u (A - B) v = braKet u A v - braKet u B v`. -/
theorem braKet_sub {d : ℕ} (u v : EuclideanSpace ℂ (Fin d)) (A B : Matrix (Fin d) (Fin d) ℂ) :
    braKet u (A - B) v = braKet u A v - braKet u B v := by
  simp [braKet, sub_mulVec, dotProduct_sub]

/-- `braKet u (c • A) v = c * braKet u A v`. -/
theorem braKet_smul {d : ℕ} (u v : EuclideanSpace ℂ (Fin d)) (c : ℂ)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    braKet u (c • A) v = c * braKet u A v := by
  simp [braKet, smul_mulVec, dotProduct_smul]

/-- `braKet u 0 v = 0`. -/
@[simp] theorem braKet_zero {d : ℕ} (u v : EuclideanSpace ℂ (Fin d)) :
    braKet u 0 v = 0 := by
  simp [braKet]

/-- `braKet u (∑ k ∈ s, f k) v = ∑ k ∈ s, braKet u (f k) v`. -/
theorem braKet_sum {d : ℕ} {ι : Type*} (s : Finset ι) (u v : EuclideanSpace ℂ (Fin d))
    (f : ι → Matrix (Fin d) (Fin d) ℂ) :
    braKet u (∑ k ∈ s, f k) v = ∑ k ∈ s, braKet u (f k) v := by
  simp [braKet, sum_mulVec, dotProduct_sum]

/-- For a Hermitian matrix `A`, `⟨u | A | u⟩` is real (its imaginary part is zero). -/
theorem im_braKet_self_of_isHermitian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (u : EuclideanSpace ℂ (Fin d)) :
    (braKet u A u).im = 0 := by
  have h : star (braKet u A u) = braKet u A u := star_braKet_of_isHermitian hA u u
  exact Complex.conj_eq_iff_im.mp h

/-- For an anti-Hermitian matrix `A` (`Aᴴ = -A`), `⟨u | A | u⟩` is purely imaginary. -/
theorem re_braKet_self_of_isAntiHermitian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : Aᴴ = -A)
    (u : EuclideanSpace ℂ (Fin d)) :
    (braKet u A u).re = 0 := by
  have h : star (braKet u A u) = -braKet u A u := by
    rw [star_braKet, hA, braKet, neg_mulVec, dotProduct_neg]
    rfl
  have hre : (star (braKet u A u)).re = (-braKet u A u).re := congrArg Complex.re h
  simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre
  linarith

/-- Inner product in `HermMat d` against `pureStateHerm π` is `Re ⟨π | A | π⟩`. -/
theorem inner_pureStateHerm {d : ℕ} (A : HermMat d) (π : EuclideanSpace ℂ (Fin d)) :
    ⟪A, pureStateHerm π⟫_ℝ = (braKet π (A : Matrix (Fin d) (Fin d) ℂ) π).re := by
  rw [selfAdjoint.inner_eq_re_trace_mul, coe_pureStateHerm, Matrix.trace_mul_comm,
    trace_mul_pureState]

/-- Inner product in `HermMat d` against `oneHerm d` is `Re Tr(A)`. -/
theorem inner_oneHerm {d : ℕ} (A : HermMat d) :
    ⟪A, oneHerm d⟫_ℝ = ((A : Matrix (Fin d) (Fin d) ℂ).trace).re := by
  rw [selfAdjoint.inner_eq_re_trace_mul, coe_oneHerm, one_mul]

/-- The trace of any Hermitian matrix is real. -/
theorem im_trace_of_isHermitian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    A.trace.im = 0 := by
  have h : star A.trace = A.trace := by
    rw [← Matrix.trace_conjTranspose, hA.eq]
  exact Complex.conj_eq_iff_im.mp h

/-- The real trace inner product in `HermMat d` equals `(A * B).trace.re`. -/
theorem herm_inner_eq_re_trace_mul {d : ℕ} (A B : HermMat d) :
    ⟪A, B⟫_ℝ = ((A : Matrix (Fin d) (Fin d) ℂ) * (B : Matrix (Fin d) (Fin d) ℂ)).trace.re := by
  rw [selfAdjoint.inner_eq_re_trace_mul, Matrix.trace_mul_comm]

/-- A matrix `A` vanishes iff `braKet u A v = 0` for all `u, v`. -/
theorem matrix_eq_zero_of_braKet_eq_zero {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (h : ∀ u v : EuclideanSpace ℂ (Fin d), braKet u A v = 0) : A = 0 := by
  ext i j
  have hij := h (EuclideanSpace.single i (1 : ℂ)) (EuclideanSpace.single j (1 : ℂ))
  have hsingle : ∀ k : Fin d, (EuclideanSpace.single k (1 : ℂ)).ofLp = Pi.single k (1 : ℂ) := by
    intro k; ext m; simp [Pi.single_apply]
  rw [braKet, hsingle i, hsingle j, mulVec_single] at hij
  simpa [dotProduct, Pi.star_apply, Pi.single_apply] using hij

/-! ### Metrology models, spectral derivatives, and rank-one POVMs -/

/-- A finite-dimensional multiparameter quantum metrology model (`arXiv:2601.21801`, p. 2):
a rank-`r` density matrix `ρ = ∑ a, p a • |ψ a⟩⟨ψ a|` on `ℂ^d` in spectral decomposition
(`p a > 0`, `∑ a, p a = 1`, orthonormal `{ψ a}`), together with `s` Hermitian symmetric
logarithmic derivative (SLD) operators `{L i}`. -/
@[ext]
structure MetrologyModel (d r s : ℕ) where
  /-- Strictly positive eigenvalues `p_a` of `ρ`. -/
  prob : Fin r → ℝ
  /-- Each eigenvalue `p_a` is strictly positive. -/
  prob_pos : ∀ a, 0 < prob a
  /-- Eigenvalues sum to `1`. -/
  sum_prob : ∑ a, prob a = 1
  /-- Orthonormal eigenstates `|ψ_a⟩` spanning the support of `ρ`. -/
  eigvec : Fin r → EuclideanSpace ℂ (Fin d)
  /-- Orthonormality of the eigenstates `⟨ψ_a | ψ_b⟩ = δ_{ab}`. -/
  orthonormal_eigvec : Orthonormal ℂ eigvec
  /-- Symmetric logarithmic derivative operators `L_i` for the `s` parameters. -/
  sld : Fin s → Matrix (Fin d) (Fin d) ℂ
  /-- Each SLD operator `L_i` is Hermitian. -/
  sld_isHermitian : ∀ i, (sld i).IsHermitian

namespace MetrologyModel

variable {d r s : ℕ}

/-- The density operator `ρ = ∑ a, p_a |ψ_a⟩⟨ψ_a|`. -/
def densityMatrix (M : MetrologyModel d r s) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ a : Fin r, (M.prob a : ℂ) • Cslib.Quantum.pureState (M.eigvec a)

/-- The density matrix of a `MetrologyModel` is a `Cslib.Quantum.IsDensityMatrix`. -/
theorem isDensityMatrix (M : MetrologyModel d r s) :
    Cslib.Quantum.IsDensityMatrix M.densityMatrix where
  posSemidef := by
    refine Matrix.posSemidef_sum Finset.univ fun a _ ↦ ?_
    have hp : (0 : ℂ) ≤ (M.prob a : ℂ) := by
      exact_mod_cast le_of_lt (M.prob_pos a)
    exact (Cslib.Quantum.posSemidef_pureState (M.eigvec a)).smul hp
  trace_eq_one := by
    rw [densityMatrix, Matrix.trace_sum]
    have hterm : ∀ a : Fin r,
        ((M.prob a : ℂ) • Cslib.Quantum.pureState (M.eigvec a)).trace = (M.prob a : ℂ) := by
      intro a
      rw [Matrix.trace_smul, Cslib.Quantum.trace_pureState, M.orthonormal_eigvec.1 a]
      simp
    simp_rw [hterm]
    exact_mod_cast M.sum_prob

/-- The outer product `P_{ab} = |ψ_a⟩⟨ψ_b|`. -/
def outerProd (M : MetrologyModel d r s) (a b : Fin r) : Matrix (Fin d) (Fin d) ℂ :=
  ketBra (M.eigvec a) (M.eigvec b)

/-- Projector `Π_s = ∑ a, |ψ_a⟩⟨ψ_a|` onto the support of `ρ`. -/
def supportProj (M : MetrologyModel d r s) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ a : Fin r, Cslib.Quantum.pureState (M.eigvec a)

/-- Projector `Π_k = 1 - Π_s` onto the kernel of `ρ`. -/
def kernelProj (M : MetrologyModel d r s) : Matrix (Fin d) (Fin d) ℂ :=
  1 - M.supportProj

/-- Support-support block `L_i^{ss} = Π_s L_i Π_s`. -/
def sldSS (M : MetrologyModel d r s) (i : Fin s) : Matrix (Fin d) (Fin d) ℂ :=
  M.supportProj * M.sld i * M.supportProj

/-- Support-kernel block `L_i^{sk} = Π_s L_i Π_k`. -/
def sldSK (M : MetrologyModel d r s) (i : Fin s) : Matrix (Fin d) (Fin d) ℂ :=
  M.supportProj * M.sld i * M.kernelProj

/-- Kernel-support block `L_i^{ks} = Π_k L_i Π_s`. -/
def sldKS (M : MetrologyModel d r s) (i : Fin s) : Matrix (Fin d) (Fin d) ℂ :=
  M.kernelProj * M.sld i * M.supportProj

/-- Kernel-kernel block `L_i^{kk} = Π_k L_i Π_k`. -/
def sldKK (M : MetrologyModel d r s) (i : Fin s) : Matrix (Fin d) (Fin d) ℂ :=
  M.kernelProj * M.sld i * M.kernelProj

/-- Canonical (minimal) SLD convention `L_i^{kk} = 0` (`arXiv:2601.21801`, Eq. (S19)). -/
def IsCanonicalSLD (M : MetrologyModel d r s) : Prop :=
  ∀ i : Fin s, M.sldKK i = 0

/-- Spectral derivative data realizing the SLD equation `(L_i ρ + ρ L_i) / 2 = ∂_i ρ`
for a differentiable parameterization `ρ_λ = ∑ a, p_{aλ} |ψ_{aλ}⟩⟨ψ_{aλ}|`. -/
structure HasSpectralDerivatives (M : MetrologyModel d r s) where
  /-- Derivatives `∂_i p_a` of the eigenvalues. -/
  probDeriv : Fin s → Fin r → ℝ
  /-- Derivatives `|∂_i ψ_a⟩` of the eigenstates. -/
  eigvecDeriv : Fin s → Fin r → EuclideanSpace ℂ (Fin d)
  /-- Normalization preservation `∑ a, ∂_i p_a = 0`. -/
  sum_probDeriv : ∀ i, ∑ a, probDeriv i a = 0
  /-- Differentiated orthonormality `⟨∂_i ψ_a | ψ_b⟩ + ⟨ψ_a | ∂_i ψ_b⟩ = 0`. -/
  orth_deriv : ∀ i a b,
    ⟪eigvecDeriv i a, M.eigvec b⟫_ℂ + ⟪M.eigvec a, eigvecDeriv i b⟫_ℂ = 0
  /-- SLD equation `(L_i ρ + ρ L_i) / 2 = ∂_i ρ`. -/
  sld_eq : ∀ i,
    ((2 : ℂ)⁻¹ • (M.sld i * M.densityMatrix + M.densityMatrix * M.sld i)) =
      ∑ a : Fin r,
        ((probDeriv i a : ℂ) • Cslib.Quantum.pureState (M.eigvec a) +
          (M.prob a : ℂ) • (ketBra (eigvecDeriv i a) (M.eigvec a) +
            ketBra (M.eigvec a) (eigvecDeriv i a)))

/-- `Π_s` is Hermitian. -/
theorem supportProj_isHermitian (M : MetrologyModel d r s) : M.supportProj.IsHermitian := by
  change (∑ a : Fin r, Cslib.Quantum.pureState (M.eigvec a))ᴴ = _
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun a _ ↦ (Cslib.Quantum.posSemidef_pureState _).isHermitian.eq

/-- `Π_k` is Hermitian. -/
theorem kernelProj_isHermitian (M : MetrologyModel d r s) : M.kernelProj.IsHermitian := by
  change (1 - M.supportProj)ᴴ = 1 - M.supportProj
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, M.supportProj_isHermitian.eq]

/-- `Π_s |ψ_a⟩ = |ψ_a⟩`. -/
theorem supportProj_mulVec_eigvec (M : MetrologyModel d r s) (a : Fin r) :
    M.supportProj *ᵥ (M.eigvec a).ofLp = (M.eigvec a).ofLp := by
  rw [supportProj, Matrix.sum_mulVec]
  have hterm : ∀ b : Fin r,
      Cslib.Quantum.pureState (M.eigvec b) *ᵥ (M.eigvec a).ofLp =
        if b = a then (M.eigvec a).ofLp else 0 := by
    intro b
    rw [← ketBra_self, ketBra_mulVec]
    by_cases h : b = a
    · subst h
      rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K, M.orthonormal_eigvec.1 b]
      simp
    · rw [ite_eq_right h, M.orthonormal_eigvec.2 h, zero_smul]
  simp_rw [hterm]
  simp

/-- `Π_k |ψ_a⟩ = 0`. -/
theorem kernelProj_mulVec_eigvec (M : MetrologyModel d r s) (a : Fin r) :
    M.kernelProj *ᵥ (M.eigvec a).ofLp = 0 := by
  rw [kernelProj, Matrix.sub_mulVec, one_mulVec, M.supportProj_mulVec_eigvec, sub_self]

/-- `Π_s * P_{ab} = P_{ab}`. -/
@[simp] theorem supportProj_mul_outerProd (M : MetrologyModel d r s) (a b : Fin r) :
    M.supportProj * M.outerProd a b = M.outerProd a b := by
  rw [outerProd, mul_ketBra, M.supportProj_mulVec_eigvec]

/-- `P_{ab} * Π_s = P_{ab}`. -/
@[simp] theorem outerProd_mul_supportProj (M : MetrologyModel d r s) (a b : Fin r) :
    M.outerProd a b * M.supportProj = M.outerProd a b := by
  rw [outerProd, ketBra_mul, M.supportProj_isHermitian.eq, M.supportProj_mulVec_eigvec]

/-- `Π_k * P_{ab} = 0`. -/
@[simp] theorem kernelProj_mul_outerProd (M : MetrologyModel d r s) (a b : Fin r) :
    M.kernelProj * M.outerProd a b = 0 := by
  rw [outerProd, mul_ketBra, M.kernelProj_mulVec_eigvec]
  ext i j
  simp [ketBra_apply]

/-- `P_{ab} * Π_k = 0`. -/
@[simp] theorem outerProd_mul_kernelProj (M : MetrologyModel d r s) (a b : Fin r) :
    M.outerProd a b * M.kernelProj = 0 := by
  rw [outerProd, ketBra_mul, M.kernelProj_isHermitian.eq, M.kernelProj_mulVec_eigvec]
  ext i j
  simp [ketBra_apply]

/-- `Π_s * Π_s = Π_s`. -/
@[simp] theorem supportProj_mul_self (M : MetrologyModel d r s) :
    M.supportProj * M.supportProj = M.supportProj := by
  conv_lhs => rhs; rw [supportProj]
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simpa [outerProd, ketBra_self] using M.supportProj_mul_outerProd a a

/-- `Π_s * Π_k = 0`. -/
@[simp] theorem supportProj_mul_kernelProj (M : MetrologyModel d r s) :
    M.supportProj * M.kernelProj = 0 := by
  rw [kernelProj, mul_sub, Matrix.mul_one, M.supportProj_mul_self, sub_self]

/-- `Π_k * Π_s = 0`. -/
@[simp] theorem kernelProj_mul_supportProj (M : MetrologyModel d r s) :
    M.kernelProj * M.supportProj = 0 := by
  rw [kernelProj, sub_mul, Matrix.one_mul, M.supportProj_mul_self, sub_self]

/-- `Π_k * Π_k = Π_k`. -/
@[simp] theorem kernelProj_mul_self (M : MetrologyModel d r s) :
    M.kernelProj * M.kernelProj = M.kernelProj := by
  rw [kernelProj, sub_mul, Matrix.one_mul, ← kernelProj, M.supportProj_mul_kernelProj, sub_zero]

/-- Block decomposition `L_i = L_i^{ss} + L_i^{sk} + L_i^{ks} + L_i^{kk}`. -/
theorem sld_block_decomp (M : MetrologyModel d r s) (i : Fin s) :
    M.sld i = M.sldSS i + M.sldSK i + M.sldKS i + M.sldKK i := by
  have h1 : M.supportProj + M.kernelProj = 1 := by simp [kernelProj]
  calc M.sld i = (M.supportProj + M.kernelProj) * M.sld i * (M.supportProj + M.kernelProj) := by
        rw [h1, Matrix.one_mul, Matrix.mul_one]
    _ = M.sldSS i + M.sldSK i + M.sldKS i + M.sldKK i := by
        simp only [sldSS, sldSK, sldKS, sldKK, add_mul, mul_add]
        abel

/-- `(L_i^{sk})ᴴ = L_i^{ks}`. -/
theorem conjTranspose_sldSK (M : MetrologyModel d r s) (i : Fin s) :
    (M.sldSK i)ᴴ = M.sldKS i := by
  rw [sldSK, sldKS, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    M.kernelProj_isHermitian.eq, (M.sld_isHermitian i).eq, M.supportProj_isHermitian.eq,
    Matrix.mul_assoc]

/-! ### Fisher information matrices, rank-one POVMs, and QCRB saturation -/

/-- Outcome probability `p(ω) = Tr(ρ |π⟩⟨π|) = ⟨π | ρ | π⟩`. -/
def outcomeProb (M : MetrologyModel d r s) (π : EuclideanSpace ℂ (Fin d)) : ℝ :=
  (braKet π M.densityMatrix π).re

/-- Formula `p(ω) = ∑ a, p_a ‖⟨π | ψ_a⟩‖²`. -/
theorem outcomeProb_eq_sum (M : MetrologyModel d r s) (π : EuclideanSpace ℂ (Fin d)) :
    M.outcomeProb π = ∑ a : Fin r, M.prob a * ‖⟪π, M.eigvec a⟫_ℂ‖ ^ 2 := by
  rw [outcomeProb, densityMatrix, braKet_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [braKet_smul, ← ketBra_self, braKet_ketBra]
  have hconj : ⟪M.eigvec a, π⟫_ℂ = star ⟪π, M.eigvec a⟫_ℂ :=
    (inner_conj_symm (M.eigvec a) π).symm
  rw [hconj, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_cast

/-- `outcomeProb M π ≥ 0`. -/
theorem outcomeProb_nonneg (M : MetrologyModel d r s) (π : EuclideanSpace ℂ (Fin d)) :
    0 ≤ M.outcomeProb π := by
  rw [M.outcomeProb_eq_sum]
  exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (le_of_lt (M.prob_pos a)) (sq_nonneg _)

/-- `outcomeProb M π = 0` iff `⟨π | ψ_a⟩ = 0` for all `a`. -/
theorem outcomeProb_eq_zero_iff (M : MetrologyModel d r s) (π : EuclideanSpace ℂ (Fin d)) :
    M.outcomeProb π = 0 ↔ ∀ a : Fin r, ⟪π, M.eigvec a⟫_ℂ = 0 := by
  rw [M.outcomeProb_eq_sum, Finset.sum_eq_zero_iff_of_nonneg
    (fun a _ ↦ mul_nonneg (le_of_lt (M.prob_pos a)) (sq_nonneg _))]
  constructor
  · intro h a
    have ha := h a (Finset.mem_univ a)
    rcases mul_eq_zero.mp ha with hp | hnorm
    · exact absurd hp (ne_of_gt (M.prob_pos a))
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  · intro h a _
    simp [h a]

/-- Outcome probability derivative `∂_i p(ω) = Re Tr(ρ L_i |π⟩⟨π|)`. -/
def outcomeProbDeriv (M : MetrologyModel d r s) (π : EuclideanSpace ℂ (Fin d)) (i : Fin s) : ℝ :=
  (M.densityMatrix * M.sld i * Cslib.Quantum.pureState π).trace.re

/-- Spectral formula `∂_i p(ω) = ∑ a, p_a Re(⟨ψ_a | L_i | π⟩ ⟨π | ψ_a⟩)`. -/
theorem outcomeProbDeriv_eq_sum (M : MetrologyModel d r s) (π : EuclideanSpace ℂ (Fin d))
    (i : Fin s) :
    M.outcomeProbDeriv π i =
      ∑ a : Fin r, M.prob a * (braKet (M.eigvec a) (M.sld i) π * ⟪π, M.eigvec a⟫_ℂ).re := by
  rw [outcomeProbDeriv, trace_mul_pureState, densityMatrix, Matrix.sum_mul, braKet_sum,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.smul_mul, braKet_smul, ← ketBra_self]
  have h1 : braKet π (ketBra (M.eigvec a) (M.eigvec a) * M.sld i) π =
      ⟪π, M.eigvec a⟫_ℂ * braKet (M.eigvec a) (M.sld i) π := by
    have := braKet_mul_ketBra_mul π (M.eigvec a) (M.eigvec a) π 1 (M.sld i)
    simpa [Matrix.one_mul, braKet_one] using this
  rw [h1, mul_comm ⟪π, M.eigvec a⟫_ℂ, Complex.re_ofReal_mul]

/-- Outcome-wise quantum Fisher information matrix
`[F^Q_ω]_{ij} = Re Tr(ρ L_i |π⟩⟨π| L_j)` (`arXiv:2601.21801`, p. 2). -/
def outcomeQFIM (M : MetrologyModel d r s) (π : EuclideanSpace ℂ (Fin d)) :
    Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of fun i j ↦ (M.densityMatrix * M.sld i * Cslib.Quantum.pureState π * M.sld j).trace.re

/-- Spectral formula `[F^Q_ω]_{ij} = ∑ a, p_a Re(⟨ψ_a | L_i | π⟩ ⟨π | L_j | ψ_a⟩)`. -/
theorem outcomeQFIM_apply_eq_sum (M : MetrologyModel d r s) (π : EuclideanSpace ℂ (Fin d))
    (i j : Fin s) :
    M.outcomeQFIM π i j =
      ∑ a : Fin r, M.prob a *
        (braKet (M.eigvec a) (M.sld i) π * braKet π (M.sld j) (M.eigvec a)).re := by
  rw [outcomeQFIM, Matrix.of_apply]
  have htr : (M.densityMatrix * M.sld i * Cslib.Quantum.pureState π * M.sld j).trace =
      braKet π (M.sld j * M.densityMatrix * M.sld i) π := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_pureState]
  rw [htr, densityMatrix, Matrix.mul_sum, Matrix.sum_mul, braKet_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, braKet_smul, ← ketBra_self,
    braKet_mul_ketBra_mul, Complex.re_ofReal_mul, mul_comm (braKet π (M.sld j) (M.eigvec a))]

/-- Outcome-wise classical Fisher information matrix
`[F^C_ω]_{ij} = ∂_i p(ω) ∂_j p(ω) / p(ω)` for regular outcomes (`p(ω) ≠ 0`). -/
def outcomeCFIM (M : MetrologyModel d r s) (π : EuclideanSpace ℂ (Fin d)) :
    Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of fun i j ↦ (M.outcomeProbDeriv π i * M.outcomeProbDeriv π j) / M.outcomeProb π

/-- Total quantum Fisher information matrix `[F^Q]_{ij} = Re Tr(ρ L_i L_j)`. -/
def qfim (M : MetrologyModel d r s) : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of fun i j ↦ (M.densityMatrix * M.sld i * M.sld j).trace.re

/-- Spectral formula `[F^Q]_{ij} = ∑ a, p_a Re ⟨L_i ψ_a | L_j ψ_a⟩`. -/
theorem qfim_apply_eq_sum (M : MetrologyModel d r s) (i j : Fin s) :
    M.qfim i j =
      ∑ a : Fin r, M.prob a *
        (braKet (M.eigvec a) (M.sld i * M.sld j) (M.eigvec a)).re := by
  rw [qfim, Matrix.of_apply, densityMatrix, Matrix.sum_mul, Matrix.sum_mul, Matrix.trace_sum,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.mul_assoc, ← ketBra_self,
    trace_ketBra_mul, smul_eq_mul, Complex.re_ofReal_mul]

/-- Diagonal entry `[F^Q]_{jj} = ∑ a, p_a ‖L_j |ψ_a⟩‖²`. -/
theorem qfim_diag_eq_sum_norm_sq (M : MetrologyModel d r s) (j : Fin s) :
    M.qfim j j =
      ∑ a : Fin r, M.prob a * ‖WithLp.toLp 2 (M.sld j *ᵥ (M.eigvec a).ofLp)‖ ^ 2 := by
  rw [M.qfim_apply_eq_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  let v : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (M.sld j *ᵥ (M.eigvec a).ofLp)
  have h1 : braKet (M.eigvec a) (M.sld j * M.sld j) (M.eigvec a) = ⟪v, v⟫_ℂ := by
    rw [inner_eq_star_dotProduct, braKet, ← Matrix.mulVec_mulVec]
    change star (M.eigvec a).ofLp ⬝ᵥ (M.sld j *ᵥ (M.sld j *ᵥ (M.eigvec a).ofLp)) =
      star (M.sld j *ᵥ (M.eigvec a).ofLp) ⬝ᵥ (M.sld j *ᵥ (M.eigvec a).ofLp)
    rw [star_mulVec, dotProduct_mulVec, (M.sld_isHermitian j).eq]
  rw [h1, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- The QFIM is symmetric. -/
theorem qfim_isSymm (M : MetrologyModel d r s) : M.qfim.IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, qfim, Matrix.of_apply, Matrix.of_apply]
  have hH : (M.densityMatrix * M.sld j * M.sld i)ᴴ = M.sld i * M.sld j * M.densityMatrix := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (M.sld_isHermitian i).eq,
      (M.sld_isHermitian j).eq, M.isDensityMatrix.posSemidef.isHermitian.eq, Matrix.mul_assoc]
  calc (M.densityMatrix * M.sld j * M.sld i).trace.re
      = (star (M.densityMatrix * M.sld j * M.sld i).trace).re := by simp
    _ = ((M.densityMatrix * M.sld j * M.sld i)ᴴ.trace).re := by rw [Matrix.trace_conjTranspose]
    _ = ((M.sld i * M.sld j * M.densityMatrix).trace).re := by rw [hH]
    _ = ((M.densityMatrix * M.sld i * M.sld j).trace).re := by
          rw [Matrix.trace_mul_comm, Matrix.mul_assoc]

/-- A finite rank-one POVM on `ℂ^d`: vectors `{|π_ω⟩}_{ω ∈ Ω}` whose rank-one effects
`E_ω = |π_ω⟩⟨π_ω|` sum to the identity `1`. -/
@[ext]
structure RankOnePOVM (Ω : Type*) [Fintype Ω] (d : ℕ) where
  /-- Unnormalized measurement vectors `|π_ω⟩`. -/
  vec : Ω → EuclideanSpace ℂ (Fin d)
  /-- Completeness relation `∑ ω, |π_ω⟩⟨π_ω| = 1`. -/
  sum_pureState : ∑ ω : Ω, Cslib.Quantum.pureState (vec ω) = 1

/-- Convert a `RankOnePOVM` into the canonical `Cslib.Quantum.POVM`. -/
def RankOnePOVM.toPOVM {Ω : Type*} [Fintype Ω] {d : ℕ} (P : RankOnePOVM Ω d) :
    Cslib.Quantum.POVM Ω (Fin d) where
  effect ω := Cslib.Quantum.pureState (P.vec ω)
  posSemidef ω := Cslib.Quantum.posSemidef_pureState (P.vec ω)
  sum_effect := P.sum_pureState

/-- Underlying effect of `P.toPOVM` is `Cslib.Quantum.pureState (P.vec ω)`. -/
@[simp] theorem RankOnePOVM.toPOVM_effect {Ω : Type*} [Fintype Ω] {d : ℕ}
    (P : RankOnePOVM Ω d) (ω : Ω) :
    P.toPOVM.effect ω = Cslib.Quantum.pureState (P.vec ω) := by
  rfl

/-- An orthonormal basis of `ℂ^d` defines a rank-one projective POVM. -/
def RankOnePOVM.ofOrthonormalBasis {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) : RankOnePOVM (Fin d) d where
  vec := b
  sum_pureState := by
    apply sub_eq_zero.mp
    apply matrix_eq_zero_of_braKet_eq_zero
    intro u v
    rw [braKet_sub, braKet_sum, braKet_one]
    have hsum : ∑ ω : Fin d, braKet u (Cslib.Quantum.pureState (b ω)) v = ⟪u, v⟫_ℂ := by
      have ht : ∀ ω : Fin d,
          braKet u (Cslib.Quantum.pureState (b ω)) v = ⟪u, b ω⟫_ℂ * ⟪b ω, v⟫_ℂ := fun ω ↦ by
        rw [← ketBra_self, braKet_ketBra]
      simp_rw [ht]
      have hrepr := b.sum_repr' v
      conv_rhs => rw [← hrepr]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [inner_smul_right, mul_comm]
    rw [hsum, sub_self]

/-- Measurement vectors of `RankOnePOVM.ofOrthonormalBasis b` are `b`. -/
@[simp] theorem RankOnePOVM.ofOrthonormalBasis_vec {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) (ω : Fin d) :
    (RankOnePOVM.ofOrthonormalBasis b).vec ω = b ω := by
  rfl

/-- Summing outcome-wise QFIM over any rank-one POVM recovers the total QFIM `F^Q`. -/
theorem sum_outcomeQFIM_eq_qfim {Ω : Type*} [Fintype Ω] (M : MetrologyModel d r s)
    (P : RankOnePOVM Ω d) :
    ∑ ω : Ω, M.outcomeQFIM (P.vec ω) = M.qfim := by
  ext i j
  rw [Matrix.sum_apply, qfim, Matrix.of_apply]
  simp only [outcomeQFIM, Matrix.of_apply]
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, P.sum_pureState,
    Matrix.mul_one]

/-- Outcome-wise QCRB saturation for a rank-one POVM vector `|π⟩` (`arXiv:2601.21801`,
Eqs. (1)-(3) and [Yang et al., Phys. Rev. A 100, 032104 (2019)]):
* If `|π⟩` is regular (`p(ω) ≠ 0`), then `F^C_ω = F^Q_ω`.
* If `|π⟩` is null (`p(ω) = 0`), then the vectors `a ↦ ⟨ψ_a | L_i | π⟩` lie in a single
  `1`-dimensional real subspace of `ℂ^r` (equivalently `rank F^Q_ω ≤ 1`, the division-free form of
  Eq. (3)). -/
def IsOutcomeOptimal (M : MetrologyModel d r s) (π : EuclideanSpace ℂ (Fin d)) : Prop :=
  if M.outcomeProb π ≠ 0 then
    M.outcomeCFIM π = M.outcomeQFIM π
  else
    ∃ u : Fin r → ℂ, ∀ i : Fin s, ∃ c : ℝ, ∀ a : Fin r,
      braKet (M.eigvec a) (M.sld i) π = (c : ℂ) * u a

/-- A rank-one POVM is optimal (saturates the QCRB) iff every outcome saturates the
outcome-wise QCRB. -/
def IsOptimalRankOnePOVM {Ω : Type*} [Fintype Ω] (M : MetrologyModel d r s)
    (P : RankOnePOVM Ω d) : Prop :=
  ∀ ω : Ω, M.IsOutcomeOptimal (P.vec ω)

/-- The QCRB is saturable by a finite rank-one POVM. -/
def IsQCRBSaturable (M : MetrologyModel d r s) : Prop :=
  ∃ (k : ℕ) (P : RankOnePOVM (Fin k) d), M.IsOptimalRankOnePOVM P

/-- Existence of an optimal rank-one POVM over any `Fintype Ω` implies `IsQCRBSaturable`. -/
theorem isQCRBSaturable_of_fintype {Ω : Type*} [Fintype Ω] (M : MetrologyModel d r s)
    (P : RankOnePOVM Ω d) (hP : M.IsOptimalRankOnePOVM P) : M.IsQCRBSaturable := by
  let e : Fin (Fintype.card Ω) ≃ Ω := (Fintype.equivFin Ω).symm
  refine ⟨Fintype.card Ω, ⟨fun i ↦ P.vec (e i), ?_⟩, fun i ↦ hP (e i)⟩
  rw [Equiv.sum_comp e (fun ω ↦ Cslib.Quantum.pureState (P.vec ω)), P.sum_pureState]

/-- The QCRB is saturable by a rank-one projective measurement (orthonormal basis). -/
def IsProjectivelySaturable (M : MetrologyModel d r s) : Prop :=
  ∃ b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)),
    M.IsOptimalRankOnePOVM (RankOnePOVM.ofOrthonormalBasis b)

/-- Projective saturability implies general rank-one POVM saturability. -/
theorem isQCRBSaturable_of_projective (M : MetrologyModel d r s)
    (h : M.IsProjectivelySaturable) : M.IsQCRBSaturable := by
  rcases h with ⟨b, hb⟩
  exact ⟨d, RankOnePOVM.ofOrthonormalBasis b, hb⟩

/-- Partial Commutativity Condition (PCC) (`arXiv:2601.21801`, Eq. (6)):
`⟨ψ_a | [L_i, L_j] | ψ_b⟩ = 0` for all `i, j, a, b`. -/
def SatisfiesPCC (M : MetrologyModel d r s) : Prop :=
  ∀ (i j : Fin s) (a b : Fin r),
    braKet (M.eigvec a) (matComm (M.sld i) (M.sld j)) (M.eigvec b) = 0

/-! ### Simultaneous hollowization operators and the geometric subspaces `𝒱`, `𝒱_⊥` -/

/-- The hollowization operator `W_{ij,ab} = L_i P_{ab} L_j - L_j P_{ab} L_i`
(`arXiv:2601.21801`, Theorem 1). -/
def wOp (M : MetrologyModel d r s) (i j : Fin s) (a b : Fin r) : Matrix (Fin d) (Fin d) ℂ :=
  M.sld i * M.outerProd a b * M.sld j - M.sld j * M.outerProd a b * M.sld i

/-- The hollowization operator `M_{i,ab} = [L_i, P_{ab}] = L_i P_{ab} - P_{ab} L_i`
(`arXiv:2601.21801`, Theorem 1). -/
def mOp (M : MetrologyModel d r s) (i : Fin s) (a b : Fin r) : Matrix (Fin d) (Fin d) ℂ :=
  matComm (M.sld i) (M.outerProd a b)

/-- Index type for the canonical `r²`-element Hermitian basis `{σ_{aa}^{(z)}, σ_{ab}^{(x)},
σ_{ab}^{(y)}}` (`a < b`) of Hermitian operators on the `r`-dimensional support of `ρ`
(`arXiv:2601.21801`, Eq. (7) and Section S3). -/
inductive SupportBasisIdx (r : ℕ) : Type
  /-- Diagonal projector index `σ_{aa}^{(z)} = P_{aa}`. -/
  | diag (a : Fin r) : SupportBasisIdx r
  /-- Symmetric off-diagonal index `σ_{ab}^{(x)} = P_{ab} + P_{ba}` with `a < b`. -/
  | sym (a b : Fin r) (h : a < b) : SupportBasisIdx r
  /-- Antisymmetric off-diagonal index `σ_{ab}^{(y)} = -i (P_{ab} - P_{ba})` with `a < b`. -/
  | antisym (a b : Fin r) (h : a < b) : SupportBasisIdx r
  deriving DecidableEq

/-- Equivalence between `SupportBasisIdx r` and `Fin r × Fin r`, showing cardinality `r²`. -/
def supportBasisIdxEquiv (r : ℕ) : SupportBasisIdx r ≃ Fin r × Fin r where
  toFun
    | .diag a => (a, a)
    | .sym a b _ => (a, b)
    | .antisym a b _ => (b, a)
  invFun p :=
    if hlt : p.1 < p.2 then .sym p.1 p.2 hlt
    else if hgt : p.2 < p.1 then .antisym p.2 p.1 hgt
    else .diag p.1
  left_inv x := by
    cases x with
    | diag a => simp
    | sym a b h => simp [h]
    | antisym a b h => simp [h, not_lt.mpr (le_of_lt h)]
  right_inv p := by
    rcases p with ⟨a, b⟩
    rcases lt_trichotomy a b with h | rfl | h
    · simp [h]
    · simp
    · simp [h, not_lt.mpr (le_of_lt h)]

/-- `Fintype` instance on `SupportBasisIdx r`. -/
instance instFintypeSupportBasisIdx (r : ℕ) : Fintype (SupportBasisIdx r) :=
  Fintype.ofEquiv (Fin r × Fin r) (supportBasisIdxEquiv r).symm

/-- `SupportBasisIdx r` has cardinality `r²`. -/
theorem card_supportBasisIdx (r : ℕ) : Fintype.card (SupportBasisIdx r) = r ^ 2 := by
  rw [Fintype.card_congr (supportBasisIdxEquiv r), Fintype.card_prod, Fintype.card_fin, sq]

/-- The `r²` Hermitian basis operators `σ_{ab}^{(α)}` on the support of `ρ`:
`σ_{aa}^{(z)} = P_{aa}`, `σ_{ab}^{(x)} = P_{ab} + P_{ba}`,
`σ_{ab}^{(y)} = -i (P_{ab} - P_{ba})` (`arXiv:2601.21801`, p. 3). -/
def sigmaBasis (M : MetrologyModel d r s) : SupportBasisIdx r → Matrix (Fin d) (Fin d) ℂ
  | .diag a => M.outerProd a a
  | .sym a b _ => M.outerProd a b + M.outerProd b a
  | .antisym a b _ => (-Complex.I) • (M.outerProd a b - M.outerProd b a)

/-- Every `σ_{ab}^{(α)}` is Hermitian. -/
theorem sigmaBasis_isHermitian (M : MetrologyModel d r s) (β : SupportBasisIdx r) :
    (M.sigmaBasis β).IsHermitian := by
  cases β with
  | diag a =>
    change (ketBra (M.eigvec a) (M.eigvec a))ᴴ = ketBra (M.eigvec a) (M.eigvec a)
    rw [conjTranspose_ketBra]
  | sym a b _ =>
    change (ketBra (M.eigvec a) (M.eigvec b) + ketBra (M.eigvec b) (M.eigvec a))ᴴ =
      ketBra (M.eigvec a) (M.eigvec b) + ketBra (M.eigvec b) (M.eigvec a)
    rw [Matrix.conjTranspose_add, conjTranspose_ketBra, conjTranspose_ketBra, add_comm]
  | antisym a b _ =>
    change ((-Complex.I) • (ketBra (M.eigvec a) (M.eigvec b) -
      ketBra (M.eigvec b) (M.eigvec a)))ᴴ =
      (-Complex.I) • (ketBra (M.eigvec a) (M.eigvec b) - ketBra (M.eigvec b) (M.eigvec a))
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, conjTranspose_ketBra,
      conjTranspose_ketBra, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
      ← neg_sub (ketBra (M.eigvec a) (M.eigvec b)), smul_neg, ← neg_smul]

/-- Every `σ_{ab}^{(α)}` satisfies `Π_s σ = σ`. -/
@[simp] theorem supportProj_mul_sigmaBasis (M : MetrologyModel d r s) (β : SupportBasisIdx r) :
    M.supportProj * M.sigmaBasis β = M.sigmaBasis β := by
  cases β with
  | diag a => exact M.supportProj_mul_outerProd a a
  | sym a b _ => simp [sigmaBasis, mul_add]
  | antisym a b _ => simp [sigmaBasis, mul_sub]

/-- Every `σ_{ab}^{(α)}` satisfies `σ Π_s = σ`. -/
@[simp] theorem sigmaBasis_mul_supportProj (M : MetrologyModel d r s) (β : SupportBasisIdx r) :
    M.sigmaBasis β * M.supportProj = M.sigmaBasis β := by
  cases β with
  | diag a => exact M.outerProd_mul_supportProj a a
  | sym a b _ => simp [sigmaBasis, add_mul]
  | antisym a b _ => simp [sigmaBasis, sub_mul]

/-- Every `σ_{ab}^{(α)}` satisfies `Π_k σ = 0`. -/
@[simp] theorem kernelProj_mul_sigmaBasis (M : MetrologyModel d r s) (β : SupportBasisIdx r) :
    M.kernelProj * M.sigmaBasis β = 0 := by
  cases β with
  | diag a => exact M.kernelProj_mul_outerProd a a
  | sym a b _ => simp [sigmaBasis, mul_add]
  | antisym a b _ => simp [sigmaBasis, mul_sub]

/-- Every `σ_{ab}^{(α)}` satisfies `σ Π_k = 0`. -/
@[simp] theorem sigmaBasis_mul_kernelProj (M : MetrologyModel d r s) (β : SupportBasisIdx r) :
    M.sigmaBasis β * M.kernelProj = 0 := by
  cases β with
  | diag a => exact M.outerProd_mul_kernelProj a a
  | sym a b _ => simp [sigmaBasis, add_mul]
  | antisym a b _ => simp [sigmaBasis, sub_mul]

/-- Anti-Hermitian operator `W_{ij}^{(β)} = L_i σ^{(β)} L_j - L_j σ^{(β)} L_i`. -/
def wAntiHerm (M : MetrologyModel d r s) (i j : Fin s) (β : SupportBasisIdx r) :
    Matrix (Fin d) (Fin d) ℂ :=
  M.sld i * M.sigmaBasis β * M.sld j - M.sld j * M.sigmaBasis β * M.sld i

/-- `W_{ij}^{(β)}` is anti-Hermitian. -/
theorem wAntiHerm_isAntiHermitian (M : MetrologyModel d r s) (i j : Fin s)
    (β : SupportBasisIdx r) : (M.wAntiHerm i j β)ᴴ = -M.wAntiHerm i j β := by
  rw [wAntiHerm, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (M.sld_isHermitian i).eq,
    (M.sld_isHermitian j).eq, (M.sigmaBasis_isHermitian β).eq, Matrix.mul_assoc, Matrix.mul_assoc,
    neg_sub]

/-- Anti-Hermitian operator `M_i^{(β)} = [σ^{(β)}, L_i]` (`arXiv:2601.21801`, Eq. (7)). -/
def mAntiHerm (M : MetrologyModel d r s) (i : Fin s) (β : SupportBasisIdx r) :
    Matrix (Fin d) (Fin d) ℂ :=
  matComm (M.sigmaBasis β) (M.sld i)

/-- `M_i^{(β)}` is anti-Hermitian. -/
theorem mAntiHerm_isAntiHermitian (M : MetrologyModel d r s) (i : Fin s)
    (β : SupportBasisIdx r) : (M.mAntiHerm i β)ᴴ = -M.mAntiHerm i β := by
  rw [mAntiHerm, matComm, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, (M.sld_isHermitian i).eq, (M.sigmaBasis_isHermitian β).eq, neg_sub]

/-- Hermitian generator `i W_{ij}^{(β)} ∈ HermMat d`. -/
def wHerm (M : MetrologyModel d r s) (i j : Fin s) (β : SupportBasisIdx r) : HermMat d :=
  iMulHerm (M.wAntiHerm i j β) (M.wAntiHerm_isAntiHermitian i j β)

/-- Hermitian generator `i M_i^{(β)} ∈ HermMat d`. -/
def mHerm (M : MetrologyModel d r s) (i : Fin s) (β : SupportBasisIdx r) : HermMat d :=
  iMulHerm (M.mAntiHerm i β) (M.mAntiHerm_isAntiHermitian i β)

/-- The real Hermitian subspace `𝒱 = span_ℝ {i W_{ij}^{(β)}, i M_i^{(β)}} ⊆ Herm(d)`
(`arXiv:2601.21801`, Eq. (9)). -/
def hollowSubspace (M : MetrologyModel d r s) : Submodule ℝ (HermMat d) :=
  Submodule.span ℝ
    ((Set.range fun p : Fin s × Fin s × SupportBasisIdx r ↦ M.wHerm p.1 p.2.1 p.2.2) ∪
     (Set.range fun p : Fin s × SupportBasisIdx r ↦ M.mHerm p.1 p.2))

/-- The orthogonal complement `𝒱_⊥ = 𝒱^⊥` in `HermMat d` (`arXiv:2601.21801`, p. 3). -/
def hollowOrtho (M : MetrologyModel d r s) : Submodule ℝ (HermMat d) :=
  M.hollowSubspaceᗮ

/-- The traceless dimension `n = dim_ℝ(𝒱_⊥) - 1` (`arXiv:2601.21801`, p. 4). -/
def hollowDimN (M : MetrologyModel d r s) : ℕ :=
  Module.finrank ℝ M.hollowOrtho - 1

/-- Every `wHerm` generator lies in `hollowSubspace`. -/
theorem wHerm_mem_hollowSubspace (M : MetrologyModel d r s) (i j : Fin s)
    (β : SupportBasisIdx r) : M.wHerm i j β ∈ M.hollowSubspace :=
  Submodule.subset_span (Or.inl ⟨(i, j, β), rfl⟩)

/-- Every `mHerm` generator lies in `hollowSubspace`. -/
theorem mHerm_mem_hollowSubspace (M : MetrologyModel d r s) (i : Fin s)
    (β : SupportBasisIdx r) : M.mHerm i β ∈ M.hollowSubspace :=
  Submodule.subset_span (Or.inr ⟨(i, β), rfl⟩)

/-- Membership in `hollowOrtho` is equivalent to trace-orthogonality to all `wHerm` and `mHerm`. -/
theorem mem_hollowOrtho_iff (M : MetrologyModel d r s) (X : HermMat d) :
    X ∈ M.hollowOrtho ↔
      (∀ (i j : Fin s) (β : SupportBasisIdx r), ⟪M.wHerm i j β, X⟫_ℝ = 0) ∧
      (∀ (i : Fin s) (β : SupportBasisIdx r), ⟪M.mHerm i β, X⟫_ℝ = 0) := by
  rw [hollowOrtho, Submodule.mem_orthogonal]
  constructor
  · intro h
    exact ⟨fun i j β ↦ h _ (M.wHerm_mem_hollowSubspace i j β),
      fun i β ↦ h _ (M.mHerm_mem_hollowSubspace i β)⟩
  · rintro ⟨hw, hm⟩ Y hY
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hY
    · rintro _ (⟨⟨i, j, β⟩, rfl⟩ | ⟨⟨i, β⟩, rfl⟩)
      · exact hw i j β
      · exact hm i β
    · simp
    · intro u v _ _ hu hv
      rw [inner_add_left, hu, hv, add_zero]
    · intro c u _ hu
      rw [inner_smul_left, hu, mul_zero]

/-- `M.wHerm i j β = -M.wHerm j i β`. -/
theorem wHerm_swap (M : MetrologyModel d r s) (i j : Fin s) (β : SupportBasisIdx r) :
    M.wHerm i j β = -M.wHerm j i β := by
  apply Subtype.ext
  change Complex.I • M.wAntiHerm i j β = -(Complex.I • M.wAntiHerm j i β)
  rw [wAntiHerm, wAntiHerm, ← smul_neg, neg_sub]

/-- `M.wHerm i i β = 0`. -/
@[simp] theorem wHerm_self (M : MetrologyModel d r s) (i : Fin s) (β : SupportBasisIdx r) :
    M.wHerm i i β = 0 := by
  apply Subtype.ext
  change Complex.I • M.wAntiHerm i i β = 0
  simp [wAntiHerm]

/-! ### Semantic API lemmas for downstream modules -/

/-- Matrix commutator equals `A * B - B * A`. -/
theorem matComm_eq_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    matComm A B = A * B - B * A := by
  rfl

/-- `matComm` is traceless: `Tr([A, B]) = 0`. -/
@[simp] theorem trace_matComm {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    (matComm A B).trace = 0 := by
  rw [matComm, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

/-- `matComm` is antisymmetric: `[A, B] = -[B, A]`. -/
theorem matComm_antisymm {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    matComm A B = -matComm B A := by
  rw [matComm, matComm, neg_sub]

/-- `matComm` is linear in the first argument (addition). -/
theorem matComm_add_left {n : ℕ} (A₁ A₂ B : Matrix (Fin n) (Fin n) ℂ) :
    matComm (A₁ + A₂) B = matComm A₁ B + matComm A₂ B := by
  simp only [matComm, add_mul, mul_add]
  abel

/-- `matComm` is linear in the first argument (scalar multiplication). -/
theorem matComm_smul_left {n : ℕ} (c : ℂ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    matComm (c • A) B = c • matComm A B := by
  simp only [matComm, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

/-- `matComm` is linear in the first argument (finite sum). -/
theorem matComm_sum_left {n : ℕ} {ι : Type*} (t : Finset ι) (f : ι → Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) :
    matComm (∑ k ∈ t, f k) B = ∑ k ∈ t, matComm (f k) B := by
  simp only [matComm, Matrix.sum_mul, Matrix.mul_sum, Finset.sum_sub_distrib]

/-- `braKet` expressed as a Hilbert-space inner product `⟨u | A v⟩`. -/
theorem braKet_eq_inner_mulVec {n : ℕ} (u : EuclideanSpace ℂ (Fin n))
    (A : Matrix (Fin n) (Fin n) ℂ) (v : EuclideanSpace ℂ (Fin n)) :
    braKet u A v = ⟪u, WithLp.toLp 2 (A *ᵥ v.ofLp)⟫_ℂ := by
  rw [inner_eq_star_dotProduct, braKet]

/-- Conjugate-linearity of `braKet` in its left vector argument. -/
theorem braKet_smul_left {n : ℕ} (c : ℂ) (u : EuclideanSpace ℂ (Fin n))
    (A : Matrix (Fin n) (Fin n) ℂ) (v : EuclideanSpace ℂ (Fin n)) :
    braKet (c • u) A v = star c * braKet u A v := by
  rw [braKet_eq_inner_mulVec, inner_smul_left, braKet_eq_inner_mulVec, Complex.star_def]

/-- Linearity of `braKet` in its right vector argument. -/
theorem braKet_smul_right {n : ℕ} (c : ℂ) (u : EuclideanSpace ℂ (Fin n))
    (A : Matrix (Fin n) (Fin n) ℂ) (v : EuclideanSpace ℂ (Fin n)) :
    braKet u A (c • v) = c * braKet u A v := by
  rw [braKet, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, braKet]

/-- Explicit matrix element `⟨π | W_{ij,ab} | π⟩`. -/
theorem braKet_wOp (M : MetrologyModel d r s) (π : EuclideanSpace ℂ (Fin d))
    (i j : Fin s) (a b : Fin r) :
    braKet π (M.wOp i j a b) π =
      braKet π (M.sld i) (M.eigvec a) * braKet (M.eigvec b) (M.sld j) π -
      braKet π (M.sld j) (M.eigvec a) * braKet (M.eigvec b) (M.sld i) π := by
  rw [wOp, braKet_sub, outerProd, braKet_mul_ketBra_mul, braKet_mul_ketBra_mul]

/-- Explicit matrix element `⟨π | M_{i,ab} | π⟩`. -/
theorem braKet_mOp (M : MetrologyModel d r s) (π : EuclideanSpace ℂ (Fin d))
    (i : Fin s) (a b : Fin r) :
    braKet π (M.mOp i a b) π =
      braKet π (M.sld i) (M.eigvec a) * ⟪M.eigvec b, π⟫_ℂ -
      ⟪π, M.eigvec a⟫_ℂ * braKet (M.eigvec b) (M.sld i) π := by
  rw [mOp, matComm, braKet_sub, outerProd]
  have h1 : braKet π (M.sld i * ketBra (M.eigvec a) (M.eigvec b)) π =
      braKet π (M.sld i) (M.eigvec a) * ⟪M.eigvec b, π⟫_ℂ := by
    have := braKet_mul_ketBra_mul π (M.eigvec a) (M.eigvec b) π (M.sld i) 1
    simpa [Matrix.mul_one, braKet_one] using this
  have h2 : braKet π (ketBra (M.eigvec a) (M.eigvec b) * M.sld i) π =
      ⟪π, M.eigvec a⟫_ℂ * braKet (M.eigvec b) (M.sld i) π := by
    have := braKet_mul_ketBra_mul π (M.eigvec a) (M.eigvec b) π 1 (M.sld i)
    simpa [Matrix.one_mul, braKet_one] using this
  rw [h1, h2]

/-- `M_{i,ab}` is always traceless (`arXiv:2601.21801`, p. 2). -/
@[simp] theorem trace_mOp (M : MetrologyModel d r s) (i : Fin s) (a b : Fin r) :
    (M.mOp i a b).trace = 0 :=
  trace_matComm _ _

/-- `Tr(W_{ij,ab}) = ⟨ψ_b | [L_j, L_i] | ψ_a⟩` (`arXiv:2601.21801`, Eq. (6)). -/
theorem trace_wOp (M : MetrologyModel d r s) (i j : Fin s) (a b : Fin r) :
    (M.wOp i j a b).trace =
      braKet (M.eigvec b) (matComm (M.sld j) (M.sld i)) (M.eigvec a) := by
  rw [wOp, Matrix.trace_sub, outerProd]
  have h1 : (M.sld i * ketBra (M.eigvec a) (M.eigvec b) * M.sld j).trace =
      braKet (M.eigvec b) (M.sld j * M.sld i) (M.eigvec a) := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, trace_mul_ketBra]
  have h2 : (M.sld j * ketBra (M.eigvec a) (M.eigvec b) * M.sld i).trace =
      braKet (M.eigvec b) (M.sld i * M.sld j) (M.eigvec a) := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, trace_mul_ketBra]
  rw [h1, h2, matComm, braKet_sub]

/-- `wAntiHerm` on diagonal basis indices equals `wOp`. -/
@[simp] theorem wAntiHerm_diag (M : MetrologyModel d r s) (i j : Fin s) (a : Fin r) :
    M.wAntiHerm i j (.diag a) = M.wOp i j a a := by
  rfl

/-- `wAntiHerm` on symmetric basis indices equals `W_{ij,ab} + W_{ij,ba}`. -/
@[simp] theorem wAntiHerm_sym (M : MetrologyModel d r s) (i j : Fin s) {a b : Fin r} (h : a < b) :
    M.wAntiHerm i j (.sym a b h) = M.wOp i j a b + M.wOp i j b a := by
  simp only [wAntiHerm, sigmaBasis, wOp, mul_add, add_mul]
  abel

/-- `wAntiHerm` on antisymmetric basis indices equals `-i (W_{ij,ab} - W_{ij,ba})`. -/
@[simp] theorem wAntiHerm_antisym (M : MetrologyModel d r s) (i j : Fin s) {a b : Fin r}
    (h : a < b) :
    M.wAntiHerm i j (.antisym a b h) = (-Complex.I) • (M.wOp i j a b - M.wOp i j b a) := by
  simp only [wAntiHerm, sigmaBasis, wOp, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul,
    smul_sub]
  abel

/-- `mAntiHerm` on diagonal basis indices equals `-M_{i,aa}`. -/
@[simp] theorem mAntiHerm_diag (M : MetrologyModel d r s) (i : Fin s) (a : Fin r) :
    M.mAntiHerm i (.diag a) = -M.mOp i a a := by
  rw [mAntiHerm, sigmaBasis, mOp, matComm_antisymm]

/-- `mAntiHerm` on symmetric basis indices equals `-(M_{i,ab} + M_{i,ba})`. -/
@[simp] theorem mAntiHerm_sym (M : MetrologyModel d r s) (i : Fin s) {a b : Fin r} (h : a < b) :
    M.mAntiHerm i (.sym a b h) = -(M.mOp i a b + M.mOp i b a) := by
  simp only [mAntiHerm, sigmaBasis, mOp, matComm, add_mul, mul_add]
  abel

/-- `mAntiHerm` on antisymmetric basis indices equals `i (M_{i,ab} - M_{i,ba})`. -/
@[simp] theorem mAntiHerm_antisym (M : MetrologyModel d r s) (i : Fin s) {a b : Fin r}
    (h : a < b) :
    M.mAntiHerm i (.antisym a b h) = Complex.I • (M.mOp i a b - M.mOp i b a) := by
  rw [mAntiHerm, sigmaBasis, matComm_smul_left]
  simp only [mOp, matComm, sub_mul, mul_sub, neg_smul, smul_sub]
  abel

/-- Underlying matrix of `wHerm i j β` is `i • wAntiHerm i j β`. -/
@[simp] theorem coe_wHerm (M : MetrologyModel d r s) (i j : Fin s) (β : SupportBasisIdx r) :
    (M.wHerm i j β : Matrix (Fin d) (Fin d) ℂ) = Complex.I • M.wAntiHerm i j β := by
  rfl

/-- Underlying matrix of `mHerm i β` is `i • mAntiHerm i β`. -/
@[simp] theorem coe_mHerm (M : MetrologyModel d r s) (i : Fin s) (β : SupportBasisIdx r) :
    (M.mHerm i β : Matrix (Fin d) (Fin d) ℂ) = Complex.I • M.mAntiHerm i β := by
  rfl

/-- Entrywise formula for `outcomeCFIM`. -/
theorem outcomeCFIM_apply (M : MetrologyModel d r s) (π : EuclideanSpace ℂ (Fin d)) (i j : Fin s) :
    M.outcomeCFIM π i j = (M.outcomeProbDeriv π i * M.outcomeProbDeriv π j) / M.outcomeProb π := by
  rfl

/-- Entrywise formula for `qfim`. -/
theorem qfim_apply (M : MetrologyModel d r s) (i j : Fin s) :
    M.qfim i j = (M.densityMatrix * M.sld i * M.sld j).trace.re := by
  rfl

/-- Regular outcome optimality characterization. -/
theorem isOutcomeOptimal_iff_of_prob_ne_zero (M : MetrologyModel d r s)
    {π : EuclideanSpace ℂ (Fin d)} (h : M.outcomeProb π ≠ 0) :
    M.IsOutcomeOptimal π ↔ M.outcomeCFIM π = M.outcomeQFIM π := by
  rw [IsOutcomeOptimal, ite_eq_left h]

/-- Null outcome optimality characterization. -/
theorem isOutcomeOptimal_iff_of_prob_eq_zero (M : MetrologyModel d r s)
    {π : EuclideanSpace ℂ (Fin d)} (h : M.outcomeProb π = 0) :
    M.IsOutcomeOptimal π ↔
      ∃ u : Fin r → ℂ, ∀ i : Fin s, ∃ c : ℝ, ∀ a : Fin r,
        braKet (M.eigvec a) (M.sld i) π = (c : ℂ) * u a := by
  rw [IsOutcomeOptimal, ite_eq_right (not_not.mpr h)]

/-- Explicit characterization of `SatisfiesPCC`. -/
theorem satisfiesPCC_iff (M : MetrologyModel d r s) :
    M.SatisfiesPCC ↔ ∀ (i j : Fin s) (a b : Fin r),
      braKet (M.eigvec a) (matComm (M.sld i) (M.sld j)) (M.eigvec b) = 0 :=
  Iff.rfl

/-- Explicit characterization of `IsCanonicalSLD`. -/
theorem isCanonicalSLD_iff (M : MetrologyModel d r s) :
    M.IsCanonicalSLD ↔ ∀ i : Fin s, M.sldKK i = 0 :=
  Iff.rfl

/-- Explicit characterization of `IsOptimalRankOnePOVM`. -/
theorem isOptimalRankOnePOVM_iff {Ω : Type*} [Fintype Ω] (M : MetrologyModel d r s)
    (P : RankOnePOVM Ω d) :
    M.IsOptimalRankOnePOVM P ↔ ∀ ω : Ω, M.IsOutcomeOptimal (P.vec ω) :=
  Iff.rfl

/-- Explicit characterization of `IsQCRBSaturable`. -/
theorem isQCRBSaturable_iff (M : MetrologyModel d r s) :
    M.IsQCRBSaturable ↔ ∃ (k : ℕ) (P : RankOnePOVM (Fin k) d), M.IsOptimalRankOnePOVM P :=
  Iff.rfl

/-- Explicit characterization of `IsProjectivelySaturable`. -/
theorem isProjectivelySaturable_iff (M : MetrologyModel d r s) :
    M.IsProjectivelySaturable ↔
      ∃ b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)),
        M.IsOptimalRankOnePOVM (RankOnePOVM.ofOrthonormalBasis b) :=
  Iff.rfl

/-- Dimension identity `dim_ℝ(𝒱) + dim_ℝ(𝒱_⊥) = d²`. -/
theorem finrank_hollowSubspace_add_hollowOrtho (M : MetrologyModel d r s) :
    Module.finrank ℝ M.hollowSubspace + Module.finrank ℝ M.hollowOrtho = d ^ 2 := by
  rw [hollowOrtho, Submodule.finrank_add_finrank_orthogonal, TauCeti.finrank_hermitianMatrix]

/-- Equation lemma for `hollowDimN`. -/
theorem hollowDimN_eq (M : MetrologyModel d r s) :
    M.hollowDimN = Module.finrank ℝ M.hollowOrtho - 1 := by
  rfl

/-- `supportProj` equals the sum of diagonal basis operators `σ_{aa}^{(z)}`. -/
theorem supportProj_eq_sum_sigmaBasis_diag (M : MetrologyModel d r s) :
    M.supportProj = ∑ a : Fin r, M.sigmaBasis (.diag a) := by
  rw [supportProj]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [sigmaBasis, outerProd, ketBra_self]

/-- Support-kernel block commutator identity (`arXiv:2601.21801`, Eq. (S22)):
`[σ^{(β)}, L_i] = [σ^{(β)}, L_i^{ss}] + (σ^{(β)} L_i^{sk} - L_i^{ks} σ^{(β)})`. -/
theorem mAntiHerm_block_decomp (M : MetrologyModel d r s) (i : Fin s) (β : SupportBasisIdx r) :
    M.mAntiHerm i β =
      matComm (M.sigmaBasis β) (M.sldSS i) +
        (M.sigmaBasis β * M.sldSK i - M.sldKS i * M.sigmaBasis β) := by
  rw [mAntiHerm, matComm, matComm]
  conv_lhs => rw [M.sld_block_decomp i]
  have h1 : M.sigmaBasis β * M.sldKS i = 0 := by
    rw [sldKS, ← Matrix.mul_assoc, ← Matrix.mul_assoc, M.sigmaBasis_mul_kernelProj,
      Matrix.zero_mul, Matrix.zero_mul]
  have h2 : M.sigmaBasis β * M.sldKK i = 0 := by
    rw [sldKK, ← Matrix.mul_assoc, ← Matrix.mul_assoc, M.sigmaBasis_mul_kernelProj,
      Matrix.zero_mul, Matrix.zero_mul]
  have h3 : M.sldSK i * M.sigmaBasis β = 0 := by
    rw [sldSK, Matrix.mul_assoc, M.kernelProj_mul_sigmaBasis, Matrix.mul_zero]
  have h4 : M.sldKK i * M.sigmaBasis β = 0 := by
    rw [sldKK, Matrix.mul_assoc, M.kernelProj_mul_sigmaBasis, Matrix.mul_zero]
  simp only [mul_add, add_mul, h1, h2, h3, h4, add_zero]
  abel

/-- `sigmaBasis` evaluated on diagonal index `a`. -/
@[simp] theorem sigmaBasis_diag (M : MetrologyModel d r s) (a : Fin r) :
    M.sigmaBasis (.diag a) = ketBra (M.eigvec a) (M.eigvec a) := by
  rfl

/-- `sigmaBasis` evaluated on symmetric index `a < b`. -/
@[simp] theorem sigmaBasis_sym (M : MetrologyModel d r s) {a b : Fin r} (h : a < b) :
    M.sigmaBasis (.sym a b h) =
      ketBra (M.eigvec a) (M.eigvec b) + ketBra (M.eigvec b) (M.eigvec a) := by
  rfl

/-- `sigmaBasis` evaluated on antisymmetric index `a < b`. -/
@[simp] theorem sigmaBasis_antisym (M : MetrologyModel d r s) {a b : Fin r} (h : a < b) :
    M.sigmaBasis (.antisym a b h) =
      (-Complex.I) • (ketBra (M.eigvec a) (M.eigvec b) - ketBra (M.eigvec b) (M.eigvec a)) := by
  rfl

/-- `mAntiHerm` equals `[σ^{(β)}, L_i]`. -/
theorem mAntiHerm_eq_matComm (M : MetrologyModel d r s) (i : Fin s) (β : SupportBasisIdx r) :
    M.mAntiHerm i β = matComm (M.sigmaBasis β) (M.sld i) := by
  rfl

/-- `densityMatrix` equals `∑ a, p_a |ψ_a⟩⟨ψ_a|`. -/
theorem densityMatrix_eq_sum (M : MetrologyModel d r s) :
    M.densityMatrix = ∑ a : Fin r, (M.prob a : ℂ) • Cslib.Quantum.pureState (M.eigvec a) := by
  rfl

/-- `wAntiHerm` equals `L_i σ^{(β)} L_j - L_j σ^{(β)} L_i`. -/
theorem wAntiHerm_eq_sub (M : MetrologyModel d r s) (i j : Fin s) (β : SupportBasisIdx r) :
    M.wAntiHerm i j β =
      M.sld i * M.sigmaBasis β * M.sld j - M.sld j * M.sigmaBasis β * M.sld i := by
  rfl

/-- `hollowSubspace` is spanned by all `wHerm i j β` and `mHerm i β`. -/
theorem hollowSubspace_eq_span (M : MetrologyModel d r s) :
    M.hollowSubspace = Submodule.span ℝ
      ((Set.range fun p : Fin s × Fin s × SupportBasisIdx r ↦ M.wHerm p.1 p.2.1 p.2.2) ∪
       (Set.range fun p : Fin s × SupportBasisIdx r ↦ M.mHerm p.1 p.2)) := by
  rfl

/-- `supportProj` equals `∑ a, |ψ_a⟩⟨ψ_a|`. -/
theorem supportProj_eq_sum (M : MetrologyModel d r s) :
    M.supportProj = ∑ a : Fin r, Cslib.Quantum.pureState (M.eigvec a) := by
  rfl

/-- `kernelProj` equals `1 - supportProj`. -/
theorem kernelProj_eq_one_sub (M : MetrologyModel d r s) :
    M.kernelProj = 1 - M.supportProj := by
  rfl

/-- `sldSS` equals `Π_s L_i Π_s`. -/
theorem sldSS_eq_mul (M : MetrologyModel d r s) (i : Fin s) :
    M.sldSS i = M.supportProj * M.sld i * M.supportProj := by
  rfl

/-- `sldSK` equals `Π_s L_i Π_k`. -/
theorem sldSK_eq_mul (M : MetrologyModel d r s) (i : Fin s) :
    M.sldSK i = M.supportProj * M.sld i * M.kernelProj := by
  rfl

/-- `sldKS` equals `Π_k L_i Π_s`. -/
theorem sldKS_eq_mul (M : MetrologyModel d r s) (i : Fin s) :
    M.sldKS i = M.kernelProj * M.sld i * M.supportProj := by
  rfl

/-- `sldKK` equals `Π_k L_i Π_k`. -/
theorem sldKK_eq_mul (M : MetrologyModel d r s) (i : Fin s) :
    M.sldKK i = M.kernelProj * M.sld i * M.kernelProj := by
  rfl

/-- `outerProd a b` equals `|ψ_a⟩⟨ψ_b|`. -/
theorem outerProd_eq_ketBra (M : MetrologyModel d r s) (a b : Fin r) :
    M.outerProd a b = ketBra (M.eigvec a) (M.eigvec b) := by
  rfl

/-- `mOp i a b` equals `[L_i, P_{ab}]`. -/
theorem mOp_eq_matComm (M : MetrologyModel d r s) (i : Fin s) (a b : Fin r) :
    M.mOp i a b = matComm (M.sld i) (M.outerProd a b) := by
  rfl

/-- `wOp i j a b` equals `L_i P_{ab} L_j - L_j P_{ab} L_i`. -/
theorem wOp_eq_sub (M : MetrologyModel d r s) (i j : Fin s) (a b : Fin r) :
    M.wOp i j a b =
      M.sld i * M.outerProd a b * M.sld j - M.sld j * M.outerProd a b * M.sld i := by
  rfl

/-- `hollowSubspace` is spanned by `{wHerm i j β}` with `i < j` together with `{mHerm i β}`. -/
theorem hollowSubspace_eq_span_lt (M : MetrologyModel d r s) :
    M.hollowSubspace = Submodule.span ℝ
      ((Set.range fun p : {q : Fin s × Fin s // q.1 < q.2} × SupportBasisIdx r ↦
          M.wHerm p.1.1.1 p.1.1.2 p.2) ∪
       (Set.range fun p : Fin s × SupportBasisIdx r ↦ M.mHerm p.1 p.2)) := by
  apply le_antisymm
  · rw [hollowSubspace, Submodule.span_le]
    rintro X (⟨⟨i, j, β⟩, rfl⟩ | ⟨⟨i, β⟩, rfl⟩)
    · dsimp only
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact Submodule.subset_span (Or.inl ⟨(⟨(i, j), hij⟩, β), rfl⟩)
      · rw [wHerm_self]; exact Submodule.zero_mem _
      · rw [M.wHerm_swap i j β]
        exact Submodule.neg_mem _ (Submodule.subset_span (Or.inl ⟨(⟨(j, i), hji⟩, β), rfl⟩))
    · exact Submodule.subset_span (Or.inr ⟨(i, β), rfl⟩)
  · rw [Submodule.span_le]
    rintro X (⟨⟨⟨⟨i, j⟩, _⟩, β⟩, rfl⟩ | ⟨⟨i, β⟩, rfl⟩)
    · exact M.wHerm_mem_hollowSubspace i j β
    · exact M.mHerm_mem_hollowSubspace i β

end MetrologyModel

end Papers.arxiv_2601_21801
