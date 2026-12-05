module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Levin, "The Levin Method for the
   Summation of One-dimensional and Multidimensional Infinite Series", arXiv:2609.06152,
   https://arxiv.org/abs/2609.06152. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import PaperLib.NumericalAnalysis.LinearAlgebra.SketchedLeastSquares
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2609_06152.SeriesFunctionalEq
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power

import PaperLib.Analysis.Matrix.HadamardProduct
import PaperLib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Tal–Ezer Basis, Kronecker Least Squares, and Spectral Condition Numbers

Tal–Ezer mapped Chebyshev basis functions, tensor-product collocation and oversampled
least-squares formulations in 2D and 3D, two-step and three-step 1D least-squares reductions via
`Matrix.pinv`, and exact multiplicativity of the spectral norm, minimum singular value, and
rectangular spectral condition number under Kronecker products and `Matrix.kroneckerPower` under
standard Lean axioms. Formalizes Subsections 4.3 (`\label{2Dfunctional}`--`\label{2Dcond}`) and
4.5 (`\label{3Dfunctional}`--`\label{3Dcond}`) of David Levin, `arXiv:2609.06152`.
-/

public section

namespace Papers.arxiv_2609_06152

open Finset Function Matrix
open Complex (exp I)
open scoped ComplexOrder Kronecker InnerProductSpace

/-! ## Tal–Ezer Mapped Chebyshev Basis & Tensor-Product Approximations -/

/-- The Kosloff–Tal–Ezer mapping parameter `p = 2 arctan(ε^{1/n})`. -/
noncomputable def talEzerParam (ε : ℝ) (n : ℕ) : ℝ :=
  2 * Real.arctan (ε ^ ((1 : ℝ) / (n : ℝ)))

/-- Unapplied definitional equation for `talEzerParam`. -/
theorem talEzerParam_def :
    talEzerParam = fun (ε : ℝ) (n : ℕ) ↦ 2 * Real.arctan (ε ^ ((1 : ℝ) / (n : ℝ))) := by rfl

/-- Pointwise evaluation of `talEzerParam`. -/
@[simp, grind =] theorem talEzerParam_apply (ε : ℝ) (n : ℕ) :
    talEzerParam ε n = 2 * Real.arctan (ε ^ (n : ℝ)⁻¹) := by
  rw [talEzerParam_def]; dsimp only; rw [one_div]

/-- The Kosloff–Tal–Ezer coordinate mapping `sin(p (2x - 1)) / sin p` from `[0, 1]` to `[-1, 1]`. -/
noncomputable def talEzerMap (p x : ℝ) : ℝ :=
  Real.sin (p * (2 * x - 1)) / Real.sin p

/-- Unapplied definitional equation for `talEzerMap`. -/
theorem talEzerMap_def :
    talEzerMap = fun p x : ℝ ↦ Real.sin (p * (2 * x - 1)) / Real.sin p := by rfl

/-- Pointwise evaluation of `talEzerMap`. -/
@[simp, grind =] theorem talEzerMap_apply (p x : ℝ) :
    talEzerMap p x = Real.sin (p * (2 * x - 1)) / Real.sin p := by rfl

/-- The Tal–Ezer mapped Chebyshev basis function `φ_k(x) = T_k(sin(p(2x - 1)) / sin p)`. -/
noncomputable def talEzerBasis (p : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (Polynomial.Chebyshev.T ℝ k).eval (talEzerMap p x)

/-- Unapplied definitional equation for `talEzerBasis`. -/
theorem talEzerBasis_def :
    talEzerBasis = fun (p : ℝ) (k : ℕ) (x : ℝ) ↦
      (Polynomial.Chebyshev.T ℝ k).eval (talEzerMap p x) := by rfl

/-- Pointwise evaluation of `talEzerBasis`. -/
@[simp, grind =] theorem talEzerBasis_apply (p : ℝ) (k : ℕ) (x : ℝ) :
    talEzerBasis p k x = (Polynomial.Chebyshev.T ℝ k).eval (talEzerMap p x) := by rfl

/-- For `0 < ε`, `talEzerParam ε n` lies strictly in `(0, π)`. -/
theorem talEzerParam_mem_Ioo {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    talEzerParam ε n ∈ Set.Ioo 0 Real.pi := by
  rw [talEzerParam_apply]
  have hr : 0 < ε ^ (n : ℝ)⁻¹ := Real.rpow_pos_of_pos hε _
  have ha0 : 0 < Real.arctan (ε ^ (n : ℝ)⁻¹) := Real.arctan_pos.mpr hr
  have ha1 : Real.arctan (ε ^ (n : ℝ)⁻¹) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  exact ⟨by linarith, by linarith⟩

/-- For `0 < ε ≤ 1`, `talEzerParam ε n` lies in `(0, π / 2]`. -/
theorem talEzerParam_mem_Ioc_pi_div_two {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (n : ℕ) :
    talEzerParam ε n ∈ Set.Ioc 0 (Real.pi / 2) := by
  rw [talEzerParam_apply]
  have hr₀ : 0 < ε ^ (n : ℝ)⁻¹ := Real.rpow_pos_of_pos hε₀ _
  have hr₁ : ε ^ (n : ℝ)⁻¹ ≤ 1 := Real.rpow_le_one hε₀.le hε₁ (inv_nonneg.mpr (Nat.cast_nonneg n))
  have ha0 : 0 < Real.arctan (ε ^ (n : ℝ)⁻¹) := Real.arctan_pos.mpr hr₀
  have ha1 : Real.arctan (ε ^ (n : ℝ)⁻¹) ≤ Real.pi / 4 := by
    rw [← Real.arctan_one]
    exact Real.arctan_mono hr₁
  exact ⟨by linarith, by linarith⟩

/-- For `0 < ε < 1` and `0 < n`, `talEzerParam ε n` lies strictly in `(0, π / 2)`. -/
theorem talEzerParam_mem_Ioo_pi_div_two {ε : ℝ} {n : ℕ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hn : 0 < n) : talEzerParam ε n ∈ Set.Ioo 0 (Real.pi / 2) := by
  rw [talEzerParam_apply]
  have hni : 0 < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn)
  have hr₀ : 0 < ε ^ (n : ℝ)⁻¹ := Real.rpow_pos_of_pos hε₀ _
  have hr₁ : ε ^ (n : ℝ)⁻¹ < 1 := Real.rpow_lt_one hε₀.le hε₁ hni
  have ha0 : 0 < Real.arctan (ε ^ (n : ℝ)⁻¹) := Real.arctan_pos.mpr hr₀
  have ha1 : Real.arctan (ε ^ (n : ℝ)⁻¹) < Real.pi / 4 := by
    rw [← Real.arctan_one]
    exact Real.arctan_strictMono hr₁
  exact ⟨by linarith, by linarith⟩

/-- Left endpoint value `talEzerMap p 0 = -1` when `sin p ≠ 0`. -/
theorem talEzerMap_zero {p : ℝ} (hp : Real.sin p ≠ 0) : talEzerMap p 0 = -1 := by
  rw [talEzerMap_apply, show p * (2 * (0 : ℝ) - 1) = -p by ring, Real.sin_neg, neg_div,
    div_self hp]

/-- Right endpoint value `talEzerMap p 1 = 1` when `sin p ≠ 0`. -/
theorem talEzerMap_one {p : ℝ} (hp : Real.sin p ≠ 0) : talEzerMap p 1 = 1 := by
  rw [talEzerMap_apply, show p * (2 * (1 : ℝ) - 1) = p by ring, div_self hp]

/-- Midpoint value `talEzerMap p (1 / 2) = 0`. -/
theorem talEzerMap_half (p : ℝ) : talEzerMap p (1 / 2) = 0 := by
  rw [talEzerMap_apply, show p * (2 * (1 / 2 : ℝ) - 1) = 0 by ring, Real.sin_zero, zero_div]

/-- For `p ∈ (0, π / 2]`, `talEzerMap p` maps `[0, 1]` into `[-1, 1]`. -/
theorem talEzerMap_mem_Icc {p : ℝ} (hp : p ∈ Set.Ioc 0 (Real.pi / 2)) {x : ℝ}
    (hx : x ∈ Set.Icc 0 1) : talEzerMap p x ∈ Set.Icc (-1) 1 := by
  have hsp : 0 < Real.sin p :=
    Real.sin_pos_of_pos_of_lt_pi hp.1 (by linarith [hp.2, Real.pi_pos])
  have harg : p * (2 * x - 1) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by nlinarith [hp.1, hp.2, hx.1], by nlinarith [hp.1, hp.2, hx.2]⟩
  have hp_mem : p ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hp.1, Real.pi_pos], hp.2⟩
  have hnp_mem : -p ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hp.2], by linarith [hp.1, Real.pi_pos]⟩
  have hlo : -Real.sin p ≤ Real.sin (p * (2 * x - 1)) := by
    rw [← Real.sin_neg]
    exact Real.strictMonoOn_sin.monotoneOn hnp_mem harg (by nlinarith [hp.1, hx.1])
  have hhi : Real.sin (p * (2 * x - 1)) ≤ Real.sin p :=
    Real.strictMonoOn_sin.monotoneOn harg hp_mem (by nlinarith [hp.1, hx.2])
  rw [talEzerMap_apply]
  exact ⟨(le_div_iff₀ hsp).mpr (by linarith), (div_le_iff₀ hsp).mpr (by linarith)⟩

/-- `Set.MapsTo` form of `talEzerMap_mem_Icc` for `p ∈ (0, π / 2]`. -/
theorem talEzerMap_mapsTo_Icc {p : ℝ} (hp : p ∈ Set.Ioc 0 (Real.pi / 2)) :
    Set.MapsTo (talEzerMap p) (Set.Icc 0 1) (Set.Icc (-1) 1) :=
  fun _ hx ↦ talEzerMap_mem_Icc hp hx

/-- For `p ∈ (0, π / 2]`, `talEzerMap p` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_talEzerMap {p : ℝ} (hp : p ∈ Set.Ioc 0 (Real.pi / 2)) :
    StrictMonoOn (talEzerMap p) (Set.Icc 0 1) := by
  have hsp : 0 < Real.sin p :=
    Real.sin_pos_of_pos_of_lt_pi hp.1 (by linarith [hp.2, Real.pi_pos])
  intro x hx y hy hxy
  rw [talEzerMap_apply, talEzerMap_apply]
  exact div_lt_div_of_pos_right (Real.strictMonoOn_sin
    ⟨by nlinarith [hp.1, hp.2, hx.1], by nlinarith [hp.1, hp.2, hx.2]⟩
    ⟨by nlinarith [hp.1, hp.2, hy.1], by nlinarith [hp.1, hp.2, hy.2]⟩
    (by nlinarith [hp.1, hxy])) hsp

/-- For `p ∈ (0, π / 2]` and `x ∈ [0, 1]`, `talEzerBasis p k x ∈ [-1, 1]`. -/
theorem talEzerBasis_mem_Icc {p : ℝ} (hp : p ∈ Set.Ioc 0 (Real.pi / 2)) (k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc 0 1) : talEzerBasis p k x ∈ Set.Icc (-1) 1 := by
  rw [talEzerBasis_apply]
  exact Polynomial.Chebyshev.eval_T_real_mem_Icc k (talEzerMap_mem_Icc hp hx)

/-- Uniform bound `|talEzerBasis p k x| ≤ 1` on `[0, 1]` when `p ∈ (0, π / 2]`. -/
theorem abs_talEzerBasis_le_one {p : ℝ} (hp : p ∈ Set.Ioc 0 (Real.pi / 2)) (k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc 0 1) : |talEzerBasis p k x| ≤ 1 :=
  abs_le.mpr (talEzerBasis_mem_Icc hp k hx)

/-- Two-dimensional tensor-product approximation `u_n(s, t) = ∑_{j,k} C_{jk} φ_j(s) φ_k(t)`. -/
def tensorApprox2D {n : ℕ} (φ : ℕ → ℝ → ℂ) (C : Matrix (Fin n) (Fin n) ℂ) (s t : ℝ) : ℂ :=
  ∑ j : Fin n, ∑ k : Fin n, C j k * φ j s * φ k t

/-- Unapplied definitional equation for `tensorApprox2D`. -/
theorem tensorApprox2D_def {n : ℕ} (φ : ℕ → ℝ → ℂ) (C : Matrix (Fin n) (Fin n) ℂ) :
    tensorApprox2D φ C = fun s t ↦ ∑ j : Fin n, ∑ k : Fin n, C j k * φ j s * φ k t := by rfl

/-- Pointwise evaluation of `tensorApprox2D`. -/
@[simp, grind =] theorem tensorApprox2D_apply {n : ℕ} (φ : ℕ → ℝ → ℂ)
    (C : Matrix (Fin n) (Fin n) ℂ) (s t : ℝ) :
    tensorApprox2D φ C s t = ∑ j : Fin n, ∑ k : Fin n, C j k * φ j s * φ k t := by rfl

/-- Three-dimensional tensor-product approximation
`u_n(s, t, r) = ∑_{j,k,l} a_{jkl} φ_j(s) φ_k(t) φ_l(r)`. -/
def tensorApprox3D {n : ℕ} (φ : ℕ → ℝ → ℂ) (a : Fin n → Fin n → Fin n → ℂ) (s t r : ℝ) : ℂ :=
  ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, a j k l * φ j s * φ k t * φ l r

/-- Unapplied definitional equation for `tensorApprox3D`. -/
theorem tensorApprox3D_def {n : ℕ} (φ : ℕ → ℝ → ℂ) (a : Fin n → Fin n → Fin n → ℂ) :
    tensorApprox3D φ a = fun s t r ↦
      ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, a j k l * φ j s * φ k t * φ l r := by rfl

/-- Pointwise evaluation of `tensorApprox3D`. -/
@[simp, grind =] theorem tensorApprox3D_apply {n : ℕ} (φ : ℕ → ℝ → ℂ)
    (a : Fin n → Fin n → Fin n → ℂ) (s t r : ℝ) :
    tensorApprox3D φ a s t r =
      ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, a j k l * φ j s * φ k t * φ l r := by rfl

/-! ## 1D Collocation Matrix & 2D/3D Tensor-Product Least-Squares Operators -/

/-- Unshifted 1D basis evaluation matrix `Φ_{jk} = φ_k(x_j)`. -/
def levinBasisMat {m n : ℕ} (φ : ℕ → ℝ → ℂ) (x : Fin m → ℝ) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun (j : Fin m) (k : Fin n) ↦ φ k (x j)

/-- Unapplied definitional equation for `levinBasisMat`. -/
theorem levinBasisMat_def {m n : ℕ} (φ : ℕ → ℝ → ℂ) (x : Fin m → ℝ) :
    (levinBasisMat φ x : Matrix (Fin m) (Fin n) ℂ) =
      Matrix.of fun (j : Fin m) (k : Fin n) ↦ φ k (x j) := by rfl

/-- Entrywise evaluation of `levinBasisMat`. -/
@[simp, grind =] theorem levinBasisMat_apply {m n : ℕ} (φ : ℕ → ℝ → ℂ) (x : Fin m → ℝ)
    (j : Fin m) (k : Fin n) : (levinBasisMat φ x : Matrix (Fin m) (Fin n) ℂ) j k = φ k (x j) := by
  rfl

/-- Möbius-shifted 1D basis evaluation matrix `(Φ_T)_{jk} = φ_k(T(x_j))`. -/
noncomputable def levinShiftedBasisMat {m n : ℕ} (φ : ℕ → ℝ → ℂ) (x : Fin m → ℝ) :
    Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun (j : Fin m) (k : Fin n) ↦ φ k (levinT (x j))

/-- Unapplied definitional equation for `levinShiftedBasisMat`. -/
theorem levinShiftedBasisMat_def {m n : ℕ} (φ : ℕ → ℝ → ℂ) (x : Fin m → ℝ) :
    (levinShiftedBasisMat φ x : Matrix (Fin m) (Fin n) ℂ) =
      Matrix.of fun (j : Fin m) (k : Fin n) ↦ φ k (levinT (x j)) := by rfl

/-- Entrywise evaluation of `levinShiftedBasisMat`. -/
@[simp, grind =] theorem levinShiftedBasisMat_apply {m n : ℕ} (φ : ℕ → ℝ → ℂ) (x : Fin m → ℝ)
    (j : Fin m) (k : Fin n) :
    (levinShiftedBasisMat φ x : Matrix (Fin m) (Fin n) ℂ) j k = φ k (levinT (x j)) := by rfl

/-- One-dimensional Levin difference collocation matrix `D = z Φ_T - Φ`. -/
noncomputable def levinDiffMat {m n : ℕ} (z : ℂ) (φ : ℕ → ℝ → ℂ) (x : Fin m → ℝ) :
    Matrix (Fin m) (Fin n) ℂ :=
  z • levinShiftedBasisMat φ x - levinBasisMat φ x

/-- Unapplied definitional equation for `levinDiffMat`. -/
theorem levinDiffMat_def {m n : ℕ} (z : ℂ) (φ : ℕ → ℝ → ℂ) (x : Fin m → ℝ) :
    (levinDiffMat z φ x : Matrix (Fin m) (Fin n) ℂ) =
      z • levinShiftedBasisMat φ x - levinBasisMat φ x := by rfl

/-- Entrywise evaluation of `levinDiffMat`. -/
@[simp, grind =] theorem levinDiffMat_apply {m n : ℕ} (z : ℂ) (φ : ℕ → ℝ → ℂ) (x : Fin m → ℝ)
    (j : Fin m) (k : Fin n) :
    (levinDiffMat z φ x : Matrix (Fin m) (Fin n) ℂ) j k = z * φ k (levinT (x j)) - φ k (x j) := by
  rw [levinDiffMat_def]; simp

/-- First-coordinate 2D linear-phase difference operator
`(L₁ u)(s, t) = z u(T(s), t) - u(s, t)`. -/
noncomputable def levin2DStep1 (z : ℂ) (u : ℝ → ℝ → ℂ) (s t : ℝ) : ℂ :=
  z * u (levinT s) t - u s t

/-- Unapplied definitional equation for `levin2DStep1`. -/
theorem levin2DStep1_def (z : ℂ) (u : ℝ → ℝ → ℂ) :
    levin2DStep1 z u = fun s t ↦ z * u (levinT s) t - u s t := by rfl

/-- Pointwise evaluation of `levin2DStep1`. -/
@[simp, grind =] theorem levin2DStep1_apply (z : ℂ) (u : ℝ → ℝ → ℂ) (s t : ℝ) :
    levin2DStep1 z u s t = z * u (levinT s) t - u s t := by rfl

/-- Second-coordinate 2D linear-phase difference operator
`(L₂ u)(s, t) = z u(s, T(t)) - u(s, t)`. -/
noncomputable def levin2DStep2 (z : ℂ) (u : ℝ → ℝ → ℂ) (s t : ℝ) : ℂ :=
  z * u s (levinT t) - u s t

/-- Unapplied definitional equation for `levin2DStep2`. -/
theorem levin2DStep2_def (z : ℂ) (u : ℝ → ℝ → ℂ) :
    levin2DStep2 z u = fun s t ↦ z * u s (levinT t) - u s t := by rfl

/-- Pointwise evaluation of `levin2DStep2`. -/
@[simp, grind =] theorem levin2DStep2_apply (z : ℂ) (u : ℝ → ℝ → ℂ) (s t : ℝ) :
    levin2DStep2 z u s t = z * u s (levinT t) - u s t := by rfl

/-- Applying the factorized 2D operator `L₁ L₂` to `tensorApprox2D φ C` at `(x i, y j)` equals
`(D₁ * C * D₂ᵀ) i j`. -/
theorem levin2DStep1_levin2DStep2_tensorApprox2D {m₁ m₂ n : ℕ} (z₁ z₂ : ℂ) (φ : ℕ → ℝ → ℂ)
    (C : Matrix (Fin n) (Fin n) ℂ) (x : Fin m₁ → ℝ) (y : Fin m₂ → ℝ) (i : Fin m₁) (j : Fin m₂) :
    levin2DStep1 z₁ (levin2DStep2 z₂ (tensorApprox2D φ C)) (x i) (y j) =
      (levinDiffMat (n := n) z₁ φ x * C * (levinDiffMat (n := n) z₂ φ y)ᵀ) i j := by
  have hmid : (levinDiffMat (n := n) z₁ φ x * C * (levinDiffMat (n := n) z₂ φ y)ᵀ) i j =
      ∑ k : Fin n, ∑ q : Fin n, C k q *
        (z₁ * φ k (levinT (x i)) - φ k (x i)) * (z₂ * φ q (levinT (y j)) - φ q (y j)) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, levinDiffMat_apply, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun k _ ↦ sum_congr rfl fun q _ ↦ by ring
  rw [hmid]
  simp only [levin2DStep1_apply, levin2DStep2_apply, tensorApprox2D_apply]
  simp_rw [mul_sub, sub_mul, sum_sub_distrib, mul_sum]
  have hterm (a b : ℂ) (f g : Fin n → ℂ) :
      (∑ k : Fin n, ∑ q : Fin n, a * (b * (C k q * f k * g q))) =
        ∑ k : Fin n, ∑ q : Fin n, C k q * (a * f k) * (b * g q) :=
    sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  have hterm1 (a : ℂ) (f g : Fin n → ℂ) :
      (∑ k : Fin n, ∑ q : Fin n, a * (C k q * f k * g q)) =
        ∑ k : Fin n, ∑ q : Fin n, C k q * (a * f k) * g q :=
    sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  have hterm2 (b : ℂ) (f g : Fin n → ℂ) :
      (∑ k : Fin n, ∑ q : Fin n, b * (C k q * f k * g q)) =
        ∑ k : Fin n, ∑ q : Fin n, C k q * f k * (b * g q) :=
    sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  rw [hterm, hterm1, hterm2]
  ring

/-- Symmetric 2D collocation identity: `(L₁ L₂ u_n)(x_i, x_j) = (D C Dᵀ)_{ij}` for
`D = levinDiffMat z φ x`. -/
theorem levin2DStep_self_tensorApprox2D {m n : ℕ} (z : ℂ) (φ : ℕ → ℝ → ℂ)
    (C : Matrix (Fin n) (Fin n) ℂ) (x : Fin m → ℝ) (i j : Fin m) :
    levin2DStep1 z (levin2DStep2 z (tensorApprox2D φ C)) (x i) (x j) =
      (levinDiffMat (n := n) z φ x * C * (levinDiffMat (n := n) z φ x)ᵀ) i j :=
  levin2DStep1_levin2DStep2_tensorApprox2D z z φ C x x i j

/-- Connection with `levin2DLHS` from `SeriesFunctionalEq` for linear phase `θ₁ s + θ₂ t` away
from `{1}`. -/
theorem levin2DLHS_tensorApprox2D_at_grid {m₁ m₂ n : ℕ} (θ₁ θ₂ : ℝ) (φ : ℕ → ℝ → ℂ)
    (C : Matrix (Fin n) (Fin n) ℂ) (x : Fin m₁ → ℝ) (y : Fin m₂ → ℝ) {i : Fin m₁} {j : Fin m₂}
    (hx : x i ≠ 1) (hy : y j ≠ 1) :
    levin2DLHS (fun p ↦ θ₁ * p.1 + θ₂ * p.2) (uncurry (tensorApprox2D φ C)) (x i) (y j) =
      (levinDiffMat (n := n) (exp (I * (θ₁ : ℂ))) φ x * C *
        (levinDiffMat (n := n) (exp (I * (θ₂ : ℂ))) φ y)ᵀ) i j := by
  rw [← levin2DLHS_linearPhase θ₁ θ₂ (uncurry (tensorApprox2D φ C)) hx hy]
  exact levin2DStep1_levin2DStep2_tensorApprox2D _ _ φ C x y i j

/-- Entrywise Kronecker vectorization identity
`((D₁ ⊗ₖ D₂) *ᵥ uncurry C) (i, j) = (D₁ * C * D₂ᵀ) i j`. -/
theorem kronecker_mulVec_uncurry_apply {m₁ n₁ m₂ n₂ R : Type*} [Fintype n₁] [Fintype n₂]
    [CommSemiring R] (D₁ : Matrix m₁ n₁ R) (D₂ : Matrix m₂ n₂ R) (C : Matrix n₁ n₂ R)
    (i : m₁) (j : m₂) :
    ((D₁ ⊗ₖ D₂) *ᵥ uncurry C) (i, j) = (D₁ * C * D₂ᵀ) i j := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, Matrix.mul_apply,
    transpose_apply, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun p₂ _ ↦ sum_congr rfl fun p₁ _ ↦ by dsimp only [uncurry]; ring

/-- Functional Kronecker vectorization identity
`(D₁ ⊗ₖ D₂) *ᵥ uncurry C = uncurry (D₁ * C * D₂ᵀ)`. -/
theorem kronecker_mulVec_uncurry {m₁ n₁ m₂ n₂ R : Type*} [Fintype n₁] [Fintype n₂]
    [CommSemiring R] (D₁ : Matrix m₁ n₁ R) (D₂ : Matrix m₂ n₂ R) (C : Matrix n₁ n₂ R) :
    (D₁ ⊗ₖ D₂) *ᵥ uncurry C = uncurry (D₁ * C * D₂ᵀ) := by
  ext ⟨i, j⟩
  exact kronecker_mulVec_uncurry_apply D₁ D₂ C i j

/-! ## Frobenius Norm Equivalence & Two-Step / Three-Step Least-Squares Reductions -/

section FrobeniusEquivalence
open scoped Matrix.Norms.Frobenius

/-- The Euclidean `ℓ²` norm of `uncurry M` equals the Frobenius norm `‖M‖`. -/
theorem norm_toLp_uncurry_eq_frobenius {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (M : Matrix m n 𝕜) :
    ‖WithLp.toLp 2 (uncurry M)‖ = ‖M‖ := by
  rw [EuclideanSpace.norm_eq, frobenius_norm_def, ← Real.sqrt_eq_rpow]
  congr 1
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by rw [Real.rpow_two]; rfl

/-- Equivalence between the vectorized Kronecker Euclidean residual and the matrix Frobenius
residual `‖D₁ * C * D₂ᵀ - G‖`. -/
theorem norm_kronecker_mulVec_sub_eq_frobenius {m₁ n₁ m₂ n₂ 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    (D₁ : Matrix m₁ n₁ 𝕜) (D₂ : Matrix m₂ n₂ 𝕜) (C : Matrix n₁ n₂ 𝕜) (G : Matrix m₁ m₂ 𝕜) :
    ‖WithLp.toLp 2 ((D₁ ⊗ₖ D₂) *ᵥ uncurry C - uncurry G)‖ = ‖D₁ * C * D₂ᵀ - G‖ := by
  have hsub : (D₁ ⊗ₖ D₂) *ᵥ uncurry C - uncurry G = uncurry (D₁ * C * D₂ᵀ - G) := by
    rw [kronecker_mulVec_uncurry]
    ext ⟨i, j⟩
    rfl
  rw [hsub, norm_toLp_uncurry_eq_frobenius]

/-- Equivalence between the 2D Kronecker least-squares objective `‖(D ⊗ₖ D) vec(C) - vec(G)‖₂`
and the Frobenius objective `‖D C Dᵀ - G‖_F`. -/
theorem norm_kronecker_self_mulVec_sub_eq_frobenius {m n 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] (D : Matrix m n 𝕜) (C : Matrix n n 𝕜) (G : Matrix m m 𝕜) :
    ‖WithLp.toLp 2 ((D ⊗ₖ D) *ᵥ uncurry C - uncurry G)‖ = ‖D * C * Dᵀ - G‖ :=
  norm_kronecker_mulVec_sub_eq_frobenius D D C G

end FrobeniusEquivalence

private theorem ofLp_toEuclideanLin {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) : (A.toEuclideanLin x).ofLp = A *ᵥ x.ofLp := rfl

private theorem injective_mulVec_of_toEuclideanLin {m n 𝕜 : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {A : Matrix m n 𝕜}
    (hA : Function.Injective A.toEuclideanLin) : Function.Injective A.mulVec := by
  intro x y hxy
  have h : A.toEuclideanLin (WithLp.toLp 2 x) = A.toEuclideanLin (WithLp.toLp 2 y) :=
    WithLp.ofLp_injective 2 hxy
  exact congrArg WithLp.ofLp (hA h)

private theorem injective_toEuclideanLin_of_mulVec {m n 𝕜 : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {A : Matrix m n 𝕜}
    (hA : Function.Injective A.mulVec) : Function.Injective A.toEuclideanLin := by
  intro x y hxy
  exact WithLp.ofLp_injective 2 (hA (congrArg WithLp.ofLp hxy))

/-- Unconditional Moore–Penrose pseudoinverse factorization for Kronecker products:
`(A ⊗ₖ B).pinv = A.pinv ⊗ₖ B.pinv`. -/
theorem pinv_kronecker {m₁ n₁ m₂ n₂ R : Type*} [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    (A : Matrix m₁ n₁ R) (B : Matrix m₂ n₂ R) :
    (A ⊗ₖ B).pinv = A.pinv ⊗ₖ B.pinv := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [← mul_kronecker_mul, ← mul_kronecker_mul, mul_pinv_mul_self, mul_pinv_mul_self]
  · rw [← mul_kronecker_mul, ← mul_kronecker_mul, pinv_mul_self_mul_pinv,
      pinv_mul_self_mul_pinv]
  · rw [← mul_kronecker_mul]
    exact (isHermitian_mul_pinv A).kronecker (isHermitian_mul_pinv B)
  · rw [← mul_kronecker_mul]
    exact (isHermitian_pinv_mul A).kronecker (isHermitian_pinv_mul B)

/-- Two-step 1D least-squares solver for `min_C ‖D C Dᵀ - G‖_F`: first solve `Y = D.pinv * G`
(columnwise 1D least squares), then solve `Cᵀ = D.pinv * Yᵀ` (`C = (D.pinv * Yᵀ)ᵀ`). -/
noncomputable def twoStepLS2D {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (D : Matrix m n 𝕜) (G : Matrix m m 𝕜) : Matrix n n 𝕜 :=
  let Y := D.pinv * G
  (D.pinv * Yᵀ)ᵀ

/-- Definitional expansion of `twoStepLS2D`. -/
theorem twoStepLS2D_def {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (D : Matrix m n 𝕜) (G : Matrix m m 𝕜) :
    twoStepLS2D D G = (D.pinv * (D.pinv * G)ᵀ)ᵀ := by rfl

/-- Closed-form matrix product `twoStepLS2D D G = D.pinv * G * (D.pinv)ᵀ`. -/
theorem twoStepLS2D_eq_mul {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (D : Matrix m n 𝕜) (G : Matrix m m 𝕜) :
    twoStepLS2D D G = D.pinv * G * (D.pinv)ᵀ := by
  rw [twoStepLS2D_def, transpose_mul, transpose_transpose]

/-- First 1D least-squares step of `twoStepLS2D`: `Y = D.pinv * G` is a Frobenius matrix
least-squares minimizer of `‖D * Y - G‖_F`. -/
theorem isMatrixLeastSquaresSol_twoStepLS2D_fst {m n 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] (D : Matrix m n 𝕜) (G : Matrix m m 𝕜) :
    D.IsMatrixLeastSquaresSol G (D.pinv * G) :=
  Matrix.isMatrixLeastSquaresSol_pinv_mul D G

/-- Second 1D least-squares step of `twoStepLS2D`: `(twoStepLS2D D G)ᵀ` is a Frobenius matrix
least-squares minimizer of `‖D * Z - (D.pinv * G)ᵀ‖_F`. -/
theorem isMatrixLeastSquaresSol_twoStepLS2D_snd {m n 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] (D : Matrix m n 𝕜) (G : Matrix m m 𝕜) :
    D.IsMatrixLeastSquaresSol (D.pinv * G)ᵀ (twoStepLS2D D G)ᵀ := by
  rw [twoStepLS2D_def, transpose_transpose]
  exact Matrix.isMatrixLeastSquaresSol_pinv_mul D (D.pinv * G)ᵀ

/-- Vectorizing `twoStepLS2D D G` equals the Kronecker Moore–Penrose least-squares solution
`(D ⊗ₖ D).pinv *ᵥ uncurry G`. -/
theorem uncurry_twoStepLS2D_eq_pinv_kronecker {m n 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] (D : Matrix m n 𝕜) (G : Matrix m m 𝕜) :
    uncurry (twoStepLS2D D G) = (D ⊗ₖ D).pinv *ᵥ uncurry G := by
  rw [twoStepLS2D_eq_mul, ← kronecker_mulVec_uncurry, pinv_kronecker]

/-- Vectorized `twoStepLS2D D G` satisfies `Matrix.IsLeastSquaresSol` for `(D ⊗ₖ D, uncurry G)`. -/
theorem isLeastSquaresSol_twoStepLS2D {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (D : Matrix m n 𝕜) (G : Matrix m m 𝕜) :
    (D ⊗ₖ D).IsLeastSquaresSol (WithLp.toLp 2 (uncurry G))
      (WithLp.toLp 2 (uncurry (twoStepLS2D D G))) := by
  classical
  have hsol := Matrix.isLeastSquaresSol_pinv (D ⊗ₖ D) (WithLp.toLp 2 (uncurry G))
  have heq : (D ⊗ₖ D).pinv.toEuclideanLin (WithLp.toLp 2 (uncurry G)) =
      WithLp.toLp 2 (uncurry (twoStepLS2D D G)) :=
    WithLp.ofLp_injective 2 (uncurry_twoStepLS2D_eq_pinv_kronecker D G).symm
  rwa [← heq]

section TwoStepFrobeniusOptimality
open scoped Matrix.Norms.Frobenius

/-- `twoStepLS2D D G` minimizes `‖D * C * Dᵀ - G‖_F` over all `C : Matrix n n 𝕜`. -/
theorem frobenius_twoStepLS2D_le {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (D : Matrix m n 𝕜) (G : Matrix m m 𝕜) (C : Matrix n n 𝕜) :
    ‖D * twoStepLS2D D G * Dᵀ - G‖ ≤ ‖D * C * Dᵀ - G‖ := by
  classical
  rw [← norm_kronecker_self_mulVec_sub_eq_frobenius,
    ← norm_kronecker_self_mulVec_sub_eq_frobenius]
  exact isLeastSquaresSol_twoStepLS2D D G (WithLp.toLp 2 (uncurry C))

/-- Among all Frobenius-norm minimizers of `C ↦ ‖D * C * Dᵀ - G‖_F`, `twoStepLS2D D G` has
minimal Frobenius norm. -/
theorem frobenius_twoStepLS2D_min_norm_le {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    {D : Matrix m n 𝕜} {G : Matrix m m 𝕜} {C : Matrix n n 𝕜}
    (hC : ∀ X : Matrix n n 𝕜, ‖D * C * Dᵀ - G‖ ≤ ‖D * X * Dᵀ - G‖) :
    ‖twoStepLS2D D G‖ ≤ ‖C‖ := by
  classical
  have hsol : (D ⊗ₖ D).IsLeastSquaresSol (WithLp.toLp 2 (uncurry G))
      (WithLp.toLp 2 (uncurry C)) := by
    intro y
    let Y : Matrix n n 𝕜 := Matrix.of (Function.curry y.ofLp)
    have hy : y = WithLp.toLp 2 (uncurry Y) := WithLp.ofLp_injective 2 rfl
    rw [hy]
    change ‖WithLp.toLp 2 ((D ⊗ₖ D) *ᵥ uncurry C - uncurry G)‖ ≤
      ‖WithLp.toLp 2 ((D ⊗ₖ D) *ᵥ uncurry Y - uncurry G)‖
    rw [norm_kronecker_self_mulVec_sub_eq_frobenius,
      norm_kronecker_self_mulVec_sub_eq_frobenius]
    exact hC Y
  have hnorm := Matrix.norm_pinv_toEuclideanLin_le hsol
  have heq : (D ⊗ₖ D).pinv.toEuclideanLin (WithLp.toLp 2 (uncurry G)) =
      WithLp.toLp 2 (uncurry (twoStepLS2D D G)) :=
    WithLp.ofLp_injective 2 (uncurry_twoStepLS2D_eq_pinv_kronecker D G).symm
  rwa [heq, norm_toLp_uncurry_eq_frobenius, norm_toLp_uncurry_eq_frobenius] at hnorm

/-- When `D` has full column rank, `twoStepLS2D D G` is the unique Frobenius-norm minimizer of
`C ↦ ‖D * C * Dᵀ - G‖_F`. -/
theorem frobenius_twoStepLS2D_eq_iff {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] {D : Matrix m n 𝕜} (hD : Function.Injective D.toEuclideanLin)
    (G : Matrix m m 𝕜) (C : Matrix n n 𝕜) :
    ‖D * C * Dᵀ - G‖ = ‖D * twoStepLS2D D G * Dᵀ - G‖ ↔ C = twoStepLS2D D G := by
  classical
  constructor
  · intro heq
    have hsol : (D ⊗ₖ D).IsLeastSquaresSol (WithLp.toLp 2 (uncurry G))
        (WithLp.toLp 2 (uncurry C)) := by
      intro y
      let Y : Matrix n n 𝕜 := Matrix.of (Function.curry y.ofLp)
      have hy : y = WithLp.toLp 2 (uncurry Y) := WithLp.ofLp_injective 2 rfl
      rw [hy]
      change ‖WithLp.toLp 2 ((D ⊗ₖ D) *ᵥ uncurry C - uncurry G)‖ ≤
        ‖WithLp.toLp 2 ((D ⊗ₖ D) *ᵥ uncurry Y - uncurry G)‖
      rw [norm_kronecker_self_mulVec_sub_eq_frobenius,
        norm_kronecker_self_mulVec_sub_eq_frobenius, heq]
      exact frobenius_twoStepLS2D_le D G Y
    have hlin := Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp hsol
    have hpinv : (D ⊗ₖ D).toEuclideanLin (WithLp.toLp 2 (uncurry (twoStepLS2D D G))) =
        ((D ⊗ₖ D) * (D ⊗ₖ D).pinv).toEuclideanLin (WithLp.toLp 2 (uncurry G)) :=
      Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp (isLeastSquaresSol_twoStepLS2D D G)
    have hinj : Function.Injective (D ⊗ₖ D).toEuclideanLin :=
      injective_toEuclideanLin_of_mulVec
        (Matrix.mulVec_kronecker_injective (injective_mulVec_of_toEuclideanLin hD)
          (injective_mulVec_of_toEuclideanLin hD))
    have hu := congrArg WithLp.ofLp (hinj (hlin.trans hpinv.symm))
    ext i j
    exact congrFun hu (i, j)
  · rintro rfl; rfl

/-- For the Tal–Ezer basis `φ_k(x) = talEzerBasis (talEzerParam ε n) k x` on any grid `x` away
from `1`, `twoStepLS2D` minimizes the Frobenius collocation residual of
`levin2DLHS (fun p ↦ θ * p.1 + θ * p.2) (uncurry (tensorApprox2D φ C))` against `G`. -/
theorem frobenius_levin2DLHS_talEzer_twoStepLS2D_le {m n : ℕ} (ε θ : ℝ)
    {x : Fin m → ℝ} (hx : ∀ i : Fin m, x i ≠ 1) (G : Matrix (Fin m) (Fin m) ℂ)
    (C : Matrix (Fin n) (Fin n) ℂ) :
    let φ : ℕ → ℝ → ℂ := fun k t ↦ (talEzerBasis (talEzerParam ε n) k t : ℂ)
    let D : Matrix (Fin m) (Fin n) ℂ := levinDiffMat (exp (I * (θ : ℂ))) φ x
    ‖(Matrix.of fun i j ↦ levin2DLHS (fun p ↦ θ * p.1 + θ * p.2)
        (uncurry (tensorApprox2D φ (twoStepLS2D D G))) (x i) (x j)) - G‖ ≤
      ‖(Matrix.of fun i j ↦ levin2DLHS (fun p ↦ θ * p.1 + θ * p.2)
        (uncurry (tensorApprox2D φ C)) (x i) (x j)) - G‖ := by
  classical
  intro φ D
  have heq (M : Matrix (Fin n) (Fin n) ℂ) :
      (Matrix.of fun i j ↦ levin2DLHS (fun p ↦ θ * p.1 + θ * p.2)
        (uncurry (tensorApprox2D φ M)) (x i) (x j)) = D * M * Dᵀ := by
    ext i j
    exact levin2DLHS_tensorApprox2D_at_grid θ θ φ M x x (hx i) (hx j)
  rw [heq (twoStepLS2D D G), heq C]
  exact frobenius_twoStepLS2D_le D G C

end TwoStepFrobeniusOptimality

/-! ## Three-Dimensional Tensor-Product Operator & Three-Step 1D Reduction -/

/-- First-coordinate 3D difference operator `(L₁ u)(s, t, r) = z u(T(s), t, r) - u(s, t, r)`. -/
noncomputable def levin3DStep1 (z : ℂ) (u : ℝ → ℝ → ℝ → ℂ) (s t r : ℝ) : ℂ :=
  z * u (levinT s) t r - u s t r

/-- Unapplied definitional equation for `levin3DStep1`. -/
theorem levin3DStep1_def (z : ℂ) (u : ℝ → ℝ → ℝ → ℂ) :
    levin3DStep1 z u = fun s t r ↦ z * u (levinT s) t r - u s t r := by rfl

/-- Pointwise evaluation of `levin3DStep1`. -/
@[simp, grind =] theorem levin3DStep1_apply (z : ℂ) (u : ℝ → ℝ → ℝ → ℂ) (s t r : ℝ) :
    levin3DStep1 z u s t r = z * u (levinT s) t r - u s t r := by rfl

/-- Second-coordinate 3D difference operator `(L₂ u)(s, t, r) = z u(s, T(t), r) - u(s, t, r)`. -/
noncomputable def levin3DStep2 (z : ℂ) (u : ℝ → ℝ → ℝ → ℂ) (s t r : ℝ) : ℂ :=
  z * u s (levinT t) r - u s t r

/-- Unapplied definitional equation for `levin3DStep2`. -/
theorem levin3DStep2_def (z : ℂ) (u : ℝ → ℝ → ℝ → ℂ) :
    levin3DStep2 z u = fun s t r ↦ z * u s (levinT t) r - u s t r := by rfl

/-- Pointwise evaluation of `levin3DStep2`. -/
@[simp, grind =] theorem levin3DStep2_apply (z : ℂ) (u : ℝ → ℝ → ℝ → ℂ) (s t r : ℝ) :
    levin3DStep2 z u s t r = z * u s (levinT t) r - u s t r := by rfl

/-- Third-coordinate 3D difference operator `(L₃ u)(s, t, r) = z u(s, t, T(r)) - u(s, t, r)`. -/
noncomputable def levin3DStep3 (z : ℂ) (u : ℝ → ℝ → ℝ → ℂ) (s t r : ℝ) : ℂ :=
  z * u s t (levinT r) - u s t r

/-- Unapplied definitional equation for `levin3DStep3`. -/
theorem levin3DStep3_def (z : ℂ) (u : ℝ → ℝ → ℝ → ℂ) :
    levin3DStep3 z u = fun s t r ↦ z * u s t (levinT r) - u s t r := by rfl

/-- Pointwise evaluation of `levin3DStep3`. -/
@[simp, grind =] theorem levin3DStep3_apply (z : ℂ) (u : ℝ → ℝ → ℝ → ℂ) (s t r : ℝ) :
    levin3DStep3 z u s t r = z * u s t (levinT r) - u s t r := by rfl

/-- Flattening of a 3-way array `α → β → γ → δ` onto `(α × β) × γ`. -/
def uncurry3 {α β γ δ : Type*} (a : α → β → γ → δ) : (α × β) × γ → δ :=
  fun p ↦ a p.1.1 p.1.2 p.2

/-- Unapplied definitional equation for `uncurry3`. -/
theorem uncurry3_def {α β γ δ : Type*} (a : α → β → γ → δ) :
    uncurry3 a = fun p : (α × β) × γ ↦ a p.1.1 p.1.2 p.2 := by rfl

/-- Pointwise evaluation of `uncurry3`. -/
@[simp, grind =] theorem uncurry3_apply {α β γ δ : Type*} (a : α → β → γ → δ)
    (i : α) (j : β) (k : γ) : uncurry3 a ((i, j), k) = a i j k := by rfl

/-- Applying `L₁ L₂ L₃` to `tensorApprox3D φ a` at `(x i, x j, x k)` equals the Kronecker
matrix-vector product `(((D ⊗ₖ D) ⊗ₖ D) *ᵥ uncurry3 a) ((i, j), k)`. -/
theorem levin3DSteps_tensorApprox3D {m n : ℕ} (z : ℂ) (φ : ℕ → ℝ → ℂ)
    (a : Fin n → Fin n → Fin n → ℂ) (x : Fin m → ℝ) (i j k : Fin m) :
    levin3DStep1 z (levin3DStep2 z (levin3DStep3 z (tensorApprox3D φ a))) (x i) (x j) (x k) =
      (((levinDiffMat (n := n) z φ x ⊗ₖ levinDiffMat (n := n) z φ x) ⊗ₖ
        levinDiffMat (n := n) z φ x) *ᵥ uncurry3 a) ((i, j), k) := by
  have h3 (s t r : ℝ) : levin3DStep3 z (tensorApprox3D φ a) s t r =
      ∑ p : Fin n, ∑ q : Fin n, ∑ l : Fin n,
        a p q l * φ p s * φ q t * (z * φ l (levinT r) - φ l r) := by
    rw [levin3DStep3_apply, tensorApprox3D_apply, tensorApprox3D_apply, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun q _ ↦ ?_
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun l _ ↦ by ring
  have h2 (s t r : ℝ) : levin3DStep2 z (levin3DStep3 z (tensorApprox3D φ a)) s t r =
      ∑ p : Fin n, ∑ q : Fin n, ∑ l : Fin n,
        a p q l * φ p s * (z * φ q (levinT t) - φ q t) * (z * φ l (levinT r) - φ l r) := by
    rw [levin3DStep2_apply, h3, h3, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun q _ ↦ ?_
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun l _ ↦ by ring
  rw [levin3DStep1_apply, h2, h2, mul_sum, ← sum_sub_distrib]
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, uncurry3_apply,
    levinDiffMat_apply]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun l _ ↦ by ring

/-- Three-step 1D least-squares solver for a 3D grid array `g : m → m → m → 𝕜`, applying
`D.pinv` successively along modes 1, 2, and 3. -/
noncomputable def threeStepLS3D {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (D : Matrix m n 𝕜) (g : m → m → m → 𝕜) : n → n → n → 𝕜 :=
  let a₁ : n → m → m → 𝕜 := fun p j k ↦ (D.pinv *ᵥ fun i ↦ g i j k) p
  let a₂ : n → n → m → 𝕜 := fun p q k ↦ (D.pinv *ᵥ fun j ↦ a₁ p j k) q
  fun p q l ↦ (D.pinv *ᵥ fun k ↦ a₂ p q k) l

/-- Definitional expansion of `threeStepLS3D`. -/
theorem threeStepLS3D_def {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (D : Matrix m n 𝕜) (g : m → m → m → 𝕜) :
    threeStepLS3D D g =
      let a₁ : n → m → m → 𝕜 := fun p j k ↦ (D.pinv *ᵥ fun i ↦ g i j k) p
      let a₂ : n → n → m → 𝕜 := fun p q k ↦ (D.pinv *ᵥ fun j ↦ a₁ p j k) q
      fun p q l ↦ (D.pinv *ᵥ fun k ↦ a₂ p q k) l := by rfl

/-- First 1D least-squares step of `threeStepLS3D`: along mode 1 at fixed `(j, k)`. -/
theorem isLeastSquaresSol_threeStepLS3D_mode1 {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (D : Matrix m n 𝕜) (g : m → m → m → 𝕜) (j k : m) :
    D.IsLeastSquaresSol (WithLp.toLp 2 fun i ↦ g i j k)
      (WithLp.toLp 2 fun p ↦ (D.pinv *ᵥ fun i ↦ g i j k) p) := by
  classical
  exact Matrix.isLeastSquaresSol_pinv D (WithLp.toLp 2 fun i ↦ g i j k)

/-- Second 1D least-squares step of `threeStepLS3D`: along mode 2 at fixed `(p, k)`. -/
theorem isLeastSquaresSol_threeStepLS3D_mode2 {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (D : Matrix m n 𝕜) (g : m → m → m → 𝕜) (p : n) (k : m) :
    let a₁ : n → m → m → 𝕜 := fun p j k ↦ (D.pinv *ᵥ fun i ↦ g i j k) p
    D.IsLeastSquaresSol (WithLp.toLp 2 fun j ↦ a₁ p j k)
      (WithLp.toLp 2 fun q ↦ (D.pinv *ᵥ fun j ↦ a₁ p j k) q) := by
  classical
  intro a₁
  exact Matrix.isLeastSquaresSol_pinv D (WithLp.toLp 2 fun j ↦ a₁ p j k)

/-- Third 1D least-squares step of `threeStepLS3D`: along mode 3 at fixed `(p, q)`. -/
theorem isLeastSquaresSol_threeStepLS3D_mode3 {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (D : Matrix m n 𝕜) (g : m → m → m → 𝕜) (p q : n) :
    let a₁ : n → m → m → 𝕜 := fun p j k ↦ (D.pinv *ᵥ fun i ↦ g i j k) p
    let a₂ : n → n → m → 𝕜 := fun p q k ↦ (D.pinv *ᵥ fun j ↦ a₁ p j k) q
    D.IsLeastSquaresSol (WithLp.toLp 2 fun k ↦ a₂ p q k)
      (WithLp.toLp 2 fun l ↦ threeStepLS3D D g p q l) := by
  classical
  intro a₁ a₂
  exact Matrix.isLeastSquaresSol_pinv D (WithLp.toLp 2 fun k ↦ a₂ p q k)

/-- Flattening `threeStepLS3D D g` equals the 3-fold Kronecker Moore–Penrose least-squares
solution `((D ⊗ₖ D) ⊗ₖ D).pinv *ᵥ uncurry3 g`. -/
theorem uncurry3_threeStepLS3D_eq_pinv {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (D : Matrix m n 𝕜) (g : m → m → m → 𝕜) :
    uncurry3 (threeStepLS3D D g) = ((D ⊗ₖ D) ⊗ₖ D).pinv *ᵥ uncurry3 g := by
  rw [pinv_kronecker, pinv_kronecker]
  ext ⟨⟨p, q⟩, l⟩
  simp only [uncurry3_apply, threeStepLS3D_def, mulVec, dotProduct, Fintype.sum_prod_type,
    kronecker_apply, mul_sum]
  conv_lhs =>
    enter [2, k]
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ by ring

/-- `uncurry3 (threeStepLS3D D g)` satisfies `Matrix.IsLeastSquaresSol` for
`((D ⊗ₖ D) ⊗ₖ D, uncurry3 g)`. -/
theorem isLeastSquaresSol_threeStepLS3D {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (D : Matrix m n 𝕜) (g : m → m → m → 𝕜) :
    ((D ⊗ₖ D) ⊗ₖ D).IsLeastSquaresSol (WithLp.toLp 2 (uncurry3 g))
      (WithLp.toLp 2 (uncurry3 (threeStepLS3D D g))) := by
  classical
  have hsol := Matrix.isLeastSquaresSol_pinv ((D ⊗ₖ D) ⊗ₖ D) (WithLp.toLp 2 (uncurry3 g))
  have heq : ((D ⊗ₖ D) ⊗ₖ D).pinv.toEuclideanLin (WithLp.toLp 2 (uncurry3 g)) =
      WithLp.toLp 2 (uncurry3 (threeStepLS3D D g)) :=
    WithLp.ofLp_injective 2 (uncurry3_threeStepLS3D_eq_pinv D g).symm
  rwa [← heq]

/-- `uncurry3 (threeStepLS3D D g)` minimizes the 3D Kronecker least-squares objective
`‖WithLp.toLp 2 (((D ⊗ₖ D) ⊗ₖ D) *ᵥ v - uncurry3 g)‖`. -/
theorem norm_kronecker_three_threeStepLS3D_le {m n 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] (D : Matrix m n 𝕜) (g : m → m → m → 𝕜) (v : (n × n) × n → 𝕜) :
    ‖WithLp.toLp 2 (((D ⊗ₖ D) ⊗ₖ D) *ᵥ uncurry3 (threeStepLS3D D g) - uncurry3 g)‖ ≤
      ‖WithLp.toLp 2 (((D ⊗ₖ D) ⊗ₖ D) *ᵥ v - uncurry3 g)‖ := by
  classical
  exact isLeastSquaresSol_threeStepLS3D D g (WithLp.toLp 2 v)

/-- Among all minimizers of the 3D Kronecker least-squares objective,
`uncurry3 (threeStepLS3D D g)` has minimal Euclidean norm. -/
theorem norm_kronecker_three_threeStepLS3D_min_norm_le {m n 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] {D : Matrix m n 𝕜} {g : m → m → m → 𝕜} {v : (n × n) × n → 𝕜}
    (hv : ∀ w : (n × n) × n → 𝕜,
      ‖WithLp.toLp 2 (((D ⊗ₖ D) ⊗ₖ D) *ᵥ v - uncurry3 g)‖ ≤
        ‖WithLp.toLp 2 (((D ⊗ₖ D) ⊗ₖ D) *ᵥ w - uncurry3 g)‖) :
    ‖WithLp.toLp 2 (uncurry3 (threeStepLS3D D g))‖ ≤ ‖WithLp.toLp 2 v‖ := by
  classical
  have hsol : ((D ⊗ₖ D) ⊗ₖ D).IsLeastSquaresSol (WithLp.toLp 2 (uncurry3 g))
      (WithLp.toLp 2 v) := fun w ↦ hv w.ofLp
  have hnorm := Matrix.norm_pinv_toEuclideanLin_le hsol
  have heq : ((D ⊗ₖ D) ⊗ₖ D).pinv.toEuclideanLin (WithLp.toLp 2 (uncurry3 g)) =
      WithLp.toLp 2 (uncurry3 (threeStepLS3D D g)) :=
    WithLp.ofLp_injective 2 (uncurry3_threeStepLS3D_eq_pinv D g).symm
  rwa [heq] at hnorm

/-- When `D` has full column rank, `uncurry3 (threeStepLS3D D g)` is the unique minimizer of the
3D Kronecker least-squares objective. -/
theorem norm_kronecker_three_threeStepLS3D_eq_iff {m n 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] {D : Matrix m n 𝕜}
    (hD : Function.Injective D.toEuclideanLin) (g : m → m → m → 𝕜) (v : (n × n) × n → 𝕜) :
    ‖WithLp.toLp 2 (((D ⊗ₖ D) ⊗ₖ D) *ᵥ v - uncurry3 g)‖ =
      ‖WithLp.toLp 2 (((D ⊗ₖ D) ⊗ₖ D) *ᵥ uncurry3 (threeStepLS3D D g) - uncurry3 g)‖ ↔
        v = uncurry3 (threeStepLS3D D g) := by
  classical
  constructor
  · intro heq
    have hsol : ((D ⊗ₖ D) ⊗ₖ D).IsLeastSquaresSol (WithLp.toLp 2 (uncurry3 g))
        (WithLp.toLp 2 v) := by
      intro w
      change ‖WithLp.toLp 2 (((D ⊗ₖ D) ⊗ₖ D) *ᵥ v - uncurry3 g)‖ ≤
        ‖WithLp.toLp 2 (((D ⊗ₖ D) ⊗ₖ D) *ᵥ w.ofLp - uncurry3 g)‖
      rw [heq]
      exact norm_kronecker_three_threeStepLS3D_le D g w.ofLp
    have hlin := Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp hsol
    have hpinv : ((D ⊗ₖ D) ⊗ₖ D).toEuclideanLin (WithLp.toLp 2 (uncurry3 (threeStepLS3D D g))) =
        (((D ⊗ₖ D) ⊗ₖ D) * ((D ⊗ₖ D) ⊗ₖ D).pinv).toEuclideanLin (WithLp.toLp 2 (uncurry3 g)) :=
      Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp (isLeastSquaresSol_threeStepLS3D D g)
    have hDin : Function.Injective D.mulVec := injective_mulVec_of_toEuclideanLin hD
    have hinj : Function.Injective ((D ⊗ₖ D) ⊗ₖ D).toEuclideanLin :=
      injective_toEuclideanLin_of_mulVec
        (Matrix.mulVec_kronecker_injective (Matrix.mulVec_kronecker_injective hDin hDin) hDin)
    exact congrArg WithLp.ofLp (hinj (hlin.trans hpinv.symm))
  · rintro rfl; rfl

/-! ## Spectral Norm, Minimum Singular Value & Condition Number of Kronecker Products -/

section KroneckerConditioning
open scoped Matrix.Norms.L2Operator

/-- Rectangular Euclidean spectral condition number `κ(A) = ‖A‖₂ / σ_min(A)`. -/
noncomputable def rectL2CondNumber {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) : ℝ :=
  ‖A‖ / A.minSingularValue

/-- Definitional expansion of `rectL2CondNumber` under `Matrix.Norms.L2Operator`. -/
theorem rectL2CondNumber_def {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) : rectL2CondNumber A = ‖A‖ / A.minSingularValue := by rfl

/-- `rectL2CondNumber A` is unconditionally nonnegative. -/
theorem rectL2CondNumber_nonneg {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) : 0 ≤ rectL2CondNumber A :=
  div_nonneg (norm_nonneg A) A.minSingularValue_nonneg

/-- For a nonempty-domain matrix with full column rank, `1 ≤ rectL2CondNumber A`. -/
theorem one_le_rectL2CondNumber {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] [Nonempty n] {A : Matrix m n 𝕜} (hA : Function.Injective A.toEuclideanLin) :
    1 ≤ rectL2CondNumber A := by
  rw [rectL2CondNumber_def, one_le_div ((A.minSingularValue_pos_iff).mpr ⟨‹_›, hA⟩)]
  exact A.minSingularValue_le_opNorm

/-- For nonsingular square `A : Matrix (Fin n) (Fin n) 𝕜`, `rectL2CondNumber A` coincides with
`Matrix.l2CondNumber A`. -/
theorem rectL2CondNumber_eq_l2CondNumber {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) :
    rectL2CondNumber A = A.l2CondNumber := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim A 0, rectL2CondNumber_def, l2CondNumber_zero, norm_zero, zero_div]
  · have : NeZero n := ⟨hn.ne'⟩
    rw [rectL2CondNumber_def, A.l2CondNumber_eq_div_singularValues hA,
      l2_opNorm_eq_singularValues_zero, A.minSingularValue_def, Fintype.card_fin]

private theorem sq_minSingularValue_mul_norm_sq_le_kronecker {m₁ n₁ m₂ n₂ 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    (A : Matrix m₁ n₁ 𝕜) (B : Matrix m₂ n₂ 𝕜) (v : EuclideanSpace 𝕜 (n₁ × n₂)) :
    (A.minSingularValue * B.minSingularValue) ^ 2 * ‖v‖ ^ 2 ≤
      ‖(A ⊗ₖ B).toEuclideanLin v‖ ^ 2 := by
  let vp : n₁ → EuclideanSpace 𝕜 n₂ := fun p ↦ WithLp.toLp 2 (fun q ↦ v.ofLp (p, q))
  let uj : m₂ → EuclideanSpace 𝕜 n₁ :=
    fun j ↦ WithLp.toLp 2 (fun p ↦ (B.toEuclideanLin (vp p)).ofLp j)
  have hAB_entry (i : m₁) (j : m₂) :
      ((A ⊗ₖ B).toEuclideanLin v).ofLp (i, j) = (A.toEuclideanLin (uj j)).ofLp i := by
    simp only [ofLp_toEuclideanLin, uj, vp, mulVec, dotProduct,
      Fintype.sum_prod_type, kronecker_apply, mul_sum]
    exact sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ by ring
  have hLHS : ‖(A ⊗ₖ B).toEuclideanLin v‖ ^ 2 = ∑ j : m₂, ‖A.toEuclideanLin (uj j)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    exact sum_congr rfl fun i _ ↦ by rw [hAB_entry i j]
  have huj_sum : ∑ j : m₂, ‖uj j‖ ^ 2 = ∑ p : n₁, ‖B.toEuclideanLin (vp p)‖ ^ 2 := by
    simp_rw [EuclideanSpace.norm_sq_eq]
    exact sum_comm
  have hvp_sum : ∑ p : n₁, ‖vp p‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    exact sum_congr rfl fun p _ ↦ by rw [EuclideanSpace.norm_sq_eq]
  calc (A.minSingularValue * B.minSingularValue) ^ 2 * ‖v‖ ^ 2
      = A.minSingularValue ^ 2 * (∑ p : n₁, B.minSingularValue ^ 2 * ‖vp p‖ ^ 2) := by
        rw [← mul_sum, hvp_sum]; ring
    _ ≤ A.minSingularValue ^ 2 * ∑ p : n₁, ‖B.toEuclideanLin (vp p)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum fun p _ ↦ B.sq_minSingularValue_mul_norm_sq_le (vp p)) (sq_nonneg _)
    _ = ∑ j : m₂, A.minSingularValue ^ 2 * ‖uj j‖ ^ 2 := by rw [← huj_sum, mul_sum]
    _ ≤ ∑ j : m₂, ‖A.toEuclideanLin (uj j)‖ ^ 2 :=
        sum_le_sum fun j _ ↦ A.sq_minSingularValue_mul_norm_sq_le (uj j)
    _ = ‖(A ⊗ₖ B).toEuclideanLin v‖ ^ 2 := hLHS.symm

private def tensorVec {n₁ n₂ 𝕜 : Type*} [Mul 𝕜] (v₁ : EuclideanSpace 𝕜 n₁)
    (v₂ : EuclideanSpace 𝕜 n₂) : EuclideanSpace 𝕜 (n₁ × n₂) :=
  WithLp.toLp 2 (fun pq ↦ v₁.ofLp pq.1 * v₂.ofLp pq.2)

private theorem norm_tensorVec {n₁ n₂ 𝕜 : Type*} [RCLike 𝕜] [Fintype n₁] [Fintype n₂]
    (v₁ : EuclideanSpace 𝕜 n₁) (v₂ : EuclideanSpace 𝕜 n₂) :
    ‖tensorVec v₁ v₂‖ = ‖v₁‖ * ‖v₂‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type, sum_mul_sum]
  exact sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ by
    simp only [tensorVec, WithLp.ofLp_toLp, norm_mul, mul_pow]

private theorem kronecker_toEuclideanLin_tensorVec {m₁ n₁ m₂ n₂ 𝕜 : Type*} [RCLike 𝕜]
    [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    (A : Matrix m₁ n₁ 𝕜) (B : Matrix m₂ n₂ 𝕜)
    (v₁ : EuclideanSpace 𝕜 n₁) (v₂ : EuclideanSpace 𝕜 n₂) :
    (A ⊗ₖ B).toEuclideanLin (tensorVec v₁ v₂) =
      tensorVec (A.toEuclideanLin v₁) (B.toEuclideanLin v₂) := by
  ext ⟨i, j⟩
  simp only [ofLp_toEuclideanLin, tensorVec, WithLp.ofLp_toLp, mulVec, dotProduct,
    Fintype.sum_prod_type, kronecker_apply, sum_mul_sum]
  exact sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ by ring

private theorem exists_unit_minSingularValue {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] [Nonempty n] (A : Matrix m n 𝕜) :
    ∃ v : EuclideanSpace 𝕜 n, ‖v‖ = 1 ∧ ‖A.toEuclideanLin v‖ = A.minSingularValue := by
  have hfin : Module.finrank 𝕜 (EuclideanSpace 𝕜 n) = Fintype.card n := finrank_euclideanSpace
  have hlt : Fintype.card n - 1 < Module.finrank 𝕜 (EuclideanSpace 𝕜 n) := by
    rw [hfin]
    exact Nat.sub_lt (@Fintype.card_pos n _ _) Nat.one_pos
  let idx : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)) := ⟨Fintype.card n - 1, hlt⟩
  refine ⟨A.toEuclideanLin.rightSingularBasis idx,
    A.toEuclideanLin.rightSingularBasis.orthonormal.1 idx, ?_⟩
  rw [A.toEuclideanLin.norm_apply_rightSingularBasis idx, A.minSingularValue_def]

/-- Exact multiplicativity of the domain-minimum singular value under Kronecker products:
`(A ⊗ₖ B).minSingularValue = A.minSingularValue * B.minSingularValue`. -/
theorem minSingularValue_kronecker {m₁ n₁ m₂ n₂ 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    (A : Matrix m₁ n₁ 𝕜) (B : Matrix m₂ n₂ 𝕜) :
    (A ⊗ₖ B).minSingularValue = A.minSingularValue * B.minSingularValue := by
  by_cases hn₁ : Nonempty n₁
  · by_cases hn₂ : Nonempty n₂
    · refine le_antisymm ?_ ?_
      · obtain ⟨v₁, hv₁, hAv₁⟩ := exists_unit_minSingularValue A
        obtain ⟨v₂, hv₂, hBv₂⟩ := exists_unit_minSingularValue B
        have hle := (A ⊗ₖ B).minSingularValue_mul_norm_le (tensorVec v₁ v₂)
        rw [norm_tensorVec, hv₁, hv₂, mul_one, mul_one, kronecker_toEuclideanLin_tensorVec,
          norm_tensorVec, hAv₁, hBv₂] at hle
        exact hle
      · obtain ⟨v, hv, hABv⟩ := exists_unit_minSingularValue (A ⊗ₖ B)
        have hsq := sq_minSingularValue_mul_norm_sq_le_kronecker A B v
        rw [hv, one_pow, mul_one, hABv] at hsq
        exact (sq_le_sq₀ (mul_nonneg A.minSingularValue_nonneg B.minSingularValue_nonneg)
          (A ⊗ₖ B).minSingularValue_nonneg).mp hsq
    · have : IsEmpty n₂ := not_nonempty_iff.mp hn₂
      rw [B.minSingularValue_of_isEmpty, (A ⊗ₖ B).minSingularValue_of_isEmpty, mul_zero]
  · have : IsEmpty n₁ := not_nonempty_iff.mp hn₁
    rw [A.minSingularValue_of_isEmpty, (A ⊗ₖ B).minSingularValue_of_isEmpty, zero_mul]

/-- Strict positivity of `(A ⊗ₖ B).minSingularValue` when `A` and `B` have nonempty domains and
full column rank. -/
theorem minSingularValue_kronecker_pos {m₁ n₁ m₂ n₂ 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    [Nonempty n₁] [Nonempty n₂] {A : Matrix m₁ n₁ 𝕜} {B : Matrix m₂ n₂ 𝕜}
    (hA : Function.Injective A.toEuclideanLin) (hB : Function.Injective B.toEuclideanLin) :
    0 < (A ⊗ₖ B).minSingularValue := by
  rw [minSingularValue_kronecker]
  exact mul_pos ((A.minSingularValue_pos_iff).mpr ⟨‹_›, hA⟩)
    ((B.minSingularValue_pos_iff).mpr ⟨‹_›, hB⟩)

/-- Exact multiplicativity of the rectangular spectral condition number under Kronecker products:
`rectL2CondNumber (A ⊗ₖ B) = rectL2CondNumber A * rectL2CondNumber B`. -/
theorem rectL2CondNumber_kronecker {m₁ n₁ m₂ n₂ 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    (A : Matrix m₁ n₁ 𝕜) (B : Matrix m₂ n₂ 𝕜) :
    rectL2CondNumber (A ⊗ₖ B) = rectL2CondNumber A * rectL2CondNumber B := by
  rw [rectL2CondNumber_def, rectL2CondNumber_def, rectL2CondNumber_def, Matrix.l2_opNorm_kronecker,
    minSingularValue_kronecker, mul_div_mul_comm]

/-- Spectral condition number of the 2D Kronecker least-squares matrix:
`κ(D ⊗ₖ D) = κ(D)^2` (`\label{2Dcond}`). -/
theorem rectL2CondNumber_kronecker_self {m n 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] (D : Matrix m n 𝕜) :
    rectL2CondNumber (D ⊗ₖ D) = rectL2CondNumber D ^ 2 := by
  rw [rectL2CondNumber_kronecker, sq]

/-- Spectral condition number of the 3D Kronecker least-squares matrix:
`κ((D ⊗ₖ D) ⊗ₖ D) = κ(D)^3` (`\label{3Dcond}`). -/
theorem rectL2CondNumber_kronecker_three {m n 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] (D : Matrix m n 𝕜) :
    rectL2CondNumber ((D ⊗ₖ D) ⊗ₖ D) = rectL2CondNumber D ^ 3 := by
  rw [rectL2CondNumber_kronecker, rectL2CondNumber_kronecker_self]; ring

private theorem nonsing_inv_kronecker_of_isUnit {n₁ n₂ 𝕜 : Type*} [CommRing 𝕜]
    [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    {P : Matrix n₁ n₁ 𝕜} {Q : Matrix n₂ n₂ 𝕜} (hP : IsUnit P) (hQ : IsUnit Q) :
    IsUnit (P ⊗ₖ Q) ∧ (P ⊗ₖ Q)⁻¹ = P⁻¹ ⊗ₖ Q⁻¹ := by
  have hmul : (P ⊗ₖ Q) * (P⁻¹ ⊗ₖ Q⁻¹) = 1 := by
    rw [← mul_kronecker_mul, mul_nonsing_inv P (P.isUnit_iff_isUnit_det.mp hP),
      mul_nonsing_inv Q (Q.isUnit_iff_isUnit_det.mp hQ), one_kronecker_one]
  exact ⟨IsUnit.of_mul_eq_one _ hmul, Matrix.inv_eq_right_inv hmul⟩

/-- Exact multiplicativity of the square spectral condition number `Matrix.l2CondNumber` under
Kronecker products. -/
theorem l2CondNumber_kronecker {n₁ n₂ 𝕜 : Type*} [RCLike 𝕜]
    [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    (A : Matrix n₁ n₁ 𝕜) (B : Matrix n₂ n₂ 𝕜) :
    (A ⊗ₖ B).l2CondNumber = A.l2CondNumber * B.l2CondNumber := by
  by_cases hn₁ : Nonempty n₁
  · by_cases hn₂ : Nonempty n₂
    · by_cases hA : IsUnit A
      · by_cases hB : IsUnit B
        · obtain ⟨_, hinv⟩ := nonsing_inv_kronecker_of_isUnit hA hB
          rw [l2CondNumber_def, l2CondNumber_def, l2CondNumber_def, hinv,
            Matrix.l2_opNorm_kronecker, Matrix.l2_opNorm_kronecker]
          ring
        · have hdetB : B.det = 0 := by
            by_contra hne; exact hB (B.isUnit_iff_isUnit_det.mpr (Ne.isUnit hne))
          have hdetAB : (A ⊗ₖ B).det = 0 := by
            rw [det_kronecker, hdetB, zero_pow Fintype.card_ne_zero, mul_zero]
          rw [l2CondNumber_eq_zero_of_det_eq_zero hdetB,
            l2CondNumber_eq_zero_of_det_eq_zero hdetAB, mul_zero]
      · have hdetA : A.det = 0 := by
          by_contra hne; exact hA (A.isUnit_iff_isUnit_det.mpr (Ne.isUnit hne))
        have hdetAB : (A ⊗ₖ B).det = 0 := by
          rw [det_kronecker, hdetA, zero_pow Fintype.card_ne_zero, zero_mul]
        rw [l2CondNumber_eq_zero_of_det_eq_zero hdetA,
          l2CondNumber_eq_zero_of_det_eq_zero hdetAB, zero_mul]
    · have : IsEmpty n₂ := not_nonempty_iff.mp hn₂
      rw [Subsingleton.elim B 0, Subsingleton.elim (A ⊗ₖ (0 : Matrix n₂ n₂ 𝕜)) 0]
      simp only [l2CondNumber_zero, mul_zero]
  · have : IsEmpty n₁ := not_nonempty_iff.mp hn₁
    rw [Subsingleton.elim A 0, Subsingleton.elim ((0 : Matrix n₁ n₁ 𝕜) ⊗ₖ B) 0]
    simp only [l2CondNumber_zero, zero_mul]

/-- Square spectral condition number of `D ⊗ₖ D`. -/
theorem l2CondNumber_kronecker_self {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (D : Matrix n n 𝕜) : (D ⊗ₖ D).l2CondNumber = D.l2CondNumber ^ 2 := by
  rw [l2CondNumber_kronecker, sq]

/-- Square spectral condition number of `(D ⊗ₖ D) ⊗ₖ D`. -/
theorem l2CondNumber_kronecker_three {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (D : Matrix n n 𝕜) : ((D ⊗ₖ D) ⊗ₖ D).l2CondNumber = D.l2CondNumber ^ 3 := by
  rw [l2CondNumber_kronecker, l2CondNumber_kronecker_self]; ring

/-! ## General $k$-Fold & Finite-Indexed Kronecker Power & Condition Number -/

private theorem singularValues_reindex {m₁ n₁ m₂ n₂ 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    (e₁ : m₁ ≃ m₂) (e₂ : n₁ ≃ n₂) (M : Matrix m₁ n₁ 𝕜) :
    (Matrix.reindex e₁ e₂ M).toEuclideanLin.singularValues = M.toEuclideanLin.singularValues := by
  let U₁ : EuclideanSpace 𝕜 m₁ ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 m₂ :=
    LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 e₁
  let U₂ : EuclideanSpace 𝕜 n₂ ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 n₁ :=
    LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 e₂.symm
  have hcomp : (Matrix.reindex e₁ e₂ M).toEuclideanLin =
      (U₁ : EuclideanSpace 𝕜 m₁ →ₗ[𝕜] EuclideanSpace 𝕜 m₂) ∘ₗ M.toEuclideanLin ∘ₗ
        (U₂ : EuclideanSpace 𝕜 n₂ →ₗ[𝕜] EuclideanSpace 𝕜 n₁) := by
    ext x i₂
    change (Matrix.reindex e₁ e₂ M *ᵥ x.ofLp) i₂ =
      (M *ᵥ (U₂ x).ofLp) (e₁.symm i₂)
    simp only [reindex_apply, submatrix_apply, mulVec, dotProduct]
    exact (e₂.sum_comp fun j₂ ↦ M (e₁.symm i₂) (e₂.symm j₂) * x.ofLp j₂).symm.trans
      (sum_congr rfl fun j₁ _ ↦ by
        have hU₂ : (U₂ x).ofLp j₁ = x.ofLp (e₂ j₁) := by
          simp [U₂, LinearIsometryEquiv.piLpCongrLeft_apply]
        rw [hU₂, Equiv.symm_apply_apply])
  rw [hcomp, LinearMap.singularValues_linearIsometryEquiv_comp,
    LinearMap.singularValues_comp_linearIsometryEquiv]

private theorem l2CondNumber_reindex {n₁ n₂ 𝕜 : Type*} [RCLike 𝕜]
    [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    (e : n₁ ≃ n₂) (M : Matrix n₁ n₁ 𝕜) :
    (Matrix.reindex e e M).l2CondNumber = M.l2CondNumber := by
  by_cases hM : IsUnit M
  · have hinv : (Matrix.reindex e e M)⁻¹ = Matrix.reindex e e M⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      change M.submatrix e.symm e.symm * M⁻¹.submatrix e.symm e.symm = 1
      rw [submatrix_mul_equiv, mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM),
        submatrix_one_equiv]
    rw [l2CondNumber_def, l2CondNumber_def, hinv, l2_opNorm_eq_singularValues_zero,
      singularValues_reindex, ← l2_opNorm_eq_singularValues_zero,
      l2_opNorm_eq_singularValues_zero (Matrix.reindex e e M⁻¹), singularValues_reindex,
      ← l2_opNorm_eq_singularValues_zero]
  · have hdet0 : M.det = 0 := by
      by_contra hne; exact hM (M.isUnit_iff_isUnit_det.mpr (Ne.isUnit hne))
    have hdet_re : (Matrix.reindex e e M).det = 0 := by
      rw [det_reindex_self, hdet0]
    rw [l2CondNumber_eq_zero_of_det_eq_zero hdet_re, l2CondNumber_eq_zero_of_det_eq_zero hdet0]

private def consProdEquiv (α : Type*) (k : ℕ) : α × (Fin k → α) ≃ (Fin (k + 1) → α) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, Fin.tail f)
  left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
  right_inv f := Fin.cons_self_tail f

private theorem kroneckerPower_fin_succ_eq_reindex {m n α : Type*} [CommMonoid α]
    (A : Matrix m n α) (k : ℕ) :
    A.kroneckerPower (Fin (k + 1)) =
      Matrix.reindex (consProdEquiv m k) (consProdEquiv n k) (A ⊗ₖ A.kroneckerPower (Fin k)) := by
  ext i j
  simp only [kroneckerPower_apply, reindex_apply, submatrix_apply, Fin.prod_univ_succ]
  dsimp only [consProdEquiv]
  rw [kronecker_apply, kroneckerPower_apply]
  rfl

private theorem kroneckerPower_equiv_reindex {m n κ₁ κ₂ α : Type*} [CommMonoid α]
    [Fintype κ₁] [Fintype κ₂] (e : κ₂ ≃ κ₁) (A : Matrix m n α) :
    A.kroneckerPower κ₂ =
      Matrix.reindex (Equiv.arrowCongr e.symm (Equiv.refl m))
        (Equiv.arrowCongr e.symm (Equiv.refl n)) (A.kroneckerPower κ₁) := by
  ext v u
  simp only [kroneckerPower_apply, reindex_apply, submatrix_apply]
  exact (e.symm.prod_comp fun r ↦ A (v r) (u r)).symm

/-- Spectral norm of the $k$-fold Kronecker power `A.kroneckerPower (Fin k)`:
`‖A.kroneckerPower (Fin k)‖ = ‖A‖ ^ k`. -/
theorem l2_opNorm_kroneckerPow {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) (k : ℕ) :
    ‖A.kroneckerPower (Fin k)‖ = ‖A‖ ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, l2_opNorm_def]
    have hnorm (x : EuclideanSpace 𝕜 (Fin 0 → n)) :
        ‖(A.kroneckerPower (Fin 0)).toEuclideanLin x‖ = ‖x‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_unique,
        Fintype.sum_unique]
      simp [mulVec, dotProduct]
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul]; exact (hnorm x).le) ?_
    let u : EuclideanSpace 𝕜 (Fin 0 → n) := WithLp.toLp 2 (fun _ ↦ (1 : 𝕜))
    have hu : ‖u‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_unique]; simp [u]
    have hle := (A.kroneckerPower (Fin 0)).l2_opNorm_mulVec u
    change ‖(A.kroneckerPower (Fin 0)).toEuclideanLin u‖ ≤
      ‖A.kroneckerPower (Fin 0)‖ * ‖u‖ at hle
    rwa [hnorm, hu, mul_one] at hle
  | succ k ih =>
    rw [kroneckerPower_fin_succ_eq_reindex, l2_opNorm_eq_singularValues_zero,
      singularValues_reindex, ← l2_opNorm_eq_singularValues_zero, Matrix.l2_opNorm_kronecker, ih,
      pow_succ']

/-- Spectral norm of a general `κ`-fold Kronecker power:
`‖A.kroneckerPower κ‖ = ‖A‖ ^ Fintype.card κ`. -/
theorem l2_opNorm_kroneckerPower {m n κ 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] [Fintype κ] [DecidableEq κ] (A : Matrix m n 𝕜) :
    ‖A.kroneckerPower κ‖ = ‖A‖ ^ Fintype.card κ := by
  let e : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  rw [kroneckerPower_equiv_reindex e A, l2_opNorm_eq_singularValues_zero, singularValues_reindex,
    ← l2_opNorm_eq_singularValues_zero, l2_opNorm_kroneckerPow]

/-- Minimum singular value of the $k$-fold Kronecker power:
`(A.kroneckerPower (Fin k)).minSingularValue = A.minSingularValue ^ k`. -/
theorem minSingularValue_kroneckerPow {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) (k : ℕ) :
    (A.kroneckerPower (Fin k)).minSingularValue = A.minSingularValue ^ k := by
  induction k with
  | zero =>
    rw [pow_zero]
    obtain ⟨v, hv, hAv⟩ := exists_unit_minSingularValue (A.kroneckerPower (Fin 0))
    rw [← hAv]
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    have hvsq : ‖v‖ ^ 2 = 1 := by rw [hv, one_pow]
    rw [one_pow, ← hvsq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_unique, Fintype.sum_unique]
    simp [mulVec, dotProduct]
  | succ k ih =>
    rw [kroneckerPower_fin_succ_eq_reindex, minSingularValue_def, singularValues_reindex,
      ← Fintype.card_congr (consProdEquiv n k), ← minSingularValue_def,
      minSingularValue_kronecker, ih, pow_succ']

/-- Minimum singular value of a general `κ`-fold Kronecker power:
`(A.kroneckerPower κ).minSingularValue = A.minSingularValue ^ Fintype.card κ`. -/
theorem minSingularValue_kroneckerPower {m n κ 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] [Fintype κ] [DecidableEq κ] (A : Matrix m n 𝕜) :
    (A.kroneckerPower κ).minSingularValue = A.minSingularValue ^ Fintype.card κ := by
  let e : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  rw [kroneckerPower_equiv_reindex e A, minSingularValue_def, singularValues_reindex,
    ← Fintype.card_congr (Equiv.arrowCongr e.symm (Equiv.refl n)), ← minSingularValue_def,
    minSingularValue_kroneckerPow]

/-- Rectangular spectral condition number of the $k$-fold Kronecker power:
`rectL2CondNumber (A.kroneckerPower (Fin k)) = rectL2CondNumber A ^ k`. -/
theorem rectL2CondNumber_kroneckerPow {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) (k : ℕ) :
    rectL2CondNumber (A.kroneckerPower (Fin k)) = rectL2CondNumber A ^ k := by
  rw [rectL2CondNumber_def, rectL2CondNumber_def, l2_opNorm_kroneckerPow,
    minSingularValue_kroneckerPow, div_pow]

/-- Rectangular spectral condition number of a general `κ`-fold Kronecker power:
`rectL2CondNumber (A.kroneckerPower κ) = rectL2CondNumber A ^ Fintype.card κ`. -/
theorem rectL2CondNumber_kroneckerPower {m n κ 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] [Fintype κ] [DecidableEq κ] (A : Matrix m n 𝕜) :
    rectL2CondNumber (A.kroneckerPower κ) = rectL2CondNumber A ^ Fintype.card κ := by
  rw [rectL2CondNumber_def, rectL2CondNumber_def, l2_opNorm_kroneckerPower,
    minSingularValue_kroneckerPower, div_pow]

/-- Square spectral condition number of the $k$-fold Kronecker power:
`(A.kroneckerPower (Fin k)).l2CondNumber = A.l2CondNumber ^ k`. -/
theorem l2CondNumber_kroneckerPow {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) (k : ℕ) :
    (A.kroneckerPower (Fin k)).l2CondNumber = A.l2CondNumber ^ k := by
  induction k with
  | zero =>
    rw [pow_zero]
    have h1 : A.kroneckerPower (Fin 0) = (1 : Matrix (Fin 0 → n) (Fin 0 → n) 𝕜) := by
      ext i j; rw [Subsingleton.elim i j]; simp
    rw [h1, l2CondNumber_one]
  | succ k ih =>
    rw [kroneckerPower_fin_succ_eq_reindex, l2CondNumber_reindex, l2CondNumber_kronecker, ih,
      pow_succ']

/-- Square spectral condition number of a general `κ`-fold Kronecker power:
`(A.kroneckerPower κ).l2CondNumber = A.l2CondNumber ^ Fintype.card κ`. -/
theorem l2CondNumber_kroneckerPower {n κ 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Fintype κ] [DecidableEq κ] (A : Matrix n n 𝕜) :
    (A.kroneckerPower κ).l2CondNumber = A.l2CondNumber ^ Fintype.card κ := by
  let e : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  rw [kroneckerPower_equiv_reindex e A, l2CondNumber_reindex, l2CondNumber_kroneckerPow]

end KroneckerConditioning

end Papers.arxiv_2609_06152
