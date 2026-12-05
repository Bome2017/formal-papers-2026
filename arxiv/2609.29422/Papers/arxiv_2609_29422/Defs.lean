module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beata Deregowska, Barbara Lewandowska,
   "From Sidelnikov-Welch bounds to projection constants", arXiv:2609.29422,
   https://arxiv.org/abs/2609.29422. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EquiangularTightFrame.Basic
public import PaperLib.Analysis.MvPolynomial.FischerInner.Basic
public import PaperLib.Analysis.MvPolynomial.FischerInner.Discriminant
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Core Definitions for Sidelnikov–Welch Bounds and Projection Constants

This module introduces the definitions used throughout the formalization of Deregowska and
Lewandowska's paper *From Sidelnikov-Welch bounds to projection constants* (`arXiv:2609.29422`),
built directly on the shared `PaperLib` carriers `Matrix.IsETF`, `Matrix.IsTightFrameMatrix`,
`Matrix.frameCol`, `MvPolynomial.fischerInner`, `MvPolynomial.fischerNorm`, and
`MvPolynomial.diffOp`.

## Main definitions

- `Papers.arxiv_2609_29422.HasETF`: existence of a unit-norm equiangular tight frame of `N`
  vectors in `𝕜^m`.
- `Papers.arxiv_2609_29422.maximalETFCountReal`,
  `Papers.arxiv_2609_29422.maximalETFCountComplex`: the Gerzon maximal ETF sizes
  `M_ℝ = m(m+1)/2` and `M_ℂ = m^2`.
- `Papers.arxiv_2609_29422.HasMaximalRealETF`,
  `Papers.arxiv_2609_29422.HasMaximalComplexETF`: existence of a maximal ETF in `ℝ^m` or `ℂ^m`.
- `Papers.arxiv_2609_29422.IsBiangularTightFrame`: equal-norm tight frame whose distinct columns
  realize exactly two distinct coherence values.
- `Papers.arxiv_2609_29422.welchProjBound`: the König–Lewis–Lin / Foucart–Skrzypek upper bound
  `δ_{m,N}`.
- `Papers.arxiv_2609_29422.sidelnikovConstReal`,
  `Papers.arxiv_2609_29422.sidelnikovConstComplex`: the Sidelnikov–Welch constants
  `c_t(m, ℝ)` and `c_t(m, ℂ)`.
- `Papers.arxiv_2609_29422.realNormSqPoly`, `Papers.arxiv_2609_29422.laplacianOp`,
  `Papers.arxiv_2609_29422.powerSumPoly`: the norm-squared polynomial `‖x‖^2`, the algebraic
  Laplacian `Δ`, and the homogeneous even-power sum `P_t(x) = ∑ w_i ⟪u_i, x⟫^{2t}`.
-/

public section

namespace Papers.arxiv_2609_29422

open scoped BigOperators InnerProductSpace Matrix

section FrameDefs

/-- Existence of a unit-norm equiangular tight frame `ETF(m, N)` in `𝕜^m`, expressed via the
canonical `Matrix.IsETF` carrier with unit column norms `b = 1`. -/
def HasETF (𝕜 : Type*) [RCLike 𝕜] (m N : ℕ) : Prop :=
  ∃ (Φ : Matrix (Fin m) (Fin N) 𝕜) (A a : ℝ), Matrix.IsETF Φ A 1 a

/-- Defining equation for `HasETF`. -/
theorem hasETF_def (𝕜 : Type*) [RCLike 𝕜] (m N : ℕ) :
    HasETF 𝕜 m N = ∃ (Φ : Matrix (Fin m) (Fin N) 𝕜) (A a : ℝ), Matrix.IsETF Φ A 1 a := by rfl

/-- Characterization of `HasETF`. -/
@[simp] theorem hasETF_iff (𝕜 : Type*) [RCLike 𝕜] (m N : ℕ) :
    HasETF 𝕜 m N ↔ ∃ (Φ : Matrix (Fin m) (Fin N) 𝕜) (A a : ℝ), Matrix.IsETF Φ A 1 a := by rfl

/-- Maximal ETF cardinality in `ℝ^m`: `M_ℝ = m(m + 1) / 2`. -/
def maximalETFCountReal (m : ℕ) : ℕ :=
  m * (m + 1) / 2

/-- Defining equation for `maximalETFCountReal`. -/
theorem maximalETFCountReal_def (m : ℕ) :
    maximalETFCountReal m = m * (m + 1) / 2 := by rfl

/-- Evaluation lemma for `maximalETFCountReal`. -/
@[simp] theorem maximalETFCountReal_apply (m : ℕ) :
    maximalETFCountReal m = m * (m + 1) / 2 := by rfl

/-- Maximal ETF cardinality in `ℂ^m`: `M_ℂ = m^2`. -/
def maximalETFCountComplex (m : ℕ) : ℕ :=
  m ^ 2

/-- Defining equation for `maximalETFCountComplex`. -/
theorem maximalETFCountComplex_def (m : ℕ) :
    maximalETFCountComplex m = m ^ 2 := by rfl

/-- Evaluation lemma for `maximalETFCountComplex`. -/
@[simp] theorem maximalETFCountComplex_apply (m : ℕ) :
    maximalETFCountComplex m = m ^ 2 := by rfl

/-- Existence of a maximal real ETF in `ℝ^m` (consisting of `M_ℝ = m(m+1)/2` unit vectors). -/
def HasMaximalRealETF (m : ℕ) : Prop :=
  HasETF ℝ m (maximalETFCountReal m)

/-- Defining equation for `HasMaximalRealETF`. -/
theorem hasMaximalRealETF_def (m : ℕ) :
    HasMaximalRealETF m = HasETF ℝ m (maximalETFCountReal m) := by rfl

/-- Characterization of `HasMaximalRealETF`. -/
@[simp] theorem hasMaximalRealETF_iff (m : ℕ) :
    HasMaximalRealETF m ↔ HasETF ℝ m (maximalETFCountReal m) := by rfl

/-- Existence of a maximal complex ETF in `ℂ^m` (consisting of `M_ℂ = m^2` unit vectors). -/
def HasMaximalComplexETF (m : ℕ) : Prop :=
  HasETF ℂ m (maximalETFCountComplex m)

/-- Defining equation for `HasMaximalComplexETF`. -/
theorem hasMaximalComplexETF_def (m : ℕ) :
    HasMaximalComplexETF m = HasETF ℂ m (maximalETFCountComplex m) := by rfl

/-- Characterization of `HasMaximalComplexETF`. -/
@[simp] theorem hasMaximalComplexETF_iff (m : ℕ) :
    HasMaximalComplexETF m ↔ HasETF ℂ m (maximalETFCountComplex m) := by rfl

variable {𝕜 : Type*} [RCLike 𝕜]

/-- A matrix `Φ : Matrix (Fin m) (Fin N) 𝕜` forms an `(A, b, a₁, a₂)`-biangular tight frame if it
is an `A`-tight frame matrix whose columns all have squared norm `b > 0`, and whose pairwise
distinct-column inner-product norms take precisely the two distinct values `a₁ ≠ a₂`. -/
def IsBiangularTightFrame {m N : ℕ} (Φ : Matrix (Fin m) (Fin N) 𝕜) (A b a₁ a₂ : ℝ) : Prop :=
  Matrix.IsTightFrameMatrix Φ A ∧ 0 < b ∧ (∀ j : Fin N, ‖Matrix.frameCol Φ j‖ ^ 2 = b) ∧
    a₁ ≠ a₂ ∧
    (∀ j k : Fin N, j ≠ k →
      ‖⟪Matrix.frameCol Φ j, Matrix.frameCol Φ k⟫_𝕜‖ = a₁ ∨
      ‖⟪Matrix.frameCol Φ j, Matrix.frameCol Φ k⟫_𝕜‖ = a₂) ∧
    (∃ j k : Fin N, j ≠ k ∧ ‖⟪Matrix.frameCol Φ j, Matrix.frameCol Φ k⟫_𝕜‖ = a₁) ∧
    (∃ j k : Fin N, j ≠ k ∧ ‖⟪Matrix.frameCol Φ j, Matrix.frameCol Φ k⟫_𝕜‖ = a₂)

/-- Defining equation for `IsBiangularTightFrame`. -/
theorem isBiangularTightFrame_def {m N : ℕ} (Φ : Matrix (Fin m) (Fin N) 𝕜) (A b a₁ a₂ : ℝ) :
    IsBiangularTightFrame Φ A b a₁ a₂ =
      (Matrix.IsTightFrameMatrix Φ A ∧ 0 < b ∧ (∀ j : Fin N, ‖Matrix.frameCol Φ j‖ ^ 2 = b) ∧
        a₁ ≠ a₂ ∧
        (∀ j k : Fin N, j ≠ k →
          ‖⟪Matrix.frameCol Φ j, Matrix.frameCol Φ k⟫_𝕜‖ = a₁ ∨
          ‖⟪Matrix.frameCol Φ j, Matrix.frameCol Φ k⟫_𝕜‖ = a₂) ∧
        (∃ j k : Fin N, j ≠ k ∧ ‖⟪Matrix.frameCol Φ j, Matrix.frameCol Φ k⟫_𝕜‖ = a₁) ∧
        (∃ j k : Fin N, j ≠ k ∧ ‖⟪Matrix.frameCol Φ j, Matrix.frameCol Φ k⟫_𝕜‖ = a₂)) := by rfl

/-- Characterization of `IsBiangularTightFrame`. -/
@[simp] theorem isBiangularTightFrame_iff {m N : ℕ} (Φ : Matrix (Fin m) (Fin N) 𝕜)
    (A b a₁ a₂ : ℝ) :
    IsBiangularTightFrame Φ A b a₁ a₂ ↔
      Matrix.IsTightFrameMatrix Φ A ∧ 0 < b ∧ (∀ j : Fin N, ‖Matrix.frameCol Φ j‖ ^ 2 = b) ∧
        a₁ ≠ a₂ ∧
        (∀ j k : Fin N, j ≠ k →
          ‖⟪Matrix.frameCol Φ j, Matrix.frameCol Φ k⟫_𝕜‖ = a₁ ∨
          ‖⟪Matrix.frameCol Φ j, Matrix.frameCol Φ k⟫_𝕜‖ = a₂) ∧
        (∃ j k : Fin N, j ≠ k ∧ ‖⟪Matrix.frameCol Φ j, Matrix.frameCol Φ k⟫_𝕜‖ = a₁) ∧
        (∃ j k : Fin N, j ≠ k ∧ ‖⟪Matrix.frameCol Φ j, Matrix.frameCol Φ k⟫_𝕜‖ = a₂) := by rfl

/-- The König–Lewis–Lin / Foucart–Skrzypek upper bound
`δ_{m,N} = (m / N) * (1 + √((N - 1)(N - m) / m))`. -/
noncomputable def welchProjBound (m N : ℕ) : ℝ :=
  ((m : ℝ) / (N : ℝ)) * (1 + Real.sqrt (((N : ℝ) - 1) * ((N : ℝ) - (m : ℝ)) / (m : ℝ)))

/-- Defining equation for `welchProjBound`. -/
theorem welchProjBound_def (m N : ℕ) :
    welchProjBound m N =
      ((m : ℝ) / (N : ℝ)) *
        (1 + Real.sqrt (((N : ℝ) - 1) * ((N : ℝ) - (m : ℝ)) / (m : ℝ))) := by rfl

/-- Evaluation lemma for `welchProjBound`. -/
@[simp] theorem welchProjBound_apply (m N : ℕ) :
    welchProjBound m N =
      ((m : ℝ) / (N : ℝ)) *
        (1 + Real.sqrt (((N : ℝ) - 1) * ((N : ℝ) - (m : ℝ)) / (m : ℝ))) := by rfl

end FrameDefs

section SidelnikovDefs

/-- The real Sidelnikov–Welch constant
`c_t(m, ℝ) = ∏_{k=0}^{t-1} (2k + 1) / (m + 2k)`. -/
noncomputable def sidelnikovConstReal (t m : ℕ) : ℝ :=
  ∏ k ∈ Finset.range t, ((2 * k + 1 : ℝ) / ((m : ℝ) + 2 * k))

/-- Defining equation for `sidelnikovConstReal`. -/
theorem sidelnikovConstReal_def (t m : ℕ) :
    sidelnikovConstReal t m =
      ∏ k ∈ Finset.range t, ((2 * k + 1 : ℝ) / ((m : ℝ) + 2 * k)) := by rfl

/-- Base value `c_0(m, ℝ) = 1`. -/
@[simp] theorem sidelnikovConstReal_zero (m : ℕ) : sidelnikovConstReal 0 m = 1 := by
  simp [sidelnikovConstReal_def]

/-- Recursive step `c_{t+1}(m, ℝ) = c_t(m, ℝ) * ((2t + 1) / (m + 2t))`. -/
theorem sidelnikovConstReal_succ (t m : ℕ) :
    sidelnikovConstReal (t + 1) m =
      sidelnikovConstReal t m * ((2 * (t : ℝ) + 1) / ((m : ℝ) + 2 * (t : ℝ))) := by
  rw [sidelnikovConstReal_def, sidelnikovConstReal_def, Finset.prod_range_succ]

/-- The complex Sidelnikov–Welch constant
`c_t(m, ℂ) = 1 / Nat.choose (m + t - 1) t`. -/
noncomputable def sidelnikovConstComplex (t m : ℕ) : ℝ :=
  ((Nat.choose (m + t - 1) t : ℝ))⁻¹

/-- Defining equation for `sidelnikovConstComplex`. -/
theorem sidelnikovConstComplex_def (t m : ℕ) :
    sidelnikovConstComplex t m = ((Nat.choose (m + t - 1) t : ℝ))⁻¹ := by rfl

/-- Base value `c_0(m, ℂ) = 1`. -/
@[simp] theorem sidelnikovConstComplex_zero (m : ℕ) : sidelnikovConstComplex 0 m = 1 := by
  simp [sidelnikovConstComplex_def]

/-- Recursive step `c_{t+1}(m, ℂ) = c_t(m, ℂ) * ((t + 1) / (m + t))` for `m ≥ 1`. -/
theorem sidelnikovConstComplex_succ {m : ℕ} (hm : 1 ≤ m) (t : ℕ) :
    sidelnikovConstComplex (t + 1) m =
      sidelnikovConstComplex t m * (((t : ℝ) + 1) / ((m : ℝ) + (t : ℝ))) := by
  rw [sidelnikovConstComplex_def, sidelnikovConstComplex_def]
  have h1 : m + (t + 1) - 1 = m + t := by omega
  have h2 : m + t - 1 + 1 = m + t := by omega
  rw [h1]
  have hbin : (m + t).choose (t + 1) * (t + 1) = (m + t - 1).choose t * (m + t) := by
    have := Nat.add_one_mul_choose_eq (m + t - 1) t
    rw [h2] at this
    linarith
  have hpos1 : (0 : ℝ) < ((m + t).choose (t + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hpos2 : (0 : ℝ) < ((m + t - 1).choose t : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hpos3 : (0 : ℝ) < (m : ℝ) + (t : ℝ) := by
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    positivity
  have hbinR : ((m + t).choose (t + 1) : ℝ) * ((t : ℝ) + 1) =
      ((m + t - 1).choose t : ℝ) * ((m : ℝ) + (t : ℝ)) := by
    exact_mod_cast hbin
  field_simp [hpos1.ne', hpos2.ne', hpos3.ne']
  linarith

end SidelnikovDefs

section PolynomialDefs

/-- The Euclidean norm-squared polynomial `‖x‖^2 = ∑_{i : Fin m} X_i^2` in
`MvPolynomial (Fin m) ℝ`. -/
noncomputable def realNormSqPoly (m : ℕ) : MvPolynomial (Fin m) ℝ :=
  ∑ i : Fin m, (MvPolynomial.X i) ^ 2

/-- Defining equation for `realNormSqPoly`. -/
theorem realNormSqPoly_def (m : ℕ) :
    realNormSqPoly m = ∑ i : Fin m, (MvPolynomial.X i) ^ 2 := by rfl

/-- Evaluation of `realNormSqPoly m` at `x : EuclideanSpace ℝ (Fin m)` equals `‖x‖^2`. -/
@[simp] theorem eval_realNormSqPoly (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    MvPolynomial.eval (fun i ↦ x i) (realNormSqPoly m) = ‖x‖ ^ 2 := by
  rw [realNormSqPoly_def, map_sum, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- The algebraic Laplacian `Δ = ∑_{i : Fin m} ∂_i^2` on `MvPolynomial (Fin m) ℝ`, defined via
`MvPolynomial.diffOp (realNormSqPoly m)`. -/
noncomputable def laplacianOp (m : ℕ) :
    MvPolynomial (Fin m) ℝ →ₗ[ℝ] MvPolynomial (Fin m) ℝ :=
  MvPolynomial.diffOp (realNormSqPoly m)

/-- Defining equation for `laplacianOp`. -/
theorem laplacianOp_def (m : ℕ) :
    laplacianOp m = MvPolynomial.diffOp (realNormSqPoly m) := by rfl

/-- Action of `laplacianOp m` as the sum of second partial derivatives `∑ i, ∂_i (∂_i f)`. -/
theorem laplacianOp_apply (m : ℕ) (f : MvPolynomial (Fin m) ℝ) :
    laplacianOp m f = ∑ i : Fin m, MvPolynomial.pderiv i (MvPolynomial.pderiv i f) := by
  rw [laplacianOp_def, realNormSqPoly_def, map_sum]
  simp only [LinearMap.coe_sum, Finset.sum_apply, sq, map_mul, MvPolynomial.diffOp_X,
    mul_apply_eq_comp, Derivation.coeFn_coe]

/-- The homogeneous polynomial `P_t(x) = ∑_{i : Fin N} w_i ⟪u_i, x⟫^{2t}` of degree `2t`
associated to vectors `u : Fin N → EuclideanSpace ℝ (Fin m)` and weights `w : Fin N → ℝ`. -/
noncomputable def powerSumPoly {m N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin m))
    (w : Fin N → ℝ) (t : ℕ) : MvPolynomial (Fin m) ℝ :=
  ∑ i : Fin N, w i • (MvPolynomial.dotLinearForm (fun j ↦ u i j)) ^ (2 * t)

/-- Defining equation for `powerSumPoly`. -/
theorem powerSumPoly_def {m N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin m))
    (w : Fin N → ℝ) (t : ℕ) :
    powerSumPoly u w t =
      ∑ i : Fin N, w i • (MvPolynomial.dotLinearForm (fun j ↦ u i j)) ^ (2 * t) := by rfl

/-- Evaluation of `powerSumPoly u w t` at `x : EuclideanSpace ℝ (Fin m)`. -/
@[simp] theorem eval_powerSumPoly {m N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin m))
    (w : Fin N → ℝ) (t : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    MvPolynomial.eval (fun j ↦ x j) (powerSumPoly u w t) =
      ∑ i : Fin N, w i * (⟪u i, x⟫_ℝ) ^ (2 * t) := by
  rw [powerSumPoly_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, map_pow,
    MvPolynomial.eval_dotLinearForm, PiLp.inner_apply]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

end PolynomialDefs

end Papers.arxiv_2609_29422
