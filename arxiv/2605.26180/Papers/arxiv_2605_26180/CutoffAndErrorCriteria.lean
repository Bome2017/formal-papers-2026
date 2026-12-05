/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Zhang, Jia-Yin Peng, Bing-Zhao Li,
   "Graph Fractional Fourier Transform: A Unified and Efficient Sampling Theory",
   arXiv:2605.26180 (v1), https://arxiv.org/abs/2605.26180v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_26180.SamplingRecovery
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.NumericalAnalysis.PseudoinverseConditioning

import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Fractional Cutoff Frequency and Reconstruction-Error Sampling Criteria

Optimal graph fractional sampling criteria based on cutoff-frequency maximization (MaxCut),
minimum-singular-value maximization (MaxSigMin), and error-covariance trace minimization (MinTrac),
with their Rayleigh-quotient, E-optimal, and A-optimal localization-operator formulations from
Section 4.1–4.2 and Table 1 (Rows 1–3) of *Graph Fractional Fourier Transform: A Unified and
Efficient Sampling Theory* (`arXiv:2605.26180v1`) under standard Lean axioms.

## Main declarations

* `fracShiftMatrix_conjTranspose_pow_mul_pow`, `fracShiftMatrix_pow_even`,
  `isHermitian_fracShiftMatrix_pow_even`, `posSemidef_fracShiftMatrix_pow_even`,
  `cutoffSubmatrix`, `isHermitian_cutoffSubmatrix`, `posSemidef_cutoffSubmatrix`, `cutoffMinEig`,
  `cutoffMinEig_of_nonempty`, `cutoffMinEig_nonneg`, `cutoffFreq`, `cutoffFreq_nonneg`.
* `isVertexLimited_inclMatrix_toEuclideanLin`, `norm_inclMatrix_toEuclideanLin`,
  `inclMatrix_toEuclideanLin_apply`, `norm_fracShiftMatrix_pow_sq_eq_inner_cutoffSubmatrix`,
  `cutoffFreq_le_rayleigh`, `exists_worstCaseAmbiguity_signal`, `worstCaseAmbiguitySignal`,
  `worstCaseAmbiguitySignal_apply`, `worstCaseAmbiguitySignal_attains_cutoffFreq`,
  `maxCutEnergyScore`, `sum_maxCutEnergyScore_sdiff`, `cutoffMinEig_mono`, `cutoffFreq_mono`,
  `cutoffMinEig_pos_of_posDef`, `cutoffSubmatrix_inv_l2_opNorm`,
  `cutoffMinEig_le_iff_inv_l2_opNorm_le`, `cutoffFreq_le_iff_inv_l2_opNorm_le`,
  `maxCut_greedy_le_iff_inv_l2_opNorm_le`.
* `mpReconMatrix_noisy_error_eq`, `maxSigMin_error_norm_le`,
  `singularValues_submatrixSlice_eq_conjTranspose`,
  `singularValues_spectralLimiting_mul_inclMatrix`,
  `singularValues_spectralLimiting_mul_vertexLimiting`,
  `minPosSingularValue_spectralLimiting_mul_vertexLimiting_eq`,
  `minSingularValue_spectralLimiting_mul_vertexLimiting_eq_zero_of_card_lt`,
  `PermitsPerfectRecovery.subset`, `minSingularValue_submatrixSlice_pos`,
  `l2_opNorm_pinv_spectralLimiting_mul_inclMatrix`,
  `l2_opNorm_pinv_submatrixSlice_eq_inv_minSingularValue`, `maxSigMin_pinv_l2_opNorm_eq`,
  `maxSigMin_le_iff_pinv_l2_opNorm_le`, `maxSigMin_greedy_le_iff_pinv_l2_opNorm_le`.
* `submatrixSlice_spectralLimiting_eq_mul_conjTranspose`,
  `isUnit_conjTranspose_mul_submatrixSlice`, `minTrac_errorCov_trace_eq_cyclic`,
  `minTrac_cyclic_trace_eq_inv_trace`, `minTrac_errorCov_trace_eq_inv_trace`,
  `minTrac_inv_trace_eq_pinv_submatrixSlice_trace`,
  `isUnit_submatrixSlice_spectralLimiting_of_card_eq`,
  `not_isUnit_submatrixSlice_spectralLimiting_of_card_lt`,
  `minTrac_inv_trace_eq_inv_submatrixSlice_trace`, `minTrac_greedy_le_iff_pinv_trace_le`,
  `minTrac_greedy_le_iff_inv_trace_le`.

## Source correspondence

* `elsarticle-template.tex`: Section 4.1 (`\label{OptimalSampling}`, lines 555–625, Equation (24),
  Rayleigh-quotient identities, worst-case ambiguity signal `\phi^*_k`, `\eqref{S0}`, `\eqref{y0}`),
  Section 4.2 (lines 628–757, `\eqref{S1}`, `\eqref{y1}`, `\eqref{SJ2}`, `\eqref{y2}`), and Table 1
  (`\label{SMOFLO}`, lines 960–979, Rows 1–3).

## Formalization Notes

* Section 4.1 Eq. (26) `\eqref{y0}` (line 615) writes `\lambda_{\min}((L^\alpha)^{2k}_{S_m^c})(y)`
  whereas prose (line 606) maximizes `|\phi^*_k(y)|^2` and lookahead uses `S_m \cup \{y\}`; lines
  622–623 omit `S \ne \emptyset, V` invertibility guards. Section 4.2 line 689 equates
  `\sigma_{\min}(F^{-\alpha}_{S F})` with the ambient `\sigma_{\min}(B_F^\alpha D_S)`, which
  vanishes whenever `|F| < N`; Eq. (28) `\eqref{y1}` (line 675) writes `\argmin` instead of
  `\argmax`. In Eqs. `\eqref{SJ2}` and `\eqref{y2}`, `F^\alpha_{S F}` denotes
  `(F^{-\alpha}_{S F})^\mathrm{H}` and `(T^\alpha_S)^{-1}` requires `|S| = |F|`. See
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open Complex Matrix
open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2605_26180

/-! ### 1. Cutoff Frequency, Rayleigh Quotient, and MaxCut E-Optimal Equivalence -/

section MaxCut

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma toEuclideanLin_mul_rect {l m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix l m ℂ) (B : Matrix m n ℂ) :
    (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin := by
  ext x l₀; change ((A * B) *ᵥ x.ofLp) l₀ = (A *ᵥ (B *ᵥ x.ofLp)) l₀; rw [Matrix.mulVec_mulVec]

private lemma toEuclideanLin_mul_rect_apply {l m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix l m ℂ) (B : Matrix m n ℂ)
    (x : EuclideanSpace ℂ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [toEuclideanLin_mul_rect, LinearMap.comp_apply]

private def linearIsometryOfConjTransposeMulSelf {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {U : Matrix m n ℂ} (hU : Uᴴ * U = 1) :
    EuclideanSpace ℂ n →ₗᵢ[ℂ] EuclideanSpace ℂ m :=
  U.toEuclideanLin.isometryOfInner fun x y ↦ by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      ← toEuclideanLin_mul_rect_apply, hU, Matrix.toLpLin_one, LinearMap.id_apply]

private lemma sq_rpow_inv_two_mul {q : ℝ} (hq : 0 ≤ q) (k : ℕ) :
    (q ^ 2) ^ ((2 * k : ℝ)⁻¹) = q ^ ((k : ℝ)⁻¹) := by
  rw [← Real.rpow_natCast q 2, ← Real.rpow_mul hq]
  congr 1; rw [Nat.cast_ofNat, mul_inv, mul_inv_cancel_left₀ two_ne_zero]

private lemma fracLocalizationMatrix_pow (Fα : unitaryGroup V ℂ) (w : V → ℝ) :
    ∀ m : ℕ, fracLocalizationMatrix Fα w ^ m = fracLocalizationMatrix Fα (fun i ↦ w i ^ m)
  | 0 => by
    have hFhF : (Fα : Matrix V V ℂ)ᴴ * (Fα : Matrix V V ℂ) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp Fα.2
    simp [fracLocalizationMatrix_def, hFhF]
  | m + 1 => by
    rw [pow_succ, fracLocalizationMatrix_pow Fα w m, fracLocalizationMatrix_mul]
    exact congrArg (fracLocalizationMatrix Fα) (funext fun i ↦ (pow_succ (w i) m).symm)

/-- Hermitian power product `((L^α)ᴴ)^k * (L^α)^k = (L^α)^(2 * k)` for `fracShiftMatrix`. -/
theorem fracShiftMatrix_conjTranspose_pow_mul_pow (Fα : unitaryGroup V ℂ) (δ : V → ℝ) (α : ℝ)
    (k : ℕ) : ((fracShiftMatrix Fα δ α)ᴴ ^ k) * (fracShiftMatrix Fα δ α ^ k) =
      fracShiftMatrix Fα δ α ^ (2 * k) := by
  rw [(isHermitian_fracShiftMatrix Fα δ α).eq, ← pow_add, two_mul]

/-- Even power expansion `(L^α)^(2 * k) = T^α((δ^α)^(2 * k))`. -/
theorem fracShiftMatrix_pow_even (Fα : unitaryGroup V ℂ) (δ : V → ℝ) (α : ℝ) (k : ℕ) :
    fracShiftMatrix Fα δ α ^ (2 * k) =
      fracLocalizationMatrix Fα (fun i ↦ (δ i ^ α) ^ (2 * k)) := by
  rw [← fracLocalizationMatrix_rpow, fracLocalizationMatrix_pow]

/-- Every even power `fracShiftMatrix Fα δ α ^ (2 * k)` is Hermitian. -/
theorem isHermitian_fracShiftMatrix_pow_even (Fα : unitaryGroup V ℂ) (δ : V → ℝ) (α : ℝ)
    (k : ℕ) : (fracShiftMatrix Fα δ α ^ (2 * k)).IsHermitian := by
  rw [fracShiftMatrix_pow_even]; exact isHermitian_fracLocalizationMatrix Fα _

/-- Every even power `fracShiftMatrix Fα δ α ^ (2 * k)` is positive semidefinite. -/
theorem posSemidef_fracShiftMatrix_pow_even (Fα : unitaryGroup V ℂ) (δ : V → ℝ) (α : ℝ)
    (k : ℕ) : (fracShiftMatrix Fα δ α ^ (2 * k)).PosSemidef := by
  rw [fracShiftMatrix_pow_even]
  exact posSemidef_fracLocalizationMatrix Fα fun i ↦ by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k

/-- Principal submatrix `((L^α)^(2 * k))_{S^c}` on the unsampled complement `Finset.univ \ S`. -/
def cutoffSubmatrix (Fα : unitaryGroup V ℂ) (δ : V → ℝ) (α : ℝ) (k : ℕ) (S : Finset V) :
    Matrix (Finset.univ \ S : Finset V) (Finset.univ \ S : Finset V) ℂ :=
  submatrixSlice (fracShiftMatrix Fα δ α ^ (2 * k)) (Finset.univ \ S) (Finset.univ \ S)

/-- Definitional expansion of `cutoffSubmatrix`. -/
theorem cutoffSubmatrix_def (Fα : unitaryGroup V ℂ) (δ : V → ℝ) (α : ℝ) (k : ℕ) (S : Finset V) :
    cutoffSubmatrix Fα δ α k S =
      submatrixSlice (fracShiftMatrix Fα δ α ^ (2 * k)) (Finset.univ \ S) (Finset.univ \ S) := by
  rw [cutoffSubmatrix]

/-- Entrywise evaluation of `cutoffSubmatrix`. -/
@[simp]
theorem cutoffSubmatrix_apply (Fα : unitaryGroup V ℂ) (δ : V → ℝ) (α : ℝ) (k : ℕ) (S : Finset V)
    (u v : (Finset.univ \ S : Finset V)) :
    cutoffSubmatrix Fα δ α k S u v = (fracShiftMatrix Fα δ α ^ (2 * k)) u.1 v.1 := by
  rw [cutoffSubmatrix_def, submatrixSlice_apply]

/-- Identification of `cutoffSubmatrix` with the principal `S^c` submatrix of the `(2 * k)`-th
power of `fracLocalizationMatrix Fα (fun i ↦ δ i ^ α)`. -/
theorem cutoffSubmatrix_eq_submatrixSlice_fracLocalizationMatrix (Fα : unitaryGroup V ℂ)
    (δ : V → ℝ) (α : ℝ) (k : ℕ) (S : Finset V) :
    cutoffSubmatrix Fα δ α k S =
      submatrixSlice (fracLocalizationMatrix Fα (fun i ↦ δ i ^ α) ^ (2 * k))
        (Finset.univ \ S) (Finset.univ \ S) := by
  rw [cutoffSubmatrix_def, fracLocalizationMatrix_rpow]

/-- The principal complement submatrix `cutoffSubmatrix Fα δ α k S` is Hermitian. -/
theorem isHermitian_cutoffSubmatrix (Fα : unitaryGroup V ℂ) (δ : V → ℝ) (α : ℝ) (k : ℕ)
    (S : Finset V) : (cutoffSubmatrix Fα δ α k S).IsHermitian := by
  rw [cutoffSubmatrix_def]
  exact IsHermitian.submatrixSlice (isHermitian_fracShiftMatrix_pow_even Fα δ α k) (Finset.univ \ S)

/-- The principal complement submatrix `cutoffSubmatrix Fα δ α k S` is positive semidefinite. -/
theorem posSemidef_cutoffSubmatrix (Fα : unitaryGroup V ℂ) (δ : V → ℝ) (α : ℝ) (k : ℕ)
    (S : Finset V) : (cutoffSubmatrix Fα δ α k S).PosSemidef := by
  rw [cutoffSubmatrix_def]
  exact PosSemidef.submatrixSlice (posSemidef_fracShiftMatrix_pow_even Fα δ α k) (Finset.univ \ S)

/-- Smallest eigenvalue `λ_min(((L^α)^(2 * k))_{S^c})` on nonempty `Finset.univ \ S`, else `0`. -/
def cutoffMinEig (Fα : unitaryGroup V ℂ) (δ : V → ℝ) (α : ℝ) (k : ℕ) (S : Finset V) : ℝ :=
  if hne : (Finset.univ \ S).Nonempty then
    have : Nonempty (Finset.univ \ S : Finset V) := hne.to_subtype
    (isHermitian_cutoffSubmatrix Fα δ α k S).minEigenvalue
  else 0

/-- Definitional expansion of `cutoffMinEig`. -/
theorem cutoffMinEig_def (Fα : unitaryGroup V ℂ) (δ : V → ℝ) (α : ℝ) (k : ℕ) (S : Finset V) :
    cutoffMinEig Fα δ α k S = if hne : (Finset.univ \ S).Nonempty then
      have : Nonempty (Finset.univ \ S : Finset V) := hne.to_subtype
      (isHermitian_cutoffSubmatrix Fα δ α k S).minEigenvalue else 0 := by rw [cutoffMinEig]

/-- On a nonempty complement `Finset.univ \ S`, `cutoffMinEig` equals `minEigenvalue`. -/
theorem cutoffMinEig_of_nonempty (Fα : unitaryGroup V ℂ) (δ : V → ℝ) (α : ℝ) (k : ℕ)
    {S : Finset V} (hne : (Finset.univ \ S).Nonempty) :
    have : Nonempty (Finset.univ \ S : Finset V) := hne.to_subtype
    cutoffMinEig Fα δ α k S = (isHermitian_cutoffSubmatrix Fα δ α k S).minEigenvalue := by
  rw [cutoffMinEig, dite_eq_left hne]

/-- When `Finset.univ \ S` is empty, `cutoffMinEig` evaluates to `0`. -/
@[simp] theorem cutoffMinEig_of_not_nonempty (Fα : unitaryGroup V ℂ) (δ : V → ℝ) (α : ℝ) (k : ℕ)
    {S : Finset V} (h : ¬ (Finset.univ \ S).Nonempty) :
    cutoffMinEig Fα δ α k S = 0 := by rw [cutoffMinEig, dite_eq_right h]

/-- `cutoffMinEig` is unconditionally nonnegative. -/
theorem cutoffMinEig_nonneg (Fα : unitaryGroup V ℂ) (δ : V → ℝ) (α : ℝ) (k : ℕ) (S : Finset V) :
    0 ≤ cutoffMinEig Fα δ α k S := by
  by_cases hne : (Finset.univ \ S).Nonempty
  · have : Nonempty (Finset.univ \ S : Finset V) := hne.to_subtype
    rw [cutoffMinEig_of_nonempty Fα δ α k hne]
    exact (isHermitian_cutoffSubmatrix Fα δ α k S).posSemidef_iff_minEigenvalue_nonneg.mp
      (posSemidef_cutoffSubmatrix Fα δ α k S)
  · rw [cutoffMinEig_of_not_nonempty Fα δ α k hne]

/-- Fractional `k`-th order cutoff frequency `Ω_k(S) = λ_min(((L^α)^(2 * k))_{S^c})^(1 / (2 * k))`
for `k ≠ 0` (guarded to `0` at `k = 0`). -/
def cutoffFreq (Fα : unitaryGroup V ℂ) (δ : V → ℝ) (α : ℝ) (k : ℕ) (S : Finset V) : ℝ :=
  if k = 0 then 0 else cutoffMinEig Fα δ α k S ^ ((2 * k : ℝ)⁻¹)

/-- Definitional expansion of `cutoffFreq`. -/
theorem cutoffFreq_def (Fα : unitaryGroup V ℂ) (δ : V → ℝ) (α : ℝ) (k : ℕ) (S : Finset V) :
    cutoffFreq Fα δ α k S =
      if k = 0 then 0 else cutoffMinEig Fα δ α k S ^ ((2 * k : ℝ)⁻¹) := by rw [cutoffFreq]

/-- At order `k = 0`, `cutoffFreq` evaluates to `0`. -/
@[simp] theorem cutoffFreq_zero (Fα : unitaryGroup V ℂ) (δ : V → ℝ) (α : ℝ) (S : Finset V) :
    cutoffFreq Fα δ α 0 S = 0 := by rw [cutoffFreq, ite_eq_left rfl]

/-- For `k ≠ 0`, `cutoffFreq` equals `cutoffMinEig Fα δ α k S ^ ((2 * k : ℝ)⁻¹)`. -/
theorem cutoffFreq_of_ne_zero (Fα : unitaryGroup V ℂ) (δ : V → ℝ) (α : ℝ) {k : ℕ} (hk : k ≠ 0)
    (S : Finset V) : cutoffFreq Fα δ α k S = cutoffMinEig Fα δ α k S ^ ((2 * k : ℝ)⁻¹) := by
  rw [cutoffFreq, ite_eq_right hk]

/-- `cutoffFreq` is unconditionally nonnegative. -/
theorem cutoffFreq_nonneg (Fα : unitaryGroup V ℂ) (δ : V → ℝ) (α : ℝ) (k : ℕ) (S : Finset V) :
    0 ≤ cutoffFreq Fα δ α k S := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [cutoffFreq_of_ne_zero Fα δ α hk]; exact Real.rpow_nonneg (cutoffMinEig_nonneg Fα δ α k S) _

/-- Zero-extending any `T`-vector by `inclMatrix T` produces a `T`-vertex-limited signal. -/
theorem isVertexLimited_inclMatrix_toEuclideanLin (T : Finset V) (ψ : EuclideanSpace ℂ T) :
    IsVertexLimited T ((inclMatrix T).toEuclideanLin ψ) := by
  rw [isVertexLimited_iff, vertexLimiting_eq_inclMatrix_mul_conjTranspose,
    ← toEuclideanLin_mul_rect_apply, Matrix.mul_assoc, inclMatrix_conjTranspose_mul_self,
    Matrix.mul_one]

/-- Coordinate inclusion `inclMatrix T` preserves Euclidean norm. -/
@[simp] theorem norm_inclMatrix_toEuclideanLin (T : Finset V) (ψ : EuclideanSpace ℂ T) :
    ‖(inclMatrix T).toEuclideanLin ψ‖ = ‖ψ‖ :=
  (linearIsometryOfConjTransposeMulSelf (inclMatrix_conjTranspose_mul_self T)).norm_map ψ

omit [Fintype V] in
/-- Pointwise zero-extension formula for `(inclMatrix T).toEuclideanLin ψ`. -/
theorem inclMatrix_toEuclideanLin_apply (T : Finset V) (ψ : EuclideanSpace ℂ T) (v : V) :
    (inclMatrix T).toEuclideanLin ψ v = if hv : v ∈ T then ψ ⟨v, hv⟩ else 0 := by
  change (inclMatrix T *ᵥ ψ.ofLp) v = _; simp only [Matrix.mulVec, dotProduct, inclMatrix_apply]
  split_ifs with hv
  · rw [Finset.sum_eq_single ⟨v, hv⟩]
    · simp
    · intro s _ hs; simp [show v ≠ s.1 from fun h ↦ hs (Subtype.ext h.symm)]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · exact Finset.sum_eq_zero fun s _ ↦ by simp [show v ≠ s.1 from fun h ↦ hv (h ▸ s.2)]

private lemma inclMatrix_toEuclideanLin_conjTranspose_of_isVertexLimited {T : Finset V}
    {φ : EuclideanSpace ℂ V} (hφ : IsVertexLimited T φ) :
    (inclMatrix T).toEuclideanLin ((inclMatrix T)ᴴ.toEuclideanLin φ) = φ := by
  rw [← toEuclideanLin_mul_rect_apply, ← vertexLimiting_eq_inclMatrix_mul_conjTranspose,
    (isVertexLimited_iff T φ).mp hφ]

/-- Quadratic identity equating `‖(L^α)^k (inclMatrix (univ \ S) ψ)‖ ^ 2` with
`Re ⟪ψ, cutoffSubmatrix ψ⟫_ℂ`. -/
theorem norm_fracShiftMatrix_pow_sq_eq_inner_cutoffSubmatrix (Fα : unitaryGroup V ℂ)
    (δ : V → ℝ) (α : ℝ) (k : ℕ) (S : Finset V)
    (ψ : EuclideanSpace ℂ (Finset.univ \ S : Finset V)) :
    ‖(fracShiftMatrix Fα δ α ^ k).toEuclideanLin
        ((inclMatrix (Finset.univ \ S)).toEuclideanLin ψ)‖ ^ 2 =
      RCLike.re ⟪ψ, (cutoffSubmatrix Fα δ α k S).toEuclideanLin ψ⟫_ℂ := by
  let L : Matrix V V ℂ := fracShiftMatrix Fα δ α
  let J : Matrix V (Finset.univ \ S : Finset V) ℂ := inclMatrix (Finset.univ \ S)
  rw [← toEuclideanLin_mul_rect_apply]
  have hmat : (L ^ k * J)ᴴ * (1 : Matrix V V ℂ) * (L ^ k * J) = cutoffSubmatrix Fα δ α k S := by
    calc (L ^ k * J)ᴴ * (1 : Matrix V V ℂ) * (L ^ k * J)
        = Jᴴ * (Lᴴ ^ k * L ^ k) * J := by
          rw [Matrix.mul_one, conjTranspose_mul, conjTranspose_pow]; simp only [Matrix.mul_assoc]
      _ = Jᴴ * (L ^ (2 * k)) * J := by rw [fracShiftMatrix_conjTranspose_pow_mul_pow]
      _ = cutoffSubmatrix Fα δ α k S := by
          rw [inclMatrix_conjTranspose_mul_mul_inclMatrix, cutoffSubmatrix_def]
  have hinner : ⟪(L ^ k * J).toEuclideanLin ψ, (L ^ k * J).toEuclideanLin ψ⟫_ℂ =
      ⟪ψ, (cutoffSubmatrix Fα δ α k S).toEuclideanLin ψ⟫_ℂ := by
    have hid := Matrix.inner_toEuclideanLin_toEuclideanLin (L ^ k * J) (1 : Matrix V V ℂ) ψ
    rwa [Matrix.toLpLin_one, LinearMap.id_apply, hmat] at hid
  simpa only [inner_self_eq_norm_sq] using congrArg RCLike.re hinner

/-- Rayleigh-quotient lower bound on `(‖(L^α)^k φ‖ / ‖φ‖)^(1 / k)` for nonzero `φ` supported on
`Finset.univ \ S`. -/
theorem cutoffFreq_le_rayleigh (Fα : unitaryGroup V ℂ) (δ : V → ℝ) (α : ℝ) {k : ℕ} (hk : k ≠ 0)
    {S : Finset V} (hne : (Finset.univ \ S).Nonempty) {φ : EuclideanSpace ℂ V}
    (hφ : IsVertexLimited (Finset.univ \ S) φ) (hφ0 : φ ≠ 0) :
    cutoffFreq Fα δ α k S ≤
      (‖(fracShiftMatrix Fα δ α ^ k).toEuclideanLin φ‖ / ‖φ‖) ^ ((k : ℝ)⁻¹) := by
  have : Nonempty (Finset.univ \ S : Finset V) := hne.to_subtype
  let ψ : EuclideanSpace ℂ (Finset.univ \ S : Finset V) :=
    (inclMatrix (Finset.univ \ S))ᴴ.toEuclideanLin φ
  have hJψ : (inclMatrix (Finset.univ \ S)).toEuclideanLin ψ = φ :=
    inclMatrix_toEuclideanLin_conjTranspose_of_isVertexLimited hφ
  have hsq_le : cutoffMinEig Fα δ α k S * ‖φ‖ ^ 2 ≤
      ‖(fracShiftMatrix Fα δ α ^ k).toEuclideanLin φ‖ ^ 2 := by
    rw [← hJψ, norm_inclMatrix_toEuclideanLin, norm_fracShiftMatrix_pow_sq_eq_inner_cutoffSubmatrix,
      cutoffMinEig_of_nonempty Fα δ α k hne]
    exact (isHermitian_cutoffSubmatrix Fα δ α k S).minEigenvalue_mul_norm_sq_le_re_inner ψ
  have hdiv_sq : cutoffMinEig Fα δ α k S ≤
      (‖(fracShiftMatrix Fα δ α ^ k).toEuclideanLin φ‖ / ‖φ‖) ^ 2 := by
    rwa [div_pow, le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hφ0))]
  rw [cutoffFreq_of_ne_zero Fα δ α hk,
    ← sq_rpow_inv_two_mul (div_nonneg (norm_nonneg _) (norm_nonneg _)) k]
  exact Real.rpow_le_rpow (cutoffMinEig_nonneg Fα δ α k S) hdiv_sq (by positivity)

/-- Existence of a unit-norm worst-case ambiguity signal supported on `Finset.univ \ S` attaining
`cutoffFreq Fα δ α k S`. -/
theorem exists_worstCaseAmbiguity_signal (Fα : unitaryGroup V ℂ) (δ : V → ℝ) (α : ℝ) {k : ℕ}
    (hk : k ≠ 0) {S : Finset V} (hne : (Finset.univ \ S).Nonempty) :
    ∃ φStar : EuclideanSpace ℂ V,
      IsVertexLimited (Finset.univ \ S) φStar ∧ ‖φStar‖ = 1 ∧
        (‖(fracShiftMatrix Fα δ α ^ k).toEuclideanLin φStar‖ / ‖φStar‖) ^ ((k : ℝ)⁻¹) =
          cutoffFreq Fα δ α k S := by
  have : Nonempty (Finset.univ \ S : Finset V) := hne.to_subtype
  let hH := isHermitian_cutoffSubmatrix Fα δ α k S
  obtain ⟨i₀, hi₀⟩ := hH.isLeast_range_eigenvalues_minEigenvalue.1
  let ψMin : EuclideanSpace ℂ (Finset.univ \ S : Finset V) := hH.eigenvectorBasis i₀
  have hψ_norm : ‖ψMin‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i₀
  have hAψ : (cutoffSubmatrix Fα δ α k S).toEuclideanLin ψMin =
      (hH.minEigenvalue : ℂ) • ψMin := by
    apply PiLp.ext; intro u; have hv := congrFun (hH.mulVec_eigenvectorBasis i₀) u
    rw [hi₀] at hv; simpa [RCLike.real_smul_eq_coe_smul] using hv
  have hre : RCLike.re ⟪ψMin, (cutoffSubmatrix Fα δ α k S).toEuclideanLin ψMin⟫_ℂ =
      cutoffMinEig Fα δ α k S := by
    have hself : ⟪ψMin, ψMin⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ_norm]; simp
    rw [hAψ, inner_smul_right, hself, mul_one, RCLike.re_eq_complex_re, Complex.ofReal_re,
      cutoffMinEig_of_nonempty Fα δ α k hne]
  let φStar : EuclideanSpace ℂ V := (inclMatrix (Finset.univ \ S)).toEuclideanLin ψMin
  have hφ_norm : ‖φStar‖ = 1 := by rw [norm_inclMatrix_toEuclideanLin, hψ_norm]
  refine ⟨φStar, isVertexLimited_inclMatrix_toEuclideanLin _ ψMin, hφ_norm, ?_⟩
  rw [hφ_norm, div_one, ← sq_rpow_inv_two_mul (norm_nonneg _) k,
    norm_fracShiftMatrix_pow_sq_eq_inner_cutoffSubmatrix, hre, cutoffFreq_of_ne_zero Fα δ α hk]

/-- Strict positivity of `cutoffMinEig` when `cutoffSubmatrix` is positive definite on nonempty
`Finset.univ \ S`. -/
theorem cutoffMinEig_pos_of_posDef {Fα : unitaryGroup V ℂ} {δ : V → ℝ} {α : ℝ} {k : ℕ}
    {S : Finset V} (hpos : (cutoffSubmatrix Fα δ α k S).PosDef)
    (hne : (Finset.univ \ S).Nonempty) : 0 < cutoffMinEig Fα δ α k S := by
  have : Nonempty (Finset.univ \ S : Finset V) := hne.to_subtype
  rw [cutoffMinEig_of_nonempty Fα δ α k hne]; exact hpos.minEigenvalue_pos

/-- Spectral norm `‖(cutoffSubmatrix Fα δ α k S)⁻¹‖ = (cutoffMinEig Fα δ α k S)⁻¹` under `PosDef`.
-/
theorem cutoffSubmatrix_inv_l2_opNorm {Fα : unitaryGroup V ℂ} {δ : V → ℝ} {α : ℝ} {k : ℕ}
    {S : Finset V} (hpos : (cutoffSubmatrix Fα δ α k S).PosDef)
    (hne : (Finset.univ \ S).Nonempty) :
    ‖(cutoffSubmatrix Fα δ α k S)⁻¹‖ = (cutoffMinEig Fα δ α k S)⁻¹ := by
  have : Nonempty (Finset.univ \ S : Finset V) := hne.to_subtype
  rw [cutoffMinEig_of_nonempty Fα δ α k hne]; exact hpos.l2_opNorm_inv_eq_inv_minEigenvalue

/-- MaxCut E-optimal equivalence between maximizing `cutoffMinEig` and minimizing
`‖(cutoffSubmatrix Fα δ α k S)⁻¹‖`. -/
theorem cutoffMinEig_le_iff_inv_l2_opNorm_le {Fα : unitaryGroup V ℂ} {δ : V → ℝ} {α : ℝ}
    {k : ℕ} {S₁ S₂ : Finset V}
    (hpos₁ : (cutoffSubmatrix Fα δ α k S₁).PosDef) (hne₁ : (Finset.univ \ S₁).Nonempty)
    (hpos₂ : (cutoffSubmatrix Fα δ α k S₂).PosDef) (hne₂ : (Finset.univ \ S₂).Nonempty) :
    cutoffMinEig Fα δ α k S₁ ≤ cutoffMinEig Fα δ α k S₂ ↔
      ‖(cutoffSubmatrix Fα δ α k S₂)⁻¹‖ ≤ ‖(cutoffSubmatrix Fα δ α k S₁)⁻¹‖ := by
  rw [cutoffSubmatrix_inv_l2_opNorm hpos₁ hne₁, cutoffSubmatrix_inv_l2_opNorm hpos₂ hne₂]
  exact (inv_le_inv₀ (cutoffMinEig_pos_of_posDef hpos₂ hne₂)
    (cutoffMinEig_pos_of_posDef hpos₁ hne₁)).symm

/-- Order equivalence between `cutoffFreq` and `‖(cutoffSubmatrix Fα δ α k S)⁻¹‖` for `k ≠ 0`. -/
theorem cutoffFreq_le_iff_inv_l2_opNorm_le {Fα : unitaryGroup V ℂ} {δ : V → ℝ} {α : ℝ}
    {k : ℕ} (hk : k ≠ 0) {S₁ S₂ : Finset V}
    (hpos₁ : (cutoffSubmatrix Fα δ α k S₁).PosDef) (hne₁ : (Finset.univ \ S₁).Nonempty)
    (hpos₂ : (cutoffSubmatrix Fα δ α k S₂).PosDef) (hne₂ : (Finset.univ \ S₂).Nonempty) :
    cutoffFreq Fα δ α k S₁ ≤ cutoffFreq Fα δ α k S₂ ↔
      ‖(cutoffSubmatrix Fα δ α k S₂)⁻¹‖ ≤ ‖(cutoffSubmatrix Fα δ α k S₁)⁻¹‖ := by
  rw [cutoffFreq_of_ne_zero Fα δ α hk, cutoffFreq_of_ne_zero Fα δ α hk,
    Real.rpow_le_rpow_iff (cutoffMinEig_nonneg Fα δ α k S₁)
      (cutoffMinEig_nonneg Fα δ α k S₂) (inv_pos.mpr (by positivity)),
    cutoffMinEig_le_iff_inv_l2_opNorm_le hpos₁ hne₁ hpos₂ hne₂]

/-- Worst-case ambiguity signal `φ*_k` zero-extending a minimal eigenvector `ψ_{min,k}` of
`cutoffSubmatrix Fα δ α k S` from `Finset.univ \ S` to `V` (Section 4.1). -/
def worstCaseAmbiguitySignal (Fα : unitaryGroup V ℂ) (δ : V → ℝ) (α : ℝ) (k : ℕ)
    {S : Finset V} (hne : (Finset.univ \ S).Nonempty) : EuclideanSpace ℂ V :=
  have : Nonempty (Finset.univ \ S : Finset V) := hne.to_subtype
  let hH := isHermitian_cutoffSubmatrix Fα δ α k S
  (inclMatrix (Finset.univ \ S)).toEuclideanLin
    (hH.eigenvectorBasis (hH.isLeast_range_eigenvalues_minEigenvalue.1).choose)

/-- Definitional expansion of `worstCaseAmbiguitySignal`. -/
theorem worstCaseAmbiguitySignal_def (Fα : unitaryGroup V ℂ) (δ : V → ℝ) (α : ℝ) (k : ℕ)
    {S : Finset V} (hne : (Finset.univ \ S).Nonempty) :
    have : Nonempty (Finset.univ \ S : Finset V) := hne.to_subtype
    let hH := isHermitian_cutoffSubmatrix Fα δ α k S
    worstCaseAmbiguitySignal Fα δ α k hne =
      (inclMatrix (Finset.univ \ S)).toEuclideanLin
        (hH.eigenvectorBasis (hH.isLeast_range_eigenvalues_minEigenvalue.1).choose) := by
  rw [worstCaseAmbiguitySignal]

/-- `worstCaseAmbiguitySignal` is vertex-limited to the unsampled complement `Finset.univ \ S`. -/
theorem worstCaseAmbiguitySignal_isVertexLimited (Fα : unitaryGroup V ℂ) (δ : V → ℝ) (α : ℝ)
    (k : ℕ) {S : Finset V} (hne : (Finset.univ \ S).Nonempty) :
    IsVertexLimited (Finset.univ \ S) (worstCaseAmbiguitySignal Fα δ α k hne) := by
  rw [worstCaseAmbiguitySignal_def]; exact isVertexLimited_inclMatrix_toEuclideanLin _ _

/-- `worstCaseAmbiguitySignal` has unit Euclidean norm. -/
theorem worstCaseAmbiguitySignal_norm (Fα : unitaryGroup V ℂ) (δ : V → ℝ) (α : ℝ) (k : ℕ)
    {S : Finset V} (hne : (Finset.univ \ S).Nonempty) :
    ‖worstCaseAmbiguitySignal Fα δ α k hne‖ = 1 := by
  have : Nonempty (Finset.univ \ S : Finset V) := hne.to_subtype
  let hH := isHermitian_cutoffSubmatrix Fα δ α k S
  rw [worstCaseAmbiguitySignal_def, norm_inclMatrix_toEuclideanLin]
  exact hH.eigenvectorBasis.orthonormal.1 _

/-- Entrywise characterization of `worstCaseAmbiguitySignal` (`φ*_k(v) = ψ_{min,k}(v)` on `S^c`,
and `0` on `S`). -/
theorem worstCaseAmbiguitySignal_apply (Fα : unitaryGroup V ℂ) (δ : V → ℝ) (α : ℝ) (k : ℕ)
    {S : Finset V} (hne : (Finset.univ \ S).Nonempty) (v : V) :
    have : Nonempty (Finset.univ \ S : Finset V) := hne.to_subtype
    let hH := isHermitian_cutoffSubmatrix Fα δ α k S
    (worstCaseAmbiguitySignal Fα δ α k hne).ofLp v =
      if hv : v ∈ Finset.univ \ S then
        (hH.eigenvectorBasis
          (hH.isLeast_range_eigenvalues_minEigenvalue.1).choose).ofLp ⟨v, hv⟩
      else 0 := by
  rw [worstCaseAmbiguitySignal_def]
  exact inclMatrix_toEuclideanLin_apply (Finset.univ \ S) _ v

private lemma norm_pow_worstCaseAmbiguitySignal_sq (Fα : unitaryGroup V ℂ) (δ : V → ℝ) (α : ℝ)
    (k : ℕ) {S : Finset V} (hne : (Finset.univ \ S).Nonempty) :
    ‖(fracShiftMatrix Fα δ α ^ k).toEuclideanLin (worstCaseAmbiguitySignal Fα δ α k hne)‖ ^ 2 =
      cutoffMinEig Fα δ α k S := by
  have : Nonempty (Finset.univ \ S : Finset V) := hne.to_subtype
  let hH := isHermitian_cutoffSubmatrix Fα δ α k S
  let i₀ := (hH.isLeast_range_eigenvalues_minEigenvalue.1).choose
  let ψMin : EuclideanSpace ℂ (Finset.univ \ S : Finset V) := hH.eigenvectorBasis i₀
  have hi₀ : hH.eigenvalues i₀ = hH.minEigenvalue :=
    (hH.isLeast_range_eigenvalues_minEigenvalue.1).choose_spec
  have hψ_norm : ‖ψMin‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i₀
  have hAψ : (cutoffSubmatrix Fα δ α k S).toEuclideanLin ψMin =
      (hH.minEigenvalue : ℂ) • ψMin := by
    apply PiLp.ext; intro u; have hv := congrFun (hH.mulVec_eigenvectorBasis i₀) u
    rw [hi₀] at hv; simpa [RCLike.real_smul_eq_coe_smul] using hv
  have hself : ⟪ψMin, ψMin⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ_norm]; simp
  rw [worstCaseAmbiguitySignal_def, norm_fracShiftMatrix_pow_sq_eq_inner_cutoffSubmatrix]
  change RCLike.re ⟪ψMin, (cutoffSubmatrix Fα δ α k S).toEuclideanLin ψMin⟫_ℂ =
    cutoffMinEig Fα δ α k S
  rw [hAψ, inner_smul_right, hself, mul_one, RCLike.re_eq_complex_re, Complex.ofReal_re,
    cutoffMinEig_of_nonempty Fα δ α k hne]

/-- `worstCaseAmbiguitySignal` attains the `k`-th order cutoff frequency `cutoffFreq Fα δ α k S`. -/
theorem worstCaseAmbiguitySignal_attains_cutoffFreq (Fα : unitaryGroup V ℂ) (δ : V → ℝ) (α : ℝ)
    {k : ℕ} (hk : k ≠ 0) {S : Finset V} (hne : (Finset.univ \ S).Nonempty) :
    (‖(fracShiftMatrix Fα δ α ^ k).toEuclideanLin (worstCaseAmbiguitySignal Fα δ α k hne)‖ /
        ‖worstCaseAmbiguitySignal Fα δ α k hne‖) ^ ((k : ℝ)⁻¹) = cutoffFreq Fα δ α k S := by
  rw [worstCaseAmbiguitySignal_norm, div_one, ← sq_rpow_inv_two_mul (norm_nonneg _) k,
    norm_pow_worstCaseAmbiguitySignal_sq, cutoffFreq_of_ne_zero Fα δ α hk]

/-- Worst-case ambiguity vertex energy `|φ*_k(y)|^2` on `Finset.univ \ S` (Section 4.1, line
606), equal to `0` when `Finset.univ \ S` is empty. -/
def maxCutEnergyScore (Fα : unitaryGroup V ℂ) (δ : V → ℝ) (α : ℝ) (k : ℕ) (S : Finset V)
    (y : V) : ℝ :=
  if hne : (Finset.univ \ S).Nonempty then
    ‖(worstCaseAmbiguitySignal Fα δ α k hne).ofLp y‖ ^ 2
  else 0

/-- Definitional expansion of `maxCutEnergyScore`. -/
theorem maxCutEnergyScore_def (Fα : unitaryGroup V ℂ) (δ : V → ℝ) (α : ℝ) (k : ℕ) (S : Finset V)
    (y : V) : maxCutEnergyScore Fα δ α k S y = if hne : (Finset.univ \ S).Nonempty then
      ‖(worstCaseAmbiguitySignal Fα δ α k hne).ofLp y‖ ^ 2 else 0 := by
  rw [maxCutEnergyScore]

/-- Total `maxCutEnergyScore` across the unsampled complement `Finset.univ \ S` equals `1`. -/
theorem sum_maxCutEnergyScore_sdiff (Fα : unitaryGroup V ℂ) (δ : V → ℝ) (α : ℝ) (k : ℕ)
    {S : Finset V} (hne : (Finset.univ \ S).Nonempty) :
    ∑ y ∈ Finset.univ \ S, maxCutEnergyScore Fα δ α k S y = 1 := by
  have hvl := (isVertexLimited_iff_support _ _).mp
    (worstCaseAmbiguitySignal_isVertexLimited Fα δ α k hne)
  have hnorm : ‖worstCaseAmbiguitySignal Fα δ α k hne‖ ^ 2 = 1 := by
    rw [worstCaseAmbiguitySignal_norm, one_pow]
  have hcongr : ∑ y ∈ Finset.univ \ S, maxCutEnergyScore Fα δ α k S y =
      ∑ y ∈ Finset.univ \ S, ‖(worstCaseAmbiguitySignal Fα δ α k hne).ofLp y‖ ^ 2 :=
    Finset.sum_congr rfl fun y _ ↦ by simp only [maxCutEnergyScore_def, dite_eq_left hne]
  rw [hcongr, ← hnorm, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ by
    rw [hvl y hy, norm_zero, zero_pow two_ne_zero]

/-- Monotonicity of `cutoffMinEig` under enlarging the sampling set `S₁ ⊆ S₂`. -/
theorem cutoffMinEig_mono (Fα : unitaryGroup V ℂ) (δ : V → ℝ) (α : ℝ) (k : ℕ) {S₁ S₂ : Finset V}
    (hsub : S₁ ⊆ S₂) (hne₂ : (Finset.univ \ S₂).Nonempty) :
    cutoffMinEig Fα δ α k S₁ ≤ cutoffMinEig Fα δ α k S₂ := by
  have hne₁ : (Finset.univ \ S₁).Nonempty :=
    hne₂.mono (Finset.sdiff_subset_sdiff Finset.Subset.rfl hsub)
  let φ := worstCaseAmbiguitySignal Fα δ α k hne₂
  have hvl₂ := worstCaseAmbiguitySignal_isVertexLimited Fα δ α k hne₂
  have hvl₁ : IsVertexLimited (Finset.univ \ S₁) φ := by
    rw [isVertexLimited_iff_support] at hvl₂ ⊢
    intro v hv; exact hvl₂ v fun hv₂ ↦ hv (Finset.sdiff_subset_sdiff Finset.Subset.rfl hsub hv₂)
  have : Nonempty (Finset.univ \ S₁ : Finset V) := hne₁.to_subtype
  let ψ₁ := (inclMatrix (Finset.univ \ S₁))ᴴ.toEuclideanLin φ
  have hJψ : (inclMatrix (Finset.univ \ S₁)).toEuclideanLin ψ₁ = φ :=
    inclMatrix_toEuclideanLin_conjTranspose_of_isVertexLimited hvl₁
  have hψnorm : ‖ψ₁‖ = 1 := by
    have hnorm : ‖φ‖ = 1 := worstCaseAmbiguitySignal_norm Fα δ α k hne₂
    simpa [← hJψ, norm_inclMatrix_toEuclideanLin] using hnorm
  calc cutoffMinEig Fα δ α k S₁
      = (isHermitian_cutoffSubmatrix Fα δ α k S₁).minEigenvalue * ‖ψ₁‖ ^ 2 := by
        rw [cutoffMinEig_of_nonempty Fα δ α k hne₁, hψnorm, one_pow, mul_one]
    _ ≤ RCLike.re ⟪ψ₁, (cutoffSubmatrix Fα δ α k S₁).toEuclideanLin ψ₁⟫_ℂ :=
        (isHermitian_cutoffSubmatrix Fα δ α k S₁).minEigenvalue_mul_norm_sq_le_re_inner ψ₁
    _ = ‖(fracShiftMatrix Fα δ α ^ k).toEuclideanLin φ‖ ^ 2 := by
        rw [← norm_fracShiftMatrix_pow_sq_eq_inner_cutoffSubmatrix, hJψ]
    _ = cutoffMinEig Fα δ α k S₂ := norm_pow_worstCaseAmbiguitySignal_sq Fα δ α k hne₂

/-- Monotonicity of `cutoffFreq` under enlarging the sampling set `S₁ ⊆ S₂`. -/
theorem cutoffFreq_mono (Fα : unitaryGroup V ℂ) (δ : V → ℝ) (α : ℝ) {k : ℕ} (hk : k ≠ 0)
    {S₁ S₂ : Finset V} (hsub : S₁ ⊆ S₂) (hne₂ : (Finset.univ \ S₂).Nonempty) :
    cutoffFreq Fα δ α k S₁ ≤ cutoffFreq Fα δ α k S₂ := by
  rw [cutoffFreq_of_ne_zero Fα δ α hk, cutoffFreq_of_ne_zero Fα δ α hk]
  exact Real.rpow_le_rpow (cutoffMinEig_nonneg _ _ _ _ _)
    (cutoffMinEig_mono Fα δ α k hsub hne₂) (by positivity)

/-- Greedy single-vertex lookahead equivalence for MaxCut E-optimality on `cutoffMinEig`. -/
theorem maxCutMinEig_greedy_le_iff_inv_l2_opNorm_le {Fα : unitaryGroup V ℂ} {δ : V → ℝ} {α : ℝ}
    {k : ℕ} {S_m : Finset V} {y₁ y₂ : V}
    (hpos₁ : (cutoffSubmatrix Fα δ α k (insert y₁ S_m)).PosDef)
    (hne₁ : (Finset.univ \ insert y₁ S_m).Nonempty)
    (hpos₂ : (cutoffSubmatrix Fα δ α k (insert y₂ S_m)).PosDef)
    (hne₂ : (Finset.univ \ insert y₂ S_m).Nonempty) :
    cutoffMinEig Fα δ α k (insert y₁ S_m) ≤ cutoffMinEig Fα δ α k (insert y₂ S_m) ↔
      ‖(cutoffSubmatrix Fα δ α k (insert y₂ S_m))⁻¹‖ ≤
        ‖(cutoffSubmatrix Fα δ α k (insert y₁ S_m))⁻¹‖ :=
  cutoffMinEig_le_iff_inv_l2_opNorm_le hpos₁ hne₁ hpos₂ hne₂

/-- Greedy single-vertex lookahead equivalence for MaxCut E-optimality on `cutoffFreq`. -/
theorem maxCut_greedy_le_iff_inv_l2_opNorm_le {Fα : unitaryGroup V ℂ} {δ : V → ℝ} {α : ℝ}
    {k : ℕ} (hk : k ≠ 0) {S_m : Finset V} {y₁ y₂ : V}
    (hpos₁ : (cutoffSubmatrix Fα δ α k (insert y₁ S_m)).PosDef)
    (hne₁ : (Finset.univ \ insert y₁ S_m).Nonempty)
    (hpos₂ : (cutoffSubmatrix Fα δ α k (insert y₂ S_m)).PosDef)
    (hne₂ : (Finset.univ \ insert y₂ S_m).Nonempty) :
    cutoffFreq Fα δ α k (insert y₁ S_m) ≤ cutoffFreq Fα δ α k (insert y₂ S_m) ↔
      ‖(cutoffSubmatrix Fα δ α k (insert y₂ S_m))⁻¹‖ ≤
        ‖(cutoffSubmatrix Fα δ α k (insert y₁ S_m))⁻¹‖ :=
  cutoffFreq_le_iff_inv_l2_opNorm_le hk hpos₁ hne₁ hpos₂ hne₂

end MaxCut

/-! ### 2. MaxSigMin Error Bound, Singular-Value Invariance, and E-Optimal Equivalence -/

section MaxSigMin

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma spectralBasis_conjTranspose_mul_self' (Fα : unitaryGroup V ℂ) (F : Finset V) :
    ((Fα : Matrix V V ℂ)ᴴ * inclMatrix F)ᴴ * ((Fα : Matrix V V ℂ)ᴴ * inclMatrix F) = 1 := by
  have hFFh : (Fα : Matrix V V ℂ) * (Fα : Matrix V V ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp Fα.2
  calc ((Fα : Matrix V V ℂ)ᴴ * inclMatrix F)ᴴ * ((Fα : Matrix V V ℂ)ᴴ * inclMatrix F)
      = (inclMatrix F)ᴴ * ((Fα : Matrix V V ℂ) * (Fα : Matrix V V ℂ)ᴴ) * inclMatrix F := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = 1 := by rw [hFFh, Matrix.mul_one, inclMatrix_conjTranspose_mul_self]

private lemma l2_opNorm_pinv_eq_of_singularValues_eq {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq n₁] [DecidableEq m₂] [DecidableEq n₂]
    {A : Matrix m₁ n₁ ℂ} {B : Matrix m₂ n₂ ℂ}
    (hsv : A.toEuclideanLin.singularValues = B.toEuclideanLin.singularValues) :
    ‖A.pinv‖ = ‖B.pinv‖ := by
  have hlt : ∀ i : ℕ, i < A.rank ↔ i < B.rank := fun i ↦ by
    rw [A.rank_eq_finrank_range_toEuclideanLin, B.rank_eq_finrank_range_toEuclideanLin,
      ← LinearMap.singularValues_pos_iff_lt_finrank_range,
      ← LinearMap.singularValues_pos_iff_lt_finrank_range, hsv]
  have hrank : A.rank = B.rank := by
    by_contra hne; rcases lt_or_gt_of_ne hne with h | h
    · exact lt_irrefl _ ((hlt A.rank).mpr h)
    · exact lt_irrefl _ ((hlt B.rank).mp h)
  rw [Matrix.l2_opNorm_pinv, Matrix.l2_opNorm_pinv, Matrix.minPosSingularValue_def,
    Matrix.minPosSingularValue_def, hrank, hsv]

/-- Noisy Moore–Penrose reconstruction error identity: for any `(Fα, F)`-bandlimited signal `x`
under `PermitsPerfectRecovery Fα S F` and sample noise `ξ : EuclideanSpace ℂ S`, the error
`R (D_S x + inclMatrix S ξ) - x` equals `((Fα)ᴴ * inclMatrix F * (F^{-α}_{S F})†) ξ`. -/
theorem mpReconMatrix_noisy_error_eq {Fα : unitaryGroup V ℂ} {S F : Finset V}
    (hrec : PermitsPerfectRecovery Fα S F) {x : EuclideanSpace ℂ V}
    (hx : IsFracBandlimited Fα F x) (ξ : EuclideanSpace ℂ S) :
    (mpReconMatrix Fα S F).toEuclideanLin
        ((vertexLimiting S).toEuclideanLin x + (inclMatrix S).toEuclideanLin ξ) - x =
      (((Fα : Matrix V V ℂ)ᴴ * inclMatrix F) *
        (submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F).pinv).toEuclideanLin ξ := by
  rw [map_add, ← toEuclideanLin_mul_rect_apply, mpReconMatrix_reconstruct_eq hrec hx,
    ← toEuclideanLin_mul_rect_apply, mpReconMatrix_eq_mul_inclMatrix_submatrixSlice_pinv,
    Matrix.mul_assoc, inclMatrix_conjTranspose_mul_self, Matrix.mul_one, add_sub_cancel_left]

/-- Submultiplicative upper bound on the reconstruction error norm in terms of
`‖(Fα)ᴴ * inclMatrix F‖`, `‖(F^{-α}_{S F})†‖`, and `‖ξ‖`. -/
theorem maxSigMin_error_norm_le (Fα : unitaryGroup V ℂ) (S F : Finset V) (ξ : EuclideanSpace ℂ S) :
    ‖(((Fα : Matrix V V ℂ)ᴴ * inclMatrix F) *
        (submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F).pinv).toEuclideanLin ξ‖ ≤
      ‖(Fα : Matrix V V ℂ)ᴴ * inclMatrix F‖ *
        ‖(submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F).pinv‖ * ‖ξ‖ := by
  let M : Matrix V S ℂ :=
    ((Fα : Matrix V V ℂ)ᴴ * inclMatrix F) * (submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F).pinv
  exact (ContinuousLinearMap.le_opNorm
    ((Matrix.toEuclideanLin (𝕜 := ℂ) (m := V) (n := S)).trans LinearMap.toContinuousLinearMap M)
    ξ).trans (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg ξ))

/-- Singular-value symmetry `(F^α_{F S}).singularValues = (F^{-α}_{S F}).singularValues`. -/
theorem singularValues_submatrixSlice_eq_conjTranspose (Fα : unitaryGroup V ℂ) (S F : Finset V) :
    (submatrixSlice (Fα : Matrix V V ℂ) F S).toEuclideanLin.singularValues =
      (submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F).toEuclideanLin.singularValues := by
  have hconj : submatrixSlice (Fα : Matrix V V ℂ) F S =
      (submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F)ᴴ := by
    rw [submatrixSlice_conjTranspose, conjTranspose_conjTranspose]
  rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]

/-- Singular-value invariance of `B_F^α * inclMatrix S` and `F^{-α}_{S F}`. -/
theorem singularValues_spectralLimiting_mul_inclMatrix (Fα : unitaryGroup V ℂ) (S F : Finset V) :
    (spectralLimiting Fα F * inclMatrix S).toEuclideanLin.singularValues =
      (submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F).toEuclideanLin.singularValues := by
  have hfac : spectralLimiting Fα F * inclMatrix S =
      ((Fα : Matrix V V ℂ)ᴴ * inclMatrix F) * submatrixSlice (Fα : Matrix V V ℂ) F S := by
    rw [spectralLimiting_def, vertexLimiting_eq_inclMatrix_mul_conjTranspose,
      ← inclMatrix_conjTranspose_mul_mul_inclMatrix]; simp only [Matrix.mul_assoc]
  let W := linearIsometryOfConjTransposeMulSelf (spectralBasis_conjTranspose_mul_self' Fα F)
  have hW : W.toLinearMap = ((Fα : Matrix V V ℂ)ᴴ * inclMatrix F).toEuclideanLin :=
    LinearMap.isometryOfInner_toLinearMap _ _
  rw [hfac, toEuclideanLin_mul_rect, ← hW, LinearMap.singularValues_linearIsometry_comp,
    singularValues_submatrixSlice_eq_conjTranspose]

/-- Singular-value invariance `(B_F^α * D_S).singularValues = (F^{-α}_{S F}).singularValues`. -/
theorem singularValues_spectralLimiting_mul_vertexLimiting (Fα : unitaryGroup V ℂ)
    (S F : Finset V) :
    (spectralLimiting Fα F * vertexLimiting S).toEuclideanLin.singularValues =
      (submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F).toEuclideanLin.singularValues := by
  let WS := linearIsometryOfConjTransposeMulSelf (inclMatrix_conjTranspose_mul_self S)
  have hWS : WS.toLinearMap = (inclMatrix S).toEuclideanLin :=
    LinearMap.isometryOfInner_toLinearMap _ _
  rw [vertexLimiting_eq_inclMatrix_mul_conjTranspose, ← Matrix.mul_assoc, toEuclideanLin_mul_rect,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← hWS,
    LinearMap.singularValues_comp_adjoint_linearIsometry,
    singularValues_spectralLimiting_mul_inclMatrix]

/-- Monotonicity of `PermitsPerfectRecovery` under enlarging the sampling vertex set `S₁ ⊆ S₂`. -/
theorem PermitsPerfectRecovery.subset {Fα : unitaryGroup V ℂ} {S₁ S₂ F : Finset V}
    (hsub : S₁ ⊆ S₂) (hrec : PermitsPerfectRecovery Fα S₁ F) :
    PermitsPerfectRecovery Fα S₂ F := by
  rw [permitsPerfectRecovery_iff_no_compl_localized] at hrec ⊢
  rintro ⟨w, hw0, hwS₂, hwF⟩
  refine hrec ⟨w, hw0, (isVertexLimited_iff_support _ _).mpr fun v hv ↦ ?_, hwF⟩
  refine (isVertexLimited_iff_support _ _).mp hwS₂ v fun hv₂ ↦ hv ?_
  rw [Finset.mem_sdiff] at hv₂ ⊢; exact ⟨hv₂.1, fun hv₁ ↦ hv₂.2 (hsub hv₁)⟩

/-- Strict positivity `0 < (F^{-α}_{S F}).minSingularValue` when `F` is nonempty and `S` permits
perfect recovery. -/
theorem minSingularValue_submatrixSlice_pos {Fα : unitaryGroup V ℂ} {S F : Finset V}
    (hF : F.Nonempty) (hrec : PermitsPerfectRecovery Fα S F) :
    0 < (submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F).minSingularValue :=
  (Matrix.minSingularValue_pos_iff _).mpr
    ⟨hF.to_subtype,
      (permitsPerfectRecovery_iff_injective_submatrixSlice_toEuclideanLin Fα S F).mp hrec⟩

/-- Unconditional equality of pseudoinverse `L²` operator norms between
`spectralLimiting Fα F * inclMatrix S` and `submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F`. -/
theorem l2_opNorm_pinv_spectralLimiting_mul_inclMatrix (Fα : unitaryGroup V ℂ) (S F : Finset V) :
    ‖(spectralLimiting Fα F * inclMatrix S).pinv‖ =
      ‖(submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F).pinv‖ :=
  l2_opNorm_pinv_eq_of_singularValues_eq (singularValues_spectralLimiting_mul_inclMatrix Fα S F)

/-- Under perfect recovery, `‖(F^{-α}_{S F})†‖` equals `((F^{-α}_{S F}).minSingularValue)⁻¹`. -/
theorem l2_opNorm_pinv_submatrixSlice_eq_inv_minSingularValue {Fα : unitaryGroup V ℂ}
    {S F : Finset V} (hrec : PermitsPerfectRecovery Fα S F) :
    ‖(submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F).pinv‖ =
      ((submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F).minSingularValue)⁻¹ := by
  rw [Matrix.l2_opNorm_pinv, Matrix.minPosSingularValue_eq_minSingularValue_of_injective
    ((permitsPerfectRecovery_iff_injective_submatrixSlice_toEuclideanLin Fα S F).mp hrec)]

/-- Localized E-optimal identity for MaxSigMin on nonempty `F` under perfect recovery: strict
positivity of `σ_min(F^{-α}_{S F})` and reciprocal equality with the pseudoinverse norms. -/
theorem maxSigMin_pinv_l2_opNorm_eq {Fα : unitaryGroup V ℂ} {S F : Finset V}
    (hF : F.Nonempty) (hrec : PermitsPerfectRecovery Fα S F) :
    0 < (submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F).minSingularValue ∧
      ‖(spectralLimiting Fα F * inclMatrix S).pinv‖ =
        ‖(submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F).pinv‖ ∧
      ‖(submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F).pinv‖ =
        ((submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F).minSingularValue)⁻¹ :=
  ⟨minSingularValue_submatrixSlice_pos hF hrec,
    l2_opNorm_pinv_spectralLimiting_mul_inclMatrix Fα S F,
    l2_opNorm_pinv_submatrixSlice_eq_inv_minSingularValue hrec⟩

/-- MaxSigMin E-optimal comparison equivalence between `σ_min(F^{-α}_{S F})` and
`‖(spectralLimiting Fα F * inclMatrix S).pinv‖`. -/
theorem maxSigMin_le_iff_pinv_l2_opNorm_le {Fα : unitaryGroup V ℂ} {S₁ S₂ F : Finset V}
    (hF : F.Nonempty) (hrec₁ : PermitsPerfectRecovery Fα S₁ F)
    (hrec₂ : PermitsPerfectRecovery Fα S₂ F) :
    (submatrixSlice (Fα : Matrix V V ℂ)ᴴ S₁ F).minSingularValue ≤
        (submatrixSlice (Fα : Matrix V V ℂ)ᴴ S₂ F).minSingularValue ↔
      ‖(spectralLimiting Fα F * inclMatrix S₂).pinv‖ ≤
        ‖(spectralLimiting Fα F * inclMatrix S₁).pinv‖ := by
  rw [l2_opNorm_pinv_spectralLimiting_mul_inclMatrix,
    l2_opNorm_pinv_spectralLimiting_mul_inclMatrix,
    l2_opNorm_pinv_submatrixSlice_eq_inv_minSingularValue hrec₁,
    l2_opNorm_pinv_submatrixSlice_eq_inv_minSingularValue hrec₂]
  exact (inv_le_inv₀ (minSingularValue_submatrixSlice_pos hF hrec₂)
    (minSingularValue_submatrixSlice_pos hF hrec₁)).symm

/-- Greedy single-vertex selection equivalence for MaxSigMin comparing `insert y₁ S` and
`insert y₂ S` by `σ_min` (`argmax`) versus pseudoinverse spectral norm (`argmin`). -/
theorem maxSigMin_greedy_le_iff_pinv_l2_opNorm_le {Fα : unitaryGroup V ℂ} {S F : Finset V}
    {y₁ y₂ : V} (hF : F.Nonempty) (hrec₁ : PermitsPerfectRecovery Fα (insert y₁ S) F)
    (hrec₂ : PermitsPerfectRecovery Fα (insert y₂ S) F) :
    (submatrixSlice (Fα : Matrix V V ℂ)ᴴ (insert y₁ S) F).minSingularValue ≤
        (submatrixSlice (Fα : Matrix V V ℂ)ᴴ (insert y₂ S) F).minSingularValue ↔
      ‖(submatrixSlice (Fα : Matrix V V ℂ)ᴴ (insert y₂ S) F).pinv‖ ≤
        ‖(submatrixSlice (Fα : Matrix V V ℂ)ᴴ (insert y₁ S) F).pinv‖ := by
  rw [← l2_opNorm_pinv_spectralLimiting_mul_inclMatrix,
    ← l2_opNorm_pinv_spectralLimiting_mul_inclMatrix]
  exact maxSigMin_le_iff_pinv_l2_opNorm_le hF hrec₁ hrec₂

private lemma rank_eq_of_singularValues_eq {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    {A : Matrix m₁ n₁ ℂ} {B : Matrix m₂ n₂ ℂ}
    (hsv : A.toEuclideanLin.singularValues = B.toEuclideanLin.singularValues) :
    A.rank = B.rank := by
  have hlt : ∀ i : ℕ, i < A.rank ↔ i < B.rank := fun i ↦ by
    rw [A.rank_eq_finrank_range_toEuclideanLin, B.rank_eq_finrank_range_toEuclideanLin,
      ← LinearMap.singularValues_pos_iff_lt_finrank_range,
      ← LinearMap.singularValues_pos_iff_lt_finrank_range, hsv]
  by_contra hne; rcases lt_or_gt_of_ne hne with h | h
  · exact lt_irrefl _ ((hlt A.rank).mpr h)
  · exact lt_irrefl _ ((hlt B.rank).mp h)

/-- Under `PermitsPerfectRecovery Fα S F`, the ambient `B_F^α * D_S` has rank `F.card`. -/
theorem rank_spectralLimiting_mul_vertexLimiting_eq {Fα : unitaryGroup V ℂ} {S F : Finset V}
    (hrec : PermitsPerfectRecovery Fα S F) :
    (spectralLimiting Fα F * vertexLimiting S).rank = F.card := by
  rw [rank_eq_of_singularValues_eq (singularValues_spectralLimiting_mul_vertexLimiting Fα S F),
    (Matrix.rank_eq_card_iff_mulVec_injective _).mpr
      ((permitsPerfectRecovery_iff_injective_submatrixSlice Fα S F).mp hrec),
    Fintype.card_coe]

/-- Repaired positive-singular-value correspondence (Section 4.2, line 689): under perfect recovery,
the smallest *positive* singular value of `B_F^α * D_S` equals `(F^{-α}_{S F}).minSingularValue`.
-/
theorem minPosSingularValue_spectralLimiting_mul_vertexLimiting_eq {Fα : unitaryGroup V ℂ}
    {S F : Finset V} (hrec : PermitsPerfectRecovery Fα S F) :
    (spectralLimiting Fα F * vertexLimiting S).minPosSingularValue =
      (submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F).minSingularValue := by
  rw [Matrix.minPosSingularValue_def, Matrix.minSingularValue_def,
    rank_spectralLimiting_mul_vertexLimiting_eq hrec,
    singularValues_spectralLimiting_mul_vertexLimiting, Fintype.card_coe]

/-- Companion identity for `spectralLimiting Fα F * inclMatrix S` under perfect recovery. -/
theorem minPosSingularValue_spectralLimiting_mul_inclMatrix_eq {Fα : unitaryGroup V ℂ}
    {S F : Finset V} (hrec : PermitsPerfectRecovery Fα S F) :
    (spectralLimiting Fα F * inclMatrix S).minPosSingularValue =
      (submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F).minSingularValue := by
  rw [Matrix.minPosSingularValue_def, Matrix.minSingularValue_def,
    rank_eq_of_singularValues_eq (singularValues_spectralLimiting_mul_inclMatrix Fα S F),
    (Matrix.rank_eq_card_iff_mulVec_injective _).mpr
      ((permitsPerfectRecovery_iff_injective_submatrixSlice Fα S F).mp hrec),
    singularValues_spectralLimiting_mul_inclMatrix]

/-- Degeneracy of the ambient `N × N` smallest singular value in Section 4.2 (line 689):
whenever `F.card < Fintype.card V`, `(B_F^α * D_S).minSingularValue = 0` identically for all `S`. -/
theorem minSingularValue_spectralLimiting_mul_vertexLimiting_eq_zero_of_card_lt
    (Fα : unitaryGroup V ℂ) (S : Finset V) {F : Finset V} (hcard : F.card < Fintype.card V) :
    (spectralLimiting Fα F * vertexLimiting S).minSingularValue = 0 := by
  let A := spectralLimiting Fα F * vertexLimiting S
  have hrank : A.rank < Fintype.card V :=
    (Matrix.rank_mul_le_left _ _).trans_lt (by rwa [rank_spectralLimiting])
  have hnot : ¬ Function.Injective A.toEuclideanLin := fun hinj ↦
    hrank.ne ((Matrix.rank_eq_card_iff_mulVec_injective A).mpr
      fun x y hxy ↦ congrArg WithLp.ofLp (hinj (PiLp.ext fun v ↦ congrFun hxy v)))
  exact le_antisymm (not_lt.mp fun hpos ↦ hnot ((Matrix.minSingularValue_pos_iff A).mp hpos).2)
    (Matrix.minSingularValue_nonneg A)

end MaxSigMin

/-! ### 3. MinTrac Error-Covariance Trace and A-Optimal Localization Equivalence -/

section MinTrac

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma pinv_self_mul_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : (A * Aᴴ).pinv = Aᴴ.pinv * A.pinv := by
  have h1 : A * Aᴴ * Aᴴ.pinv = A := by
    calc A * Aᴴ * Aᴴ.pinv = A * (Aᴴ * Aᴴ.pinv) := by rw [Matrix.mul_assoc]
      _ = A * (A.pinv * A) := by
          rw [Matrix.pinv_conjTranspose, ← conjTranspose_mul, (Matrix.isHermitian_pinv_mul A).eq]
      _ = A := by rw [← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]
  have hMG : (A * Aᴴ) * (Aᴴ.pinv * A.pinv) = A * A.pinv := by rw [← Matrix.mul_assoc, h1]
  have hGM : (Aᴴ.pinv * A.pinv) * (A * Aᴴ) = A * A.pinv := by
    calc (Aᴴ.pinv * A.pinv) * (A * Aᴴ)
        = (A.pinv)ᴴ * (A.pinv * A)ᴴ * Aᴴ := by
          rw [Matrix.pinv_conjTranspose, (Matrix.isHermitian_pinv_mul A).eq]
          simp only [Matrix.mul_assoc]
      _ = (A.pinv * A * A.pinv)ᴴ * Aᴴ := by rw [← conjTranspose_mul]
      _ = (A * A.pinv)ᴴ := by rw [Matrix.pinv_mul_self_mul_pinv, ← conjTranspose_mul]
      _ = A * A.pinv := (Matrix.isHermitian_mul_pinv A).eq
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [hMG, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]
  · calc (Aᴴ.pinv * A.pinv) * (A * Aᴴ) * (Aᴴ.pinv * A.pinv)
        = (A.pinv * A * A.pinv)ᴴ * A.pinv := by
          rw [hGM, ← (Matrix.isHermitian_mul_pinv A).eq, Matrix.pinv_conjTranspose,
            ← Matrix.mul_assoc, ← conjTranspose_mul, ← Matrix.mul_assoc]
      _ = Aᴴ.pinv * A.pinv := by rw [Matrix.pinv_mul_self_mul_pinv, Matrix.pinv_conjTranspose]
  · rw [hMG]; exact Matrix.isHermitian_mul_pinv A
  · rw [hGM]; exact Matrix.isHermitian_mul_pinv A

private lemma pinv_conjTranspose_mul_self {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : (Aᴴ * A).pinv = A.pinv * Aᴴ.pinv := by
  simpa only [conjTranspose_conjTranspose] using pinv_self_mul_conjTranspose Aᴴ

/-- Principal `S × S` submatrix factorization `B_{F, S}^α = F^{-α}_{S F} * (F^{-α}_{S F})ᴴ`. -/
theorem submatrixSlice_spectralLimiting_eq_mul_conjTranspose (Fα : unitaryGroup V ℂ)
    (S F : Finset V) : submatrixSlice (spectralLimiting Fα F) S S =
      submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F * (submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F)ᴴ := by
  rw [← inclMatrix_conjTranspose_mul_mul_inclMatrix, spectralLimiting_def,
    vertexLimiting_eq_inclMatrix_mul_conjTranspose]
  calc (inclMatrix S)ᴴ * ((Fα : Matrix V V ℂ)ᴴ * (inclMatrix F * (inclMatrix F)ᴴ) *
          (Fα : Matrix V V ℂ)) * inclMatrix S
      = ((inclMatrix S)ᴴ * (Fα : Matrix V V ℂ)ᴴ * inclMatrix F) *
          ((inclMatrix S)ᴴ * (Fα : Matrix V V ℂ)ᴴ * inclMatrix F)ᴴ := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F *
          (submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F)ᴴ := by
        rw [inclMatrix_conjTranspose_mul_mul_inclMatrix]

/-- Under `PermitsPerfectRecovery Fα S F`, `(F^{-α}_{S F})ᴴ * F^{-α}_{S F}` is invertible. -/
theorem isUnit_conjTranspose_mul_submatrixSlice {Fα : unitaryGroup V ℂ} {S F : Finset V}
    (hrec : PermitsPerfectRecovery Fα S F) :
    IsUnit ((submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F)ᴴ *
      submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F) :=
  (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective _).mpr
    ((permitsPerfectRecovery_iff_injective_submatrixSlice Fα S F).mp hrec)

/-- Cyclic trace rearrangement of the error-covariance matrix `(U_F * A†) * (U_F * A†)ᴴ`. -/
theorem minTrac_errorCov_trace_eq_cyclic (Fα : unitaryGroup V ℂ) (S F : Finset V) :
    ((((Fα : Matrix V V ℂ)ᴴ * inclMatrix F *
          (submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F).pinv) *
        ((Fα : Matrix V V ℂ)ᴴ * inclMatrix F *
          (submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F).pinv)ᴴ)).trace =
      ((submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F)ᴴ.pinv *
        ((Fα : Matrix V V ℂ)ᴴ * inclMatrix F)ᴴ * ((Fα : Matrix V V ℂ)ᴴ * inclMatrix F) *
        (submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F).pinv).trace := by
  let U : Matrix V F ℂ := (Fα : Matrix V V ℂ)ᴴ * inclMatrix F
  let A : Matrix S F ℂ := submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F
  have hconj : (U * A.pinv)ᴴ = Aᴴ.pinv * Uᴴ := by rw [conjTranspose_mul, Matrix.pinv_conjTranspose]
  change ((U * A.pinv) * (U * A.pinv)ᴴ).trace = (Aᴴ.pinv * Uᴴ * U * A.pinv).trace
  rw [hconj, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]

/-- Under `PermitsPerfectRecovery Fα S F`, the cyclic error-covariance trace equals
`((Aᴴ * A)⁻¹).trace`. -/
theorem minTrac_cyclic_trace_eq_inv_trace {Fα : unitaryGroup V ℂ} {S F : Finset V}
    (hrec : PermitsPerfectRecovery Fα S F) :
    ((submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F)ᴴ.pinv *
        ((Fα : Matrix V V ℂ)ᴴ * inclMatrix F)ᴴ * ((Fα : Matrix V V ℂ)ᴴ * inclMatrix F) *
        (submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F).pinv).trace =
      (((submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F)ᴴ *
        submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F)⁻¹).trace := by
  let U : Matrix V F ℂ := (Fα : Matrix V V ℂ)ᴴ * inclMatrix F
  let A : Matrix S F ℂ := submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F
  calc (Aᴴ.pinv * Uᴴ * U * A.pinv).trace
      = (A.pinv * Aᴴ.pinv).trace := by
        rw [Matrix.mul_assoc Aᴴ.pinv Uᴴ U, spectralBasis_conjTranspose_mul_self', Matrix.mul_one,
          Matrix.trace_mul_comm]
    _ = ((Aᴴ * A)⁻¹).trace := by
        rw [← pinv_conjTranspose_mul_self,
          IsUnit.pinv_eq_inv (isUnit_conjTranspose_mul_submatrixSlice hrec)]

/-- Under `PermitsPerfectRecovery Fα S F`, the error-covariance trace equals
`(((F^{-α}_{S F})ᴴ * F^{-α}_{S F})⁻¹).trace`. -/
theorem minTrac_errorCov_trace_eq_inv_trace {Fα : unitaryGroup V ℂ} {S F : Finset V}
    (hrec : PermitsPerfectRecovery Fα S F) :
    ((((Fα : Matrix V V ℂ)ᴴ * inclMatrix F *
          (submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F).pinv) *
        ((Fα : Matrix V V ℂ)ᴴ * inclMatrix F *
          (submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F).pinv)ᴴ)).trace =
      (((submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F)ᴴ *
        submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F)⁻¹).trace := by
  rw [minTrac_errorCov_trace_eq_cyclic, minTrac_cyclic_trace_eq_inv_trace hrec]

/-- Under `PermitsPerfectRecovery Fα S F`, `(((F^{-α}_{S F})ᴴ * F^{-α}_{S F})⁻¹).trace` equals
`((submatrixSlice (spectralLimiting Fα F) S S).pinv).trace`. -/
theorem minTrac_inv_trace_eq_pinv_submatrixSlice_trace {Fα : unitaryGroup V ℂ} {S F : Finset V}
    (hrec : PermitsPerfectRecovery Fα S F) :
    (((submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F)ᴴ *
        submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F)⁻¹).trace =
      ((submatrixSlice (spectralLimiting Fα F) S S).pinv).trace := by
  let A : Matrix S F ℂ := submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F
  calc ((Aᴴ * A)⁻¹).trace
      = (Aᴴ.pinv * A.pinv).trace := by
        rw [← IsUnit.pinv_eq_inv (isUnit_conjTranspose_mul_submatrixSlice hrec),
          pinv_conjTranspose_mul_self, Matrix.trace_mul_comm]
    _ = ((submatrixSlice (spectralLimiting Fα F) S S).pinv).trace := by
        rw [submatrixSlice_spectralLimiting_eq_mul_conjTranspose, pinv_self_mul_conjTranspose]

/-- At `S.card = F.card` under `PermitsPerfectRecovery Fα S F`, the principal submatrix
`submatrixSlice (spectralLimiting Fα F) S S` is invertible. -/
theorem isUnit_submatrixSlice_spectralLimiting_of_card_eq {Fα : unitaryGroup V ℂ}
    {S F : Finset V} (hrec : PermitsPerfectRecovery Fα S F) (hcard : S.card = F.card) :
    IsUnit (submatrixSlice (spectralLimiting Fα F) S S) := by
  rw [submatrixSlice_spectralLimiting_eq_mul_conjTranspose,
    Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card,
    (Matrix.rank_eq_card_iff_mulVec_injective _).mpr
      ((permitsPerfectRecovery_iff_injective_submatrixSlice Fα S F).mp hrec),
    Fintype.card_coe, Fintype.card_coe, hcard]

/-- MinTrac A-optimal localization identity at `S.card = F.card`:
`(((F^{-α}_{S F})ᴴ * F^{-α}_{S F})⁻¹).trace` equals
`((submatrixSlice (spectralLimiting Fα F) S S)⁻¹).trace`. -/
theorem minTrac_inv_trace_eq_inv_submatrixSlice_trace {Fα : unitaryGroup V ℂ} {S F : Finset V}
    (hrec : PermitsPerfectRecovery Fα S F) (hcard : S.card = F.card) :
    (((submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F)ᴴ *
        submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F)⁻¹).trace =
      ((submatrixSlice (spectralLimiting Fα F) S S)⁻¹).trace := by
  rw [minTrac_inv_trace_eq_pinv_submatrixSlice_trace hrec,
    IsUnit.pinv_eq_inv (isUnit_submatrixSlice_spectralLimiting_of_card_eq hrec hcard)]

/-- Whenever `F.card < S.card`, the principal submatrix `(B_F^α)_S` is singular (`|S| > |F|`). -/
theorem not_isUnit_submatrixSlice_spectralLimiting_of_card_lt {Fα : unitaryGroup V ℂ}
    {S F : Finset V} (hcard : F.card < S.card) :
    ¬ IsUnit (submatrixSlice (spectralLimiting Fα F) S S) := by
  intro hunit
  have hrank_eq : (submatrixSlice (spectralLimiting Fα F) S S).rank = S.card := by
    rw [(Matrix.rank_eq_card_iff_mulVec_injective _).mpr
      (Matrix.mulVec_injective_iff_isUnit.mpr hunit), Fintype.card_coe]
  have hrank_le : (submatrixSlice (spectralLimiting Fα F) S S).rank ≤ F.card := by
    rw [submatrixSlice_spectralLimiting_eq_mul_conjTranspose]
    exact (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_coe F))
  omega

/-- Greedy single-vertex selection equivalence for MinTrac (`\eqref{y2}`) with localized
pseudoinverse trace across recoverable extensions `insert y₁ S_m` and `insert y₂ S_m`. -/
theorem minTrac_greedy_le_iff_pinv_trace_le {Fα : unitaryGroup V ℂ} {S_m F : Finset V}
    {y₁ y₂ : V} (hrec₁ : PermitsPerfectRecovery Fα (insert y₁ S_m) F)
    (hrec₂ : PermitsPerfectRecovery Fα (insert y₂ S_m) F) :
    RCLike.re (((submatrixSlice (Fα : Matrix V V ℂ)ᴴ (insert y₁ S_m) F)ᴴ *
        submatrixSlice (Fα : Matrix V V ℂ)ᴴ (insert y₁ S_m) F)⁻¹).trace ≤
      RCLike.re (((submatrixSlice (Fα : Matrix V V ℂ)ᴴ (insert y₂ S_m) F)ᴴ *
          submatrixSlice (Fα : Matrix V V ℂ)ᴴ (insert y₂ S_m) F)⁻¹).trace ↔
      RCLike.re ((submatrixSlice (spectralLimiting Fα F)
          (insert y₁ S_m) (insert y₁ S_m)).pinv).trace ≤
        RCLike.re ((submatrixSlice (spectralLimiting Fα F)
          (insert y₂ S_m) (insert y₂ S_m)).pinv).trace := by
  rw [minTrac_inv_trace_eq_pinv_submatrixSlice_trace hrec₁,
    minTrac_inv_trace_eq_pinv_submatrixSlice_trace hrec₂]

/-- Critical-size greedy equivalence for MinTrac (`\eqref{y2}`) with localized inverse trace when
`(insert y₁ S_m).card = F.card` and `(insert y₂ S_m).card = F.card`. -/
theorem minTrac_greedy_le_iff_inv_trace_le {Fα : unitaryGroup V ℂ} {S_m F : Finset V}
    {y₁ y₂ : V} (hrec₁ : PermitsPerfectRecovery Fα (insert y₁ S_m) F)
    (hcard₁ : (insert y₁ S_m).card = F.card)
    (hrec₂ : PermitsPerfectRecovery Fα (insert y₂ S_m) F)
    (hcard₂ : (insert y₂ S_m).card = F.card) :
    RCLike.re (((submatrixSlice (Fα : Matrix V V ℂ)ᴴ (insert y₁ S_m) F)ᴴ *
        submatrixSlice (Fα : Matrix V V ℂ)ᴴ (insert y₁ S_m) F)⁻¹).trace ≤
      RCLike.re (((submatrixSlice (Fα : Matrix V V ℂ)ᴴ (insert y₂ S_m) F)ᴴ *
          submatrixSlice (Fα : Matrix V V ℂ)ᴴ (insert y₂ S_m) F)⁻¹).trace ↔
      RCLike.re ((submatrixSlice (spectralLimiting Fα F)
          (insert y₁ S_m) (insert y₁ S_m))⁻¹).trace ≤
        RCLike.re ((submatrixSlice (spectralLimiting Fα F)
          (insert y₂ S_m) (insert y₂ S_m))⁻¹).trace := by
  rw [minTrac_inv_trace_eq_inv_submatrixSlice_trace hrec₁ hcard₁,
    minTrac_inv_trace_eq_inv_submatrixSlice_trace hrec₂ hcard₂]

end MinTrac

end Papers.arxiv_2605_26180
