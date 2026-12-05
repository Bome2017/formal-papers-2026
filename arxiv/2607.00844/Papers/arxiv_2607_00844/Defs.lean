module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Shakouri, Henk J. van Waarde, M. Kanat
   Camlibel, "Experiment Design for Set-membership Identification: From Prior Knowledge to
   Universal Inputs", arXiv:2607.00844 (v1), https://arxiv.org/abs/2607.00844. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Geometry.Convex.ChebyshevCenter
public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import PaperLib.Optimization.Control.WillemsFundamentalLemma
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Core Definitions for Universal Experiment Design (`arXiv:2607.00844v1`)

This module defines the shared system-identification framework and canonical matrix constructions
from Shakouri, van Waarde, and Camlibel (`arXiv:2607.00844v1`, Sections 2–5):

- **Norms and Chebyshev invariants**: Euclidean `2`-norm `euclidNorm`, vector `ℓ₁`-norm
  `l1Norm`, spectral-norm seminorm `spectralNormSeminorm`, ambient spectral-norm Chebyshev radius
  `chebRadius`, extended Chebyshev radius `chebERadius`, Chebyshev centers `chebCenters`, system
  pair versions `sysChebRadius`, `sysChebERadius`, `sysChebCenters`, and the literal
  intrinsic-center variants `intrinsicChebRadius` / `intrinsicChebCenters` used only for errata
  witnesses.
- **Discrete-time LTI systems, behaviors, and Hankel data**: trajectory predicate
  `IsTrajectory`, finite-horizon behavior `restrictedBehavior`, data-consistent systems
  `consistentSystems`, data informativity `IsInformativeFor`, input-fixed behavior
  `inputBehavior`, universal inputs `IsUniversalInput`, enabling condition
  `EnablesUniversalDesign`, Hankel matrices `hankelH`, `hankel1`, `dataMatrix`, and persistency
  of excitation `IsPE`.
- **Canonical controllability, minimal-polynomial, and noise-ratio operators**: controllable pairs
  `controllablePairs`, minimal-polynomial bound `minPolyDegLe`, canonical monic annihilating
  coefficients `annihilatingCoeffs`, system-Hankel operators `MAB`, `MA`, `DAOf`, `DA`, `tildeDA`,
  shift selectors `shiftSelectorQ`, smallest data singular value `sigmaD`, controllability radius
  `gammaPk`, separation `deltaPk`, and uniform discreteness `IsUniformlyDiscrete`.

## Main declarations

- `Papers.«arxiv-2607.00844».euclidNorm`, `Papers.«arxiv-2607.00844».l1Norm`,
  `Papers.«arxiv-2607.00844».pairSpectralNorm`, `Papers.«arxiv-2607.00844».chebERadius`,
  `Papers.«arxiv-2607.00844».chebRadius`, `Papers.«arxiv-2607.00844».chebCenters`,
  `Papers.«arxiv-2607.00844».sysChebERadius`, `Papers.«arxiv-2607.00844».sysChebRadius`,
  `Papers.«arxiv-2607.00844».sysChebCenters`.
- `Papers.«arxiv-2607.00844».IsTrajectory`, `Papers.«arxiv-2607.00844».restrictedBehavior`,
  `Papers.«arxiv-2607.00844».consistentSystems`, `Papers.«arxiv-2607.00844».IsInformativeFor`,
  `Papers.«arxiv-2607.00844».inputBehavior`, `Papers.«arxiv-2607.00844».IsUniversalInput`,
  `Papers.«arxiv-2607.00844».EnablesUniversalDesign`.
- `Papers.«arxiv-2607.00844».hankelH`, `Papers.«arxiv-2607.00844».hankel1`,
  `Papers.«arxiv-2607.00844».dataMatrix`, `Papers.«arxiv-2607.00844».IsPE`,
  `Papers.«arxiv-2607.00844».controllablePairs`, `Papers.«arxiv-2607.00844».minPolyDegLe`,
  `Papers.«arxiv-2607.00844».annihilatingCoeffs`, `Papers.«arxiv-2607.00844».MAB`,
  `Papers.«arxiv-2607.00844».MA`, `Papers.«arxiv-2607.00844».DA`,
  `Papers.«arxiv-2607.00844».tildeDA`, `Papers.«arxiv-2607.00844».shiftSelectorQ`,
  `Papers.«arxiv-2607.00844».sigmaD`, `Papers.«arxiv-2607.00844».gammaPk`,
  `Papers.«arxiv-2607.00844».deltaPk`, `Papers.«arxiv-2607.00844».IsUniformlyDiscrete`.

## Source correspondence

- `preliminaries.tex` (`\label{sec:pre}`, `\label{sec:prob}`, `\label{eq:cheb}`,
  `\label{def:inf_rho}`, `\label{def:universal_experiment_noisy}`,
  `\label{def:enable_universal_experiment_noisy}`): norms, Chebyshev radii/centers, behaviors,
  consistency, informativity, universality, and enabling condition.
- `UED.tex` (`\label{eq:Sigma^{(k)}}`, `\label{eq:M_A,B^k}`, `\label{eq:d_A^k}`,
  `\label{eq:D_A^k}`): `minPolyDegLe`, `MAB`, `annihilatingCoeffs`, `DA`.
- `UED_noisy.tex` (`\label{eq:M_A^k}`, `\label{eq:gamma_def}`): `sigmaD`, `MA`, `gammaPk`,
  `deltaPk`, `IsUniformlyDiscrete`.
- `appendix.tex` (`\label{eq:def_Q}`): `tildeDA`, `shiftSelectorQ`.

## Formalization Notes

None (ambient Chebyshev radius used in `chebRadius`/`chebERadius`; see `Errata.lean` and
`README.md#formalization-notes` for `preliminaries.tex:63`).
-/

public section

open scoped ENNReal Kronecker Matrix Pointwise

namespace Papers.arxiv_2607_00844

/-! ### 1. Vector Norms, Matrix Spectral Seminorms, and Chebyshev Invariants -/

section Norms

/-- Euclidean `2`-norm `√(v ⬝ᵥ v)` of a finite vector `v : n → ℝ`. -/
noncomputable def euclidNorm {n : Type*} [Fintype n] (v : n → ℝ) : ℝ :=
  Real.sqrt (v ⬝ᵥ v)

/-- Definitional expansion of `euclidNorm`. -/
theorem euclidNorm_def {n : Type*} [Fintype n] (v : n → ℝ) :
    euclidNorm v = Real.sqrt (v ⬝ᵥ v) := by rfl

/-- `euclidNorm v` equals the `EuclideanSpace ℝ n` norm of `WithLp.toLp 2 v`. -/
theorem euclidNorm_eq_norm_toLp {n : Type*} [Fintype n] (v : n → ℝ) :
    euclidNorm v = ‖WithLp.toLp 2 v‖ := by
  rw [euclidNorm_def, EuclideanSpace.norm_eq]
  refine congrArg Real.sqrt ?_
  simp [dotProduct, sq]

@[simp] theorem euclidNorm_nonneg {n : Type*} [Fintype n] (v : n → ℝ) :
    0 ≤ euclidNorm v := Real.sqrt_nonneg _

@[simp] theorem euclidNorm_zero {n : Type*} [Fintype n] :
    euclidNorm (0 : n → ℝ) = 0 := by
  simp [euclidNorm_def]

@[simp] theorem euclidNorm_eq_zero_iff {n : Type*} [Fintype n] (v : n → ℝ) :
    euclidNorm v = 0 ↔ v = 0 := by
  rw [euclidNorm_eq_norm_toLp, norm_eq_zero]
  constructor
  · intro h; ext i; exact congrArg (fun z : EuclideanSpace ℝ n ↦ z i) h
  · intro h; subst h; rfl

@[simp] theorem euclidNorm_neg {n : Type*} [Fintype n] (v : n → ℝ) :
    euclidNorm (-v) = euclidNorm v := by
  simp [euclidNorm_def]

@[simp] theorem euclidNorm_smul {n : Type*} [Fintype n] (c : ℝ) (v : n → ℝ) :
    euclidNorm (c • v) = |c| * euclidNorm v := by
  rw [euclidNorm_eq_norm_toLp, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs,
    ← euclidNorm_eq_norm_toLp]

theorem euclidNorm_add_le {n : Type*} [Fintype n] (u v : n → ℝ) :
    euclidNorm (u + v) ≤ euclidNorm u + euclidNorm v := by
  simp only [euclidNorm_eq_norm_toLp, WithLp.toLp_add]
  exact norm_add_le _ _

theorem euclidNorm_sub_le {n : Type*} [Fintype n] (u v : n → ℝ) :
    euclidNorm (u - v) ≤ euclidNorm u + euclidNorm v := by
  rw [sub_eq_add_neg]; exact (euclidNorm_add_le u (-v)).trans_eq (by rw [euclidNorm_neg])

theorem euclidNorm_sub_rev {n : Type*} [Fintype n] (u v : n → ℝ) :
    euclidNorm (u - v) = euclidNorm (v - u) := by
  rw [← euclidNorm_neg, neg_sub]

/-- Squared Euclidean `2`-norm equals the dot product `v ⬝ᵥ v`. -/
theorem euclidNorm_sq {n : Type*} [Fintype n] (v : n → ℝ) :
    euclidNorm v ^ 2 = v ⬝ᵥ v := by
  rw [euclidNorm_def]
  exact Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i))

/-- Cauchy–Schwarz inequality for `dotProduct` in terms of `euclidNorm`. -/
theorem abs_dotProduct_le_euclidNorm {n : Type*} [Fintype n] (u v : n → ℝ) :
    |u ⬝ᵥ v| ≤ euclidNorm u * euclidNorm v := by
  rw [euclidNorm_eq_norm_toLp, euclidNorm_eq_norm_toLp]
  have hcs := abs_real_inner_le_norm (WithLp.toLp 2 u) (WithLp.toLp 2 v)
  simpa [PiLp.inner_apply, dotProduct, mul_comm] using hcs

/-- Submultiplicativity of matrix-vector product for `Matrix.spectralNorm` and `euclidNorm`. -/
theorem euclidNorm_mulVec_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (v : n → ℝ) :
    euclidNorm (M *ᵥ v) ≤ Matrix.spectralNorm M * euclidNorm v := by
  rw [euclidNorm_eq_norm_toLp, euclidNorm_eq_norm_toLp]
  exact M.norm_toEuclideanLin_le_spectralNorm (WithLp.toLp 2 v)

/-- Spectral norm bound characterization via `euclidNorm`. -/
theorem spectralNorm_le_iff_euclidNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M : Matrix m n ℝ} {c : ℝ} (hc : 0 ≤ c) :
    Matrix.spectralNorm M ≤ c ↔ ∀ v : n → ℝ, euclidNorm (M *ᵥ v) ≤ c * euclidNorm v := by
  rw [Matrix.spectralNorm_le_iff hc]
  constructor
  · intro h v
    rw [euclidNorm_eq_norm_toLp, euclidNorm_eq_norm_toLp]
    exact h (WithLp.toLp 2 v)
  · intro h x
    have hx := h x.ofLp
    rwa [euclidNorm_eq_norm_toLp, euclidNorm_eq_norm_toLp, WithLp.toLp_ofLp] at hx

/-- `ℓ₁`-norm `∑ i, |v i|` of a finite vector `v : n → ℝ`. -/
def l1Norm {n : Type*} [Fintype n] (v : n → ℝ) : ℝ :=
  ∑ i, |v i|

/-- Definitional expansion of `l1Norm`. -/
theorem l1Norm_def {n : Type*} [Fintype n] (v : n → ℝ) :
    l1Norm v = ∑ i, |v i| := by rfl

@[simp] theorem l1Norm_nonneg {n : Type*} [Fintype n] (v : n → ℝ) :
    0 ≤ l1Norm v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp] theorem l1Norm_zero {n : Type*} [Fintype n] :
    l1Norm (0 : n → ℝ) = 0 := by
  simp [l1Norm_def]

@[simp] theorem l1Norm_eq_zero_iff {n : Type*} [Fintype n] (v : n → ℝ) :
    l1Norm v = 0 ↔ v = 0 := by
  rw [l1Norm_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ abs_nonneg (v i))]
  simp [funext_iff]

/-- Spectral norm `Matrix.spectralNorm` packaged as a `Seminorm ℝ (Matrix p q ℝ)`. -/
noncomputable def spectralNormSeminorm (p q : Type*) [Fintype p] [Fintype q] [DecidableEq q] :
    Seminorm ℝ (Matrix p q ℝ) where
  toFun := Matrix.spectralNorm
  map_zero' := Matrix.spectralNorm_zero
  add_le' := Matrix.spectralNorm_add_le
  neg' := Matrix.spectralNorm_neg
  smul' := Matrix.spectralNorm_smul

@[simp] theorem spectralNormSeminorm_apply {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (M : Matrix p q ℝ) : spectralNormSeminorm p q M = Matrix.spectralNorm M := by rfl

/-- Linear equivalence `(Matrix n n ℝ × Matrix n m ℝ) ≃ₗ[ℝ] Matrix n (n ⊕ m) ℝ`
pairing `(A, B)` with `[A  B]`. -/
def fromColsLinearEquiv (n m : Type*) :
    (Matrix n n ℝ × Matrix n m ℝ) ≃ₗ[ℝ] Matrix n (n ⊕ m) ℝ where
  toFun p := Matrix.fromCols p.1 p.2
  invFun M := (Matrix.of fun i j ↦ M i (Sum.inl j), Matrix.of fun i j ↦ M i (Sum.inr j))
  left_inv p := by ext i j <;> simp
  right_inv M := by ext i (j | j) <;> simp
  map_add' p₁ p₂ := by ext i (j | j) <;> simp
  map_smul' c p := by ext i (j | j) <;> simp

@[simp] theorem fromColsLinearEquiv_apply {n m : Type*} (p : Matrix n n ℝ × Matrix n m ℝ) :
    fromColsLinearEquiv n m p = Matrix.fromCols p.1 p.2 := by rfl

/-- Spectral norm of `[A  B]` on `Matrix n n ℝ × Matrix n m ℝ`. -/
noncomputable def pairSpectralNorm {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (p : Matrix n n ℝ × Matrix n m ℝ) : ℝ :=
  Matrix.spectralNorm (Matrix.fromCols p.1 p.2)

/-- Definitional expansion of `pairSpectralNorm`. -/
theorem pairSpectralNorm_def {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (p : Matrix n n ℝ × Matrix n m ℝ) :
    pairSpectralNorm p = Matrix.spectralNorm (Matrix.fromCols p.1 p.2) := by rfl

@[simp] theorem pairSpectralNorm_nonneg {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (p : Matrix n n ℝ × Matrix n m ℝ) :
    0 ≤ pairSpectralNorm p := Matrix.spectralNorm_nonneg _

@[simp] theorem pairSpectralNorm_eq_zero_iff {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (p : Matrix n n ℝ × Matrix n m ℝ) :
    pairSpectralNorm p = 0 ↔ p = 0 := by
  rw [pairSpectralNorm_def, Matrix.spectralNorm_eq_zero_iff]
  constructor
  · intro h
    ext i j
    · simpa using congrArg (fun M : Matrix n (n ⊕ m) ℝ ↦ M i (Sum.inl j)) h
    · simpa using congrArg (fun M : Matrix n (n ⊕ m) ℝ ↦ M i (Sum.inr j)) h
  · intro h; subst h; simp [Matrix.fromCols_zero]

/-- Spectral norm of `A` is bounded by `pairSpectralNorm (A, B)`. -/
theorem spectralNorm_fst_le_pairSpectralNorm {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (p : Matrix n n ℝ × Matrix n m ℝ) :
    Matrix.spectralNorm p.1 ≤ pairSpectralNorm p := by
  rw [pairSpectralNorm_def, spectralNorm_le_iff_euclidNorm (Matrix.spectralNorm_nonneg _)]
  intro v
  let z : n ⊕ m → ℝ := Sum.elim v 0
  have hmul : Matrix.fromCols p.1 p.2 *ᵥ z = p.1 *ᵥ v := by
    rw [Matrix.fromCols_mulVec]
    simp [z]
  have hz : euclidNorm z = euclidNorm v := by
    simp [euclidNorm_def, z, dotProduct, Fintype.sum_sum_type]
  rw [← hmul, ← hz]
  exact euclidNorm_mulVec_le _ z

/-- Spectral norm of `B` is bounded by `pairSpectralNorm (A, B)`. -/
theorem spectralNorm_snd_le_pairSpectralNorm {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (p : Matrix n n ℝ × Matrix n m ℝ) :
    Matrix.spectralNorm p.2 ≤ pairSpectralNorm p := by
  rw [pairSpectralNorm_def, spectralNorm_le_iff_euclidNorm (Matrix.spectralNorm_nonneg _)]
  intro v
  let z : n ⊕ m → ℝ := Sum.elim 0 v
  have hmul : Matrix.fromCols p.1 p.2 *ᵥ z = p.2 *ᵥ v := by
    rw [Matrix.fromCols_mulVec]
    simp [z]
  have hz : euclidNorm z = euclidNorm v := by
    simp [euclidNorm_def, z, dotProduct, Fintype.sum_sum_type]
  rw [← hmul, ← hz]
  exact euclidNorm_mulVec_le _ z

/-- `pairSpectralNorm (A, B)` is bounded by `spectralNorm A + spectralNorm B`. -/
theorem pairSpectralNorm_le_add {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (p : Matrix n n ℝ × Matrix n m ℝ) :
    pairSpectralNorm p ≤ Matrix.spectralNorm p.1 + Matrix.spectralNorm p.2 := by
  rw [pairSpectralNorm_def,
    spectralNorm_le_iff_euclidNorm (add_nonneg (Matrix.spectralNorm_nonneg _)
      (Matrix.spectralNorm_nonneg _))]
  intro z
  have hz : euclidNorm z ^ 2 = euclidNorm (z ∘ Sum.inl) ^ 2 + euclidNorm (z ∘ Sum.inr) ^ 2 := by
    simp [euclidNorm_sq, dotProduct, Fintype.sum_sum_type]
  have h1 : euclidNorm (z ∘ Sum.inl) ≤ euclidNorm z :=
    (sq_le_sq₀ (euclidNorm_nonneg _) (euclidNorm_nonneg _)).mp <| by
      linarith [sq_nonneg (euclidNorm (z ∘ Sum.inr))]
  have h2 : euclidNorm (z ∘ Sum.inr) ≤ euclidNorm z :=
    (sq_le_sq₀ (euclidNorm_nonneg _) (euclidNorm_nonneg _)).mp <| by
      linarith [sq_nonneg (euclidNorm (z ∘ Sum.inl))]
  rw [Matrix.fromCols_mulVec]
  calc euclidNorm (p.1 *ᵥ (z ∘ Sum.inl) + p.2 *ᵥ (z ∘ Sum.inr))
      ≤ euclidNorm (p.1 *ᵥ (z ∘ Sum.inl)) + euclidNorm (p.2 *ᵥ (z ∘ Sum.inr)) :=
        euclidNorm_add_le _ _
    _ ≤ Matrix.spectralNorm p.1 * euclidNorm (z ∘ Sum.inl) +
          Matrix.spectralNorm p.2 * euclidNorm (z ∘ Sum.inr) :=
        add_le_add (euclidNorm_mulVec_le p.1 _) (euclidNorm_mulVec_le p.2 _)
    _ ≤ Matrix.spectralNorm p.1 * euclidNorm z + Matrix.spectralNorm p.2 * euclidNorm z :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (Matrix.spectralNorm_nonneg _))
          (mul_le_mul_of_nonneg_left h2 (Matrix.spectralNorm_nonneg _))
    _ = (Matrix.spectralNorm p.1 + Matrix.spectralNorm p.2) * euclidNorm z := by ring

/-- Spectral-norm seminorm on system pairs `(A, B) : Matrix n n ℝ × Matrix n m ℝ`. -/
noncomputable def pairSpectralSeminorm (n m : Type*) [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] : Seminorm ℝ (Matrix n n ℝ × Matrix n m ℝ) :=
  (spectralNormSeminorm n (n ⊕ m)).comp (fromColsLinearEquiv n m).toLinearMap

@[simp] theorem pairSpectralSeminorm_apply {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (p : Matrix n n ℝ × Matrix n m ℝ) :
    pairSpectralSeminorm n m p = pairSpectralNorm p := by rfl

end Norms

section Chebyshev

open scoped Matrix.Norms.L2Operator

section MatrixCheb
variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]

/-- Boundedness of `X : Set (Matrix p q ℝ)` under `Matrix.Norms.L2Operator` equals having a
uniform spectral-norm bound. -/
theorem isBounded_matrix_iff_spectralNorm {X : Set (Matrix p q ℝ)} :
    Bornology.IsBounded X ↔ ∃ R : ℝ, ∀ Y ∈ X, Matrix.spectralNorm Y ≤ R := by
  rw [isBounded_iff_forall_norm_le]
  simp only [Matrix.spectralNorm_eq_l2OpNorm]

/-- Extended ambient spectral-norm Chebyshev radius of `X : Set (Matrix p q ℝ)` in `ℝ≥0∞`,
returning `⊤` when `X` is unbounded. -/
noncomputable def chebERadius (X : Set (Matrix p q ℝ)) : ℝ≥0∞ :=
  ⨅ C : Matrix p q ℝ, ⨆ Y ∈ X, ENNReal.ofReal (Matrix.spectralNorm (C - Y))

/-- Definitional expansion of `chebERadius`. -/
theorem chebERadius_def (X : Set (Matrix p q ℝ)) :
    chebERadius X = ⨅ C : Matrix p q ℝ, ⨆ Y ∈ X, ENNReal.ofReal (Matrix.spectralNorm (C - Y)) := by
  rfl

/-- Real ambient spectral-norm Chebyshev radius of `X : Set (Matrix p q ℝ)`. -/
noncomputable def chebRadius (X : Set (Matrix p q ℝ)) : ℝ :=
  Metric.seminormChebyshevRadius (spectralNormSeminorm p q) X

/-- Definitional expansion of `chebRadius`. -/
theorem chebRadius_def (X : Set (Matrix p q ℝ)) :
    chebRadius X = Metric.seminormChebyshevRadius (spectralNormSeminorm p q) X := by rfl

/-- Ambient spectral-norm Chebyshev centers of `X : Set (Matrix p q ℝ)`. -/
noncomputable def chebCenters (X : Set (Matrix p q ℝ)) : Set (Matrix p q ℝ) :=
  Metric.chebyshevCenters (spectralNormSeminorm p q) X

/-- Definitional expansion of `chebCenters`. -/
theorem chebCenters_def (X : Set (Matrix p q ℝ)) :
    chebCenters X = Metric.chebyshevCenters (spectralNormSeminorm p q) X := by rfl

@[simp] theorem mem_chebCenters_iff {X : Set (Matrix p q ℝ)} {C : Matrix p q ℝ} :
    C ∈ chebCenters X ↔ ∀ Y ∈ X, Matrix.spectralNorm (C - Y) ≤ chebRadius X := by
  rw [chebCenters_def, chebRadius_def]
  exact Metric.mem_chebyshevCenters

@[simp] theorem chebERadius_empty : chebERadius (∅ : Set (Matrix p q ℝ)) = 0 := by
  simp [chebERadius_def]

@[simp] theorem chebRadius_empty : chebRadius (∅ : Set (Matrix p q ℝ)) = 0 := by
  rw [chebRadius_def]; exact Metric.seminormChebyshevRadius_empty _

@[simp] theorem chebERadius_singleton (X : Matrix p q ℝ) :
    chebERadius ({X} : Set (Matrix p q ℝ)) = 0 := by
  refine le_antisymm ?_ (bot_le : (0 : ℝ≥0∞) ≤ _)
  calc chebERadius {X}
      ≤ ⨆ Y ∈ ({X} : Set (Matrix p q ℝ)), ENNReal.ofReal (Matrix.spectralNorm (X - Y)) := by
        rw [chebERadius_def]; exact iInf_le _ X
    _ = 0 := by simp

@[simp] theorem chebRadius_singleton (X : Matrix p q ℝ) :
    chebRadius ({X} : Set (Matrix p q ℝ)) = 0 := by
  rw [chebRadius_def]; exact Metric.seminormChebyshevRadius_singleton _ X

/-- `chebERadius` is unconditionally monotone with respect to set inclusion. -/
theorem chebERadius_mono {X Y : Set (Matrix p q ℝ)} (hXY : X ⊆ Y) :
    chebERadius X ≤ chebERadius Y := by
  rw [chebERadius_def, chebERadius_def]
  refine le_iInf fun C ↦ (iInf_le _ C).trans (biSup_mono hXY)

/-- Upper bound on `chebERadius` from an enclosing spectral-norm ball. -/
theorem chebERadius_le_of_forall {X : Set (Matrix p q ℝ)} {C : Matrix p q ℝ} {r : ℝ}
    (hC : ∀ Y ∈ X, Matrix.spectralNorm (C - Y) ≤ r) :
    chebERadius X ≤ ENNReal.ofReal r := by
  rw [chebERadius_def]
  exact iInf_le_of_le C (iSup₂_le fun Y hY ↦ ENNReal.ofReal_le_ofReal (hC Y hY))

/-- Distance between two points in `X` is at most `2 * r` when `chebERadius X ≤ ofReal r`. -/
theorem spectralNorm_sub_le_two_mul_of_chebERadius_le {X : Set (Matrix p q ℝ)} {r : ℝ}
    (hr : 0 ≤ r) (hrad : chebERadius X ≤ ENNReal.ofReal r) {A B : Matrix p q ℝ}
    (hA : A ∈ X) (hB : B ∈ X) :
    Matrix.spectralNorm (A - B) ≤ 2 * r := by
  by_contra! hgt
  have heps : chebERadius X < ENNReal.ofReal (Matrix.spectralNorm (A - B) / 2) := by
    refine lt_of_le_of_lt hrad ?_
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  rw [chebERadius_def, iInf_lt_iff] at heps
  obtain ⟨C, hC⟩ := heps
  have hCA : Matrix.spectralNorm (C - A) < Matrix.spectralNorm (A - B) / 2 :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith [Matrix.spectralNorm_nonneg (A - B)])).mp
      (lt_of_le_of_lt (le_biSup (fun Z ↦ ENNReal.ofReal (Matrix.spectralNorm (C - Z))) hA) hC)
  have hCB : Matrix.spectralNorm (C - B) < Matrix.spectralNorm (A - B) / 2 :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith [Matrix.spectralNorm_nonneg (A - B)])).mp
      (lt_of_le_of_lt (le_biSup (fun Z ↦ ENNReal.ofReal (Matrix.spectralNorm (C - Z))) hB) hC)
  have htri : Matrix.spectralNorm (A - B) ≤
      Matrix.spectralNorm (C - A) + Matrix.spectralNorm (C - B) := by
    rw [show A - B = -(C - A) + (C - B) by abel]
    exact (Matrix.spectralNorm_add_le _ _).trans_eq (by rw [Matrix.spectralNorm_neg])
  linarith

/-- `chebERadius X = 0` iff `X` is a subsingleton. -/
theorem chebERadius_eq_zero_iff_subsingleton {X : Set (Matrix p q ℝ)} :
    chebERadius X = 0 ↔ X.Subsingleton := by
  constructor
  · intro h A hA B hB
    have hle : Matrix.spectralNorm (A - B) ≤ 2 * 0 :=
      spectralNorm_sub_le_two_mul_of_chebERadius_le le_rfl (by simpa using h.le) hA hB
    have hz : Matrix.spectralNorm (A - B) = 0 :=
      le_antisymm (by simpa using hle) (Matrix.spectralNorm_nonneg _)
    exact sub_eq_zero.mp ((Matrix.spectralNorm_eq_zero_iff _).mp hz)
  · intro h
    by_cases hne : X.Nonempty
    · obtain ⟨x, hx⟩ := hne
      have hX : X = {x} := Set.eq_singleton_iff_unique_mem.mpr ⟨hx, fun _ hy ↦ h hy hx⟩
      rw [hX, chebERadius_singleton]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, chebERadius_empty]

/-- Finiteness of `chebERadius X` characterizes boundedness of `X`. -/
theorem chebERadius_lt_top_iff_isBounded {X : Set (Matrix p q ℝ)} :
    chebERadius X < ⊤ ↔ Bornology.IsBounded X := by
  rw [isBounded_matrix_iff_spectralNorm]
  constructor
  · intro h
    rw [chebERadius_def, iInf_lt_iff] at h
    obtain ⟨C, hC⟩ := h
    obtain ⟨R, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧
        (⨆ Y ∈ X, ENNReal.ofReal (Matrix.spectralNorm (C - Y))) ≤ ENNReal.ofReal R :=
      ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hC.ne).ge⟩
    refine ⟨Matrix.spectralNorm C + R, fun Y hY ↦ ?_⟩
    have hCY : Matrix.spectralNorm (C - Y) ≤ R := by
      have hle : ENNReal.ofReal (Matrix.spectralNorm (C - Y)) ≤ ENNReal.ofReal R :=
        (le_biSup (fun Z ↦ ENNReal.ofReal (Matrix.spectralNorm (C - Z))) hY).trans hR.2
      exact (ENNReal.ofReal_le_ofReal_iff hR.1).mp hle
    have htri : Matrix.spectralNorm Y ≤ Matrix.spectralNorm C + Matrix.spectralNorm (C - Y) := by
      conv_lhs => rw [show Y = C - (C - Y) by abel]
      exact Matrix.spectralNorm_sub_le C (C - Y)
    linarith
  · rintro ⟨R, hR⟩
    refine lt_of_le_of_lt (chebERadius_le_of_forall (C := 0) (r := R) fun Y hY ↦ ?_)
      ENNReal.ofReal_lt_top
    simpa only [zero_sub, Matrix.spectralNorm_neg] using hR Y hY

/-- Upper bound on `chebRadius` from an enclosing spectral-norm ball on nonempty `X`. -/
theorem chebRadius_le_of_forall {X : Set (Matrix p q ℝ)} (hX : X.Nonempty)
    {C : Matrix p q ℝ} {r : ℝ} (hC : ∀ Y ∈ X, Matrix.spectralNorm (C - Y) ≤ r) :
    chebRadius X ≤ r := by
  rw [chebRadius_def]
  calc Metric.seminormChebyshevRadius (spectralNormSeminorm p q) X
      ≤ Metric.seminormEccentricity (spectralNormSeminorm p q) X C :=
        Metric.seminormChebyshevRadius_le_seminormEccentricity _ X C
    _ ≤ r := Metric.seminormEccentricity_le _ hX fun Y hY ↦ by
        simpa [spectralNormSeminorm_apply] using hC Y hY

/-- Monotonicity of real `chebRadius` when the ambient superset `Y` is bounded. -/
theorem chebRadius_le_of_subset_isBounded {X Y : Set (Matrix p q ℝ)}
    (hXY : X ⊆ Y) (hYb : Bornology.IsBounded Y) :
    chebRadius X ≤ chebRadius Y := by
  by_cases hXe : X.Nonempty
  · rw [isBounded_matrix_iff_spectralNorm] at hYb
    obtain ⟨R, hR⟩ := hYb
    rw [chebRadius_def, chebRadius_def, Metric.seminormChebyshevRadius_def,
      Metric.seminormChebyshevRadius_def]
    refine le_csInf ⟨_, Set.mem_image_of_mem _ (Set.mem_univ (0 : Matrix p q ℝ))⟩ ?_
    rintro _ ⟨C, _, rfl⟩
    refine csInf_le_of_le
      ⟨0, by rintro _ ⟨_, _, rfl⟩; exact Metric.seminormEccentricity_nonneg _ _ _⟩
      (Set.mem_image_of_mem _ (Set.mem_univ C)) ?_
    rw [Metric.seminormEccentricity_def, Metric.seminormEccentricity_def]
    refine csSup_le_csSup (α := ℝ) ?_
      (hXe.image (fun Z ↦ spectralNormSeminorm p q (C - Z))) (Set.image_mono hXY)
    refine ⟨Matrix.spectralNorm C + R, ?_⟩
    rintro _ ⟨Z, hZ, rfl⟩
    simpa [spectralNormSeminorm_apply] using
      (Matrix.spectralNorm_sub_le C Z).trans (add_le_add_right (hR Z hZ) _)
  · rw [Set.not_nonempty_iff_eq_empty.mp hXe, chebRadius_empty, chebRadius_def]
    exact Metric.seminormChebyshevRadius_nonneg _ Y

/-- On nonempty bounded sets, `chebERadius X = ENNReal.ofReal (chebRadius X)`. -/
theorem chebERadius_eq_ofReal_chebRadius {X : Set (Matrix p q ℝ)} (hX : X.Nonempty)
    (hb : Bornology.IsBounded X) :
    chebERadius X = ENNReal.ofReal (chebRadius X) := by
  rw [isBounded_matrix_iff_spectralNorm] at hb
  obtain ⟨R, hR⟩ := hb
  have hstep : ∀ ε : ℝ, 0 < ε → chebERadius X ≤ ENNReal.ofReal (chebRadius X + ε) := by
    intro ε hε
    obtain ⟨C, hC⟩ : ∃ C : Matrix p q ℝ,
        Metric.seminormEccentricity (spectralNormSeminorm p q) X C < chebRadius X + ε := by
      rw [chebRadius_def, Metric.seminormChebyshevRadius_def]
      obtain ⟨_, ⟨C, _, rfl⟩, hlt⟩ := Real.lt_sInf_add_pos
        ⟨_, Set.mem_image_of_mem _ (Set.mem_univ (0 : Matrix p q ℝ))⟩ hε
      exact ⟨C, hlt⟩
    refine chebERadius_le_of_forall (C := C) (r := chebRadius X + ε) fun Y hY ↦ ?_
    have hbdd : BddAbove ((fun Z ↦ spectralNormSeminorm p q (C - Z)) '' X) :=
      ⟨Matrix.spectralNorm C + R, by
        rintro _ ⟨Z, hZ, rfl⟩
        exact (Matrix.spectralNorm_sub_le C Z).trans (add_le_add_right (hR Z hZ) _)⟩
    have hle := le_csSup hbdd (Set.mem_image_of_mem _ hY)
    rw [← Metric.seminormEccentricity_def] at hle
    exact (by simpa using hle : Matrix.spectralNorm (C - Y) ≤ _).trans hC.le
  refine le_antisymm ?_ ?_
  · have hlt : chebERadius X < ⊤ :=
      lt_of_le_of_lt (hstep 1 one_pos) ENNReal.ofReal_lt_top
    have htoReal : (chebERadius X).toReal ≤ chebRadius X := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have h1 := hstep ε hε
      have hcr : 0 ≤ chebRadius X + ε := by
        rw [chebRadius_def]
        linarith [Metric.seminormChebyshevRadius_nonneg (spectralNormSeminorm p q) X]
      exact ENNReal.toReal_le_of_le_ofReal hcr h1
    rw [← ENNReal.ofReal_toReal hlt.ne]
    exact ENNReal.ofReal_le_ofReal htoReal
  · rw [chebRadius_def, Metric.seminormChebyshevRadius_def, chebERadius_def]
    refine le_iInf fun C ↦ ?_
    by_cases hfin : (⨆ Y ∈ X, ENNReal.ofReal (Matrix.spectralNorm (C - Y))) = ⊤
    · simp [hfin]
    · have hle : chebRadius X ≤ (⨆ Y ∈ X, ENNReal.ofReal (Matrix.spectralNorm (C - Y))).toReal :=
        chebRadius_le_of_forall hX fun Y hY ↦ by
          have := le_biSup (fun Z ↦ ENNReal.ofReal (Matrix.spectralNorm (C - Z))) hY
          rw [← ENNReal.ofReal_toReal hfin] at this
          exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp this
      exact (ENNReal.ofReal_le_ofReal hle).trans_eq (ENNReal.ofReal_toReal hfin)

/-- Literal intrinsic Chebyshev radius `inf_{C ∈ X} sup_{Y ∈ X} ‖C - Y‖` (`preliminaries.tex:63`),
provided strictly to formalize counterexamples in `Errata.lean`. -/
noncomputable def intrinsicChebRadius (X : Set (Matrix p q ℝ)) : ℝ :=
  sInf {r : ℝ | ∃ C ∈ X, r = sSup ((fun Y ↦ Matrix.spectralNorm (C - Y)) '' X)}

theorem intrinsicChebRadius_def (X : Set (Matrix p q ℝ)) :
    intrinsicChebRadius X =
      sInf {r : ℝ | ∃ C ∈ X, r = sSup ((fun Y ↦ Matrix.spectralNorm (C - Y)) '' X)} := by rfl

/-- Literal intrinsic Chebyshev centers (`preliminaries.tex:68`), provided strictly for
`Errata.lean`. -/
def intrinsicChebCenters (X : Set (Matrix p q ℝ)) : Set (Matrix p q ℝ) :=
  {C ∈ X | ∀ Y ∈ X, Matrix.spectralNorm (C - Y) ≤ intrinsicChebRadius X}

@[simp] theorem mem_intrinsicChebCenters_iff {X : Set (Matrix p q ℝ)} {C : Matrix p q ℝ} :
    C ∈ intrinsicChebCenters X ↔
      C ∈ X ∧ ∀ Y ∈ X, Matrix.spectralNorm (C - Y) ≤ intrinsicChebRadius X := Iff.rfl

end MatrixCheb

section PairCheb
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- Boundedness of `S : Set (Matrix n n ℝ × Matrix n m ℝ)` equals having a uniform
`pairSpectralNorm` bound. -/
theorem isBounded_pair_iff_pairSpectralNorm {S : Set (Matrix n n ℝ × Matrix n m ℝ)} :
    Bornology.IsBounded S ↔ ∃ R : ℝ, ∀ p ∈ S, pairSpectralNorm p ≤ R := by
  rw [Metric.isBounded_iff]
  constructor
  · rintro ⟨C, hC⟩
    by_cases hne : S.Nonempty
    · obtain ⟨p₀, hp₀⟩ := hne
      refine ⟨2 * max C 0 + pairSpectralNorm p₀, fun p hp ↦ ?_⟩
      have hdist : dist p p₀ ≤ C := hC hp hp₀
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, ← Matrix.spectralNorm_eq_l2OpNorm,
        ← Matrix.spectralNorm_eq_l2OpNorm, max_le_iff] at hdist
      have h1 : Matrix.spectralNorm (p.1 - p₀.1) ≤ max C 0 := hdist.1.trans (le_max_left _ _)
      have h2 : Matrix.spectralNorm (p.2 - p₀.2) ≤ max C 0 := hdist.2.trans (le_max_left _ _)
      have hsub : pairSpectralNorm p ≤ pairSpectralNorm (p - p₀) + pairSpectralNorm p₀ := by
        rw [pairSpectralNorm_def, pairSpectralNorm_def, pairSpectralNorm_def]
        have hfc : Matrix.fromCols p.1 p.2 =
            Matrix.fromCols (p.1 - p₀.1) (p.2 - p₀.2) + Matrix.fromCols p₀.1 p₀.2 := by
          ext i (j | j) <;> simp
        rw [hfc]
        exact Matrix.spectralNorm_add_le _ _
      have hadd : pairSpectralNorm (p - p₀) ≤
          Matrix.spectralNorm (p.1 - p₀.1) + Matrix.spectralNorm (p.2 - p₀.2) :=
        pairSpectralNorm_le_add (p - p₀)
      linarith
    · refine ⟨0, fun p hp ↦ False.elim (hne ⟨p, hp⟩)⟩
  · rintro ⟨R, hR⟩
    refine ⟨2 * max R 0, fun p hp q hq ↦ ?_⟩
    rw [Prod.dist_eq, max_le_iff]
    constructor <;> rw [dist_eq_norm, ← Matrix.spectralNorm_eq_l2OpNorm]
    · calc Matrix.spectralNorm (p.1 - q.1)
          ≤ Matrix.spectralNorm p.1 + Matrix.spectralNorm q.1 := Matrix.spectralNorm_sub_le _ _
        _ ≤ pairSpectralNorm p + pairSpectralNorm q :=
            add_le_add (spectralNorm_fst_le_pairSpectralNorm p)
              (spectralNorm_fst_le_pairSpectralNorm q)
        _ ≤ R + R := add_le_add (hR p hp) (hR q hq)
        _ ≤ 2 * max R 0 := by linarith [le_max_left R 0]
    · calc Matrix.spectralNorm (p.2 - q.2)
          ≤ Matrix.spectralNorm p.2 + Matrix.spectralNorm q.2 := Matrix.spectralNorm_sub_le _ _
        _ ≤ pairSpectralNorm p + pairSpectralNorm q :=
            add_le_add (spectralNorm_snd_le_pairSpectralNorm p)
              (spectralNorm_snd_le_pairSpectralNorm q)
        _ ≤ R + R := add_le_add (hR p hp) (hR q hq)
        _ ≤ 2 * max R 0 := by linarith [le_max_left R 0]

/-- Extended ambient spectral-norm Chebyshev radius for system pairs `S`. -/
noncomputable def sysChebERadius (S : Set (Matrix n n ℝ × Matrix n m ℝ)) : ℝ≥0∞ :=
  chebERadius ((fun p ↦ Matrix.fromCols p.1 p.2) '' S)

/-- Definitional expansion of `sysChebERadius`. -/
theorem sysChebERadius_def (S : Set (Matrix n n ℝ × Matrix n m ℝ)) :
    sysChebERadius S = chebERadius ((fun p ↦ Matrix.fromCols p.1 p.2) '' S) := by rfl

/-- Real ambient spectral-norm Chebyshev radius for system pairs `S`. -/
noncomputable def sysChebRadius (S : Set (Matrix n n ℝ × Matrix n m ℝ)) : ℝ :=
  chebRadius ((fun p ↦ Matrix.fromCols p.1 p.2) '' S)

/-- Definitional expansion of `sysChebRadius`. -/
theorem sysChebRadius_def (S : Set (Matrix n n ℝ × Matrix n m ℝ)) :
    sysChebRadius S = chebRadius ((fun p ↦ Matrix.fromCols p.1 p.2) '' S) := by rfl

/-- Ambient spectral-norm Chebyshev centers for system pairs `S`. -/
noncomputable def sysChebCenters (S : Set (Matrix n n ℝ × Matrix n m ℝ)) :
    Set (Matrix n n ℝ × Matrix n m ℝ) :=
  {p | Matrix.fromCols p.1 p.2 ∈ chebCenters ((fun q ↦ Matrix.fromCols q.1 q.2) '' S)}

@[simp] theorem mem_sysChebCenters_iff {S : Set (Matrix n n ℝ × Matrix n m ℝ)}
    {p : Matrix n n ℝ × Matrix n m ℝ} :
    p ∈ sysChebCenters S ↔
      Matrix.fromCols p.1 p.2 ∈ chebCenters ((fun q ↦ Matrix.fromCols q.1 q.2) '' S) := Iff.rfl

theorem sysChebERadius_mono {S T : Set (Matrix n n ℝ × Matrix n m ℝ)} (h : S ⊆ T) :
    sysChebERadius S ≤ sysChebERadius T :=
  chebERadius_mono (Set.image_mono h)

theorem sysChebERadius_le_of_forall {S : Set (Matrix n n ℝ × Matrix n m ℝ)}
    {C : Matrix n n ℝ × Matrix n m ℝ} {r : ℝ}
    (hC : ∀ p ∈ S, pairSpectralNorm (C - p) ≤ r) :
    sysChebERadius S ≤ ENNReal.ofReal r := by
  refine chebERadius_le_of_forall (C := Matrix.fromCols C.1 C.2) ?_
  rintro _ ⟨p, hp, rfl⟩
  have hfc : Matrix.fromCols C.1 C.2 - Matrix.fromCols p.1 p.2 =
      Matrix.fromCols (C.1 - p.1) (C.2 - p.2) := by
    ext i (j | j) <;> simp
  rw [hfc]
  exact hC p hp

theorem sysChebERadius_eq_zero_iff_subsingleton {S : Set (Matrix n n ℝ × Matrix n m ℝ)} :
    sysChebERadius S = 0 ↔ S.Subsingleton := by
  rw [sysChebERadius_def, chebERadius_eq_zero_iff_subsingleton]
  constructor
  · intro h p hp q hq
    exact Prod.ext_iff.mpr (Matrix.fromCols_inj
      (h (Set.mem_image_of_mem _ hp) (Set.mem_image_of_mem _ hq)))
  · rintro h _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    rw [h hp hq]

theorem sysChebERadius_lt_top_iff_isBounded {S : Set (Matrix n n ℝ × Matrix n m ℝ)} :
    sysChebERadius S < ⊤ ↔ Bornology.IsBounded S := by
  rw [sysChebERadius_def, chebERadius_lt_top_iff_isBounded, isBounded_matrix_iff_spectralNorm,
    isBounded_pair_iff_pairSpectralNorm]
  simp only [Set.forall_mem_image, pairSpectralNorm_def]

theorem sysChebERadius_eq_ofReal_sysChebRadius {S : Set (Matrix n n ℝ × Matrix n m ℝ)}
    (hS : S.Nonempty) (hb : Bornology.IsBounded S) :
    sysChebERadius S = ENNReal.ofReal (sysChebRadius S) := by
  refine chebERadius_eq_ofReal_chebRadius (hS.image _) ?_
  rw [isBounded_matrix_iff_spectralNorm]
  rw [isBounded_pair_iff_pairSpectralNorm] at hb
  obtain ⟨R, hR⟩ := hb
  exact ⟨R, Set.forall_mem_image.mpr hR⟩

end PairCheb

end Chebyshev

/-! ### 2. System Class, Behaviors, Data-Consistency, Informativity, and Universal Inputs -/

section SystemsAndExperimentDesign

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Zero-extension of a finite-horizon signal `v : Fin T → q` to `ℕ → q`. -/
def extendFin {q : Type*} [Zero q] {T : ℕ} (v : Fin T → q) : ℕ → q :=
  fun t ↦ if h : t < T then v ⟨t, h⟩ else 0

@[simp] theorem extendFin_of_lt {q : Type*} [Zero q] {T : ℕ} (v : Fin T → q)
    {t : ℕ} (ht : t < T) : extendFin v t = v ⟨t, ht⟩ := by
  simp [extendFin, ht]

theorem extendFin_fin {q : Type*} [Zero q] {T : ℕ} (v : Fin T → q) (t : Fin T) :
    extendFin v t = v t := by simp [extendFin]

@[simp] theorem extendFin_of_le {q : Type*} [Zero q] {T : ℕ} (v : Fin T → q)
    {t : ℕ} (ht : T ≤ t) : extendFin v t = 0 := by
  simp [extendFin, Nat.not_lt_of_ge ht]

/-- Input-state trajectory `(u, x) ∈ 𝔓(A, B)` (`preliminaries.tex:98-103`): there exists
noise `w` with `‖w(t)‖ ≤ ε` for all `t` such that `x(t + 1) = A x(t) + B u(t) + w(t)`. -/
def IsTrajectory (A : Matrix n n ℝ) (B : Matrix n m ℝ) (ε : ℝ)
    (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) : Prop :=
  ∃ w : ℕ → n → ℝ, (∀ t : ℕ, euclidNorm (w t) ≤ ε) ∧
    (∀ t : ℕ, x (t + 1) = A *ᵥ x t + B *ᵥ u t + w t)

theorem isTrajectory_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (ε : ℝ)
    (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) :
    IsTrajectory A B ε u x = (∃ w : ℕ → n → ℝ, (∀ t : ℕ, euclidNorm (w t) ≤ ε) ∧
      (∀ t : ℕ, x (t + 1) = A *ᵥ x t + B *ᵥ u t + w t)) := by rfl

@[simp] theorem isTrajectory_zero_iff (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (u : ℕ → m → ℝ) (x : ℕ → n → ℝ) :
    IsTrajectory A B 0 u x ↔ ∀ t : ℕ, x (t + 1) = A *ᵥ x t + B *ᵥ u t := by
  constructor
  · rintro ⟨w, hw, hx⟩ t
    have hw0 : w t = 0 := (euclidNorm_eq_zero_iff _).mp
      (le_antisymm (hw t) (euclidNorm_nonneg _))
    simp [hx t, hw0]
  · intro hx
    refine ⟨0, fun _ ↦ by simp, fun t ↦ by simp [hx t]⟩

/-- `T`-restricted input-state behavior `𝔓_T(A, B)` (`preliminaries.tex:105-107`). -/
def restrictedBehavior (A : Matrix n n ℝ) (B : Matrix n m ℝ) (ε : ℝ) (T : ℕ) :
    Set ((Fin T → m → ℝ) × (Fin (T + 1) → n → ℝ)) :=
  {D | ∃ u x, IsTrajectory A B ε u x ∧
    (∀ t : Fin T, u t = D.1 t) ∧ (∀ t : Fin (T + 1), x t = D.2 t)}

theorem mem_restrictedBehavior_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ} {ε : ℝ} {T : ℕ}
    (hε : 0 ≤ ε) {uBar : Fin T → m → ℝ} {xBar : Fin (T + 1) → n → ℝ} :
    (uBar, xBar) ∈ restrictedBehavior A B ε T ↔
      ∃ w : Fin T → n → ℝ, (∀ t : Fin T, euclidNorm (w t) ≤ ε) ∧
        (∀ t : Fin T, xBar t.succ = A *ᵥ xBar t.castSucc + B *ᵥ uBar t + w t) := by
  constructor
  · rintro ⟨u, x, ⟨w, hw, hx⟩, hu, hxs⟩
    dsimp only at hu hxs
    refine ⟨fun t ↦ w t, fun t ↦ hw t, fun t ↦ ?_⟩
    rw [← hxs t.succ, ← hxs t.castSucc, ← hu t]
    exact hx t
  · rintro ⟨w, hw, hx⟩
    let u : ℕ → m → ℝ := extendFin uBar
    let wExt : ℕ → n → ℝ := extendFin w
    let x : ℕ → n → ℝ := fun t ↦ if h : t ≤ T then xBar ⟨t, Nat.lt_succ_of_le h⟩ else
      Nat.recOn (t - T) (xBar ⟨T, Nat.lt_succ_self T⟩)
        (fun s prev ↦ A *ᵥ prev + B *ᵥ u (T + s) + wExt (T + s))
    refine ⟨u, x, ⟨wExt, ?_, ?_⟩, fun t ↦ by simp [u], fun t ↦ ?_⟩
    · intro t
      by_cases ht : t < T
      · simp [wExt, ht, hw ⟨t, ht⟩]
      · simp [wExt, Nat.not_lt.mp ht, hε]
    · intro t
      by_cases ht : t < T
      · dsimp only [x]
        split_ifs with h1 h2
        · have hxt := hx ⟨t, ht⟩
          simpa [u, wExt, ht, Fin.succ, Fin.castSucc] using hxt
        all_goals omega
      · by_cases heq : t = T
        · subst heq
          dsimp only [x]
          split_ifs with h1 h2 <;> first | (exfalso; omega) | simp
        · dsimp only [x]
          split_ifs with h1 h2
          any_goals omega
          rw [show t + 1 - T = (t - T) + 1 by omega]
          dsimp only
          rw [show T + (t - T) = t by omega]
    · dsimp only [x]
      split_ifs with h1
      · rfl
      · exact absurd (Nat.le_of_lt_succ t.isLt) h1

/-- Set of data-consistent systems `Σ_D` (`preliminaries.tex:116`). -/
def consistentSystems (ε : ℝ) (T : ℕ) (u : Fin T → m → ℝ) (x : Fin (T + 1) → n → ℝ) :
    Set (Matrix n n ℝ × Matrix n m ℝ) :=
  {p | (u, x) ∈ restrictedBehavior p.1 p.2 ε T}

@[simp] theorem mem_consistentSystems_iff {ε : ℝ} {T : ℕ} {u : Fin T → m → ℝ}
    {x : Fin (T + 1) → n → ℝ} {p : Matrix n n ℝ × Matrix n m ℝ} :
    p ∈ consistentSystems ε T u x ↔ (u, x) ∈ restrictedBehavior p.1 p.2 ε T := Iff.rfl

/-- Data informativity for `ρ`-accuracy identification (`preliminaries.tex:142-150`, Def. 1). -/
def IsInformativeFor [DecidableEq n] [DecidableEq m]
    (SigmaPk : Set (Matrix n n ℝ × Matrix n m ℝ)) (ε ρ : ℝ) (T : ℕ)
    (u : Fin T → m → ℝ) (x : Fin (T + 1) → n → ℝ) : Prop :=
  sysChebERadius (consistentSystems ε T u x ∩ SigmaPk) ≤ ENNReal.ofReal ρ

@[simp] theorem isInformativeFor_iff [DecidableEq n] [DecidableEq m]
    (SigmaPk : Set (Matrix n n ℝ × Matrix n m ℝ)) (ε ρ : ℝ) (T : ℕ)
    (u : Fin T → m → ℝ) (x : Fin (T + 1) → n → ℝ) :
    IsInformativeFor SigmaPk ε ρ T u x ↔
      sysChebERadius (consistentSystems ε T u x ∩ SigmaPk) ≤ ENNReal.ofReal ρ := Iff.rfl

/-- Exact-identification informativity (`ρ = 0`) means `consistentSystems ∩ SigmaPk` is a
subsingleton (singleton when `D` is generated by a system in `SigmaPk`). -/
theorem isInformativeFor_zero_iff [DecidableEq n] [DecidableEq m]
    (SigmaPk : Set (Matrix n n ℝ × Matrix n m ℝ)) (ε : ℝ) (T : ℕ)
    (u : Fin T → m → ℝ) (x : Fin (T + 1) → n → ℝ) :
    IsInformativeFor SigmaPk ε 0 T u x ↔
      (consistentSystems ε T u x ∩ SigmaPk).Subsingleton := by
  rw [isInformativeFor_iff, ENNReal.ofReal_zero, nonpos_iff_eq_zero,
    sysChebERadius_eq_zero_iff_subsingleton]

/-- Set `𝔓(A, B, u_{[0,T-1]})` of datasets collected by applying `u` to `(A, B)`
(`preliminaries.tex:184`). -/
def inputBehavior (A : Matrix n n ℝ) (B : Matrix n m ℝ) (ε : ℝ) (T : ℕ)
    (u : Fin T → m → ℝ) : Set ((Fin T → m → ℝ) × (Fin (T + 1) → n → ℝ)) :=
  {D ∈ restrictedBehavior A B ε T | D.1 = u}

@[simp] theorem mem_inputBehavior_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ} {ε : ℝ} {T : ℕ}
    {u : Fin T → m → ℝ} {D : (Fin T → m → ℝ) × (Fin (T + 1) → n → ℝ)} :
    D ∈ inputBehavior A B ε T u ↔ D ∈ restrictedBehavior A B ε T ∧ D.1 = u := Iff.rfl

/-- Universal input predicate (`preliminaries.tex:188-195`, Def. 2). -/
def IsUniversalInput [DecidableEq n] [DecidableEq m]
    (SigmaPk : Set (Matrix n n ℝ × Matrix n m ℝ)) (ε ρ : ℝ) (T : ℕ)
    (u : Fin T → m → ℝ) : Prop :=
  ∀ p ∈ SigmaPk, ∀ D ∈ inputBehavior p.1 p.2 ε T u, IsInformativeFor SigmaPk ε ρ T D.1 D.2

theorem isUniversalInput_iff [DecidableEq n] [DecidableEq m]
    {SigmaPk : Set (Matrix n n ℝ × Matrix n m ℝ)} {ε ρ : ℝ} {T : ℕ} {u : Fin T → m → ℝ} :
    IsUniversalInput SigmaPk ε ρ T u ↔
      ∀ p ∈ SigmaPk, ∀ x : Fin (T + 1) → n → ℝ,
        (u, x) ∈ restrictedBehavior p.1 p.2 ε T → IsInformativeFor SigmaPk ε ρ T u x := by
  constructor
  · intro h p hp x hx; exact h p hp (u, x) ⟨hx, rfl⟩
  · rintro h p hp ⟨u', x'⟩ ⟨hx', rfl⟩; exact h p hp x' hx'

/-- Enabling universal experiment design (`preliminaries.tex:210-213`, Def. 3). -/
def EnablesUniversalDesign [DecidableEq n] [DecidableEq m]
    (SigmaPk : Set (Matrix n n ℝ × Matrix n m ℝ)) (ε ρ : ℝ) : Prop :=
  ∃ T : ℕ, 0 < T ∧ ∃ u : Fin T → m → ℝ, IsUniversalInput SigmaPk ε ρ T u

theorem enablesUniversalDesign_iff [DecidableEq n] [DecidableEq m]
    (SigmaPk : Set (Matrix n n ℝ × Matrix n m ℝ)) (ε ρ : ℝ) :
    EnablesUniversalDesign SigmaPk ε ρ ↔
      ∃ T : ℕ, 0 < T ∧ ∃ u : Fin T → m → ℝ, IsUniversalInput SigmaPk ε ρ T u := Iff.rfl

end SystemsAndExperimentDesign

/-! ### 3. Hankel Matrices, Controllability, Minimal Polynomials, and Matrix Operators -/

section MatrixOperators

section HankelAndData

/-- Depth-`k` Hankel matrix `H_k(v_{[0, T-1]})` (`preliminaries.tex:18-21`), backed by
`Dynamics.hankelMatrixNat`. -/
def hankelH {q : Type*} {T : ℕ} (v : Fin T → q → ℝ) (k : ℕ) :
    Matrix (Fin k × q) (Fin (T + 1 - k)) ℝ :=
  Dynamics.hankelMatrixNat (extendFin v) 0 k (T + 1 - k)

@[simp] theorem hankelH_apply {q : Type*} {T : ℕ} (v : Fin T → q → ℝ) (k : ℕ)
    (r : Fin k × q) (c : Fin (T + 1 - k)) (hk : k ≤ T) :
    hankelH v k r c = v ⟨(r.1 : ℕ) + (c : ℕ), by omega⟩ r.2 := by
  have hlt : 0 + (r.1 : ℕ) + (c : ℕ) < T := by omega
  rw [hankelH, Dynamics.hankelMatrixNat_apply, extendFin_of_lt v hlt]
  simp only [Nat.zero_add]

/-- Depth-`1` Hankel matrix `H_1(v_{[0, T-1]}) : Matrix q (Fin T) ℝ`, backed by
`Dynamics.hankelWindowNat`. -/
def hankel1 {q : Type*} {T : ℕ} (v : Fin T → q → ℝ) : Matrix q (Fin T) ℝ :=
  Dynamics.hankelWindowNat (extendFin v) 0 T

@[simp] theorem hankel1_apply {q : Type*} {T : ℕ} (v : Fin T → q → ℝ) (i : q) (c : Fin T) :
    hankel1 v i c = v c i := by
  simp [hankel1, Dynamics.hankelWindowNat_apply]

/-- Prefix state window `x_{[0, T-1]} : Fin T → n → ℝ` of `x : Fin (T + 1) → n → ℝ`. -/
def statePrefix {n : Type*} {T : ℕ} (x : Fin (T + 1) → n → ℝ) : Fin T → n → ℝ :=
  fun t ↦ x t.castSucc

/-- Suffix state window `x_{[1, T]} : Fin T → n → ℝ` of `x : Fin (T + 1) → n → ℝ`. -/
def stateSuffix {n : Type*} {T : ℕ} (x : Fin (T + 1) → n → ℝ) : Fin T → n → ℝ :=
  fun t ↦ x t.succ

@[simp] theorem statePrefix_apply {n : Type*} {T : ℕ} (x : Fin (T + 1) → n → ℝ) (t : Fin T) :
    statePrefix x t = x t.castSucc := by rfl

@[simp] theorem stateSuffix_apply {n : Type*} {T : ℕ} (x : Fin (T + 1) → n → ℝ) (t : Fin T) :
    stateSuffix x t = x t.succ := by rfl

/-- Stacked data matrix `[H_1(x_{[0, T-1]}); H_1(u_{[0, T-1]})]`. -/
def dataMatrix {n m : Type*} {T : ℕ} (u : Fin T → m → ℝ) (x : Fin (T + 1) → n → ℝ) :
    Matrix (n ⊕ m) (Fin T) ℝ :=
  Matrix.fromRows (hankel1 (statePrefix x)) (hankel1 u)

theorem dataMatrix_def {n m : Type*} {T : ℕ} (u : Fin T → m → ℝ) (x : Fin (T + 1) → n → ℝ) :
    dataMatrix u x = Matrix.fromRows (hankel1 (statePrefix x)) (hankel1 u) := by rfl

/-- Persistency of excitation of order `k` (`preliminaries.tex:23`), backed by
`Dynamics.IsPersistentlyExciting`. -/
def IsPE {q : Type*} [Fintype q] {T : ℕ} (v : Fin T → q → ℝ) (k : ℕ) : Prop :=
  Dynamics.IsPersistentlyExciting (extendFin v) T k

@[simp] theorem isPE_iff {q : Type*} [Fintype q] {T : ℕ} (v : Fin T → q → ℝ) (k : ℕ) :
    IsPE v k ↔ k ≤ T + 1 ∧ (hankelH v k).rank = Fintype.card q * k := by
  rw [IsPE, Dynamics.isPersistentlyExciting_iff, hankelH]

/-- Set of controllable pairs `Σ_cont` (`UED.tex:4`), backed by `Matrix.IsControllable`. -/
def controllablePairs (n m : Type*) [Fintype n] [DecidableEq n] [Fintype m] :
    Set (Matrix n n ℝ × Matrix n m ℝ) :=
  {p | Matrix.IsControllable p.1 p.2}

@[simp] theorem mem_controllablePairs_iff {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {p : Matrix n n ℝ × Matrix n m ℝ} :
    p ∈ controllablePairs n m ↔ Matrix.IsControllable p.1 p.2 := Iff.rfl

/-- Set `Σ^{(k)}` of pairs `(A, B)` with minimal-polynomial degree `≤ k` (`UED.tex:324`). -/
def minPolyDegLe (n m : Type*) [Fintype n] [DecidableEq n] (k : ℕ) :
    Set (Matrix n n ℝ × Matrix n m ℝ) :=
  {p | (minpoly ℝ p.1).natDegree ≤ k}

@[simp] theorem mem_minPolyDegLe_iff {n m : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
    {p : Matrix n n ℝ × Matrix n m ℝ} :
    p ∈ minPolyDegLe n m k ↔ (minpoly ℝ p.1).natDegree ≤ k := Iff.rfl

end HankelAndData

section AnnihilatingAndOperators

/-- Canonical monic degree-`k` annihilating polynomial for `A` (when `deg(μ_A) ≤ k`): uses
`A.charpoly` at `k = |n|` and `X ^ (k - deg(μ_A)) * μ_A` otherwise. -/
noncomputable def annihilatingPoly {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (k : ℕ) : Polynomial ℝ :=
  if k = Fintype.card n then A.charpoly
  else Polynomial.X ^ (k - (minpoly ℝ A).natDegree) * minpoly ℝ A

/-- Canonical monic annihilating coefficient vector `d_A^{(k)} : Fin (k + 1) → ℝ`
(`UED.tex:184, 336`). -/
noncomputable def annihilatingCoeffs {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (k : ℕ) : Fin (k + 1) → ℝ :=
  fun i ↦ (annihilatingPoly A k).coeff i

theorem annihilatingCoeffs_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (k : ℕ) (i : Fin (k + 1)) :
    annihilatingCoeffs A k i = (annihilatingPoly A k).coeff i := by rfl

theorem annihilatingPoly_monic {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {k : ℕ} : (annihilatingPoly A k).Monic := by
  by_cases hk : k = Fintype.card n
  · simpa [annihilatingPoly, hk] using A.charpoly_monic
  · simpa [annihilatingPoly, hk] using
      (Polynomial.monic_X_pow _).mul (minpoly.monic (Matrix.isIntegral A))

theorem annihilatingPoly_natDegree {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {k : ℕ} (hdeg : (minpoly ℝ A).natDegree ≤ k) :
    (annihilatingPoly A k).natDegree = k := by
  by_cases hk : k = Fintype.card n
  · simp [annihilatingPoly, hk, A.charpoly_natDegree_eq_dim]
  · simp only [annihilatingPoly, hk, ↓reduceIte]
    rw [Polynomial.natDegree_mul (Polynomial.monic_X_pow _).ne_zero
      (minpoly.monic (Matrix.isIntegral A)).ne_zero, Polynomial.natDegree_X_pow]
    omega

theorem annihilatingPoly_isRoot_map_complex {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {k : ℕ} {z : ℂ}
    (hz : ((annihilatingPoly A k).map (algebraMap ℝ ℂ)).IsRoot z) :
    z = 0 ∨ (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot z := by
  by_cases hk : k = Fintype.card n
  · right; simpa [annihilatingPoly, hk] using hz
  · have hmul : ((Polynomial.X ^ (k - (minpoly ℝ A).natDegree) * minpoly ℝ A).map
        (algebraMap ℝ ℂ)).IsRoot z := by simpa [annihilatingPoly, hk] using hz
    simp only [Polynomial.IsRoot, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, mul_eq_zero] at hmul
    rcases hmul with hpow | hmin
    · left
      by_contra hz0
      exact absurd hpow (pow_ne_zero _ hz0)
    · right
      obtain ⟨q, hq⟩ := Matrix.minpoly_dvd_charpoly A
      rw [hq, Polynomial.IsRoot, Polynomial.map_mul, Polynomial.eval_mul, hmin, zero_mul]

theorem annihilatingCoeffs_last {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {k : ℕ} (hdeg : (minpoly ℝ A).natDegree ≤ k) :
    annihilatingCoeffs A k ⟨k, Nat.lt_succ_self k⟩ = 1 := by
  change (annihilatingPoly A k).coeff k = 1
  calc (annihilatingPoly A k).coeff k
      = (annihilatingPoly A k).coeff (annihilatingPoly A k).natDegree := by
        rw [annihilatingPoly_natDegree hdeg]
    _ = 1 := annihilatingPoly_monic.leadingCoeff

theorem annihilatingCoeffs_aeval {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {k : ℕ} (hdeg : (minpoly ℝ A).natDegree ≤ k) :
    (∑ i : Fin (k + 1), annihilatingCoeffs A k i • A ^ (i : ℕ)) = 0 := by
  have hpoly : Polynomial.aeval A (annihilatingPoly A k) = 0 := by
    by_cases hk : k = Fintype.card n
    · simp [annihilatingPoly, hk, Matrix.aeval_self_charpoly]
    · simp [annihilatingPoly, hk, map_mul, minpoly.aeval]
  have hsum : Polynomial.aeval A (annihilatingPoly A k) =
      ∑ i : Fin (k + 1), annihilatingCoeffs A k i • A ^ (i : ℕ) := by
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (annihilatingPoly_natDegree hdeg).le),
      ← Fin.sum_univ_eq_sum_range]
    rfl
  exact hsum.symm.trans hpoly

/-- Canonical system-Hankel block matrix `M_{A, B}^{(k)}` (`UED.tex:331`). -/
def MAB {n m : Type*} [Fintype n] [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (k : ℕ) :
    Matrix (n ⊕ m) (Fin (k + 1) × m) ℝ :=
  Matrix.of fun r c ↦ match r with
    | Sum.inl i => if 0 < (c.1 : ℕ) then (A ^ ((c.1 : ℕ) - 1) * B) i c.2 else 0
    | Sum.inr a => if (c.1 : ℕ) = 0 then (1 : Matrix m m ℝ) a c.2 else 0

theorem MAB_def {n m : Type*} [Fintype n] [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (k : ℕ) :
    MAB A B k = Matrix.of fun r c ↦ match r with
      | Sum.inl i => if 0 < (c.1 : ℕ) then (A ^ ((c.1 : ℕ) - 1) * B) i c.2 else 0
      | Sum.inr a => if (c.1 : ℕ) = 0 then (1 : Matrix m m ℝ) a c.2 else 0 := by rfl

@[simp] theorem MAB_inl {n m : Type*} [Fintype n] [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (k : ℕ) (i : n) (j : Fin (k + 1)) (a : m) :
    MAB A B k (Sum.inl i) (j, a) =
      if 0 < (j : ℕ) then (A ^ ((j : ℕ) - 1) * B) i a else 0 := by rfl

@[simp] theorem MAB_inr {n m : Type*} [Fintype n] [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (k : ℕ) (b : m) (j : Fin (k + 1)) (a : m) :
    MAB A B k (Sum.inr b) (j, a) =
      if (j : ℕ) = 0 then (1 : Matrix m m ℝ) b a else 0 := by rfl

/-- Canonical state-noise operator `M_A^{(k)} = M_{A, I_n}^{(k)}` (`UED_noisy.tex:54`). -/
def MA {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (k : ℕ) :
    Matrix (n ⊕ n) (Fin (k + 1) × n) ℝ :=
  MAB A (1 : Matrix n n ℝ) k

theorem MA_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (k : ℕ) :
    MA A k = MAB A (1 : Matrix n n ℝ) k := by rfl

@[simp] theorem MA_inl {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (k : ℕ) (i : n) (j : Fin (k + 1)) (c : n) :
    MA A k (Sum.inl i) (j, c) =
      if 0 < (j : ℕ) then (A ^ ((j : ℕ) - 1)) i c else 0 := by
  simp [MA_def]

@[simp] theorem MA_inr {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (k : ℕ) (b : n) (j : Fin (k + 1)) (c : n) :
    MA A k (Sum.inr b) (j, c) =
      if (j : ℕ) = 0 then (1 : Matrix n n ℝ) b c else 0 := by
  simp [MA_def]

/-- Upper anti-triangular Kronecker Toeplitz matrix built from coefficients `d : Fin (k + 1) → ℝ`
and `I_m`. -/
def DAOf (m : Type*) [DecidableEq m] {k : ℕ} (d : Fin (k + 1) → ℝ) :
    Matrix (Fin (k + 1) × m) (Fin (k + 1) × m) ℝ :=
  (Matrix.of fun i j : Fin (k + 1) ↦
    if h : (i : ℕ) + (j : ℕ) ≤ k then d ⟨(i : ℕ) + (j : ℕ), Nat.lt_succ_of_le h⟩ else 0) ⊗ₖ
    (1 : Matrix m m ℝ)

@[simp] theorem DAOf_apply {m : Type*} [DecidableEq m] {k : ℕ} (d : Fin (k + 1) → ℝ)
    (i j : Fin (k + 1)) (a b : m) :
    DAOf m d (i, a) (j, b) =
      (if h : (i : ℕ) + (j : ℕ) ≤ k then d ⟨(i : ℕ) + (j : ℕ), Nat.lt_succ_of_le h⟩ else 0) *
        (1 : Matrix m m ℝ) a b := by
  rfl

/-- Canonical annihilating Toeplitz operator `D_A^{(k)}` (`UED.tex:340`). -/
noncomputable def DA {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (m : Type*) [DecidableEq m] (k : ℕ) :
    Matrix (Fin (k + 1) × m) (Fin (k + 1) × m) ℝ :=
  DAOf m (annihilatingCoeffs A k)

theorem DA_def {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (m : Type*) [DecidableEq m] (k : ℕ) :
    DA A m k = DAOf m (annihilatingCoeffs A k) := by rfl

/-- Canonical state-noise annihilating operator `D̃_A^{(k)} = D_A^{(k)} ⊗ I_n`
(`appendix.tex:82`). -/
noncomputable def tildeDA {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (k : ℕ) :
    Matrix (Fin (k + 1) × n) (Fin (k + 1) × n) ℝ :=
  DA A n k

theorem tildeDA_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (k : ℕ) :
    tildeDA A k = DA A n k := by rfl

/-- Shift-selection matrix `Q_i ∈ ℝ^{T × (T - k)}` (`appendix.tex:89`), typed over
`Fin (T + 1 - (k + 1))` to align definitionally with `hankelH _ (k + 1)`. -/
def shiftSelectorQ (T k : ℕ) (i : Fin (k + 1)) :
    Matrix (Fin T) (Fin (T + 1 - (k + 1))) ℝ :=
  Matrix.of fun r c ↦ if (r : ℕ) = (i : ℕ) + (c : ℕ) then 1 else 0

@[simp] theorem shiftSelectorQ_apply (T k : ℕ) (i : Fin (k + 1)) (r : Fin T)
    (c : Fin (T + 1 - (k + 1))) :
    shiftSelectorQ T k i r c = if (r : ℕ) = (i : ℕ) + (c : ℕ) then 1 else 0 := by rfl

end AnnihilatingAndOperators

section PriorKnowledgeInvariants

/-- Smallest stacked-data singular value `σ_D = σ_{n+m}([H_1(x_{[0,T-1]}); H_1(u_{[0,T-1]})])`
(`UED_noisy.tex:32-37`). -/
noncomputable def sigmaD {n m : Type*} [Fintype n] [Fintype m] {T : ℕ}
    (u : Fin T → m → ℝ) (x : Fin (T + 1) → n → ℝ) : ℝ :=
  (dataMatrix u x).singularValue (Fintype.card n + Fintype.card m - 1)

theorem sigmaD_def {n m : Type*} [Fintype n] [Fintype m] {T : ℕ}
    (u : Fin T → m → ℝ) (x : Fin (T + 1) → n → ℝ) :
    sigmaD u x = (dataMatrix u x).singularValue (Fintype.card n + Fintype.card m - 1) := by rfl

@[simp] theorem sigmaD_nonneg {n m : Type*} [Fintype n] [Fintype m] {T : ℕ}
    (u : Fin T → m → ℝ) (x : Fin (T + 1) → n → ℝ) : 0 ≤ sigmaD u x :=
  Matrix.singularValue_nonneg _ _

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Minimum controllability singular value `γ_pk = inf_{(A,B) ∈ Σ_pk} σ_n([B, AB, …, A^{n-1}B])`
(`UED_noisy.tex:92-95`). -/
noncomputable def gammaPk (S : Set (Matrix n n ℝ × Matrix n m ℝ)) : ℝ :=
  sInf ((fun p : Matrix n n ℝ × Matrix n m ℝ ↦
    (Matrix.controllabilityMatrix p.1 p.2).singularValue (Fintype.card n - 1)) '' S)

theorem gammaPk_def (S : Set (Matrix n n ℝ × Matrix n m ℝ)) :
    gammaPk S = sInf ((fun p : Matrix n n ℝ × Matrix n m ℝ ↦
      (Matrix.controllabilityMatrix p.1 p.2).singularValue (Fintype.card n - 1)) '' S) := by
  rfl

theorem gammaPk_nonneg (S : Set (Matrix n n ℝ × Matrix n m ℝ)) : 0 ≤ gammaPk S := by
  rw [gammaPk_def]
  exact Real.sInf_nonneg (by rintro _ ⟨p, _, rfl⟩; exact Matrix.singularValue_nonneg _ _)

theorem gammaPk_le_of_mem {S : Set (Matrix n n ℝ × Matrix n m ℝ)}
    {p : Matrix n n ℝ × Matrix n m ℝ} (hp : p ∈ S) :
    gammaPk S ≤ (Matrix.controllabilityMatrix p.1 p.2).singularValue (Fintype.card n - 1) := by
  rw [gammaPk_def]
  exact csInf_le ⟨0, by rintro _ ⟨q, _, rfl⟩; exact Matrix.singularValue_nonneg _ _⟩
    (Set.mem_image_of_mem _ hp)

/-- Extended separation distance `δ_pk` in `ℝ≥0∞` between distinct systems in `S`
(`UED_noisy.tex:185`), equal to `⊤` when `S` is a subsingleton. -/
noncomputable def deltaPk (S : Set (Matrix n n ℝ × Matrix n m ℝ)) : ℝ≥0∞ :=
  ⨅ p ∈ S, ⨅ q ∈ S, ⨅ (_ : p ≠ q), ENNReal.ofReal (pairSpectralNorm (p - q))

theorem deltaPk_def (S : Set (Matrix n n ℝ × Matrix n m ℝ)) :
    deltaPk S =
      ⨅ p ∈ S, ⨅ q ∈ S, ⨅ (_ : p ≠ q), ENNReal.ofReal (pairSpectralNorm (p - q)) := by rfl

/-- Uniform discreteness `δ_pk > 0` of a prior-knowledge set `S` (`UED_noisy.tex:189`). -/
def IsUniformlyDiscrete (S : Set (Matrix n n ℝ × Matrix n m ℝ)) : Prop :=
  0 < deltaPk S

theorem isUniformlyDiscrete_iff {S : Set (Matrix n n ℝ × Matrix n m ℝ)} :
    IsUniformlyDiscrete S ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ S, ∀ q ∈ S, p ≠ q → δ ≤ pairSpectralNorm (p - q) := by
  rw [IsUniformlyDiscrete]
  constructor
  · intro hpos
    by_cases htop : deltaPk S = ⊤
    · refine ⟨1, one_pos, fun p hp q hq hpq ↦ ?_⟩
      have hle : deltaPk S ≤ ENNReal.ofReal (pairSpectralNorm (p - q)) := by
        rw [deltaPk_def]
        exact iInf₂_le_of_le p hp (iInf₂_le_of_le q hq (iInf_le _ hpq))
      rw [htop, top_le_iff] at hle
      exact absurd hle ENNReal.ofReal_ne_top
    · refine ⟨(deltaPk S).toReal, ENNReal.toReal_pos hpos.ne' htop, fun p hp q hq hpq ↦ ?_⟩
      have hle : ENNReal.ofReal (deltaPk S).toReal ≤ ENNReal.ofReal (pairSpectralNorm (p - q)) := by
        rw [ENNReal.ofReal_toReal htop, deltaPk_def]
        exact iInf₂_le_of_le p hp (iInf₂_le_of_le q hq (iInf_le _ hpq))
      exact (ENNReal.ofReal_le_ofReal_iff (pairSpectralNorm_nonneg _)).mp hle
  · rintro ⟨δ, hδ, hall⟩
    refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hδ) ?_
    rw [deltaPk_def]
    exact le_iInf₂ fun p hp ↦ le_iInf₂ fun q hq ↦ le_iInf fun hpq ↦
      ENNReal.ofReal_le_ofReal (hall p hp q hq hpq)

end PriorKnowledgeInvariants

end MatrixOperators

end Papers.arxiv_2607_00844
