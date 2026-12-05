module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Meiling Wang and Yong Xia, "The Projected Hessian Quantification Theorem: An Exact Duality for
Constrained Eigenvalues", arXiv:2609.18538, https://arxiv.org/abs/2609.18538. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Matrix.MinEigenvalueViscosity
public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import PaperLib.Optimization.Conic.SymmetricSDP

/-!
# Core Definitions for the Projected Hessian Quantification Theorem

Canonical definitions, spectral notation, SDP formulation, asymptotic coupling constants, and
Penalty--Split--Merge operators for Meiling Wang and Yong Xia's *The Projected Hessian
Quantification Theorem: An Exact Duality for Constrained Eigenvalues* (`arXiv:2609.18538`).

## Main declarations

- **Linear-algebraic and spectral carriers**: `Papers.arxiv_2609_18538.euclidNorm`,
  `Papers.arxiv_2609_18538.maxEigenvalue`, `Papers.arxiv_2609_18538.IsOrthoBasis`,
  `Papers.arxiv_2609_18538.eigenspace`, `Papers.arxiv_2609_18538.IsSimpleEigenvalue`,
  `Papers.arxiv_2609_18538.minEigenspace`, `Papers.arxiv_2609_18538.maxEigenspace` (using
  `Matrix.IsOrthonormalCols` and `Matrix.HasFullRowRank`).
- **Penalty paths and block operators**: `Papers.arxiv_2609_18538.penaltyPath`,
  `Papers.arxiv_2609_18538.maxPenaltyPath`, `Papers.arxiv_2609_18538.blockSigma`,
  `Papers.arxiv_2609_18538.blockBasis`, `Papers.arxiv_2609_18538.schurAugPlus`,
  `Papers.arxiv_2609_18538.schurAugMinus`.
- **SDP formulation and asymptotic objects**: `Papers.arxiv_2609_18538.primalSDP`,
  `Papers.arxiv_2609_18538.sdpLagrangian`, `Papers.arxiv_2609_18538.dualSlackMatrix`,
  `Papers.arxiv_2609_18538.couplingCoeff`, `Papers.arxiv_2609_18538.couplingConstant`.
- **Penalty--Split--Merge framework**: `Papers.arxiv_2609_18538.deflationSubspace`,
  `Papers.arxiv_2609_18538.stackedDeflation`, `Papers.arxiv_2609_18538.deflatedPenaltyMatrix`,
  `Papers.arxiv_2609_18538.phiPath`, `Papers.arxiv_2609_18538.constraintViolation`,
  `Papers.arxiv_2609_18538.nuBound`, `Papers.arxiv_2609_18538.shiftParam`,
  `Papers.arxiv_2609_18538.scaleParam`, `Papers.arxiv_2609_18538.scaledOperator`,
  `Papers.arxiv_2609_18538.innerResidual`, `Papers.arxiv_2609_18538.hfResidual`,
  `Papers.arxiv_2609_18538.hfCorrected`, `Papers.arxiv_2609_18538.hfRelCoeffChange`,
  `Papers.arxiv_2609_18538.hfRelMonoGap`, `Papers.arxiv_2609_18538.IsHFReliable`,
  `Papers.arxiv_2609_18538.hfPenaltyTarget`, `Papers.arxiv_2609_18538.kktPenaltyTarget`,
  `Papers.arxiv_2609_18538.nextPenalty`, `Papers.arxiv_2609_18538.deflatedProjector`,
  `Papers.arxiv_2609_18538.feasResidual`, `Papers.arxiv_2609_18538.kktResidual`,
  `Papers.arxiv_2609_18538.outerResidual`, `Papers.arxiv_2609_18538.PSMParams`,
  `Papers.arxiv_2609_18538.PSMState`, `Papers.arxiv_2609_18538.PSMOutcome`,
  `Papers.arxiv_2609_18538.psmStep`, `Papers.arxiv_2609_18538.psmRun`.

## Source correspondence

- `main5.tex`, Sections 1--4 (`sec:introduction`,
  `sec:main_result`, `sec:attainability_convergence`, `sec:penalty_sm`).

## Formalization Notes

None.
-/

@[expose] public section

open Matrix Optimization
open scoped Matrix

namespace Papers.arxiv_2609_18538

/-! ### 1. Euclidean Norm and Extremal Eigenvalues -/

section NormsAndEigenvalues

/-- Euclidean 2-norm `‖WithLp.toLp 2 x‖` on `Fin d → ℝ`. -/
noncomputable def euclidNorm {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖

/-- Definitional formula for `Papers.arxiv_2609_18538.euclidNorm`. -/
lemma euclidNorm_def {d : ℕ} (x : Fin d → ℝ) :
    euclidNorm x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ := rfl

/-- `euclidNorm` is nonnegative. -/
lemma euclidNorm_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ euclidNorm x :=
  norm_nonneg _

/-- Squared Euclidean norm equals the self dot product `x ⬝ᵥ x`. -/
@[simp, grind =]
lemma euclidNorm_sq {d : ℕ} (x : Fin d → ℝ) : euclidNorm x ^ 2 = x ⬝ᵥ x := by
  rw [euclidNorm_def, EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Real.norm_eq_abs, sq]

/-- `euclidNorm` equals `Real.sqrt (x ⬝ᵥ x)`. -/
lemma euclidNorm_eq_sqrt_dotProduct {d : ℕ} (x : Fin d → ℝ) :
    euclidNorm x = Real.sqrt (x ⬝ᵥ x) := by
  rw [← euclidNorm_sq, Real.sqrt_sq (euclidNorm_nonneg x)]

/-- `euclidNorm 0 = 0`. -/
@[simp, grind =]
lemma euclidNorm_zero {d : ℕ} : euclidNorm (0 : Fin d → ℝ) = 0 := by
  simp [euclidNorm_def]

/-- `euclidNorm` vanishes iff `x = 0`. -/
@[simp, grind =]
lemma euclidNorm_eq_zero {d : ℕ} {x : Fin d → ℝ} : euclidNorm x = 0 ↔ x = 0 := by
  rw [euclidNorm_def, norm_eq_zero]
  exact ⟨fun h ↦ congrArg WithLp.ofLp h, fun h ↦ by simp [h]⟩

/-- Positive homogeneity / scaling of `euclidNorm`. -/
@[simp, grind =]
lemma euclidNorm_smul {d : ℕ} (c : ℝ) (x : Fin d → ℝ) :
    euclidNorm (c • x) = |c| * euclidNorm x := by
  rw [euclidNorm_def, euclidNorm_def, show (WithLp.toLp 2 (c • x) : EuclideanSpace ℝ (Fin d)) =
    c • (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) from rfl, norm_smul, Real.norm_eq_abs]

/-- `euclidNorm (-x) = euclidNorm x`. -/
@[simp, grind =]
lemma euclidNorm_neg {d : ℕ} (x : Fin d → ℝ) : euclidNorm (-x) = euclidNorm x := by
  rw [← neg_one_smul ℝ x, euclidNorm_smul, abs_neg, abs_one, one_mul]

/-- Characterization of unit vectors `euclidNorm x = 1` by `x ⬝ᵥ x = 1`. -/
lemma euclidNorm_eq_one_iff_dotProduct {d : ℕ} {x : Fin d → ℝ} :
    euclidNorm x = 1 ↔ x ⬝ᵥ x = 1 := by
  constructor
  · intro h
    rw [← euclidNorm_sq, h, one_pow]
  · intro h
    rw [euclidNorm_eq_sqrt_dotProduct, h, Real.sqrt_one]

/-- Largest Rayleigh quotient (and, for symmetric matrices in positive dimension, largest
eigenvalue) of a real `d × d` matrix, defined as `-Matrix.minEigenvalue (-M)`. -/
noncomputable def maxEigenvalue {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  -Matrix.minEigenvalue (-M)

/-- Definitional formula for `Papers.arxiv_2609_18538.maxEigenvalue`. -/
lemma maxEigenvalue_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    maxEigenvalue M = -Matrix.minEigenvalue (-M) := rfl

/-- `Matrix.minEigenvalue (-M) = -maxEigenvalue M`. -/
@[simp, grind =]
lemma minEigenvalue_neg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.minEigenvalue (-M) = -maxEigenvalue M := by
  rw [maxEigenvalue_def, neg_neg]

/-- `maxEigenvalue (-M) = -Matrix.minEigenvalue M`. -/
@[simp, grind =]
lemma maxEigenvalue_neg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    maxEigenvalue (-M) = -Matrix.minEigenvalue M := by
  rw [maxEigenvalue_def, neg_neg]

private lemma minEigenvalue_fin_zero (M : Matrix (Fin 0) (Fin 0) ℝ) :
    Matrix.minEigenvalue M = 0 := by
  rw [Matrix.minEigenvalue_def]
  have hempty : (Set.range fun v : {v : Fin 0 → ℝ // v ⬝ᵥ v = 1} ↦ v.1 ⬝ᵥ (M *ᵥ v.1)) = ∅ := by
    ext r
    simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
    rintro ⟨v, hv⟩
    have h0 : v ⬝ᵥ v = 0 := by simp
    linarith
  rw [hempty, Real.sInf_empty]

/-- `maxEigenvalue 0 = 0`. -/
@[simp, grind =]
lemma maxEigenvalue_zero {d : ℕ} : maxEigenvalue (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  by_cases hd : d = 0
  · subst hd
    rw [maxEigenvalue_def, neg_zero, minEigenvalue_fin_zero, neg_zero]
  · have : NeZero d := ⟨hd⟩
    rw [maxEigenvalue_def, neg_zero, Matrix.minEigenvalue_zero, neg_zero]

/-- `maxEigenvalue 1 = 1` in positive dimension (`NeZero d`). -/
@[simp, grind =]
lemma maxEigenvalue_one {d : ℕ} [NeZero d] :
    maxEigenvalue (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  have h : -(1 : Matrix (Fin d) (Fin d) ℝ) = 0 + (-1 : ℝ) • 1 := by simp
  rw [maxEigenvalue_def, h, Matrix.minEigenvalue_add_smul_one, Matrix.minEigenvalue_zero]
  ring

/-- Shifting by `c • 1` shifts `maxEigenvalue` by `c` in positive dimension (`NeZero d`). -/
lemma maxEigenvalue_add_smul_one {d : ℕ} [NeZero d] (M : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) :
    maxEigenvalue (M + c • (1 : Matrix (Fin d) (Fin d) ℝ)) = maxEigenvalue M + c := by
  have h : -(M + c • (1 : Matrix (Fin d) (Fin d) ℝ)) = -M + (-c) • 1 := by
    ext i j; simp; ring
  rw [maxEigenvalue_def, h, Matrix.minEigenvalue_add_smul_one, maxEigenvalue_def]
  ring

/-- Scaling by `c ≥ 0` scales `maxEigenvalue` by `c`. -/
lemma maxEigenvalue_smul_of_nonneg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) {c : ℝ} (hc : 0 ≤ c) :
    maxEigenvalue (c • M) = c * maxEigenvalue M := by
  by_cases hd : d = 0
  · subst hd
    rw [maxEigenvalue_def, maxEigenvalue_def, minEigenvalue_fin_zero, minEigenvalue_fin_zero]
    ring
  · have : NeZero d := ⟨hd⟩
    rw [maxEigenvalue_def, ← smul_neg, Matrix.minEigenvalue_smul_of_nonneg (-M) hc,
      maxEigenvalue_def]
    ring

/-- Upper quadratic-form bound `v ⬝ᵥ (M *ᵥ v) ≤ maxEigenvalue M * (v ⬝ᵥ v)`. -/
lemma dotProduct_le_maxEigenvalue_mul {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    v ⬝ᵥ (M *ᵥ v) ≤ maxEigenvalue M * (v ⬝ᵥ v) := by
  have h := Matrix.minEigenvalue_mul_dotProduct_le (-M) v
  rw [neg_mulVec, dotProduct_neg, minEigenvalue_neg] at h
  linarith

/-- For any unit vector `v` (`v ⬝ᵥ v = 1`), `v ⬝ᵥ (M *ᵥ v) ≤ maxEigenvalue M`. -/
lemma dotProduct_le_maxEigenvalue {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) {v : Fin d → ℝ}
    (hv : v ⬝ᵥ v = 1) : v ⬝ᵥ (M *ᵥ v) ≤ maxEigenvalue M := by
  simpa [hv] using dotProduct_le_maxEigenvalue_mul M v

/-- Compactness attainment of `maxEigenvalue M` in positive dimension. -/
lemma exists_unit_dotProduct_eq_maxEigenvalue {d : ℕ} [NeZero d] (M : Matrix (Fin d) (Fin d) ℝ) :
    ∃ v : Fin d → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ (M *ᵥ v) = maxEigenvalue M := by
  obtain ⟨v, hv, hveq⟩ := Matrix.exists_unit_dotProduct_eq_minEigenvalue (-M)
  refine ⟨v, hv, ?_⟩
  rw [neg_mulVec, dotProduct_neg, minEigenvalue_neg] at hveq
  linarith

/-- Identification of `maxEigenvalue` with `IsHermitian.maxEigenvalue` for real symmetric
matrices in positive dimension. -/
lemma maxEigenvalue_eq_isHermitian_maxEigenvalue {d : ℕ} [NeZero d]
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) :
    maxEigenvalue M = hM.maxEigenvalue := by
  rw [maxEigenvalue_def, Matrix.minEigenvalue_eq_isHermitian_minEigenvalue hM.neg,
    hM.minEigenvalue_neg, neg_neg]

/-- `maxEigenvalue` equals the supremum of Rayleigh quotients over unit vectors. -/
lemma maxEigenvalue_eq_sSup {d : ℕ} [NeZero d] (M : Matrix (Fin d) (Fin d) ℝ) :
    maxEigenvalue M =
      sSup (Set.range fun v : {v : Fin d → ℝ // v ⬝ᵥ v = 1} ↦ v.1 ⬝ᵥ (M *ᵥ v.1)) := by
  obtain ⟨v₀, hv₀, hmax⟩ := exists_unit_dotProduct_eq_maxEigenvalue M
  refine le_antisymm ?_ ?_
  · rw [← hmax]
    exact le_csSup ⟨maxEigenvalue M, by rintro _ ⟨w, rfl⟩; exact dotProduct_le_maxEigenvalue M w.2⟩
      ⟨⟨v₀, hv₀⟩, rfl⟩
  · exact csSup_le ⟨v₀ ⬝ᵥ (M *ᵥ v₀), ⟨v₀, hv₀⟩, rfl⟩
      fun _ ⟨w, hw⟩ ↦ hw ▸ dotProduct_le_maxEigenvalue M w.2

end NormsAndEigenvalues

/-! ### 2. Orthonormal Bases and Eigenspace Predicates -/

section Predicates

/-- A matrix `V : Matrix (Fin p) (Fin q) ℝ` has orthonormal columns spanning the subspace
`S ≤ (Fin p → ℝ)`. -/
def IsOrthoBasis {p q : ℕ} (V : Matrix (Fin p) (Fin q) ℝ) (S : Submodule ℝ (Fin p → ℝ)) : Prop :=
  V.IsOrthonormalCols ∧ LinearMap.range V.mulVecLin = S

/-- Definitional formula for `Papers.arxiv_2609_18538.IsOrthoBasis`. -/
lemma isOrthoBasis_def {p q : ℕ} (V : Matrix (Fin p) (Fin q) ℝ) (S : Submodule ℝ (Fin p → ℝ)) :
    IsOrthoBasis V S = (V.IsOrthonormalCols ∧ LinearMap.range V.mulVecLin = S) := rfl

@[simp, grind =]
lemma isOrthoBasis_iff {p q : ℕ} {V : Matrix (Fin p) (Fin q) ℝ}
    {S : Submodule ℝ (Fin p → ℝ)} :
    IsOrthoBasis V S ↔ V.IsOrthonormalCols ∧ LinearMap.range V.mulVecLin = S := .rfl

/-- `IsOrthoBasis` implies `Matrix.IsOrthonormalCols`. -/
lemma IsOrthoBasis.isOrthonormalCols {p q : ℕ} {V : Matrix (Fin p) (Fin q) ℝ}
    {S : Submodule ℝ (Fin p → ℝ)} (hV : IsOrthoBasis V S) : V.IsOrthonormalCols := hV.1

/-- `IsOrthoBasis` implies `Vᵀ * V = 1`. -/
lemma IsOrthoBasis.transpose_mul_self {p q : ℕ} {V : Matrix (Fin p) (Fin q) ℝ}
    {S : Submodule ℝ (Fin p → ℝ)} (hV : IsOrthoBasis V S) : Vᵀ * V = 1 :=
  Matrix.isOrthonormalCols_iff.mp hV.1

/-- Eigenspace `ker (M - μ • 1)` of a square real matrix `M` at eigenvalue `μ`. -/
def eigenspace {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (μ : ℝ) : Submodule ℝ (Fin d → ℝ) :=
  LinearMap.ker (M - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVecLin

/-- Definitional formula for `Papers.arxiv_2609_18538.eigenspace`. -/
lemma eigenspace_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (μ : ℝ) :
    eigenspace M μ = LinearMap.ker (M - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVecLin := rfl

@[simp, grind =]
lemma mem_eigenspace_iff {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {μ : ℝ} {x : Fin d → ℝ} :
    x ∈ eigenspace M μ ↔ M *ᵥ x = μ • x := by
  rw [eigenspace_def, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec,
    sub_eq_zero]

/-- `μ` is a simple eigenvalue of `M` when its eigenspace has dimension `1`. -/
def IsSimpleEigenvalue {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (μ : ℝ) : Prop :=
  Module.finrank ℝ (eigenspace M μ) = 1

/-- Definitional formula for `Papers.arxiv_2609_18538.IsSimpleEigenvalue`. -/
lemma isSimpleEigenvalue_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (μ : ℝ) :
    IsSimpleEigenvalue M μ = (Module.finrank ℝ (eigenspace M μ) = 1) := rfl

@[simp, grind =]
lemma isSimpleEigenvalue_iff {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {μ : ℝ} :
    IsSimpleEigenvalue M μ ↔ Module.finrank ℝ (eigenspace M μ) = 1 := .rfl

/-- Smallest eigenspace `ℰ_* = ker (M - minEigenvalue M • 1)`. -/
noncomputable def minEigenspace {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : Submodule ℝ (Fin d → ℝ) :=
  eigenspace M (Matrix.minEigenvalue M)

/-- Definitional formula for `Papers.arxiv_2609_18538.minEigenspace`. -/
lemma minEigenspace_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    minEigenspace M = eigenspace M (Matrix.minEigenvalue M) := rfl

@[simp, grind =]
lemma mem_minEigenspace_iff {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {x : Fin d → ℝ} :
    x ∈ minEigenspace M ↔ M *ᵥ x = Matrix.minEigenvalue M • x := by
  rw [minEigenspace_def, mem_eigenspace_iff]

/-- Largest eigenspace `ker (M - maxEigenvalue M • 1)`. -/
noncomputable def maxEigenspace {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : Submodule ℝ (Fin d → ℝ) :=
  eigenspace M (maxEigenvalue M)

/-- Definitional formula for `Papers.arxiv_2609_18538.maxEigenspace`. -/
lemma maxEigenspace_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    maxEigenspace M = eigenspace M (maxEigenvalue M) := rfl

@[simp, grind =]
lemma mem_maxEigenspace_iff {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {x : Fin d → ℝ} :
    x ∈ maxEigenspace M ↔ M *ᵥ x = maxEigenvalue M • x := by
  rw [maxEigenspace_def, mem_eigenspace_iff]

end Predicates

/-! ### 3. Penalty Paths, Block Operators, SDP, and Asymptotic Constants -/

section SectionTwoAndThreeObjects

variable {m n : ℕ}

/-- Minimum-eigenvalue penalty path `f(ρ) = λ_min(H + ρ Aᵀ A)`. -/
noncomputable def penaltyPath (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ : ℝ) : ℝ :=
  Matrix.minEigenvalue (H + ρ • (Aᵀ * A))

/-- Definitional formula for `Papers.arxiv_2609_18538.penaltyPath`. -/
lemma penaltyPath_def (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (ρ : ℝ) :
    penaltyPath H A ρ = Matrix.minEigenvalue (H + ρ • (Aᵀ * A)) := rfl

/-- Maximum-eigenvalue penalty path `ρ ↦ λ_max(H - ρ Aᵀ A)`. -/
noncomputable def maxPenaltyPath (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ : ℝ) : ℝ :=
  maxEigenvalue (H - ρ • (Aᵀ * A))

/-- Definitional formula for `Papers.arxiv_2609_18538.maxPenaltyPath`. -/
lemma maxPenaltyPath_def (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ : ℝ) : maxPenaltyPath H A ρ = maxEigenvalue (H - ρ • (Aᵀ * A)) := rfl

/-- Negation duality `maxPenaltyPath H A ρ = -penaltyPath (-H) A ρ`. -/
lemma maxPenaltyPath_eq_neg_penaltyPath (H : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : ℝ) :
    maxPenaltyPath H A ρ = -penaltyPath (-H) A ρ := by
  rw [maxPenaltyPath_def, penaltyPath_def, maxEigenvalue_def,
    show -(H - ρ • (Aᵀ * A)) = -H + ρ • (Aᵀ * A) from by ext i j; simp; ring]

/-- Compressed invertible block `Σ = A * U`. -/
def blockSigma (A : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  A * U

/-- Definitional formula for `Papers.arxiv_2609_18538.blockSigma`. -/
lemma blockSigma_def (A : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin n) (Fin m) ℝ) :
    blockSigma A U = A * U := rfl

/-- Column-partitioned orthogonal frame `[U, Z]` indexed on `Fin n × (Fin m ⊕ Fin (n - m))`. -/
def blockBasis (U : Matrix (Fin n) (Fin m) ℝ) (Z : Matrix (Fin n) (Fin (n - m)) ℝ) :
    Matrix (Fin n) (Fin m ⊕ Fin (n - m)) ℝ :=
  Matrix.fromCols U Z

/-- Definitional formula for `Papers.arxiv_2609_18538.blockBasis`. -/
lemma blockBasis_def (U : Matrix (Fin n) (Fin m) ℝ) (Z : Matrix (Fin n) (Fin (n - m)) ℝ) :
    blockBasis U Z = Matrix.fromCols U Z := rfl

/-- Augmented saddle matrix `ℳ₊(ρ) = [[H, Aᵀ], [A, -(1/ρ) Iₘ]]` (`cor:schur_representation`). -/
noncomputable def schurAugPlus (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ : ℝ) : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks H Aᵀ A (-(1 / ρ) • (1 : Matrix (Fin m) (Fin m) ℝ))

/-- Definitional formula for `Papers.arxiv_2609_18538.schurAugPlus`. -/
lemma schurAugPlus_def (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (ρ : ℝ) :
    schurAugPlus H A ρ =
      Matrix.fromBlocks H Aᵀ A (-(1 / ρ) • (1 : Matrix (Fin m) (Fin m) ℝ)) := rfl

/-- Augmented saddle matrix `ℳ₋(ρ) = [[H, -Aᵀ], [-A, (1/ρ) Iₘ]]` (`cor:schur_representation`). -/
noncomputable def schurAugMinus (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ : ℝ) : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks H (-Aᵀ) (-A) ((1 / ρ) • (1 : Matrix (Fin m) (Fin m) ℝ))

/-- Definitional formula for `Papers.arxiv_2609_18538.schurAugMinus`. -/
lemma schurAugMinus_def (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (ρ : ℝ) :
    schurAugMinus H A ρ =
      Matrix.fromBlocks H (-Aᵀ) (-A) ((1 / ρ) • (1 : Matrix (Fin m) (Fin m) ℝ)) := rfl

/-- Canonical semidefinite relaxation of the constrained Rayleigh minimum problem
`\min { tr(H X) | tr(Aᵀ A X) = 0, tr(I X) = 1, X ⪰ 0 }`, instantiated as a `SymmSDP`. -/
def primalSDP (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    SymmSDP (Fin 2) (Fin n) where
  cost := H
  constraint := ![Aᵀ * A, 1]
  rhs := ![0, 1]

/-- Cost matrix of `primalSDP H A` is `H`. -/
@[simp, grind =]
lemma primalSDP_cost (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    (primalSDP H A).cost = H := rfl

/-- Constraint `0` of `primalSDP H A` is `Aᵀ * A`. -/
@[simp, grind =]
lemma primalSDP_constraint_zero (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    (primalSDP H A).constraint 0 = Aᵀ * A := rfl

/-- Constraint `1` of `primalSDP H A` is `1`. -/
@[simp, grind =]
lemma primalSDP_constraint_one (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    (primalSDP H A).constraint 1 = 1 := rfl

/-- Right-hand side `0` of `primalSDP H A` is `0`. -/
@[simp, grind =]
lemma primalSDP_rhs_zero (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    (primalSDP H A).rhs 0 = 0 := rfl

/-- Right-hand side `1` of `primalSDP H A` is `1`. -/
@[simp, grind =]
lemma primalSDP_rhs_one (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    (primalSDP H A).rhs 1 = 1 := rfl

/-- Lagrangian `ℒ(X, ρ, μ) = ⟨H + ρ Aᵀ A - μ I, X⟩ + μ` (`eq:lagrangian`). -/
def sdpLagrangian (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) (ρ μ : ℝ) : ℝ :=
  Matrix.symmTraceInner (H + ρ • (Aᵀ * A) - μ • (1 : Matrix (Fin n) (Fin n) ℝ)) X + μ

/-- Definitional formula for `Papers.arxiv_2609_18538.sdpLagrangian`. -/
lemma sdpLagrangian_def (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) (ρ μ : ℝ) :
    sdpLagrangian H A X ρ μ =
      Matrix.symmTraceInner (H + ρ • (Aᵀ * A) - μ • (1 : Matrix (Fin n) (Fin n) ℝ)) X + μ := rfl

/-- Dual slack matrix `S(ρ) = H + ρ Aᵀ A - λ_* I` (`cor:dual_attainment`). -/
def dualSlackMatrix (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (lamStar ρ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  H + ρ • (Aᵀ * A) - lamStar • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Definitional formula for `Papers.arxiv_2609_18538.dualSlackMatrix`. -/
lemma dualSlackMatrix_def (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (lamStar ρ : ℝ) :
    dualSlackMatrix H A lamStar ρ =
      H + ρ • (Aᵀ * A) - lamStar • (1 : Matrix (Fin n) (Fin n) ℝ) := rfl

/-- First-order coupling coefficient `c = λ_max(Wᵀ Zᵀ H Aᵀ (A Aᵀ)⁻² A H Z W)` from an orthonormal
basis `W` of `ℰ_*`. -/
noncomputable def couplingCoeff (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin (n - m)) ℝ) {r : ℕ} (W : Matrix (Fin (n - m)) (Fin r) ℝ) : ℝ :=
  maxEigenvalue
    (Wᵀ * Zᵀ * H * Aᵀ * (A * Aᵀ)⁻¹ * (A * Aᵀ)⁻¹ * A * H * Z * W)

/-- Definitional formula for `Papers.arxiv_2609_18538.couplingCoeff`. -/
lemma couplingCoeff_def (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin (n - m)) ℝ) {r : ℕ} (W : Matrix (Fin (n - m)) (Fin r) ℝ) :
    couplingCoeff H A Z W =
      maxEigenvalue (Wᵀ * Zᵀ * H * Aᵀ * (A * Aᵀ)⁻¹ * (A * Aᵀ)⁻¹ * A * H * Z * W) := rfl

/-- Basis-independent variational expression for the first-order coupling constant
`c = sup {‖(A Aᵀ)⁻¹ A H Z w‖² : w ∈ ℰ_*, ‖w‖ = 1}`. -/
noncomputable def couplingConstant (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin (n - m)) ℝ) : ℝ :=
  sSup ((fun w : Fin (n - m) → ℝ ↦
      euclidNorm ((A * Aᵀ)⁻¹ *ᵥ (A *ᵥ (H *ᵥ (Z *ᵥ w)))) ^ 2) ''
    {w : Fin (n - m) → ℝ | w ∈ minEigenspace (Zᵀ * H * Z) ∧ w ⬝ᵥ w = 1})

/-- Definitional formula for `Papers.arxiv_2609_18538.couplingConstant`. -/
lemma couplingConstant_def (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin (n - m)) ℝ) :
    couplingConstant H A Z =
      sSup ((fun w : Fin (n - m) → ℝ ↦
          euclidNorm ((A * Aᵀ)⁻¹ *ᵥ (A *ᵥ (H *ᵥ (Z *ᵥ w)))) ^ 2) ''
        {w : Fin (n - m) → ℝ | w ∈ minEigenspace (Zᵀ * H * Z) ∧ w ⬝ᵥ w = 1}) := rfl

end SectionTwoAndThreeObjects

/-! ### 4. Section 4 Deflated Penalty--Split--Merge Framework -/

section SectionFourObjects

variable {m n s : ℕ}

/-- Deflated feasible subspace `𝒮_X = ker A ∩ ker Xᵀ`. -/
def deflationSubspace (A : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin s) ℝ) :
    Submodule ℝ (Fin n → ℝ) :=
  LinearMap.ker A.mulVecLin ⊓ LinearMap.ker Xᵀ.mulVecLin

/-- Definitional formula for `Papers.arxiv_2609_18538.deflationSubspace`. -/
lemma deflationSubspace_def (A : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin s) ℝ) :
    deflationSubspace A X = LinearMap.ker A.mulVecLin ⊓ LinearMap.ker Xᵀ.mulVecLin := rfl

@[simp, grind =]
lemma mem_deflationSubspace_iff {A : Matrix (Fin m) (Fin n) ℝ} {X : Matrix (Fin n) (Fin s) ℝ}
    {u : Fin n → ℝ} : u ∈ deflationSubspace A X ↔ A *ᵥ u = 0 ∧ Xᵀ *ᵥ u = 0 := by
  rw [deflationSubspace_def, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker,
    mulVecLin_apply, mulVecLin_apply]

/-- Stacked constraint matrix `Â_X = [Aᵀ, X]ᵀ = fromRows A Xᵀ`. -/
def stackedDeflation (A : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin s) ℝ) :
    Matrix (Fin m ⊕ Fin s) (Fin n) ℝ :=
  Matrix.fromRows A Xᵀ

/-- Definitional formula for `Papers.arxiv_2609_18538.stackedDeflation`. -/
lemma stackedDeflation_def (A : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin s) ℝ) :
    stackedDeflation A X = Matrix.fromRows A Xᵀ := rfl

/-- Deflated penalized matrix `M_ρ^(X) = H - ρ (Aᵀ A + X Xᵀ)`. -/
def deflatedPenaltyMatrix (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin s) ℝ) (ρ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  H - ρ • (Aᵀ * A + X * Xᵀ)

/-- Definitional formula for `Papers.arxiv_2609_18538.deflatedPenaltyMatrix`. -/
lemma deflatedPenaltyMatrix_def (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin s) ℝ) (ρ : ℝ) :
    deflatedPenaltyMatrix H A X ρ = H - ρ • (Aᵀ * A + X * Xᵀ) := rfl

/-- Dominant deflated eigenvalue penalty path `φ_X(ρ) = λ_max(M_ρ^(X))`. -/
noncomputable def phiPath (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin s) ℝ) (ρ : ℝ) : ℝ :=
  maxEigenvalue (deflatedPenaltyMatrix H A X ρ)

/-- Definitional formula for `Papers.arxiv_2609_18538.phiPath`. -/
lemma phiPath_def (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin s) ℝ) (ρ : ℝ) :
    phiPath H A X ρ = maxEigenvalue (deflatedPenaltyMatrix H A X ρ) := rfl

/-- Squared constraint violation `𝒱_X(u) = ‖A u‖² + ‖Xᵀ u‖²`. -/
noncomputable def constraintViolation (A : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin s) ℝ)
    (u : Fin n → ℝ) : ℝ :=
  euclidNorm (A *ᵥ u) ^ 2 + euclidNorm (Xᵀ *ᵥ u) ^ 2

/-- Definitional formula for `Papers.arxiv_2609_18538.constraintViolation`. -/
lemma constraintViolation_def (A : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin s) ℝ)
    (u : Fin n → ℝ) :
    constraintViolation A X u = euclidNorm (A *ᵥ u) ^ 2 + euclidNorm (Xᵀ *ᵥ u) ^ 2 := rfl

/-- `constraintViolation` is nonnegative. -/
lemma constraintViolation_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin s) ℝ)
    (u : Fin n → ℝ) : 0 ≤ constraintViolation A X u :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Conservative norm bound `ν_X` equal to `ν̄_A` when `s = 0` and `ν̄_A + 1` when `s > 0`
(`eq:shift_scale`). -/
def nuBound (s : ℕ) (nuBarA : ℝ) : ℝ :=
  if s = 0 then nuBarA else nuBarA + 1

/-- Definitional formula for `Papers.arxiv_2609_18538.nuBound`. -/
lemma nuBound_def (s : ℕ) (nuBarA : ℝ) :
    nuBound s nuBarA = if s = 0 then nuBarA else nuBarA + 1 := rfl

/-- Shift parameter `η_ρ = max (ρ ν_X - λ_min_lb) 0` (`eq:shift_scale`). -/
def shiftParam (νX lamMinLB ρ : ℝ) : ℝ :=
  max (ρ * νX - lamMinLB) 0

/-- Definitional formula for `Papers.arxiv_2609_18538.shiftParam`. -/
lemma shiftParam_def (νX lamMinLB ρ : ℝ) :
    shiftParam νX lamMinLB ρ = max (ρ * νX - lamMinLB) 0 := rfl

/-- Scale parameter `σ_ρ = max 1 (λ_max_ub + η_ρ)` (`eq:shift_scale`). -/
def scaleParam (νX lamMinLB lamMaxUB ρ : ℝ) : ℝ :=
  max 1 (lamMaxUB + shiftParam νX lamMinLB ρ)

/-- Definitional formula for `Papers.arxiv_2609_18538.scaleParam`. -/
lemma scaleParam_def (νX lamMinLB lamMaxUB ρ : ℝ) :
    scaleParam νX lamMinLB lamMaxUB ρ = max 1 (lamMaxUB + shiftParam νX lamMinLB ρ) := rfl

/-- `1 ≤ scaleParam νX lamMinLB lamMaxUB ρ`. -/
lemma one_le_scaleParam (νX lamMinLB lamMaxUB ρ : ℝ) :
    1 ≤ scaleParam νX lamMinLB lamMaxUB ρ :=
  le_max_left 1 _

/-- Shifted and scaled PSD operator `𝒦_ρ^(X) = (M_ρ^(X) + η_ρ I) / σ_ρ` (`eq:shift_scale`). -/
noncomputable def scaledOperator (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin s) ℝ) (νX lamMinLB lamMaxUB ρ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (scaleParam νX lamMinLB lamMaxUB ρ)⁻¹ •
    (deflatedPenaltyMatrix H A X ρ + shiftParam νX lamMinLB ρ • (1 : Matrix (Fin n) (Fin n) ℝ))

/-- Definitional formula for `Papers.arxiv_2609_18538.scaledOperator`. -/
lemma scaledOperator_def (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin s) ℝ) (νX lamMinLB lamMaxUB ρ : ℝ) :
    scaledOperator H A X νX lamMinLB lamMaxUB ρ =
      (scaleParam νX lamMinLB lamMaxUB ρ)⁻¹ •
        (deflatedPenaltyMatrix H A X ρ +
          shiftParam νX lamMinLB ρ • (1 : Matrix (Fin n) (Fin n) ℝ)) := rfl

/-- Normalized eigen-residual `r_M = ‖M u - θ u‖ / max 1 |θ|` (`eq:inner_residual`). -/
noncomputable def innerResidual {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (u : Fin d → ℝ) (θ : ℝ) : ℝ :=
  euclidNorm (M *ᵥ u - θ • u) / max 1 |θ|

/-- Definitional formula for `Papers.arxiv_2609_18538.innerResidual`. -/
lemma innerResidual_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) (θ : ℝ) :
    innerResidual M u θ = euclidNorm (M *ᵥ u - θ • u) / max 1 |θ| := rfl

/-- Hellmann--Feynman leading-coefficient estimate `ĉ^HF = ρ² g`. -/
def hfResidual (ρ g : ℝ) : ℝ :=
  ρ ^ 2 * g

/-- Definitional formula for `Papers.arxiv_2609_18538.hfResidual`. -/
lemma hfResidual_def (ρ g : ℝ) : hfResidual ρ g = ρ ^ 2 * g := rfl

/-- Hellmann--Feynman first-order corrected eigenvalue estimate `θ^HF = θ^pen - ρ g`. -/
def hfCorrected (θPen ρ g : ℝ) : ℝ :=
  θPen - ρ * g

/-- Definitional formula for `Papers.arxiv_2609_18538.hfCorrected`. -/
lemma hfCorrected_def (θPen ρ g : ℝ) : hfCorrected θPen ρ g = θPen - ρ * g := rfl

/-- Relative HF constant change `r_{c,j} = |ĉ_j - ĉ_{j-1}| / max {c_min, ĉ_j, ĉ_{j-1}}`
(`eq:hf_reliability`). -/
noncomputable def hfRelCoeffChange (cMin cCurr cPrev : ℝ) : ℝ :=
  |cCurr - cPrev| / max cMin (max cCurr cPrev)

/-- Definitional formula for `Papers.arxiv_2609_18538.hfRelCoeffChange`. -/
lemma hfRelCoeffChange_def (cMin cCurr cPrev : ℝ) :
    hfRelCoeffChange cMin cCurr cPrev = |cCurr - cPrev| / max cMin (max cCurr cPrev) := rfl

/-- Relative monotonicity defect `r_{mon,j} = max 0 (θ_j - θ_{j-1}) / max 1 |θ_{j-1}|`
(`eq:hf_reliability`). -/
noncomputable def hfRelMonoGap (θCurr θPrev : ℝ) : ℝ :=
  max 0 (θCurr - θPrev) / max 1 |θPrev|

/-- Definitional formula for `Papers.arxiv_2609_18538.hfRelMonoGap`. -/
lemma hfRelMonoGap_def (θCurr θPrev : ℝ) :
    hfRelMonoGap θCurr θPrev = max 0 (θCurr - θPrev) / max 1 |θPrev| := rfl

/-- HF reliability acceptance test (`eq:hf_reliability`). -/
def IsHFReliable (cMin τHF τMon cCurr cPrev θCurr θPrev : ℝ) : Prop :=
  cMin < cCurr ∧ hfRelCoeffChange cMin cCurr cPrev ≤ τHF ∧ hfRelMonoGap θCurr θPrev ≤ τMon

/-- Definitional formula for `Papers.arxiv_2609_18538.IsHFReliable`. -/
lemma isHFReliable_def (cMin τHF τMon cCurr cPrev θCurr θPrev : ℝ) :
    IsHFReliable cMin τHF τMon cCurr cPrev θCurr θPrev =
      (cMin < cCurr ∧ hfRelCoeffChange cMin cCurr cPrev ≤ τHF ∧
        hfRelMonoGap θCurr θPrev ≤ τMon) := rfl

@[simp, grind =]
lemma isHFReliable_iff {cMin τHF τMon cCurr cPrev θCurr θPrev : ℝ} :
    IsHFReliable cMin τHF τMon cCurr cPrev θCurr θPrev ↔
      cMin < cCurr ∧ hfRelCoeffChange cMin cCurr cPrev ≤ τHF ∧
        hfRelMonoGap θCurr θPrev ≤ τMon := .rfl

/-- HF value-tail penalty target `ρ_{HF,j}^tar = ĉ_j^HF / (ε_pred * max 1 |θ_j^pen|)`. -/
noncomputable def hfPenaltyTarget (εPred cHF θPen : ℝ) : ℝ :=
  cHF / (εPred * max 1 |θPen|)

/-- Definitional formula for `Papers.arxiv_2609_18538.hfPenaltyTarget`. -/
lemma hfPenaltyTarget_def (εPred cHF θPen : ℝ) :
    hfPenaltyTarget εPred cHF θPen = cHF / (εPred * max 1 |θPen|) := rfl

/-- KKT first-order extrapolation penalty target `ρ_{KKT,j}^tar = ρ_j * r_{KKT,j} / ε_KKT`. -/
noncomputable def kktPenaltyTarget (ρ rKKT εKKT : ℝ) : ℝ :=
  ρ * rKKT / εKKT

/-- Definitional formula for `Papers.arxiv_2609_18538.kktPenaltyTarget`. -/
lemma kktPenaltyTarget_def (ρ rKKT εKKT : ℝ) :
    kktPenaltyTarget ρ rKKT εKKT = ρ * rKKT / εKKT := rfl

/-- Continuation penalty update `ρ_next` (`eq:rho_target`), choosing between geometric step and
safeguarded HF/KKT target extrapolation with optional KKT target when projection is valid. -/
noncomputable def nextPenalty (ρ ρMax q qMax : ℝ) (hfValid : Bool)
    (ρHF : ℝ) (ρKKTOpt : Option ℝ) : ℝ :=
  if hfValid then
    let ρTar := match ρKKTOpt with
      | some ρKKT => max ρHF ρKKT
      | none => ρHF
    min ρMax (min (qMax * ρ) (max (q * ρ) ρTar))
  else
    min ρMax (q * ρ)

/-- Definitional formula for `Papers.arxiv_2609_18538.nextPenalty`. -/
lemma nextPenalty_def (ρ ρMax q qMax : ℝ) (hfValid : Bool) (ρHF : ℝ) (ρKKTOpt : Option ℝ) :
    nextPenalty ρ ρMax q qMax hfValid ρHF ρKKTOpt =
      if hfValid then
        let ρTar := match ρKKTOpt with
          | some ρKKT => max ρHF ρKKT
          | none => ρHF
        min ρMax (min (qMax * ρ) (max (q * ρ) ρTar))
      else
        min ρMax (q * ρ) := rfl

/-- Explicit orthogonal projector `P_X = I - Aᵀ (A Aᵀ)⁻¹ A - X Xᵀ` onto `𝒮_X` (`eq:projector`). -/
noncomputable def deflatedProjector (A : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin s) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  1 - Aᵀ * (A * Aᵀ)⁻¹ * A - X * Xᵀ

/-- Definitional formula for `Papers.arxiv_2609_18538.deflatedProjector`. -/
lemma deflatedProjector_def (A : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin s) ℝ) :
    deflatedProjector A X = 1 - Aᵀ * (A * Aᵀ)⁻¹ * A - X * Xᵀ := rfl

/-- Projected feasibility residual `r_feas = (‖A u‖² + ‖Xᵀ u‖²)^{1/2}`
(`eq:projected_residuals`). -/
noncomputable def feasResidual (A : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin s) ℝ)
    (u : Fin n → ℝ) : ℝ :=
  Real.sqrt (constraintViolation A X u)

/-- Definitional formula for `Papers.arxiv_2609_18538.feasResidual`. -/
lemma feasResidual_def (A : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin s) ℝ)
    (u : Fin n → ℝ) :
    feasResidual A X u = Real.sqrt (constraintViolation A X u) := rfl

/-- Projected KKT residual `r_KKT = ‖P (H u - θ u)‖ / max 1 (‖H u‖ + |θ|)`
(`eq:projected_residuals`). -/
noncomputable def kktResidual (H P : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) (θ : ℝ) : ℝ :=
  euclidNorm (P *ᵥ (H *ᵥ u - θ • u)) / max 1 (euclidNorm (H *ᵥ u) + |θ|)

/-- Definitional formula for `Papers.arxiv_2609_18538.kktResidual`. -/
lemma kktResidual_def (H P : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) (θ : ℝ) :
    kktResidual H P u θ =
      euclidNorm (P *ᵥ (H *ᵥ u - θ • u)) / max 1 (euclidNorm (H *ᵥ u) + |θ|) := rfl

/-- Outer Rayleigh-quotient change residual `r_out = |θ_j - θ_prev| / max {1, |θ_j|, |θ_prev|}`. -/
noncomputable def outerResidual (θCurr θPrev : ℝ) : ℝ :=
  |θCurr - θPrev| / max 1 (max |θCurr| |θPrev|)

/-- Definitional formula for `Papers.arxiv_2609_18538.outerResidual`. -/
lemma outerResidual_def (θCurr θPrev : ℝ) :
    outerResidual θCurr θPrev = |θCurr - θPrev| / max 1 (max |θCurr| |θPrev|) := rfl

/-- Algorithm 1 parameters for the Penalty--Split--Merge continuation loop (`alg:penalty_sm`). -/
@[ext]
structure PSMParams where
  /-- Lower bound `λ_min_lb ≤ λ_min(H)`. -/
  lamMinLB : ℝ
  /-- Upper bound `λ_max_ub ≥ λ_max(H)`. -/
  lamMaxUB : ℝ
  /-- Squared spectral-norm bound `ν̄_A ≥ ‖A‖²`. -/
  nuBarA : ℝ
  /-- Initial penalty `ρ₀ > 0`. -/
  rho0 : ℝ
  /-- Baseline geometric factor `q > 1`. -/
  q : ℝ
  /-- Maximum penalty jump factor `q_max ≥ q`. -/
  qMax : ℝ
  /-- Maximum penalty cap `ρ_max ≥ ρ₀`. -/
  rhoMax : ℝ
  /-- Maximum outer iterations `j_max ≥ 1`. -/
  jMax : ℕ
  /-- Inner penalized residual tolerance `ε_in`. -/
  epsIn : ℝ
  /-- Outer feasibility tolerance `ε_feas`. -/
  epsFeas : ℝ
  /-- Outer KKT tolerance `ε_KKT`. -/
  epsKKT : ℝ
  /-- Outer Rayleigh change tolerance `ε_out`. -/
  epsOut : ℝ
  /-- Prediction tolerance `ε_pred`. -/
  epsPred : ℝ
  /-- Minimum projected norm threshold `τ_proj`. -/
  tauProj : ℝ
  /-- Lower denominator floor `c_min` for HF relative change. -/
  cMin : ℝ
  /-- HF stability threshold `τ_HF`. -/
  tauHF : ℝ
  /-- Penalty monotonicity tolerance `τ_mon`. -/
  tauMon : ℝ

/-- Mutable outer continuation state of Algorithm 1 (`alg:penalty_sm`). -/
@[ext]
structure PSMState (n : ℕ) where
  /-- Outer level index `j`. -/
  iter : ℕ
  /-- Current penalty parameter `ρ_j`. -/
  penalty : ℝ
  /-- Warm-start vector `u^(j)`. -/
  warmStart : Fin n → ℝ
  /-- Previous penalized Rayleigh quotient `θ_{j-1}^pen`, if `j ≥ 1`. -/
  prevPenTheta : Option ℝ
  /-- Previous HF constant estimate `ĉ_{j-1}^HF`, if `j ≥ 1`. -/
  prevHF : Option ℝ
  /-- Previous valid projected Rayleigh quotient `θ_prev`, if initialized. -/
  prevProjTheta : Option ℝ

/-- Result returned by one outer step or complete run of Algorithm 1 (`alg:penalty_sm`). -/
inductive PSMOutcome (n : ℕ) where
  /-- Continues to the next outer state. -/
  | continue (next : PSMState n) : PSMOutcome n
  /-- Terminates with a certified constrained eigenpair `(θ̂, û)` at penalty `ρ` and level `j`. -/
  | certified (theta : ℝ) (vec : Fin n → ℝ) (penalty : ℝ) (iter : ℕ) : PSMOutcome n
  /-- Terminates without certification. -/
  | failure : PSMOutcome n

/-- One outer iteration of Algorithm 1 (`alg:penalty_sm`) given a normalized inner eigenpair
estimate `(μ_j, u_j)` at the current penalty level `ρ_j`. -/
noncomputable def psmStep (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin s) ℝ) (p : PSMParams) (st : PSMState n)
    (innerOut : ℝ × (Fin n → ℝ)) : PSMOutcome n :=
  let νX := nuBound s p.nuBarA
  let η := shiftParam νX p.lamMinLB st.penalty
  let σ := scaleParam νX p.lamMinLB p.lamMaxUB st.penalty
  let μ := innerOut.1
  let u := innerOut.2
  let Mρ := deflatedPenaltyMatrix H A X st.penalty
  let θPen := σ * μ - η
  let rM := innerResidual Mρ u θPen
  if rM > p.epsIn then
    .failure
  else
    let g := constraintViolation A X u
    let cHat := hfResidual st.penalty g
    let P := deflatedProjector A X
    let proj := P *ᵥ u
    let projNorm := euclidNorm proj
    let certAndPrev : Option (ℝ × (Fin n → ℝ) × ℝ) × Option ℝ :=
      if projNorm > p.tauProj then
        let uHat := projNorm⁻¹ • proj
        let θHat := uHat ⬝ᵥ (H *ᵥ uHat)
        let rFeas := feasResidual A X uHat
        let rKKT := kktResidual H P uHat θHat
        match st.prevProjTheta with
        | some θPrev =>
            let rOut := outerResidual θHat θPrev
            if rM ≤ p.epsIn ∧ rFeas ≤ p.epsFeas ∧ rKKT ≤ p.epsKKT ∧ rOut ≤ p.epsOut then
              (some (θHat, uHat, rKKT), some θHat)
            else
              (none, some θHat)
        | none => (none, some θHat)
      else
        (none, st.prevProjTheta)
    match certAndPrev.1 with
    | some (θHat, uHat, _) => .certified θHat uHat st.penalty st.iter
    | none =>
        if st.penalty ≥ p.rhoMax then
          .failure
        else
          let hfValid : Bool :=
            if st.iter ≥ 1 then
              match st.prevHF, st.prevPenTheta with
              | some cPrev, some θPrev =>
                  if p.cMin < cHat ∧ hfRelCoeffChange p.cMin cHat cPrev ≤ p.tauHF ∧
                      hfRelMonoGap θPen θPrev ≤ p.tauMon then
                    true
                  else
                    false
              | _, _ => false
            else
              false
          let ρHF := hfPenaltyTarget p.epsPred cHat θPen
          let ρKKTOpt : Option ℝ :=
            if projNorm > p.tauProj then
              let uHat := projNorm⁻¹ • proj
              let θHat := uHat ⬝ᵥ (H *ᵥ uHat)
              let rKKT := kktResidual H P uHat θHat
              if rKKT > p.epsKKT then some (kktPenaltyTarget st.penalty rKKT p.epsKKT) else none
            else
              none
          let ρNext := nextPenalty st.penalty p.rhoMax p.q p.qMax hfValid ρHF ρKKTOpt
          .continue
            { iter := st.iter + 1
              penalty := ρNext
              warmStart := u
              prevPenTheta := some θPen
              prevHF := some cHat
              prevProjTheta := certAndPrev.2 }

/-- Definitional unfolding of `Papers.arxiv_2609_18538.psmStep`. -/
lemma psmStep_def (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin s) ℝ) (p : PSMParams) (st : PSMState n)
    (innerOut : ℝ × (Fin n → ℝ)) :
    psmStep H A X p st innerOut =
      let νX := nuBound s p.nuBarA
      let η := shiftParam νX p.lamMinLB st.penalty
      let σ := scaleParam νX p.lamMinLB p.lamMaxUB st.penalty
      let μ := innerOut.1
      let u := innerOut.2
      let Mρ := deflatedPenaltyMatrix H A X st.penalty
      let θPen := σ * μ - η
      let rM := innerResidual Mρ u θPen
      if rM > p.epsIn then
        .failure
      else
        let g := constraintViolation A X u
        let cHat := hfResidual st.penalty g
        let P := deflatedProjector A X
        let proj := P *ᵥ u
        let projNorm := euclidNorm proj
        let certAndPrev : Option (ℝ × (Fin n → ℝ) × ℝ) × Option ℝ :=
          if projNorm > p.tauProj then
            let uHat := projNorm⁻¹ • proj
            let θHat := uHat ⬝ᵥ (H *ᵥ uHat)
            let rFeas := feasResidual A X uHat
            let rKKT := kktResidual H P uHat θHat
            match st.prevProjTheta with
            | some θPrev =>
                let rOut := outerResidual θHat θPrev
                if rM ≤ p.epsIn ∧ rFeas ≤ p.epsFeas ∧ rKKT ≤ p.epsKKT ∧ rOut ≤ p.epsOut then
                  (some (θHat, uHat, rKKT), some θHat)
                else
                  (none, some θHat)
            | none => (none, some θHat)
          else
            (none, st.prevProjTheta)
        match certAndPrev.1 with
        | some (θHat, uHat, _) => .certified θHat uHat st.penalty st.iter
        | none =>
            if st.penalty ≥ p.rhoMax then
              .failure
            else
              let hfValid : Bool :=
                if st.iter ≥ 1 then
                  match st.prevHF, st.prevPenTheta with
                  | some cPrev, some θPrev =>
                      if p.cMin < cHat ∧ hfRelCoeffChange p.cMin cHat cPrev ≤ p.tauHF ∧
                          hfRelMonoGap θPen θPrev ≤ p.tauMon then
                        true
                      else
                        false
                  | _, _ => false
                else
                  false
              let ρHF := hfPenaltyTarget p.epsPred cHat θPen
              let ρKKTOpt : Option ℝ :=
                if projNorm > p.tauProj then
                  let uHat := projNorm⁻¹ • proj
                  let θHat := uHat ⬝ᵥ (H *ᵥ uHat)
                  let rKKT := kktResidual H P uHat θHat
                  if rKKT > p.epsKKT then
                    some (kktPenaltyTarget st.penalty rKKT p.epsKKT)
                  else
                    none
                else
                  none
              let ρNext := nextPenalty st.penalty p.rhoMax p.q p.qMax hfValid ρHF ρKKTOpt
              .continue
                { iter := st.iter + 1
                  penalty := ρNext
                  warmStart := u
                  prevPenTheta := some θPen
                  prevHF := some cHat
                  prevProjTheta := certAndPrev.2 } := rfl

/-- Executes up to `steps` iterations of Algorithm 1 (`alg:penalty_sm`) using an inner-solver
step function `innerSolve : ℝ → (Fin n → ℝ) → ℝ × (Fin n → ℝ)`. -/
noncomputable def psmRun (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin s) ℝ) (p : PSMParams)
    (innerSolve : ℝ → (Fin n → ℝ) → ℝ × (Fin n → ℝ)) :
    ℕ → PSMState n → PSMOutcome n
  | 0, _ => .failure
  | k + 1, st =>
      match psmStep H A X p st (innerSolve st.penalty st.warmStart) with
      | .continue next => psmRun H A X p innerSolve k next
      | .certified θ u ρ j => .certified θ u ρ j
      | .failure => .failure

/-- Base-step equation for `Papers.arxiv_2609_18538.psmRun`. -/
@[simp, grind =]
lemma psmRun_zero (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin s) ℝ) (p : PSMParams)
    (innerSolve : ℝ → (Fin n → ℝ) → ℝ × (Fin n → ℝ)) (st : PSMState n) :
    psmRun H A X p innerSolve 0 st = .failure := rfl

/-- Successor-step equation for `Papers.arxiv_2609_18538.psmRun`. -/
lemma psmRun_succ (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin s) ℝ) (p : PSMParams)
    (innerSolve : ℝ → (Fin n → ℝ) → ℝ × (Fin n → ℝ)) (k : ℕ) (st : PSMState n) :
    psmRun H A X p innerSolve (k + 1) st =
      match psmStep H A X p st (innerSolve st.penalty st.warmStart) with
      | .continue next => psmRun H A X p innerSolve k next
      | .certified θ u ρ j => .certified θ u ρ j
      | .failure => .failure := rfl

end SectionFourObjects

end Papers.arxiv_2609_18538
