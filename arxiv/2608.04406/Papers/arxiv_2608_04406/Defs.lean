module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolu Wang, Jiang Hu, Hoi-To Wai,
   "Incremental Aggregation on the Grassmannian for Asynchronous Eigenspace Computation",
   arXiv:2608.04406, https://arxiv.org/abs/2608.04406. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.PrincipalAngles
public import PaperLib.Analysis.Matrix.StiefelTangent
public import PaperLib.Analysis.Matrix.RayleighBound

public import PaperLib.Analysis.Matrix.CompactSVD
import PaperLib.Analysis.Matrix.StiefelCanonicalGrad

/-!
# Definitions, Problem Setup, and Algorithm Specification for GRASSIA

Core definitions, finite-sum trace-minimization objectives, Riemannian gradients on the
Grassmannian, sorted eigenvalue gaps and spectral spreads, canonical Grassmann logarithm, step-size
and angular basin constants, and the asynchronous incremental aggregation trajectory (`GRASSIA`)
from `grassia-arxiv.tex` (`arXiv:2608.04406`).

## Main declarations

* `compObj`, `avgMatrix`, `totalObj`: component and finite-sum trace objectives on `St(d, k)`.
* `grassmannTangentProj`, `compRiemGrad`, `totalRiemGrad`: Grassmannian horizontal projection
  and Riemannian gradients.
* `optObjValue`, `eigengap`, `spectralSpread`, `avgSpectralSpread`: optimal trace objective value
  `F*`, target eigengap `δ = λ_k(A) - λ_{k+1}(A)`, and shift-invariant spectral spreads `ν`, `ν_i`,
  `ν_avg`.
* `grassmannLog`: canonical Grassmann logarithm `Log_W(W')` via singular value decomposition,
  together with SVD-invariance and geodesic-frame evaluation.
* `GrassiaTrajectory`: execution trace of Algorithm 1 (`GRASSIA`) with bounded staleness `τ`,
  incremental gradient-table recursion, and constructive existence for any valid schedule.
* `cPo`, `etaZero`, `basinB`, `basinA`, `basinR`, `AdmissibleEtaComp`, `etaCompPos`, `etaLoc`:
  step-size bounds and Lyapunov basin constants.

## Source correspondence

Corresponds to `grassia-arxiv.tex`:
* `\label{eq:eigen}`, `\label{eq:finite-sum}`: `compObj`, `avgMatrix`, `totalObj`, `optObjValue`.
* `\label{sec:notation}`: `eigengap`, `spectralSpread`, `avgSpectralSpread`,
  `grassmannTangentProj`, `grassmannLog`.
* `\label{eq:local-riem-grad}`: `compRiemGrad`, `totalRiemGrad`.
* `\label{alg:generic}`,
  `\label{as:delay}`: `GrassiaTrajectory`, `GrassiaTrajectory.agg_recursion`,
  `exists_grassiaTrajectory`.
* `\label{as:eigengap}`, `\label{eq:eta-comp}`: `eigengap`, `cPo`,
  `etaZero`, `basinB`, `basinA`, `basinR`, `AdmissibleEtaComp`, `etaCompPos`, `etaLoc`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2608_04406

/-! ### 1. Finite-Sum Trace Objectives and Grassmann Riemannian Gradients -/

section ObjectivesAndGradients

/-- Component trace-minimization objective `F_i(W) = -tr(Wᵀ A_i W)`. -/
noncomputable def compObj {d k : ℕ} (A_i : Matrix (Fin d) (Fin d) ℝ)
    (W : Matrix (Fin d) (Fin k) ℝ) : ℝ :=
  -(Wᵀ * A_i * W).trace

/-- Definitional expansion of `compObj`. -/
theorem compObj_def {d k : ℕ} (A_i : Matrix (Fin d) (Fin d) ℝ)
    (W : Matrix (Fin d) (Fin k) ℝ) :
    compObj A_i W = -(Wᵀ * A_i * W).trace := rfl

/-- Right orthogonal invariance `F_i(W Q) = F_i(W)` for `Q ∈ O(k)`. -/
theorem compObj_mul_orthogonal {d k : ℕ} (A_i : Matrix (Fin d) (Fin d) ℝ)
    (W : Matrix (Fin d) (Fin k) ℝ) {Q : Matrix (Fin k) (Fin k) ℝ} (hQQt : Q * Qᵀ = 1) :
    compObj A_i (W * Q) = compObj A_i W := by
  rw [compObj_def, compObj_def, Matrix.transpose_mul]
  have h1 : Qᵀ * Wᵀ * A_i * (W * Q) = Qᵀ * (Wᵀ * A_i * W * Q) := by
    simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm Qᵀ, Matrix.mul_assoc (Wᵀ * A_i * W) Q Qᵀ, hQQt, Matrix.mul_one]

/-- Average symmetric operator `A = (1 / n) ∑_{i=0}^{n-1} A_i`. -/
noncomputable def avgMatrix {d n : ℕ} (A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ((n : ℝ)⁻¹) • ∑ i : Fin n, A_comp i

/-- Definitional expansion of `avgMatrix`. -/
theorem avgMatrix_def {d n : ℕ} (A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ) :
    avgMatrix A_comp = ((n : ℝ)⁻¹) • ∑ i : Fin n, A_comp i := rfl

/-- If each component matrix `A_i` is Hermitian (`IsSymm`), so is `avgMatrix A_comp`. -/
theorem isHermitian_avgMatrix {d n : ℕ} {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA_comp : ∀ i : Fin n, (A_comp i).IsHermitian) :
    (avgMatrix A_comp).IsHermitian := by
  rw [avgMatrix_def, Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
    Matrix.conjTranspose_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ hA_comp i

/-- Total finite-sum objective `F(W) = -tr(Wᵀ A W)` where `A = avgMatrix A_comp`. -/
noncomputable def totalObj {d k n : ℕ} (A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (W : Matrix (Fin d) (Fin k) ℝ) : ℝ :=
  -(Wᵀ * avgMatrix A_comp * W).trace

/-- Definitional expansion of `totalObj`. -/
theorem totalObj_def {d k n : ℕ} (A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (W : Matrix (Fin d) (Fin k) ℝ) :
    totalObj A_comp W = -(Wᵀ * avgMatrix A_comp * W).trace := rfl

/-- Finite-sum identity `F(W) = (1 / n) ∑_i F_i(W)`. -/
theorem totalObj_eq_avg {d k n : ℕ} (A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (W : Matrix (Fin d) (Fin k) ℝ) :
    totalObj A_comp W = ((n : ℝ)⁻¹) * ∑ i : Fin n, compObj (A_comp i) W := by
  rw [totalObj_def, avgMatrix_def]
  simp only [compObj_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Finset.mul_sum, Finset.sum_neg_distrib,
    mul_neg]

/-- Right orthogonal invariance `F(W Q) = F(W)` for `Q ∈ O(k)`. -/
theorem totalObj_mul_orthogonal {d k n : ℕ} (A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (W : Matrix (Fin d) (Fin k) ℝ) {Q : Matrix (Fin k) (Fin k) ℝ} (hQQt : Q * Qᵀ = 1) :
    totalObj A_comp (W * Q) = totalObj A_comp W :=
  compObj_mul_orthogonal (avgMatrix A_comp) W hQQt

/-- Grassmannian horizontal tangent projection `P_{T_{[W]}Gr(d,k)}(G) = (I - W Wᵀ) G`. -/
noncomputable def grassmannTangentProj {d k : ℕ} (W G : Matrix (Fin d) (Fin k) ℝ) :
    Matrix (Fin d) (Fin k) ℝ :=
  (1 - W * Wᵀ) * G

/-- Definitional expansion of `grassmannTangentProj`. -/
theorem grassmannTangentProj_def {d k : ℕ} (W G : Matrix (Fin d) (Fin k) ℝ) :
    grassmannTangentProj W G = (1 - W * Wᵀ) * G := rfl

/-- `grassmannTangentProj W G` equals `Matrix.orthonormalComplProjMat W * G`. -/
theorem grassmannTangentProj_eq_complProj_mul {d k : ℕ} (W G : Matrix (Fin d) (Fin k) ℝ) :
    grassmannTangentProj W G = Matrix.orthonormalComplProjMat W * G := rfl

/-- `grassmannTangentProj W G` is horizontal (`Wᵀ * grassmannTangentProj W G = 0`) when
`W ∈ stiefelMatrixSet (Fin d) (Fin k)`. -/
@[simp]
theorem transpose_mul_grassmannTangentProj {d k : ℕ} {W : Matrix (Fin d) (Fin k) ℝ}
    (hW : W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k)) (G : Matrix (Fin d) (Fin k) ℝ) :
    Wᵀ * grassmannTangentProj W G = 0 := by
  rw [grassmannTangentProj_eq_complProj_mul, ← Matrix.mul_assoc,
    Matrix.transpose_stiefel_mul_orthonormalComplProjMat hW, Matrix.zero_mul]

/-- Frobenius inner product with a horizontal matrix drops the normal part of `G`. -/
theorem inner_grassmannTangentProj_left {d k : ℕ} {W : Matrix (Fin d) (Fin k) ℝ}
    (hW : W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k)) (X G : Matrix (Fin d) (Fin k) ℝ) :
    ⟪grassmannTangentProj W X, G⟫_ℝ = ⟪grassmannTangentProj W X, grassmannTangentProj W G⟫_ℝ := by
  have hdiff : G - grassmannTangentProj W G = W * (Wᵀ * G) := by
    rw [grassmannTangentProj_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    abel
  have horth : ⟪grassmannTangentProj W X, W * (Wᵀ * G)⟫_ℝ = 0 := by
    have htr : ⟪grassmannTangentProj W X, W * (Wᵀ * G)⟫_ℝ =
        ((grassmannTangentProj W X)ᵀ * (W * (Wᵀ * G))).trace := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.frobenius_inner_eq_trace_conjTranspose_mul
          (grassmannTangentProj W X) (W * (Wᵀ * G))
    have hzero : (grassmannTangentProj W X)ᵀ * W = 0 := by
      calc
        (grassmannTangentProj W X)ᵀ * W
            = (grassmannTangentProj W X)ᵀ * Wᵀᵀ := by rw [Matrix.transpose_transpose]
        _ = (Wᵀ * grassmannTangentProj W X)ᵀ := by rw [Matrix.transpose_mul]
        _ = 0 := by rw [transpose_mul_grassmannTangentProj hW X, Matrix.transpose_zero]
    rw [htr, ← Matrix.mul_assoc (grassmannTangentProj W X)ᵀ W (Wᵀ * G), hzero,
      Matrix.zero_mul, Matrix.trace_zero]
  calc
    ⟪grassmannTangentProj W X, G⟫_ℝ
        = ⟪grassmannTangentProj W X, grassmannTangentProj W G + (G - grassmannTangentProj W G)⟫_ℝ :=
          by rw [add_sub_cancel]
    _ = ⟪grassmannTangentProj W X, grassmannTangentProj W G⟫_ℝ +
          ⟪grassmannTangentProj W X, W * (Wᵀ * G)⟫_ℝ := by rw [inner_add_right, hdiff]
    _ = ⟪grassmannTangentProj W X, grassmannTangentProj W G⟫_ℝ := by rw [horth, add_zero]

/-- `grassmannTangentProj W` is a Frobenius contraction on `Matrix.stiefelMatrixSet`. -/
theorem frobenius_norm_grassmannTangentProj_le {d k : ℕ} {W : Matrix (Fin d) (Fin k) ℝ}
    (hW : W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k)) (G : Matrix (Fin d) (Fin k) ℝ) :
    ‖grassmannTangentProj W G‖ ≤ ‖G‖ := by
  have hpyth := Matrix.norm_sq_eq_norm_complProj_mul_sq_add_norm_transpose_mul_sq hW G
  rw [← grassmannTangentProj_def] at hpyth
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  nlinarith [sq_nonneg ‖Wᵀ * G‖]

/-- Component Grassmannian Riemannian gradient `grad F_i(W) = -2 (I - W Wᵀ) A_i W`. -/
noncomputable def compRiemGrad {d k : ℕ} (A_i : Matrix (Fin d) (Fin d) ℝ)
    (W : Matrix (Fin d) (Fin k) ℝ) : Matrix (Fin d) (Fin k) ℝ :=
  (-2 : ℝ) • ((1 - W * Wᵀ) * (A_i * W))

/-- Definitional expansion of `compRiemGrad`. -/
theorem compRiemGrad_def {d k : ℕ} (A_i : Matrix (Fin d) (Fin d) ℝ)
    (W : Matrix (Fin d) (Fin k) ℝ) :
    compRiemGrad A_i W = (-2 : ℝ) • ((1 - W * Wᵀ) * (A_i * W)) := rfl

/-- `compRiemGrad A_i W` is horizontal (`Wᵀ * compRiemGrad A_i W = 0`) on `stiefelMatrixSet`. -/
@[simp]
theorem transpose_mul_compRiemGrad {d k : ℕ} (A_i : Matrix (Fin d) (Fin d) ℝ)
    {W : Matrix (Fin d) (Fin k) ℝ} (hW : W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k)) :
    Wᵀ * compRiemGrad A_i W = 0 := by
  rw [compRiemGrad_def, Matrix.mul_smul, ← grassmannTangentProj_def,
    transpose_mul_grassmannTangentProj hW, smul_zero]

/-- Shift invariance of `compRiemGrad`: `grad F_i(W)` is unchanged under `A_i ↦ A_i + c • 1`. -/
@[simp]
theorem compRiemGrad_add_smul_one {d k : ℕ} (A_i : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    {W : Matrix (Fin d) (Fin k) ℝ} (hW : W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k)) :
    compRiemGrad (A_i + c • (1 : Matrix (Fin d) (Fin d) ℝ)) W = compRiemGrad A_i W := by
  have hcomp : (1 - W * Wᵀ) * W = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.isOrthonormalCols_iff.mp hW, Matrix.mul_one, sub_self]
  rw [compRiemGrad_def, compRiemGrad_def, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_add, Matrix.mul_smul, hcomp, smul_zero, add_zero]

/-- Total Grassmannian Riemannian gradient `grad F(W) = -2 (I - W Wᵀ) A W`. -/
noncomputable def totalRiemGrad {d k n : ℕ} (A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (W : Matrix (Fin d) (Fin k) ℝ) : Matrix (Fin d) (Fin k) ℝ :=
  (-2 : ℝ) • ((1 - W * Wᵀ) * (avgMatrix A_comp * W))

/-- Definitional expansion of `totalRiemGrad`. -/
theorem totalRiemGrad_def {d k n : ℕ} (A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (W : Matrix (Fin d) (Fin k) ℝ) :
    totalRiemGrad A_comp W = (-2 : ℝ) • ((1 - W * Wᵀ) * (avgMatrix A_comp * W)) := rfl

/-- Finite-sum identity `grad F(W) = (1 / n) ∑_i grad F_i(W)`. -/
theorem totalRiemGrad_eq_avg {d k n : ℕ} (A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (W : Matrix (Fin d) (Fin k) ℝ) :
    totalRiemGrad A_comp W = ((n : ℝ)⁻¹) • ∑ i : Fin n, compRiemGrad (A_comp i) W := by
  simp only [totalRiemGrad_def, avgMatrix_def, compRiemGrad_def, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.sum_mul, Matrix.mul_sum, Finset.smul_sum]
  congr 1; ext i
  simp only [Matrix.smul_apply, smul_eq_mul]; ring

/-- `totalRiemGrad A_comp W` is horizontal (`Wᵀ * totalRiemGrad A_comp W = 0`) on
`stiefelMatrixSet`. -/
@[simp]
theorem transpose_mul_totalRiemGrad {d k n : ℕ} (A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ)
    {W : Matrix (Fin d) (Fin k) ℝ} (hW : W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k)) :
    Wᵀ * totalRiemGrad A_comp W = 0 :=
  transpose_mul_compRiemGrad (avgMatrix A_comp) hW

end ObjectivesAndGradients

/-! ### 2. Sorted Eigenvalues, Optimal Objective Value, Eigengap, and Spectral Spreads -/

section SpectralQuantities

/-- Optimal value `F* = -∑_{i=1}^k λ_i(A)` of the leading-`k` eigenspace problem. -/
noncomputable def optObjValue {d : ℕ} (k : ℕ) (hkd : k ≤ d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) : ℝ :=
  -∑ i : Fin k, hA.eigenvalues₀ ⟨i.1, by rw [Fintype.card_fin]; exact Nat.lt_of_lt_of_le i.2 hkd⟩

/-- Definitional expansion of `optObjValue`. -/
theorem optObjValue_def {d : ℕ} (k : ℕ) (hkd : k ≤ d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) :
    optObjValue k hkd hA =
      -∑ i : Fin k,
        hA.eigenvalues₀ ⟨i.1, by rw [Fintype.card_fin]; exact Nat.lt_of_lt_of_le i.2 hkd⟩ :=
  rfl

/-- Target eigengap `δ = λ_k(A) - λ_{k+1}(A)` (in 1-based eigenvalue indexing, `k - 1` minus `k`).
-/
noncomputable def eigengap {d : ℕ} (k : ℕ) (hk1 : 1 ≤ k) (hkd : k < d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) : ℝ :=
  hA.eigenvalues₀ ⟨k - 1, by rw [Fintype.card_fin]; omega⟩ -
    hA.eigenvalues₀ ⟨k, by rw [Fintype.card_fin]; exact hkd⟩

/-- Definitional expansion of `eigengap`. -/
theorem eigengap_def {d : ℕ} (k : ℕ) (hk1 : 1 ≤ k) (hkd : k < d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) :
    eigengap k hk1 hkd hA =
      hA.eigenvalues₀ ⟨k - 1, by rw [Fintype.card_fin]; omega⟩ -
        hA.eigenvalues₀ ⟨k, by rw [Fintype.card_fin]; exact hkd⟩ := rfl

/-- Nonnegativity of `eigengap` from sorted eigenvalues `λ_1 ≥ ⋯ ≥ λ_d`. -/
theorem eigengap_nonneg {d : ℕ} (k : ℕ) (hk1 : 1 ≤ k) (hkd : k < d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) :
    0 ≤ eigengap k hk1 hkd hA := by
  rw [eigengap_def, sub_nonneg]
  exact hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))

/-- Spectral spread `ν(B) = λ_1(B) - λ_d(B)` of a symmetric matrix `B`. -/
noncomputable def spectralSpread {d : ℕ} (hd : 0 < d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsHermitian) : ℝ :=
  hB.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hd⟩ -
    hB.eigenvalues₀ ⟨d - 1, by rw [Fintype.card_fin]; omega⟩

/-- Definitional expansion of `spectralSpread`. -/
theorem spectralSpread_def {d : ℕ} (hd : 0 < d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsHermitian) :
    spectralSpread hd hB =
      hB.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hd⟩ -
        hB.eigenvalues₀ ⟨d - 1, by rw [Fintype.card_fin]; omega⟩ := rfl

/-- Nonnegativity of `spectralSpread`. -/
theorem spectralSpread_nonneg {d : ℕ} (hd : 0 < d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsHermitian) :
    0 ≤ spectralSpread hd hB := by
  rw [spectralSpread_def, sub_nonneg]
  exact hB.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))

/-- The eigengap `δ = λ_k(A) - λ_{k+1}(A)` never exceeds the spectral spread `ν = λ_1(A) - λ_d(A)`.
-/
theorem eigengap_le_spectralSpread {d : ℕ} (k : ℕ) (hk1 : 1 ≤ k) (hkd : k < d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) :
    eigengap k hk1 hkd hA ≤ spectralSpread (by omega) hA := by
  rw [eigengap_def, spectralSpread_def]
  have h1 : hA.eigenvalues₀ ⟨k - 1, by rw [Fintype.card_fin]; omega⟩ ≤
      hA.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ :=
    hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))
  have h2 : hA.eigenvalues₀ ⟨d - 1, by rw [Fintype.card_fin]; omega⟩ ≤
      hA.eigenvalues₀ ⟨k, by rw [Fintype.card_fin]; exact hkd⟩ :=
    hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))
  linarith

/-- Average component spectral spread `ν_avg = (1 / n) ∑_{i=0}^{n-1} ν_i`. -/
noncomputable def avgSpectralSpread {d n : ℕ} (hd : 0 < d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA_comp : ∀ i : Fin n, (A_comp i).IsHermitian) : ℝ :=
  ((n : ℝ)⁻¹) * ∑ i : Fin n, spectralSpread hd (hA_comp i)

/-- Definitional expansion of `avgSpectralSpread`. -/
theorem avgSpectralSpread_def {d n : ℕ} (hd : 0 < d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA_comp : ∀ i : Fin n, (A_comp i).IsHermitian) :
    avgSpectralSpread hd hA_comp = ((n : ℝ)⁻¹) * ∑ i : Fin n, spectralSpread hd (hA_comp i) := rfl

/-- Nonnegativity of `avgSpectralSpread`. -/
theorem avgSpectralSpread_nonneg {d n : ℕ} (hd : 0 < d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA_comp : ∀ i : Fin n, (A_comp i).IsHermitian) :
    0 ≤ avgSpectralSpread hd hA_comp := by
  rw [avgSpectralSpread_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ ↦ spectralSpread_nonneg hd (hA_comp i))

end SpectralQuantities

/-! ### 3. Grassmann Logarithm and SVD-Independent Characterization -/

section GrassmannLogarithm

/-- Canonical Grassmann logarithm `Log_W(W') = R arctan(Σ) Vᵀ` where
`L = W' (Wᵀ W')⁻¹ - W = R Σ Vᵀ` is the canonical thin singular value decomposition. -/
noncomputable def grassmannLog {d k : ℕ} (W W' : Matrix (Fin d) (Fin k) ℝ) :
    Matrix (Fin d) (Fin k) ℝ :=
  let L := W' * (Wᵀ * W')⁻¹ - W
  let D := Matrix.canonicalThinSVD L
  D.U * Matrix.diagonal (fun i : Fin (min d k) ↦ Real.arctan (D.s i)) * D.Vᵀ

/-- Definitional expansion of `grassmannLog`. -/
theorem grassmannLog_def {d k : ℕ} (W W' : Matrix (Fin d) (Fin k) ℝ) :
    grassmannLog W W' =
      let L := W' * (Wᵀ * W')⁻¹ - W
      let D := Matrix.canonicalThinSVD L
      D.U * Matrix.diagonal (fun i : Fin (min d k) ↦ Real.arctan (D.s i)) * D.Vᵀ := rfl

/-- **SVD-invariance of `grassmannLog`**: for any thin SVD `W' (Wᵀ W')⁻¹ - W = R diag(σ) Vᵀ`
with `R ∈ St(d, k)`, `V ∈ O(k)`, and `σ ≥ 0`, `grassmannLog W W' = R diag(arctan σ) Vᵀ`. -/
theorem grassmannLog_eq_of_thin_svd {d k : ℕ} {W W' R : Matrix (Fin d) (Fin k) ℝ}
    {V : Matrix (Fin k) (Fin k) ℝ} {σ : Fin k → ℝ}
    (hRtR : Rᵀ * R = 1) (hVtV : Vᵀ * V = 1) (hVVt : V * Vᵀ = 1)
    (hσ : ∀ i : Fin k, 0 ≤ σ i)
    (hL : W' * (Wᵀ * W')⁻¹ - W = R * Matrix.diagonal σ * Vᵀ) :
    grassmannLog W W' = R * Matrix.diagonal (fun i : Fin k ↦ Real.arctan (σ i)) * Vᵀ := by
  let L := W' * (Wᵀ * W')⁻¹ - W
  let D := Matrix.canonicalThinSVD L
  have hD : D.IsOrderedThinSVD L := Matrix.isOrderedThinSVD_canonicalThinSVD L
  have hDU : D.Uᵀ * D.U = 1 := Matrix.isOrthonormalCols_iff.mp hD.1.1
  have hDV : D.Vᵀ * D.V = 1 := Matrix.isOrthonormalCols_iff.mp hD.1.2.1
  have hD_eval : D.U * Matrix.diagonal D.s * D.Vᵀ = L := hD.1.2.2.2.symm
  have hD_nn : ∀ l : Fin (min d k), 0 ≤ D.s l := hD.1.2.2.1
  suffices hmulV :
      (D.U * Matrix.diagonal (fun l : Fin (min d k) ↦ Real.arctan (D.s l)) * D.Vᵀ) * V =
        (R * Matrix.diagonal (fun i : Fin k ↦ Real.arctan (σ i))) by
    calc
      grassmannLog W W'
          = (D.U * Matrix.diagonal (fun l ↦ Real.arctan (D.s l)) * D.Vᵀ) * (V * Vᵀ) := by
            rw [hVVt, Matrix.mul_one]; rfl
      _ = ((D.U * Matrix.diagonal (fun l ↦ Real.arctan (D.s l)) * D.Vᵀ) * V) * Vᵀ := by
            simp only [Matrix.mul_assoc]
      _ = R * Matrix.diagonal (fun i ↦ Real.arctan (σ i)) * Vᵀ := by rw [hmulV]
  ext r j
  by_cases hσ0 : σ j = 0
  · have hLV : (L * V) r j = 0 := by
      have hLV_mat : L * V = R * Matrix.diagonal σ := by
        calc
          L * V = R * Matrix.diagonal σ * (Vᵀ * V) := by
            dsimp only [L]; rw [hL]; simp only [Matrix.mul_assoc]
          _ = R * Matrix.diagonal σ := by rw [hVtV, Matrix.mul_one]
      rw [hLV_mat, Matrix.mul_diagonal, hσ0, mul_zero]
    have hDs_zero : ∀ l : Fin (min d k), D.s l * (D.Vᵀ * V) l j = 0 := by
      have hprod : D.Uᵀ * (L * V) = Matrix.diagonal D.s * (D.Vᵀ * V) := by
        calc
          D.Uᵀ * (L * V)
              = (D.Uᵀ * D.U) * Matrix.diagonal D.s * (D.Vᵀ * V) := by
                rw [← hD_eval]; simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal D.s * (D.Vᵀ * V) := by rw [hDU, Matrix.one_mul]
      intro l
      have hentry := congrFun (congrFun hprod l) j
      have hlhs : (D.Uᵀ * (L * V)) l j = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun r' _ ↦ ?_
        have hLVr' : (L * V) r' j = 0 := by
          have hLV_mat : L * V = R * Matrix.diagonal σ := by
            calc
              L * V = R * Matrix.diagonal σ * (Vᵀ * V) := by
                dsimp only [L]; rw [hL]; simp only [Matrix.mul_assoc]
              _ = R * Matrix.diagonal σ := by rw [hVtV, Matrix.mul_one]
          rw [hLV_mat, Matrix.mul_diagonal, hσ0, mul_zero]
        rw [hLVr', mul_zero]
      rw [hlhs, Matrix.diagonal_mul] at hentry
      exact hentry.symm
    have hlhs_zero :
        ((D.U * Matrix.diagonal (fun l ↦ Real.arctan (D.s l)) * D.Vᵀ) * V) r j = 0 := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [Matrix.diagonal_mul]
      rcases mul_eq_zero.mp (hDs_zero l) with h1 | h2
      · simp [h1]
      · simp [h2]
    rw [hlhs_zero, Matrix.mul_diagonal, hσ0, Real.arctan_zero, mul_zero]
  · have hσ_pos : 0 < σ j := lt_of_le_of_ne (hσ j) (Ne.symm hσ0)
    have hLtL_R : Lᵀ * L = V * Matrix.diagonal (fun i : Fin k ↦ σ i ^ 2) * Vᵀ := by
      calc
        Lᵀ * L = V * (Matrix.diagonal σ * ((Rᵀ * R) * (Matrix.diagonal σ * Vᵀ))) := by
          dsimp only [L]
          rw [hL, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
            Matrix.diagonal_transpose]
          simp only [Matrix.mul_assoc]
        _ = V * Matrix.diagonal (fun i ↦ σ i ^ 2) * Vᵀ := by
          rw [hRtR, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal σ),
            Matrix.diagonal_mul_diagonal, ← Matrix.mul_assoc]
          congr 2; ext i j; simp [sq]
    have hLtL_D : Lᵀ * L = D.V * Matrix.diagonal (fun l : Fin (min d k) ↦ D.s l ^ 2) * D.Vᵀ := by
      calc
        Lᵀ * L = D.V * (Matrix.diagonal D.s * ((D.Uᵀ * D.U) * (Matrix.diagonal D.s * D.Vᵀ))) := by
          rw [← hD_eval, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
            Matrix.diagonal_transpose]
          simp only [Matrix.mul_assoc]
        _ = D.V * Matrix.diagonal (fun l ↦ D.s l ^ 2) * D.Vᵀ := by
          rw [hDU, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal D.s),
            Matrix.diagonal_mul_diagonal, ← Matrix.mul_assoc]
          congr 2; ext l j; simp [sq]
    have heig : ∀ l : Fin (min d k),
        D.s l ^ 2 * (D.Vᵀ * V) l j = σ j ^ 2 * (D.Vᵀ * V) l j := by
      have hprod : D.Vᵀ * ((Lᵀ * L) * V) =
          Matrix.diagonal (fun l ↦ D.s l ^ 2) * (D.Vᵀ * V) := by
        calc
          D.Vᵀ * ((Lᵀ * L) * V)
              = (D.Vᵀ * D.V) * Matrix.diagonal (fun l ↦ D.s l ^ 2) * (D.Vᵀ * V) := by
                rw [hLtL_D]; simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun l ↦ D.s l ^ 2) * (D.Vᵀ * V) := by rw [hDV, Matrix.one_mul]
      have hprodR : (Lᵀ * L) * V = V * Matrix.diagonal (fun i ↦ σ i ^ 2) := by
        calc
          (Lᵀ * L) * V = V * Matrix.diagonal (fun i ↦ σ i ^ 2) * (Vᵀ * V) := by
            rw [hLtL_R]; simp only [Matrix.mul_assoc]
          _ = V * Matrix.diagonal (fun i ↦ σ i ^ 2) := by rw [hVtV, Matrix.mul_one]
      intro l
      have hentry := congrFun (congrFun hprod l) j
      rw [hprodR, ← Matrix.mul_assoc, Matrix.mul_diagonal, Matrix.diagonal_mul] at hentry
      exact hentry.symm.trans (mul_comm _ _)
    have harctan_eq : ∀ l : Fin (min d k),
        Real.arctan (D.s l) * (D.Vᵀ * V) l j = Real.arctan (σ j) * (D.Vᵀ * V) l j := by
      intro l
      by_cases hv0 : (D.Vᵀ * V) l j = 0
      · simp [hv0]
      · have hsq : D.s l ^ 2 = σ j ^ 2 := mul_right_cancel₀ hv0 (heig l)
        have hsl : D.s l = σ j := (sq_eq_sq₀ (hD_nn l) (hσ j)).mp hsq
        rw [hsl]
    have hLV : (L * V) r j = R r j * σ j := by
      have hLV_mat : L * V = R * Matrix.diagonal σ := by
        calc
          L * V = R * Matrix.diagonal σ * (Vᵀ * V) := by
            dsimp only [L]; rw [hL]; simp only [Matrix.mul_assoc]
          _ = R * Matrix.diagonal σ := by rw [hVtV, Matrix.mul_one]
      rw [hLV_mat, Matrix.mul_diagonal]
    have hLV_D : (L * V) r j = ∑ l : Fin (min d k), D.U r l * (D.s l * (D.Vᵀ * V) l j) := by
      calc
        (L * V) r j
            = (D.U * (Matrix.diagonal D.s * (D.Vᵀ * V))) r j := by
              rw [← hD_eval]; simp only [Matrix.mul_assoc]
        _ = ∑ l : Fin (min d k), D.U r l * (D.s l * (D.Vᵀ * V) l j) := by
              rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [Matrix.diagonal_mul]
    have hsum_R : ∑ l : Fin (min d k), D.U r l * (D.Vᵀ * V) l j = R r j := by
      have hmul : σ j * ∑ l : Fin (min d k), D.U r l * (D.Vᵀ * V) l j = σ j * R r j := by
        calc
          σ j * ∑ l : Fin (min d k), D.U r l * (D.Vᵀ * V) l j
              = ∑ l : Fin (min d k), D.U r l * (σ j * (D.Vᵀ * V) l j) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
          _ = ∑ l : Fin (min d k), D.U r l * (D.s l * (D.Vᵀ * V) l j) := by
                refine Finset.sum_congr rfl fun l _ ↦ ?_
                by_cases hv0 : (D.Vᵀ * V) l j = 0
                · simp [hv0]
                · have hsq : D.s l ^ 2 = σ j ^ 2 := mul_right_cancel₀ hv0 (heig l)
                  have hsl : D.s l = σ j := (sq_eq_sq₀ (hD_nn l) (hσ j)).mp hsq
                  rw [hsl]
          _ = (L * V) r j := hLV_D.symm
          _ = R r j * σ j := hLV
          _ = σ j * R r j := mul_comm _ _
      exact mul_left_cancel₀ hσ_pos.ne' hmul
    calc
      ((D.U * Matrix.diagonal (fun l ↦ Real.arctan (D.s l)) * D.Vᵀ) * V) r j
          = ∑ l : Fin (min d k), D.U r l * (Real.arctan (D.s l) * (D.Vᵀ * V) l j) := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_apply]
            refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [Matrix.diagonal_mul]
      _ = ∑ l : Fin (min d k), D.U r l * (Real.arctan (σ j) * (D.Vᵀ * V) l j) := by
            refine Finset.sum_congr rfl fun l _ ↦ by rw [harctan_eq l]
      _ = Real.arctan (σ j) * ∑ l : Fin (min d k), D.U r l * (D.Vᵀ * V) l j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
      _ = Real.arctan (σ j) * R r j := by rw [hsum_R]
      _ = (R * Matrix.diagonal (fun i ↦ Real.arctan (σ i))) r j := by
            rw [Matrix.mul_diagonal, mul_comm]

/-- In a Grassmann geodesic frame `W' * R = W * Q₁ * diag(cos θ) + U * diag(sin θ)` with
`θ_i < π / 2`, the Grassmann logarithm evaluates explicitly to `U * diag(θ) * Q₁ᵀ`. -/
theorem grassmannLog_eq_of_geodesic_frame {d k : ℕ}
    {W W' U : Matrix (Fin d) (Fin k) ℝ} {Q₁ R : Matrix (Fin k) (Fin k) ℝ}
    (hW : W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (hQ₁t : Q₁ᵀ * Q₁ = 1) (hQ₁ : Q₁ * Q₁ᵀ = 1)
    (hRt : Rᵀ * R = 1) (hR : R * Rᵀ = 1)
    (hWU : Wᵀ * U = 0)
    (hUtU : ∀ i j : Fin k,
      (Uᵀ * U) i j = if i = j ∧ 0 < Matrix.principalAngle W W' i then 1 else 0)
    (hframe : W' * R =
      W * Q₁ * Matrix.diagonal (fun i : Fin k ↦ Real.cos (Matrix.principalAngle W W' i)) +
      U * Matrix.diagonal (fun i : Fin k ↦ Real.sin (Matrix.principalAngle W W' i)))
    (hlt : ∀ i : Fin k, Matrix.principalAngle W W' i < Real.pi / 2) :
    grassmannLog W W' =
      U * Matrix.diagonal (fun i : Fin k ↦ Matrix.principalAngle W W' i) * Q₁ᵀ := by
  let θ : Fin k → ℝ := fun i ↦ Matrix.principalAngle W W' i
  have hθ_nn : ∀ i : Fin k, 0 ≤ θ i := fun i ↦ Matrix.principalAngle_nonneg W W' i
  have hcos_pos : ∀ i : Fin k, 0 < Real.cos (θ i) := fun i ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ_nn i, Real.pi_pos], hlt i⟩
  have hWtW : Wᵀ * W = 1 := Matrix.isOrthonormalCols_iff.mp hW
  have hWtW' : Wᵀ * W' = Q₁ * Matrix.diagonal (fun i ↦ Real.cos (θ i)) * Rᵀ := by
    have hmul : Wᵀ * (W' * R) = Q₁ * Matrix.diagonal (fun i ↦ Real.cos (θ i)) := by
      rw [hframe, Matrix.mul_add, ← Matrix.mul_assoc Wᵀ, ← Matrix.mul_assoc Wᵀ W, hWtW,
        Matrix.one_mul, ← Matrix.mul_assoc Wᵀ U, hWU, Matrix.zero_mul, add_zero]
    calc
      Wᵀ * W' = (Wᵀ * (W' * R)) * Rᵀ := by simp only [Matrix.mul_assoc, hR, Matrix.mul_one]
      _ = Q₁ * Matrix.diagonal (fun i ↦ Real.cos (θ i)) * Rᵀ := by rw [hmul]
  let invCos : Fin k → ℝ := fun i ↦ (Real.cos (θ i))⁻¹
  have hinv_gram : (Wᵀ * W') * (R * Matrix.diagonal invCos * Q₁ᵀ) = 1 := by
    rw [hWtW']
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Rᵀ R, hRt, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal (fun i ↦ Real.cos (θ i))),
      Matrix.diagonal_mul_diagonal]
    have hdiag1 : Matrix.diagonal (fun i : Fin k ↦ Real.cos (θ i) * invCos i) = 1 := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [invCos, mul_inv_cancel₀ (hcos_pos i).ne']
      · simp [hij]
    rw [hdiag1, Matrix.one_mul, hQ₁]
  have hinv_eq : (Wᵀ * W')⁻¹ = R * Matrix.diagonal invCos * Q₁ᵀ :=
    Matrix.inv_eq_right_inv hinv_gram
  have hW'R : W' = (W * Q₁ * Matrix.diagonal (fun i ↦ Real.cos (θ i)) +
      U * Matrix.diagonal (fun i ↦ Real.sin (θ i))) * Rᵀ := by
    calc
      W' = (W' * R) * Rᵀ := by rw [Matrix.mul_assoc, hR, Matrix.mul_one]
      _ = _ := by rw [hframe]
  have hL : W' * (Wᵀ * W')⁻¹ - W =
      U * Matrix.diagonal (fun i : Fin k ↦ Real.tan (θ i)) * Q₁ᵀ := by
    have h1 : W' * (Wᵀ * W')⁻¹ =
        W * Q₁ * Q₁ᵀ + U * Matrix.diagonal (fun i ↦ Real.tan (θ i)) * Q₁ᵀ := by
      rw [hinv_eq, hW'R]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Rᵀ R, hRt, Matrix.one_mul, Matrix.add_mul]
      congr 1
      · simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (Matrix.diagonal (fun i ↦ Real.cos (θ i))),
          Matrix.diagonal_mul_diagonal]
        have hdiag1 : Matrix.diagonal (fun i : Fin k ↦ Real.cos (θ i) * invCos i) = 1 := by
          ext i j; by_cases hij : i = j
          · subst hij; simp [invCos, mul_inv_cancel₀ (hcos_pos i).ne']
          · simp [hij]
        rw [hdiag1, Matrix.one_mul]
      · simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (Matrix.diagonal (fun i ↦ Real.sin (θ i))),
          Matrix.diagonal_mul_diagonal]
        congr 2; ext i; simp [invCos, Real.tan_eq_sin_div_cos, div_eq_mul_inv]
    rw [h1, Matrix.mul_assoc W Q₁ Q₁ᵀ, hQ₁, Matrix.mul_one, add_sub_cancel_left]
  let S_pos := {i : Fin k // 0 < θ i}
  let U_active : Matrix (Fin d) S_pos ℝ := Matrix.of fun l i ↦ U l i.1
  have hU_active : U_active.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩
    have h := hUtU i₁ i₂
    dsimp only [θ] at hi₁ hi₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at h
    simpa [U_active, hi₁, hi₂, Matrix.mul_apply, Matrix.one_apply, Subtype.mk.injEq] using h
  obtain ⟨U_compl, hU_compl, horth_act, _⟩ :=
    Matrix.exists_isOrthonormalCols_compl_of_fintype hU_active
  let S_zero := {i : Fin k // ¬ 0 < θ i}
  have hcard_zero : Fintype.card S_zero ≤ Fintype.card (Fin d) - Fintype.card S_pos := by
    have hsum_card : Fintype.card S_zero = Fintype.card (Fin k) - Fintype.card S_pos :=
      Fintype.card_subtype_compl (fun i : Fin k ↦ 0 < θ i)
    have hkd : Fintype.card (Fin k) ≤ Fintype.card (Fin d) := hW.card_le
    omega
  let e_zero : S_zero ↪ Fin (Fintype.card (Fin d) - Fintype.card S_pos) :=
    (Fintype.equivFin S_zero).toEmbedding.trans
      ⟨Fin.castLE hcard_zero, Fin.castLE_injective hcard_zero⟩
  let U_aug : Matrix (Fin d) (Fin k) ℝ := Matrix.of fun l i ↦
    if hi : 0 < θ i then U l i else U_compl l (e_zero ⟨i, hi⟩)
  have hU_aug_orth : U_augᵀ * U_aug = 1 := by
    ext i₁ i₂
    by_cases h1 : 0 < θ i₁ <;> by_cases h2 : 0 < θ i₂
    · have h := hUtU i₁ i₂
      have h1' : 0 < Matrix.principalAngle W W' i₁ := h1
      simp only [Matrix.mul_apply, Matrix.transpose_apply] at h
      simpa [U_aug, h1, h2, h1', Matrix.mul_apply, Matrix.one_apply] using h
    · have hne : i₁ ≠ i₂ := fun h ↦ h2 (h ▸ h1)
      have h := congrFun (congrFun horth_act ⟨i₁, h1⟩) (e_zero ⟨i₂, h2⟩)
      simpa [U_aug, U_active, h1, h2, hne, Matrix.mul_apply, Matrix.one_apply] using h
    · have hne : i₁ ≠ i₂ := fun h ↦ h1 (h ▸ h2)
      have h := congrFun (congrFun horth_act ⟨i₂, h2⟩) (e_zero ⟨i₁, h1⟩)
      have h' : ∑ l : Fin d, U_compl l (e_zero ⟨i₁, h1⟩) * U l i₂ = 0 := by
        simpa [U_active, Matrix.mul_apply, mul_comm] using h
      simpa [U_aug, h1, h2, hne, Matrix.mul_apply, Matrix.one_apply] using h'
    · have h := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hU_compl)
        (e_zero ⟨i₁, h1⟩)) (e_zero ⟨i₂, h2⟩)
      have hinj : e_zero ⟨i₁, h1⟩ = e_zero ⟨i₂, h2⟩ ↔ i₁ = i₂ := by
        rw [e_zero.injective.eq_iff, Subtype.mk.injEq]
      simpa [U_aug, h1, h2, hinj, Matrix.mul_apply, Matrix.one_apply] using h
  have htan_nn : ∀ i : Fin k, 0 ≤ Real.tan (θ i) := fun i ↦
    Real.tan_nonneg_of_nonneg_of_le_pi_div_two (hθ_nn i) (hlt i).le
  have hL_aug : W' * (Wᵀ * W')⁻¹ - W =
      U_aug * Matrix.diagonal (fun i : Fin k ↦ Real.tan (θ i)) * Q₁ᵀ := by
    rw [hL]
    congr 1; ext l i
    rw [Matrix.mul_diagonal, Matrix.mul_diagonal]
    by_cases hi : 0 < θ i
    · simp [U_aug, hi]
    · have hθ0 : θ i = 0 := le_antisymm (not_lt.mp hi) (hθ_nn i)
      simp [U_aug, hθ0]
  have hlog_aug := grassmannLog_eq_of_thin_svd hU_aug_orth hQ₁t hQ₁ htan_nn hL_aug
  rw [hlog_aug]
  congr 1; ext l i
  rw [Matrix.mul_diagonal, Matrix.mul_diagonal]
  by_cases hi : 0 < θ i
  · have haug : U_aug l i = U l i := by
      simp only [U_aug, Matrix.of_apply]
      exact dite_eq_left_iff.mpr fun hnot ↦ absurd hi hnot
    rw [haug]
    congr 1
    exact Real.arctan_tan (by linarith [hθ_nn i, Real.pi_pos]) (hlt i)
  · have hθ0 : θ i = 0 := le_antisymm (not_lt.mp hi) (hθ_nn i)
    have hθ0' : Matrix.principalAngle W W' i = 0 := hθ0
    simp [U_aug, hθ0, hθ0']

/-- In a Grassmann geodesic frame with `θ_i < π / 2`, `Wᵀ * grassmannLog W W' = 0` and
`‖grassmannLog W W'‖ = grassmannGeodesicDist W W'`. -/
theorem grassmannLog_properties_of_lt_pi_div_two {d k : ℕ}
    {W W' : Matrix (Fin d) (Fin k) ℝ}
    (hW : W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (hW' : W' ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (hlt : ∀ i : Fin k, Matrix.principalAngle W W' i < Real.pi / 2) :
    Wᵀ * grassmannLog W W' = 0 ∧
      ‖grassmannLog W W'‖ ^ 2 = Matrix.grassmannGeodesicDistSq W W' ∧
      ‖grassmannLog W W'‖ = Matrix.grassmannGeodesicDist W W' := by
  obtain ⟨Q₁, R, U, hQ₁t, hQ₁, hRt, hR, hWU, hUtU, hframe⟩ :=
    Matrix.exists_grassmann_geodesic_frame hW hW'
  let θ : Fin k → ℝ := fun i ↦ Matrix.principalAngle W W' i
  have hlog : grassmannLog W W' = U * Matrix.diagonal θ * Q₁ᵀ :=
    grassmannLog_eq_of_geodesic_frame hW hQ₁t hQ₁ hRt hR hWU hUtU hframe hlt
  have horth : Wᵀ * grassmannLog W W' = 0 := by
    rw [hlog, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hWU, Matrix.zero_mul, Matrix.zero_mul]
  have hnorm_sq : ‖grassmannLog W W'‖ ^ 2 = Matrix.grassmannGeodesicDistSq W W' := by
    rw [hlog, ← real_inner_self_eq_norm_sq]
    have htr : ⟪U * Matrix.diagonal θ * Q₁ᵀ, U * Matrix.diagonal θ * Q₁ᵀ⟫_ℝ =
        ((U * Matrix.diagonal θ * Q₁ᵀ)ᵀ * (U * Matrix.diagonal θ * Q₁ᵀ)).trace := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.frobenius_inner_eq_trace_conjTranspose_mul
          (U * Matrix.diagonal θ * Q₁ᵀ) (U * Matrix.diagonal θ * Q₁ᵀ)
    rw [htr, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose]
    have hdiag_UtU : Matrix.diagonal θ * (Uᵀ * U) * Matrix.diagonal θ =
        Matrix.diagonal (fun i : Fin k ↦ θ i ^ 2) := by
      ext i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, hUtU]
      by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq, true_and]
        by_cases hpos : 0 < θ i
        · have hpos' : 0 < Matrix.principalAngle W W' i := hpos
          simp [hpos', sq]
        · have hθ0 : θ i = 0 := le_antisymm (not_lt.mp hpos) (Matrix.principalAngle_nonneg W W' i)
          simp [hθ0]
      · simp [hij]
    have hassoc : Q₁ * (Matrix.diagonal θ * Uᵀ) * (U * Matrix.diagonal θ * Q₁ᵀ) =
        Q₁ * (Matrix.diagonal θ * (Uᵀ * U) * Matrix.diagonal θ * Q₁ᵀ) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, hdiag_UtU, Matrix.trace_mul_comm Q₁, Matrix.mul_assoc _ Q₁ᵀ Q₁, hQ₁t,
      Matrix.mul_one, Matrix.trace_diagonal, Matrix.grassmannGeodesicDistSq_fin]
  have hnorm : ‖grassmannLog W W'‖ = Matrix.grassmannGeodesicDist W W' := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Matrix.grassmannGeodesicDist_nonneg W W')).mp ?_
    rw [hnorm_sq, Matrix.sq_grassmannGeodesicDist]
  exact ⟨horth, hnorm_sq, hnorm⟩

end GrassmannLogarithm

/-! ### 4. GRASSIA Algorithm Trajectory and Incremental Recursion -/

section AlgorithmTrajectory

/-- Execution trace of Algorithm 1 (`GRASSIA`) for finite-sum leading-`k` eigenspace computation
with constant step size `η` and maximum component staleness `τ`. -/
structure GrassiaTrajectory (d k n : ℕ) (A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (η : ℝ) (τ : ℕ) where
  /-- Subspace iterate sequence `{W^t}_{t ≥ 0}`. -/
  W : ℕ → Matrix (Fin d) (Fin k) ℝ
  /-- Aggregated gradient direction sequence `{G^t}_{t ≥ 0}`. -/
  G : ℕ → Matrix (Fin d) (Fin k) ℝ
  /-- Cached component gradient table `{G_i^t}_{t ≥ 0, i ∈ Fin n}`. -/
  cacheG : ℕ → Fin n → Matrix (Fin d) (Fin k) ℝ
  /-- Staleness counters `{τ_i(t)}_{t ≥ 0, i ∈ Fin n}`. -/
  staleness : ℕ → Fin n → ℕ
  /-- Refreshed component subsets `{S_{t+1}}_{t ≥ 0}`. -/
  refreshed : ℕ → Finset (Fin n)
  /-- Initial point `W^0 ∈ St(d, k)`. -/
  init_mem : W 0 ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k)
  /-- Initial gradient cache `G_i^0 = grad F_i(W^0)`. -/
  init_cache : ∀ i : Fin n, cacheG 0 i = compRiemGrad (A_comp i) (W 0)
  /-- Initial staleness `τ_i(0) = 0`. -/
  init_staleness : ∀ i : Fin n, staleness 0 i = 0
  /-- Aggregated gradient `G^t = (1 / n) ∑_{i=0}^{n-1} G_i^t`. -/
  agg_eq : ∀ t : ℕ, G t = ((n : ℝ)⁻¹) • ∑ i : Fin n, cacheG t i
  /-- Extrinsic polar update `W^{t+1} = Polar(W^t - η G^t)`. -/
  step_W : ∀ t : ℕ, W (t + 1) = Matrix.stiefelPolarFactor (W t - η • G t)
  /-- At each iteration `t + 1`, the refreshed subset `S_{t+1}` is nonempty. -/
  refreshed_nonempty : ∀ t : ℕ, (refreshed (t + 1)).Nonempty
  /-- Causal staleness bound `τ_i(t) ≤ t`. -/
  staleness_le_time : ∀ (t : ℕ) (i : Fin n), staleness t i ≤ t
  /-- Bounded-delay condition (Assumption 2): `τ_i(t) ≤ τ`. -/
  staleness_le_tau : ∀ (t : ℕ) (i : Fin n), staleness t i ≤ τ
  /-- Cached gradient identity `G_i^t = grad F_i(W^{t - τ_i(t)})`. -/
  cache_eq : ∀ (t : ℕ) (i : Fin n),
    cacheG t i = compRiemGrad (A_comp i) (W (t - staleness t i))
  /-- Unrefreshed staleness increment `τ_i(t + 1) = τ_i(t) + 1` for `i ∉ S_{t+1}`. -/
  staleness_unrefreshed : ∀ (t : ℕ) (i : Fin n),
    i ∉ refreshed (t + 1) → staleness (t + 1) i = staleness t i + 1

/-- Unrefreshed entries retain their cached gradients: `G_i^{t+1} = G_i^t` for `i ∉ S_{t+1}`. -/
theorem GrassiaTrajectory.cache_unrefreshed {d k n τ : ℕ}
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ} {η : ℝ}
    (traj : GrassiaTrajectory d k n A_comp η τ) (t : ℕ) {i : Fin n}
    (hi : i ∉ traj.refreshed (t + 1)) :
    traj.cacheG (t + 1) i = traj.cacheG t i := by
  rw [traj.cache_eq (t + 1) i, traj.staleness_unrefreshed t i hi, traj.cache_eq t i]
  have hsub : t + 1 - (traj.staleness t i + 1) = t - traj.staleness t i := by omega
  rw [hsub]

/-- **Incremental aggregate recursion**:
`G^{t+1} = G^t + (1 / n) ∑_{i ∈ S_{t+1}} (grad F_i(W^{t+1 - τ_i(t+1)}) - G_i^t)`. -/
theorem GrassiaTrajectory.agg_recursion {d k n τ : ℕ}
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ} {η : ℝ}
    (traj : GrassiaTrajectory d k n A_comp η τ) (t : ℕ) :
    traj.G (t + 1) = traj.G t + ((n : ℝ)⁻¹) • ∑ i ∈ traj.refreshed (t + 1),
      (compRiemGrad (A_comp i) (traj.W (t + 1 - traj.staleness (t + 1) i)) - traj.cacheG t i) := by
  rw [traj.agg_eq (t + 1), traj.agg_eq t, ← smul_add]
  congr 1
  have hsplit : ∑ i : Fin n, traj.cacheG (t + 1) i =
      ∑ i ∈ traj.refreshed (t + 1), traj.cacheG (t + 1) i +
        ∑ i ∈ (traj.refreshed (t + 1))ᶜ, traj.cacheG (t + 1) i :=
    (Finset.sum_add_sum_compl (traj.refreshed (t + 1)) (traj.cacheG (t + 1))).symm
  have hsplit_t : ∑ i : Fin n, traj.cacheG t i =
      ∑ i ∈ traj.refreshed (t + 1), traj.cacheG t i +
        ∑ i ∈ (traj.refreshed (t + 1))ᶜ, traj.cacheG t i :=
    (Finset.sum_add_sum_compl (traj.refreshed (t + 1)) (traj.cacheG t)).symm
  have hcompl : ∑ i ∈ (traj.refreshed (t + 1))ᶜ, traj.cacheG (t + 1) i =
      ∑ i ∈ (traj.refreshed (t + 1))ᶜ, traj.cacheG t i :=
    Finset.sum_congr rfl fun i hi ↦ traj.cache_unrefreshed t (Finset.mem_compl.mp hi)
  rw [hsplit, hsplit_t, hcompl, Finset.sum_sub_distrib]
  have href : ∑ i ∈ traj.refreshed (t + 1), traj.cacheG (t + 1) i =
      ∑ i ∈ traj.refreshed (t + 1),
        compRiemGrad (A_comp i) (traj.W (t + 1 - traj.staleness (t + 1) i)) :=
    Finset.sum_congr rfl fun i _ ↦ traj.cache_eq (t + 1) i
  rw [href]
  abel

private noncomputable def buildGrassiaW {d k n : ℕ}
    (A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ) (η : ℝ)
    (W₀ : Matrix (Fin d) (Fin k) ℝ) (stal : ℕ → Fin n → ℕ) :
    ℕ → Matrix (Fin d) (Fin k) ℝ
  | 0 => W₀
  | t + 1 => Matrix.stiefelPolarFactor
      (buildGrassiaW A_comp η W₀ stal t - η • (((n : ℝ)⁻¹) • ∑ i : Fin n,
        compRiemGrad (A_comp i) (buildGrassiaW A_comp η W₀ stal (t - stal t i))))
termination_by t => t
decreasing_by all_goals omega

/-- Constructive existence of a `GrassiaTrajectory` for any initial point `W₀ ∈ St(d, k)`, any
sequence of nonempty refreshed subsets `S`, and any arrival stalenesses bounded by `min (t + 1) τ`,
provided no component remains unrefreshed once its staleness reaches `τ`. -/
theorem exists_grassiaTrajectory {d k n τ : ℕ}
    (A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ) (η : ℝ)
    {W₀ : Matrix (Fin d) (Fin k) ℝ} (hW₀ : W₀ ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (S : ℕ → Finset (Fin n)) (hS : ∀ t : ℕ, (S (t + 1)).Nonempty)
    (τ_arr : ℕ → Fin n → ℕ)
    (hτ_time : ∀ (t : ℕ) (i : Fin n), i ∈ S (t + 1) → τ_arr (t + 1) i ≤ t + 1)
    (hτ_bound : ∀ (t : ℕ) (i : Fin n), i ∈ S (t + 1) → τ_arr (t + 1) i ≤ τ)
    (h_no_starve : ∀ (t : ℕ) (i : Fin n),
      (Nat.rec (fun _ ↦ 0) (fun s prev j ↦ if j ∈ S (s + 1) then τ_arr (s + 1) j else prev j + 1)
        t i) = τ → i ∈ S (t + 1)) :
    ∃ traj : GrassiaTrajectory d k n A_comp η τ, traj.W 0 = W₀ := by
  let stal : ℕ → Fin n → ℕ := fun t ↦
    Nat.rec (fun _ ↦ 0) (fun s prev j ↦ if j ∈ S (s + 1) then τ_arr (s + 1) j else prev j + 1) t
  let W_seq : ℕ → Matrix (Fin d) (Fin k) ℝ := buildGrassiaW A_comp η W₀ stal
  let cache : ℕ → Fin n → Matrix (Fin d) (Fin k) ℝ := fun t i ↦
    compRiemGrad (A_comp i) (W_seq (t - stal t i))
  let G_seq : ℕ → Matrix (Fin d) (Fin k) ℝ := fun t ↦ ((n : ℝ)⁻¹) • ∑ i : Fin n, cache t i
  have hstal_time : ∀ (t : ℕ) (i : Fin n), stal t i ≤ t := by
    intro t
    induction t with
    | zero => intro i; exact Nat.zero_le 0
    | succ t ih =>
      intro i
      change (if i ∈ S (t + 1) then τ_arr (t + 1) i else stal t i + 1) ≤ t + 1
      split_ifs with hi
      · exact hτ_time t i hi
      · have := ih i; omega
  have hstal_tau : ∀ (t : ℕ) (i : Fin n), stal t i ≤ τ := by
    intro t
    induction t with
    | zero => intro i; exact Nat.zero_le τ
    | succ t ih =>
      intro i
      change (if i ∈ S (t + 1) then τ_arr (t + 1) i else stal t i + 1) ≤ τ
      split_ifs with hi
      · exact hτ_bound t i hi
      · have hlt : stal t i < τ := lt_of_le_of_ne (ih i) fun heq ↦ hi (h_no_starve t i heq)
        omega
  have hW0_eq : W_seq 0 = W₀ := by simp [W_seq, buildGrassiaW]
  refine ⟨{
    W := W_seq
    G := G_seq
    cacheG := cache
    staleness := stal
    refreshed := S
    init_mem := hW0_eq.symm ▸ hW₀
    init_cache := fun i ↦ by simp [cache, stal, W_seq, buildGrassiaW]
    init_staleness := fun i ↦ rfl
    agg_eq := fun t ↦ rfl
    step_W := fun t ↦ by simp [W_seq, G_seq, cache, buildGrassiaW]
    refreshed_nonempty := hS
    staleness_le_time := hstal_time
    staleness_le_tau := hstal_tau
    cache_eq := fun t i ↦ rfl
    staleness_unrefreshed := fun t i hi ↦ by
      change (if i ∈ S (t + 1) then τ_arr (t + 1) i else stal t i + 1) = stal t i + 1
      simp [hi]
  }, hW0_eq⟩

/-- Constructive existence of a synchronous (`τ = 0`) `GrassiaTrajectory` for any `n ≥ 1` and
`W₀ ∈ St(d, k)`. -/
theorem exists_synchronous_grassiaTrajectory {d k n : ℕ} [NeZero n]
    (A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ) (η : ℝ)
    {W₀ : Matrix (Fin d) (Fin k) ℝ} (hW₀ : W₀ ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k)) :
    ∃ traj : GrassiaTrajectory d k n A_comp η 0, traj.W 0 = W₀ :=
  exists_grassiaTrajectory A_comp η hW₀ (fun _ ↦ Finset.univ)
    (fun _ ↦ Finset.univ_nonempty) (fun _ _ ↦ 0)
    (fun _ _ _ ↦ Nat.zero_le _) (fun _ _ _ ↦ le_rfl)
    (fun _ i _ ↦ Finset.mem_univ i)

end AlgorithmTrajectory

/-! ### 5. Step-Size Bounds and Lyapunov Basin Constants -/

section StepsizeAndBasinConstants

/-- Polar-logarithm quadratic remainder constant `C_po = 2 + 4 √k / 3`. -/
noncomputable def cPo (k : ℕ) : ℝ :=
  2 + 4 * Real.sqrt k / 3

/-- Definitional expansion of `cPo`. -/
theorem cPo_def (k : ℕ) : cPo k = 2 + 4 * Real.sqrt k / 3 := rfl

/-- Positivity of `cPo k`: `2 ≤ cPo k` and `0 < cPo k`. -/
theorem two_le_cPo (k : ℕ) : 2 ≤ cPo k := by
  rw [cPo_def]
  linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Real.sqrt_nonneg k))
    (by norm_num : (0 : ℝ) ≤ 3)]

/-- Base one-step descent stepsize bound
`η_0 = min { 1 / (2 ν_avg), 1 / (8 ν (C_po √k + 4)) }`. -/
noncomputable def etaZero (ν ν_avg : ℝ) (k : ℕ) : ℝ :=
  min (1 / (2 * ν_avg)) (1 / (8 * ν * (cPo k * Real.sqrt k + 4)))

/-- Definitional expansion of `etaZero`. -/
theorem etaZero_def (ν ν_avg : ℝ) (k : ℕ) :
    etaZero ν ν_avg k = min (1 / (2 * ν_avg)) (1 / (8 * ν * (cPo k * Real.sqrt k + 4))) := rfl

/-- Angular basin movement coefficient `B_{k, α} = 17 / 8 + 2 C_po √k α`. -/
noncomputable def basinB (k : ℕ) (α : ℝ) : ℝ :=
  17 / 8 + 2 * cPo k * Real.sqrt k * α

/-- Definitional expansion of `basinB`. -/
theorem basinB_def (k : ℕ) (α : ℝ) :
    basinB k α = 17 / 8 + 2 * cPo k * Real.sqrt k * α := rfl

/-- Angular basin delay-coupling coefficient `A_{δ, α} = 9 π² tan α / (δ α)`. -/
noncomputable def basinA (δ α : ℝ) : ℝ :=
  9 * Real.pi ^ 2 * Real.tan α / (δ * α)

/-- Definitional expansion of `basinA`. -/
theorem basinA_def (δ α : ℝ) :
    basinA δ α = 9 * Real.pi ^ 2 * Real.tan α / (δ * α) := rfl

/-- Angular basin ratio `R_{ζ, α} = (α² - ζ²) / (ν ζ²)`. -/
noncomputable def basinR (ν ζ α : ℝ) : ℝ :=
  (α ^ 2 - ζ ^ 2) / (ν * ζ ^ 2)

/-- Definitional expansion of `basinR`. -/
theorem basinR_def (ν ζ α : ℝ) :
    basinR ν ζ α = (α ^ 2 - ζ ^ 2) / (ν * ζ ^ 2) := rfl

/-- Real-valued compatibility stepsize `η_comp(ζ, α)` in the positive initial radius regime
`0 < ζ`. -/
noncomputable def etaCompPos (ν ν_avg δ : ℝ) (k τ : ℕ) (ζ α : ℝ) : ℝ :=
  if τ = 0 then
    basinR ν ζ α / (4 * basinB k α)
  else
    min (basinR ν ζ α / (4 * basinB k α))
      ((1 / (ν_avg * τ)) * Real.sqrt (basinR ν ζ α / (4 * basinA δ α + 576 * basinR ν ζ α)))

/-- Definitional expansion of `etaCompPos`. -/
theorem etaCompPos_def (ν ν_avg δ : ℝ) (k τ : ℕ) (ζ α : ℝ) :
    etaCompPos ν ν_avg δ k τ ζ α =
      if τ = 0 then
        basinR ν ζ α / (4 * basinB k α)
      else
        min (basinR ν ζ α / (4 * basinB k α))
          ((1 / (ν_avg * τ)) * Real.sqrt (basinR ν ζ α / (4 * basinA δ α + 576 * basinR ν ζ α))) :=
  rfl

/-- Compatibility stepsize condition `η ≤ η_comp(ζ, α)` covering both `ζ = 0` (`η_comp = +∞`) and
`ζ > 0` (`τ = 0` and `τ ≥ 1`). -/
def AdmissibleEtaComp (ν ν_avg δ : ℝ) (k τ : ℕ) (ζ α η : ℝ) : Prop :=
  ζ = 0 ∨ η ≤ etaCompPos ν ν_avg δ k τ ζ α

/-- Definitional expansion of `AdmissibleEtaComp`. -/
theorem admissibleEtaComp_def (ν ν_avg δ : ℝ) (k τ : ℕ) (ζ α η : ℝ) :
    AdmissibleEtaComp ν ν_avg δ k τ ζ α η ↔ ζ = 0 ∨ η ≤ etaCompPos ν ν_avg δ k τ ζ α :=
  Iff.rfl

/-- Sharper local stepsize bound
`η_loc = min { η_0, 1 / (24 ν_avg (τ + 1)), 1 / (δ (τ + 1)) }`. -/
noncomputable def etaLoc (ν ν_avg δ : ℝ) (k τ : ℕ) : ℝ :=
  min (etaZero ν ν_avg k) (min (1 / (24 * ν_avg * (τ + 1))) (1 / (δ * (τ + 1))))

/-- Definitional expansion of `etaLoc`. -/
theorem etaLoc_def (ν ν_avg δ : ℝ) (k τ : ℕ) :
    etaLoc ν ν_avg δ k τ =
      min (etaZero ν ν_avg k) (min (1 / (24 * ν_avg * (τ + 1))) (1 / (δ * (τ + 1)))) := rfl

end StepsizeAndBasinConstants

end Papers.arxiv_2608_04406
