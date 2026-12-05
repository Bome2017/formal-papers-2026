module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Padovan, "Non-Intrusive Balancing
   for Data-Driven Model Reduction with Oblique Projections", arXiv:2610.15219 (v1),
   https://arxiv.org/abs/2610.15219. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import PaperLib.Analysis.ODE.Observability
public import Papers.arxiv_2610_15219.ObliqueProjectors

import PaperLib.Analysis.Matrix.Cholesky
import PaperLib.Analysis.Matrix.UnitarySVD
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Linear LTI Gramians, Projected Observability, and Balanced Factors

Formalizes the linear time-invariant Gramians, forward-output Gramian compression, Cholesky
factorization, and balanced factor transformations of Subsection 2.1.1 of Padovan (2026,
`arXiv:2610.15219v1`):

* Infinite-horizon reachability Gramian `linearReachabilityGramian` (`eq:linear_WR`) and its
  sum-of-impulse-responses integral identity.
* Infinite-horizon observability Gramian `linearObservabilityGramian`, forward output Gram matrix
  `outputGramian` (`L410`) with `G = X₀ᵀ W_O X₀`, and projected observability Gramian
  `projObservabilityGramian` (`eq:linear_WO`) with `W̃_O = ℙ_{X₀} W_O ℙ_{X₀}` and Cholesky factor
  `Ỹ = X₀ (X₀ᵀ X₀)⁻¹ L`.
* Factorized balanced transformation `balancedPhi = X V_r Σ_r⁻¹/²` and
  `balancedPsi = Y U_r Σ_r⁻¹/²` (`eq:PhiPsi`), biorthogonality `Ψᵀ Φ = I_r`, simultaneous Gramian
  diagonalization `Ψᵀ W_R Ψ = Σ_r` and `Φᵀ W_O Φ = Σ_r`, and invariance of Hankel singular values
  under equal-Gramian factorizations `Y₁ Y₁ᵀ = Y₂ Y₂ᵀ`.

## Main declarations

* `Papers.«arxiv-2610.15219».linearReachabilityGramian`,
  `Papers.«arxiv-2610.15219».linearReachabilityGramian_eq_sum_integral_vecMulVec`.
* `Papers.«arxiv-2610.15219».linearObservabilityGramian`,
  `Papers.«arxiv-2610.15219».outputGramian`,
  `Papers.«arxiv-2610.15219».outputGramian_eq_transpose_mul`,
  `Papers.«arxiv-2610.15219».projObservabilityGramian`,
  `Papers.«arxiv-2610.15219».projObservabilityGramian_eq_orthProj`,
  `Papers.«arxiv-2610.15219».exists_cholesky_projObservability_factor`.
* `Papers.«arxiv-2610.15219».topColumns`, `Papers.«arxiv-2610.15219».balancedPhi`,
  `Papers.«arxiv-2610.15219».balancedPsi`,
  `Papers.«arxiv-2610.15219».balancedPsi_transpose_mul_balancedPhi`,
  `Papers.«arxiv-2610.15219».balancedPsi_transpose_mul_gramian_mul_balancedPsi`,
  `Papers.«arxiv-2610.15219».balancedPhi_transpose_mul_gramian_mul_balancedPhi`,
  `Papers.«arxiv-2610.15219».singularValue_hankel_eq_of_mul_transpose_eq`.

## Source correspondence

* `manuscript.tex`:
  - Equations `\eqref{eq:linear_WR}`, `\eqref{eq:linear_WO}`, `\eqref{eq:PhiPsi}` (`L396–430`)
-/

public section

namespace Papers.arxiv_2610_15219

open Filter MeasureTheory Topology
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

variable {n m p l : ℕ}

private lemma mul_toEuclideanLin_apply' {l m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

/-- Infinite-horizon linear reachability Gramian `W_R = ∫₀^∞ exp(t A) B Bᵀ exp(t Aᵀ) dt`
(`eq:linear_WR`), defined directly via `Matrix.infiniteControllabilityGramian`. -/
noncomputable def linearReachabilityGramian (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.infiniteControllabilityGramian A B

/-- Definitional expansion of `linearReachabilityGramian`. -/
theorem linearReachabilityGramian_def (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    linearReachabilityGramian A B = Matrix.infiniteControllabilityGramian A B := by rfl

/-- Infinite-horizon linear observability Gramian `W_O = ∫₀^∞ exp(t Aᵀ) Cᵀ C exp(t A) dt`
(`eq:linear_WO` underbrace), realized via `Matrix.infiniteControllabilityGramian Aᵀ Cᵀ`. -/
noncomputable def linearObservabilityGramian (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.infiniteControllabilityGramian Aᵀ Cᵀ

/-- Definitional expansion of `linearObservabilityGramian`. -/
theorem linearObservabilityGramian_def (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    linearObservabilityGramian A C = Matrix.infiniteControllabilityGramian Aᵀ Cᵀ := by rfl

/-- Output Gram matrix `G_{i,j} = ∫₀^∞ y^{(i)}(t)ᵀ y^{(j)}(t) dt` for linear output responses
`y^{(j)}(t) = C exp(t A) x₀^{(j)}` (`L410`). -/
noncomputable def outputGramian (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (X₀ : Matrix (Fin n) (Fin l) ℝ) :
    Matrix (Fin l) (Fin l) ℝ :=
  Matrix.of fun i j ↦
    ∫ t in Set.Ici (0 : ℝ),
      (C *ᵥ (NormedSpace.exp (t • A) *ᵥ fun r ↦ X₀ r i)) ⬝ᵥ
        (C *ᵥ (NormedSpace.exp (t • A) *ᵥ fun r ↦ X₀ r j))

/-- Definitional expansion of `outputGramian`. -/
theorem outputGramian_def (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (X₀ : Matrix (Fin n) (Fin l) ℝ) :
    outputGramian A C X₀ = Matrix.of fun i j ↦
      ∫ t in Set.Ici (0 : ℝ),
        (C *ᵥ (NormedSpace.exp (t • A) *ᵥ fun r ↦ X₀ r i)) ⬝ᵥ
          (C *ᵥ (NormedSpace.exp (t • A) *ᵥ fun r ↦ X₀ r j)) := by rfl

/-- The projected linear observability Gramian
`W̃_O = X₀ (X₀ᵀ X₀)⁻¹ G (X₀ᵀ X₀)⁻¹ X₀ᵀ` (`eq:linear_WO`). -/
noncomputable def projObservabilityGramian (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (X₀ : Matrix (Fin n) (Fin l) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  X₀ * (X₀ᵀ * X₀)⁻¹ * outputGramian A C X₀ * (X₀ᵀ * X₀)⁻¹ * X₀ᵀ

/-- Definitional expansion of `projObservabilityGramian`. -/
theorem projObservabilityGramian_def (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (X₀ : Matrix (Fin n) (Fin l) ℝ) :
    projObservabilityGramian A C X₀ =
      X₀ * (X₀ᵀ * X₀)⁻¹ * outputGramian A C X₀ * (X₀ᵀ * X₀)⁻¹ * X₀ᵀ := by rfl

/-- **Impulse-response representation (`eq:linear_WR`)**: for Hurwitz-stable `A`,
`W_R` equals `∑ j, ∫₀^∞ x^{(j)}(t) x^{(j)}(t)ᵀ dt` where `x^{(j)}(t) = exp(t A) B_j`. -/
theorem linearReachabilityGramian_eq_sum_integral_vecMulVec {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHurwitzStable) (B : Matrix (Fin n) (Fin m) ℝ) :
    linearReachabilityGramian A B =
      ∑ j : Fin m, ∫ t in Set.Ici (0 : ℝ),
        Matrix.vecMulVec (NormedSpace.exp (t • A) *ᵥ fun r ↦ B r j)
          (NormedSpace.exp (t • A) *ᵥ fun r ↦ B r j) := by
  classical
  let Bcol (j : Fin m) : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun r _ ↦ B r j
  have hBB_col : ∀ (j : Fin m) (x y : Fin n),
      (Bcol j * (Bcol j)ᵀ) x y = B x j * B y j := fun j x y ↦ by
    simp [Bcol, Matrix.mul_apply]
  have hcol_eq : ∀ (j : Fin m) (t : ℝ),
      NormedSpace.exp (t • A) * (Bcol j * (Bcol j)ᵀ) * NormedSpace.exp (t • Aᵀ) =
        Matrix.vecMulVec (NormedSpace.exp (t • A) *ᵥ fun r ↦ B r j)
          (NormedSpace.exp (t • A) *ᵥ fun r ↦ B r j) := fun j t ↦ by
    let E : Matrix (Fin n) (Fin n) ℝ := NormedSpace.exp (t • A)
    have hET : NormedSpace.exp (t • Aᵀ) = Eᵀ := by
      rw [← Matrix.transpose_smul, Matrix.exp_transpose]
    rw [hET, ← Matrix.ext_iff]
    intro a b
    rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, Matrix.mulVec,
      dotProduct, dotProduct]
    have hinner : ∀ x : Fin n,
        ((Bcol j * (Bcol j)ᵀ) * Eᵀ) x b = B x j * ∑ y : Fin n, E b y * B y j := fun x ↦ by
      rw [Matrix.mul_apply]
      calc ∑ y : Fin n, (Bcol j * (Bcol j)ᵀ) x y * Eᵀ y b
          = ∑ y : Fin n, (B x j * B y j) * E b y :=
            Finset.sum_congr rfl fun y _ ↦ by rw [hBB_col j x y, Matrix.transpose_apply]
        _ = ∑ y : Fin n, B x j * (E b y * B y j) := Finset.sum_congr rfl fun y _ ↦ by ring
        _ = B x j * ∑ y : Fin n, E b y * B y j := (Finset.mul_sum _ _ _).symm
    calc ∑ x : Fin n, E a x * ((Bcol j * (Bcol j)ᵀ) * Eᵀ) x b
        = ∑ x : Fin n, (E a x * B x j) * ∑ y : Fin n, E b y * B y j :=
          Finset.sum_congr rfl fun x _ ↦ by rw [hinner x, mul_assoc]
      _ = (∑ x : Fin n, E a x * B x j) * ∑ y : Fin n, E b y * B y j :=
          (Finset.sum_mul _ _ _).symm
  have hcol_int : ∀ j : Fin m, IntegrableOn (fun t : ℝ ↦
      Matrix.vecMulVec (NormedSpace.exp (t • A) *ᵥ fun r ↦ B r j)
        (NormedSpace.exp (t • A) *ᵥ fun r ↦ B r j)) (Set.Ici (0 : ℝ)) := fun j ↦ by
    have h1 := hA.integrableOn_exp_smul_mul_exp_smul_transpose (Bcol j * (Bcol j)ᵀ)
    exact h1.congr_fun (fun t _ ↦ hcol_eq j t) measurableSet_Ici
  have hsum_fn : (fun t : ℝ ↦ NormedSpace.exp (t • A) * (B * Bᵀ) * NormedSpace.exp (t • Aᵀ)) =
      fun t : ℝ ↦ ∑ j : Fin m,
        Matrix.vecMulVec (NormedSpace.exp (t • A) *ᵥ fun r ↦ B r j)
          (NormedSpace.exp (t • A) *ᵥ fun r ↦ B r j) := by
    funext t
    have hBB : B * Bᵀ = ∑ j : Fin m, Bcol j * (Bcol j)ᵀ := by
      rw [← Matrix.ext_iff]
      intro a b
      simp [Bcol, Matrix.mul_apply, Matrix.sum_apply]
    rw [hBB, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ hcol_eq j t
  rw [linearReachabilityGramian_def, Matrix.infiniteControllabilityGramian_def, hsum_fn]
  exact integral_finsetSum Finset.univ fun j _ ↦ hcol_int j

/-- **Integral representation of the observability Gramian (`eq:linear_WO`)**:
`linearObservabilityGramian A C = ∫₀^∞ exp(t Aᵀ) Cᵀ C exp(t A) dt`. -/
theorem linearObservabilityGramian_eq_integral (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    linearObservabilityGramian A C =
      ∫ t in Set.Ici (0 : ℝ),
        NormedSpace.exp (t • Aᵀ) * (Cᵀ * C) * NormedSpace.exp (t • A) := by
  rw [linearObservabilityGramian_def, Matrix.infiniteControllabilityGramian_def,
    Matrix.transpose_transpose, Matrix.transpose_transpose]

/-- Symmetry of `linearObservabilityGramian`. -/
theorem isSymm_linearObservabilityGramian (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    (linearObservabilityGramian A C).IsSymm :=
  Matrix.isSymm_infiniteControllabilityGramian Aᵀ Cᵀ

/-- Positive semidefiniteness of `linearObservabilityGramian`. -/
theorem posSemidef_linearObservabilityGramian (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    (linearObservabilityGramian A C).PosSemidef :=
  Matrix.posSemidef_infiniteControllabilityGramian Aᵀ Cᵀ

private lemma transpose_mul_mul_apply_col {n l : ℕ} (X₀ : Matrix (Fin n) (Fin l) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (i₀ j₀ : Fin l) :
    (X₀ᵀ * M * X₀) i₀ j₀ = (fun r ↦ X₀ r i₀) ⬝ᵥ (M *ᵥ fun r ↦ X₀ r j₀) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp_rw [Matrix.transpose_apply, Matrix.mul_apply]
  rfl

/-- **Compressed observability Gram matrix identity (`L410`)**: for Hurwitz-stable `A`,
`outputGramian A C X₀ = X₀ᵀ * linearObservabilityGramian A C * X₀`. -/
theorem outputGramian_eq_transpose_mul {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHurwitzStable)
    (C : Matrix (Fin p) (Fin n) ℝ) (X₀ : Matrix (Fin n) (Fin l) ℝ) :
    outputGramian A C X₀ = X₀ᵀ * linearObservabilityGramian A C * X₀ := by
  classical
  have hint := hA.transpose.integrableOn_exp_smul_mul_exp_smul_transpose (Cᵀ * Cᵀᵀ)
  simp only [Matrix.transpose_transpose] at hint
  rw [← Matrix.ext_iff]
  intro i₀ j₀
  rw [outputGramian_def, Matrix.of_apply]
  let xi : Fin n → ℝ := fun r ↦ X₀ r i₀
  let xj : Fin n → ℝ := fun r ↦ X₀ r j₀
  let Lij : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ xi ⬝ᵥ (M *ᵥ xj)
      map_add' := fun M N ↦ by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul]
      cont := continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const) }
  have hRHS : (X₀ᵀ * linearObservabilityGramian A C * X₀) i₀ j₀ =
      Lij (linearObservabilityGramian A C) :=
    transpose_mul_mul_apply_col X₀ (linearObservabilityGramian A C) i₀ j₀
  rw [hRHS, linearObservabilityGramian_eq_integral, ← Lij.integral_comp_comm hint]
  refine setIntegral_congr_fun measurableSet_Ici fun t _ ↦ ?_
  change (C *ᵥ (NormedSpace.exp (t • A) *ᵥ xi)) ⬝ᵥ (C *ᵥ (NormedSpace.exp (t • A) *ᵥ xj)) =
    xi ⬝ᵥ ((NormedSpace.exp (t • Aᵀ) * (Cᵀ * C) * NormedSpace.exp (t • A)) *ᵥ xj)
  have hT : (NormedSpace.exp (t • A))ᵀ = NormedSpace.exp (t • Aᵀ) := by
    rw [← Matrix.exp_transpose, Matrix.transpose_smul]
  symm
  rw [← hT]
  simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]

/-- **Projected linear observability Gramian (`eq:linear_WO`)**: for Hurwitz-stable `A` and
full-column-rank `X₀`, `projObservabilityGramian A C X₀ = ℙ_{X₀} W_O ℙ_{X₀}`. -/
theorem projObservabilityGramian_eq_orthProj {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHurwitzStable)
    (C : Matrix (Fin p) (Fin n) ℝ) {X₀ : Matrix (Fin n) (Fin l) ℝ}
    (hX₀ : Function.Injective X₀.mulVec) :
    projObservabilityGramian A C X₀ =
      orthProjRange X₀ * linearObservabilityGramian A C * orthProjRange X₀ := by
  rw [projObservabilityGramian_def, outputGramian_eq_transpose_mul hA C X₀,
    orthProjRange_eq_of_mulVec_injective hX₀]
  simp only [Matrix.mul_assoc]

/-- **Cholesky factorization of the compressed observability Gramian (`L420`)**: for any
positive semidefinite observability Gramian `W_O` and full-column-rank `X₀`, there exists a
lower triangular matrix `L` with nonnegative diagonal such that `X₀ᵀ W_O X₀ = L Lᵀ`, and
setting `Ỹ = X₀ (X₀ᵀ X₀)⁻¹ L` yields `Ỹ Ỹᵀ = ℙ_{X₀} W_O ℙ_{X₀}`. -/
theorem exists_cholesky_projObservability_factor {W_O : Matrix (Fin n) (Fin n) ℝ}
    (hWO : W_O.PosSemidef) {X₀ : Matrix (Fin n) (Fin l) ℝ}
    (hX₀ : Function.Injective X₀.mulVec) :
    ∃ L : Matrix (Fin l) (Fin l) ℝ,
      L.IsLowerTriangular ∧ (∀ i, 0 ≤ L i i) ∧
      X₀ᵀ * W_O * X₀ = L * Lᵀ ∧
      (X₀ * (X₀ᵀ * X₀)⁻¹ * L) * (X₀ * (X₀ᵀ * X₀)⁻¹ * L)ᵀ =
        orthProjRange X₀ * W_O * orthProjRange X₀ := by
  have hG : (X₀ᵀ * W_O * X₀).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      hWO.conjTranspose_mul_mul_same X₀
  obtain ⟨L, hLtri, hLdiag, hG_eq⟩ := hG.exists_isLowerTriangular_mul_transpose_self
  refine ⟨L, hLtri, hLdiag, hG_eq, ?_⟩
  rw [orthProjRange_eq_of_mulVec_injective hX₀]
  have hsymm : ((X₀ᵀ * X₀)⁻¹)ᵀ = (X₀ᵀ * X₀)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  calc (X₀ * (X₀ᵀ * X₀)⁻¹ * L) * (X₀ * (X₀ᵀ * X₀)⁻¹ * L)ᵀ
      = X₀ * (X₀ᵀ * X₀)⁻¹ * (L * Lᵀ) * ((X₀ᵀ * X₀)⁻¹)ᵀ * X₀ᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = X₀ * (X₀ᵀ * X₀)⁻¹ * X₀ᵀ * W_O * (X₀ * (X₀ᵀ * X₀)⁻¹ * X₀ᵀ) := by
        rw [← hG_eq, hsymm]; simp only [Matrix.mul_assoc]

/-- Leading `r` columns `M.submatrix id (Fin.castLE hr)` of a column-indexed matrix `M`. -/
def topColumns {m k : ℕ} (r : ℕ) (hr : r ≤ k) (M : Matrix (Fin m) (Fin k) ℝ) :
    Matrix (Fin m) (Fin r) ℝ :=
  M.submatrix id (Fin.castLE hr)

/-- Definitional expansion of `topColumns`. -/
theorem topColumns_def {m k : ℕ} (r : ℕ) (hr : r ≤ k) (M : Matrix (Fin m) (Fin k) ℝ) :
    topColumns r hr M = M.submatrix id (Fin.castLE hr) := by rfl

@[simp, grind =]
theorem topColumns_apply {m k : ℕ} (r : ℕ) (hr : r ≤ k) (M : Matrix (Fin m) (Fin k) ℝ)
    (i : Fin m) (j : Fin r) :
    topColumns r hr M i j = M i (Fin.castLE hr j) := by rfl

/-- Leading `r` columns of an orthonormal-column matrix have orthonormal columns. -/
theorem isOrthonormalCols_topColumns {m k : ℕ} {r : ℕ} (hr : r ≤ k)
    {M : Matrix (Fin m) (Fin k) ℝ} (hM : M.IsOrthonormalCols) :
    (topColumns r hr M).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff] at hM ⊢
  ext i j
  have hij := congrFun (congrFun hM (Fin.castLE hr i)) (Fin.castLE hr j)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, topColumns_apply, Matrix.one_apply] at hij ⊢
  simpa only [(Fin.castLE_injective hr).eq_iff] using hij

/-- Balanced trial basis matrix `Φ = X V_r Σ_r⁻¹/²` (`eq:PhiPsi`). -/
noncomputable def balancedPhi {n qO qR r : ℕ} (X : Matrix (Fin n) (Fin qR) ℝ)
    (D : Matrix.CompactSVD qO qR (min qO qR)) (hr : r ≤ min qO qR) :
    Matrix (Fin n) (Fin r) ℝ :=
  X * topColumns r hr D.V *
    Matrix.diagonal fun i : Fin r ↦ (Real.sqrt (D.s (Fin.castLE hr i)))⁻¹

/-- Definitional expansion of `balancedPhi`. -/
theorem balancedPhi_def {n qO qR r : ℕ} (X : Matrix (Fin n) (Fin qR) ℝ)
    (D : Matrix.CompactSVD qO qR (min qO qR)) (hr : r ≤ min qO qR) :
    balancedPhi X D hr =
      X * topColumns r hr D.V *
        Matrix.diagonal fun i : Fin r ↦ (Real.sqrt (D.s (Fin.castLE hr i)))⁻¹ := by rfl

/-- Balanced test basis matrix `Ψ = Y U_r Σ_r⁻¹/²` (`eq:PhiPsi`). -/
noncomputable def balancedPsi {n qO qR r : ℕ} (Y : Matrix (Fin n) (Fin qO) ℝ)
    (D : Matrix.CompactSVD qO qR (min qO qR)) (hr : r ≤ min qO qR) :
    Matrix (Fin n) (Fin r) ℝ :=
  Y * topColumns r hr D.U *
    Matrix.diagonal fun i : Fin r ↦ (Real.sqrt (D.s (Fin.castLE hr i)))⁻¹

/-- Definitional expansion of `balancedPsi`. -/
theorem balancedPsi_def {n qO qR r : ℕ} (Y : Matrix (Fin n) (Fin qO) ℝ)
    (D : Matrix.CompactSVD qO qR (min qO qR)) (hr : r ≤ min qO qR) :
    balancedPsi Y D hr =
      Y * topColumns r hr D.U *
        Matrix.diagonal fun i : Fin r ↦ (Real.sqrt (D.s (Fin.castLE hr i)))⁻¹ := by rfl

private lemma topColumns_U_transpose_mul_eval_mul_V {qO qR k₀ r : ℕ}
    {D : Matrix.CompactSVD qO qR k₀} (hr : r ≤ k₀)
    (hDU : D.U.IsOrthonormalCols) (hDV : D.V.IsOrthonormalCols) :
    (topColumns r hr D.U)ᵀ * D.eval * topColumns r hr D.V =
      Matrix.diagonal fun i : Fin r ↦ D.s (Fin.castLE hr i) := by
  have hU := Matrix.isOrthonormalCols_iff.mp hDU
  have hV := Matrix.isOrthonormalCols_iff.mp hDV
  have hL : (topColumns r hr D.U)ᵀ * D.U =
      Matrix.of fun (i₀ : Fin r) (k : Fin k₀) ↦ if Fin.castLE hr i₀ = k then 1 else 0 := by
    rw [← Matrix.ext_iff]
    intro i₀ k
    simpa [Matrix.mul_apply, Matrix.transpose_apply, topColumns_apply, Matrix.one_apply] using
      congrFun (congrFun hU (Fin.castLE hr i₀)) k
  have hR : D.Vᵀ * topColumns r hr D.V =
      Matrix.of fun (k : Fin k₀) (j₀ : Fin r) ↦ if k = Fin.castLE hr j₀ then 1 else 0 := by
    rw [← Matrix.ext_iff]
    intro k j₀
    simpa [Matrix.mul_apply, Matrix.transpose_apply, topColumns_apply, Matrix.one_apply] using
      congrFun (congrFun hV k) (Fin.castLE hr j₀)
  calc (topColumns r hr D.U)ᵀ * D.eval * topColumns r hr D.V
      = ((topColumns r hr D.U)ᵀ * D.U) * Matrix.diagonal D.s * (D.Vᵀ * topColumns r hr D.V) := by
        rw [Matrix.CompactSVD.eval_def]; simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal fun i : Fin r ↦ D.s (Fin.castLE hr i) := by
        rw [hL, hR, ← Matrix.ext_iff]
        intro i₀ j₀
        simp only [Matrix.mul_apply, Matrix.of_apply]
        rw [Finset.sum_eq_single (Fin.castLE hr i₀)]
        · by_cases hij : i₀ = j₀
          · subst hij; simp [Matrix.diagonal]
          · have hne : Fin.castLE hr i₀ ≠ Fin.castLE hr j₀ :=
              fun h ↦ hij ((Fin.castLE_injective hr) h)
            simp [Matrix.diagonal, hij, hne]
        · intro k _ hk; simp [hk.symm]
        · intro h; exact absurd (Finset.mem_univ _) h

/-- **Biorthogonality of balanced trial and test matrices (`§2.1.1`)**:
`Ψᵀ * Φ = I_r` whenever the first `r` Hankel singular values are positive. -/
theorem balancedPsi_transpose_mul_balancedPhi {n qO qR r : ℕ}
    {X : Matrix (Fin n) (Fin qR) ℝ} {Y : Matrix (Fin n) (Fin qO) ℝ}
    {D : Matrix.CompactSVD qO qR (min qO qR)} (hr : r ≤ min qO qR)
    (hD : D.IsCompactSVD (Yᵀ * X)) (hpos : ∀ i : Fin r, 0 < D.s (Fin.castLE hr i)) :
    (balancedPsi Y D hr)ᵀ * balancedPhi X D hr = 1 := by
  rw [balancedPsi_def, balancedPhi_def]
  set Sinv := Matrix.diagonal fun i : Fin r ↦ (Real.sqrt (D.s (Fin.castLE hr i)))⁻¹
  have hSinv : Sinvᵀ = Sinv := Matrix.diagonal_transpose _
  have hmid : (topColumns r hr D.U)ᵀ * (Yᵀ * X) * topColumns r hr D.V =
      Matrix.diagonal fun i : Fin r ↦ D.s (Fin.castLE hr i) := by
    rw [hD.2.2.2]
    exact topColumns_U_transpose_mul_eval_mul_V hr hD.1 hD.2.1
  calc (Y * topColumns r hr D.U * Sinv)ᵀ * (X * topColumns r hr D.V * Sinv)
      = Sinv * ((topColumns r hr D.U)ᵀ * (Yᵀ * X) * topColumns r hr D.V) * Sinv := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, hSinv]
        simp only [Matrix.mul_assoc]
    _ = Sinv * (Matrix.diagonal fun i : Fin r ↦ D.s (Fin.castLE hr i)) * Sinv := by rw [hmid]
    _ = 1 := by
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1; funext i
        have hsq := Real.sq_sqrt (hpos i).le
        have hsqrt_ne := (Real.sqrt_pos.mpr (hpos i)).ne'
        field_simp [hsqrt_ne]
        exact hsq.symm

/-- **Gramian diagonalization of balanced test basis (`Ψᵀ W_R Ψ = Σ_r`)**:
for `W_R = X Xᵀ`, `Ψᵀ W_R Ψ` is the diagonal matrix of leading `r` Hankel singular values. -/
theorem balancedPsi_transpose_mul_gramian_mul_balancedPsi {n qO qR r : ℕ}
    {X : Matrix (Fin n) (Fin qR) ℝ} {Y : Matrix (Fin n) (Fin qO) ℝ}
    {D : Matrix.CompactSVD qO qR (min qO qR)} (hr : r ≤ min qO qR)
    (hD : D.IsCompactSVD (Yᵀ * X)) (hpos : ∀ i : Fin r, 0 < D.s (Fin.castLE hr i)) :
    (balancedPsi Y D hr)ᵀ * (X * Xᵀ) * balancedPsi Y D hr =
      Matrix.diagonal fun i : Fin r ↦ D.s (Fin.castLE hr i) := by
  rw [balancedPsi_def]
  set Sinv := Matrix.diagonal fun i : Fin r ↦ (Real.sqrt (D.s (Fin.castLE hr i)))⁻¹
  have hSinv : Sinvᵀ = Sinv := Matrix.diagonal_transpose _
  have hHHT : (Yᵀ * X) * (Yᵀ * X)ᵀ =
      D.U * Matrix.diagonal (fun k ↦ D.s k ^ 2) * D.Uᵀ := by
    have hV : D.Vᵀ * D.V = 1 := Matrix.isOrthonormalCols_iff.mp hD.2.1
    rw [hD.2.2.2, Matrix.CompactSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose]
    calc (D.U * Matrix.diagonal D.s * D.Vᵀ) * (D.V * (Matrix.diagonal D.s * D.Uᵀ))
        = D.U * Matrix.diagonal D.s * (D.Vᵀ * D.V) * Matrix.diagonal D.s * D.Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = D.U * (Matrix.diagonal D.s * Matrix.diagonal D.s) * D.Uᵀ := by
          rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = D.U * Matrix.diagonal (fun k ↦ D.s k ^ 2) * D.Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]; congr 3; funext k; exact (sq (D.s k)).symm
  have hmid : (topColumns r hr D.U)ᵀ * ((Yᵀ * X) * (Yᵀ * X)ᵀ) * topColumns r hr D.U =
      Matrix.diagonal fun i : Fin r ↦ D.s (Fin.castLE hr i) ^ 2 := by
    let Dsq : Matrix.CompactSVD qO qO (min qO qR) := ⟨D.U, fun k ↦ D.s k ^ 2, D.U⟩
    have hDsq_eval : (Yᵀ * X) * (Yᵀ * X)ᵀ = Dsq.eval := hHHT
    rw [hDsq_eval]
    exact topColumns_U_transpose_mul_eval_mul_V (D := Dsq) hr hD.1 hD.1
  calc (Y * topColumns r hr D.U * Sinv)ᵀ * (X * Xᵀ) * (Y * topColumns r hr D.U * Sinv)
      = Sinv * ((topColumns r hr D.U)ᵀ * ((Yᵀ * X) * (Yᵀ * X)ᵀ) * topColumns r hr D.U) *
          Sinv := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, hSinv,
          Matrix.transpose_mul, Matrix.transpose_transpose]
        simp only [Matrix.mul_assoc]
    _ = Sinv * (Matrix.diagonal fun i : Fin r ↦ D.s (Fin.castLE hr i) ^ 2) * Sinv := by rw [hmid]
    _ = Matrix.diagonal fun i : Fin r ↦ D.s (Fin.castLE hr i) := by
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        congr 1; funext i
        have hsq := Real.sq_sqrt (hpos i).le
        have hsqrt_ne := (Real.sqrt_pos.mpr (hpos i)).ne'
        field_simp [hsqrt_ne]; rw [hsq]; exact sq _

/-- **Gramian diagonalization of balanced trial basis (`Φᵀ W_O Φ = Σ_r`)**:
for `W_O = Y Yᵀ`, `Φᵀ W_O Φ` is the diagonal matrix of leading `r` Hankel singular values. -/
theorem balancedPhi_transpose_mul_gramian_mul_balancedPhi {n qO qR r : ℕ}
    {X : Matrix (Fin n) (Fin qR) ℝ} {Y : Matrix (Fin n) (Fin qO) ℝ}
    {D : Matrix.CompactSVD qO qR (min qO qR)} (hr : r ≤ min qO qR)
    (hD : D.IsCompactSVD (Yᵀ * X)) (hpos : ∀ i : Fin r, 0 < D.s (Fin.castLE hr i)) :
    (balancedPhi X D hr)ᵀ * (Y * Yᵀ) * balancedPhi X D hr =
      Matrix.diagonal fun i : Fin r ↦ D.s (Fin.castLE hr i) := by
  have hDt : D.transpose.IsCompactSVD (Xᵀ * Y) := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using hD.transpose
  have hcast : ∀ i : Fin r,
      Fin.cast (min_comm qO qR).symm (Fin.castLE (hr.trans_eq (min_comm qO qR)) i) =
        Fin.castLE hr i := fun _ ↦ Fin.ext rfl
  let D' : Matrix.CompactSVD qR qO (min qR qO) := D.transpose.castRank (min_comm qO qR)
  have hD' : D'.IsCompactSVD (Xᵀ * Y) := hDt.castRank (min_comm qO qR)
  have hpos' : ∀ i : Fin r, 0 < D'.s (Fin.castLE (hr.trans_eq (min_comm qO qR)) i) := by
    intro i; simpa [D', hcast i] using hpos i
  have hpsi := balancedPsi_transpose_mul_gramian_mul_balancedPsi
    (hr := hr.trans_eq (min_comm qO qR)) hD' hpos'
  have htop : topColumns r (hr.trans_eq (min_comm qO qR)) D'.U = topColumns r hr D.V := by
    ext a j; simp [topColumns_apply, D', hcast j]
  have hs_eq : (fun i : Fin r ↦ D'.s (Fin.castLE (hr.trans_eq (min_comm qO qR)) i)) =
      fun i : Fin r ↦ D.s (Fin.castLE hr i) := funext fun i ↦ by simp [D', hcast i]
  have hs_diag :
      (Matrix.diagonal fun i : Fin r ↦
        (Real.sqrt (D'.s (Fin.castLE (hr.trans_eq (min_comm qO qR)) i)))⁻¹) =
      Matrix.diagonal fun i : Fin r ↦ (Real.sqrt (D.s (Fin.castLE hr i)))⁻¹ :=
    congrArg (fun f : Fin r → ℝ ↦ Matrix.diagonal fun i ↦ (Real.sqrt (f i))⁻¹) hs_eq
  have hbal_eq : balancedPsi X D' (hr.trans_eq (min_comm qO qR)) = balancedPhi X D hr := by
    rw [balancedPsi_def, balancedPhi_def, htop, hs_diag]
  rw [hbal_eq, hs_eq] at hpsi
  exact hpsi

/-- Any two factorizations `Y₁ Y₁ᵀ = Y₂ Y₂ᵀ` of the same projected observability Gramian yield
Hankel matrices `Y₁ᵀ X` and `Y₂ᵀ X` with identical singular values. -/
theorem singularValue_hankel_eq_of_mul_transpose_eq {n q₁ q₂ qR : ℕ}
    (X : Matrix (Fin n) (Fin qR) ℝ) {Y₁ : Matrix (Fin n) (Fin q₁) ℝ}
    {Y₂ : Matrix (Fin n) (Fin q₂) ℝ} (hY : Y₁ * Y₁ᵀ = Y₂ * Y₂ᵀ) (k : ℕ) :
    (Y₁ᵀ * X).singularValue k = (Y₂ᵀ * X).singularValue k := by
  classical
  have hnorm : ∀ x : EuclideanSpace ℝ (Fin qR),
      ‖(Y₁ᵀ * X).toEuclideanLin x‖ = ‖(Y₂ᵀ * X).toEuclideanLin x‖ := fun x ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    have hadj : ∀ {a : ℕ} (M : Matrix (Fin a) (Fin qR) ℝ),
        ⟪M.toEuclideanLin x, M.toEuclideanLin x⟫_ℝ =
          ⟪x, (Mᵀ * M).toEuclideanLin x⟫_ℝ := fun {a} M ↦ by
      have hconj : Mᵀ = Mᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
      conv_rhs =>
        rw [mul_toEuclideanLin_apply' Mᵀ M x, hconj,
          Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      exact (LinearMap.adjoint_inner_right M.toEuclideanLin x (M.toEuclideanLin x)).symm
    rw [hadj (Y₁ᵀ * X), hadj (Y₂ᵀ * X)]
    have hgram : (Y₁ᵀ * X)ᵀ * (Y₁ᵀ * X) = (Y₂ᵀ * X)ᵀ * (Y₂ᵀ * X) := by
      calc (Y₁ᵀ * X)ᵀ * (Y₁ᵀ * X)
          = Xᵀ * (Y₁ * Y₁ᵀ) * X := by
            rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
        _ = Xᵀ * (Y₂ * Y₂ᵀ) * X := by rw [hY]
        _ = (Y₂ᵀ * X)ᵀ * (Y₂ᵀ * X) := by
            rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
    rw [hgram]
  rw [Matrix.singularValue_def, Matrix.singularValue_def]
  exact DFunLike.congr_fun (LinearMap.singularValues_eq_of_norm_apply_eq hnorm) k

end Papers.arxiv_2610_15219
