module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Bing, Chao Wang, "Adaptive Kernel Ridge
   Regression with Linear Structure: Sharp Oracle Inequalities and Minimax Optimality",
   arXiv:2605.11806, https://arxiv.org/abs/2605.11806. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge
public import PaperLib.Analysis.PositiveDefinite.MercerSequence
public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Probability.Independence.Basic

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Positivity

/-!
# Foundations for Adaptive Kernel Ridge Regression (`arXiv:2605.11806`)

Core objects, projections, kernel matrices, prediction risk, noise covariance identities, and
standard KRR representer formulas for Bing and Wang, *"Adaptive Kernel Ridge Regression with
Linear Structure: Sharp Oracle Inequalities and Minimax Optimality"* (`arXiv:2605.11806`).

## Main declarations

* `IsKernelPSD`, `isKernelPSD_iff_posSemidef`: equivalence between finite-subset kernel PSD
  (Assumption 1) and `Matrix.PosSemidef`.
* `kernelMatrix`, `kernelMatrix_posSemidef`, `isUnit_mul_add_smul_of_posSemidef`: scaled kernel
  matrix $\mathbb{K} = n^{-1}[K(X_i, X_j)]$, PSDness, and invertibility of
  $Q\mathbb{K}+\lambda I_n$.
* `designMatrix`, `projMatrix`, `projCompMatrix`, `ridgeProjMatrix`, `ridgeCompMatrix`: OLS and
  ridge projection matrices $P_{\mathbb{X}}, Q_{\mathbb{X}}, P_\mu, Q_\mu$ with Woodbury identity
  $Q_\mu = n\mu (\mathbb{X}\mathbb{X}^\top + n\mu \mathbb{I}_n)^{-1}$ and projection optimality.
* `predRisk`, `fixedPredRisk`, `IsZeroMeanVarNoise`, `integral_mulVec_dotProduct_eq_trace`:
  in-sample prediction risk $\mathcal{R}(f - f^*)$ and quadratic noise expectation identity.
* `krrFitVec`, `krrEstimator_apply_sample_eq_krrFitVec`: standard KRR vector fit formula.
-/

@[expose] public section

namespace Papers.arxiv_2605_11806

open Matrix MeasureTheory ProbabilityTheory RKHS
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder

/-! ### Kernel positive semidefiniteness and scaled kernel matrix -/

section KernelMatrix

/-- Finite-subset positive semidefiniteness of a real kernel `K : α → α → ℝ`
(Assumption `ass_pd_K` in `arXiv:2605.11806`). -/
def IsKernelPSD {α : Type*} (K : α → α → ℝ) : Prop :=
  (∀ x y, K x y = K y x) ∧
    ∀ (m : ℕ) (x : Fin m → α), (Matrix.of fun i j ↦ K (x i) (x j)).PosSemidef

theorem isKernelPSD_def {α : Type*} (K : α → α → ℝ) :
    IsKernelPSD K ↔ (∀ x y, K x y = K y x) ∧
      ∀ (m : ℕ) (x : Fin m → α), (Matrix.of fun i j ↦ K (x i) (x j)).PosSemidef :=
  Iff.rfl

/-- Finite-subset kernel PSD (`IsKernelPSD K`) is equivalent to `Matrix.PosSemidef K`. -/
theorem isKernelPSD_iff_posSemidef {α : Type*} (K : α → α → ℝ) :
    IsKernelPSD K ↔ Matrix.PosSemidef K := by
  classical
  constructor
  · rintro ⟨hsym, hfin⟩
    refine ⟨Matrix.ext fun x y ↦ show star (K y x) = K x y by rw [star_trivial, hsym y x],
      fun c ↦ ?_⟩
    · let m := c.support.card
      let e : Fin m ≃ c.support := (Fintype.equivFinOfCardEq (by simp [m])).symm
      let pts : Fin m → α := fun i ↦ (e i).1
      let v : Fin m → ℝ := fun i ↦ c (pts i)
      have hsub := (hfin m pts).dotProduct_mulVec_nonneg v
      have heq : star v ⬝ᵥ (Matrix.of fun i j ↦ K (pts i) (pts j)) *ᵥ v =
          c.sum fun x cx ↦ c.sum fun y cy ↦ star cx * K x y * cy := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum, v]
        have hsum_supp : ∀ f : α → ℝ, c.sum (fun x cx ↦ cx * f x) =
            ∑ i : Fin m, c (pts i) * f (pts i) := fun f ↦ by
          rw [Finsupp.sum, ← Finset.sum_coe_sort c.support]
          exact (e.sum_comp (fun x ↦ c x.1 * f x.1)).symm
        calc ∑ i : Fin m, ∑ j : Fin m, c (pts i) * (K (pts i) (pts j) * c (pts j))
            = ∑ i : Fin m, c (pts i) * ∑ j : Fin m, c (pts j) * K (pts i) (pts j) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                ring
          _ = c.sum fun x cx ↦ cx * ∑ j : Fin m, c (pts j) * K x (pts j) :=
                (hsum_supp fun x ↦ ∑ j : Fin m, c (pts j) * K x (pts j)).symm
          _ = c.sum fun x cx ↦ c.sum fun y cy ↦ cx * K x y * cy := by
                refine Finsupp.sum_congr fun x _ ↦ ?_
                rw [← hsum_supp (fun y ↦ K x y), Finsupp.mul_sum]
                refine Finsupp.sum_congr fun y _ ↦ ?_
                ring
      simpa only [heq] using hsub
  · intro hK
    refine ⟨fun x y ↦ ?_, fun m x ↦ ?_⟩
    · simpa using hK.isHermitian.apply y x
    · exact hK.submatrix x

/-- Every real scalar RKHS `H` satisfies `RKHS.IsScalarIdKernel H (fun x y ↦ RKHS.kernel H x y 1)`.
-/
theorem isScalarIdKernel_self {X : Type*} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] :
    RKHS.IsScalarIdKernel H (fun x y ↦ RKHS.kernel H x y 1) := by
  rw [RKHS.isScalarIdKernel_iff]
  intro x y
  ext
  simp [smul_eq_mul]

/-- Scaled empirical kernel matrix $\mathbb{K} = n^{-1} [K(X_i, X_j)]_{i,j \in [n]}$. -/
noncomputable def kernelMatrix {n : ℕ} {X : Type*} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] (pts : Fin n → X) :
    Matrix (Fin n) (Fin n) ℝ :=
  ((n : ℝ)⁻¹) • RKHS.sampleGramMatrix H pts

theorem kernelMatrix_def {n : ℕ} {X : Type*} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] (pts : Fin n → X) :
    kernelMatrix H pts = ((n : ℝ)⁻¹) • RKHS.sampleGramMatrix H pts := rfl

@[simp]
theorem kernelMatrix_apply {n : ℕ} {X : Type*} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] (pts : Fin n → X) (i j : Fin n) :
    kernelMatrix H pts i j = (n : ℝ)⁻¹ * RKHS.kernel H (pts i) (pts j) 1 := by
  rw [kernelMatrix_def, Matrix.smul_apply, smul_eq_mul, RKHS.sampleGramMatrix_apply]

/-- The scaled kernel matrix `kernelMatrix H pts` is positive semidefinite. -/
theorem kernelMatrix_posSemidef {n : ℕ} {X : Type*} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] (pts : Fin n → X) :
    (kernelMatrix H pts).PosSemidef :=
  (RKHS.sampleGramMatrix_posSemidef H pts).smul (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- The scaled kernel matrix `kernelMatrix H pts` is symmetric. -/
theorem kernelMatrix_isSymm {n : ℕ} {X : Type*} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] (pts : Fin n → X) :
    (kernelMatrix H pts).IsSymm :=
  (kernelMatrix_posSemidef H pts).isHermitian

/-- For a positive semidefinite real matrix `M`, `v ⬝ᵥ (M *ᵥ v) = 0` implies `M *ᵥ v = 0`. -/
theorem posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) {v : Fin n → ℝ} (hv : v ⬝ᵥ (M *ᵥ v) = 0) : M *ᵥ v = 0 :=
  hM.dotProduct_mulVec_zero_iff.mp (by simpa only [star_trivial] using hv)

/-- For any PSD matrices `Q, K` and `lam > 0`, `Q * K + lam • 1` is invertible.
Covers both `Q_X * K + lam • I_n` (`app_pf_sec_2`) and `Q_mu * K + lam • I_n`
(`app_pf_closed_form_ridge`). -/
theorem isUnit_mul_add_smul_of_posSemidef {n : ℕ} {Q K : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (hK : K.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (Q * K + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  rw [← sub_eq_zero]
  set x := u - v
  have hv : (Q * K + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x = 0 := by
    rw [Matrix.mulVec_sub, huv, sub_self]
  have hv' : Q *ᵥ (K *ᵥ x) + lam • x = 0 := by
    simpa only [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      using hv
  have hdot := congrArg (fun w ↦ (K *ᵥ x) ⬝ᵥ w) hv'
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_zero] at hdot
  have h1 : 0 ≤ (K *ᵥ x) ⬝ᵥ (Q *ᵥ (K *ᵥ x)) := by
    simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg (K *ᵥ x)
  have h2 : 0 ≤ x ⬝ᵥ (K *ᵥ x) := by
    simpa only [star_trivial] using hK.dotProduct_mulVec_nonneg x
  have hcomm : (K *ᵥ x) ⬝ᵥ x = x ⬝ᵥ (K *ᵥ x) := dotProduct_comm _ _
  rw [hcomm] at hdot
  have hxK : x ⬝ᵥ (K *ᵥ x) = 0 := by nlinarith
  have hKx : K *ᵥ x = 0 := posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero hK hxK
  rw [hKx, Matrix.mulVec_zero, zero_add] at hv'
  exact smul_eq_zero_iff_right hlam.ne' |>.mp hv'

end KernelMatrix

/-! ### Design matrix and OLS / ridge projection matrices -/

section Projections

variable {n d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}

/-- Design matrix $\mathbb{X} = (X_1, \dots, X_n)^\top \in \mathbb{R}^{n \times d}$. -/
def designMatrix (X : Fin n → ↥𝒳) : Matrix (Fin n) (Fin d) ℝ :=
  Matrix.of fun i j ↦ (X i : EuclideanSpace ℝ (Fin d)) j

theorem designMatrix_def (X : Fin n → ↥𝒳) :
    designMatrix X = Matrix.of fun i j ↦ (X i : EuclideanSpace ℝ (Fin d)) j := rfl

@[simp]
theorem designMatrix_apply (X : Fin n → ↥𝒳) (i : Fin n) (j : Fin d) :
    designMatrix X i j = (X i : EuclideanSpace ℝ (Fin d)) j := rfl

/-- `(designMatrix X *ᵥ α.ofLp) i = ⟪(X i).1, α⟫_ℝ`. -/
theorem designMatrix_mulVec_apply (X : Fin n → ↥𝒳) (α : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    (designMatrix X *ᵥ α.ofLp) i = ⟪(X i : EuclideanSpace ℝ (Fin d)), α⟫_ℝ := by
  simp only [Matrix.mulVec, dotProduct, designMatrix_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial]
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- OLS projection matrix
$P_{\mathbb{X}} = \mathbb{X}(\mathbb{X}^\top \mathbb{X})^{-1}\mathbb{X}^\top$. -/
noncomputable def projMatrix (X : Fin n → ↥𝒳) : Matrix (Fin n) (Fin n) ℝ :=
  designMatrix X * (ProbabilityTheory.gramMatrix (designMatrix X))⁻¹ * (designMatrix X)ᵀ

/-- Complementary OLS projection matrix $Q_{\mathbb{X}} = \mathbb{I}_n - P_{\mathbb{X}}$. -/
noncomputable def projCompMatrix (X : Fin n → ↥𝒳) : Matrix (Fin n) (Fin n) ℝ :=
  1 - projMatrix X

theorem projMatrix_def (X : Fin n → ↥𝒳) :
    projMatrix X =
      designMatrix X * (ProbabilityTheory.gramMatrix (designMatrix X))⁻¹ * (designMatrix X)ᵀ :=
  rfl

theorem projCompMatrix_def (X : Fin n → ↥𝒳) : projCompMatrix X = 1 - projMatrix X := rfl

/-- Symmetry of `projMatrix X`. -/
theorem projMatrix_isSymm (X : Fin n → ↥𝒳) : (projMatrix X).IsSymm := by
  rw [Matrix.IsSymm, projMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, gramMatrix_transpose,
    Matrix.mul_assoc]

/-- Symmetry of `projCompMatrix X`. -/
theorem projCompMatrix_isSymm (X : Fin n → ↥𝒳) : (projCompMatrix X).IsSymm := by
  rw [Matrix.IsSymm, projCompMatrix_def, Matrix.transpose_sub, Matrix.transpose_one,
    (projMatrix_isSymm X).eq]

section FullRank

variable {X : Fin n → ↥𝒳} (hX : Function.Injective (designMatrix X).mulVec)
include hX

theorem gramMatrix_designMatrix_posDef :
    (ProbabilityTheory.gramMatrix (designMatrix X)).PosDef :=
  (posDef_gramMatrix_iff_injective (designMatrix X)).mpr hX

theorem gramMatrix_designMatrix_isUnit :
    IsUnit (ProbabilityTheory.gramMatrix (designMatrix X)) :=
  (gramMatrix_designMatrix_posDef hX).isUnit

/-- $P_{\mathbb{X}} \mathbb{X} = \mathbb{X}$ when $\mathrm{rank}(\mathbb{X}) = d$. -/
theorem projMatrix_mul_designMatrix : projMatrix X * designMatrix X = designMatrix X := by
  let _ : Invertible (ProbabilityTheory.gramMatrix (designMatrix X)) :=
    (gramMatrix_designMatrix_isUnit hX).invertible
  calc projMatrix X * designMatrix X
      = designMatrix X * ((ProbabilityTheory.gramMatrix (designMatrix X))⁻¹ *
          ProbabilityTheory.gramMatrix (designMatrix X)) := by
        simp only [projMatrix_def, gramMatrix_def, Matrix.mul_assoc]
    _ = designMatrix X := by rw [Matrix.inv_mul_of_invertible, Matrix.mul_one]

/-- $Q_{\mathbb{X}} \mathbb{X} = 0$ when $\mathrm{rank}(\mathbb{X}) = d$. -/
theorem projCompMatrix_mul_designMatrix : projCompMatrix X * designMatrix X = 0 := by
  rw [projCompMatrix_def, Matrix.sub_mul, Matrix.one_mul, projMatrix_mul_designMatrix hX, sub_self]

/-- Idempotence $P_{\mathbb{X}}^2 = P_{\mathbb{X}}$. -/
theorem projMatrix_mul_self : projMatrix X * projMatrix X = projMatrix X := by
  calc projMatrix X * projMatrix X
      = (projMatrix X * designMatrix X) *
          (ProbabilityTheory.gramMatrix (designMatrix X))⁻¹ * (designMatrix X)ᵀ := by
        simp only [projMatrix_def, Matrix.mul_assoc]
    _ = projMatrix X := by rw [projMatrix_mul_designMatrix hX, projMatrix_def]

/-- Idempotence $Q_{\mathbb{X}}^2 = Q_{\mathbb{X}}$. -/
theorem projCompMatrix_mul_self : projCompMatrix X * projCompMatrix X = projCompMatrix X := by
  simp only [projCompMatrix_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
    projMatrix_mul_self hX]
  abel

theorem projCompMatrix_mul_projMatrix : projCompMatrix X * projMatrix X = 0 := by
  rw [projCompMatrix_def, Matrix.sub_mul, Matrix.one_mul, projMatrix_mul_self hX, sub_self]

theorem projMatrix_mul_projCompMatrix : projMatrix X * projCompMatrix X = 0 := by
  rw [projCompMatrix_def, Matrix.mul_sub, Matrix.mul_one, projMatrix_mul_self hX, sub_self]

theorem projMatrix_trace : (projMatrix X).trace = (d : ℝ) := by
  let _ : Invertible (ProbabilityTheory.gramMatrix (designMatrix X)) :=
    (gramMatrix_designMatrix_isUnit hX).invertible
  calc (projMatrix X).trace
      = ((ProbabilityTheory.gramMatrix (designMatrix X))⁻¹ *
          ((designMatrix X)ᵀ * designMatrix X)).trace := by
        rw [projMatrix_def, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    _ = ((1 : Matrix (Fin d) (Fin d) ℝ)).trace := by
        rw [← gramMatrix_def, Matrix.inv_mul_of_invertible]
    _ = (d : ℝ) := by simp

/-- $P_{\mathbb{X}}$ is positive semidefinite. -/
theorem projMatrix_posSemidef : (projMatrix X).PosSemidef := by
  have hsub : projMatrix X = (projMatrix X)ᵀ * projMatrix X := by
    rw [(projMatrix_isSymm X).eq, projMatrix_mul_self hX]
  rw [hsub]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (projMatrix X)

/-- $Q_{\mathbb{X}}$ is positive semidefinite. -/
theorem projCompMatrix_posSemidef : (projCompMatrix X).PosSemidef := by
  have hsub : projCompMatrix X = (projCompMatrix X)ᵀ * projCompMatrix X := by
    rw [(projCompMatrix_isSymm X).eq, projCompMatrix_mul_self hX]
  rw [hsub]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (projCompMatrix X)

/-- $P_{\mathbb{X}} \preceq \mathbb{I}_n$. -/
theorem projMatrix_le_one : projMatrix X ≤ (1 : Matrix (Fin n) (Fin n) ℝ) :=
  Matrix.le_iff.mpr (by
    change (1 - projMatrix X).PosSemidef
    rw [← projCompMatrix_def]
    exact projCompMatrix_posSemidef hX)

/-- $Q_{\mathbb{X}} \preceq \mathbb{I}_n$. -/
theorem projCompMatrix_le_one : projCompMatrix X ≤ (1 : Matrix (Fin n) (Fin n) ℝ) :=
  Matrix.le_iff.mpr (by
    have heq : (1 : Matrix (Fin n) (Fin n) ℝ) - projCompMatrix X = projMatrix X := by
      rw [projCompMatrix_def]; abel
    rw [heq]
    exact projMatrix_posSemidef hX)

/-- Profiling out `α` in least squares: for any `y u : Fin n → ℝ`,
`∑ i, (projCompMatrix X *ᵥ (y - u)) i ^ 2` is the minimum of
`∑ i, (y i - (⟪(X i).1, α⟫_ℝ + u i)) ^ 2` over `α : EuclideanSpace ℝ (Fin d)`. -/
theorem dotProduct_projCompMatrix_isMin (y u : Fin n → ℝ) :
    let α₀ : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (multipleOlsEstimate (designMatrix X) (y - u))
    (∀ α : EuclideanSpace ℝ (Fin d),
        ∑ i, (projCompMatrix X *ᵥ (y - u)) i ^ 2 ≤
          ∑ i, (y i - (⟪(X i : EuclideanSpace ℝ (Fin d)), α⟫_ℝ + u i)) ^ 2) ∧
      ∑ i, (y i - (⟪(X i : EuclideanSpace ℝ (Fin d)), α₀⟫_ℝ + u i)) ^ 2 =
        ∑ i, (projCompMatrix X *ᵥ (y - u)) i ^ 2 := by
  intro α₀
  let Xm := designMatrix X
  have heq_obj : ∀ α : EuclideanSpace ℝ (Fin d),
      olsObjective Xm (y - u) α.ofLp =
        ∑ i, (y i - (⟪(X i : EuclideanSpace ℝ (Fin d)), α⟫_ℝ + u i)) ^ 2 := fun α ↦ by
    simp only [olsObjective_apply, Pi.sub_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrow : (Xm *ᵥ α.ofLp) i = ⟪(X i : EuclideanSpace ℝ (Fin d)), α⟫_ℝ :=
      designMatrix_mulVec_apply X α i
    rw [hrow]
    ring
  have hresid : (fun i ↦ multipleOlsResidual Xm (y - u) i) = projCompMatrix X *ᵥ (y - u) := by
    ext i
    rw [multipleOlsResidual_apply, multipleOlsEstimate_def, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, projCompMatrix_def, projMatrix_def, Matrix.sub_mulVec,
      Matrix.one_mulVec]
    rfl
  have hunit_det : IsUnit (ProbabilityTheory.gramMatrix Xm).det :=
    (isUnit_det_gramMatrix_iff_injective Xm).mpr hX
  have hmin : IsMinOn (olsObjective Xm (y - u)) Set.univ (multipleOlsEstimate Xm (y - u)) :=
    (isMinOn_olsObjective_iff_eq_multipleOlsEstimate hunit_det
      (y - u) (multipleOlsEstimate Xm (y - u))).mpr rfl
  have hval : olsObjective Xm (y - u) (multipleOlsEstimate Xm (y - u)) =
      ∑ i, (projCompMatrix X *ᵥ (y - u)) i ^ 2 := by
    rw [olsObjective_multipleOlsEstimate]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [congrFun hresid i]
  refine ⟨fun α ↦ ?_, ?_⟩
  · rw [← heq_obj α, ← hval]
    exact hmin (Set.mem_univ _)
  · rw [← heq_obj α₀, show α₀.ofLp = multipleOlsEstimate Xm (y - u) from rfl, hval]

theorem sum_sq_projCompMatrix_eq_iInf (y u : Fin n → ℝ) :
    ∑ i, (projCompMatrix X *ᵥ (y - u)) i ^ 2 =
      ⨅ α : EuclideanSpace ℝ (Fin d),
        ∑ i, (y i - (⟪(X i : EuclideanSpace ℝ (Fin d)), α⟫_ℝ + u i)) ^ 2 := by
  obtain ⟨hle, heq⟩ := dotProduct_projCompMatrix_isMin hX y u
  refine le_antisymm (le_ciInf hle) ?_
  calc ⨅ α : EuclideanSpace ℝ (Fin d),
          ∑ i, (y i - (⟪(X i : EuclideanSpace ℝ (Fin d)), α⟫_ℝ + u i)) ^ 2
      ≤ ∑ i, (y i - (⟪(X i : EuclideanSpace ℝ (Fin d)),
          WithLp.toLp 2 (multipleOlsEstimate (designMatrix X) (y - u))⟫_ℝ + u i)) ^ 2 :=
        ciInf_le ⟨0, fun _ ⟨_, hr⟩ ↦ hr ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩ _
    _ = ∑ i, (projCompMatrix X *ᵥ (y - u)) i ^ 2 := heq

end FullRank

/-- Ridge projection matrix
$P_\mu = \mathbb{X}(\mathbb{X}^\top \mathbb{X} + n\mu\mathbb{I}_d)^{-1}\mathbb{X}^\top$. -/
noncomputable def ridgeProjMatrix (X : Fin n → ↥𝒳) (μ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  designMatrix X * (ProbabilityTheory.gramMatrix (designMatrix X) + ((n : ℝ) * μ) • 1)⁻¹ *
    (designMatrix X)ᵀ

/-- Complementary ridge matrix $Q_\mu = \mathbb{I}_n - P_\mu$. -/
noncomputable def ridgeCompMatrix (X : Fin n → ↥𝒳) (μ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - ridgeProjMatrix X μ

theorem ridgeProjMatrix_def (X : Fin n → ↥𝒳) (μ : ℝ) :
    ridgeProjMatrix X μ =
      designMatrix X * (ProbabilityTheory.gramMatrix (designMatrix X) + ((n : ℝ) * μ) • 1)⁻¹ *
        (designMatrix X)ᵀ := rfl

theorem ridgeCompMatrix_def (X : Fin n → ↥𝒳) (μ : ℝ) :
    ridgeCompMatrix X μ = 1 - ridgeProjMatrix X μ := rfl

@[simp]
theorem ridgeProjMatrix_zero (X : Fin n → ↥𝒳) : ridgeProjMatrix X 0 = projMatrix X := by
  simp [ridgeProjMatrix_def, projMatrix_def]

@[simp]
theorem ridgeCompMatrix_zero (X : Fin n → ↥𝒳) : ridgeCompMatrix X 0 = projCompMatrix X := by
  simp [ridgeCompMatrix_def, projCompMatrix_def]

theorem ridgeProjMatrix_isSymm (X : Fin n → ↥𝒳) (μ : ℝ) : (ridgeProjMatrix X μ).IsSymm := by
  rw [Matrix.IsSymm, ridgeProjMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, Matrix.transpose_add,
    Matrix.transpose_smul, Matrix.transpose_one, gramMatrix_transpose, Matrix.mul_assoc]

theorem ridgeCompMatrix_isSymm (X : Fin n → ↥𝒳) (μ : ℝ) : (ridgeCompMatrix X μ).IsSymm := by
  rw [Matrix.IsSymm, ridgeCompMatrix_def, Matrix.transpose_sub, Matrix.transpose_one,
    (ridgeProjMatrix_isSymm X μ).eq]

section RidgePos

variable (X : Fin n → ↥𝒳) (hn : 0 < n) {μ : ℝ} (hμ : 0 < μ)
include hn hμ

theorem gramMatrix_add_smul_posDef :
    (ProbabilityTheory.gramMatrix (designMatrix X) + ((n : ℝ) * μ) • 1).PosDef := by
  have h := ((PosDef.one (n := Fin d) (R := ℝ)).smul (mul_pos (Nat.cast_pos.mpr hn) hμ))
    |>.add_posSemidef (gramMatrix_posSemidef (designMatrix X))
  rwa [add_comm] at h

theorem dualGram_add_smul_posDef :
    (designMatrix X * (designMatrix X)ᵀ + ((n : ℝ) * μ) • 1).PosDef := by
  have hpsd : (designMatrix X * (designMatrix X)ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (designMatrix X)
  have h1 := ((PosDef.one (n := Fin n) (R := ℝ)).smul (mul_pos (Nat.cast_pos.mpr hn) hμ))
    |>.add_posSemidef hpsd
  rwa [add_comm] at h1

/-- Exact Woodbury / push-through identity:
$Q_\mu = (n\mu)(\mathbb{X}\mathbb{X}^\top + n\mu\mathbb{I}_n)^{-1}$. -/
theorem ridgeCompMatrix_eq_smul_inv :
    ridgeCompMatrix X μ =
      ((n : ℝ) * μ) • (designMatrix X * (designMatrix X)ᵀ + ((n : ℝ) * μ) • 1)⁻¹ := by
  let Xm := designMatrix X
  let c : ℝ := (n : ℝ) * μ
  let _ : Invertible (ProbabilityTheory.gramMatrix Xm + c • 1) :=
    (gramMatrix_add_smul_posDef X hn hμ).isUnit.invertible
  let _ : Invertible (Xm * Xmᵀ + c • 1) :=
    (dualGram_add_smul_posDef X hn hμ).isUnit.invertible
  have hprod : (Xm * Xmᵀ + c • 1) * ridgeCompMatrix X μ = c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have h1 : (Xm * Xmᵀ + c • 1) * Xm = Xm * (ProbabilityTheory.gramMatrix Xm + c • 1) := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, Matrix.mul_assoc, gramMatrix_def]
    rw [ridgeCompMatrix_def, Matrix.mul_sub, Matrix.mul_one, ridgeProjMatrix_def]
    calc Xm * Xmᵀ + c • 1 - (Xm * Xmᵀ + c • 1) * (Xm * (gramMatrix Xm + c • 1)⁻¹ * Xmᵀ)
        = Xm * Xmᵀ + c • 1 -
            ((Xm * Xmᵀ + c • 1) * Xm) * (gramMatrix Xm + c • 1)⁻¹ * Xmᵀ := by
          simp only [Matrix.mul_assoc]
      _ = Xm * Xmᵀ + c • 1 -
            (Xm * ((gramMatrix Xm + c • 1) * (gramMatrix Xm + c • 1)⁻¹)) * Xmᵀ := by
          rw [h1]; simp only [Matrix.mul_assoc]
      _ = Xm * Xmᵀ + c • 1 - Xm * Xmᵀ := by
          rw [Matrix.mul_inv_of_invertible, Matrix.mul_one]
      _ = c • 1 := by abel
  calc ridgeCompMatrix X μ
      = (Xm * Xmᵀ + c • 1)⁻¹ * ((Xm * Xmᵀ + c • 1) * ridgeCompMatrix X μ) := by
        rw [← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul]
    _ = (Xm * Xmᵀ + c • 1)⁻¹ * (c • 1) := by rw [hprod]
    _ = c • (Xm * Xmᵀ + c • 1)⁻¹ := by rw [Matrix.mul_smul, Matrix.mul_one]

/-- $Q_\mu$ is strictly positive definite for all `n > 0`, `μ > 0` without any rank assumption. -/
theorem ridgeCompMatrix_posDef : (ridgeCompMatrix X μ).PosDef := by
  rw [ridgeCompMatrix_eq_smul_inv X hn hμ]
  exact (dualGram_add_smul_posDef X hn hμ).inv.smul (mul_pos (Nat.cast_pos.mpr hn) hμ)

theorem ridgeCompMatrix_posSemidef : (ridgeCompMatrix X μ).PosSemidef :=
  (ridgeCompMatrix_posDef X hn hμ).posSemidef

/-- $P_\mu$ is positive semidefinite for all `n > 0`, `μ > 0`. -/
theorem ridgeProjMatrix_posSemidef : (ridgeProjMatrix X μ).PosSemidef := by
  have hinv : (ProbabilityTheory.gramMatrix (designMatrix X) + ((n : ℝ) * μ) • 1)⁻¹.PosSemidef :=
    (gramMatrix_add_smul_posDef X hn hμ).inv.posSemidef
  simpa only [ridgeProjMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hinv.mul_mul_conjTranspose_same (designMatrix X)

/-- $Q_\mu \preceq \mathbb{I}_n$ for all `n > 0`, `μ > 0`. -/
theorem ridgeCompMatrix_le_one : ridgeCompMatrix X μ ≤ (1 : Matrix (Fin n) (Fin n) ℝ) :=
  Matrix.le_iff.mpr (by
    have heq : (1 : Matrix (Fin n) (Fin n) ℝ) - ridgeCompMatrix X μ = ridgeProjMatrix X μ := by
      rw [ridgeCompMatrix_def]; abel
    rw [heq]
    exact ridgeProjMatrix_posSemidef X hn hμ)

/-- $P_\mu \preceq \mathbb{I}_n$ for all `n > 0`, `μ > 0`. -/
theorem ridgeProjMatrix_le_one : ridgeProjMatrix X μ ≤ (1 : Matrix (Fin n) (Fin n) ℝ) :=
  Matrix.le_iff.mpr (by
    change (1 - ridgeProjMatrix X μ).PosSemidef
    rw [← ridgeCompMatrix_def]
    exact ridgeCompMatrix_posSemidef X hn hμ)

/-- Explicit matrix formula `P_μ = (X Xᵀ) (X Xᵀ + n μ I_n)⁻¹`. -/
theorem ridgeProjMatrix_eq_mul_inv :
    ridgeProjMatrix X μ =
      (designMatrix X * (designMatrix X)ᵀ) *
        (designMatrix X * (designMatrix X)ᵀ + ((n : ℝ) * μ) • 1)⁻¹ := by
  let _ : Invertible (designMatrix X * (designMatrix X)ᵀ + ((n : ℝ) * μ) • 1) :=
    (dualGram_add_smul_posDef X hn hμ).isUnit.invertible
  calc ridgeProjMatrix X μ
      = 1 - ridgeCompMatrix X μ := by rw [ridgeCompMatrix_def, sub_sub_cancel]
    _ = (designMatrix X * (designMatrix X)ᵀ + ((n : ℝ) * μ) • 1) *
          (designMatrix X * (designMatrix X)ᵀ + ((n : ℝ) * μ) • 1)⁻¹ -
          ((n : ℝ) * μ) • (designMatrix X * (designMatrix X)ᵀ + ((n : ℝ) * μ) • 1)⁻¹ := by
        rw [Matrix.mul_inv_of_invertible, ridgeCompMatrix_eq_smul_inv X hn hμ]
    _ = (designMatrix X * (designMatrix X)ᵀ) *
          (designMatrix X * (designMatrix X)ᵀ + ((n : ℝ) * μ) • 1)⁻¹ := by
        rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, add_sub_cancel_right]

end RidgePos

end Projections

/-! ### Prediction risk, noise covariance identity, and standard KRR fit -/

section RiskAndNoise

/-- In-sample prediction risk
$\mathcal{R}(f - f^*) = \frac{1}{n}\sum_{i=1}^n \mathbb{E}[(f(X_i)-f^*(X_i))^2]$
for a possibly data-dependent predictor `f : Ω → ↥𝒳 → ℝ` (`\eqref{def_risk}`). -/
noncomputable def predRisk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (X : Fin n → Ω → ↥𝒳)
    (f : Ω → ↥𝒳 → ℝ) (fStar : ↥𝒳 → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, (f ω (X i ω) - fStar (X i ω)) ^ 2 ∂P

/-- Deterministic in-sample empirical risk $\frac{1}{n}\sum_{i=1}^n (f(X_i)-f^*(X_i))^2$. -/
noncomputable def fixedPredRisk {n d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    (X : Fin n → ↥𝒳) (f fStar : ↥𝒳 → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (f (X i) - fStar (X i)) ^ 2

theorem predRisk_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (X : Fin n → Ω → ↥𝒳)
    (f : Ω → ↥𝒳 → ℝ) (fStar : ↥𝒳 → ℝ) :
    predRisk P X f fStar = (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, (f ω (X i ω) - fStar (X i ω)) ^ 2 ∂P :=
  rfl

theorem fixedPredRisk_def {n d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    (X : Fin n → ↥𝒳) (f fStar : ↥𝒳 → ℝ) :
    fixedPredRisk X f fStar = (n : ℝ)⁻¹ * ∑ i : Fin n, (f (X i) - fStar (X i)) ^ 2 := rfl

theorem fixedPredRisk_nonneg {n d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    (X : Fin n → ↥𝒳) (f fStar : ↥𝒳 → ℝ) : 0 ≤ fixedPredRisk X f fStar := by
  rw [fixedPredRisk_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For a deterministic design `X` and deterministic function `f`, `predRisk` equals
`fixedPredRisk`. -/
theorem predRisk_const_design {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    (X : Fin n → ↥𝒳) (f fStar : ↥𝒳 → ℝ) :
    predRisk P (fun i _ ↦ X i) (fun _ ↦ f) fStar = fixedPredRisk X f fStar := by
  simp [predRisk_def, fixedPredRisk_def]

/-- Fixed-design independent zero-mean noise model with variance `σ ^ 2`. -/
def IsZeroMeanVarNoise {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (ε : Ω → Fin n → ℝ) (σ : ℝ) : Prop :=
  0 ≤ σ ∧ iIndepFun (fun i ω ↦ ε ω i) P ∧
    (∀ i, MemLp (fun ω ↦ ε ω i) 2 P) ∧
    (∀ i, ∫ ω, ε ω i ∂P = 0) ∧
    (∀ i, ∫ ω, (ε ω i) ^ 2 ∂P = σ ^ 2)

theorem isZeroMeanVarNoise_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (ε : Ω → Fin n → ℝ) (σ : ℝ) :
    IsZeroMeanVarNoise P ε σ ↔
      0 ≤ σ ∧ iIndepFun (fun i ω ↦ ε ω i) P ∧
        (∀ i, MemLp (fun ω ↦ ε ω i) 2 P) ∧
        (∀ i, ∫ ω, ε ω i ∂P = 0) ∧
        (∀ i, ∫ ω, (ε ω i) ^ 2 ∂P = σ ^ 2) := Iff.rfl

theorem IsZeroMeanVarNoise.integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {ε : Ω → Fin n → ℝ} {σ : ℝ}
    (hε : IsZeroMeanVarNoise P ε σ) (i : Fin n) :
    Integrable (fun ω ↦ ε ω i) P :=
  (hε.2.2.1 i).integrable one_le_two

theorem IsZeroMeanVarNoise.integrable_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {ε : Ω → Fin n → ℝ} {σ : ℝ} (hε : IsZeroMeanVarNoise P ε σ) (i j : Fin n) :
    Integrable (fun ω ↦ ε ω i * ε ω j) P :=
  (hε.2.2.1 i).integrable_mul (hε.2.2.1 j)

theorem IsZeroMeanVarNoise.integral_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {ε : Ω → Fin n → ℝ} {σ : ℝ}
    (hε : IsZeroMeanVarNoise P ε σ) (i j : Fin n) :
    ∫ ω, ε ω i * ε ω j ∂P = if i = j then σ ^ 2 else 0 := by
  split_ifs with hij
  · subst hij
    simpa only [sq] using hε.2.2.2.2 i
  · have hind := hε.2.1.indepFun hij
    change ∫ ω, ((fun ω ↦ ε ω i) * (fun ω ↦ ε ω j)) ω ∂P = 0
    rw [IndepFun.integral_mul_eq_mul_integral hind (hε.integrable i).aestronglyMeasurable
      (hε.integrable j).aestronglyMeasurable, hε.2.2.2.1 i, hε.2.2.2.1 j, mul_zero]

/-- Expectation of a quadratic form in noise:
$\mathbb{E}[\|(A \mathcal{E})\|_2^2] = \sigma^2 \mathrm{Tr}(A^\top A)$. -/
theorem IsZeroMeanVarNoise.integral_mulVec_dotProduct_eq_trace {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {ε : Ω → Fin n → ℝ} {σ : ℝ}
    (hε : IsZeroMeanVarNoise P ε σ) (A : Matrix (Fin n) (Fin n) ℝ) :
    ∫ ω, (A *ᵥ ε ω) ⬝ᵥ (A *ᵥ ε ω) ∂P = σ ^ 2 * (Aᵀ * A).trace := by
  have hint : ∀ k i j : Fin n, Integrable (fun ω ↦ (A k i * A k j) * (ε ω i * ε ω j)) P :=
    fun k i j ↦ (hε.integrable_mul i j).const_mul _
  have hsum_eq : (fun ω ↦ (A *ᵥ ε ω) ⬝ᵥ (A *ᵥ ε ω)) =
      fun ω ↦ ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, (A k i * A k j) * (ε ω i * ε ω j) := by
    ext ω
    simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_eq, integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hint k i j]
  calc ∑ k : Fin n, ∫ ω, ∑ i : Fin n, ∑ j : Fin n, (A k i * A k j) * (ε ω i * ε ω j) ∂P
      = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          (A k i * A k j) * ∫ ω, ε ω i * ε ω j ∂P := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint k i j]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum _ fun j _ ↦ hint k i j]
        exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
    _ = ∑ k : Fin n, ∑ i : Fin n, (A k i * A k i) * σ ^ 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        simp [hε.integral_mul]
    _ = ∑ i : Fin n, ∑ k : Fin n, σ ^ 2 * (A k i * A k i) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    _ = σ ^ 2 * (Aᵀ * A).trace := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
          Finset.mul_sum]

/-- Bias-variance expectation identity for `n⁻¹ * ∫ ω, ∑ k, (v k + (A *ᵥ ε ω) k) ^ 2 ∂P`. -/
theorem IsZeroMeanVarNoise.integral_add_mulVec_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {ε : Ω → Fin n → ℝ} {σ : ℝ}
    (hε : IsZeroMeanVarNoise P ε σ) (v : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (n : ℝ)⁻¹ * ∑ k : Fin n, ∫ ω, (v k + (A *ᵥ ε ω) k) ^ 2 ∂P =
      (n : ℝ)⁻¹ * (v ⬝ᵥ v) + ((σ ^ 2) / (n : ℝ)) * (Aᵀ * A).trace := by
  have hint_sq : ∀ k, Integrable (fun ω ↦ (v k + (A *ᵥ ε ω) k) ^ 2) P := fun k ↦ by
    have hmem : MemLp (fun ω ↦ v k + (A *ᵥ ε ω) k) 2 P :=
      (memLp_const (v k)).add (by
        simpa only [Matrix.mulVec, dotProduct] using
          memLp_finsetSum _ fun j _ ↦ (hε.2.2.1 j).const_mul (A k j))
    exact (hmem.integrable_mul hmem).congr (ae_of_all _ fun ω ↦ by simp [Pi.mul_apply, sq])
  have hint_cross : ∀ k, Integrable (fun ω ↦ 2 * v k * (A *ᵥ ε ω) k) P := fun k ↦ by
    simpa only [Matrix.mulVec, dotProduct] using
      (integrable_finsetSum _ fun j _ ↦ (hε.integrable j).const_mul (A k j)).const_mul (2 * v k)
  have hint_a2 : ∀ k, Integrable (fun ω ↦ (A *ᵥ ε ω) k ^ 2) P := fun k ↦ by
    have hmem : MemLp (fun ω ↦ (A *ᵥ ε ω) k) 2 P := by
      simpa only [Matrix.mulVec, dotProduct] using
        memLp_finsetSum _ fun j _ ↦ (hε.2.2.1 j).const_mul (A k j)
    exact (hmem.integrable_mul hmem).congr (ae_of_all _ fun ω ↦ by simp [Pi.mul_apply, sq])
  have hsum_int : ∑ k : Fin n, ∫ ω, (v k + (A *ᵥ ε ω) k) ^ 2 ∂P =
      v ⬝ᵥ v + σ ^ 2 * (Aᵀ * A).trace := by
    rw [← integral_finsetSum _ fun k _ ↦ hint_sq k]
    have hexp : ∀ ω, ∑ k : Fin n, (v k + (A *ᵥ ε ω) k) ^ 2 =
        v ⬝ᵥ v + (∑ k : Fin n, 2 * v k * (A *ᵥ ε ω) k) + (A *ᵥ ε ω) ⬝ᵥ (A *ᵥ ε ω) := fun ω ↦ by
      calc ∑ k : Fin n, (v k + (A *ᵥ ε ω) k) ^ 2
          = ∑ k : Fin n, (v k ^ 2 + 2 * v k * (A *ᵥ ε ω) k + (A *ᵥ ε ω) k ^ 2) :=
            Finset.sum_congr rfl fun k _ ↦ by ring
        _ = v ⬝ᵥ v + (∑ k : Fin n, 2 * v k * (A *ᵥ ε ω) k) +
              (A *ᵥ ε ω) ⬝ᵥ (A *ᵥ ε ω) := by
            simp only [Finset.sum_add_distrib, dotProduct, sq]
    simp_rw [hexp]
    have hint1 : Integrable (fun ω ↦ v ⬝ᵥ v + ∑ k : Fin n, 2 * v k * (A *ᵥ ε ω) k) P :=
      (integrable_const _).add (integrable_finsetSum _ fun k _ ↦ hint_cross k)
    have hint2 : Integrable (fun ω ↦ (A *ᵥ ε ω) ⬝ᵥ (A *ᵥ ε ω)) P := by
      have heq : (fun ω ↦ (A *ᵥ ε ω) ⬝ᵥ (A *ᵥ ε ω)) = fun ω ↦ ∑ k : Fin n, (A *ᵥ ε ω) k ^ 2 := by
        ext ω; simp [dotProduct, sq]
      rw [heq]; exact integrable_finsetSum _ fun k _ ↦ hint_a2 k
    rw [integral_add hint1 hint2, integral_add (integrable_const _)
        (integrable_finsetSum _ fun k _ ↦ hint_cross k),
      integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul,
      hε.integral_mulVec_dotProduct_eq_trace A]
    have hzero : ∫ ω, ∑ k : Fin n, 2 * v k * (A *ᵥ ε ω) k ∂P = 0 := by
      rw [integral_finsetSum _ fun k _ ↦ hint_cross k]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [integral_const_mul]
      simp only [Matrix.mulVec, dotProduct]
      rw [integral_finsetSum _ fun j _ ↦ (hε.integrable j).const_mul _]
      have hj0 : ∀ j : Fin n, ∫ ω, A k j * ε ω j ∂P = 0 := fun j ↦ by
        rw [integral_const_mul, hε.2.2.2.1 j, mul_zero]
      simp [hj0]
    rw [hzero, add_zero]
  rw [hsum_int, mul_add]
  congr 1
  ring

/-- Standard KRR fit vector
$\wt g(\mathbb{X}) = \mathbb{K}(\mathbb{K} + \lambda \mathbb{I}_n)^{-1}\mathbb{Y}$. -/
noncomputable def krrFitVec {n : ℕ} {X : Type*} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] (pts : Fin n → X) (y : Fin n → ℝ)
    (lam : ℝ) : Fin n → ℝ :=
  (kernelMatrix H pts * (kernelMatrix H pts + lam • 1)⁻¹) *ᵥ y

theorem krrFitVec_def {n : ℕ} {X : Type*} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] (pts : Fin n → X) (y : Fin n → ℝ)
    (lam : ℝ) :
    krrFitVec H pts y lam = (kernelMatrix H pts * (kernelMatrix H pts + lam • 1)⁻¹) *ᵥ y := rfl

theorem isUnit_kernelMatrix_add_smul {n : ℕ} {X : Type*} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] (pts : Fin n → X) {lam : ℝ}
    (hlam : 0 < lam) :
    IsUnit (kernelMatrix H pts + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  simpa only [Matrix.one_mul] using
    isUnit_mul_add_smul_of_posSemidef (PosSemidef.one) (kernelMatrix_posSemidef H pts) hlam

/-- Standard KRR evaluated at the sample points equals `krrFitVec H pts y lam`. -/
theorem krrEstimator_apply_sample_eq_krrFitVec {n : ℕ} {X : Type*} (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (pts : Fin n → X) (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (fun i : Fin n ↦ RKHS.krrEstimator H pts y hlam (pts i)) = krrFitVec H pts y lam := by
  obtain ⟨α, hrep, hsys⟩ :=
    RKHS.krrEstimator_scalarId_gram_representer H (isScalarIdKernel_self H) pts y hlam
  have hrep' : RKHS.krrEstimator H pts y hlam = RKHS.kernelLinComb H pts α := by
    rw [hrep, RKHS.kernelLinComb_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← map_smul, smul_eq_mul, mul_one]
  have hfit : (fun i : Fin n ↦ RKHS.krrEstimator H pts y hlam (pts i)) =
      RKHS.sampleGramMatrix H pts *ᵥ α := by
    ext i
    rw [hrep']
    exact RKHS.kernelLinComb_apply_sample H pts α i
  have hsys' : (kernelMatrix H pts + lam • 1) *ᵥ α = ((n : ℝ)⁻¹) • y := by
    ext i
    have hi := hsys i
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [smul_eq_mul] at hi
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, kernelMatrix_def,
      Matrix.smul_mulVec, Matrix.mulVec, dotProduct, RKHS.sampleGramMatrix_apply] using hi
  let _ : Invertible (kernelMatrix H pts + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    (isUnit_kernelMatrix_add_smul H pts hlam).invertible
  have hα : α = (kernelMatrix H pts + lam • 1)⁻¹ *ᵥ (((n : ℝ)⁻¹) • y) := by
    calc α = ((kernelMatrix H pts + lam • 1)⁻¹ * (kernelMatrix H pts + lam • 1)) *ᵥ α := by
          rw [Matrix.inv_mul_of_invertible, Matrix.one_mulVec]
      _ = (kernelMatrix H pts + lam • 1)⁻¹ *ᵥ (((n : ℝ)⁻¹) • y) := by
          rw [← Matrix.mulVec_mulVec, hsys']
  rw [hfit, hα, Matrix.mulVec_mulVec, krrFitVec_def, Matrix.mulVec_smul, ← Matrix.smul_mulVec,
    ← Matrix.smul_mul, ← kernelMatrix_def]

end RiskAndNoise

end Papers.arxiv_2605_11806
