module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daran Xu, Amirhossein Taghvaei, "Causal
   Optimal Coupling for Gaussian Input-Output Distributional Data", arXiv:2604.01406 (v1),
   https://arxiv.org/abs/2604.01406. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Filtering.KalmanRecursion
public import Papers.arxiv_2604_01406.Couplings
public import Papers.arxiv_2604_01406.GaussianDisintegration

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Independence

/-!
# Linear Gaussian Causal Input-Output Model and Quadratic Cost

Formalization of the linear Gaussian causal input-output reference model, induced joint Gaussian
law and causality verification, quadratic Schrödinger bridge cost equivalence, scalar Kalman filter
state-space realization, and parameter recovery from Sections 1–3 of Daran Xu and Amirhossein
Taghvaei, *Causal Optimal Coupling for Gaussian Input-Output Distributional Data*
(`arXiv:2604.01406v1`). All results are proved under standard Lean axioms.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2604_01406

/-! ### 1. Linear Gaussian Causal Input-Output Model and System Matrices -/

/-- Discrete-time causal linear Gaussian input-output model over horizon `T`. -/
@[ext]
structure LinearGaussianIOModel (T : ℕ) where
  /-- Causal input gain weights $G_{t,s}$ ($0 \le s \le t$). -/
  gainU : (t : Fin T) → Fin (t.val + 1) → ℝ
  /-- Strictly causal output feedback weights $F_{t,s}$ ($0 \le s < t$). -/
  gainY : (t : Fin T) → Fin t.val → ℝ
  /-- Deterministic drift offset $c_t$ at each step $t$. -/
  offset : Fin T → ℝ
  /-- Additive Gaussian innovation standard deviation $\sigma_t > 0$ at each step $t$. -/
  noiseStd : Fin T → ℝ
  noiseStd_pos : ∀ t, 0 < noiseStd t

/-- Strictly lower-triangular output feedback matrix $F \in \mathbb{R}^{T \times T}$. -/
def feedbackMatrix {T : ℕ} (M : LinearGaussianIOModel T) : Matrix (Fin T) (Fin T) ℝ :=
  fun t s ↦ if h : s.val < t.val then M.gainY t ⟨s.val, h⟩ else 0

theorem feedbackMatrix_def {T : ℕ} (M : LinearGaussianIOModel T) :
    feedbackMatrix M = fun t s ↦ if h : s.val < t.val then M.gainY t ⟨s.val, h⟩ else 0 := rfl

@[simp] theorem feedbackMatrix_apply_of_lt {T : ℕ} (M : LinearGaussianIOModel T) {t s : Fin T}
    (h : s.val < t.val) : feedbackMatrix M t s = M.gainY t ⟨s.val, h⟩ := by simp [feedbackMatrix, h]

@[simp] theorem feedbackMatrix_apply_of_le {T : ℕ} (M : LinearGaussianIOModel T) {t s : Fin T}
    (h : t.val ≤ s.val) : feedbackMatrix M t s = 0 := by simp [feedbackMatrix, not_lt.mpr h]

theorem isLowerTriangular_feedbackMatrix {T : ℕ} (M : LinearGaussianIOModel T) :
    (feedbackMatrix M).IsLowerTriangular := fun _ _ h ↦ feedbackMatrix_apply_of_le M h.le

/-- Lower-triangular input gain matrix $H \in \mathbb{R}^{T \times T}$. -/
def inputMatrix {T : ℕ} (M : LinearGaussianIOModel T) : Matrix (Fin T) (Fin T) ℝ :=
  fun t s ↦ if h : s.val ≤ t.val then M.gainU t ⟨s.val, by omega⟩ else 0

theorem inputMatrix_def {T : ℕ} (M : LinearGaussianIOModel T) :
    inputMatrix M = fun t s ↦ if h : s.val ≤ t.val then M.gainU t ⟨s.val, by omega⟩ else 0 := rfl

@[simp] theorem inputMatrix_apply_of_le {T : ℕ} (M : LinearGaussianIOModel T) {t s : Fin T}
    (h : s.val ≤ t.val) : inputMatrix M t s = M.gainU t ⟨s.val, by omega⟩ := by
  simp [inputMatrix, h]

@[simp] theorem inputMatrix_apply_of_lt {T : ℕ} (M : LinearGaussianIOModel T) {t s : Fin T}
    (h : t.val < s.val) : inputMatrix M t s = 0 := by simp [inputMatrix, not_le.mpr h]

theorem isLowerTriangular_inputMatrix {T : ℕ} (M : LinearGaussianIOModel T) :
    (inputMatrix M).IsLowerTriangular := fun _ _ h ↦ inputMatrix_apply_of_lt M h

/-- Diagonal innovation scale matrix $D = \mathrm{diag}(\epsilon_0, \dots, \epsilon_{T-1})$. -/
def noiseDiagMatrix {T : ℕ} (M : LinearGaussianIOModel T) : Matrix (Fin T) (Fin T) ℝ :=
  Matrix.diagonal M.noiseStd

theorem noiseDiagMatrix_def {T : ℕ} (M : LinearGaussianIOModel T) :
    noiseDiagMatrix M = Matrix.diagonal M.noiseStd := rfl

@[simp] theorem noiseDiagMatrix_apply {T : ℕ} (M : LinearGaussianIOModel T) (t s : Fin T) :
    noiseDiagMatrix M t s = Matrix.diagonal M.noiseStd t s := rfl

theorem isLowerTriangular_one_sub_feedbackMatrix {T : ℕ} (M : LinearGaussianIOModel T) :
    (1 - feedbackMatrix M).IsLowerTriangular :=
  Matrix.blockTriangular_one.sub (isLowerTriangular_feedbackMatrix M)

@[simp] theorem det_one_sub_feedbackMatrix {T : ℕ} (M : LinearGaussianIOModel T) :
    (1 - feedbackMatrix M).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (isLowerTriangular_one_sub_feedbackMatrix M)]
  exact Finset.prod_eq_one fun t _ ↦ by simp

theorem isUnit_one_sub_feedbackMatrix {T : ℕ} (M : LinearGaussianIOModel T) :
    IsUnit (1 - feedbackMatrix M) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [det_one_sub_feedbackMatrix]; exact isUnit_one)

/-- Resolvent matrix $(I - F)^{-1}$. -/
def resolventMatrix {T : ℕ} (M : LinearGaussianIOModel T) : Matrix (Fin T) (Fin T) ℝ :=
  (1 - feedbackMatrix M)⁻¹

theorem resolventMatrix_def {T : ℕ} (M : LinearGaussianIOModel T) :
    resolventMatrix M = (1 - feedbackMatrix M)⁻¹ := rfl

theorem isLowerTriangular_resolventMatrix {T : ℕ} (M : LinearGaussianIOModel T) :
    (resolventMatrix M).IsLowerTriangular := by
  let _ : Invertible (1 - feedbackMatrix M) := (isUnit_one_sub_feedbackMatrix M).invertible
  exact Matrix.blockTriangular_inv_of_blockTriangular (isLowerTriangular_one_sub_feedbackMatrix M)

@[simp] theorem one_sub_feedbackMatrix_mul_resolventMatrix {T : ℕ} (M : LinearGaussianIOModel T) :
    (1 - feedbackMatrix M) * resolventMatrix M = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (by simp))

@[simp] theorem resolventMatrix_mul_one_sub_feedbackMatrix {T : ℕ} (M : LinearGaussianIOModel T) :
    resolventMatrix M * (1 - feedbackMatrix M) = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by simp))

/-- Causal input-to-output transfer matrix $\Phi_U = (I - F)^{-1} H$. -/
def transferMatrix {T : ℕ} (M : LinearGaussianIOModel T) : Matrix (Fin T) (Fin T) ℝ :=
  resolventMatrix M * inputMatrix M

theorem transferMatrix_def {T : ℕ} (M : LinearGaussianIOModel T) :
    transferMatrix M = resolventMatrix M * inputMatrix M := rfl

theorem isLowerTriangular_transferMatrix {T : ℕ} (M : LinearGaussianIOModel T) :
    (transferMatrix M).IsLowerTriangular :=
  (isLowerTriangular_resolventMatrix M).mul (isLowerTriangular_inputMatrix M)

@[simp] theorem one_sub_feedbackMatrix_mul_transferMatrix {T : ℕ} (M : LinearGaussianIOModel T) :
    (1 - feedbackMatrix M) * transferMatrix M = inputMatrix M := by
  rw [transferMatrix_def, ← Matrix.mul_assoc, one_sub_feedbackMatrix_mul_resolventMatrix,
    Matrix.one_mul]

/-- Noise transfer matrix $\Phi_w = (I - F)^{-1} D$. -/
def modelNoiseMatrix {T : ℕ} (M : LinearGaussianIOModel T) : Matrix (Fin T) (Fin T) ℝ :=
  resolventMatrix M * noiseDiagMatrix M

theorem modelNoiseMatrix_def {T : ℕ} (M : LinearGaussianIOModel T) :
    modelNoiseMatrix M = resolventMatrix M * noiseDiagMatrix M := rfl

theorem isLowerTriangular_modelNoiseMatrix {T : ℕ} (M : LinearGaussianIOModel T) :
    (modelNoiseMatrix M).IsLowerTriangular :=
  (isLowerTriangular_resolventMatrix M).mul
    (fun _ _ h ↦ Matrix.diagonal_apply_ne M.noiseStd h.ne')

/-! ### 2. Induced Joint Gaussian Measure and Causality Criterion -/

private lemma sum_ite_fin_castLE {n T : ℕ} (hn : n ≤ T) (f : Fin n → ℝ) (j : Fin T) :
    (∑ b : Fin n, if (Fin.castLE hn b : Fin T) = j then f b else 0) =
      if h : j.val < n then f ⟨j.val, h⟩ else 0 := by
  by_cases hj : j.val < n
  · simp only [hj, ↓reduceDIte]
    rw [Finset.sum_eq_single (⟨j.val, hj⟩ : Fin n)]
    · simp
    · intro b _ hb
      simp [show (Fin.castLE hn b : Fin T) ≠ j from
        fun h ↦ hb (Fin.ext (congrArg (Fin.val : Fin T → ℕ) h))]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hj, ↓reduceDIte]
    exact Finset.sum_eq_zero fun b _ ↦ by
      simp [show (Fin.castLE hn b : Fin T) ≠ j from
        fun h ↦ absurd (congrArg (Fin.val : Fin T → ℕ) h ▸ b.isLt) hj]

private lemma toEuclideanLin_apply {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) (i : ι) :
    (A.toEuclideanLin x) i = ∑ j : κ, A i j * x j := by
  have h : (A.toEuclideanLin x).ofLp = A.mulVec x.ofLp := by
    simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A x
  change (A.toEuclideanLin x).ofLp i = _; rw [h, Matrix.mulVec, dotProduct]

private lemma inner_transpose_mul_toEuclideanLin {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix κ ι ℝ) (B : Matrix κ κ ℝ)
    (x : EuclideanSpace ℝ ι) :
    ⟪x, (Aᵀ * B * A).toEuclideanLin x⟫ =
      ⟪A.toEuclideanLin x, B.toEuclideanLin (A.toEuclideanLin x)⟫ := by
  have hadj : ∀ (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ),
      ⟪u, Aᵀ.toEuclideanLin v⟫ = ⟪A.toEuclideanLin u, v⟫ := fun u v ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_apply,
      Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h1 : (Aᵀ * B * A).toEuclideanLin x =
      Aᵀ.toEuclideanLin (B.toEuclideanLin (A.toEuclideanLin x)) := by
    change ((Aᵀ * B * A).toEuclideanLin) x =
      (Aᵀ.toEuclideanLin.comp (B.toEuclideanLin.comp A.toEuclideanLin)) x
    rw [Matrix.mul_assoc, ← Matrix.toLpLin_mul, ← Matrix.toLpLin_mul]
  rw [h1, hadj]

private lemma fromBlocks_submatrix_eq {ι κ : Type*} (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) :
    Matrix.fromBlocks (S.submatrix Sum.inl Sum.inl) (S.submatrix Sum.inl Sum.inr)
      (S.submatrix Sum.inr Sum.inl) (S.submatrix Sum.inr Sum.inr) = S := by
  ext (i | i) (j | j) <;> rfl

private lemma det_resolventMatrix {T : ℕ} (M : LinearGaussianIOModel T) :
    (resolventMatrix M).det = 1 := by
  have h := congrArg Matrix.det (one_sub_feedbackMatrix_mul_resolventMatrix M)
  rwa [Matrix.det_mul, det_one_sub_feedbackMatrix, one_mul, Matrix.det_one] at h

private def modelAffineMat {T : ℕ} (M : LinearGaussianIOModel T) :
    Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ :=
  Matrix.fromBlocks 1 0 (transferMatrix M) (modelNoiseMatrix M)

private def modelAffineInvMat {T : ℕ} (M : LinearGaussianIOModel T) :
    Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ :=
  let invD := Matrix.diagonal fun t ↦ (M.noiseStd t)⁻¹
  Matrix.fromBlocks 1 0 (-(invD * inputMatrix M)) (invD * (1 - feedbackMatrix M))

private lemma modelAffineMat_mul_inv {T : ℕ} (M : LinearGaussianIOModel T) :
    modelAffineMat M * modelAffineInvMat M = 1 := by
  have hD : noiseDiagMatrix M * Matrix.diagonal (fun t ↦ (M.noiseStd t)⁻¹) = 1 := by
    rw [noiseDiagMatrix_def, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j <;> simp [hij, (M.noiseStd_pos _).ne', Matrix.one_apply]
  have h21 : transferMatrix M + -(modelNoiseMatrix M *
      (Matrix.diagonal (fun t ↦ (M.noiseStd t)⁻¹) * inputMatrix M)) = 0 := by
    rw [modelNoiseMatrix_def, ← Matrix.mul_assoc, Matrix.mul_assoc (resolventMatrix M), hD,
      Matrix.mul_one, ← transferMatrix_def, add_neg_cancel]
  have h22 : modelNoiseMatrix M *
      (Matrix.diagonal (fun t ↦ (M.noiseStd t)⁻¹) * (1 - feedbackMatrix M)) = 1 := by
    rw [modelNoiseMatrix_def, ← Matrix.mul_assoc, Matrix.mul_assoc (resolventMatrix M), hD,
      Matrix.mul_one, resolventMatrix_mul_one_sub_feedbackMatrix]
  dsimp only [modelAffineMat, modelAffineInvMat]; rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    Matrix.mul_neg, h21, h22]
  ext (i | i) (j | j) <;> simp [Matrix.one_apply]

private lemma modelAffineInvMat_mul {T : ℕ} (M : LinearGaussianIOModel T) :
    modelAffineInvMat M * modelAffineMat M = 1 := by
  have hD : Matrix.diagonal (fun t ↦ (M.noiseStd t)⁻¹) * noiseDiagMatrix M = 1 := by
    rw [noiseDiagMatrix_def, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j <;> simp [hij, (M.noiseStd_pos _).ne', Matrix.one_apply]
  have h21 : -(Matrix.diagonal (fun t ↦ (M.noiseStd t)⁻¹) * inputMatrix M) +
      Matrix.diagonal (fun t ↦ (M.noiseStd t)⁻¹) *
        (1 - feedbackMatrix M) * transferMatrix M = 0 := by
    rw [Matrix.mul_assoc, one_sub_feedbackMatrix_mul_transferMatrix, neg_add_cancel]
  have h22 : Matrix.diagonal (fun t ↦ (M.noiseStd t)⁻¹) * (1 - feedbackMatrix M) *
      modelNoiseMatrix M = 1 := by
    rw [modelNoiseMatrix_def, ← Matrix.mul_assoc, Matrix.mul_assoc (Matrix.diagonal _),
      one_sub_feedbackMatrix_mul_resolventMatrix, Matrix.mul_one, hD]
  dsimp only [modelAffineMat, modelAffineInvMat]; rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, h21, h22,
    Matrix.fromBlocks_one]

private lemma isUnit_modelAffineMat {T : ℕ} (M : LinearGaussianIOModel T) :
    IsUnit (modelAffineMat M) :=
  ⟨⟨modelAffineMat M, modelAffineInvMat M, modelAffineMat_mul_inv M, modelAffineInvMat_mul M⟩, rfl⟩

/-- Joint mean vector $m^\gamma = (m^\mu, \Phi_U m^\mu + (I - F)^{-1} b)$ induced by `M`. -/
def modelJointMean {T : ℕ} (M : LinearGaussianIOModel T) (mμ : PathSpace T) :
    EuclideanSpace ℝ (Fin T ⊕ Fin T) :=
  EuclideanSpace.sumEquivProd.symm
    (mμ, (transferMatrix M).toEuclideanLin mμ +
      (resolventMatrix M).toEuclideanLin (WithLp.toLp 2 M.offset))

theorem modelJointMean_def {T : ℕ} (M : LinearGaussianIOModel T) (mμ : PathSpace T) :
    modelJointMean M mμ = EuclideanSpace.sumEquivProd.symm
      (mμ, (transferMatrix M).toEuclideanLin mμ +
        (resolventMatrix M).toEuclideanLin (WithLp.toLp 2 M.offset)) := rfl

theorem modelJointMean_fst {T : ℕ} (M : LinearGaussianIOModel T) (mμ : PathSpace T) :
    (EuclideanSpace.sumEquivProd (modelJointMean M mμ)).1 = mμ := by
  rw [modelJointMean_def, ContinuousLinearEquiv.apply_symm_apply]

theorem modelJointMean_snd {T : ℕ} (M : LinearGaussianIOModel T) (mμ : PathSpace T) :
    (EuclideanSpace.sumEquivProd (modelJointMean M mμ)).2 =
      (transferMatrix M).toEuclideanLin mμ +
        (resolventMatrix M).toEuclideanLin (WithLp.toLp 2 M.offset) := by
  rw [modelJointMean_def, ContinuousLinearEquiv.apply_symm_apply]

/-- Joint covariance matrix $\Sigma^\gamma$ induced by `M`. -/
def modelJointCov {T : ℕ} (M : LinearGaussianIOModel T) (Sμ : Matrix (Fin T) (Fin T) ℝ) :
    Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ :=
  Matrix.fromBlocks Sμ (Sμ * (transferMatrix M)ᵀ) (transferMatrix M * Sμ)
    (transferMatrix M * Sμ * (transferMatrix M)ᵀ + modelNoiseMatrix M * (modelNoiseMatrix M)ᵀ)

theorem modelJointCov_def {T : ℕ} (M : LinearGaussianIOModel T) (Sμ : Matrix (Fin T) (Fin T) ℝ) :
    modelJointCov M Sμ =
      Matrix.fromBlocks Sμ (Sμ * (transferMatrix M)ᵀ) (transferMatrix M * Sμ)
        (transferMatrix M * Sμ * (transferMatrix M)ᵀ +
          modelNoiseMatrix M * (modelNoiseMatrix M)ᵀ) := rfl

private lemma modelJointCov_eq_congruence {T : ℕ} (M : LinearGaussianIOModel T)
    (Sμ : Matrix (Fin T) (Fin T) ℝ) :
    modelJointCov M Sμ =
      modelAffineMat M * Matrix.fromBlocks Sμ 0 0 1 * star (modelAffineMat M) := by
  have hstar : star (modelAffineMat M) =
      Matrix.fromBlocks 1 (transferMatrix M)ᵀ 0 (modelNoiseMatrix M)ᵀ := by
    ext (i | i) (j | j) <;> simp [modelAffineMat, Matrix.star_apply, Matrix.one_apply, eq_comm]
  rw [hstar, modelAffineMat, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, zero_add, Matrix.mul_assoc, modelJointCov_def]

private lemma posDef_fromBlocks_diag_local {ι κ : Type*} [Finite ι] [Finite κ]
    {A : Matrix ι ι ℝ} {D : Matrix κ κ ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    (Matrix.fromBlocks A 0 0 D).PosDef := by
  classical
  let _ := Fintype.ofFinite ι; let _ := Fintype.ofFinite κ
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.isHermitian_fromBlocks_iff]
    exact ⟨hA.isHermitian, Matrix.conjTranspose_zero, Matrix.conjTranspose_zero, hD.isHermitian⟩
  · have hsum : (x ∘ Sum.inl) ≠ 0 ∨ (x ∘ Sum.inr) ≠ 0 := by
      by_contra h; push Not at h
      exact hx (funext fun i ↦ by
        rcases i with i | i
        · exact congrFun h.1 i
        · exact congrFun h.2 i)
    rw [← Sum.elim_comp_inl_inr x, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
    simp only [Matrix.zero_mulVec, add_zero, zero_add]
    rcases hsum with hl | hr
    · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos hl)
        (hD.posSemidef.dotProduct_mulVec_nonneg _)
    · exact add_pos_of_nonneg_of_pos (hA.posSemidef.dotProduct_mulVec_nonneg _)
        (hD.dotProduct_mulVec_pos hr)

theorem posDef_modelJointCov {T : ℕ} (M : LinearGaussianIOModel T)
    {Sμ : Matrix (Fin T) (Fin T) ℝ} (hSμ : Sμ.PosDef) : (modelJointCov M Sμ).PosDef := by
  rw [modelJointCov_eq_congruence]
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff (isUnit_modelAffineMat M)).mpr
    (posDef_fromBlocks_diag_local hSμ Matrix.PosDef.one)

theorem det_modelJointCov {T : ℕ} (M : LinearGaussianIOModel T) (Sμ : Matrix (Fin T) (Fin T) ℝ) :
    (modelJointCov M Sμ).det = (∏ t : Fin T, M.noiseStd t) ^ 2 * Sμ.det := by
  have hdetA : (modelAffineMat M).det = ∏ t : Fin T, M.noiseStd t := by
    rw [modelAffineMat, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul,
      modelNoiseMatrix_def, Matrix.det_mul, det_resolventMatrix, one_mul,
      noiseDiagMatrix_def, Matrix.det_diagonal]
  rw [modelJointCov_eq_congruence, Matrix.det_mul, Matrix.det_mul,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.det_transpose, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one, hdetA]; ring

/-- Joint Gaussian reference measure $\gamma$ on `JointPathSpace T` induced by `M`. -/
def modelJointMeasure {T : ℕ} (M : LinearGaussianIOModel T) (mμ : PathSpace T)
    (Sμ : Matrix (Fin T) (Fin T) ℝ) : Measure (JointPathSpace T) :=
  jointGaussianMeasure (modelJointMean M mμ) (modelJointCov M Sμ)

theorem modelJointMeasure_def {T : ℕ} (M : LinearGaussianIOModel T) (mμ : PathSpace T)
    (Sμ : Matrix (Fin T) (Fin T) ℝ) :
    modelJointMeasure M mμ Sμ = jointGaussianMeasure (modelJointMean M mμ) (modelJointCov M Sμ) :=
  rfl

instance instIsProbabilityMeasureModelJointMeasure {T : ℕ} (M : LinearGaussianIOModel T)
    (mμ : PathSpace T) (Sμ : Matrix (Fin T) (Fin T) ℝ) :
    IsProbabilityMeasure (modelJointMeasure M mμ Sμ) := by
  rw [modelJointMeasure_def]; infer_instance

theorem fst_modelJointMeasure {T : ℕ} (M : LinearGaussianIOModel T) (mμ : PathSpace T)
    {Sμ : Matrix (Fin T) (Fin T) ℝ} (hSμ : Sμ.PosDef) :
    (modelJointMeasure M mμ Sμ).fst = multivariateGaussian mμ Sμ := by
  rw [modelJointMeasure_def, fst_jointGaussianMeasure _ (posDef_modelJointCov M hSμ).posSemidef,
    modelJointMean_fst]; rfl

/-- Conditional cross-covariance $\mathrm{Cov}(Y_{1:k}, U_{k+1:T} \mid U_{1:k})$ at cutoff `k`. -/
def causalCondCrossCov {T : ℕ} (S : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ)
    (k : ℕ) (hk : k ≤ T) : Matrix (Fin k) (Fin (T - k)) ℝ :=
  let idxY : Fin k → Fin T ⊕ Fin T := fun i ↦ Sum.inr (Fin.castLE hk i)
  let idxUsuf : Fin (T - k) → Fin T ⊕ Fin T := fun i ↦ Sum.inl ⟨k + i.val, by omega⟩
  let idxUpre : Fin k → Fin T ⊕ Fin T := fun i ↦ Sum.inl (Fin.castLE hk i)
  S.submatrix idxY idxUsuf -
    S.submatrix idxY idxUpre * (S.submatrix idxUpre idxUpre)⁻¹ * S.submatrix idxUpre idxUsuf

theorem causalCondCrossCov_def {T : ℕ} (S : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ)
    (k : ℕ) (hk : k ≤ T) :
    causalCondCrossCov S k hk =
      let idxY : Fin k → Fin T ⊕ Fin T := fun i ↦ Sum.inr (Fin.castLE hk i)
      let idxUsuf : Fin (T - k) → Fin T ⊕ Fin T := fun i ↦ Sum.inl ⟨k + i.val, by omega⟩
      let idxUpre : Fin k → Fin T ⊕ Fin T := fun i ↦ Sum.inl (Fin.castLE hk i)
      S.submatrix idxY idxUsuf -
        S.submatrix idxY idxUpre * (S.submatrix idxUpre idxUpre)⁻¹ *
          S.submatrix idxUpre idxUsuf := rfl

private lemma isProbabilityMeasure_map_of_measurable {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (P : Measure Ω) [IsProbabilityMeasure P] {R : Ω → α}
    (hR : Measurable R) : IsProbabilityMeasure (P.map R) :=
  ⟨by rw [Measure.map_apply hR MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private def condParamKernel {Ω α γ β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace γ] [MeasurableSpace β] (P : Measure Ω) [IsProbabilityMeasure P]
    (R : Ω → α) (hR : Measurable R) {f : α → γ → β} (hf : Measurable (Function.uncurry f)) :
    Kernel γ β where
  toFun w := (P.map R).map (fun r ↦ f r w)
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    have := isProbabilityMeasure_map_of_measurable P hR
    have hm : ∀ w, Measurable (fun r ↦ f r w) := fun w ↦
      hf.comp (measurable_id.prodMk measurable_const)
    have h1 : ∀ w, ((P.map R).map (fun r ↦ f r w)) s =
        ∫⁻ r, ((fun r' ↦ f r' w) ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) r ∂(P.map R) := fun w ↦ by
      rw [Measure.map_apply (hm w) hs, lintegral_indicator (hm w hs), lintegral_const, one_mul,
        Measure.restrict_apply_univ]
    simp_rw [h1]; exact Measurable.lintegral_prod_left ((measurable_const.indicator hs).comp hf)

private instance instIsMarkovKernelCondParamKernel {Ω α γ β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace γ] [MeasurableSpace β] (P : Measure Ω)
    [IsProbabilityMeasure P] (R : Ω → α) (hR : Measurable R)
    {f : α → γ → β} (hf : Measurable (Function.uncurry f)) :
    IsMarkovKernel (condParamKernel P R hR hf) where
  isProbabilityMeasure w := by
    have := isProbabilityMeasure_map_of_measurable P hR
    change IsProbabilityMeasure ((P.map R).map _); infer_instance

private lemma condIndepFun_comp_of_indepFun
    {Ω α₁ α₂ γ β₁ β₂ : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    [MeasurableSpace β₁] [StandardBorelSpace β₁] [Nonempty β₁]
    [MeasurableSpace β₂] [StandardBorelSpace β₂] [Nonempty β₂]
    {P : Measure Ω} [IsProbabilityMeasure P] {R₁ : Ω → α₁} {R₂ : Ω → α₂} {W : Ω → γ}
    (hR₁ : Measurable R₁) (hR₂ : Measurable R₂) (hW : Measurable W)
    (hIndW : IndepFun (fun ω ↦ (R₁ ω, R₂ ω)) W P) (hIndR : IndepFun R₁ R₂ P)
    {f₁ : α₁ → γ → β₁} {f₂ : α₂ → γ → β₂}
    (hf₁ : Measurable (Function.uncurry f₁)) (hf₂ : Measurable (Function.uncurry f₂)) :
    CondIndepFun (MeasurableSpace.comap W inferInstance) hW.comap_le
      (fun ω ↦ f₁ (R₁ ω) (W ω)) (fun ω ↦ f₂ (R₂ ω) (W ω)) P := by
  have := isProbabilityMeasure_map_of_measurable P hR₁
  have := isProbabilityMeasure_map_of_measurable P hR₂
  let X₁ : Ω → β₁ := fun ω ↦ f₁ (R₁ ω) (W ω); let X₂ : Ω → β₂ := fun ω ↦ f₂ (R₂ ω) (W ω)
  have hX₁ : Measurable X₁ := hf₁.comp (hR₁.prodMk hW)
  have hX₂ : Measurable X₂ := hf₂.comp (hR₂.prodMk hW)
  let κ₁ := condParamKernel P R₁ hR₁ hf₁; let κ₂ := condParamKernel P R₂ hR₂ hf₂
  have hlaw_triple : P.map (fun ω ↦ (W ω, (R₁ ω, R₂ ω))) =
      (P.map W).prod ((P.map R₁).prod (P.map R₂)) := by
    rw [hIndW.symm.map_prod_eq_prod_map_map hW.aemeasurable (hR₁.prodMk hR₂).aemeasurable,
      hIndR.map_prod_eq_prod_map_map hR₁.aemeasurable hR₂.aemeasurable]
  let Φ : γ × (α₁ × α₂) → γ × β₂ × β₁ := fun p ↦ (p.1, f₂ p.2.2 p.1, f₁ p.2.1 p.1)
  have hΦ : Measurable Φ := measurable_fst.prodMk
    ((hf₂.comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst)).prodMk
      (hf₁.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)))
  have hlaw_W21 : P.map (fun ω ↦ (W ω, X₂ ω, X₁ ω)) =
      ((P.map W).prod ((P.map R₁).prod (P.map R₂))).map Φ := by
    rw [← hlaw_triple, Measure.map_map hΦ (hW.prodMk (hR₁.prodMk hR₂))]; rfl
  have hlaw_prodKernel : ((P.map W).prod ((P.map R₁).prod (P.map R₂))).map Φ =
      (Kernel.id ×ₖ (κ₂ ×ₖ κ₁)) ∘ₘ (P.map W) := by
    ext A hA
    rw [Measure.map_apply hΦ hA, Measure.bind_apply hA (by fun_prop), Measure.prod_apply (hΦ hA)]
    refine lintegral_congr fun w ↦ ?_
    rw [Kernel.prod_apply, Measure.prod_apply hA, Kernel.id_apply, lintegral_dirac,
      Kernel.prod_apply, Measure.prod_apply (measurable_prodMk_left hA),
      Measure.prod_apply_symm (measurable_prodMk_left (hΦ hA))]
    have hm₂ : Measurable (fun r ↦ f₂ r w) := hf₂.comp (measurable_id.prodMk measurable_const)
    have hm₁ : Measurable (fun r ↦ f₁ r w) := hf₁.comp (measurable_id.prodMk measurable_const)
    have hstep : ∀ y : α₂, (P.map R₁) ((fun x ↦ (x, y)) ⁻¹' (Prod.mk w ⁻¹' (Φ ⁻¹' A))) =
        (κ₁ w) (Prod.mk (f₂ y w) ⁻¹' (Prod.mk w ⁻¹' A)) := fun y ↦ by
      dsimp only [κ₁, condParamKernel, Kernel.coe_mk]
      rw [Measure.map_apply hm₁ (measurable_prodMk_left (measurable_prodMk_left hA))]; rfl
    simp_rw [hstep]; dsimp only [κ₂, condParamKernel, Kernel.coe_mk]
    have hmeas_g : Measurable (fun x : β₂ ↦ (κ₁ w) (Prod.mk x ⁻¹' (Prod.mk w ⁻¹' A))) := by
      have heq : (fun x : β₂ ↦ (κ₁ w) (Prod.mk x ⁻¹' (Prod.mk w ⁻¹' A))) = fun x ↦
          ∫⁻ r₁, (Prod.mk w ⁻¹' A).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, f₁ r₁ w) ∂(P.map R₁) := by
        ext x; dsimp only [κ₁, condParamKernel, Kernel.coe_mk]
        have hind : ∀ r₁, (Prod.mk w ⁻¹' A).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, f₁ r₁ w) =
            ((fun r ↦ f₁ r w) ⁻¹' (Prod.mk x ⁻¹' (Prod.mk w ⁻¹' A))).indicator
              (fun _ ↦ (1 : ℝ≥0∞)) r₁ := fun _ ↦ rfl
        simp_rw [hind]
        rw [Measure.map_apply hm₁ (measurable_prodMk_left (measurable_prodMk_left hA)),
          lintegral_indicator (hm₁ (measurable_prodMk_left (measurable_prodMk_left hA))),
          lintegral_const, one_mul, Measure.restrict_apply_univ]
      rw [heq]
      exact Measurable.lintegral_prod_left ((measurable_const.indicator
        (measurable_prodMk_left hA)).comp (measurable_snd.prodMk (hm₁.comp measurable_fst)))
    rw [lintegral_map hmeas_g hm₂]
  have hcd₁ : condDistrib X₁ W P =ᵐ[P.map W] κ₁ := by
    refine (condDistrib_ae_eq_iff_measure_eq_compProd hW.aemeasurable hX₁.aemeasurable _).mpr ?_
    have h1 : P.map (fun ω ↦ (W ω, X₁ ω)) =
        (P.map (fun ω ↦ (W ω, X₂ ω, X₁ ω))).map (fun q ↦ (q.1, q.2.2)) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
    have hm1 : Measurable (fun q : γ × β₂ × β₁ ↦ (q.1, q.2.2)) := by fun_prop
    rw [h1, hlaw_W21, hlaw_prodKernel]; ext A hA
    rw [Measure.map_apply hm1 hA, Measure.compProd_apply hA,
      Measure.bind_apply (hm1 hA) (by fun_prop)]
    refine lintegral_congr fun w ↦ ?_
    rw [Kernel.prod_apply, Measure.prod_apply (hm1 hA), Kernel.id_apply, lintegral_dirac,
      Kernel.prod_apply, Measure.prod_apply (measurable_prodMk_left (hm1 hA))]
    change ∫⁻ _ : β₂, (κ₁ w) (Prod.mk w ⁻¹' A) ∂(κ₂ w) = _
    rw [lintegral_const, measure_univ, mul_one]
  have hcd₂ : condDistrib X₂ W P =ᵐ[P.map W] κ₂ := by
    refine (condDistrib_ae_eq_iff_measure_eq_compProd hW.aemeasurable hX₂.aemeasurable _).mpr ?_
    have h2 : P.map (fun ω ↦ (W ω, X₂ ω)) =
        (P.map (fun ω ↦ (W ω, X₂ ω, X₁ ω))).map (fun q ↦ (q.1, q.2.1)) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
    let m2 : γ × β₂ × β₁ → γ × β₂ := fun q ↦ (q.1, q.2.1)
    have hm2 : Measurable m2 := by fun_prop
    rw [h2, hlaw_W21, hlaw_prodKernel]; ext A hA
    rw [Measure.map_apply hm2 hA, Measure.compProd_apply hA,
      Measure.bind_apply (hm2 hA) (by fun_prop)]
    refine lintegral_congr fun w ↦ ?_
    rw [Kernel.prod_apply, Measure.prod_apply (hm2 hA), Kernel.id_apply, lintegral_dirac,
      Kernel.prod_apply, Measure.prod_apply (measurable_prodMk_left (hm2 hA))]
    have hinner : ∀ r₂, (κ₁ w) (Prod.mk r₂ ⁻¹' (Prod.mk w ⁻¹' (m2 ⁻¹' A))) =
        (Prod.mk w ⁻¹' A).indicator (fun _ ↦ (1 : ℝ≥0∞)) r₂ := fun r₂ ↦ by
      by_cases hr₂ : (w, r₂) ∈ A
      · have huniv : Prod.mk r₂ ⁻¹' (Prod.mk w ⁻¹' (m2 ⁻¹' A)) = Set.univ :=
          Set.ext fun b₁ ↦ by simp [m2, hr₂]
        rw [huniv, measure_univ, Set.indicator_of_mem (show r₂ ∈ Prod.mk w ⁻¹' A from hr₂)]
      · have hempty : Prod.mk r₂ ⁻¹' (Prod.mk w ⁻¹' (m2 ⁻¹' A)) = ∅ :=
          Set.ext fun b₁ ↦ by simp [m2, hr₂]
        rw [hempty, measure_empty, Set.indicator_of_notMem (show r₂ ∉ Prod.mk w ⁻¹' A from hr₂)]
    simp_rw [hinner]
    rw [lintegral_indicator (measurable_prodMk_left hA), lintegral_const, one_mul]
    exact Measure.restrict_apply_univ _
  refine ((condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib hX₂ hX₁ hW).mpr ?_).symm
  rw [hlaw_W21, hlaw_prodKernel]; ext A hA
  rw [Measure.bind_apply hA (by fun_prop), Measure.bind_apply hA (by fun_prop)]
  refine lintegral_congr_ae ?_
  filter_upwards [hcd₁, hcd₂] with w hw₁ hw₂
  simp only [Kernel.prod_apply, Kernel.id_apply, hw₁, hw₂]

/-- **Gaussian conditional independence criterion**: `jointGaussianMeasure m S` (`hS : S.PosDef`)
is a causal coupling whenever `causalCondCrossCov S k hk` vanishes at every cutoff `k ≤ T`. -/
theorem isCausalCoupling_of_causalCondCrossCov_eq_zero {T : ℕ}
    (m : EuclideanSpace ℝ (Fin T ⊕ Fin T))
    {S : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ} (hS : S.PosDef)
    (hcausal : ∀ (k : ℕ) (hk : k ≤ T), causalCondCrossCov S k hk = 0) :
    IsCausalCoupling (jointGaussianMeasure m S) := by
  rw [isCausalCoupling_iff]; intro k hk
  let μ := jointGaussianMeasure m S
  let idx : (Fin k ⊕ Fin (T - k)) ⊕ Fin k → Fin T ⊕ Fin T :=
    Sum.elim (Sum.elim (fun i ↦ Sum.inr (Fin.castLE hk i))
      (fun i ↦ Sum.inl ⟨k + i.val, by omega⟩)) (fun i ↦ Sum.inl (Fin.castLE hk i))
  have hidx_inj : Function.Injective idx := by
    intro a b h; rcases a with (i | i) | i <;> rcases b with (j | j) | j <;>
      simp only [idx, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq,
        Fin.ext_iff, Fin.val_castLE, reduceCtorEq] at h
    · exact congrArg (Sum.inl ∘ Sum.inl) (Fin.ext h)
    · exact congrArg (Sum.inl ∘ Sum.inr) (Fin.ext (by omega))
    · have hi := i.isLt; have hj := j.isLt; omega
    · have hi := i.isLt; have hj := j.isLt; omega
    · exact congrArg Sum.inr (Fin.ext h)
  let m' : EuclideanSpace ℝ ((Fin k ⊕ Fin (T - k)) ⊕ Fin k) := WithLp.toLp 2 fun a ↦ m (idx a)
  let S' : Matrix ((Fin k ⊕ Fin (T - k)) ⊕ Fin k) ((Fin k ⊕ Fin (T - k)) ⊕ Fin k) ℝ :=
    S.submatrix idx idx
  have hS' : S'.PosDef := hS.submatrix hidx_inj
  have hS'₂₂ : (S'.submatrix Sum.inr Sum.inr).PosDef := posDef_submatrix_inr hS'
  let X : JointPathSpace T → EuclideanSpace ℝ ((Fin k ⊕ Fin (T - k)) ⊕ Fin k) :=
    fun z ↦ WithLp.toLp 2 fun a ↦ (EuclideanSpace.sumEquivProd.symm z) (idx a)
  have hX_law : HasLaw X (multivariateGaussian m' S') μ := by
    refine ⟨by fun_prop, ?_⟩; dsimp only [μ]; rw [jointGaussianMeasure_def]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    have hcomp : X ∘ EuclideanSpace.sumEquivProd =
        fun x : EuclideanSpace ℝ (Fin T ⊕ Fin T) ↦ WithLp.toLp 2 fun a ↦ x (idx a) := by
      funext x; exact PiLp.ext fun a ↦ by
        simp only [Function.comp_apply, X, WithLp.ofLp_toLp]
        cases idx a <;> rfl
    rw [hcomp]; exact map_comp_multivariateGaussian m hS.posSemidef idx
  let K : Matrix (Fin k ⊕ Fin (T - k)) (Fin k) ℝ :=
    S'.submatrix Sum.inl Sum.inr * (S'.submatrix Sum.inr Sum.inr)⁻¹
  let Rvec : JointPathSpace T → EuclideanSpace ℝ (Fin k ⊕ Fin (T - k)) :=
    fun z ↦ (EuclideanSpace.sumEquivProd (X z)).1 - (EuclideanSpace.sumEquivProd m').1 -
      K.toEuclideanLin ((EuclideanSpace.sumEquivProd (X z)).2 - (EuclideanSpace.sumEquivProd m').2)
  let R₁ : JointPathSpace T → PathSpace k := fun z ↦ (EuclideanSpace.sumEquivProd (Rvec z)).1
  let R₂ : JointPathSpace T → PathSpace (T - k) := fun z ↦ (EuclideanSpace.sumEquivProd (Rvec z)).2
  let W : JointPathSpace T → PathSpace k := fun z ↦ prefixVec k hk z.1
  have hW_eq : W = fun z ↦ (EuclideanSpace.sumEquivProd (X z)).2 := by
    funext z; exact PiLp.ext fun _ ↦ rfl
  have hIndW : IndepFun (fun z ↦ (R₁ z, R₂ z)) W μ := by
    have hres := hX_law.indepFun_gaussianResidual
    rw [Matrix.covariancePseudoInverse_of_posDef hS'₂₂] at hres
    rw [hW_eq]; exact hres.comp EuclideanSpace.sumEquivProd.continuous.measurable measurable_id
  let Lres : Matrix (Fin k ⊕ Fin (T - k)) ((Fin k ⊕ Fin (T - k)) ⊕ Fin k) ℝ :=
    Matrix.fromCols 1 (-K)
  have hRvec_lin : Rvec = fun z ↦ Lres.toEuclideanLin (X z - m') := by
    funext z; refine PiLp.ext fun i ↦ ?_; rcases i with i | i <;>
    · dsimp only [Rvec]; simp only [PiLp.sub_apply]
      rw [toEuclideanLin_apply, toEuclideanLin_apply]
      simp [Lres, Fintype.sum_sum_type, Matrix.one_apply, sub_eq_add_neg]
  have hRvec_law : HasLaw Rvec (multivariateGaussian 0 S'.gaussianCondCov) μ := by
    rw [hRvec_lin]
    have hshift : HasLaw (fun z ↦ X z - m') (multivariateGaussian 0 S') μ := by
      have h1 := HasLaw.comp (Y := fun x ↦ (1 : Matrix _ _ ℝ).toEuclideanLin x + (-m'))
        ⟨by fun_prop, map_affine_multivariateGaussian m' hS'.posSemidef 1 (-m')⟩ hX_law
      have hcomp : ((fun x ↦ (1 : Matrix _ _ ℝ).toEuclideanLin x + (-m')) ∘ X) =
          (fun z ↦ X z - m') := by
        funext z; simp only [Function.comp_apply, Matrix.toLpLin_one, LinearMap.id_apply,
          sub_eq_add_neg]
      rw [← hcomp]; simpa only [Matrix.toLpLin_one, LinearMap.id_apply, Matrix.one_mul,
        Matrix.mul_one, Matrix.transpose_one, add_neg_cancel] using h1
    have h2 := HasLaw.comp (Y := fun x ↦ Lres.toEuclideanLin x + 0)
      ⟨by fun_prop, map_affine_multivariateGaussian 0 hS'.posSemidef Lres 0⟩ hshift
    have hK22 : K * S'.submatrix Sum.inr Sum.inr = S'.submatrix Sum.inl Sum.inr := by
      dsimp only [K]; rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _
        (isUnit_iff_ne_zero.mpr hS'₂₂.det_pos.ne'), Matrix.mul_one]
    have hcov : Lres * S' * Lresᵀ = S'.gaussianCondCov := by
      calc Lres * S' * Lresᵀ
          = Matrix.fromCols 1 (-K) * Matrix.fromBlocks (S'.submatrix Sum.inl Sum.inl)
              (S'.submatrix Sum.inl Sum.inr) (S'.submatrix Sum.inr Sum.inl)
              (S'.submatrix Sum.inr Sum.inr) * (Matrix.fromCols 1 (-K))ᵀ := by
              rw [fromBlocks_submatrix_eq]
        _ = S'.gaussianCondCov := by
              rw [Matrix.gaussianCondCov_of_posDef hS'₂₂]
              simp [K, Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
                Matrix.fromCols_mul_fromRows, sub_eq_add_neg, hK22, Matrix.mul_assoc]
    simp only [add_zero, map_zero, hcov] at h2; exact h2
  have hIndR : IndepFun R₁ R₂ μ := by
    let A₁ : Matrix (Fin k) (Fin k ⊕ Fin (T - k)) ℝ := Matrix.fromCols 1 0
    let A₂ : Matrix (Fin (T - k)) (Fin k ⊕ Fin (T - k)) ℝ := Matrix.fromCols 0 1
    have hR₁_eq : R₁ = fun z ↦ A₁.toEuclideanLin (Rvec z) := by
      funext z; refine PiLp.ext fun i ↦ ?_; rw [toEuclideanLin_apply]
      simp [R₁, A₁, Fintype.sum_sum_type, Matrix.one_apply]
    have hR₂_eq : R₂ = fun z ↦ A₂.toEuclideanLin (Rvec z) := by
      funext z; refine PiLp.ext fun i ↦ ?_; rw [toEuclideanLin_apply]
      simp [R₂, A₂, Fintype.sum_sum_type, Matrix.one_apply]
    rw [hR₁_eq, hR₂_eq, indepFun_matrix_of_hasLaw_multivariateGaussian_iff
      (posDef_gaussianCondCov hS').posSemidef hRvec_law]
    have hcross : A₁ * S'.gaussianCondCov * A₂ᵀ = causalCondCrossCov S k hk := by
      rw [← fromBlocks_submatrix_eq S'.gaussianCondCov]
      simp only [A₁, A₂, Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
        Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero]
      rw [Matrix.gaussianCondCov_of_posDef hS'₂₂, causalCondCrossCov_def]
      dsimp only [S', idx]; ext i j; simp [Matrix.mul_apply]
    rw [hcross, hcausal k hk]
  let f₁ : PathSpace k → PathSpace k → PathSpace k := fun r₁ w ↦
    r₁ + (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd m').1).1 +
      (K.submatrix Sum.inl id).toEuclideanLin (w - (EuclideanSpace.sumEquivProd m').2)
  let f₂ : PathSpace (T - k) → PathSpace k → PathSpace (T - k) := fun r₂ w ↦
    r₂ + (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd m').1).2 +
      (K.submatrix Sum.inr id).toEuclideanLin (w - (EuclideanSpace.sumEquivProd m').2)
  have hY_eq : (fun z : JointPathSpace T ↦ prefixVec k hk z.2) = fun z ↦ f₁ (R₁ z) (W z) := by
    funext z; refine PiLp.ext fun i ↦ ?_
    have h1 : ∀ y : EuclideanSpace ℝ ((Fin k ⊕ Fin (T - k)) ⊕ Fin k),
        (EuclideanSpace.sumEquivProd y).1.ofLp (Sum.inl i) = y.ofLp (Sum.inl (Sum.inl i)) :=
      fun _ ↦ rfl
    change (X z).ofLp (Sum.inl (Sum.inl i)) =
      (Rvec z).ofLp (Sum.inl i) + m'.ofLp (Sum.inl (Sum.inl i)) +
        ((K.submatrix Sum.inl id).toEuclideanLin (W z - (EuclideanSpace.sumEquivProd m').2)).ofLp i
    dsimp only [Rvec]; rw [PiLp.sub_apply, PiLp.sub_apply, h1 (X z), h1 m']
    simp only [toEuclideanLin_apply, Matrix.submatrix_apply, id_eq, hW_eq]; ring
  have hU_eq : (fun z : JointPathSpace T ↦ suffixVec k hk z.1) = fun z ↦ f₂ (R₂ z) (W z) := by
    funext z; refine PiLp.ext fun i ↦ ?_
    have h2 : ∀ y : EuclideanSpace ℝ ((Fin k ⊕ Fin (T - k)) ⊕ Fin k),
        (EuclideanSpace.sumEquivProd y).1.ofLp (Sum.inr i) = y.ofLp (Sum.inl (Sum.inr i)) :=
      fun _ ↦ rfl
    change (X z).ofLp (Sum.inl (Sum.inr i)) =
      (Rvec z).ofLp (Sum.inr i) + m'.ofLp (Sum.inl (Sum.inr i)) +
        ((K.submatrix Sum.inr id).toEuclideanLin (W z - (EuclideanSpace.sumEquivProd m').2)).ofLp i
    dsimp only [Rvec]; rw [PiLp.sub_apply, PiLp.sub_apply, h2 (X z), h2 m']
    simp only [toEuclideanLin_apply, Matrix.submatrix_apply, id_eq, hW_eq]; ring
  rw [hY_eq, hU_eq]
  exact condIndepFun_comp_of_indepFun (by fun_prop) (by fun_prop)
    ((measurable_prefixVec k hk).comp measurable_fst) hIndW hIndR (by fun_prop) (by fun_prop)

/-- Any block covariance matrix with `S_{U,U} = Sμ` (`hSμ : Sμ.PosDef`) and `S_{Y,U} = Φ * Sμ`
for lower-triangular `Φ` has vanishing `causalCondCrossCov`. -/
theorem causalCondCrossCov_eq_zero_of_lowerTriangular {T : ℕ}
    {S : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    {Sμ Φ : Matrix (Fin T) (Fin T) ℝ} (hSμ : Sμ.PosDef) (hΦ : Φ.IsLowerTriangular)
    (hUU : S.submatrix Sum.inl Sum.inl = Sμ) (hYU : S.submatrix Sum.inr Sum.inl = Φ * Sμ)
    (k : ℕ) (hk : k ≤ T) : causalCondCrossCov S k hk = 0 := by
  let pU : Fin k → Fin T := Fin.castLE hk
  let sU : Fin (T - k) → Fin T := fun i ↦ ⟨k + i.val, by omega⟩
  have hS_Upre : S.submatrix (fun i ↦ Sum.inl (pU i)) (fun i ↦ Sum.inl (pU i)) =
      Sμ.submatrix pU pU := by ext i j; exact congrFun (congrFun hUU (pU i)) (pU j)
  have hS_Upre_pos : (Sμ.submatrix pU pU).PosDef := hSμ.submatrix (Fin.castLE_injective hk)
  let Φ₁₁ : Matrix (Fin k) (Fin k) ℝ := Φ.submatrix pU pU
  have hfact : ∀ (m : ℕ) (g : Fin m → Fin T),
      S.submatrix (fun i ↦ Sum.inr (pU i)) (fun j ↦ Sum.inl (g j)) =
        Φ₁₁ * Sμ.submatrix pU g := by
    intro m g; ext i j
    have hij : S (Sum.inr (pU i)) (Sum.inl (g j)) = (Φ * Sμ) (pU i) (g j) :=
      congrFun (congrFun hYU (pU i)) (g j)
    rw [Matrix.submatrix_apply, hij, Matrix.mul_apply, Matrix.mul_apply]
    have hvanish : ∀ r ∈ (Finset.univ : Finset (Fin T)),
        r ∉ Finset.univ.image pU → Φ (pU i) r * Sμ r (g j) = 0 := by
      intro r _ hr
      have hrk : k ≤ r.val := by
        by_contra hlt
        exact hr (Finset.mem_image.mpr ⟨⟨r.val, not_le.mp hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      have hlt : pU i < r := by change (pU i).val < r.val; have hi := i.isLt; dsimp [pU]; omega
      have h0 : Φ (pU i) r = 0 := hΦ hlt
      rw [h0, zero_mul]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image pU)) hvanish,
      Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective hk hab]; rfl
  have hS_Upre_Usuf : S.submatrix (fun i ↦ Sum.inl (pU i)) (fun j ↦ Sum.inl (sU j)) =
      Sμ.submatrix pU sU := by ext i j; exact congrFun (congrFun hUU (pU i)) (sU j)
  dsimp only [causalCondCrossCov]
  rw [hfact (T - k) sU, hfact k pU, hS_Upre, hS_Upre_Usuf,
    Matrix.mul_assoc Φ₁₁ (Sμ.submatrix pU pU) (Sμ.submatrix pU pU)⁻¹,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hS_Upre_pos.det_pos.ne'),
    Matrix.mul_one, sub_self]

/-- The joint Gaussian measure `modelJointMeasure M mμ Sμ` satisfies `IsCausalCoupling`. -/
theorem isCausalCoupling_modelJointMeasure {T : ℕ} (M : LinearGaussianIOModel T)
    (mμ : PathSpace T) {Sμ : Matrix (Fin T) (Fin T) ℝ} (hSμ : Sμ.PosDef) :
    IsCausalCoupling (modelJointMeasure M mμ Sμ) :=
  isCausalCoupling_of_causalCondCrossCov_eq_zero _ (posDef_modelJointCov M hSμ)
    fun k hk ↦ causalCondCrossCov_eq_zero_of_lowerTriangular hSμ
      (isLowerTriangular_transferMatrix M) rfl rfl k hk

/-! ### 3. Quadratic Cost and Schrödinger Bridge Equivalence -/

/-- Path-space quadratic cost induced by `M`. -/
def modelQuadraticCost {T : ℕ} (M : LinearGaussianIOModel T) (z : JointPathSpace T) : ℝ :=
  ∑ t : Fin T, (1 / (2 * M.noiseStd t ^ 2)) *
    (z.2 t -
      (∑ s : Fin (t.val + 1), M.gainU t s * z.1 (Fin.castLE (by omega) s)) -
      (∑ s : Fin t.val, M.gainY t s * z.2 (Fin.castLE t.isLt.le s)) -
      M.offset t) ^ 2

theorem modelQuadraticCost_def {T : ℕ} (M : LinearGaussianIOModel T) (z : JointPathSpace T) :
    modelQuadraticCost M z =
      ∑ t : Fin T, (1 / (2 * M.noiseStd t ^ 2)) *
        (z.2 t -
          (∑ s : Fin (t.val + 1), M.gainU t s * z.1 (Fin.castLE (by omega) s)) -
          (∑ s : Fin t.val, M.gainY t s * z.2 (Fin.castLE t.isLt.le s)) -
          M.offset t) ^ 2 := rfl

@[fun_prop] theorem measurable_modelQuadraticCost {T : ℕ} (M : LinearGaussianIOModel T) :
    Measurable (modelQuadraticCost M) := by unfold modelQuadraticCost; fun_prop

theorem modelQuadraticCost_nonneg {T : ℕ} (M : LinearGaussianIOModel T) :
    0 ≤ modelQuadraticCost M := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity

private lemma inputMatrix_toEuclideanLin_apply {T : ℕ} (M : LinearGaussianIOModel T)
    (u : PathSpace T) (t : Fin T) :
    ((inputMatrix M).toEuclideanLin u) t =
      ∑ s : Fin (t.val + 1), M.gainU t s * u (Fin.castLE (by omega) s) := by
  rw [toEuclideanLin_apply]
  have hsum : ∀ r : Fin T, inputMatrix M t r * u r =
      ∑ s : Fin (t.val + 1),
        if (Fin.castLE (by omega) s : Fin T) = r then
          M.gainU t s * u (Fin.castLE (by omega) s)
        else 0 := fun r ↦ by
    rw [sum_ite_fin_castLE]
    by_cases hr : r.val ≤ t.val
    · have hr' : r.val < t.val + 1 := Nat.lt_succ_of_le hr
      simp [hr, hr']
    · have hr' : ¬ r.val < t.val + 1 := by omega
      simp [not_le.mp hr, hr']
  simp_rw [hsum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp

private lemma feedbackMatrix_toEuclideanLin_apply {T : ℕ} (M : LinearGaussianIOModel T)
    (y : PathSpace T) (t : Fin T) :
    ((feedbackMatrix M).toEuclideanLin y) t =
      ∑ s : Fin t.val, M.gainY t s * y (Fin.castLE t.isLt.le s) := by
  rw [toEuclideanLin_apply]
  have hsum : ∀ r : Fin T, feedbackMatrix M t r * y r =
      ∑ s : Fin t.val,
        if (Fin.castLE t.isLt.le s : Fin T) = r then
          M.gainY t s * y (Fin.castLE t.isLt.le s)
        else 0 := fun r ↦ by
    rw [sum_ite_fin_castLE]
    by_cases hr : r.val < t.val
    · simp [hr]
    · simp [not_lt.mp hr, hr]
  simp_rw [hsum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp

private lemma inner_fromBlocks_diag {T : ℕ} (B₁ B₂ : Matrix (Fin T) (Fin T) ℝ)
    (a₁ b₁ a₂ b₂ : PathSpace T) :
    ⟪EuclideanSpace.sumEquivProd.symm (a₁, b₁),
      (Matrix.fromBlocks B₁ 0 0 B₂).toEuclideanLin
        (EuclideanSpace.sumEquivProd.symm (a₂, b₂))⟫ =
      ⟪a₁, B₁.toEuclideanLin a₂⟫ + ⟪b₁, B₂.toEuclideanLin b₂⟫ := by
  simp only [PiLp.inner_apply, Fintype.sum_sum_type, RCLike.inner_apply, conj_trivial,
    toEuclideanLin_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [Matrix.zero_apply]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [Matrix.zero_apply]

private lemma inner_inv_modelJointCov_eq {T : ℕ} (M : LinearGaussianIOModel T)
    (mμ : PathSpace T) {Sμ : Matrix (Fin T) (Fin T) ℝ} (hSμ : Sμ.PosDef)
    (u y : PathSpace T) :
    let x := EuclideanSpace.sumEquivProd.symm (u, y)
    ⟪x - modelJointMean M mμ, (modelJointCov M Sμ)⁻¹.toEuclideanLin (x - modelJointMean M mμ)⟫ =
      ⟪u - mμ, Sμ⁻¹.toEuclideanLin (u - mμ)⟫ + 2 * modelQuadraticCost M (u, y) := by
  intro x
  let A := modelAffineMat M; let Ainv := modelAffineInvMat M
  let S₀ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ := Matrix.fromBlocks Sμ 0 0 1
  let S₀inv : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ := Matrix.fromBlocks Sμ⁻¹ 0 0 1
  have hS₀_inv : S₀ * S₀inv = 1 := by
    dsimp only [S₀, S₀inv]; rw [Matrix.fromBlocks_multiply]
    simp [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hSμ.det_pos.ne'), Matrix.fromBlocks_one]
  have hSγ_inv : (modelJointCov M Sμ)⁻¹ = Ainvᵀ * S₀inv * Ainv := by
    refine Matrix.inv_eq_right_inv ?_
    rw [modelJointCov_eq_congruence, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    change (A * S₀ * Aᵀ) * (Ainvᵀ * S₀inv * Ainv) = 1
    calc (A * S₀ * Aᵀ) * (Ainvᵀ * S₀inv * Ainv)
        = A * S₀ * (Aᵀ * Ainvᵀ) * S₀inv * Ainv := by simp only [Matrix.mul_assoc]
      _ = A * (S₀ * S₀inv) * Ainv := by
          rw [← Matrix.transpose_mul, modelAffineInvMat_mul, Matrix.transpose_one,
            Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hS₀_inv, Matrix.mul_one, modelAffineMat_mul_inv]
  let invD := Matrix.diagonal fun t ↦ (M.noiseStd t)⁻¹
  let bVec : PathSpace T := WithLp.toLp 2 M.offset
  let resid : PathSpace T :=
    (1 - feedbackMatrix M).toEuclideanLin y - (inputMatrix M).toEuclideanLin u - bVec
  have hAinv_diff : Ainv.toEuclideanLin (x - modelJointMean M mμ) =
      EuclideanSpace.sumEquivProd.symm (u - mμ, invD.toEuclideanLin resid) := by
    have hsub : x - modelJointMean M mμ =
        EuclideanSpace.sumEquivProd.symm (u - mμ, y -
          ((transferMatrix M).toEuclideanLin mμ + (resolventMatrix M).toEuclideanLin bVec)) := by
      refine PiLp.ext fun i ↦ ?_; rcases i with i | i <;> rfl
    rw [hsub]; refine PiLp.ext fun i ↦ ?_; rcases i with i | i
    · rw [toEuclideanLin_apply, Fintype.sum_sum_type]
      simp [Ainv, modelAffineInvMat, Matrix.one_apply]
    · rw [toEuclideanLin_apply, Fintype.sum_sum_type]
      have hΦU :
          (1 - feedbackMatrix M).toEuclideanLin ((transferMatrix M).toEuclideanLin mμ) =
            (inputMatrix M).toEuclideanLin mμ := by
        change ((1 - feedbackMatrix M).toEuclideanLin.comp
          (transferMatrix M).toEuclideanLin) mμ = _
        rw [← Matrix.toLpLin_mul, one_sub_feedbackMatrix_mul_transferMatrix]
      have hΦb :
          (1 - feedbackMatrix M).toEuclideanLin ((resolventMatrix M).toEuclideanLin bVec) =
            bVec := by
        change ((1 - feedbackMatrix M).toEuclideanLin.comp
          (resolventMatrix M).toEuclideanLin) bVec = _
        rw [← Matrix.toLpLin_mul, one_sub_feedbackMatrix_mul_resolventMatrix, Matrix.toLpLin_one,
          LinearMap.id_apply]
      have hres :
          (1 - feedbackMatrix M).toEuclideanLin
              (y - ((transferMatrix M).toEuclideanLin mμ +
                (resolventMatrix M).toEuclideanLin bVec)) -
            (inputMatrix M).toEuclideanLin (u - mμ) = resid := by
        rw [map_sub (1 - feedbackMatrix M).toEuclideanLin,
          map_add (1 - feedbackMatrix M).toEuclideanLin, hΦU, hΦb,
          map_sub (inputMatrix M).toEuclideanLin]
        dsimp only [resid]; abel
      have hres_i :
          ((1 - feedbackMatrix M).toEuclideanLin
              (y - ((transferMatrix M).toEuclideanLin mμ +
                (resolventMatrix M).toEuclideanLin bVec))) i -
            ((inputMatrix M).toEuclideanLin (u - mμ)) i = resid i :=
        congrFun (congrArg WithLp.ofLp hres) i
      change (∑ j : Fin T, (-(invD * inputMatrix M)) i j * (u - mμ) j) +
          (∑ j : Fin T, (invD * (1 - feedbackMatrix M)) i j *
            (y - ((transferMatrix M).toEuclideanLin mμ +
              (resolventMatrix M).toEuclideanLin bVec)) j) =
        ∑ j : Fin T, invD i j * resid j
      simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.diagonal_apply, invD, ite_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, neg_mul,
        Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum]
      have hmul_sub :
          (M.noiseStd i)⁻¹ *
              (((1 - feedbackMatrix M).toEuclideanLin
                  (y - ((transferMatrix M).toEuclideanLin mμ +
                    (resolventMatrix M).toEuclideanLin bVec))) i -
                ((inputMatrix M).toEuclideanLin (u - mμ)) i) =
            (M.noiseStd i)⁻¹ * resid i := congrArg ((M.noiseStd i)⁻¹ * ·) hres_i
      simp only [toEuclideanLin_apply] at hmul_sub
      linarith
  rw [hSγ_inv, inner_transpose_mul_toEuclideanLin, hAinv_diff, inner_fromBlocks_diag]
  congr 1
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_apply,
    Matrix.diagonal_apply, invD, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, modelQuadraticCost_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hsub_y : ((1 - feedbackMatrix M).toEuclideanLin y) t =
      y t - ((feedbackMatrix M).toEuclideanLin y) t := by
    simp only [toEuclideanLin_apply, Matrix.sub_apply, Matrix.one_apply, sub_mul, ite_mul,
      one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hresid_t : resid t = y t -
      (∑ s : Fin (t.val + 1), M.gainU t s * u (Fin.castLE (by omega) s)) -
      (∑ s : Fin t.val, M.gainY t s * y (Fin.castLE t.isLt.le s)) - M.offset t := by
    simp only [resid, PiLp.sub_apply, hsub_y, feedbackMatrix_toEuclideanLin_apply,
      inputMatrix_toEuclideanLin_apply]; dsimp only [bVec]; ring
  rw [hresid_t]; ring

private lemma prod_multivariateGaussian_eq_joint {T : ℕ}
    (mμ mν : PathSpace T) {Sμ Sν : Matrix (Fin T) (Fin T) ℝ} (hSμ : Sμ.PosDef) (hSν : Sν.PosDef) :
    (multivariateGaussian mμ Sμ).prod (multivariateGaussian mν Sν) =
      jointGaussianMeasure (EuclideanSpace.sumEquivProd.symm (mμ, mν))
        (Matrix.fromBlocks Sμ 0 0 Sν) := by
  let mP := EuclideanSpace.sumEquivProd.symm (mμ, mν)
  let SP := Matrix.fromBlocks Sμ 0 0 Sν
  have hSP : SP.PosDef := posDef_fromBlocks_diag_local hSμ hSν
  let μP := jointGaussianMeasure mP SP
  have hfst : μP.fst = multivariateGaussian mμ Sμ := by
    rw [fst_jointGaussianMeasure _ hSP.posSemidef, ContinuousLinearEquiv.apply_symm_apply]; rfl
  have hsnd : μP.snd = multivariateGaussian mν Sν := by
    rw [snd_jointGaussianMeasure _ hSP.posSemidef, ContinuousLinearEquiv.apply_symm_apply]; rfl
  have hindep : IndepFun Prod.fst Prod.snd μP := by
    let A : Matrix (Fin T) (Fin T ⊕ Fin T) ℝ := Matrix.fromCols 1 0
    let B : Matrix (Fin T) (Fin T ⊕ Fin T) ℝ := Matrix.fromCols 0 1
    have hX : HasLaw EuclideanSpace.sumEquivProd.symm (multivariateGaussian mP SP) μP := by
      refine ⟨by fun_prop, ?_⟩; dsimp only [μP]; rw [jointGaussianMeasure_def]
      rw [Measure.map_map (by fun_prop) (by fun_prop),
        ContinuousLinearEquiv.symm_comp_self, Measure.map_id]
    have h1 : (Prod.fst : JointPathSpace T → PathSpace T) =
        fun z ↦ A.toEuclideanLin (EuclideanSpace.sumEquivProd.symm z) := by
      funext z; ext i; rw [toEuclideanLin_apply, Fintype.sum_sum_type]
      simp [A, Matrix.one_apply]
    have h2 : (Prod.snd : JointPathSpace T → PathSpace T) =
        fun z ↦ B.toEuclideanLin (EuclideanSpace.sumEquivProd.symm z) := by
      funext z; ext i; rw [toEuclideanLin_apply, Fintype.sum_sum_type]
      simp [B, Matrix.one_apply]
    rw [h1, h2, indepFun_matrix_of_hasLaw_multivariateGaussian_iff hSP.posSemidef hX]
    simp [A, B, SP, Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
      Matrix.fromCols_mul_fromRows]
  have hmap :=
    hindep.map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable
  change Measure.map id μP = μP.fst.prod μP.snd at hmap
  rw [Measure.map_id, hfst, hsnd] at hmap; exact hmap.symm

/-- **Log-likelihood ratio decomposition** for `modelJointMeasure M mμ Sμ`. -/
theorem llr_prod_modelJointMeasure_eq {T : ℕ} (M : LinearGaussianIOModel T)
    (mμ : PathSpace T) {Sμ : Matrix (Fin T) (Fin T) ℝ} (hSμ : Sμ.PosDef)
    (mν : PathSpace T) {Sν : Matrix (Fin T) (Fin T) ℝ} (hSν : Sν.PosDef) :
    ∃ (φ ψ : PathSpace T → ℝ),
      Integrable φ (multivariateGaussian mμ Sμ) ∧
      Integrable ψ (multivariateGaussian mν Sν) ∧
      llr ((multivariateGaussian mμ Sμ).prod (multivariateGaussian mν Sν))
        (modelJointMeasure M mμ Sμ) =ᵐ[
          (multivariateGaussian mμ Sμ).prod (multivariateGaussian mν Sν)]
        fun z ↦ modelQuadraticCost M z + φ z.1 + ψ z.2 := by
  let mP := EuclideanSpace.sumEquivProd.symm (mμ, mν)
  let SP := Matrix.fromBlocks Sμ 0 0 Sν
  have hSP : SP.PosDef := posDef_fromBlocks_diag_local hSμ hSν
  let mγ := modelJointMean M mμ; let Sγ := modelJointCov M Sμ
  have hSγ : Sγ.PosDef := posDef_modelJointCov M hSμ
  let φ : PathSpace T → ℝ := fun _ ↦ 2⁻¹ * Real.log (Sγ.det / SP.det)
  let ψ : PathSpace T → ℝ := fun y ↦ -(2⁻¹ * ⟪y - mν, Sν⁻¹.toEuclideanLin (y - mν)⟫)
  refine ⟨φ, ψ, integrable_const _, ?_, ?_⟩
  · exact ((integrable_inner_toEuclideanLin_sub_of_memLp_two
      (IsGaussian.memLp_two_id (μ := multivariateGaussian mν Sν)) Sν⁻¹ mν).const_mul _).neg
  · rw [prod_multivariateGaussian_eq_joint mμ mν hSμ hSν, modelJointMeasure_def]
    let e : EuclideanSpace ℝ (Fin T ⊕ Fin T) ≃ᵐ JointPathSpace T :=
      EuclideanSpace.sumEquivProd.toHomeomorph.toMeasurableEquiv
    have hrn := e.measurableEmbedding.rnDeriv_map
      (multivariateGaussian mP SP) (multivariateGaussian mγ Sγ)
    have hllr_push : llr (jointGaussianMeasure mP SP) (jointGaussianMeasure mγ Sγ) =ᵐ[
        jointGaussianMeasure mP SP]
        fun z ↦ llr (multivariateGaussian mP SP) (multivariateGaussian mγ Sγ) (e.symm z) := by
      change llr ((multivariateGaussian mP SP).map e) ((multivariateGaussian mγ Sγ).map e) =ᵐ[
        (multivariateGaussian mP SP).map e] _
      rw [Filter.EventuallyEq, e.measurableEmbedding.ae_map_iff]
      filter_upwards [(multivariateGaussian_absolutelyContinuous_multivariateGaussian
        mP mγ hSP hSγ).ae_le hrn] with x hx
      simp only [llr_def, hx, MeasurableEquiv.symm_apply_apply]
    have hllr_vol : (fun z ↦ llr (multivariateGaussian mP SP) (multivariateGaussian mγ Sγ)
        (e.symm z)) =ᵐ[jointGaussianMeasure mP SP]
        fun z ↦ 2⁻¹ * (Real.log (Sγ.det / SP.det) -
          ⟪e.symm z - mP, SP⁻¹.toEuclideanLin (e.symm z - mP)⟫ +
          ⟪e.symm z - mγ, Sγ⁻¹.toEuclideanLin (e.symm z - mγ)⟫) := by
      change (fun z ↦ _) =ᵐ[(multivariateGaussian mP SP).map e] _
      rw [Filter.EventuallyEq, e.measurableEmbedding.ae_map_iff]
      filter_upwards [(multivariateGaussian_absolutelyContinuous_volume mP hSP).ae_le
        (llr_multivariateGaussian_ae_volume mP mγ hSP hSγ)] with x hx
      simpa only [MeasurableEquiv.symm_apply_apply] using hx
    filter_upwards [hllr_push, hllr_vol] with z hz₁ hz₂
    rw [hz₁, hz₂]
    have hez : e.symm z = EuclideanSpace.sumEquivProd.symm (z.1, z.2) := rfl
    have hSP_quad : ⟪e.symm z - mP, SP⁻¹.toEuclideanLin (e.symm z - mP)⟫ =
        ⟪z.1 - mμ, Sμ⁻¹.toEuclideanLin (z.1 - mμ)⟫ +
        ⟪z.2 - mν, Sν⁻¹.toEuclideanLin (z.2 - mν)⟫ := by
      have hSP_inv : SP⁻¹ = Matrix.fromBlocks Sμ⁻¹ 0 0 Sν⁻¹ := by
        refine Matrix.inv_eq_right_inv ?_; dsimp only [SP]; rw [Matrix.fromBlocks_multiply]
        simp [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hSμ.det_pos.ne'),
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hSν.det_pos.ne'), Matrix.fromBlocks_one]
      have hdiff : e.symm z - mP = EuclideanSpace.sumEquivProd.symm (z.1 - mμ, z.2 - mν) := by
        ext (i | i) <;> rfl
      rw [hdiff, hSP_inv, inner_fromBlocks_diag]
    rw [hSP_quad, hez, inner_inv_modelJointCov_eq M mμ hSμ z.1 z.2]; dsimp only [φ, ψ]; ring

/-- **Causal Schrödinger bridge to ECOT equivalence** for a linear Gaussian reference model `M`. -/
theorem isMinOn_klDiv_modelJointMeasure_iff_ecot {T : ℕ} (M : LinearGaussianIOModel T)
    (mμ : PathSpace T) {Sμ : Matrix (Fin T) (Fin T) ℝ} (hSμ : Sμ.PosDef)
    (mν : PathSpace T) {Sν : Matrix (Fin T) (Fin T) ℝ} (hSν : Sν.PosDef)
    {πs : Measure (JointPathSpace T)}
    (hπs : πs ∈ causalCouplings (multivariateGaussian mμ Sμ) (multivariateGaussian mν Sν)) :
    IsMinOn (fun π ↦ klDiv π (modelJointMeasure M mμ Sμ))
        (causalCouplings (multivariateGaussian mμ Sμ) (multivariateGaussian mν Sν)) πs ↔
      IsMinOn (fun π ↦ (∫⁻ z, ENNReal.ofReal (modelQuadraticCost M z) ∂π) +
          klDiv π ((multivariateGaussian mμ Sμ).prod (multivariateGaussian mν Sν)))
        (causalCouplings (multivariateGaussian mμ Sμ) (multivariateGaussian mν Sν)) πs := by
  obtain ⟨φ, ψ, hφ, hψ, hllr⟩ := llr_prod_modelJointMeasure_eq M mμ hSμ mν hSν
  let mP := EuclideanSpace.sumEquivProd.symm (mμ, mν)
  let SP := Matrix.fromBlocks Sμ 0 0 Sν
  have hSP : SP.PosDef := posDef_fromBlocks_diag_local hSμ hSν
  have hSγ : (modelJointCov M Sμ).PosDef := posDef_modelJointCov M hSμ
  have hPγ : (multivariateGaussian mμ Sμ).prod (multivariateGaussian mν Sν) ≪
      modelJointMeasure M mμ Sμ := by
    rw [prod_multivariateGaussian_eq_joint mμ mν hSμ hSν, modelJointMeasure_def]
    exact jointGaussianMeasure_absolutelyContinuous mP (modelJointMean M mμ) hSP hSγ
  have hγP : modelJointMeasure M mμ Sμ ≪
      (multivariateGaussian mμ Sμ).prod (multivariateGaussian mν Sν) := by
    rw [prod_multivariateGaussian_eq_joint mμ mν hSμ hSν, modelJointMeasure_def]
    exact jointGaussianMeasure_absolutelyContinuous (modelJointMean M mμ) mP hSγ hSP
  exact isMinOn_klDiv_iff_isMinOn_cost_add_klDiv hPγ hγP hllr
    (measurable_modelQuadraticCost M) (modelQuadraticCost_nonneg M) hφ hψ hπs

/-! ### 4. Scalar State-Space / Kalman Filter Realization -/

/-- Scalar linear Gaussian state-space model with positive noise and prior variances. -/
@[ext]
structure LinearGaussianStateSpace where
  /-- Scalar state transition coefficient $F$. -/
  F : ℝ
  /-- Scalar control input coefficient $B$. -/
  B : ℝ
  /-- Process noise variance $Q > 0$. -/
  Q : ℝ
  /-- Scalar observation gain $H$. -/
  H : ℝ
  /-- Measurement noise variance $R > 0$. -/
  R : ℝ
  /-- Initial state mean $m_0$. -/
  m0 : ℝ
  /-- Initial state variance $P_0 > 0$. -/
  P0 : ℝ
  hQ : 0 < Q
  hR : 0 < R
  hP0 : 0 < P0

/-- One-step predicted state variance $P_{t\mid t-1} = F^2 P + Q$. -/
def kalmanPredCov (S : LinearGaussianStateSpace) (P : ℝ) : ℝ := S.F ^ 2 * P + S.Q
/-- One-step innovation variance $S_t = H^2 P + R$. -/
def kalmanInnovVar (S : LinearGaussianStateSpace) (P : ℝ) : ℝ := S.H ^ 2 * P + S.R
/-- Scalar Kalman gain $K_t = H P / (H^2 P + R)$. -/
def kalmanGain (S : LinearGaussianStateSpace) (P : ℝ) : ℝ := S.H * P / kalmanInnovVar S P
/-- Filtered state variance $P_{t\mid t} = (1 - K_t H) P$. -/
def kalmanFiltCov (S : LinearGaussianStateSpace) (P : ℝ) : ℝ := (1 - kalmanGain S P * S.H) * P

/-- Sequence of predicted state variances $P_{t\mid t-1}$ indexed by $t \in \mathbb{N}$. -/
def kalmanSeqPredCov (S : LinearGaussianStateSpace) : ℕ → ℝ
  | 0 => kalmanPredCov S S.P0
  | t + 1 => kalmanPredCov S (kalmanFiltCov S (kalmanSeqPredCov S t))

/-- Sequence of Kalman gains $K_t$ indexed by $t \in \mathbb{N}$. -/
def kalmanSeqGain (S : LinearGaussianStateSpace) (t : ℕ) : ℝ := kalmanGain S (kalmanSeqPredCov S t)
/-- Sequence of innovation variances $S_t$ indexed by $t \in \mathbb{N}$. -/
def kalmanSeqInnovVar (S : LinearGaussianStateSpace) (t : ℕ) : ℝ :=
  kalmanInnovVar S (kalmanSeqPredCov S t)

/-- Connection between the scalar Kalman covariance step and `kalmanCovarianceStep`. -/
theorem kalmanPredCov_kalmanFiltCov_eq_kalmanCovarianceStep (S : LinearGaussianStateSpace) (P : ℝ) :
    kalmanPredCov S (kalmanFiltCov S P) =
      (ProbabilityTheory.kalmanCovarianceStep
        (Matrix.of fun _ _ : Unit ↦ S.F) (Matrix.of fun _ _ : Unit ↦ S.H)
        (Matrix.of fun _ _ : Unit ↦ S.Q) (Matrix.of fun _ _ : Unit ↦ S.R)
        (Matrix.of fun _ _ : Unit ↦ P)) () () := by
  simp only [kalmanPredCov, kalmanFiltCov, kalmanGain, kalmanInnovVar,
    ProbabilityTheory.kalmanCovarianceStep_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.mul_apply, Fintype.sum_unique, Matrix.of_apply, Matrix.transpose_apply,
    Matrix.inv_subsingleton, Ring.inverse_eq_inv, Matrix.diagonal_apply_eq]; ring

theorem kalmanPredCov_pos (S : LinearGaussianStateSpace) {P : ℝ} (hP : 0 ≤ P) :
    0 < kalmanPredCov S P := by unfold kalmanPredCov; have := S.hQ; nlinarith [sq_nonneg S.F]

theorem kalmanInnovVar_pos (S : LinearGaussianStateSpace) {P : ℝ} (hP : 0 ≤ P) :
    0 < kalmanInnovVar S P := by unfold kalmanInnovVar; have := S.hR; nlinarith [sq_nonneg S.H]

theorem kalmanFiltCov_pos (S : LinearGaussianStateSpace) {P : ℝ} (hP : 0 < P) :
    0 < kalmanFiltCov S P := by
  have hS : 0 < kalmanInnovVar S P := kalmanInnovVar_pos S hP.le
  have hR : 0 < S.R := S.hR
  have heq : kalmanFiltCov S P = S.R * P / kalmanInnovVar S P := by
    unfold kalmanFiltCov kalmanGain kalmanInnovVar; field_simp [hS.ne']; ring
  rw [heq]; exact div_pos (mul_pos hR hP) hS

theorem kalmanSeqPredCov_pos (S : LinearGaussianStateSpace) (t : ℕ) :
    0 < kalmanSeqPredCov S t := by
  induction t with
  | zero => exact kalmanPredCov_pos S S.hP0.le
  | succ t ih => exact kalmanPredCov_pos S (kalmanFiltCov_pos S ih).le

theorem kalmanSeqInnovVar_pos (S : LinearGaussianStateSpace) (t : ℕ) :
    0 < kalmanSeqInnovVar S t := kalmanInnovVar_pos S (kalmanSeqPredCov_pos S t).le

/-- Realizes a scalar linear Gaussian state-space model `S` as a `LinearGaussianIOModel T`. -/
def LinearGaussianStateSpace.toIOModel (S : LinearGaussianStateSpace) (T : ℕ) :
    LinearGaussianIOModel T where
  gainU t s := S.H * (∏ j ∈ Finset.Ico s.val t.val, S.F * (1 - kalmanSeqGain S j * S.H)) * S.B
  gainY t s := S.H * (∏ j ∈ Finset.Ico (s.val + 1) t.val, S.F * (1 - kalmanSeqGain S j * S.H)) *
      (S.F * kalmanSeqGain S s.val)
  offset t := S.H * (∏ j ∈ Finset.range t.val, S.F * (1 - kalmanSeqGain S j * S.H)) * (S.F * S.m0)
  noiseStd t := Real.sqrt (kalmanSeqInnovVar S t.val)
  noiseStd_pos t := Real.sqrt_pos.mpr (kalmanSeqInnovVar_pos S t.val)

/-- Sequential Kalman predicted state mean $\hat{x}_{t|t-1}$ driven by `(u, y)`. -/
def kalmanPredState (S : LinearGaussianStateSpace) (u y : ℕ → ℝ) : ℕ → ℝ
  | 0 => S.F * S.m0 + S.B * u 0
  | t + 1 => S.F * ((1 - kalmanSeqGain S t * S.H) * kalmanPredState S u y t +
      kalmanSeqGain S t * y t) + S.B * u (t + 1)

theorem toIOModel_predictor_eq_kalmanPredState (S : LinearGaussianStateSpace) (T : ℕ)
    (u y : PathSpace T) (t : Fin T) :
    let M := S.toIOModel T
    let uExt : ℕ → ℝ := fun k ↦ if h : k < T then u ⟨k, h⟩ else 0
    let yExt : ℕ → ℝ := fun k ↦ if h : k < T then y ⟨k, h⟩ else 0
    (∑ s : Fin (t.val + 1), M.gainU t s * u (Fin.castLE (by omega) s)) +
        (∑ s : Fin t.val, M.gainY t s * y (Fin.castLE t.isLt.le s)) + M.offset t =
      S.H * kalmanPredState S uExt yExt t.val := by
  intro M uExt yExt
  let a : ℕ → ℝ := fun j ↦ S.F * (1 - kalmanSeqGain S j * S.H)
  have hgen : ∀ (n : ℕ) (hn : n < T),
      (∑ s ∈ Finset.range (n + 1), (∏ j ∈ Finset.Ico s n, a j) * (S.B * uExt s)) +
        (∑ s ∈ Finset.range n,
          (∏ j ∈ Finset.Ico (s + 1) n, a j) * (S.F * kalmanSeqGain S s * yExt s)) +
        (∏ j ∈ Finset.range n, a j) * (S.F * S.m0) = kalmanPredState S uExt yExt n := by
    intro n; induction n with
    | zero => intro _; simp [kalmanPredState]; ring
    | succ n ih =>
      intro hn
      have hIcoU : ∀ s ∈ Finset.range (n + 1),
          (∏ j ∈ Finset.Ico s (n + 1), a j) * (S.B * uExt s) =
            a n * ((∏ j ∈ Finset.Ico s n, a j) * (S.B * uExt s)) := fun s hs ↦ by
        rw [Finset.prod_Ico_succ_top (Nat.le_of_lt_succ (Finset.mem_range.mp hs))]; ring
      have hIcoY : ∀ s ∈ Finset.range n,
          (∏ j ∈ Finset.Ico (s + 1) (n + 1), a j) * (S.F * kalmanSeqGain S s * yExt s) =
            a n * ((∏ j ∈ Finset.Ico (s + 1) n, a j) * (S.F * kalmanSeqGain S s * yExt s)) :=
        fun s hs ↦ by rw [Finset.prod_Ico_succ_top (Finset.mem_range.mp hs)]; ring
      conv_lhs =>
        arg 1; arg 1; rw [Finset.sum_range_succ]; arg 1
        rw [Finset.sum_congr rfl fun s hs ↦ hIcoU s hs]
      conv_lhs =>
        arg 1; arg 2; rw [Finset.sum_range_succ]; arg 1
        rw [Finset.sum_congr rfl fun s hs ↦ hIcoY s hs]
      rw [Finset.prod_range_succ]
      simp only [Finset.Ico_self, Finset.prod_empty, one_mul, ← Finset.mul_sum]
      have hrec := congrArg (a n * ·) (ih (Nat.lt_of_succ_lt hn))
      simp only [mul_add] at hrec
      rw [kalmanPredState]; dsimp only [a] at hrec ⊢; linarith
  have hU : (∑ s : Fin (t.val + 1), M.gainU t s * u (Fin.castLE (by omega) s)) =
      S.H * ∑ s ∈ Finset.range (t.val + 1), (∏ j ∈ Finset.Ico s t.val, a j) * (S.B * uExt s) := by
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hus : uExt s.val = u (Fin.castLE (by omega) s) := by
      simp only [uExt, show s.val < T by omega, ↓reduceDIte]; exact congrArg u (Fin.ext rfl)
    simp only [M, LinearGaussianStateSpace.toIOModel, a, hus]; ring
  have hY : (∑ s : Fin t.val, M.gainY t s * y (Fin.castLE t.isLt.le s)) =
      S.H * ∑ s ∈ Finset.range t.val,
        (∏ j ∈ Finset.Ico (s + 1) t.val, a j) * (S.F * kalmanSeqGain S s * yExt s) := by
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hys : yExt s.val = y (Fin.castLE t.isLt.le s) := by
      simp only [yExt, show s.val < T by omega, ↓reduceDIte]; exact congrArg y (Fin.ext rfl)
    simp only [M, LinearGaussianStateSpace.toIOModel, a, hys]; ring
  rw [hU, hY, ← hgen t.val t.isLt]; simp only [M, LinearGaussianStateSpace.toIOModel, a]; ring

/-! ### 5. Parameter Recovery from a Joint Gaussian Coupling -/

/-- Coordinate embedding mapping `(Y_t, (U_{0:t}, Y_{0:t-1}))` into `Fin T ⊕ Fin T`. -/
def pastTargetMap {T : ℕ} (t : Fin T) :
    Unit ⊕ (Fin (t.val + 1) ⊕ Fin t.val) → Fin T ⊕ Fin T
  | Sum.inl _ => Sum.inr t
  | Sum.inr (Sum.inl s) => Sum.inl (Fin.castLE (by omega) s)
  | Sum.inr (Sum.inr s) => Sum.inr (Fin.castLE t.isLt.le s)

private lemma pastTargetMap_injective {T : ℕ} (t : Fin T) :
    Function.Injective (pastTargetMap t) := by
  intro a b h; rcases a with _ | s₁ | s₁ <;> rcases b with _ | s₂ | s₂ <;>
    simp only [pastTargetMap, Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff, Fin.val_castLE,
      reduceCtorEq] at h
  · rfl
  · have := s₂.isLt; omega
  · exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext h)
  · have := s₁.isLt; omega
  · exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext h)

/-- Marginal mean vector of `(Y_t, (U_{0:t}, Y_{0:t-1}))` extracted from `m`. -/
def pastMean {T : ℕ} (m : EuclideanSpace ℝ (Fin T ⊕ Fin T)) (t : Fin T) :
    EuclideanSpace ℝ (Unit ⊕ (Fin (t.val + 1) ⊕ Fin t.val)) :=
  WithLp.toLp 2 fun i ↦ m (pastTargetMap t i)

/-- Marginal covariance matrix of `(Y_t, (U_{0:t}, Y_{0:t-1}))` extracted from `S`. -/
def pastCov {T : ℕ} (S : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ) (t : Fin T) :
    Matrix (Unit ⊕ (Fin (t.val + 1) ⊕ Fin t.val))
      (Unit ⊕ (Fin (t.val + 1) ⊕ Fin t.val)) ℝ :=
  S.submatrix (pastTargetMap t) (pastTargetMap t)

theorem posDef_pastCov {T : ℕ} {S : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hS : S.PosDef) (t : Fin T) : (pastCov S t).PosDef := hS.submatrix (pastTargetMap_injective t)

/-- Recovers `LinearGaussianIOModel T` from `multivariateGaussian m S` (`hS : S.PosDef`) by
conditioning each output $Y_t$ on $\mathrm{past}_t = (U_{0:t}, Y_{0:t-1})$. -/
def recoverModelOfGaussian {T : ℕ} (m : EuclideanSpace ℝ (Fin T ⊕ Fin T))
    {S : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ} (hS : S.PosDef) :
    LinearGaussianIOModel T where
  gainU t s := ((pastCov S t).submatrix Sum.inl Sum.inr *
      ((pastCov S t).submatrix Sum.inr Sum.inr)⁻¹) () (Sum.inl s)
  gainY t s := ((pastCov S t).submatrix Sum.inl Sum.inr *
      ((pastCov S t).submatrix Sum.inr Sum.inr)⁻¹) () (Sum.inr s)
  offset t := (pastMean m t).gaussianCondMean (pastCov S t) 0 ()
  noiseStd t := Real.sqrt ((pastCov S t).gaussianCondCov () ())
  noiseStd_pos t := Real.sqrt_pos.mpr (posDef_pastCov hS t).gaussianCondCov.diag_pos

@[simp] theorem recoverModelOfGaussian_gainU {T : ℕ} (m : EuclideanSpace ℝ (Fin T ⊕ Fin T))
    {S : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ} (hS : S.PosDef)
    (t : Fin T) (s : Fin (t.val + 1)) :
    (recoverModelOfGaussian m hS).gainU t s = ((pastCov S t).submatrix Sum.inl Sum.inr *
      ((pastCov S t).submatrix Sum.inr Sum.inr)⁻¹) () (Sum.inl s) := rfl

@[simp] theorem recoverModelOfGaussian_gainY {T : ℕ} (m : EuclideanSpace ℝ (Fin T ⊕ Fin T))
    {S : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ} (hS : S.PosDef)
    (t : Fin T) (s : Fin t.val) :
    (recoverModelOfGaussian m hS).gainY t s = ((pastCov S t).submatrix Sum.inl Sum.inr *
      ((pastCov S t).submatrix Sum.inr Sum.inr)⁻¹) () (Sum.inr s) := rfl

@[simp] theorem recoverModelOfGaussian_offset {T : ℕ} (m : EuclideanSpace ℝ (Fin T ⊕ Fin T))
    {S : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ} (hS : S.PosDef) (t : Fin T) :
    (recoverModelOfGaussian m hS).offset t =
      (pastMean m t).gaussianCondMean (pastCov S t) 0 () := rfl

@[simp] theorem recoverModelOfGaussian_noiseStd {T : ℕ} (m : EuclideanSpace ℝ (Fin T ⊕ Fin T))
    {S : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ} (hS : S.PosDef) (t : Fin T) :
    (recoverModelOfGaussian m hS).noiseStd t =
      Real.sqrt ((pastCov S t).gaussianCondCov () ()) := rfl

private def recoveryGainRow {T : ℕ} (M : LinearGaussianIOModel T) (t : Fin T) :
    Matrix Unit (Fin (t.val + 1) ⊕ Fin t.val) ℝ :=
  fun _ p ↦ match p with | Sum.inl r => M.gainU t r | Sum.inr r => M.gainY t r

private lemma pastCov_recovery_identities {T : ℕ} (M : LinearGaussianIOModel T)
    {Sμ : Matrix (Fin T) (Fin T) ℝ} (hSμ : Sμ.PosDef) (t : Fin T) :
    let Sγ := modelJointCov M Sμ
    let Pt := pastCov Sγ t
    Pt.submatrix Sum.inl Sum.inr * (Pt.submatrix Sum.inr Sum.inr)⁻¹ = recoveryGainRow M t ∧
      Pt.gaussianCondCov () () = M.noiseStd t ^ 2 := by
  intro Sγ Pt
  let g := recoveryGainRow M t
  have hSγ : Sγ.PosDef := posDef_modelJointCov M hSμ
  have hPt : Pt.PosDef := posDef_pastCov hSγ t
  have hPt₂₂ : (Pt.submatrix Sum.inr Sum.inr).PosDef := posDef_submatrix_inr hPt
  let J : Matrix (Unit ⊕ (Fin (t.val + 1) ⊕ Fin t.val)) (Fin T ⊕ Fin T) ℝ :=
    (1 : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ).submatrix (pastTargetMap t) id
  let r : Matrix Unit (Unit ⊕ (Fin (t.val + 1) ⊕ Fin t.val)) ℝ := Matrix.fromCols 1 (-g)
  have hrJ : r * J = Matrix.fromCols (fun _ j ↦ -inputMatrix M t j)
      (fun _ j ↦ (1 - feedbackMatrix M) t j) := by
    ext _ (j | j)
    · have hexp : (r * J) () (Sum.inl j) =
          -∑ b : Fin (t.val + 1),
            if (Fin.castLE (by omega) b : Fin T) = j then M.gainU t b else 0 := by
        simp [r, J, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, pastTargetMap, g,
          recoveryGainRow]
      change (r * J) () (Sum.inl j) = -inputMatrix M t j; rw [hexp, sum_ite_fin_castLE]
      by_cases hj : j.val ≤ t.val
      · simp [hj]
      · simp [hj, inputMatrix_apply_of_lt M (not_le.mp hj)]
    · have hexp : (r * J) () (Sum.inr j) = (if t = j then (1 : ℝ) else 0) -
          ∑ b : Fin t.val, if (Fin.castLE t.isLt.le b : Fin T) = j then M.gainY t b else 0 := by
        simp [r, J, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, pastTargetMap, g,
          recoveryGainRow, sub_eq_add_neg]
      change (r * J) () (Sum.inr j) = (1 - feedbackMatrix M) t j
      rw [hexp, sum_ite_fin_castLE, Matrix.sub_apply, Matrix.one_apply]
      by_cases hj : j.val < t.val
      · have hne : t ≠ j := fun h ↦ Nat.ne_of_gt hj (congrArg Fin.val h); simp [hj, hne]
      · simp [hj, feedbackMatrix_apply_of_le M (not_lt.mp hj)]
  have hrJA : r * J * modelAffineMat M =
      Matrix.fromCols (0 : Matrix Unit (Fin T) ℝ)
        (fun _ j ↦ if j = t then M.noiseStd t else 0) := by
    ext _ (j | j)
    · change ∑ b : Fin T ⊕ Fin T, (r * J) () b * modelAffineMat M b (Sum.inl j) = 0
      rw [Fintype.sum_sum_type, hrJ]; dsimp only [modelAffineMat]
      simp only [Matrix.fromCols, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.one_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hrow := congrFun (congrFun (one_sub_feedbackMatrix_mul_transferMatrix M) t) j
      simp only [Matrix.mul_apply] at hrow; linarith
    · change ∑ b : Fin T ⊕ Fin T, (r * J) () b * modelAffineMat M b (Sum.inr j) =
        if j = t then M.noiseStd t else 0
      rw [Fintype.sum_sum_type, hrJ]; dsimp only [modelAffineMat]
      simp only [Matrix.fromCols, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero,
        Finset.sum_const_zero, zero_add]
      have hrow : ((1 - feedbackMatrix M) * modelNoiseMatrix M) t j =
          if t = j then M.noiseStd t else 0 := by
        rw [modelNoiseMatrix_def, ← Matrix.mul_assoc, one_sub_feedbackMatrix_mul_resolventMatrix,
          Matrix.one_mul, noiseDiagMatrix_def, Matrix.diagonal_apply]
      simpa [Matrix.mul_apply, eq_comm] using hrow
  have hPt_eq : Pt = J * Sγ * Jᵀ := by
    ext i j; simp [Pt, pastCov, J, Matrix.mul_apply, Matrix.one_apply]
  have hrPt_inr : r * Pt *
      (Matrix.fromCols (0 : Matrix (Fin (t.val + 1) ⊕ Fin t.val) Unit ℝ)
        (1 : Matrix (Fin (t.val + 1) ⊕ Fin t.val) (Fin (t.val + 1) ⊕ Fin t.val) ℝ))ᵀ = 0 := by
    have hJA_inr : ∀ (q : Fin (t.val + 1) ⊕ Fin t.val),
        (J * modelAffineMat M) (Sum.inr q) (Sum.inr t) = 0 := by
      rintro (q | q)
      · simp [J, modelAffineMat, pastTargetMap, Matrix.mul_apply, Matrix.one_apply]
      · simpa [J, modelAffineMat, pastTargetMap, Matrix.mul_apply, Matrix.one_apply] using
          isLowerTriangular_modelNoiseMatrix M q.isLt
    rw [hPt_eq]; dsimp only [Sγ]
    rw [modelJointCov_eq_congruence, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    calc r * (J * (modelAffineMat M * Matrix.fromBlocks Sμ 0 0 1 * (modelAffineMat M)ᵀ) * Jᵀ) *
          (Matrix.fromCols 0 (1 : Matrix (Fin (t.val + 1) ⊕ Fin t.val) _ ℝ))ᵀ
        = (r * J * modelAffineMat M) * Matrix.fromBlocks Sμ 0 0 1 *
            ((J * modelAffineMat M)ᵀ *
              (Matrix.fromCols 0 (1 : Matrix (Fin (t.val + 1) ⊕ Fin t.val) _ ℝ))ᵀ) := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = 0 := by
          rw [hrJA]; ext _ q
          simp only [Matrix.mul_apply, Matrix.zero_apply]
          refine Finset.sum_eq_zero fun x _ ↦ mul_eq_zero.mpr ?_
          rcases x with x | x
          · left; refine Finset.sum_eq_zero fun j _ ↦ ?_
            rcases j with j | j <;> simp [Matrix.fromCols]
          · by_cases hxt : x = t
            · subst hxt; right
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              rcases j with j | j
              · simp [Matrix.fromCols]
              · simp [Matrix.fromCols, hJA_inr j]
            · left; refine Finset.sum_eq_zero fun j _ ↦ ?_
              rcases j with j | j
              · simp [Matrix.fromCols]
              · simp only [Matrix.fromCols, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
                split_ifs <;> simp_all
  have hP12 : Pt.submatrix Sum.inl Sum.inr = g * Pt.submatrix Sum.inr Sum.inr := by
    rw [← fromBlocks_submatrix_eq Pt] at hrPt_inr
    simp only [r, Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
      Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.transpose_zero, Matrix.transpose_one,
      Matrix.mul_zero, Matrix.mul_one, zero_add, Matrix.neg_mul] at hrPt_inr
    exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hrPt_inr)
  have hg_eq : Pt.submatrix Sum.inl Sum.inr * (Pt.submatrix Sum.inr Sum.inr)⁻¹ = g := by
    rw [hP12, Matrix.mul_nonsing_inv_cancel_right _ _
      (isUnit_iff_ne_zero.mpr hPt₂₂.det_pos.ne')]
  have hP21 : Pt.submatrix Sum.inr Sum.inl = Pt.submatrix Sum.inr Sum.inr * gᵀ := by
    have h12T : (Pt.submatrix Sum.inl Sum.inr)ᵀ = Pt.submatrix Sum.inr Sum.inl := by
      ext i j; exact (hPt.isHermitian.apply (Sum.inl j) (Sum.inr i)).symm
    rw [← h12T, hP12, Matrix.transpose_mul, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      hPt₂₂.isHermitian.eq]
  have hquad : (r * Pt * rᵀ) () () = M.noiseStd t ^ 2 := by
    rw [hPt_eq]; change (r * (J * modelJointCov M Sμ * Jᵀ) * rᵀ) () () = M.noiseStd t ^ 2
    rw [modelJointCov_eq_congruence, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    have hassoc : r * (J * (modelAffineMat M * Matrix.fromBlocks Sμ 0 0 1 *
          (modelAffineMat M)ᵀ) * Jᵀ) * rᵀ =
        (r * J * modelAffineMat M) * Matrix.fromBlocks Sμ 0 0 1 *
          (r * J * modelAffineMat M)ᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    rw [hassoc, hrJA]
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromCols, Matrix.zero_apply,
      Matrix.one_apply, sq, Finset.mem_univ, Function.swap]
  have hschur : (r * Pt * rᵀ) () () = Pt.gaussianCondCov () () := by
    rw [← fromBlocks_submatrix_eq Pt]
    rw [Matrix.gaussianCondCov_of_posDef (show ((Matrix.fromBlocks (Pt.submatrix Sum.inl Sum.inl)
      (Pt.submatrix Sum.inl Sum.inr) (Pt.submatrix Sum.inr Sum.inl)
      (Pt.submatrix Sum.inr Sum.inr)).submatrix Sum.inr Sum.inr).PosDef from hPt₂₂)]
    have hsub11 : (Matrix.fromBlocks (Pt.submatrix Sum.inl Sum.inl)
        (g * Pt.submatrix Sum.inr Sum.inr)
        (Pt.submatrix Sum.inr Sum.inr * gᵀ)
        (Pt.submatrix Sum.inr Sum.inr)).submatrix Sum.inl Sum.inl =
        Pt.submatrix Sum.inl Sum.inl := by ext i j; rfl
    have hsub12 : (Matrix.fromBlocks (Pt.submatrix Sum.inl Sum.inl) (Pt.submatrix Sum.inl Sum.inr)
        (Pt.submatrix Sum.inr Sum.inl) (Pt.submatrix Sum.inr Sum.inr)).submatrix Sum.inl Sum.inr =
        Pt.submatrix Sum.inl Sum.inr := by ext i j; rfl
    have hsub21 : (Matrix.fromBlocks (Pt.submatrix Sum.inl Sum.inl) (Pt.submatrix Sum.inl Sum.inr)
        (Pt.submatrix Sum.inr Sum.inl) (Pt.submatrix Sum.inr Sum.inr)).submatrix Sum.inr Sum.inl =
        Pt.submatrix Sum.inr Sum.inl := by ext i j; rfl
    have hsub22 : (Matrix.fromBlocks (Pt.submatrix Sum.inl Sum.inl) (Pt.submatrix Sum.inl Sum.inr)
        (Pt.submatrix Sum.inr Sum.inl) (Pt.submatrix Sum.inr Sum.inr)).submatrix Sum.inr Sum.inr =
        Pt.submatrix Sum.inr Sum.inr := by ext i j; rfl
    rw [hsub12, hsub21, hsub22, hP12, hP21, hsub11, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.mpr hPt₂₂.det_pos.ne')]
    simp only [r, Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
      Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul,
      Matrix.transpose_one, Matrix.mul_one, add_neg_cancel, Matrix.zero_mul,
      Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply, add_zero, Matrix.mul_assoc,
      sub_eq_add_neg]
    rfl
  exact ⟨hg_eq, hschur.symm.trans hquad⟩

/-- **Exact round-trip parameter recovery** for `modelJointMeasure M mμ Sμ`. -/
theorem recoverModelOfGaussian_modelJointMeasure {T : ℕ} (M : LinearGaussianIOModel T)
    (mμ : PathSpace T) {Sμ : Matrix (Fin T) (Fin T) ℝ} (hSμ : Sμ.PosDef) :
    recoverModelOfGaussian (modelJointMean M mμ) (posDef_modelJointCov M hSμ) = M := by
  let mγ := modelJointMean M mμ; let Sγ := modelJointCov M Sμ
  have hSγ : Sγ.PosDef := posDef_modelJointCov M hSμ
  ext t s
  · obtain ⟨hg_eq, _⟩ := pastCov_recovery_identities M hSμ t
    rw [recoverModelOfGaussian_gainU, hg_eq]; rfl
  · obtain ⟨hg_eq, _⟩ := pastCov_recovery_identities M hSμ t
    rw [recoverModelOfGaussian_gainY, hg_eq]; rfl
  · obtain ⟨hg_eq, _⟩ := pastCov_recovery_identities M hSμ t
    let Pt := pastCov Sγ t
    have hPt₂₂ : (Pt.submatrix Sum.inr Sum.inr).PosDef :=
      posDef_submatrix_inr (posDef_pastCov hSγ t)
    rw [recoverModelOfGaussian_offset, EuclideanSpace.gaussianCondMean_of_posDef _ hPt₂₂,
      PiLp.add_apply, zero_sub, map_neg, PiLp.neg_apply, ← sub_eq_add_neg, hg_eq]
    have hg_apply :
        ((recoveryGainRow M t).toEuclideanLin (EuclideanSpace.sumEquivProd (pastMean mγ t)).2) () =
        (∑ r : Fin (t.val + 1), M.gainU t r * mμ (Fin.castLE (by omega) r)) +
        (∑ r : Fin t.val, M.gainY t r *
          ((transferMatrix M).toEuclideanLin mμ +
            (resolventMatrix M).toEuclideanLin (WithLp.toLp 2 M.offset))
            (Fin.castLE t.isLt.le r)) := by
      rw [toEuclideanLin_apply, Fintype.sum_sum_type]; simp [recoveryGainRow, pastMean,
        pastTargetMap, mγ, modelJointMean]
    have hmean_t : (EuclideanSpace.sumEquivProd (pastMean mγ t)).1 () =
        ((transferMatrix M).toEuclideanLin mμ) t +
          ((resolventMatrix M).toEuclideanLin (WithLp.toLp 2 M.offset)) t := by
      change mγ (Sum.inr t) = _; simp [mγ, modelJointMean]
    rw [hg_apply, hmean_t, ← inputMatrix_toEuclideanLin_apply M mμ t,
      ← feedbackMatrix_toEuclideanLin_apply M
        ((transferMatrix M).toEuclideanLin mμ +
          (resolventMatrix M).toEuclideanLin (WithLp.toLp 2 M.offset)) t]
    have hsub_lin : ∀ v : PathSpace T,
        ((1 - feedbackMatrix M).toEuclideanLin v) t =
          v t - ((feedbackMatrix M).toEuclideanLin v) t := by
      intro v; simp only [toEuclideanLin_apply, Matrix.sub_apply, Matrix.one_apply, sub_mul,
        ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
    have hΦU :
        ((1 - feedbackMatrix M).toEuclideanLin ((transferMatrix M).toEuclideanLin mμ)) t =
          ((inputMatrix M).toEuclideanLin mμ) t := by
      change (((1 - feedbackMatrix M).toEuclideanLin.comp
        (transferMatrix M).toEuclideanLin) mμ) t = _
      rw [← Matrix.toLpLin_mul, one_sub_feedbackMatrix_mul_transferMatrix]
    have hΦb : ((1 - feedbackMatrix M).toEuclideanLin
        ((resolventMatrix M).toEuclideanLin (WithLp.toLp 2 M.offset))) t = M.offset t := by
      change (((1 - feedbackMatrix M).toEuclideanLin.comp
        (resolventMatrix M).toEuclideanLin) (WithLp.toLp 2 M.offset)) t = _
      rw [← Matrix.toLpLin_mul, one_sub_feedbackMatrix_mul_resolventMatrix, Matrix.toLpLin_one,
        LinearMap.id_apply]
    rw [hsub_lin] at hΦU hΦb; simp only [map_add, PiLp.add_apply]; linarith
  · obtain ⟨_, hvar⟩ := pastCov_recovery_identities M hSμ t
    rw [recoverModelOfGaussian_noiseStd, hvar, Real.sqrt_sq (M.noiseStd_pos t).le]

end Papers.arxiv_2604_01406
