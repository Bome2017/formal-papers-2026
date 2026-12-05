module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Berret, Frédéric Jean,
   "Stochastic Optimal Feedforward-Feedback Control for Partially Observable Sensorimotor
   Systems", arXiv:2603.04994 (v1), https://arxiv.org/abs/2603.04994. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2603_04994.ControlRiccatiAndTrace

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Closed-Loop Statistical Linearization and Block Covariance Decomposition

This module formalizes under standard Lean axioms the closed-loop mean synchronization and
$2n \times 2n$ block covariance decomposition of the statistical linearization method for partially
observable nonlinear stochastic control systems:

1. Coupled closed-loop $(x, \hat{x})$ augmented drift and diffusion on $\mathbb{R}^{n+n}$,
   existence of the synchronized nominal mean $(m^{\mathrm{ol}}, m^{\mathrm{ol}})$, and global
   uniqueness of the synchronized mean under Carathéodory Lipschitz regularity.
2. Exact $2n \times 2n$ partial Fréchet Jacobian and noise covariance $\mathbf{G}\mathbf{G}^\top$
   along the synchronized mean, unique block covariance decomposition
   $P_{11} = \Sigma + P$, $P_{12} = P_{21} = P_{22} = \Sigma$, and Kalman-Bucy projection and
   estimation-error covariance identities, together with $\mathcal{L}^2$ gain/matrix integrability
   helpers consumed by `StatisticalLinearizationMain`.

## Main declarations

* `Papers.«arxiv-2603.04994».closedLoopAugmentedDrift`,
  `Papers.«arxiv-2603.04994».closedLoopAugmentedDiff`,
  `Papers.«arxiv-2603.04994».IsClosedLoopMeanSolOn`,
  `Papers.«arxiv-2603.04994».IsNominalMeanTrajOn.isClosedLoopMeanSolOn_self`,
  `Papers.«arxiv-2603.04994».IsClosedLoopMeanSolOn.eqOn_nominal_of_lipschitz`.
* `Papers.«arxiv-2603.04994».augmentedJacobianBlock`,
  `Papers.«arxiv-2603.04994».augmentedNoiseCovBlock`,
  `Papers.«arxiv-2603.04994».statLinJacobian_closedLoopAugmentedDrift`,
  `Papers.«arxiv-2603.04994».isForwardLyapunovSolOn_assembledAugmentedCov`,
  `Papers.«arxiv-2603.04994».augmentedCov_blocks_eq_of_isForwardLyapunovSolOn`.

## Source correspondence

* `draft_natcompsci.tex`:
  Methods proof of Theorem 2 (lines 395–476), including coupled closed-loop SDE and mean
  synchronization (lines 405–443), block covariance formula, estimator covariance ODE, and
  Kalman–Bucy connection (Remark 4, lines 444–476).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2603_04994

open Filter Function Matrix MeasureTheory Set
open scoped Matrix MatrixOrder Matrix.Norms.Elementwise NNReal Topology

/-! ### Private Norm, Tuple, and Block-Matrix Helpers -/

section PrivateHelpers

private lemma norm_matrix_mul_le_card {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    ‖A * B‖ ≤ (Fintype.card n : ℝ) * ‖A‖ * ‖B‖ := by
  rw [Matrix.norm_le_iff (by positivity)]
  intro i k
  rw [Matrix.mul_apply, Real.norm_eq_abs]
  calc |∑ j : n, A i j * B j k|
      ≤ ∑ j : n, |A i j * B j k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : n, ‖A‖ * ‖B‖ := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
        exact mul_le_mul (Matrix.norm_apply_le_norm A) (Matrix.norm_apply_le_norm B)
          (norm_nonneg _) (norm_nonneg _)
    _ = (Fintype.card n : ℝ) * ‖A‖ * ‖B‖ := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma norm_mulVec_le_card {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (v : n → ℝ) :
    ‖A *ᵥ v‖ ≤ (Fintype.card n : ℝ) * ‖A‖ * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  rw [mulVec, dotProduct, Real.norm_eq_abs]
  calc |∑ j : n, A i j * v j|
      ≤ ∑ j : n, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : n, ‖A‖ * ‖v‖ := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
        exact mul_le_mul (Matrix.norm_apply_le_norm A) (norm_le_pi_norm v j)
          (norm_nonneg _) (norm_nonneg _)
    _ = (Fintype.card n : ℝ) * ‖A‖ * ‖v‖ := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Continuity of matrix multiplication on finite real matrices. -/
theorem continuous_matrix_mul_aux {m n p : Type*} [Fintype n] :
    Continuous (fun q : Matrix m n ℝ × Matrix n p ℝ ↦ q.1 * q.2) :=
  continuous_matrix fun i k ↦ by
    simp only [Matrix.mul_apply]
    refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
    exact Continuous.mul
      (f := fun q : Matrix m n ℝ × Matrix n p ℝ ↦ q.1 i j)
      (g := fun q : Matrix m n ℝ × Matrix n p ℝ ↦ q.2 j k)
      ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst))
      ((continuous_apply k).comp ((continuous_apply j).comp continuous_snd))

/-- Continuity of matrix transposition on real matrices. -/
theorem continuous_matrix_transpose_aux {m n : Type*} :
    Continuous (Matrix.transpose : Matrix m n ℝ → Matrix n m ℝ) :=
  continuous_matrix fun i j ↦ (continuous_apply i).comp (continuous_apply j)

/-- First-order `ContinuousOn` product rule for real matrix-valued functions. -/
theorem continuousOn_matrix_mul_aux {m n p : Type*} [Fintype n] {s : Set ℝ}
    {A : ℝ → Matrix m n ℝ} {B : ℝ → Matrix n p ℝ}
    (hA : ContinuousOn A s) (hB : ContinuousOn B s) :
    ContinuousOn (fun t ↦ A t * B t) s :=
  continuous_matrix_mul_aux.comp_continuousOn (hA.prodMk hB)

/-- First-order `ContinuousOn` transpose rule for real matrix-valued functions. -/
theorem continuousOn_matrix_transpose_aux {m n : Type*} {s : Set ℝ}
    {A : ℝ → Matrix m n ℝ} (hA : ContinuousOn A s) :
    ContinuousOn (fun t ↦ (A t)ᵀ) s :=
  continuous_matrix_transpose_aux.comp_continuousOn hA

/-- First-order `AEStronglyMeasurable` product rule for real matrix-valued functions. -/
theorem aestronglyMeasurable_matrix_mul_aux {m n p : Type*} [Fintype n] {μ : Measure ℝ}
    {A : ℝ → Matrix m n ℝ} {B : ℝ → Matrix n p ℝ}
    (hA : AEStronglyMeasurable A μ) (hB : AEStronglyMeasurable B μ) :
    AEStronglyMeasurable (fun t ↦ A t * B t) μ :=
  continuous_matrix_mul_aux.comp_aestronglyMeasurable (hA.prodMk hB)

/-- First-order `AEStronglyMeasurable` transpose rule for real matrix-valued functions. -/
theorem aestronglyMeasurable_matrix_transpose_aux {m n : Type*} {μ : Measure ℝ}
    {A : ℝ → Matrix m n ℝ} (hA : AEStronglyMeasurable A μ) :
    AEStronglyMeasurable (fun t ↦ (A t)ᵀ) μ :=
  continuous_matrix_transpose_aux.comp_aestronglyMeasurable hA

private def clmMatrixApply {m n : Type*} (i : m) (j : n) : Matrix m n ℝ →L[ℝ] ℝ :=
  { toLinearMap :=
      { toFun := fun M ↦ M i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    cont := (continuous_apply j).comp (continuous_apply i) }

private def clmMulVec {m n : Type*} [Fintype n] (M : Matrix m n ℝ) :
    (n → ℝ) →L[ℝ] (m → ℝ) :=
  LinearMap.toContinuousLinearMap M.mulVecLin

@[simp]
private lemma clmMulVec_apply {m n : Type*} [Fintype n] (M : Matrix m n ℝ) (v : n → ℝ) :
    clmMulVec M v = M *ᵥ v := rfl

private def projLeftCLM (n : ℕ) : (Fin (n + n) → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (Fin.castAdd n i)

private def projRightCLM (n : ℕ) : (Fin (n + n) → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (Fin.natAdd n i)

@[simp]
private lemma projLeftCLM_apply (n : ℕ) (z : Fin (n + n) → ℝ) (i : Fin n) :
    projLeftCLM n z i = z (Fin.castAdd n i) := rfl

@[simp]
private lemma projRightCLM_apply (n : ℕ) (z : Fin (n + n) → ℝ) (i : Fin n) :
    projRightCLM n z i = z (Fin.natAdd n i) := rfl

private lemma fin_append_add {n : ℕ} (x₁ x₂ y₁ y₂ : Fin n → ℝ) :
    Fin.append (x₁ + x₂) (y₁ + y₂) = Fin.append x₁ y₁ + Fin.append x₂ y₂ := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
  · simp [Fin.append_left]
  · simp only [Pi.add_apply, Fin.append_right]

private lemma fin_append_smul {n : ℕ} (c : ℝ) (x y : Fin n → ℝ) :
    Fin.append (c • x) (c • y) = c • Fin.append x y := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
  · simp [Fin.append_left]
  · simp only [Pi.smul_apply, smul_eq_mul, Fin.append_right]

private def appendProdCLM (n : ℕ) : ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin (n + n) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ Fin.append p.1 p.2
      map_add' := fun p q ↦ fin_append_add p.1 q.1 p.2 q.2
      map_smul' := fun c p ↦ fin_append_smul c p.1 p.2 }

@[simp]
private lemma appendProdCLM_apply (n : ℕ) (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    appendProdCLM n p = Fin.append p.1 p.2 := rfl

private lemma reindex_fromBlocks_mulVec {n : ℕ}
    (M₁₁ M₁₂ M₂₁ M₂₂ : Matrix (Fin n) (Fin n) ℝ) (z : Fin (n + n) → ℝ) :
    (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂)) *ᵥ z =
      Fin.append (M₁₁ *ᵥ projLeftCLM n z + M₁₂ *ᵥ projRightCLM n z)
        (M₂₁ *ᵥ projLeftCLM n z + M₂₂ *ᵥ projRightCLM n z) := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
  · simp only [Fin.append_left, Pi.add_apply, mulVec, dotProduct, Matrix.reindex_apply,
      Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd]
    rw [← finSumFinEquiv.sum_comp]
    simp [Fintype.sum_sum_type, projLeftCLM, projRightCLM]
  · simp only [Fin.append_right, Pi.add_apply, mulVec, dotProduct, Matrix.reindex_apply,
      Matrix.submatrix_apply, finSumFinEquiv_symm_apply_natAdd]
    rw [← finSumFinEquiv.sum_comp]
    simp [Fintype.sum_sum_type, projLeftCLM, projRightCLM]

private lemma reindex_mul_reindex {α β γ : Type*} [Fintype β] {α' β' γ' : Type*} [Fintype β']
    (e₁ : α ≃ α') (e₂ : β ≃ β') (e₃ : γ ≃ γ')
    (A : Matrix α β ℝ) (B : Matrix β γ ℝ) :
    Matrix.reindex e₁ e₂ A * Matrix.reindex e₂ e₃ B = Matrix.reindex e₁ e₃ (A * B) := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← e₂.sum_comp]
  simp [Equiv.symm_apply_apply]

private lemma reindex_transpose_eq {α β α' β' : Type*} (e₁ : α ≃ α') (e₂ : β ≃ β')
    (A : Matrix α β ℝ) :
    (Matrix.reindex e₁ e₂ A)ᵀ = Matrix.reindex e₂ e₁ Aᵀ := rfl

private lemma reindex_add_eq {α β α' β' : Type*} (e₁ : α ≃ α') (e₂ : β ≃ β')
    (A B : Matrix α β ℝ) :
    Matrix.reindex e₁ e₂ (A + B) = Matrix.reindex e₁ e₂ A + Matrix.reindex e₁ e₂ B := by
  ext i j; rfl

private lemma norm_matrix_le_sum_norm {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : ‖M‖ ≤ ∑ i : m, ∑ j : n, ‖M i j‖ := by
  have h0 : (0 : ℝ) ≤ ∑ i : m, ∑ j : n, ‖M i j‖ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  rw [Matrix.norm_le_iff h0]
  intro i j
  exact (Finset.single_le_sum (fun b _ ↦ norm_nonneg (M i b)) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ norm_nonneg (M a b))
      (Finset.mem_univ i))

/-- `L¹` integrability of `L` on `[0, T]` when `L` lies in `MemGainL2 T`. -/
theorem integrableOn_elementwise_of_memGainL2 {m n : ℕ} {T : ℝ}
    {L : ℝ → Matrix (Fin m) (Fin n) ℝ} (hL : MemGainL2 T L) :
    IntegrableOn L (Icc 0 T) volume := by
  rw [memGainL2_iff] at hL
  have hij : ∀ i : Fin m, ∀ j : Fin n, IntegrableOn (fun t ↦ L t i j) (Icc 0 T) volume := by
    intro i j
    change Integrable (fun t ↦ L t i j) (volume.restrict (Icc 0 T))
    rw [← horizonMeasure_def]
    exact (hL i j).integrable one_le_two
  have haesm : AEStronglyMeasurable L (volume.restrict (Icc 0 T)) := by
    change AEStronglyMeasurable (fun t ↦ Matrix.of (fun i j ↦ L t i j)) (volume.restrict (Icc 0 T))
    have hm : AEMeasurable (fun t (i : Fin m) (j : Fin n) ↦ L t i j)
        (volume.restrict (Icc 0 T)) :=
      AEMeasurable.of_eval fun i ↦ AEMeasurable.of_eval fun j ↦
        (hij i j).aestronglyMeasurable.aemeasurable
    exact hm.aestronglyMeasurable
  have hsum : IntegrableOn (fun t ↦ ∑ i : Fin m, ∑ j : Fin n, ‖L t i j‖) (Icc 0 T) volume :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hij i j).norm
  refine hsum.mono' haesm (Eventually.of_forall fun t ↦ ?_)
  simpa only [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    norm_nonneg _)] using norm_matrix_le_sum_norm (L t)

/-- `L²` membership of `t ↦ ‖u t‖` on `horizonMeasure T` when `u` lies in `MemOpenLoopL2 T`. -/
theorem memLp_two_norm_of_memOpenLoopL2 {m : ℕ} {T : ℝ}
    {u : ℝ → Fin m → ℝ} (hu : MemOpenLoopL2 T u) :
    MemLp (fun t ↦ ‖u t‖) 2 (horizonMeasure T) := by
  rw [memOpenLoopL2_iff] at hu
  have haesm_u : AEStronglyMeasurable u (horizonMeasure T) :=
    (AEMeasurable.of_eval fun j ↦ (hu j).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hsum : MemLp (fun t ↦ ∑ j : Fin m, ‖u t j‖) 2 (horizonMeasure T) :=
    memLp_finsetSum Finset.univ fun j _ ↦ (hu j).norm
  refine hsum.mono haesm_u.norm (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  have hle : ‖u t‖ ≤ ∑ j : Fin m, ‖u t j‖ :=
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).mpr fun j ↦
      Finset.single_le_sum (fun k _ ↦ norm_nonneg (u t k)) (Finset.mem_univ j)
  simpa only [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] using hle

/-- `L²` membership of `t ↦ ‖L t‖` on `horizonMeasure T` when `L` lies in `MemGainL2 T`. -/
theorem memLp_two_norm_of_memGainL2 {m n : ℕ} {T : ℝ}
    {L : ℝ → Matrix (Fin m) (Fin n) ℝ} (hL : MemGainL2 T L) :
    MemLp (fun t ↦ ‖L t‖) 2 (horizonMeasure T) := by
  rw [memGainL2_iff] at hL
  have haesm_L : AEStronglyMeasurable L (horizonMeasure T) := by
    change AEStronglyMeasurable (fun t ↦ Matrix.of (fun i j ↦ L t i j)) (horizonMeasure T)
    have hm : AEMeasurable (fun t (i : Fin m) (j : Fin n) ↦ L t i j) (horizonMeasure T) :=
      AEMeasurable.of_eval fun i ↦ AEMeasurable.of_eval fun j ↦
        (hL i j).aestronglyMeasurable.aemeasurable
    exact hm.aestronglyMeasurable
  have hsum : MemLp (fun t ↦ ∑ i : Fin m, ∑ j : Fin n, ‖L t i j‖) 2 (horizonMeasure T) :=
    memLp_finsetSum Finset.univ fun i _ ↦
      memLp_finsetSum Finset.univ fun j _ ↦ (hL i j).norm
  refine hsum.mono haesm_L.norm (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact (norm_matrix_le_sum_norm (L t)).trans (Real.norm_eq_abs _ ▸ le_abs_self _)

private lemma integrableOn_mul_continuousOn_real' {k u : ℝ → ℝ} {T : ℝ}
    (hk : IntegrableOn k (Icc 0 T)) (hu : ContinuousOn u (Icc 0 T)) :
    IntegrableOn (fun s ↦ k s * u s) (Icc 0 T) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  refine ((Integrable.norm hk).mul_const (max M 0)).mono'
    (hk.aestronglyMeasurable.mul (hu.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _)

/-- `L¹` integrability of `A s * P s` on `[0, T]` when `A` is integrable and `P` is continuous. -/
theorem integrableOn_matrix_mul_continuousOn_aux {m n p : Type*} [Fintype m] [Fintype n]
    [Fintype p] {A : ℝ → Matrix m n ℝ} {P : ℝ → Matrix n p ℝ} {T : ℝ}
    (hA : IntegrableOn A (Icc 0 T)) (hP : ContinuousOn P (Icc 0 T)) :
    IntegrableOn (fun s ↦ A s * P s) (Icc 0 T) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hP
  refine ((Integrable.norm hA).const_mul ((Fintype.card n : ℝ) * max M 0)).mono'
    (aestronglyMeasurable_matrix_mul_aux hA.aestronglyMeasurable
      (hP.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have h1 := mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0))
    (by positivity : 0 ≤ (Fintype.card n : ℝ) * ‖A s‖)
  exact (norm_matrix_mul_le_card _ _).trans (by linarith)

/-- `L¹` integrability of `P s * A s` on `[0, T]` when `P` is continuous and `A` is integrable. -/
theorem integrableOn_continuousOn_mul_matrix_aux {m n p : Type*} [Fintype m] [Fintype n]
    [Fintype p] {P : ℝ → Matrix m n ℝ} {A : ℝ → Matrix n p ℝ} {T : ℝ}
    (hP : ContinuousOn P (Icc 0 T)) (hA : IntegrableOn A (Icc 0 T)) :
    IntegrableOn (fun s ↦ P s * A s) (Icc 0 T) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hP
  refine ((Integrable.norm hA).const_mul ((Fintype.card n : ℝ) * max M 0)).mono'
    (aestronglyMeasurable_matrix_mul_aux
      (hP.aestronglyMeasurable measurableSet_Icc) hA.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have h1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0))
      (Nat.cast_nonneg (Fintype.card n))) (norm_nonneg (A s))
  exact (norm_matrix_mul_le_card _ _).trans (by linarith)

end PrivateHelpers

/-! ### 1. Coupled Closed-Loop $(x, \hat{x})$ System and Mean Synchronization -/

section ClosedLoopAndMeanSync

variable {n m p k : ℕ}

/-- Augmented closed-loop drift $\mathbf{f}(t, (x, \hat{x}), (u^{\mathrm{ol}}, L)) \in
\mathbb{R}^{n+n}$ of the coupled state and linearized Kalman filter process:
$$\mathbf{f}\bigl(t, (x, \hat{x}), (u^{\mathrm{ol}}, L)\bigr) =
  \begin{pmatrix}
    f\bigl(t, x, u^{\mathrm{ol}} + L(\hat{x} - m^{\mathrm{ol}}(t))\bigr) \\
    f\bigl(t, \hat{x}, u^{\mathrm{ol}} + L(\hat{x} - m^{\mathrm{ol}}(t))\bigr) +
      K(t)\bigl(g(t, x) - g(t, \hat{x})\bigr)
  \end{pmatrix}.$$ -/
def closedLoopAugmentedDrift (sde : PartiallyObservedSDE n m p k)
    (m_ol : ℝ → Fin n → ℝ) (K : ℝ → Matrix (Fin n) (Fin p) ℝ)
    (t : ℝ) (z : Fin (n + n) → ℝ)
    (bf_u : (Fin m → ℝ) × Matrix (Fin m) (Fin n) ℝ) : Fin (n + n) → ℝ :=
  let x : Fin n → ℝ := fun i ↦ z (Fin.castAdd n i)
  let xhat : Fin n → ℝ := fun i ↦ z (Fin.natAdd n i)
  let u : Fin m → ℝ := bf_u.1 + bf_u.2 *ᵥ (xhat - m_ol t)
  Fin.append (sde.drift t x u)
    (sde.drift t xhat u + K t *ᵥ (sde.obsDrift t x - sde.obsDrift t xhat))

theorem closedLoopAugmentedDrift_def (sde : PartiallyObservedSDE n m p k)
    (m_ol : ℝ → Fin n → ℝ) (K : ℝ → Matrix (Fin n) (Fin p) ℝ)
    (t : ℝ) (z : Fin (n + n) → ℝ)
    (bf_u : (Fin m → ℝ) × Matrix (Fin m) (Fin n) ℝ) :
    closedLoopAugmentedDrift sde m_ol K t z bf_u =
      Fin.append
        (sde.drift t (fun i ↦ z (Fin.castAdd n i))
          (bf_u.1 + bf_u.2 *ᵥ ((fun i ↦ z (Fin.natAdd n i)) - m_ol t)))
        (sde.drift t (fun i ↦ z (Fin.natAdd n i))
          (bf_u.1 + bf_u.2 *ᵥ ((fun i ↦ z (Fin.natAdd n i)) - m_ol t)) +
          K t *ᵥ (sde.obsDrift t (fun i ↦ z (Fin.castAdd n i)) -
            sde.obsDrift t (fun i ↦ z (Fin.natAdd n i)))) := rfl

@[simp, grind =]
theorem closedLoopAugmentedDrift_append (sde : PartiallyObservedSDE n m p k)
    (m_ol : ℝ → Fin n → ℝ) (K : ℝ → Matrix (Fin n) (Fin p) ℝ)
    (t : ℝ) (x xhat : Fin n → ℝ) (u_ol_t : Fin m → ℝ) (L_t : Matrix (Fin m) (Fin n) ℝ) :
    closedLoopAugmentedDrift sde m_ol K t (Fin.append x xhat) (u_ol_t, L_t) =
      Fin.append (sde.drift t x (u_ol_t + L_t *ᵥ (xhat - m_ol t)))
        (sde.drift t xhat (u_ol_t + L_t *ᵥ (xhat - m_ol t)) +
          K t *ᵥ (sde.obsDrift t x - sde.obsDrift t xhat)) := by
  simp only [closedLoopAugmentedDrift_def, Fin.append_left, Fin.append_right]

theorem closedLoopAugmentedDrift_at_nominal (sde : PartiallyObservedSDE n m p k)
    (m_ol : ℝ → Fin n → ℝ) (K : ℝ → Matrix (Fin n) (Fin p) ℝ)
    (t : ℝ) (u_ol_t : Fin m → ℝ) (L_t : Matrix (Fin m) (Fin n) ℝ) :
    closedLoopAugmentedDrift sde m_ol K t (Fin.append (m_ol t) (m_ol t)) (u_ol_t, L_t) =
      Fin.append (sde.drift t (m_ol t) u_ol_t) (sde.drift t (m_ol t) u_ol_t) := by
  simp [closedLoopAugmentedDrift_append]

/-- Augmented closed-loop diffusion matrix $\mathbf{G}(t, (x, \hat{x}), (u^{\mathrm{ol}}, L)) \in
M_{n+n, k+p}(\mathbb{R})$ of the coupled state and linearized Kalman filter process:
$$\mathbf{G}\bigl(t, (x, \hat{x}), (u^{\mathrm{ol}}, L)\bigr) =
  \begin{pmatrix}
    G\bigl(t, x, u^{\mathrm{ol}} + L(\hat{x} - m^{\mathrm{ol}}(t))\bigr) & 0 \\
    0 & K(t) H(t, x)
  \end{pmatrix}.$$ -/
def closedLoopAugmentedDiff (sde : PartiallyObservedSDE n m p k)
    (m_ol : ℝ → Fin n → ℝ) (K : ℝ → Matrix (Fin n) (Fin p) ℝ)
    (t : ℝ) (z : Fin (n + n) → ℝ)
    (bf_u : (Fin m → ℝ) × Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin (n + n)) (Fin (k + p)) ℝ :=
  let x : Fin n → ℝ := fun i ↦ z (Fin.castAdd n i)
  let xhat : Fin n → ℝ := fun i ↦ z (Fin.natAdd n i)
  let u : Fin m → ℝ := bf_u.1 + bf_u.2 *ᵥ (xhat - m_ol t)
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (sde.diff t x u) 0 0 (K t * sde.obsDiff t x))

theorem closedLoopAugmentedDiff_def (sde : PartiallyObservedSDE n m p k)
    (m_ol : ℝ → Fin n → ℝ) (K : ℝ → Matrix (Fin n) (Fin p) ℝ)
    (t : ℝ) (z : Fin (n + n) → ℝ)
    (bf_u : (Fin m → ℝ) × Matrix (Fin m) (Fin n) ℝ) :
    closedLoopAugmentedDiff sde m_ol K t z bf_u =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks
          (sde.diff t (fun i ↦ z (Fin.castAdd n i))
            (bf_u.1 + bf_u.2 *ᵥ ((fun i ↦ z (Fin.natAdd n i)) - m_ol t)))
          0 0 (K t * sde.obsDiff t (fun i ↦ z (Fin.castAdd n i)))) := rfl

@[simp, grind =]
theorem closedLoopAugmentedDiff_append (sde : PartiallyObservedSDE n m p k)
    (m_ol : ℝ → Fin n → ℝ) (K : ℝ → Matrix (Fin n) (Fin p) ℝ)
    (t : ℝ) (x xhat : Fin n → ℝ) (u_ol_t : Fin m → ℝ) (L_t : Matrix (Fin m) (Fin n) ℝ) :
    closedLoopAugmentedDiff sde m_ol K t (Fin.append x xhat) (u_ol_t, L_t) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (sde.diff t x (u_ol_t + L_t *ᵥ (xhat - m_ol t))) 0 0
          (K t * sde.obsDiff t x)) := by
  simp only [closedLoopAugmentedDiff_def, Fin.append_left, Fin.append_right]

theorem closedLoopAugmentedDiff_at_nominal (sde : PartiallyObservedSDE n m p k)
    (m_ol : ℝ → Fin n → ℝ) (K : ℝ → Matrix (Fin n) (Fin p) ℝ)
    (t : ℝ) (u_ol : ℝ → Fin m → ℝ) (L_t : Matrix (Fin m) (Fin n) ℝ) :
    closedLoopAugmentedDiff sde m_ol K t (Fin.append (m_ol t) (m_ol t)) (u_ol t, L_t) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (linStateDiff sde m_ol u_ol t) 0 0
          (K t * linObsDiff sde m_ol t)) := by
  simp [closedLoopAugmentedDiff_append, linStateDiff_def, linObsDiff_def]

/-- Coupled Carathéodory solution predicate on $[0, T]$ for the statistical-linearization mean
differential equations
$$\dot{m} = f\bigl(t, m, u^{\mathrm{ol}} + L(\hat{m} - m^{\mathrm{ol}})\bigr), \qquad
  \dot{\hat{m}} = f\bigl(t, \hat{m}, u^{\mathrm{ol}} + L(\hat{m} - m^{\mathrm{ol}})\bigr) +
    K\bigl(g(t, m) - g(t, \hat{m})\bigr)$$
with synchronized initial conditions $m(0) = \hat{m}(0) = m_0$. -/
def IsClosedLoopMeanSolOn (sde : PartiallyObservedSDE n m p k) (m₀ : Fin n → ℝ)
    (m_ol : ℝ → Fin n → ℝ) (u_ol : ℝ → Fin m → ℝ)
    (L : ℝ → Matrix (Fin m) (Fin n) ℝ) (K : ℝ → Matrix (Fin n) (Fin p) ℝ) (T : ℝ)
    (m_x m_xhat : ℝ → Fin n → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval m_x 0 T ∧ AbsolutelyContinuousOnInterval m_xhat 0 T ∧
    m_x 0 = m₀ ∧ m_xhat 0 = m₀ ∧
    (∀ t ∈ Icc 0 T,
      m_x t = m₀ + ∫ s in (0 : ℝ)..t, sde.drift s (m_x s) (u_ol s + L s *ᵥ (m_xhat s - m_ol s))) ∧
    (∀ t ∈ Icc 0 T,
      m_xhat t = m₀ + ∫ s in (0 : ℝ)..t,
        (sde.drift s (m_xhat s) (u_ol s + L s *ᵥ (m_xhat s - m_ol s)) +
          K s *ᵥ (sde.obsDrift s (m_x s) - sde.obsDrift s (m_xhat s))))

theorem isClosedLoopMeanSolOn_def (sde : PartiallyObservedSDE n m p k) (m₀ : Fin n → ℝ)
    (m_ol : ℝ → Fin n → ℝ) (u_ol : ℝ → Fin m → ℝ)
    (L : ℝ → Matrix (Fin m) (Fin n) ℝ) (K : ℝ → Matrix (Fin n) (Fin p) ℝ) (T : ℝ)
    (m_x m_xhat : ℝ → Fin n → ℝ) :
    IsClosedLoopMeanSolOn sde m₀ m_ol u_ol L K T m_x m_xhat =
      (AbsolutelyContinuousOnInterval m_x 0 T ∧ AbsolutelyContinuousOnInterval m_xhat 0 T ∧
        m_x 0 = m₀ ∧ m_xhat 0 = m₀ ∧
        (∀ t ∈ Icc 0 T, m_x t =
          m₀ + ∫ s in (0 : ℝ)..t, sde.drift s (m_x s) (u_ol s + L s *ᵥ (m_xhat s - m_ol s))) ∧
        (∀ t ∈ Icc 0 T, m_xhat t = m₀ + ∫ s in (0 : ℝ)..t,
          (sde.drift s (m_xhat s) (u_ol s + L s *ᵥ (m_xhat s - m_ol s)) +
            K s *ᵥ (sde.obsDrift s (m_x s) - sde.obsDrift s (m_xhat s))))) := rfl

@[simp, grind =]
theorem isClosedLoopMeanSolOn_iff (sde : PartiallyObservedSDE n m p k) (m₀ : Fin n → ℝ)
    (m_ol : ℝ → Fin n → ℝ) (u_ol : ℝ → Fin m → ℝ)
    (L : ℝ → Matrix (Fin m) (Fin n) ℝ) (K : ℝ → Matrix (Fin n) (Fin p) ℝ) (T : ℝ)
    (m_x m_xhat : ℝ → Fin n → ℝ) :
    IsClosedLoopMeanSolOn sde m₀ m_ol u_ol L K T m_x m_xhat ↔
      AbsolutelyContinuousOnInterval m_x 0 T ∧ AbsolutelyContinuousOnInterval m_xhat 0 T ∧
        m_x 0 = m₀ ∧ m_xhat 0 = m₀ ∧
        (∀ t ∈ Icc 0 T, m_x t =
          m₀ + ∫ s in (0 : ℝ)..t, sde.drift s (m_x s) (u_ol s + L s *ᵥ (m_xhat s - m_ol s))) ∧
        (∀ t ∈ Icc 0 T, m_xhat t = m₀ + ∫ s in (0 : ℝ)..t,
          (sde.drift s (m_xhat s) (u_ol s + L s *ᵥ (m_xhat s - m_ol s)) +
            K s *ᵥ (sde.obsDrift s (m_x s) - sde.obsDrift s (m_xhat s)))) := Iff.rfl

/-- **Existence of synchronized mean:** if $m^{\mathrm{ol}}$ solves the nominal mean ODE on
$[0, T]$, then $(m^{\mathrm{ol}}, m^{\mathrm{ol}})$ solves the coupled closed-loop statistical-
linearization mean ODEs on $[0, T]$ for every feedback gain $L$ and filter gain $K$. -/
theorem IsNominalMeanTrajOn.isClosedLoopMeanSolOn_self {sde : PartiallyObservedSDE n m p k}
    {m₀ : Fin n → ℝ} {u_ol : ℝ → Fin m → ℝ} {T : ℝ} {m_ol : ℝ → Fin n → ℝ}
    (hm : IsNominalMeanTrajOn sde m₀ u_ol T m_ol)
    (L : ℝ → Matrix (Fin m) (Fin n) ℝ) (K : ℝ → Matrix (Fin n) (Fin p) ℝ) :
    IsClosedLoopMeanSolOn sde m₀ m_ol u_ol L K T m_ol m_ol := by
  rw [isNominalMeanTrajOn_iff] at hm
  refine ⟨hm.1, hm.1, hm.2.1, hm.2.1, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · simpa only [sub_self, mulVec_zero, add_zero] using hm.2.2 t ht
  · simpa only [sub_self, mulVec_zero, add_zero] using hm.2.2 t ht

/-- Stacked $\mathbb{R}^{n+n}$ form of synchronized mean existence: if $m^{\mathrm{ol}}$ solves
`IsNominalMeanTrajOn` and its nominal drift is interval integrable on $[0, T]$, then
$t \mapsto \mathrm{append}(m^{\mathrm{ol}}(t), m^{\mathrm{ol}}(t))$ solves the augmented mean ODE
governed by `closedLoopAugmentedDrift`. -/
theorem IsNominalMeanTrajOn.augmentedMean_eq_add_intervalIntegral
    {sde : PartiallyObservedSDE n m p k} {m₀ : Fin n → ℝ} {u_ol : ℝ → Fin m → ℝ}
    {T : ℝ} {m_ol : ℝ → Fin n → ℝ}
    (hm : IsNominalMeanTrajOn sde m₀ u_ol T m_ol)
    (hint : IntegrableOn (fun s ↦ sde.drift s (m_ol s) (u_ol s)) (Icc 0 T) volume)
    (L : ℝ → Matrix (Fin m) (Fin n) ℝ) (K : ℝ → Matrix (Fin n) (Fin p) ℝ) :
    AbsolutelyContinuousOnInterval (fun t ↦ Fin.append (m_ol t) (m_ol t)) 0 T ∧
      Fin.append (m_ol 0) (m_ol 0) = Fin.append m₀ m₀ ∧
      ∀ t ∈ Icc 0 T, Fin.append (m_ol t) (m_ol t) = Fin.append m₀ m₀ +
        ∫ s in (0 : ℝ)..t, closedLoopAugmentedDrift sde m_ol K s
          (Fin.append (m_ol s) (m_ol s)) (u_ol s, L s) := by
  rw [isNominalMeanTrajOn_iff] at hm
  have hac_prod : AbsolutelyContinuousOnInterval (fun t ↦ (m_ol t, m_ol t)) 0 T :=
    hm.1.prodMk hm.1
  have hac : AbsolutelyContinuousOnInterval (fun t ↦ Fin.append (m_ol t) (m_ol t)) 0 T :=
    hac_prod.comp_of_contDiffAt (φ := appendProdCLM n)
      fun _ _ ↦ (appendProdCLM n).contDiff.contDiffAt
  refine ⟨hac, by rw [hm.2.1], fun t ht ↦ ?_⟩
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hprod_int : IntervalIntegrable
      (fun s ↦ (sde.drift s (m_ol s) (u_ol s), sde.drift s (m_ol s) (u_ol s))) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
    exact (hint.mono_set hsub).prodMk (hint.mono_set hsub)
  have hcomm := (appendProdCLM n).intervalIntegral_comp_comm hprod_int
  have hcongr : (∫ s in (0 : ℝ)..t,
        closedLoopAugmentedDrift sde m_ol K s (Fin.append (m_ol s) (m_ol s)) (u_ol s, L s)) =
      ∫ s in (0 : ℝ)..t, appendProdCLM n
        (sde.drift s (m_ol s) (u_ol s), sde.drift s (m_ol s) (u_ol s)) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [closedLoopAugmentedDrift_at_nominal]; rfl
  rw [hcongr, hcomm]
  have hint_pair : (∫ s in (0 : ℝ)..t,
        (sde.drift s (m_ol s) (u_ol s), sde.drift s (m_ol s) (u_ol s))) =
      (∫ s in (0 : ℝ)..t, sde.drift s (m_ol s) (u_ol s),
        ∫ s in (0 : ℝ)..t, sde.drift s (m_ol s) (u_ol s)) := by
    have hfst := (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)).intervalIntegral_comp_comm
      hprod_int
    have hsnd := (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)).intervalIntegral_comp_comm
      hprod_int
    exact Prod.ext hfst.symm hsnd.symm
  rw [hint_pair, appendProdCLM_apply, ← fin_append_add, ← hm.2.2 t ht]

/-- **Uniqueness of synchronized mean:** under Carathéodory Lipschitz bounds on `sde.drift` in
$(x, u)$ (with $1 + \|u^{\mathrm{ol}}(t)\| + \|L(t)\| \in L^1([0, T])$) and on `sde.obsDrift`
in $x$ (with $K \in L^1([0, T])$), any Carathéodory solution $(m_x, m_{\hat{x}})$ of
`IsClosedLoopMeanSolOn` coincides on $[0, T]$ with $(m^{\mathrm{ol}}, m^{\mathrm{ol}})$. -/
theorem IsClosedLoopMeanSolOn.eqOn_nominal_of_lipschitz
    {sde : PartiallyObservedSDE n m p k} {m₀ : Fin n → ℝ}
    {m_ol : ℝ → Fin n → ℝ} {u_ol : ℝ → Fin m → ℝ}
    {L : ℝ → Matrix (Fin m) (Fin n) ℝ} {K : ℝ → Matrix (Fin n) (Fin p) ℝ}
    {T : ℝ} (hT : 0 ≤ T) {m_x m_xhat : ℝ → Fin n → ℝ}
    (hm_ol : IsNominalMeanTrajOn sde m₀ u_ol T m_ol)
    (hsol : IsClosedLoopMeanSolOn sde m₀ m_ol u_ol L K T m_x m_xhat)
    (hu : MemOpenLoopL2 T u_ol) (hL : MemGainL2 T L)
    (hK : IntegrableOn K (Icc 0 T) volume)
    (C_f C_g : ℝ) (hCf : 0 ≤ C_f) (hCg : 0 ≤ C_g)
    (hlip_f : ∀ t ∈ Icc 0 T, ∀ x₁ x₂ u₁ u₂,
      ‖sde.drift t x₁ u₁ - sde.drift t x₂ u₂‖ ≤
        C_f * (1 + ‖u₁‖ + ‖u₂‖) * ‖x₁ - x₂‖ + C_f * ‖u₁ - u₂‖)
    (hlip_g : ∀ t ∈ Icc 0 T, ∀ x₁ x₂,
      ‖sde.obsDrift t x₁ - sde.obsDrift t x₂‖ ≤ C_g * ‖x₁ - x₂‖)
    (hint_ol : IntegrableOn (fun s ↦ sde.drift s (m_ol s) (u_ol s)) (Icc 0 T) volume)
    (hint_x : IntegrableOn
      (fun s ↦ sde.drift s (m_x s) (u_ol s + L s *ᵥ (m_xhat s - m_ol s))) (Icc 0 T) volume)
    (hint_xhat : IntegrableOn (fun s ↦
      sde.drift s (m_xhat s) (u_ol s + L s *ᵥ (m_xhat s - m_ol s)) +
        K s *ᵥ (sde.obsDrift s (m_x s) - sde.obsDrift s (m_xhat s))) (Icc 0 T) volume) :
    EqOn m_x m_ol (Icc 0 T) ∧ EqOn m_xhat m_ol (Icc 0 T) := by
  have hm_ol_cont : ContinuousOn m_ol (Icc 0 T) := hm_ol.continuousOn hT
  have hm_x_cont : ContinuousOn m_x (Icc 0 T) := by
    simpa only [uIcc_of_le hT] using hsol.1.continuousOn
  have hm_xhat_cont : ContinuousOn m_xhat (Icc 0 T) := by
    simpa only [uIcc_of_le hT] using hsol.2.1.continuousOn
  have hu_norm_int : IntegrableOn (fun s ↦ ‖u_ol s‖) (Icc 0 T) volume := by
    change Integrable (fun s ↦ ‖u_ol s‖) (volume.restrict (Icc 0 T))
    rw [← horizonMeasure_def]
    exact (memLp_two_norm_of_memOpenLoopL2 hu).integrable one_le_two
  have hL_norm_int : IntegrableOn (fun s ↦ ‖L s‖) (Icc 0 T) volume :=
    (integrableOn_elementwise_of_memGainL2 hL).norm
  have hK_norm_int : IntegrableOn (fun s ↦ ‖K s‖) (Icc 0 T) volume := hK.norm
  obtain ⟨Mx, hMx⟩ := isCompact_Icc.exists_bound_of_continuousOn (hm_xhat_cont.sub hm_ol_cont)
  let M : ℝ := max Mx 0
  have hM : 0 ≤ M := le_max_right _ _
  have hM_le : ∀ s ∈ Icc 0 T, ‖m_xhat s - m_ol s‖ ≤ M :=
    fun s hs ↦ (hMx s hs).trans (le_max_left _ 0)
  let κ : ℝ → ℝ := fun s ↦
    2 * C_f + 2 * C_f * ‖u_ol s‖ + (2 * C_f * (n : ℝ) * (M + 1)) * ‖L s‖ +
      (p : ℝ) * C_g * ‖K s‖
  have hκ_int : IntegrableOn κ (Icc 0 T) volume :=
    ((((integrableOn_const (C := 2 * C_f) (hs := measure_Icc_lt_top.ne)).add
      (hu_norm_int.const_mul (2 * C_f))).add
      (hL_norm_int.const_mul (2 * C_f * (n : ℝ) * (M + 1)))).add
      (hK_norm_int.const_mul ((p : ℝ) * C_g)))
  have hκ_nonneg : ∀ s, 0 ≤ κ s := fun s ↦ by dsimp only [κ]; positivity
  let φ : ℝ → ℝ := fun t ↦ ‖m_x t - m_ol t‖ + ‖m_xhat t - m_ol t‖
  have hφ_cont : ContinuousOn φ (Icc 0 T) :=
    (continuous_norm.comp_continuousOn (hm_x_cont.sub hm_ol_cont)).add
      (continuous_norm.comp_continuousOn (hm_xhat_cont.sub hm_ol_cont))
  have hφ_bound : ∀ t ∈ Icc 0 T, φ t ≤ 0 + ∫ s in (0 : ℝ)..t, κ s * φ s := by
    intro t ht
    rw [zero_add]
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hi_ol := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hint_ol.mono_set hsub)
    have hi_x := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hint_x.mono_set hsub)
    have hi_xh := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hint_xhat.mono_set hsub)
    have h1_eq : m_x t - m_ol t = ∫ s in (0 : ℝ)..t,
        (sde.drift s (m_x s) (u_ol s + L s *ᵥ (m_xhat s - m_ol s)) -
          sde.drift s (m_ol s) (u_ol s)) := by
      rw [hsol.2.2.2.2.1 t ht, hm_ol.2.2 t ht, add_sub_add_left_eq_sub,
        intervalIntegral.integral_sub hi_x hi_ol]
    have h2_eq : m_xhat t - m_ol t = ∫ s in (0 : ℝ)..t,
        ((sde.drift s (m_xhat s) (u_ol s + L s *ᵥ (m_xhat s - m_ol s)) +
            K s *ᵥ (sde.obsDrift s (m_x s) - sde.obsDrift s (m_xhat s))) -
          sde.drift s (m_ol s) (u_ol s)) := by
      rw [hsol.2.2.2.2.2 t ht, hm_ol.2.2 t ht, add_sub_add_left_eq_sub,
        intervalIntegral.integral_sub hi_xh hi_ol]
    have hκφ_int : IntervalIntegrable (fun s ↦ κ s * φ s) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (integrableOn_mul_continuousOn_real' (hκ_int.mono_set hsub) (hφ_cont.mono hsub))
    have hnorm_sum_int : IntervalIntegrable (fun s ↦
        ‖sde.drift s (m_x s) (u_ol s + L s *ᵥ (m_xhat s - m_ol s)) -
            sde.drift s (m_ol s) (u_ol s)‖ +
          ‖(sde.drift s (m_xhat s) (u_ol s + L s *ᵥ (m_xhat s - m_ol s)) +
              K s *ᵥ (sde.obsDrift s (m_x s) - sde.obsDrift s (m_xhat s))) -
            sde.drift s (m_ol s) (u_ol s)‖) volume 0 t :=
      (hi_x.sub hi_ol).norm.add (hi_xh.sub hi_ol).norm
    have hpt : ∀ s ∈ Icc 0 t,
        ‖sde.drift s (m_x s) (u_ol s + L s *ᵥ (m_xhat s - m_ol s)) -
            sde.drift s (m_ol s) (u_ol s)‖ +
          ‖(sde.drift s (m_xhat s) (u_ol s + L s *ᵥ (m_xhat s - m_ol s)) +
              K s *ᵥ (sde.obsDrift s (m_x s) - sde.obsDrift s (m_xhat s))) -
            sde.drift s (m_ol s) (u_ol s)‖ ≤ κ s * φ s := by
      intro s hs
      have hsT : s ∈ Icc 0 T := hsub hs
      have hLu_norm : ‖L s *ᵥ (m_xhat s - m_ol s)‖ ≤ (n : ℝ) * ‖L s‖ * ‖m_xhat s - m_ol s‖ := by
        simpa only [Fintype.card_fin] using norm_mulVec_le_card (L s) (m_xhat s - m_ol s)
      have hLu_M : ‖u_ol s + L s *ᵥ (m_xhat s - m_ol s)‖ ≤
          ‖u_ol s‖ + (n : ℝ) * M * ‖L s‖ := by
        have h1 := norm_add_le (u_ol s) (L s *ᵥ (m_xhat s - m_ol s))
        have h2 : (n : ℝ) * ‖L s‖ * ‖m_xhat s - m_ol s‖ ≤ (n : ℝ) * M * ‖L s‖ := by
          have hnn : 0 ≤ (n : ℝ) * ‖L s‖ := by positivity
          nlinarith [hM_le s hsT]
        linarith
      have hf1 : ‖sde.drift s (m_x s) (u_ol s + L s *ᵥ (m_xhat s - m_ol s)) -
            sde.drift s (m_ol s) (u_ol s)‖ ≤
          C_f * (1 + 2 * ‖u_ol s‖ + (n : ℝ) * M * ‖L s‖) * ‖m_x s - m_ol s‖ +
            C_f * (n : ℝ) * ‖L s‖ * ‖m_xhat s - m_ol s‖ := by
        have hbase := hlip_f s hsT (m_x s) (m_ol s) (u_ol s + L s *ᵥ (m_xhat s - m_ol s)) (u_ol s)
        rw [add_sub_cancel_left] at hbase
        have hfac : C_f * (1 + ‖u_ol s + L s *ᵥ (m_xhat s - m_ol s)‖ + ‖u_ol s‖) *
              ‖m_x s - m_ol s‖ ≤
            C_f * (1 + 2 * ‖u_ol s‖ + (n : ℝ) * M * ‖L s‖) * ‖m_x s - m_ol s‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith [hLu_M]) hCf) (norm_nonneg _)
        have h2' : C_f * ‖L s *ᵥ (m_xhat s - m_ol s)‖ ≤
            C_f * (n : ℝ) * ‖L s‖ * ‖m_xhat s - m_ol s‖ := by nlinarith
        linarith
      have hf2 : ‖sde.drift s (m_xhat s) (u_ol s + L s *ᵥ (m_xhat s - m_ol s)) -
            sde.drift s (m_ol s) (u_ol s)‖ ≤
          C_f * (1 + 2 * ‖u_ol s‖ + (n : ℝ) * (M + 1) * ‖L s‖) * ‖m_xhat s - m_ol s‖ := by
        have hbase := hlip_f s hsT (m_xhat s) (m_ol s)
          (u_ol s + L s *ᵥ (m_xhat s - m_ol s)) (u_ol s)
        rw [add_sub_cancel_left] at hbase
        have hfac : C_f * (1 + ‖u_ol s + L s *ᵥ (m_xhat s - m_ol s)‖ + ‖u_ol s‖) *
              ‖m_xhat s - m_ol s‖ ≤
            C_f * (1 + 2 * ‖u_ol s‖ + (n : ℝ) * M * ‖L s‖) * ‖m_xhat s - m_ol s‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith [hLu_M]) hCf) (norm_nonneg _)
        have h2' : C_f * ‖L s *ᵥ (m_xhat s - m_ol s)‖ ≤
            C_f * (n : ℝ) * ‖L s‖ * ‖m_xhat s - m_ol s‖ := by nlinarith
        linarith
      have hobs : ‖K s *ᵥ (sde.obsDrift s (m_x s) - sde.obsDrift s (m_xhat s))‖ ≤
          (p : ℝ) * C_g * ‖K s‖ * (‖m_x s - m_ol s‖ + ‖m_xhat s - m_ol s‖) := by
        have hmv : ‖K s *ᵥ (sde.obsDrift s (m_x s) - sde.obsDrift s (m_xhat s))‖ ≤
            (p : ℝ) * ‖K s‖ * ‖sde.obsDrift s (m_x s) - sde.obsDrift s (m_xhat s)‖ := by
          simpa only [Fintype.card_fin] using
            norm_mulVec_le_card (K s) (sde.obsDrift s (m_x s) - sde.obsDrift s (m_xhat s))
        have hg_tri : ‖m_x s - m_xhat s‖ ≤ ‖m_x s - m_ol s‖ + ‖m_xhat s - m_ol s‖ := by
          calc ‖m_x s - m_xhat s‖ = ‖(m_x s - m_ol s) - (m_xhat s - m_ol s)‖ := by abel_nf
            _ ≤ ‖m_x s - m_ol s‖ + ‖m_xhat s - m_ol s‖ := norm_sub_le _ _
        calc ‖K s *ᵥ (sde.obsDrift s (m_x s) - sde.obsDrift s (m_xhat s))‖
            ≤ (p : ℝ) * ‖K s‖ * (C_g * ‖m_x s - m_xhat s‖) :=
              hmv.trans (mul_le_mul_of_nonneg_left (hlip_g s hsT _ _) (by positivity))
          _ ≤ (p : ℝ) * ‖K s‖ * (C_g * (‖m_x s - m_ol s‖ + ‖m_xhat s - m_ol s‖)) := by
              gcongr
          _ = (p : ℝ) * C_g * ‖K s‖ * (‖m_x s - m_ol s‖ + ‖m_xhat s - m_ol s‖) := by ring
      have htri2 : ‖(sde.drift s (m_xhat s) (u_ol s + L s *ᵥ (m_xhat s - m_ol s)) +
            K s *ᵥ (sde.obsDrift s (m_x s) - sde.obsDrift s (m_xhat s))) -
          sde.drift s (m_ol s) (u_ol s)‖ ≤
          ‖sde.drift s (m_xhat s) (u_ol s + L s *ᵥ (m_xhat s - m_ol s)) -
            sde.drift s (m_ol s) (u_ol s)‖ +
          ‖K s *ᵥ (sde.obsDrift s (m_x s) - sde.obsDrift s (m_xhat s))‖ := by
        rw [add_sub_right_comm]
        exact norm_add_le _ _
      have hcoef₁ : C_f * (1 + 2 * ‖u_ol s‖ + (n : ℝ) * M * ‖L s‖) ≤
          2 * C_f + 2 * C_f * ‖u_ol s‖ + 2 * C_f * (n : ℝ) * (M + 1) * ‖L s‖ := by
        have hM1 : (n : ℝ) * M * ‖L s‖ ≤ 2 * (n : ℝ) * (M + 1) * ‖L s‖ := by
          have : 0 ≤ (n : ℝ) * ‖L s‖ := by positivity
          nlinarith
        nlinarith [norm_nonneg (u_ol s)]
      have hcoef₂ : C_f * (n : ℝ) * ‖L s‖ +
            C_f * (1 + 2 * ‖u_ol s‖ + (n : ℝ) * (M + 1) * ‖L s‖) ≤
          2 * C_f + 2 * C_f * ‖u_ol s‖ + 2 * C_f * (n : ℝ) * (M + 1) * ‖L s‖ := by
        have h1 : 0 ≤ C_f * (n : ℝ) * ‖L s‖ := by positivity
        nlinarith [norm_nonneg (u_ol s)]
      have hx_nn : 0 ≤ ‖m_x s - m_ol s‖ := norm_nonneg _
      have hxh_nn : 0 ≤ ‖m_xhat s - m_ol s‖ := norm_nonneg _
      dsimp only [κ, φ]
      nlinarith
    have hnorm1 : ‖m_x t - m_ol t‖ ≤ ∫ s in (0 : ℝ)..t,
        ‖sde.drift s (m_x s) (u_ol s + L s *ᵥ (m_xhat s - m_ol s)) -
          sde.drift s (m_ol s) (u_ol s)‖ := by
      rw [h1_eq]; exact intervalIntegral.norm_integral_le_integral_norm ht.1
    have hnorm2 : ‖m_xhat t - m_ol t‖ ≤ ∫ s in (0 : ℝ)..t,
        ‖(sde.drift s (m_xhat s) (u_ol s + L s *ᵥ (m_xhat s - m_ol s)) +
            K s *ᵥ (sde.obsDrift s (m_x s) - sde.obsDrift s (m_xhat s))) -
          sde.drift s (m_ol s) (u_ol s)‖ := by
      rw [h2_eq]; exact intervalIntegral.norm_integral_le_integral_norm ht.1
    calc φ t
        ≤ (∫ s in (0 : ℝ)..t,
              ‖sde.drift s (m_x s) (u_ol s + L s *ᵥ (m_xhat s - m_ol s)) -
                sde.drift s (m_ol s) (u_ol s)‖) +
            ∫ s in (0 : ℝ)..t,
              ‖(sde.drift s (m_xhat s) (u_ol s + L s *ᵥ (m_xhat s - m_ol s)) +
                  K s *ᵥ (sde.obsDrift s (m_x s) - sde.obsDrift s (m_xhat s))) -
                sde.drift s (m_ol s) (u_ol s)‖ := add_le_add hnorm1 hnorm2
      _ = ∫ s in (0 : ℝ)..t,
            (‖sde.drift s (m_x s) (u_ol s + L s *ᵥ (m_xhat s - m_ol s)) -
                sde.drift s (m_ol s) (u_ol s)‖ +
              ‖(sde.drift s (m_xhat s) (u_ol s + L s *ᵥ (m_xhat s - m_ol s)) +
                  K s *ᵥ (sde.obsDrift s (m_x s) - sde.obsDrift s (m_xhat s))) -
                sde.drift s (m_ol s) (u_ol s)‖) :=
          (intervalIntegral.integral_add (hi_x.sub hi_ol).norm (hi_xh.sub hi_ol).norm).symm
      _ ≤ ∫ s in (0 : ℝ)..t, κ s * φ s :=
          intervalIntegral.integral_mono_on ht.1 hnorm_sum_int hκφ_int hpt
  have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hφ_cont hκ_int
    (Eventually.of_forall hκ_nonneg) hφ_bound
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hle : φ t ≤ 0 := by simpa only [zero_mul] using hgron t ht
    have h0 : ‖m_x t - m_ol t‖ ≤ 0 := le_trans (le_add_of_nonneg_right (norm_nonneg _)) hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
  · have hle : φ t ≤ 0 := by simpa only [zero_mul] using hgron t ht
    have h0 : ‖m_xhat t - m_ol t‖ ≤ 0 := le_trans (le_add_of_nonneg_left (norm_nonneg _)) hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

end ClosedLoopAndMeanSync

/-! ### 2. Exact $2n \times 2n$ Fréchet Jacobian, Block Covariance Formula, and Kalman Link -/

section AugmentedJacobianAndCovFormula

variable {n m p k : ℕ}

/-- Exact $2n \times 2n$ block Jacobian matrix around the synchronized nominal trajectory
$(m^{\mathrm{ol}}, u^{\mathrm{ol}})$:
$$\begin{pmatrix} A & B L \\ K C & A + B L - K C \end{pmatrix}.$$ -/
def augmentedJacobianBlock (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (L : Matrix (Fin m) (Fin n) ℝ)
    (K : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin (n + n)) (Fin (n + n)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks A (B * L) (K * C) (A + B * L - K * C))

theorem augmentedJacobianBlock_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (L : Matrix (Fin m) (Fin n) ℝ)
    (K : Matrix (Fin n) (Fin p) ℝ) :
    augmentedJacobianBlock A B C L K =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks A (B * L) (K * C) (A + B * L - K * C)) := rfl

/-- Exact $2n \times 2n$ block noise covariance matrix
$$\begin{pmatrix} G G^\top & 0 \\ 0 & K H H^\top K^\top \end{pmatrix}.$$ -/
def augmentedNoiseCovBlock (G : Matrix (Fin n) (Fin k) ℝ) (K : Matrix (Fin n) (Fin p) ℝ)
    (H : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin (n + n)) (Fin (n + n)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (G * Gᵀ) 0 0 (K * (H * Hᵀ) * Kᵀ))

theorem augmentedNoiseCovBlock_def (G : Matrix (Fin n) (Fin k) ℝ) (K : Matrix (Fin n) (Fin p) ℝ)
    (H : Matrix (Fin p) (Fin p) ℝ) :
    augmentedNoiseCovBlock G K H =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (G * Gᵀ) 0 0 (K * (H * Hᵀ) * Kᵀ)) := rfl

/-- Exact Fréchet derivative of `closedLoopAugmentedDrift` at `Fin.append (m_ol t) (m_ol t)`
matching `augmentedJacobianBlock (A t) (B t) (C t) (L t) (K t)` whenever $(x, u) \mapsto f(t, x, u)$
is Fréchet differentiable at $(m^{\mathrm{ol}}(t), u^{\mathrm{ol}}(t))$ and $x \mapsto g(t, x)$
is Fréchet differentiable at $m^{\mathrm{ol}}(t)$. -/
private theorem hasFDerivAt_closedLoopAugmentedDrift
    (sde : PartiallyObservedSDE n m p k) (m_ol : ℝ → Fin n → ℝ) (u_ol : ℝ → Fin m → ℝ)
    (L : ℝ → Matrix (Fin m) (Fin n) ℝ) (K : ℝ → Matrix (Fin n) (Fin p) ℝ) (t : ℝ)
    (hf_diff : DifferentiableAt ℝ
      (fun q : (Fin n → ℝ) × (Fin m → ℝ) ↦ sde.drift t q.1 q.2) (m_ol t, u_ol t))
    (hg_diff : DifferentiableAt ℝ (fun x ↦ sde.obsDrift t x) (m_ol t)) :
    HasFDerivAt
      (fun z ↦ closedLoopAugmentedDrift sde m_ol K t z (u_ol t, L t))
      (clmMulVec (augmentedJacobianBlock
        (linStateMat sde m_ol u_ol t) (linControlMat sde m_ol u_ol t)
        (linObsMat sde m_ol t) (L t) (K t)))
      (Fin.append (m_ol t) (m_ol t)) := by
  let Fx := fderiv ℝ (fun x ↦ sde.drift t x (u_ol t)) (m_ol t)
  let Fu := fderiv ℝ (fun u ↦ sde.drift t (m_ol t) u) (u_ol t)
  let Gx := fderiv ℝ (fun x ↦ sde.obsDrift t x) (m_ol t)
  have hf_at : HasFDerivAt (fun q : (Fin n → ℝ) × (Fin m → ℝ) ↦ sde.drift t q.1 q.2)
      (fderiv ℝ (fun q : (Fin n → ℝ) × (Fin m → ℝ) ↦ sde.drift t q.1 q.2) (m_ol t, u_ol t))
      (m_ol t, u_ol t) := hf_diff.hasFDerivAt
  let inL : (Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) × (Fin m → ℝ)) :=
    ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin m → ℝ)
  let inR : (Fin m → ℝ) →L[ℝ] ((Fin n → ℝ) × (Fin m → ℝ)) :=
    ContinuousLinearMap.inr ℝ (Fin n → ℝ) (Fin m → ℝ)
  have hFx_part : HasFDerivAt (fun x ↦ sde.drift t x (u_ol t))
      ((fderiv ℝ (fun q : (Fin n → ℝ) × (Fin m → ℝ) ↦ sde.drift t q.1 q.2)
        (m_ol t, u_ol t)).comp inL) (m_ol t) := by
    have hp : HasFDerivAt (fun x : Fin n → ℝ ↦ (x, u_ol t)) inL (m_ol t) := by
      have hp0 := (hasFDerivAt_id (𝕜 := ℝ) (m_ol t)).prodMk
        (hasFDerivAt_const (𝕜 := ℝ) (u_ol t) (m_ol t))
      exact hp0.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [inL])
    exact hf_at.comp (m_ol t) hp
  have hFu_part : HasFDerivAt (fun u ↦ sde.drift t (m_ol t) u)
      ((fderiv ℝ (fun q : (Fin n → ℝ) × (Fin m → ℝ) ↦ sde.drift t q.1 q.2)
        (m_ol t, u_ol t)).comp inR) (u_ol t) := by
    have hp : HasFDerivAt (fun u : Fin m → ℝ ↦ (m_ol t, u)) inR (u_ol t) := by
      have hp0 := (hasFDerivAt_const (𝕜 := ℝ) (m_ol t) (u_ol t)).prodMk
        (hasFDerivAt_id (𝕜 := ℝ) (u_ol t))
      exact hp0.congr_fderiv (ContinuousLinearMap.ext fun w ↦ by simp [inR])
    exact hf_at.comp (u_ol t) hp
  have hF_split : ∀ v w,
      (fderiv ℝ (fun q : (Fin n → ℝ) × (Fin m → ℝ) ↦ sde.drift t q.1 q.2)
        (m_ol t, u_ol t)) (v, w) = Fx v + Fu w := by
    intro v w
    have hsplit : (v, w) = inL v + inR w := by ext <;> simp [inL, inR]
    rw [hsplit, map_add, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
      ← hFx_part.fderiv, ← hFu_part.fderiv]
  have hFx_eq : HasFDerivAt (fun x ↦ sde.drift t x (u_ol t)) Fx (m_ol t) :=
    hFx_part.congr_fderiv hFx_part.fderiv.symm
  have hFu_eq : HasFDerivAt (fun u ↦ sde.drift t (m_ol t) u) Fu (u_ol t) :=
    hFu_part.congr_fderiv hFu_part.fderiv.symm
  have hGx_eq : HasFDerivAt (fun x ↦ sde.obsDrift t x) Gx (m_ol t) := hg_diff.hasFDerivAt
  let pX : (Fin (n + n) → ℝ) →L[ℝ] (Fin n → ℝ) := projLeftCLM n
  let pXh : (Fin (n + n) → ℝ) →L[ℝ] (Fin n → ℝ) := projRightCLM n
  let z₀ : Fin (n + n) → ℝ := Fin.append (m_ol t) (m_ol t)
  have hpX : HasFDerivAt pX pX z₀ := pX.hasFDerivAt
  have hpXh : HasFDerivAt pXh pXh z₀ := pXh.hasFDerivAt
  have hu_at : HasFDerivAt (fun z ↦ u_ol t + L t *ᵥ (pXh z - m_ol t))
      ((clmMulVec (L t)).comp pXh) z₀ := by
    have hdiff : HasFDerivAt (fun z ↦ pXh z - m_ol t) pXh z₀ :=
      (hpXh.sub (hasFDerivAt_const (𝕜 := ℝ) (m_ol t) z₀)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp)
    have hmul : HasFDerivAt (fun z ↦ L t *ᵥ (pXh z - m_ol t)) ((clmMulVec (L t)).comp pXh) z₀ :=
      (clmMulVec (L t)).hasFDerivAt.comp z₀ hdiff
    exact ((hasFDerivAt_const (𝕜 := ℝ) (u_ol t) z₀).add hmul).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp)
  have hz₀_left : pX z₀ = m_ol t := by ext i; simp [pX, z₀, Fin.append_left]
  have hz₀_right : pXh z₀ = m_ol t := by
    ext i; exact Fin.append_right (m_ol t) (m_ol t) i
  have hz₀_u : u_ol t + L t *ᵥ (pXh z₀ - m_ol t) = u_ol t := by simp [hz₀_right]
  have hf_comp₁ : HasFDerivAt
      (fun z ↦ sde.drift t (pX z) (u_ol t + L t *ᵥ (pXh z - m_ol t)))
      ((Fx.comp pX) + (Fu.comp ((clmMulVec (L t)).comp pXh))) z₀ := by
    have hpair : HasFDerivAt (fun z ↦ (pX z, u_ol t + L t *ᵥ (pXh z - m_ol t)))
        (pX.prod ((clmMulVec (L t)).comp pXh)) z₀ := hpX.prodMk hu_at
    have hf_at_z : HasFDerivAt (fun q : (Fin n → ℝ) × (Fin m → ℝ) ↦ sde.drift t q.1 q.2)
        (fderiv ℝ (fun q : (Fin n → ℝ) × (Fin m → ℝ) ↦ sde.drift t q.1 q.2) (m_ol t, u_ol t))
        (pX z₀, u_ol t + L t *ᵥ (pXh z₀ - m_ol t)) := by
      have hpt_eq : (pX z₀, u_ol t + L t *ᵥ (pXh z₀ - m_ol t)) = (m_ol t, u_ol t) :=
        Prod.ext hz₀_left hz₀_u
      rwa [hpt_eq]
    refine (hf_at_z.comp z₀ hpair).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [ContinuousLinearMap.comp_apply, hF_split]
  have hf_comp₂ : HasFDerivAt
      (fun z ↦ sde.drift t (pXh z) (u_ol t + L t *ᵥ (pXh z - m_ol t)))
      ((Fx.comp pXh) + (Fu.comp ((clmMulVec (L t)).comp pXh))) z₀ := by
    have hpair : HasFDerivAt (fun z ↦ (pXh z, u_ol t + L t *ᵥ (pXh z - m_ol t)))
        (pXh.prod ((clmMulVec (L t)).comp pXh)) z₀ := hpXh.prodMk hu_at
    have hf_at_z : HasFDerivAt (fun q : (Fin n → ℝ) × (Fin m → ℝ) ↦ sde.drift t q.1 q.2)
        (fderiv ℝ (fun q : (Fin n → ℝ) × (Fin m → ℝ) ↦ sde.drift t q.1 q.2) (m_ol t, u_ol t))
        (pXh z₀, u_ol t + L t *ᵥ (pXh z₀ - m_ol t)) := by
      have hpt_eq : (pXh z₀, u_ol t + L t *ᵥ (pXh z₀ - m_ol t)) = (m_ol t, u_ol t) :=
        Prod.ext hz₀_right hz₀_u
      rwa [hpt_eq]
    refine (hf_at_z.comp z₀ hpair).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [ContinuousLinearMap.comp_apply, hF_split]
  have hg_comp₁ : HasFDerivAt (fun z ↦ sde.obsDrift t (pX z)) (Gx.comp pX) z₀ :=
    (hz₀_left ▸ hGx_eq).comp z₀ hpX
  have hg_comp₂ : HasFDerivAt (fun z ↦ sde.obsDrift t (pXh z)) (Gx.comp pXh) z₀ :=
    (hz₀_right ▸ hGx_eq).comp z₀ hpXh
  have hobs_diff : HasFDerivAt
      (fun z ↦ K t *ᵥ (sde.obsDrift t (pX z) - sde.obsDrift t (pXh z)))
      ((clmMulVec (K t)).comp ((Gx.comp pX) - (Gx.comp pXh))) z₀ :=
    (clmMulVec (K t)).hasFDerivAt.comp z₀ (hg_comp₁.sub hg_comp₂)
  have htop := hf_comp₁
  have hbot := hf_comp₂.add hobs_diff
  have hpair_fderiv := (appendProdCLM n).hasFDerivAt.comp z₀ (htop.prodMk hbot)
  refine hpair_fderiv.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  change Fin.append (Fx (pX v) + Fu (L t *ᵥ pXh v))
      (Fx (pXh v) + Fu (L t *ᵥ pXh v) + K t *ᵥ (Gx (pX v) - Gx (pXh v))) =
    (clmMulVec (augmentedJacobianBlock
      (linStateMat sde m_ol u_ol t) (linControlMat sde m_ol u_ol t)
      (linObsMat sde m_ol t) (L t) (K t))) v
  simp only [clmMulVec_apply, augmentedJacobianBlock_def, reindex_fromBlocks_mulVec]
  have hFxv (w : Fin n → ℝ) : Fx w = linStateMat sde m_ol u_ol t *ᵥ w :=
    (linStateMat_mulVec_of_hasFDerivAt sde m_ol u_ol t hFx_eq w).symm
  have hFuv (w : Fin m → ℝ) : Fu w = linControlMat sde m_ol u_ol t *ᵥ w :=
    (linControlMat_mulVec_of_hasFDerivAt sde m_ol u_ol t hFu_eq w).symm
  have hGxv (w : Fin n → ℝ) : Gx w = linObsMat sde m_ol t *ᵥ w :=
    (linObsMat_mulVec_of_hasFDerivAt sde m_ol t hGx_eq w).symm
  rw [hFxv, hFxv, hFuv, hGxv, hGxv]
  dsimp only [pX, pXh]
  congr 1
  · simp [mulVec_mulVec]
  · simp only [add_mulVec, sub_mulVec, mulVec_sub, mulVec_mulVec]; abel

/-- **Exact $2n \times 2n$ partial Fréchet Jacobian of `closedLoopAugmentedDrift`** at the
synchronized nominal trajectory `Fin.append (m_ol t) (m_ol t)`:
$$\frac{\partial \mathbf{f}}{\partial \mathbf{x}}\bigl(t, (m^{\mathrm{ol}}(t), m^{\mathrm{ol}}(t)),
  (u^{\mathrm{ol}}(t), L(t))\bigr) =
  \begin{pmatrix} A(t) & B(t) L(t) \\ K(t) C(t) & A(t) + B(t) L(t) - K(t) C(t) \end{pmatrix}.$$ -/
theorem statLinJacobian_closedLoopAugmentedDrift
    (sde : PartiallyObservedSDE n m p k) (m_ol : ℝ → Fin n → ℝ) (u_ol : ℝ → Fin m → ℝ)
    (L : ℝ → Matrix (Fin m) (Fin n) ℝ) (K : ℝ → Matrix (Fin n) (Fin p) ℝ) (t : ℝ)
    (hf_diff : DifferentiableAt ℝ
      (fun q : (Fin n → ℝ) × (Fin m → ℝ) ↦ sde.drift t q.1 q.2) (m_ol t, u_ol t))
    (hg_diff : DifferentiableAt ℝ (fun x ↦ sde.obsDrift t x) (m_ol t)) :
    statLinJacobian (closedLoopAugmentedDrift sde m_ol K)
        (fun s ↦ Fin.append (m_ol s) (m_ol s)) (fun s ↦ (u_ol s, L s)) t =
      augmentedJacobianBlock (linStateMat sde m_ol u_ol t) (linControlMat sde m_ol u_ol t)
        (linObsMat sde m_ol t) (L t) (K t) := by
  have hf := hasFDerivAt_closedLoopAugmentedDrift sde m_ol u_ol L K t hf_diff hg_diff
  ext i j
  have hcol := congrFun (statLinJacobian_mulVec_of_hasFDerivAt
    (closedLoopAugmentedDrift sde m_ol K) (fun s ↦ Fin.append (m_ol s) (m_ol s))
    (fun s ↦ (u_ol s, L s)) t hf (Pi.single j 1)) i
  simpa only [clmMulVec_apply, Matrix.mulVec_single_one, Matrix.col_apply] using hcol

/-- **Exact $2n \times 2n$ closed-loop diffusion covariance $\mathbf{G}\mathbf{G}^\top$** at the
synchronized nominal trajectory `Fin.append (m_ol t) (m_ol t)`:
$$\mathbf{G}\mathbf{G}^\top =
  \begin{pmatrix} G(t) G(t)^\top & 0 \\ 0 & K(t) H(t) H(t)^\top K(t)^\top \end{pmatrix}.$$ -/
theorem closedLoopAugmentedDiff_mul_transpose
    (sde : PartiallyObservedSDE n m p k) (m_ol : ℝ → Fin n → ℝ) (u_ol : ℝ → Fin m → ℝ)
    (L : ℝ → Matrix (Fin m) (Fin n) ℝ) (K : ℝ → Matrix (Fin n) (Fin p) ℝ) (t : ℝ) :
    closedLoopAugmentedDiff sde m_ol K t (Fin.append (m_ol t) (m_ol t)) (u_ol t, L t) *
        (closedLoopAugmentedDiff sde m_ol K t (Fin.append (m_ol t) (m_ol t)) (u_ol t, L t))ᵀ =
      augmentedNoiseCovBlock (linStateDiff sde m_ol u_ol t) (K t) (linObsDiff sde m_ol t) := by
  rw [closedLoopAugmentedDiff_at_nominal, reindex_transpose_eq, Matrix.fromBlocks_transpose,
    reindex_mul_reindex, Matrix.fromBlocks_multiply, augmentedNoiseCovBlock_def]
  congr 1
  simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.transpose_mul, Matrix.mul_assoc]

/-- Assembled $2n \times 2n$ block covariance matrix
$$\mathbf{P}(t) = \begin{pmatrix} \Sigma(t) + P(t) & \Sigma(t) \\ \Sigma(t) & \Sigma(t)
\end{pmatrix}.$$ -/
def assembledAugmentedCov (P Sgm : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (n + n)) (Fin (n + n)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (Sgm + P) Sgm Sgm Sgm)

theorem assembledAugmentedCov_def (P Sgm : Matrix (Fin n) (Fin n) ℝ) :
    assembledAugmentedCov P Sgm =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (Sgm + P) Sgm Sgm Sgm) := rfl

private lemma fromBlocks_lyapunovRHS_identity {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin p) (Fin n) ℝ}
    {L : Matrix (Fin m) (Fin n) ℝ} {G : Matrix (Fin n) (Fin k) ℝ}
    {H : Matrix (Fin p) (Fin p) ℝ} {P Sgm : Matrix (Fin n) (Fin n) ℝ}
    (hH : IsUnit H) (hP : P.IsSymm) :
    let K := kalmanGain P C H
    Matrix.fromBlocks A (B * L) (K * C) (A + B * L - K * C) *
        Matrix.fromBlocks (Sgm + P) Sgm Sgm Sgm +
      Matrix.fromBlocks (Sgm + P) Sgm Sgm Sgm *
        (Matrix.fromBlocks A (B * L) (K * C) (A + B * L - K * C))ᵀ +
      Matrix.fromBlocks (G * Gᵀ) 0 0 (K * (H * Hᵀ) * Kᵀ) =
    Matrix.fromBlocks
      (lyapunovRHS (A + B * L) (P * Cᵀ * (H * Hᵀ)⁻¹ * C * P) Sgm +
        riccatiFilterRHS A (Cᵀ * (H * Hᵀ)⁻¹ * C) (G * Gᵀ) P)
      (lyapunovRHS (A + B * L) (P * Cᵀ * (H * Hᵀ)⁻¹ * C * P) Sgm)
      (lyapunovRHS (A + B * L) (P * Cᵀ * (H * Hᵀ)⁻¹ * C * P) Sgm)
      (lyapunovRHS (A + B * L) (P * Cᵀ * (H * Hᵀ)⁻¹ * C * P) Sgm) := by
  intro K
  have hKCT : P * Cᵀ * Kᵀ = P * Cᵀ * (H * Hᵀ)⁻¹ * C * P := mul_transpose_kalmanGain hP C H
  have hKHKT : K * (H * Hᵀ) * Kᵀ = P * Cᵀ * (H * Hᵀ)⁻¹ * C * P :=
    kalmanGain_mul_obsCov_mul_transpose hP C hH
  rw [riccatiFilterRHS_def, lyapunovRHS_def, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_add, Matrix.fromBlocks_add]
  congr 1
  · simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_assoc]; abel
  · simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, add_zero]
    simp only [← Matrix.mul_assoc]
    rw [hKCT]
    simp only [Matrix.mul_assoc]; abel
  · simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.sub_mul]
    simp only [K, kalmanGain_def, Matrix.mul_assoc]; abel
  · simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
    simp only [← Matrix.mul_assoc] at hKHKT ⊢
    rw [hKHKT]
    simp only [Matrix.mul_assoc]; abel

/-- Algebraic block Lyapunov identity: at symmetric $P$ and invertible $H$,
`lyapunovRHS (augmentedJacobianBlock A B C L (kalmanGain P C H)) (augmentedNoiseCovBlock G K H)
(assembledAugmentedCov P Sgm)` equals `assembledAugmentedCov dP dSgm`, where `dP` is the
filtering Riccati RHS and `dSgm` is the estimator Lyapunov RHS. -/
theorem lyapunovRHS_augmentedJacobianBlock
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} {L : Matrix (Fin m) (Fin n) ℝ}
    {G : Matrix (Fin n) (Fin k) ℝ} {H : Matrix (Fin p) (Fin p) ℝ}
    {P Sgm : Matrix (Fin n) (Fin n) ℝ}
    (hH : IsUnit H) (hP : P.IsSymm) :
    lyapunovRHS (augmentedJacobianBlock A B C L (kalmanGain P C H))
        (augmentedNoiseCovBlock G (kalmanGain P C H) H)
        (assembledAugmentedCov P Sgm) =
      assembledAugmentedCov
        (riccatiFilterRHS A (Cᵀ * (H * Hᵀ)⁻¹ * C) (G * Gᵀ) P)
        (lyapunovRHS (A + B * L) (P * Cᵀ * (H * Hᵀ)⁻¹ * C * P) Sgm) := by
  rw [lyapunovRHS_def, augmentedJacobianBlock_def, augmentedNoiseCovBlock_def,
    assembledAugmentedCov_def, reindex_transpose_eq, reindex_mul_reindex, reindex_mul_reindex,
    ← reindex_add_eq, ← reindex_add_eq]
  congr 1
  exact fromBlocks_lyapunovRHS_identity hH hP

private lemma intervalIntegral_matrix_apply_aux {m n : Type*} [Fintype m] [Fintype n]
    {F : ℝ → Matrix m n ℝ} {a b : ℝ} (hF : IntervalIntegrable F volume a b) (i : m) (j : n) :
    (∫ s in a..b, F s) i j = ∫ s in a..b, F s i j :=
  ((clmMatrixApply i j).intervalIntegral_comp_comm hF).symm

private lemma integrableOn_reindex_fromBlocks {n : ℕ} {s : Set ℝ}
    {M₁₁ M₁₂ M₂₁ M₂₂ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (h₁₁ : IntegrableOn M₁₁ s volume) (h₁₂ : IntegrableOn M₁₂ s volume)
    (h₂₁ : IntegrableOn M₂₁ s volume) (h₂₂ : IntegrableOn M₂₂ s volume) :
    IntegrableOn
      (fun t ↦ Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (M₁₁ t) (M₁₂ t) (M₂₁ t) (M₂₂ t))) s volume := by
  have hcont : Continuous
      (fun q : (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) ×
          (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) ↦
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks q.1.1 q.1.2 q.2.1 q.2.2)) :=
    continuous_matrix fun k l ↦ by
      change Continuous fun q : (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) ×
          (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) ↦
        Matrix.fromBlocks q.1.1 q.1.2 q.2.1 q.2.2 (finSumFinEquiv.symm k) (finSumFinEquiv.symm l)
      cases finSumFinEquiv.symm k with
      | inl i =>
        cases finSumFinEquiv.symm l with
        | inl j => exact (clmMatrixApply i j).continuous.comp (continuous_fst.comp continuous_fst)
        | inr j => exact (clmMatrixApply i j).continuous.comp (continuous_snd.comp continuous_fst)
      | inr i =>
        cases finSumFinEquiv.symm l with
        | inl j => exact (clmMatrixApply i j).continuous.comp (continuous_fst.comp continuous_snd)
        | inr j => exact (clmMatrixApply i j).continuous.comp (continuous_snd.comp continuous_snd)
  have haesm := hcont.comp_aestronglyMeasurable
    ((h₁₁.aestronglyMeasurable.prodMk h₁₂.aestronglyMeasurable).prodMk
      (h₂₁.aestronglyMeasurable.prodMk h₂₂.aestronglyMeasurable))
  have hdom : IntegrableOn (fun t ↦ ‖M₁₁ t‖ + ‖M₁₂ t‖ + ‖M₂₁ t‖ + ‖M₂₂ t‖) s volume :=
    (((h₁₁.norm.add h₁₂.norm).add h₂₁.norm).add h₂₂.norm)
  refine hdom.mono' haesm (Eventually.of_forall fun t ↦ ?_)
  have hnn : 0 ≤ ‖M₁₁ t‖ + ‖M₁₂ t‖ + ‖M₂₁ t‖ + ‖M₂₂ t‖ := by positivity
  rw [Matrix.norm_le_iff hnn]
  intro k l
  change ‖Matrix.fromBlocks (M₁₁ t) (M₁₂ t) (M₂₁ t) (M₂₂ t)
      (finSumFinEquiv.symm k) (finSumFinEquiv.symm l)‖ ≤ _
  cases finSumFinEquiv.symm k with
  | inl i =>
    cases finSumFinEquiv.symm l with
    | inl j =>
      exact (Matrix.norm_apply_le_norm (M₁₁ t)).trans
        (by linarith [norm_nonneg (M₁₂ t), norm_nonneg (M₂₁ t), norm_nonneg (M₂₂ t)])
    | inr j =>
      exact (Matrix.norm_apply_le_norm (M₁₂ t)).trans
        (by linarith [norm_nonneg (M₁₁ t), norm_nonneg (M₂₁ t), norm_nonneg (M₂₂ t)])
  | inr i =>
    cases finSumFinEquiv.symm l with
    | inl j =>
      exact (Matrix.norm_apply_le_norm (M₂₁ t)).trans
        (by linarith [norm_nonneg (M₁₁ t), norm_nonneg (M₁₂ t), norm_nonneg (M₂₂ t)])
    | inr j =>
      exact (Matrix.norm_apply_le_norm (M₂₂ t)).trans
        (by linarith [norm_nonneg (M₁₁ t), norm_nonneg (M₁₂ t), norm_nonneg (M₂₁ t)])

private lemma intervalIntegral_assembledAugmentedCov_eq {n : ℕ}
    {F₁ F₂ : ℝ → Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (ht : 0 ≤ t)
    (hd₁ : IntegrableOn F₁ (Icc 0 t) volume) (hd₂ : IntegrableOn F₂ (Icc 0 t) volume) :
    (∫ s in (0 : ℝ)..t, assembledAugmentedCov (F₂ s) (F₁ s)) =
      assembledAugmentedCov (∫ s in (0 : ℝ)..t, F₂ s) (∫ s in (0 : ℝ)..t, F₁ s) := by
  have hi₁ : IntervalIntegrable F₁ volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hd₁
  have hi₂ : IntervalIntegrable F₂ volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hd₂
  have hi_bf : IntervalIntegrable (fun s ↦ assembledAugmentedCov (F₂ s) (F₁ s)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
      (integrableOn_reindex_fromBlocks (hd₁.add hd₂) hd₁ hd₁ hd₁)
  ext k l
  rw [intervalIntegral_matrix_apply_aux hi_bf k l]
  change (∫ s in (0 : ℝ)..t, Matrix.fromBlocks (F₁ s + F₂ s) (F₁ s) (F₁ s) (F₁ s)
      (finSumFinEquiv.symm k) (finSumFinEquiv.symm l)) =
    Matrix.fromBlocks ((∫ s in (0 : ℝ)..t, F₁ s) + ∫ s in (0 : ℝ)..t, F₂ s)
      (∫ s in (0 : ℝ)..t, F₁ s) (∫ s in (0 : ℝ)..t, F₁ s) (∫ s in (0 : ℝ)..t, F₁ s)
      (finSumFinEquiv.symm k) (finSumFinEquiv.symm l)
  cases finSumFinEquiv.symm k with
  | inl i =>
    cases finSumFinEquiv.symm l with
    | inl j =>
      change (∫ s in (0 : ℝ)..t, (F₁ s + F₂ s) i j) =
        (∫ s in (0 : ℝ)..t, F₁ s) i j + (∫ s in (0 : ℝ)..t, F₂ s) i j
      rw [← intervalIntegral_matrix_apply_aux (hi₁.add hi₂) i j,
        intervalIntegral.integral_add hi₁ hi₂, Matrix.add_apply]
    | inr j => exact (intervalIntegral_matrix_apply_aux hi₁ i j).symm
  | inr i =>
    cases finSumFinEquiv.symm l with
    | inl j => exact (intervalIntegral_matrix_apply_aux hi₁ i j).symm
    | inr j => exact (intervalIntegral_matrix_apply_aux hi₁ i j).symm

/-- Integrability of `riccatiFilterRHS (A s) (Ψ s) (Ω s) (P s)` on `[0, T]` when `P` is continuous
and `A, Ψ, Ω` are integrable. -/
theorem integrableOn_riccatiFilterRHS_of_cont {n : ℕ}
    {A Ψ Ω P : ℝ → Matrix (Fin n) (Fin n) ℝ} {T : ℝ}
    (hA : IntegrableOn A (Icc 0 T) volume) (hΨ : IntegrableOn Ψ (Icc 0 T) volume)
    (hΩ : IntegrableOn Ω (Icc 0 T) volume) (hP : ContinuousOn P (Icc 0 T)) :
    IntegrableOn (fun s ↦ riccatiFilterRHS (A s) (Ψ s) (Ω s) (P s)) (Icc 0 T) volume := by
  have hAT : IntegrableOn (fun s ↦ (A s)ᵀ) (Icc 0 T) volume :=
    (Integrable.norm hA).mono'
      (continuous_matrix_transpose_aux.comp_aestronglyMeasurable hA.aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ by rw [Matrix.norm_transpose])
  have hPΨP := integrableOn_matrix_mul_continuousOn_aux
    (integrableOn_continuousOn_mul_matrix_aux hP hΨ) hP
  exact (((integrableOn_matrix_mul_continuousOn_aux hA hP).add
    (integrableOn_continuousOn_mul_matrix_aux hP hAT)).sub hPΨP).add hΩ

/-- Integrability of `lyapunovRHS (A s) (Ω s) (X s)` on `[0, T]` when `X` is continuous and `A, Ω`
are integrable. -/
theorem integrableOn_lyapunovRHS_of_cont {n : ℕ}
    {A Ω X : ℝ → Matrix (Fin n) (Fin n) ℝ} {T : ℝ}
    (hA : IntegrableOn A (Icc 0 T) volume) (hΩ : IntegrableOn Ω (Icc 0 T) volume)
    (hX : ContinuousOn X (Icc 0 T)) :
    IntegrableOn (fun s ↦ lyapunovRHS (A s) (Ω s) (X s)) (Icc 0 T) volume := by
  have hAT : IntegrableOn (fun s ↦ (A s)ᵀ) (Icc 0 T) volume :=
    (Integrable.norm hA).mono'
      (continuous_matrix_transpose_aux.comp_aestronglyMeasurable hA.aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ by rw [Matrix.norm_transpose])
  exact ((integrableOn_matrix_mul_continuousOn_aux hA hX).add
    (integrableOn_continuousOn_mul_matrix_aux hX hAT)).add hΩ

/-- Continuity of `(H t * (H t)ᵀ)⁻¹` on `[0, T]` when `H` is continuous and invertible on
`[0, T]`. -/
theorem continuousOn_mul_transpose_inv {p : ℕ} {H : ℝ → Matrix (Fin p) (Fin p) ℝ} {T : ℝ}
    (hH : ContinuousOn H (Icc 0 T)) (hH_unit : ∀ t ∈ Icc 0 T, IsUnit (H t)) :
    ContinuousOn (fun t ↦ (H t * (H t)ᵀ)⁻¹) (Icc 0 T) := by
  have hHH_cont := continuousOn_matrix_mul_aux hH (continuousOn_matrix_transpose_aux hH)
  rw [continuousOn_iff_continuous_domRestrict] at hHH_cont ⊢
  refine continuous_iff_continuousAt.mpr fun x ↦ hHH_cont.continuousAt.matrix_inv ?_
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    ((posDef_mul_transpose_self_of_isUnit (hH_unit x.1 x.2)).isUnit))

/-- Continuity of `(R t)⁻¹` on `[0, T]` when `R` is continuous and invertible on `[0, T]`. -/
theorem continuousOn_R_inv {m : ℕ} {R : ℝ → Matrix (Fin m) (Fin m) ℝ} {T : ℝ}
    (hR : ContinuousOn R (Icc 0 T)) (hR_unit : ∀ t ∈ Icc 0 T, IsUnit (R t)) :
    ContinuousOn (fun t ↦ (R t)⁻¹) (Icc 0 T) := by
  rw [continuousOn_iff_continuous_domRestrict] at hR ⊢
  refine continuous_iff_continuousAt.mpr fun x ↦ hR.continuousAt.matrix_inv ?_
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hR_unit x.1 x.2))

/-- Integrability of `B` on `[0, T]` when `t ↦ (B t)ᵀ` belongs to `MemGainL2 T`. -/
theorem integrableOn_B_of_memGainL2 {n m : ℕ} {T : ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} (hB : MemGainL2 T (fun t ↦ (B t)ᵀ)) :
    IntegrableOn B (Icc 0 T) volume := by
  have hBT := integrableOn_elementwise_of_memGainL2 hB
  refine (Integrable.norm hBT).mono'
    (aestronglyMeasurable_matrix_transpose_aux hBT.aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ by rw [← Matrix.norm_transpose (B t)])

/-- Membership `MemGainL2 T (fun t ↦ optimalControlGain (R t) (B t) (S t))` whenever `R⁻¹` and `S`
are continuous on `[0, T]` and `t ↦ (B t)ᵀ` belongs to `MemGainL2 T`. -/
theorem memGainL2_optimalControlGain {n m : ℕ} {T : ℝ}
    {R : ℝ → Matrix (Fin m) (Fin m) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {S : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hR_inv_cont : ContinuousOn (fun t ↦ (R t)⁻¹) (Icc 0 T))
    (hB : MemGainL2 T (fun t ↦ (B t)ᵀ)) (hS_cont : ContinuousOn S (Icc 0 T)) :
    MemGainL2 T (fun t ↦ optimalControlGain (R t) (B t) (S t)) := by
  have hB_int : IntegrableOn B (Icc 0 T) volume := integrableOn_B_of_memGainL2 hB
  have hB_norm_l2 : MemLp (fun t ↦ ‖B t‖) 2 (horizonMeasure T) := by
    simpa only [Matrix.norm_transpose] using memLp_two_norm_of_memGainL2 hB
  obtain ⟨MR, hMR⟩ := isCompact_Icc.exists_bound_of_continuousOn hR_inv_cont
  obtain ⟨MS, hMS⟩ := isCompact_Icc.exists_bound_of_continuousOn hS_cont
  let MR' := max MR 0
  let MS' := max MS 0
  have haesm_Lol : AEStronglyMeasurable
      (fun t ↦ optimalControlGain (R t) (B t) (S t)) (horizonMeasure T) := by
    rw [horizonMeasure_def]
    exact aestronglyMeasurable_matrix_mul_aux
      (aestronglyMeasurable_matrix_mul_aux
        (hR_inv_cont.aestronglyMeasurable measurableSet_Icc)
        (aestronglyMeasurable_matrix_transpose_aux hB_int.aestronglyMeasurable))
      (hS_cont.aestronglyMeasurable measurableSet_Icc)
  rw [memGainL2_iff]
  intro j i
  refine (hB_norm_l2.const_mul ((m : ℝ) * (n : ℝ) * MR' * MS')).mono
    ((clmMatrixApply j i).continuous.comp_aestronglyMeasurable haesm_Lol) ?_
  rw [horizonMeasure_def]
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have h2 : ‖optimalControlGain (R t) (B t) (S t)‖ ≤
      (n : ℝ) * ‖(R t)⁻¹ * (B t)ᵀ‖ * ‖S t‖ := by
    simpa only [optimalControlGain_def, Fintype.card_fin] using
      norm_matrix_mul_le_card ((R t)⁻¹ * (B t)ᵀ) (S t)
  have h3 : ‖(R t)⁻¹ * (B t)ᵀ‖ ≤ (m : ℝ) * ‖(R t)⁻¹‖ * ‖B t‖ := by
    simpa only [Fintype.card_fin, Matrix.norm_transpose] using
      norm_matrix_mul_le_card (R t)⁻¹ (B t)ᵀ
  have hMR_t : ‖(R t)⁻¹‖ ≤ MR' := (hMR t ht).trans (le_max_left _ 0)
  have hMS_t : ‖S t‖ ≤ MS' := (hMS t ht).trans (le_max_left _ 0)
  have hbound : ‖optimalControlGain (R t) (B t) (S t) j i‖ ≤
      (m : ℝ) * (n : ℝ) * MR' * MS' * ‖B t‖ := by
    calc ‖optimalControlGain (R t) (B t) (S t) j i‖
        ≤ (n : ℝ) * ‖(R t)⁻¹ * (B t)ᵀ‖ * ‖S t‖ := (Matrix.norm_apply_le_norm _).trans h2
      _ ≤ (n : ℝ) * ((m : ℝ) * MR' * ‖B t‖) * MS' := by gcongr; exact h3.trans (by gcongr)
      _ = (m : ℝ) * (n : ℝ) * MR' * MS' * ‖B t‖ := by ring
  simpa only [Real.norm_of_nonneg (by positivity : 0 ≤ (m : ℝ) * (n : ℝ) * MR' * MS' * ‖B t‖)]
    using hbound

/-- Cauchy-Schwarz `L¹` integrability of `B t * L t` on `[0, T]` when `Bᵀ` and `L` lie in
`MemGainL2 T`. -/
theorem integrableOn_B_mul_L {n m : ℕ} {T : ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {L : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hB : MemGainL2 T (fun t ↦ (B t)ᵀ)) (hL : MemGainL2 T L) :
    IntegrableOn (fun t ↦ B t * L t) (Icc 0 T) volume := by
  have hB_int : IntegrableOn B (Icc 0 T) volume := integrableOn_B_of_memGainL2 hB
  have hL_int : IntegrableOn L (Icc 0 T) volume := integrableOn_elementwise_of_memGainL2 hL
  have hB_norm_l2 : MemLp (fun t ↦ ‖B t‖) 2 (horizonMeasure T) := by
    simpa only [Matrix.norm_transpose] using memLp_two_norm_of_memGainL2 hB
  have haesm := aestronglyMeasurable_matrix_mul_aux
    hB_int.aestronglyMeasurable hL_int.aestronglyMeasurable
  have hmul : IntegrableOn (fun t ↦ (m : ℝ) * (‖B t‖ * ‖L t‖)) (Icc 0 T) volume := by
    change Integrable (fun t ↦ (m : ℝ) * (‖B t‖ * ‖L t‖)) (volume.restrict (Icc 0 T))
    rw [← horizonMeasure_def]
    exact (hB_norm_l2.integrable_mul (memLp_two_norm_of_memGainL2 hL)).const_mul _
  refine hmul.mono' haesm (Eventually.of_forall fun t ↦ ?_)
  have h1 : ‖B t * L t‖ ≤ (m : ℝ) * ‖B t‖ * ‖L t‖ := by
    simpa only [Fintype.card_fin] using norm_matrix_mul_le_card (B t) (L t)
  simpa only [Real.norm_of_nonneg (by positivity : 0 ≤ (m : ℝ) * (‖B t‖ * ‖L t‖)),
    mul_assoc] using h1

/-- `L¹` integrability of `B t * (R t)⁻¹ * (B t)ᵀ` on `[0, T]` when `Bᵀ` lies in `MemGainL2 T` and
`R⁻¹` is continuous on `[0, T]`. -/
theorem integrableOn_B_R_inv_BT {n m : ℕ} {T : ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {R : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hB : MemGainL2 T (fun t ↦ (B t)ᵀ))
    (hR_inv_cont : ContinuousOn (fun t ↦ (R t)⁻¹) (Icc 0 T)) :
    IntegrableOn (fun t ↦ B t * (R t)⁻¹ * (B t)ᵀ) (Icc 0 T) volume := by
  have hB_int : IntegrableOn B (Icc 0 T) volume := integrableOn_B_of_memGainL2 hB
  have hB_norm_l2 : MemLp (fun t ↦ ‖B t‖) 2 (horizonMeasure T) := by
    simpa only [Matrix.norm_transpose] using memLp_two_norm_of_memGainL2 hB
  obtain ⟨MR, hMR⟩ := isCompact_Icc.exists_bound_of_continuousOn hR_inv_cont
  let MR' := max MR 0
  have haesm := aestronglyMeasurable_matrix_mul_aux
    (aestronglyMeasurable_matrix_mul_aux hB_int.aestronglyMeasurable
      (hR_inv_cont.aestronglyMeasurable measurableSet_Icc))
    (aestronglyMeasurable_matrix_transpose_aux hB_int.aestronglyMeasurable)
  have hsq : IntegrableOn (fun t ↦ (m : ℝ) * (m : ℝ) * MR' * ‖B t‖ ^ 2) (Icc 0 T) volume := by
    change Integrable (fun t ↦ (m : ℝ) * (m : ℝ) * MR' * ‖B t‖ ^ 2) (volume.restrict (Icc 0 T))
    rw [← horizonMeasure_def]
    exact hB_norm_l2.integrable_sq.const_mul _
  refine hsq.mono' haesm ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hMR_t : ‖(R t)⁻¹‖ ≤ MR' := (hMR t ht).trans (le_max_left _ 0)
  have h1 : ‖B t * (R t)⁻¹ * (B t)ᵀ‖ ≤ (m : ℝ) * ‖B t * (R t)⁻¹‖ * ‖B t‖ := by
    simpa only [Fintype.card_fin, Matrix.norm_transpose] using
      norm_matrix_mul_le_card (B t * (R t)⁻¹) (B t)ᵀ
  have h2 : ‖B t * (R t)⁻¹‖ ≤ (m : ℝ) * ‖B t‖ * ‖(R t)⁻¹‖ := by
    simpa only [Fintype.card_fin] using norm_matrix_mul_le_card (B t) (R t)⁻¹
  have h3 : (m : ℝ) * ‖B t * (R t)⁻¹‖ * ‖B t‖ ≤ (m : ℝ) * ((m : ℝ) * ‖B t‖ * MR') * ‖B t‖ := by
    gcongr; exact h2.trans (by gcongr)
  have h4 : (m : ℝ) * ((m : ℝ) * ‖B t‖ * MR') * ‖B t‖ =
      (m : ℝ) * (m : ℝ) * MR' * ‖B t‖ ^ 2 := by ring
  simpa only [Real.norm_of_nonneg (by positivity : 0 ≤ (m : ℝ) * (m : ℝ) * MR' * ‖B t‖ ^ 2)]
    using (h1.trans h3).trans_eq h4

/-- **Verification of Eq. `(eq:Pformula)`:** when $P$ solves the forward filtering Riccati ODE on
$[0, T]$ with symmetric $P_0$, $K(t) = \mathrm{kalmanGain}\,(P(t))\,(C(t))\,(H(t))$ with $H(t)$
invertible, and $\Sigma$ solves the estimator Lyapunov ODE `(eq:P)` with $\Sigma(0) = 0$, the
assembled matrix $\mathbf{P}(t) = \begin{pmatrix} \Sigma(t) + P(t) & \Sigma(t) \\ \Sigma(t) &
\Sigma(t) \end{pmatrix}$ solves the $2n \times 2n$ statistical-linearization Lyapunov ODE on
$[0, T]$ with initial condition $\begin{pmatrix} P_0 & 0 \\ 0 & 0 \end{pmatrix}$. -/
theorem isForwardLyapunovSolOn_assembledAugmentedCov
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {C : ℝ → Matrix (Fin p) (Fin n) ℝ} {L : ℝ → Matrix (Fin m) (Fin n) ℝ}
    {G : ℝ → Matrix (Fin n) (Fin k) ℝ} {H : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {P₀ : Matrix (Fin n) (Fin n) ℝ} {T : ℝ} {P Sgm : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hT : 0 ≤ T)
    (hA : IntegrableOn A (Icc 0 T) volume) (hBL : IntegrableOn (fun t ↦ B t * L t) (Icc 0 T) volume)
    (hC : ContinuousOn C (Icc 0 T)) (hH : ContinuousOn H (Icc 0 T))
    (hH_unit : ∀ t ∈ Icc 0 T, IsUnit (H t))
    (hGG_int : IntegrableOn (fun t ↦ G t * (G t)ᵀ) (Icc 0 T) volume)
    (hP₀ : P₀.IsSymm)
    (hP : IsForwardRiccatiSolOn A (fun t ↦ (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t)
      (fun t ↦ G t * (G t)ᵀ) P₀ T P)
    (hSgm : IsForwardLyapunovSolOn (fun t ↦ A t + B t * L t)
      (fun t ↦ P t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t * P t) 0 T Sgm) :
    IsForwardLyapunovSolOn
      (fun t ↦ augmentedJacobianBlock (A t) (B t) (C t) (L t) (kalmanGain (P t) (C t) (H t)))
      (fun t ↦ augmentedNoiseCovBlock (G t) (kalmanGain (P t) (C t) (H t)) (H t))
      (assembledAugmentedCov P₀ 0) T (fun t ↦ assembledAugmentedCov (P t) (Sgm t)) := by
  let K : ℝ → Matrix (Fin n) (Fin p) ℝ := fun t ↦ kalmanGain (P t) (C t) (H t)
  have hHH_inv_cont := continuousOn_mul_transpose_inv hH hH_unit
  have hCT_cont := continuousOn_matrix_transpose_aux hC
  have hΨ_cont := continuousOn_matrix_mul_aux (continuousOn_matrix_mul_aux hCT_cont hHH_inv_cont) hC
  have hΨ_symm : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      ((C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t).IsSymm := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose,
      (isSymm_inv_mul_transpose_self_of_isUnit (hH_unit t ht)).eq, Matrix.mul_assoc]
  have hGG_symm : ∀ᵐ t ∂volume.restrict (Icc 0 T), (G t * (G t)ᵀ).IsSymm :=
    Eventually.of_forall fun t ↦ by rw [Matrix.IsSymm, transpose_mul, transpose_transpose]
  have hP_symm : ∀ t ∈ Icc 0 T, (P t).IsSymm :=
    hP.isSymm hT hA (hΨ_cont.integrableOn_compact isCompact_Icc) hGG_int hP₀ hΨ_symm hGG_symm
  have hP_cont : ContinuousOn P (Icc 0 T) := hP.continuousOn hT
  have hK_cont : ContinuousOn K (Icc 0 T) :=
    continuousOn_matrix_mul_aux (continuousOn_matrix_mul_aux hP_cont hCT_cont) hHH_inv_cont
  have hΩ_sgm_cont := continuousOn_matrix_mul_aux (continuousOn_matrix_mul_aux hK_cont hC) hP_cont
  let F₁ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦
    lyapunovRHS (A s + B s * L s) (P s * (C s)ᵀ * (H s * (H s)ᵀ)⁻¹ * C s * P s) (Sgm s)
  let F₂ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦
    riccatiFilterRHS (A s) ((C s)ᵀ * (H s * (H s)ᵀ)⁻¹ * C s) (G s * (G s)ᵀ) (P s)
  have hdP_T : IntegrableOn F₂ (Icc 0 T) volume :=
    integrableOn_riccatiFilterRHS_of_cont hA (hΨ_cont.integrableOn_compact isCompact_Icc)
      hGG_int hP_cont
  have hdSgm_T : IntegrableOn F₁ (Icc 0 T) volume :=
    integrableOn_lyapunovRHS_of_cont (hA.add hBL)
      (hΩ_sgm_cont.integrableOn_compact isCompact_Icc) (hSgm.continuousOn hT)
  have hinit : assembledAugmentedCov (P 0) (Sgm 0) = assembledAugmentedCov P₀ 0 := by
    rw [hP.2.1, hSgm.2.1]
  have hint_eq : ∀ t ∈ Icc 0 T, assembledAugmentedCov (P t) (Sgm t) =
      assembledAugmentedCov P₀ 0 + ∫ s in (0 : ℝ)..t,
        lyapunovRHS (augmentedJacobianBlock (A s) (B s) (C s) (L s) (K s))
          (augmentedNoiseCovBlock (G s) (K s) (H s)) (assembledAugmentedCov (P s) (Sgm s)) := by
    intro t ht
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hcongr : (∫ s in (0 : ℝ)..t, lyapunovRHS
          (augmentedJacobianBlock (A s) (B s) (C s) (L s) (K s))
          (augmentedNoiseCovBlock (G s) (K s) (H s)) (assembledAugmentedCov (P s) (Sgm s))) =
        ∫ s in (0 : ℝ)..t, assembledAugmentedCov (F₂ s) (F₁ s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs
      exact lyapunovRHS_augmentedJacobianBlock (hH_unit s (hsub hs)) (hP_symm s (hsub hs))
    rw [hcongr, intervalIntegral_assembledAugmentedCov_eq ht.1
      (hdSgm_T.mono_set hsub) (hdP_T.mono_set hsub)]
    have hSgm_t : Sgm t = ∫ s in (0 : ℝ)..t, F₁ s := by
      have hs := hSgm.2.2 t ht; rwa [zero_add] at hs
    rw [assembledAugmentedCov_def, assembledAugmentedCov_def, assembledAugmentedCov_def,
      ← reindex_add_eq, Matrix.fromBlocks_add, hSgm_t, hP.2.2 t ht]
    congr 2 <;> abel
  have hdBf_int : IntegrableOn
      (fun s ↦ lyapunovRHS (augmentedJacobianBlock (A s) (B s) (C s) (L s) (K s))
        (augmentedNoiseCovBlock (G s) (K s) (H s))
        (assembledAugmentedCov (P s) (Sgm s))) (Icc 0 T) volume :=
    (integrableOn_reindex_fromBlocks (hdSgm_T.add hdP_T) hdSgm_T hdSgm_T hdSgm_T).congr_fun
      (fun s hs ↦ (lyapunovRHS_augmentedJacobianBlock (hH_unit s hs)
        (hP_symm s hs)).symm) measurableSet_Icc
  exact ⟨((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hT hdBf_int).mpr fun t ht ↦ by rw [hinit]; exact hint_eq t ht).1, hinit, hint_eq⟩

/-- **Uniqueness of the block covariance formula `(eq:Pformula)` and Remark `re:lien_KF`:**
for ANY Carathéodory solution $\mathbf{P}$ on $[0, T]$ of the $2n \times 2n$ Lyapunov equation
with initial condition $\begin{pmatrix} P_0 & 0 \\ 0 & 0 \end{pmatrix}$, its $n \times n$ blocks
satisfy $P_{11}(t) = \Sigma(t) + P(t)$ and $P_{12}(t) = P_{21}(t) = P_{22}(t) = \Sigma(t)$
for every $t \in [0, T]$, whence $P_{22}(t) - P_{12}(t) = 0$ (projection theorem) and
$P_{22}(t) + P_{11}(t) - P_{12}(t) - P_{12}(t)^\top = P(t)$ (error covariance), and both $P(t)$
and $\Sigma(t)$ are symmetric and positive semidefinite on $[0, T]$. -/
theorem augmentedCov_blocks_eq_of_isForwardLyapunovSolOn
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {C : ℝ → Matrix (Fin p) (Fin n) ℝ} {L : ℝ → Matrix (Fin m) (Fin n) ℝ}
    {G : ℝ → Matrix (Fin n) (Fin k) ℝ} {H : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {P₀ : Matrix (Fin n) (Fin n) ℝ} {T : ℝ} {P Sgm : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {bf_P : ℝ → Matrix (Fin (n + n)) (Fin (n + n)) ℝ}
    (hT : 0 ≤ T)
    (hA : IntegrableOn A (Icc 0 T) volume) (hBL : IntegrableOn (fun t ↦ B t * L t) (Icc 0 T) volume)
    (hC : ContinuousOn C (Icc 0 T)) (hH : ContinuousOn H (Icc 0 T))
    (hH_unit : ∀ t ∈ Icc 0 T, IsUnit (H t))
    (hGG_int : IntegrableOn (fun t ↦ G t * (G t)ᵀ) (Icc 0 T) volume)
    (hP₀ : P₀.PosSemidef)
    (hP : IsForwardRiccatiSolOn A (fun t ↦ (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t)
      (fun t ↦ G t * (G t)ᵀ) P₀ T P)
    (hSgm : IsForwardLyapunovSolOn (fun t ↦ A t + B t * L t)
      (fun t ↦ P t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t * P t) 0 T Sgm)
    (hbf_P : IsForwardLyapunovSolOn
      (fun t ↦ augmentedJacobianBlock (A t) (B t) (C t) (L t) (kalmanGain (P t) (C t) (H t)))
      (fun t ↦ augmentedNoiseCovBlock (G t) (kalmanGain (P t) (C t) (H t)) (H t))
      (assembledAugmentedCov P₀ 0) T bf_P) :
    (∀ t ∈ Icc 0 T, bf_P t = assembledAugmentedCov (P t) (Sgm t)) ∧
    (∀ t ∈ Icc 0 T,
      (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (bf_P t)).toBlocks₁₁ = Sgm t + P t ∧
      (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (bf_P t)).toBlocks₁₂ = Sgm t ∧
      (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (bf_P t)).toBlocks₂₁ = Sgm t ∧
      (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (bf_P t)).toBlocks₂₂ = Sgm t ∧
      (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (bf_P t)).toBlocks₂₂ -
        (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (bf_P t)).toBlocks₁₂ = 0 ∧
      (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (bf_P t)).toBlocks₂₂ +
        (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (bf_P t)).toBlocks₁₁ -
        (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (bf_P t)).toBlocks₁₂ -
        ((Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (bf_P t)).toBlocks₁₂)ᵀ = P t) ∧
    (∀ t ∈ Icc 0 T, (P t).IsSymm ∧ (P t).PosSemidef) ∧
    (∀ t ∈ Icc 0 T, (Sgm t).IsSymm ∧ (Sgm t).PosSemidef) := by
  let K : ℝ → Matrix (Fin n) (Fin p) ℝ := fun t ↦ kalmanGain (P t) (C t) (H t)
  have hHH_inv_cont := continuousOn_mul_transpose_inv hH hH_unit
  have hCT_cont := continuousOn_matrix_transpose_aux hC
  have hΨ_cont := continuousOn_matrix_mul_aux (continuousOn_matrix_mul_aux hCT_cont hHH_inv_cont) hC
  have hΨ_psd : ∀ᵐ t ∂volume.restrict (Icc 0 T), ((C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t).PosSemidef := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (posDef_inv_mul_transpose_self_of_isUnit
        (hH_unit t ht)).posSemidef.conjTranspose_mul_mul_same (C t)
  have hGG_psd : ∀ᵐ t ∂volume.restrict (Icc 0 T), (G t * (G t)ᵀ).PosSemidef :=
    Eventually.of_forall fun t ↦ by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        posSemidef_self_mul_conjTranspose (G t)
  have hP_psd : ∀ t ∈ Icc 0 T, (P t).PosSemidef :=
    hP.posSemidef hT hA (hΨ_cont.integrableOn_compact isCompact_Icc) hGG_int hP₀ hΨ_psd hGG_psd
  have hP_symm : ∀ t ∈ Icc 0 T, (P t).IsSymm := fun t ht ↦ (hP_psd t ht).isHermitian.isSymm
  have hP_cont : ContinuousOn P (Icc 0 T) := hP.continuousOn hT
  have hK_cont : ContinuousOn K (Icc 0 T) :=
    continuousOn_matrix_mul_aux (continuousOn_matrix_mul_aux hP_cont hCT_cont) hHH_inv_cont
  have hKC_cont := continuousOn_matrix_mul_aux hK_cont hC
  have hΩ_sgm_cont := continuousOn_matrix_mul_aux hKC_cont hP_cont
  have hΩ_sgm_psd : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      (P t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t * P t).PosSemidef := by
    filter_upwards [hΨ_psd, ae_restrict_mem measurableSet_Icc] with t htΨ ht
    have hps : (P t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t * P t) =
        (P t)ᵀ * ((C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t) * P t := by
      rw [(hP_symm t ht).eq]; simp only [Matrix.mul_assoc]
    rw [hps]
    simpa only [conjTranspose_eq_transpose_of_trivial] using htΨ.conjTranspose_mul_mul_same (P t)
  have hSgm_psd : ∀ t ∈ Icc 0 T, (Sgm t).PosSemidef :=
    hSgm.posSemidef hT (hA.add hBL) (hΩ_sgm_cont.integrableOn_compact isCompact_Icc)
      Matrix.PosSemidef.zero hΩ_sgm_psd
  have hSgm_symm : ∀ t ∈ Icc 0 T, (Sgm t).IsSymm := fun t ht ↦ (hSgm_psd t ht).isHermitian.isSymm
  have hKC_int : IntegrableOn (fun t ↦ K t * C t) (Icc 0 T) volume :=
    hKC_cont.integrableOn_compact isCompact_Icc
  have hJ_int : IntegrableOn
      (fun t ↦ augmentedJacobianBlock (A t) (B t) (C t) (L t) (K t)) (Icc 0 T) volume :=
    integrableOn_reindex_fromBlocks hA hBL hKC_int ((hA.add hBL).sub hKC_int)
  have hKHKT_int : IntegrableOn (fun t ↦ K t * (H t * (H t)ᵀ) * (K t)ᵀ) (Icc 0 T) volume :=
    (hΩ_sgm_cont.congr fun t ht ↦ kalmanGain_mul_obsCov_mul_transpose
      (hP_symm t ht) (C t) (hH_unit t ht)).integrableOn_compact isCompact_Icc
  have hQ_int : IntegrableOn
      (fun t ↦ augmentedNoiseCovBlock (G t) (K t) (H t)) (Icc 0 T) volume :=
    integrableOn_reindex_fromBlocks hGG_int integrableOn_zero integrableOn_zero hKHKT_int
  have h_assembled := isForwardLyapunovSolOn_assembledAugmentedCov hT hA hBL hC hH hH_unit hGG_int
    hP₀.isHermitian.isSymm hP hSgm
  have heq := hbf_P.eqOn hT hJ_int hQ_int h_assembled
  refine ⟨fun t ht ↦ heq ht, fun t ht ↦ ?_, fun t ht ↦ ⟨hP_symm t ht, hP_psd t ht⟩,
    fun t ht ↦ ⟨hSgm_symm t ht, hSgm_psd t ht⟩⟩
  have hM : Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (bf_P t) =
      Matrix.fromBlocks (Sgm t + P t) (Sgm t) (Sgm t) (Sgm t) := by
    rw [heq ht]; dsimp only
    rw [assembledAugmentedCov_def, Matrix.reindex_apply, Matrix.reindex_apply,
      Matrix.submatrix_submatrix]
    ext (i | i) (j | j) <;> simp
  rw [hM, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
    Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂, (hSgm_symm t ht).eq]
  exact ⟨rfl, rfl, rfl, rfl, sub_self _, by abel⟩

end AugmentedJacobianAndCovFormula

end Papers.arxiv_2603_04994
