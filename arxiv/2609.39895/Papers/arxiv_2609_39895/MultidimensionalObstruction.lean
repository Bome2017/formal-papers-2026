module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Peregudin, Ngoc Tuan Dinh, "Exact
   Noise Limits for Bounded Scalar Stabilization Experiments", arXiv:2609.39895 (v1),
   https://arxiv.org/abs/2609.39895. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2609_39895.LongHorizon
public import PaperLib.Analysis.OperatorSpace.Defs
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Normed

/-!
# Multidimensional Obstructions Along Real Left Eigenvectors

Formalizes the multidimensional discrete-time stabilization setup and Corollary 1
(`\label{cor:real-mode}`, `\eqref{eq:real-mode}`) in Section V (`\label{sec:long-horizon}`) of
Peregudin and Dinh (`arXiv:2609.39895v1`), together with the primal/dual common quadratic Lyapunov
equivalence, the Frobenius-norm variant (`main.tex:44`), plant-level infimum and diagonal
corollaries, and a non-degenerate `2 × 2` witness under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2609.39895».multiTrajectory`, `Papers.«arxiv-2609.39895».recordMatrix`,
  `Papers.«arxiv-2609.39895».isMultiBoundedInput`,
  `Papers.«arxiv-2609.39895».isMultiAdmissibleDisturbance`,
  `Papers.«arxiv-2609.39895».multiConsistentModels`: multidimensional discrete-time state
  evolution `x_{k+1} = A *ᵥ x_k + B *ᵥ u_k + w_k`, data record matrix `[w_0 ... w_{T-1}]`,
  spectral-norm disturbance budget, and consistent matrix-pair set.
* `Papers.«arxiv-2609.39895».IsMultiIndividuallyStabilizable`,
  `Papers.«arxiv-2609.39895».isMultiIndividuallyStabilizable_iff_isStabilizable`,
  `Papers.«arxiv-2609.39895».HasMultiCommonGain`,
  `Papers.«arxiv-2609.39895».HasMultiCommonQuadraticCert`,
  `Papers.«arxiv-2609.39895».HasMultiPrimalCommonQuadraticCert`,
  `Papers.«arxiv-2609.39895».hasMultiCommonQuadraticCert_iff_primal`,
  `Papers.«arxiv-2609.39895».multiLevelProp`,
  `Papers.«arxiv-2609.39895».multiHasCommonQuadraticCert_imp_multiHasCommonGain`,
  `Papers.«arxiv-2609.39895».multiHasCommonGain_imp_isMultiIndividuallyStabilizable`: the three
  multidimensional stabilization certificates, primal/dual Lyapunov equivalence, and hierarchy.
* `Papers.«arxiv-2609.39895».IsMultiSuccessfulInput`,
  `Papers.«arxiv-2609.39895».multiNoiseThreshold`,
  `Papers.«arxiv-2609.39895».frobeniusNorm`,
  `Papers.«arxiv-2609.39895».isMultiFrobeniusAdmissibleDisturbance`,
  `Papers.«arxiv-2609.39895».multiFrobeniusConsistentModels`,
  `Papers.«arxiv-2609.39895».IsMultiFrobeniusSuccessfulInput`,
  `Papers.«arxiv-2609.39895».multiFrobeniusNoiseThreshold`: spectral-norm and Frobenius-norm
  successful inputs and finite-horizon noise thresholds.
* `Papers.«arxiv-2609.39895».l2OpNorm_recordMatrix_smul_unit`,
  `Papers.«arxiv-2609.39895».frobeniusNorm_recordMatrix_smul_unit`,
  `Papers.«arxiv-2609.39895».not_isMultiSuccessfulInput_real_mode_eventually`,
  `Papers.«arxiv-2609.39895».multiNoiseThreshold_real_mode_eventually_le`,
  `Papers.«arxiv-2609.39895».real_mode_obstruction`,
  `Papers.«arxiv-2609.39895».not_isMultiFrobeniusSuccessfulInput_real_mode_eventually`,
  `Papers.«arxiv-2609.39895».multiFrobeniusNoiseThreshold_real_mode_eventually_le`,
  `Papers.«arxiv-2609.39895».real_mode_obstruction_frobenius`: rank-one mode projection and
  Corollary 1 under both spectral and Frobenius norms.
* `Papers.«arxiv-2609.39895».real_mode_obstruction_diagonal`,
  `Papers.«arxiv-2609.39895».real_mode_obstruction_sInf`,
  `Papers.«arxiv-2609.39895».real_mode_obstruction_nondegenerate_witness`: diagonal-system and
  plant-level infimum bounds (`main.tex:44`) and non-degenerate `2 × 2` witness.

## Source correspondence

* Section V multidimensional setup (`main.tex:42`): `multiTrajectory`, `recordMatrix`,
  `isMultiBoundedInput`, `isMultiAdmissibleDisturbance`, `multiConsistentModels`,
  `IsMultiIndividuallyStabilizable`, `HasMultiCommonGain`, `HasMultiCommonQuadraticCert`,
  `HasMultiPrimalCommonQuadraticCert`, `hasMultiCommonQuadraticCert_iff_primal`, `multiLevelProp`,
  `IsMultiSuccessfulInput`, `multiNoiseThreshold`.
* Corollary 1 (`\label{cor:real-mode}`, `\eqref{eq:real-mode}`):
  `l2OpNorm_recordMatrix_smul_unit`, `not_isMultiSuccessfulInput_real_mode_eventually`,
  `multiNoiseThreshold_real_mode_eventually_le`, `real_mode_obstruction`.
* Frobenius-norm and plant-level extensions (`main.tex:44`): `frobeniusNorm`,
  `frobeniusNorm_recordMatrix_smul_unit`,
  `not_isMultiFrobeniusSuccessfulInput_real_mode_eventually`,
  `multiFrobeniusNoiseThreshold_real_mode_eventually_le`, `real_mode_obstruction_frobenius`,
  `real_mode_obstruction_diagonal`, `real_mode_obstruction_sInf`,
  `real_mode_obstruction_nondegenerate_witness`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2609_39895

/-! ### Multidimensional Discrete-Time Stabilization Setup -/

/-- State trajectory `x_0, x_1, ...` of the multidimensional discrete-time linear system
`x_{k+1} = A *ᵥ x_k + B *ᵥ u_k + w_k` initialized at `x_0 = 0`. -/
def multiTrajectory {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (u : ℕ → (m → ℝ)) (w : ℕ → (n → ℝ)) :
    ℕ → (n → ℝ) :=
  Nat.rec 0 (fun k xk ↦ A *ᵥ xk + B *ᵥ u k + w k)

@[simp]
theorem multiTrajectory_zero {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (u : ℕ → (m → ℝ)) (w : ℕ → (n → ℝ)) :
    multiTrajectory A B u w 0 = 0 := by
  unfold multiTrajectory; rfl

@[simp]
theorem multiTrajectory_succ {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (u : ℕ → (m → ℝ)) (w : ℕ → (n → ℝ)) (k : ℕ) :
    multiTrajectory A B u w (k + 1) =
      A *ᵥ multiTrajectory A B u w k + B *ᵥ u k + w k := by
  unfold multiTrajectory; rfl

/-- Data record matrix `[v_0 ... v_{T-1}] ∈ ℝ^{n × T}` assembling the first `T` samples of
`v : ℕ → (n → ℝ)` as columns. -/
def recordMatrix {n : Type*} (T : ℕ) (v : ℕ → (n → ℝ)) : Matrix n (Fin T) ℝ :=
  Matrix.of fun i k ↦ v k.1 i

theorem recordMatrix_def {n : Type*} (T : ℕ) (v : ℕ → (n → ℝ)) :
    recordMatrix T v = Matrix.of fun i k ↦ v k.1 i := by
  unfold recordMatrix; rfl

@[simp]
theorem recordMatrix_apply {n : Type*} (T : ℕ) (v : ℕ → (n → ℝ)) (i : n) (k : Fin T) :
    recordMatrix T v i k = v k.1 i := by
  unfold recordMatrix; rfl

/-- Multidimensional input amplitude constraint `‖u_k‖_∞ ≤ uBar` for all `0 ≤ k < T`. -/
def isMultiBoundedInput {m : Type*} (uBar : ℝ) (T : ℕ) (u : ℕ → (m → ℝ)) : Prop :=
  ∀ k < T, ∀ j : m, |u k j| ≤ uBar

theorem isMultiBoundedInput_def {m : Type*} (uBar : ℝ) (T : ℕ) (u : ℕ → (m → ℝ)) :
    isMultiBoundedInput uBar T u = ∀ k < T, ∀ j : m, |u k j| ≤ uBar := by
  unfold isMultiBoundedInput; rfl

/-- Multidimensional spectral-norm disturbance budget `0 ≤ eps` and
`‖[w_0 ... w_{T-1}]‖_2 ≤ eps * √T`. -/
noncomputable def isMultiAdmissibleDisturbance {n : Type*} [Fintype n]
    (eps : ℝ) (T : ℕ) (w : ℕ → (n → ℝ)) : Prop :=
  0 ≤ eps ∧ Matrix.l2OpNorm (recordMatrix T w) ≤ eps * Real.sqrt T

theorem isMultiAdmissibleDisturbance_def {n : Type*} [Fintype n]
    (eps : ℝ) (T : ℕ) (w : ℕ → (n → ℝ)) :
    isMultiAdmissibleDisturbance eps T w =
      (0 ≤ eps ∧ Matrix.l2OpNorm (recordMatrix T w) ≤ eps * Real.sqrt T) := by
  unfold isMultiAdmissibleDisturbance; rfl

theorem isMultiAdmissibleDisturbance_zero {n : Type*} [Fintype n]
    {eps : ℝ} (heps : 0 ≤ eps) (T : ℕ) :
    isMultiAdmissibleDisturbance eps T (fun _ ↦ (0 : n → ℝ)) := by
  refine (isMultiAdmissibleDisturbance_def eps T (fun _ ↦ (0 : n → ℝ))).mpr ⟨heps, ?_⟩
  have hzero : recordMatrix T (fun _ : ℕ ↦ (0 : n → ℝ)) = 0 := by ext; simp
  rw [hzero, Matrix.l2OpNorm_zero]
  exact mul_nonneg heps (Real.sqrt_nonneg T)

/-- Set of real matrix pairs `(A', B') ∈ ℝ^{n × n} × ℝ^{n × m}` consistent with the recorded
trajectory `(u, x)` under spectral-norm residual radius `eps * √T`. -/
noncomputable def multiConsistentModels {n m : Type*} [Fintype n] [Fintype m]
    (T : ℕ) (u : ℕ → (m → ℝ)) (x : ℕ → (n → ℝ)) (eps : ℝ) :
    Set (Matrix n n ℝ × Matrix n m ℝ) :=
  { p | Matrix.l2OpNorm
      (recordMatrix T (fun k ↦ x (k + 1) - p.1 *ᵥ x k - p.2 *ᵥ u k)) ≤
        eps * Real.sqrt T }

theorem multiConsistentModels_def {n m : Type*} [Fintype n] [Fintype m]
    (T : ℕ) (u : ℕ → (m → ℝ)) (x : ℕ → (n → ℝ)) (eps : ℝ) :
    multiConsistentModels T u x eps =
      { p | Matrix.l2OpNorm
          (recordMatrix T (fun k ↦ x (k + 1) - p.1 *ᵥ x k - p.2 *ᵥ u k)) ≤
            eps * Real.sqrt T } := by
  unfold multiConsistentModels; rfl

@[simp]
theorem mem_multiConsistentModels_iff {n m : Type*} [Fintype n] [Fintype m]
    (T : ℕ) (u : ℕ → (m → ℝ)) (x : ℕ → (n → ℝ)) (eps : ℝ)
    (p : Matrix n n ℝ × Matrix n m ℝ) :
    p ∈ multiConsistentModels T u x eps ↔
      Matrix.l2OpNorm
        (recordMatrix T (fun k ↦ x (k + 1) - p.1 *ᵥ x k - p.2 *ᵥ u k)) ≤
          eps * Real.sqrt T := by
  unfold multiConsistentModels; rfl

/-- Multidimensional level 1 (individual stabilizability): every `(A', B') ∈ S` admits a state
feedback gain `K : Matrix m n ℝ` such that `A' + B' * K` is Schur stable. -/
def IsMultiIndividuallyStabilizable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (S : Set (Matrix n n ℝ × Matrix n m ℝ)) : Prop :=
  ∀ p ∈ S, ∃ K : Matrix m n ℝ, (p.1 + p.2 * K).IsSchurStable

theorem isMultiIndividuallyStabilizable_def {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (S : Set (Matrix n n ℝ × Matrix n m ℝ)) :
    IsMultiIndividuallyStabilizable S =
      ∀ p ∈ S, ∃ K : Matrix m n ℝ, (p.1 + p.2 * K).IsSchurStable := by
  unfold IsMultiIndividuallyStabilizable; rfl

/-- Equivalence between `IsMultiIndividuallyStabilizable S` (written with `+ B * K`) and
`Matrix.IsStabilizable` (written with `- B * K`). -/
theorem isMultiIndividuallyStabilizable_iff_isStabilizable {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    (S : Set (Matrix n n ℝ × Matrix n m ℝ)) :
    IsMultiIndividuallyStabilizable S ↔ ∀ p ∈ S, Matrix.IsStabilizable p.1 p.2 := by
  rw [isMultiIndividuallyStabilizable_def]
  refine forall₂_congr fun p _ ↦ ?_
  rw [Matrix.isStabilizable_iff]
  refine ⟨fun ⟨K, hK⟩ ↦ ⟨-K, ?_⟩, fun ⟨K, hK⟩ ↦ ⟨-K, ?_⟩⟩
  · rwa [Matrix.mul_neg, sub_neg_eq_add]
  · rwa [Matrix.mul_neg, ← sub_eq_add_neg]

/-- Multidimensional level 2 (common stabilizing gain): a single feedback gain `K : Matrix m n ℝ`
Schur-stabilizes `p.1 + p.2 * K` for every `(A', B') ∈ S`. -/
def HasMultiCommonGain {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (S : Set (Matrix n n ℝ × Matrix n m ℝ)) : Prop :=
  ∃ K : Matrix m n ℝ, ∀ p ∈ S, (p.1 + p.2 * K).IsSchurStable

theorem hasMultiCommonGain_def {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (S : Set (Matrix n n ℝ × Matrix n m ℝ)) :
    HasMultiCommonGain S = ∃ K : Matrix m n ℝ, ∀ p ∈ S, (p.1 + p.2 * K).IsSchurStable := by
  unfold HasMultiCommonGain; rfl

/-- Multidimensional level 3 (common quadratic Lyapunov certificate): there exist a common gain
`K : Matrix m n ℝ` and a common positive definite Lyapunov matrix `P : Matrix n n ℝ` such that
`P - (A' + B' * K) * P * (A' + B' * K)ᵀ` is positive definite for every `(A', B') ∈ S`. -/
def HasMultiCommonQuadraticCert {n m : Type*} [Fintype n] [Fintype m]
    (S : Set (Matrix n n ℝ × Matrix n m ℝ)) : Prop :=
  ∃ (K : Matrix m n ℝ) (P : Matrix n n ℝ),
    P.PosDef ∧ ∀ p ∈ S, (P - (p.1 + p.2 * K) * P * (p.1 + p.2 * K)ᵀ).PosDef

theorem hasMultiCommonQuadraticCert_def {n m : Type*} [Fintype n] [Fintype m]
    (S : Set (Matrix n n ℝ × Matrix n m ℝ)) :
    HasMultiCommonQuadraticCert S =
      ∃ (K : Matrix m n ℝ) (P : Matrix n n ℝ),
        P.PosDef ∧ ∀ p ∈ S, (P - (p.1 + p.2 * K) * P * (p.1 + p.2 * K)ᵀ).PosDef := by
  unfold HasMultiCommonQuadraticCert; rfl

/-- Primal common quadratic Lyapunov certificate: there exist a common gain `K : Matrix m n ℝ` and
a common positive definite matrix `P : Matrix n n ℝ` such that
`Matrix.steinLinearMap (p.1 + p.2 * K) P = P - (p.1 + p.2 * K)ᵀ * P * (p.1 + p.2 * K)` is
positive definite for every `(A', B') ∈ S`. -/
def HasMultiPrimalCommonQuadraticCert {n m : Type*} [Fintype n] [Fintype m]
    (S : Set (Matrix n n ℝ × Matrix n m ℝ)) : Prop :=
  ∃ (K : Matrix m n ℝ) (P : Matrix n n ℝ),
    P.PosDef ∧ ∀ p ∈ S, (Matrix.steinLinearMap (p.1 + p.2 * K) P).PosDef

theorem hasMultiPrimalCommonQuadraticCert_def {n m : Type*} [Fintype n] [Fintype m]
    (S : Set (Matrix n n ℝ × Matrix n m ℝ)) :
    HasMultiPrimalCommonQuadraticCert S =
      ∃ (K : Matrix m n ℝ) (P : Matrix n n ℝ),
        P.PosDef ∧ ∀ p ∈ S, (Matrix.steinLinearMap (p.1 + p.2 * K) P).PosDef := by
  unfold HasMultiPrimalCommonQuadraticCert; rfl

private lemma posDef_inv_stein_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {A P : Matrix n n ℝ} (hP : P.PosDef) (hQ : (P - A * P * Aᵀ).PosDef) :
    (P⁻¹ - Aᵀ * P⁻¹ * A).PosDef := by
  have hPinv : P⁻¹.PosDef := hP.inv
  have hPinv_symm : P⁻¹.IsSymm := Matrix.isHermitian_iff_isSymm.mp hPinv.isHermitian
  have hsymm : (P⁻¹ - Aᵀ * P⁻¹ * A).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    refine hPinv_symm.sub ?_
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hPinv_symm.eq, Matrix.mul_assoc]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  rw [star_trivial, ← Matrix.steinLinearMap_apply, ← Matrix.dotProduct_steinLinearMap_mulVec]
  let _inst : Invertible P := hP.isUnit.invertible
  let u : n → ℝ := P⁻¹ *ᵥ x
  let v : n → ℝ := P⁻¹ *ᵥ (A *ᵥ x)
  have hPu : P *ᵥ u = x := by
    dsimp [u]
    rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
  have hPv : P *ᵥ v = A *ᵥ x := by
    dsimp [v]
    rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
  have hxu : x ⬝ᵥ (P⁻¹ *ᵥ x) = u ⬝ᵥ (P *ᵥ u) := by
    calc
      x ⬝ᵥ (P⁻¹ *ᵥ x) = (P *ᵥ u) ⬝ᵥ u := by rw [hPu]
      _ = u ⬝ᵥ (P *ᵥ u) := dotProduct_comm _ _
  have hAxv : (A *ᵥ x) ⬝ᵥ (P⁻¹ *ᵥ (A *ᵥ x)) = v ⬝ᵥ (P *ᵥ v) := by
    calc
      (A *ᵥ x) ⬝ᵥ (P⁻¹ *ᵥ (A *ᵥ x)) = (P *ᵥ v) ⬝ᵥ v := by rw [hPv]
      _ = v ⬝ᵥ (P *ᵥ v) := dotProduct_comm _ _
  rw [hxu, hAxv]
  have hu_ne : u ≠ 0 := by
    intro hu0; apply hx; rw [← hPu, hu0, Matrix.mulVec_zero]
  have hu_pos : 0 < u ⬝ᵥ (P *ᵥ u) := by
    simpa only [star_trivial] using hP.dotProduct_mulVec_pos hu_ne
  by_cases hv0 : v = 0
  · rw [hv0, Matrix.mulVec_zero, dotProduct_zero, sub_zero]
    exact hu_pos
  · have hv_pos : 0 < v ⬝ᵥ (P *ᵥ v) := by
      simpa only [star_trivial] using hP.dotProduct_mulVec_pos hv0
    have hQv : 0 < v ⬝ᵥ ((P - A * P * Aᵀ) *ᵥ v) := by
      simpa only [star_trivial] using hQ.dotProduct_mulVec_pos hv0
    have hQv_eq : v ⬝ᵥ ((P - A * P * Aᵀ) *ᵥ v) =
        v ⬝ᵥ (P *ᵥ v) - (Aᵀ *ᵥ v) ⬝ᵥ (P *ᵥ (Aᵀ *ᵥ v)) := by
      have h := Matrix.dotProduct_steinLinearMap_mulVec Aᵀ P v
      rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose] at h
      exact h.symm
    have hAtv_lt : (Aᵀ *ᵥ v) ⬝ᵥ (P *ᵥ (Aᵀ *ᵥ v)) < v ⬝ᵥ (P *ᵥ v) := by linarith
    have hcs := Matrix.PosDef.star_dotProduct_mulVec_mul_le hP (Aᵀ *ᵥ v) u
    simp only [star_trivial] at hcs
    have hmid : (Aᵀ *ᵥ v) ⬝ᵥ (P *ᵥ u) = v ⬝ᵥ (P *ᵥ v) := by
      calc
        (Aᵀ *ᵥ v) ⬝ᵥ (P *ᵥ u) = (Aᵀ *ᵥ v) ⬝ᵥ x := by rw [hPu]
        _ = (v ᵥ* (Aᵀ)ᵀ) ⬝ᵥ x := by rw [← Matrix.vecMul_transpose]
        _ = (v ᵥ* A) ⬝ᵥ x := by rw [Matrix.transpose_transpose]
        _ = v ⬝ᵥ (A *ᵥ x) := (Matrix.dotProduct_mulVec v A x).symm
        _ = v ⬝ᵥ (P *ᵥ v) := by rw [hPv]
    rw [hmid, ← sq] at hcs
    have hprod : (v ⬝ᵥ (P *ᵥ v)) ^ 2 < (v ⬝ᵥ (P *ᵥ v)) * (u ⬝ᵥ (P *ᵥ u)) :=
      lt_of_le_of_lt hcs (mul_lt_mul_of_pos_right hAtv_lt hu_pos)
    have hlt : v ⬝ᵥ (P *ᵥ v) < u ⬝ᵥ (P *ᵥ u) := by nlinarith
    linarith

private lemma posDef_inv_stein_iff {n : Type*} [Fintype n] [DecidableEq n]
    {A P : Matrix n n ℝ} (hP : P.PosDef) :
    (P - A * P * Aᵀ).PosDef ↔ (P⁻¹ - Aᵀ * P⁻¹ * A).PosDef := by
  refine ⟨posDef_inv_stein_of_posDef hP, fun hQ' ↦ ?_⟩
  have hPinv : P⁻¹.PosDef := hP.inv
  have hQ'' : (P⁻¹ - Aᵀ * P⁻¹ * (Aᵀ)ᵀ).PosDef := by
    rwa [Matrix.transpose_transpose]
  have hres := posDef_inv_stein_of_posDef hPinv hQ''
  have hPP : (P⁻¹)⁻¹ = P := Matrix.nonsing_inv_nonsing_inv P (Ne.isUnit hP.det_pos.ne')
  rwa [hPP, Matrix.transpose_transpose] at hres

/-- Equivalence between the dual (`P - Acl * P * Aclᵀ`) and primal (`P - Aclᵀ * P * Acl`)
common quadratic Lyapunov certificates via `P ↦ P⁻¹`. -/
theorem hasMultiCommonQuadraticCert_iff_primal {n m : Type*} [Fintype n] [Fintype m]
    (S : Set (Matrix n n ℝ × Matrix n m ℝ)) :
    HasMultiCommonQuadraticCert S ↔ HasMultiPrimalCommonQuadraticCert S := by
  classical
  rw [hasMultiCommonQuadraticCert_def, hasMultiPrimalCommonQuadraticCert_def]
  refine ⟨fun ⟨K, P, hP, hlyap⟩ ↦ ⟨K, P⁻¹, hP.inv, fun p hp ↦ ?_⟩,
    fun ⟨K, P, hP, hlyap⟩ ↦ ⟨K, P⁻¹, hP.inv, fun p hp ↦ ?_⟩⟩
  · rw [Matrix.steinLinearMap_apply]
    exact (posDef_inv_stein_iff hP).mp (hlyap p hp)
  · have hstein := hlyap p hp
    rw [Matrix.steinLinearMap_apply] at hstein
    have hPP : (P⁻¹)⁻¹ = P := Matrix.nonsing_inv_nonsing_inv P (Ne.isUnit hP.det_pos.ne')
    exact (posDef_inv_stein_iff hP.inv).mpr (by simpa only [hPP] using hstein)

/-- Multidimensional certification requirement associated with `lvl : CertLevel`. -/
def multiLevelProp {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] :
    CertLevel → Set (Matrix n n ℝ × Matrix n m ℝ) → Prop
  | .individual => IsMultiIndividuallyStabilizable
  | .commonGain => HasMultiCommonGain
  | .commonQuadratic => HasMultiCommonQuadraticCert

@[simp]
theorem multiLevelProp_individual {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (S : Set (Matrix n n ℝ × Matrix n m ℝ)) :
    multiLevelProp .individual S = IsMultiIndividuallyStabilizable S := by
  unfold multiLevelProp; rfl

@[simp]
theorem multiLevelProp_commonGain {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (S : Set (Matrix n n ℝ × Matrix n m ℝ)) :
    multiLevelProp .commonGain S = HasMultiCommonGain S := by
  unfold multiLevelProp; rfl

@[simp]
theorem multiLevelProp_commonQuadratic {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (S : Set (Matrix n n ℝ × Matrix n m ℝ)) :
    multiLevelProp .commonQuadratic S = HasMultiCommonQuadraticCert S := by
  unfold multiLevelProp; rfl

/-- A common quadratic Lyapunov certificate implies a common stabilizing gain via Stein's
discrete-time Lyapunov characterization. -/
theorem multiHasCommonQuadraticCert_imp_multiHasCommonGain {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    {S : Set (Matrix n n ℝ × Matrix n m ℝ)} (h : HasMultiCommonQuadraticCert S) :
    HasMultiCommonGain S := by
  rcases h with ⟨K, P, hP, hlyap⟩
  refine ⟨K, fun p hp ↦ ?_⟩
  set Acl : Matrix n n ℝ := p.1 + p.2 * K
  set Q : Matrix n n ℝ := P - Acl * P * Aclᵀ
  have hQ : Q.PosDef := hlyap p hp
  have hstein : Matrix.steinLinearMap Aclᵀ P = Q := by
    rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose]
  have hAt : Aclᵀ.IsSchurStable :=
    Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr ⟨P, Q, hP, hQ, hstein⟩
  exact Matrix.isSchurStable_transpose_iff.mp hAt

/-- A common stabilizing gain implies individual stabilizability of every consistent model. -/
theorem multiHasCommonGain_imp_isMultiIndividuallyStabilizable {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    {S : Set (Matrix n n ℝ × Matrix n m ℝ)} (h : HasMultiCommonGain S) :
    IsMultiIndividuallyStabilizable S := by
  rcases h with ⟨K, hK⟩
  exact fun p hp ↦ ⟨K, hK p hp⟩

/-- Every multidimensional certification level implies level 1 (individual stabilizability). -/
theorem multiLevelProp_imp_individual {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (lvl : CertLevel) {S : Set (Matrix n n ℝ × Matrix n m ℝ)} (h : multiLevelProp lvl S) :
    IsMultiIndividuallyStabilizable S := by
  cases lvl with
  | individual => exact h
  | commonGain => exact multiHasCommonGain_imp_isMultiIndividuallyStabilizable h
  | commonQuadratic =>
    exact multiHasCommonGain_imp_isMultiIndividuallyStabilizable
      (multiHasCommonQuadraticCert_imp_multiHasCommonGain h)

/-- A multidimensional input sequence `u` is successful at level `lvl`, horizon `T`, and noise
level `eps` if `0 ≤ eps`, `‖u_k‖_∞ ≤ uBar` for `k < T`, and every spectral-norm admissible
disturbance yields a record satisfying `multiLevelProp lvl`. -/
noncomputable def IsMultiSuccessfulInput {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (lvl : CertLevel) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (uBar : ℝ) (T : ℕ)
    (u : ℕ → (m → ℝ)) (eps : ℝ) : Prop :=
  0 ≤ eps ∧ isMultiBoundedInput uBar T u ∧
    ∀ w : ℕ → (n → ℝ), isMultiAdmissibleDisturbance eps T w →
      multiLevelProp lvl (multiConsistentModels T u (multiTrajectory A B u w) eps)

theorem isMultiSuccessfulInput_def {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (lvl : CertLevel) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (uBar : ℝ) (T : ℕ)
    (u : ℕ → (m → ℝ)) (eps : ℝ) :
    IsMultiSuccessfulInput lvl A B uBar T u eps =
      (0 ≤ eps ∧ isMultiBoundedInput uBar T u ∧
        ∀ w : ℕ → (n → ℝ), isMultiAdmissibleDisturbance eps T w →
          multiLevelProp lvl (multiConsistentModels T u (multiTrajectory A B u w) eps)) := by
  unfold IsMultiSuccessfulInput; rfl

theorem isMultiSuccessfulInput_imp_individual {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    {lvl : CertLevel} {A : Matrix n n ℝ} {B : Matrix n m ℝ} {uBar : ℝ} {T : ℕ}
    {u : ℕ → (m → ℝ)} {eps : ℝ}
    (h : IsMultiSuccessfulInput lvl A B uBar T u eps) :
    IsMultiSuccessfulInput .individual A B uBar T u eps := by
  rw [isMultiSuccessfulInput_def] at h ⊢
  refine ⟨h.1, h.2.1, fun w hw ↦ ?_⟩
  rw [multiLevelProp_individual]
  exact multiLevelProp_imp_individual lvl (h.2.2 w hw)

/-- Multidimensional finite-horizon noise threshold `ε_i(T; A, B)`. -/
noncomputable def multiNoiseThreshold {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (lvl : CertLevel) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (uBar : ℝ) (T : ℕ) : ℝ :=
  sSup { eps : ℝ | ∃ u : ℕ → (m → ℝ), IsMultiSuccessfulInput lvl A B uBar T u eps }

theorem multiNoiseThreshold_def {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (lvl : CertLevel) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (uBar : ℝ) (T : ℕ) :
    multiNoiseThreshold lvl A B uBar T =
      sSup { eps : ℝ | ∃ u : ℕ → (m → ℝ), IsMultiSuccessfulInput lvl A B uBar T u eps } := by
  unfold multiNoiseThreshold; rfl

/-! ### Frobenius Matrix Norm and Frobenius Noise Thresholds -/

section FrobeniusNormHelpers

open scoped Matrix.Norms.Frobenius

/-- Frobenius norm of a real matrix `M : Matrix α β ℝ`, defined via Mathlib's canonical
`Matrix.frobeniusNormedAddCommGroup`. -/
noncomputable def frobeniusNorm {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) : ℝ :=
  ‖M‖

/-- Explicit entrywise sum-of-squares formula for `frobeniusNorm`. -/
theorem frobeniusNorm_def {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℝ) :
    frobeniusNorm M = Real.sqrt (∑ i : α, ∑ j : β, (M i j) ^ 2) := by
  change ‖M‖ = Real.sqrt (∑ i : α, ∑ j : β, (M i j) ^ 2)
  rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, ← Real.rpow_natCast]
  simp [sq_abs]

/-- Squared Frobenius norm as the sum of squared entries. -/
theorem frobeniusNorm_sq {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℝ) :
    frobeniusNorm M ^ 2 = ∑ i : α, ∑ j : β, (M i j) ^ 2 := by
  rw [frobeniusNorm_def, Real.sq_sqrt]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp]
theorem frobeniusNorm_nonneg {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℝ) :
    0 ≤ frobeniusNorm M := by
  rw [frobeniusNorm_def]
  exact Real.sqrt_nonneg _

@[simp]
theorem frobeniusNorm_zero {α β : Type*} [Fintype α] [Fintype β] :
    frobeniusNorm (0 : Matrix α β ℝ) = 0 := by
  simp [frobeniusNorm_def]

@[simp]
theorem frobeniusNorm_neg {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℝ) :
    frobeniusNorm (-M) = frobeniusNorm M := by
  simp [frobeniusNorm_def]

private lemma frobeniusNorm_mul_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (A : Matrix α β ℝ) (B : Matrix β γ ℝ) :
    frobeniusNorm (A * B) ≤ frobeniusNorm A * frobeniusNorm B :=
  Matrix.frobenius_norm_mul A B

end FrobeniusNormHelpers

/-- Multidimensional Frobenius-norm disturbance budget `0 ≤ eps` and
`‖[w_0 ... w_{T-1}]‖_F ≤ eps * √T`. -/
noncomputable def isMultiFrobeniusAdmissibleDisturbance {n : Type*} [Fintype n]
    (eps : ℝ) (T : ℕ) (w : ℕ → (n → ℝ)) : Prop :=
  0 ≤ eps ∧ frobeniusNorm (recordMatrix T w) ≤ eps * Real.sqrt T

theorem isMultiFrobeniusAdmissibleDisturbance_def {n : Type*} [Fintype n]
    (eps : ℝ) (T : ℕ) (w : ℕ → (n → ℝ)) :
    isMultiFrobeniusAdmissibleDisturbance eps T w =
      (0 ≤ eps ∧ frobeniusNorm (recordMatrix T w) ≤ eps * Real.sqrt T) := by
  unfold isMultiFrobeniusAdmissibleDisturbance; rfl

theorem isMultiFrobeniusAdmissibleDisturbance_zero {n : Type*} [Fintype n]
    {eps : ℝ} (heps : 0 ≤ eps) (T : ℕ) :
    isMultiFrobeniusAdmissibleDisturbance eps T (fun _ ↦ (0 : n → ℝ)) := by
  refine (isMultiFrobeniusAdmissibleDisturbance_def eps T _).mpr ⟨heps, ?_⟩
  have hzero : recordMatrix T (fun _ : ℕ ↦ (0 : n → ℝ)) = 0 := by ext; simp
  rw [hzero, frobeniusNorm_zero]
  exact mul_nonneg heps (Real.sqrt_nonneg T)

/-- Set of real matrix pairs `(A', B') ∈ ℝ^{n × n} × ℝ^{n × m}` consistent with the recorded
trajectory `(u, x)` under Frobenius-norm residual radius `eps * √T`. -/
noncomputable def multiFrobeniusConsistentModels {n m : Type*} [Fintype n] [Fintype m]
    (T : ℕ) (u : ℕ → (m → ℝ)) (x : ℕ → (n → ℝ)) (eps : ℝ) :
    Set (Matrix n n ℝ × Matrix n m ℝ) :=
  { p | frobeniusNorm
      (recordMatrix T (fun k ↦ x (k + 1) - p.1 *ᵥ x k - p.2 *ᵥ u k)) ≤
        eps * Real.sqrt T }

theorem multiFrobeniusConsistentModels_def {n m : Type*} [Fintype n] [Fintype m]
    (T : ℕ) (u : ℕ → (m → ℝ)) (x : ℕ → (n → ℝ)) (eps : ℝ) :
    multiFrobeniusConsistentModels T u x eps =
      { p | frobeniusNorm
          (recordMatrix T (fun k ↦ x (k + 1) - p.1 *ᵥ x k - p.2 *ᵥ u k)) ≤
            eps * Real.sqrt T } := by
  unfold multiFrobeniusConsistentModels; rfl

@[simp]
theorem mem_multiFrobeniusConsistentModels_iff {n m : Type*} [Fintype n] [Fintype m]
    (T : ℕ) (u : ℕ → (m → ℝ)) (x : ℕ → (n → ℝ)) (eps : ℝ)
    (p : Matrix n n ℝ × Matrix n m ℝ) :
    p ∈ multiFrobeniusConsistentModels T u x eps ↔
      frobeniusNorm
        (recordMatrix T (fun k ↦ x (k + 1) - p.1 *ᵥ x k - p.2 *ᵥ u k)) ≤
          eps * Real.sqrt T := by
  unfold multiFrobeniusConsistentModels; rfl

/-- A multidimensional input sequence `u` is Frobenius-successful at level `lvl`, horizon `T`,
and noise level `eps` if `0 ≤ eps`, `‖u_k‖_∞ ≤ uBar` for `k < T`, and every Frobenius-norm
admissible disturbance yields a record satisfying `multiLevelProp lvl`. -/
noncomputable def IsMultiFrobeniusSuccessfulInput {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    (lvl : CertLevel) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (uBar : ℝ) (T : ℕ)
    (u : ℕ → (m → ℝ)) (eps : ℝ) : Prop :=
  0 ≤ eps ∧ isMultiBoundedInput uBar T u ∧
    ∀ w : ℕ → (n → ℝ), isMultiFrobeniusAdmissibleDisturbance eps T w →
      multiLevelProp lvl (multiFrobeniusConsistentModels T u (multiTrajectory A B u w) eps)

theorem isMultiFrobeniusSuccessfulInput_def {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    (lvl : CertLevel) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (uBar : ℝ) (T : ℕ)
    (u : ℕ → (m → ℝ)) (eps : ℝ) :
    IsMultiFrobeniusSuccessfulInput lvl A B uBar T u eps =
      (0 ≤ eps ∧ isMultiBoundedInput uBar T u ∧
        ∀ w : ℕ → (n → ℝ), isMultiFrobeniusAdmissibleDisturbance eps T w →
          multiLevelProp lvl
            (multiFrobeniusConsistentModels T u (multiTrajectory A B u w) eps)) := by
  unfold IsMultiFrobeniusSuccessfulInput; rfl

theorem isMultiFrobeniusSuccessfulInput_imp_individual {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    {lvl : CertLevel} {A : Matrix n n ℝ} {B : Matrix n m ℝ} {uBar : ℝ} {T : ℕ}
    {u : ℕ → (m → ℝ)} {eps : ℝ}
    (h : IsMultiFrobeniusSuccessfulInput lvl A B uBar T u eps) :
    IsMultiFrobeniusSuccessfulInput .individual A B uBar T u eps := by
  rw [isMultiFrobeniusSuccessfulInput_def] at h ⊢
  refine ⟨h.1, h.2.1, fun w hw ↦ ?_⟩
  rw [multiLevelProp_individual]
  exact multiLevelProp_imp_individual lvl (h.2.2 w hw)

/-- Multidimensional finite-horizon Frobenius noise threshold `ε_{F,i}(T; A, B)`. -/
noncomputable def multiFrobeniusNoiseThreshold {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    (lvl : CertLevel) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (uBar : ℝ) (T : ℕ) : ℝ :=
  sSup { eps : ℝ | ∃ u : ℕ → (m → ℝ), IsMultiFrobeniusSuccessfulInput lvl A B uBar T u eps }

theorem multiFrobeniusNoiseThreshold_def {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    (lvl : CertLevel) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (uBar : ℝ) (T : ℕ) :
    multiFrobeniusNoiseThreshold lvl A B uBar T =
      sSup { eps : ℝ | ∃ u : ℕ → (m → ℝ),
        IsMultiFrobeniusSuccessfulInput lvl A B uBar T u eps } := by
  unfold multiFrobeniusNoiseThreshold; rfl

/-! ### Rank-One Mode Projection and Corollary 1 (`\label{cor:real-mode}`) -/

/-- **Rank-one spectral norm identity**: for a unit vector `ℓ ∈ ℝ^n` (`∑ i, ℓ_i^2 = 1`) and any
scalar sequence `r`, the rank-one record matrix `[r_0 ℓ ... r_{T-1} ℓ]` has spectral norm
`‖(r_0, ..., r_{T-1})‖₂`. -/
theorem l2OpNorm_recordMatrix_smul_unit {n : Type*} [Fintype n]
    {ℓ : n → ℝ} (hℓ : ∑ i : n, (ℓ i) ^ 2 = 1) (T : ℕ) (r : ℕ → ℝ) :
    Matrix.l2OpNorm (recordMatrix T (fun k ↦ (r k) • ℓ)) = l2Norm T r := by
  set M : Matrix n (Fin T) ℝ := recordMatrix T (fun k ↦ (r k) • ℓ)
  let er : EuclideanSpace ℝ (Fin T) := (WithLp.equiv 2 (Fin T → ℝ)).symm (fun k : Fin T ↦ r k.1)
  have her_norm : ‖er‖ = l2Norm T r := (l2Norm_eq_euclideanNorm T r).symm
  have happly : ∀ v : EuclideanSpace ℝ (Fin T),
      ‖Matrix.toEuclideanRectCLM M v‖ = |@inner ℝ _ _ er v| := by
    intro v
    have hinner_eq : @inner ℝ _ _ er v = ∑ k : Fin T, r k.1 * v.ofLp k := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      dsimp [er, WithLp.equiv]; simp [mul_comm]
    rw [hinner_eq]
    have hsq : ‖Matrix.toEuclideanRectCLM M v‖ ^ 2 = (∑ k : Fin T, r k.1 * v.ofLp k) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hcoord : ∀ i : n, ‖(Matrix.toEuclideanRectCLM M v).ofLp i‖ ^ 2 =
          (∑ k : Fin T, r k.1 * v.ofLp k) ^ 2 * (ℓ i) ^ 2 := by
        intro i
        rw [Real.norm_eq_abs, sq_abs]
        have hi : (Matrix.toEuclideanRectCLM M v).ofLp i =
            (∑ k : Fin T, r k.1 * v.ofLp k) * ℓ i := by
          change (M *ᵥ v.ofLp) i = _
          simp only [M, Matrix.mulVec, dotProduct, recordMatrix_apply, Pi.smul_apply,
            smul_eq_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hi]; ring
      simp_rw [hcoord, ← Finset.mul_sum, hℓ, mul_one]
    have h1 : ‖Matrix.toEuclideanRectCLM M v‖ ^ 2 = |∑ k : Fin T, r k.1 * v.ofLp k| ^ 2 := by
      rw [hsq, sq_abs]
    nlinarith [norm_nonneg (Matrix.toEuclideanRectCLM M v),
      abs_nonneg (∑ k : Fin T, r k.1 * v.ofLp k)]
  rw [Matrix.l2OpNorm_def]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (l2Norm_nonneg T r) fun v ↦ ?_
    rw [happly v, ← her_norm]; exact abs_real_inner_le_norm er v
  · by_cases hr0 : l2Norm T r = 0
    · rw [hr0]; exact norm_nonneg _
    · have hr_pos : 0 < l2Norm T r := lt_of_le_of_ne (l2Norm_nonneg T r) (Ne.symm hr0)
      have hle := (Matrix.toEuclideanRectCLM M).le_opNorm er
      rw [happly er, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), her_norm] at hle
      rw [sq] at hle
      exact le_of_mul_le_mul_right hle hr_pos

/-- **Rank-one Frobenius norm identity**: for a unit vector `ℓ ∈ ℝ^n` (`∑ i, ℓ_i^2 = 1`) and any
scalar sequence `r`, the rank-one record matrix `[r_0 ℓ ... r_{T-1} ℓ]` has Frobenius norm
`‖(r_0, ..., r_{T-1})‖₂`. -/
theorem frobeniusNorm_recordMatrix_smul_unit {n : Type*} [Fintype n]
    {ℓ : n → ℝ} (hℓ : ∑ i : n, (ℓ i) ^ 2 = 1) (T : ℕ) (r : ℕ → ℝ) :
    frobeniusNorm (recordMatrix T (fun k ↦ (r k) • ℓ)) = l2Norm T r := by
  have hsq : frobeniusNorm (recordMatrix T (fun k ↦ (r k) • ℓ)) ^ 2 = l2Norm T r ^ 2 := by
    rw [frobeniusNorm_sq, l2Norm_sq, l2NormSq_def]
    simp only [recordMatrix_apply, Pi.smul_apply, smul_eq_mul]
    calc
      ∑ i : n, ∑ k : Fin T, (r k.1 * ℓ i) ^ 2
          = ∑ i : n, (∑ k : Fin T, (r k.1) ^ 2) * (ℓ i) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (∑ k : Fin T, (r k.1) ^ 2) * ∑ i : n, (ℓ i) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = ∑ k : Fin T, (r k.1) ^ 2 := by rw [hℓ, mul_one]
      _ = ∑ k ∈ Finset.range T, (r k) ^ 2 := Fin.sum_univ_eq_sum_range (fun k ↦ (r k) ^ 2) T
  nlinarith [frobeniusNorm_nonneg (recordMatrix T (fun k ↦ (r k) • ℓ)), l2Norm_nonneg T r]

private def rankOneProj {n : Type*} (ℓ : n → ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ ℓ i * ℓ j

private lemma vecMul_rankOneProj {n : Type*} [Fintype n]
    {ℓ : n → ℝ} (hℓ : ∑ i : n, (ℓ i) ^ 2 = 1) :
    ℓ ᵥ* rankOneProj ℓ = ℓ := by
  ext j
  simp only [Matrix.vecMul, dotProduct, rankOneProj, Matrix.of_apply]
  have h1 : (∑ i : n, ℓ i * (ℓ i * ℓ j)) = (∑ i : n, (ℓ i) ^ 2) * ℓ j := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, hℓ, one_mul]

private lemma rankOneProj_mulVec {n : Type*} [Fintype n] (ℓ x : n → ℝ) :
    rankOneProj ℓ *ᵥ x = (ℓ ⬝ᵥ x) • ℓ := by
  ext i
  simp only [Matrix.mulVec, dotProduct, rankOneProj, Matrix.of_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma not_isSchurStable_rankOne_obstruction {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {ℓ : n → ℝ} {a σ : ℝ}
    (hℓ : ∑ i : n, (ℓ i) ^ 2 = 1) (hℓA : ℓ ᵥ* A = a • ℓ) (hσ : |σ| = 1)
    (K : Matrix m n ℝ) :
    ¬ ((A + (σ - a) • rankOneProj ℓ) + ((1 - rankOneProj ℓ) * B) * K).IsSchurStable := by
  set P : Matrix n n ℝ := rankOneProj ℓ
  set A' : Matrix n n ℝ := A + (σ - a) • P
  set B' : Matrix n m ℝ := (1 - P) * B
  set Acl : Matrix n n ℝ := A' + B' * K
  have hℓP : ℓ ᵥ* P = ℓ := vecMul_rankOneProj hℓ
  have hℓA' : ℓ ᵥ* A' = σ • ℓ := by
    ext j
    simp only [A', Matrix.vecMul, dotProduct, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Pi.smul_apply]
    have hA_j := congr_fun hℓA j
    have hP_j := congr_fun hℓP j
    simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at hA_j hP_j
    simp only [mul_add, Finset.sum_add_distrib]
    have h1 : (∑ i : n, ℓ i * ((σ - a) * P i j)) = (σ - a) * ∑ i : n, ℓ i * P i j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1, hA_j, hP_j]; ring
  have hℓB' : ℓ ᵥ* B' = 0 := by
    ext k
    simp only [B', Matrix.vecMul, dotProduct, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.one_apply, Pi.zero_apply]
    have hP_j : ∀ j : n, ∑ i : n, ℓ i * P i j = ℓ j := fun j ↦ congr_fun hℓP j
    calc
      ∑ i : n, ℓ i * ∑ j : n, ((if i = j then (1 : ℝ) else 0) - P i j) * B j k
          = ∑ j : n, (∑ i : n, ℓ i * ((if i = j then (1 : ℝ) else 0) - P i j)) * B j k := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ j : n, (ℓ j - ℓ j) * B j k := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
                Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
              rw [hP_j j]
      _ = 0 := by simp
  have hℓAcl : ℓ ᵥ* Acl = σ • ℓ := by
    ext j
    have hA'_j := congr_fun hℓA' j
    have hB'_k : ∀ k : m, ∑ i : n, ℓ i * B' i k = 0 := fun k ↦ congr_fun hℓB' k
    simp only [Acl, Matrix.vecMul, dotProduct, Matrix.add_apply, Matrix.mul_apply,
      Pi.smul_apply, smul_eq_mul] at hA'_j ⊢
    simp only [mul_add, Finset.sum_add_distrib]
    have hBK0 : (∑ i : n, ℓ i * ∑ k : m, B' i k * K k j) = 0 := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk : (∑ i : n, ℓ i * (B' i k * K k j)) = (∑ i : n, ℓ i * B' i k) * K k j := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hk, hB'_k k, zero_mul]
    rw [hA'_j, hBK0, add_zero]
  have hpow : ∀ k : ℕ, ℓ ᵥ* (Acl ^ k) = (σ ^ k) • ℓ := by
    intro k
    induction k with
    | zero => ext j; simp [Matrix.vecMul, dotProduct, Matrix.one_apply]
    | succ k ih =>
      rw [pow_succ']; ext j
      have ih_i : ∀ i : n, ∑ r : n, ℓ r * (Acl ^ k) r i = σ ^ k * ℓ i := fun i ↦ congr_fun ih i
      have hAcl_j := congr_fun hℓAcl j
      simp only [Matrix.vecMul, dotProduct, Matrix.mul_apply, Pi.smul_apply, smul_eq_mul]
        at hAcl_j ⊢
      calc
        ∑ r : n, ℓ r * ∑ i : n, Acl r i * (Acl ^ k) i j
            = ∑ i : n, (∑ r : n, ℓ r * Acl r i) * (Acl ^ k) i j := by
                simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ by ring
        _ = ∑ i : n, (σ * ℓ i) * (Acl ^ k) i j := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                have hAcl_i := congr_fun hℓAcl i
                simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at hAcl_i
                rw [hAcl_i]
        _ = σ * ∑ i : n, ℓ i * (Acl ^ k) i j := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = σ * (σ ^ k * ℓ j) := by rw [ih_i j]
        _ = σ ^ (k + 1) * ℓ j := by rw [pow_succ']; ring
  intro hstab
  rw [Matrix.isSchurStable_iff] at hstab
  have hℓ_ne : ∃ i₀ : n, ℓ i₀ ≠ 0 := by
    by_contra hall; push Not at hall; simp [hall] at hℓ
  obtain ⟨i₀, hi₀⟩ := hℓ_ne
  have hlim_vec : Filter.Tendsto (fun k : ℕ ↦ (ℓ ᵥ* (Acl ^ k)) i₀) Filter.atTop (nhds 0) := by
    have hsum : Filter.Tendsto (fun k : ℕ ↦ ∑ r : n, ℓ r * (Acl ^ k) r i₀)
        Filter.atTop (nhds (∑ r : n, ℓ r * (0 : ℝ))) := by
      induction (Finset.univ : Finset n) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ihs =>
        simp only [Finset.sum_insert ha]
        exact (tendsto_const_nhds.mul
          ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hstab) a)) i₀)).add ihs
    simpa [Matrix.vecMul, dotProduct] using hsum
  have hlim_pow : Filter.Tendsto (fun k : ℕ ↦ σ ^ k) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun k : ℕ ↦ (σ ^ k) * ℓ i₀) Filter.atTop (nhds 0) := by
      simpa [hpow] using hlim_vec
    simpa [hi₀] using h1.mul_const (ℓ i₀)⁻¹
  have hlim_abs : Filter.Tendsto (fun k : ℕ ↦ |σ ^ k|) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, abs_zero] using
      (continuous_abs.tendsto (0 : ℝ)).comp hlim_pow
  have hconst : (fun k : ℕ ↦ |σ ^ k|) = fun _ ↦ (1 : ℝ) := by
    ext k; rw [abs_pow, hσ, one_pow]
  rw [hconst] at hlim_abs
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim_abs)

private lemma dotProduct_multiTrajectory_smul_mode {n m : Type*} [Fintype n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {ℓ : n → ℝ} {a : ℝ}
    (hℓ : ∑ i : n, (ℓ i) ^ 2 = 1) (hℓA : ℓ ᵥ* A = a • ℓ)
    (u : ℕ → (m → ℝ)) (wScal : ℕ → ℝ) (k : ℕ) :
    ℓ ⬝ᵥ multiTrajectory A B u (fun j ↦ (wScal j) • ℓ) k =
      scalarTrajectory a 1 (fun j ↦ (ℓ ᵥ* B) ⬝ᵥ u j) wScal k := by
  have hℓℓ : ℓ ⬝ᵥ ℓ = 1 := by simpa [dotProduct, sq] using hℓ
  induction k with
  | zero => simp
  | succ k ih =>
    rw [multiTrajectory_succ, scalarTrajectory_succ, dotProduct_add, dotProduct_add,
      Matrix.dotProduct_mulVec, hℓA, smul_dotProduct, smul_eq_mul, ih,
      Matrix.dotProduct_mulVec, dotProduct_smul, smul_eq_mul, hℓℓ]
    ring

private lemma residual_rankOne_obstruction {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {ℓ : n → ℝ} {a σ : ℝ}
    (hℓ : ∑ i : n, (ℓ i) ^ 2 = 1) (hℓA : ℓ ᵥ* A = a • ℓ)
    (u : ℕ → (m → ℝ)) (wScal : ℕ → ℝ) (k : ℕ) :
    let x := multiTrajectory A B u (fun j ↦ (wScal j) • ℓ)
    let A' := A + (σ - a) • rankOneProj ℓ
    let B' := (1 - rankOneProj ℓ) * B
    x (k + 1) - A' *ᵥ x k - B' *ᵥ u k =
      (ℓ ⬝ᵥ x (k + 1) - σ * (ℓ ⬝ᵥ x k)) • ℓ := by
  dsimp only
  set x := multiTrajectory A B u (fun j ↦ (wScal j) • ℓ)
  set P := rankOneProj ℓ
  have hx_succ : ℓ ⬝ᵥ x (k + 1) =
      a * (ℓ ⬝ᵥ x k) + (ℓ ᵥ* B) ⬝ᵥ u k + wScal k := by
    rw [dotProduct_multiTrajectory_smul_mode hℓ hℓA, scalarTrajectory_succ,
      dotProduct_multiTrajectory_smul_mode hℓ hℓA]
    ring
  have hA'x : (A + (σ - a) • P) *ᵥ x k = A *ᵥ x k + ((σ - a) * (ℓ ⬝ᵥ x k)) • ℓ := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, rankOneProj_mulVec, smul_smul]
  have hB'u : ((1 - P) * B) *ᵥ u k = B *ᵥ u k - ((ℓ ᵥ* B) ⬝ᵥ u k) • ℓ := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
      rankOneProj_mulVec, Matrix.dotProduct_mulVec]
  ext i
  have hxi : x (k + 1) i = (A *ᵥ x k) i + (B *ᵥ u k) i + wScal k * ℓ i := by
    simp [x, multiTrajectory_succ]
  rw [hA'x, hB'u]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hxi, hx_succ]
  ring

private lemma not_isSuccessful_real_mode_eventually_of_norm {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    (matNorm : ∀ {k : ℕ}, Matrix n (Fin k) ℝ → ℝ)
    (hmat0 : ∀ k : ℕ, matNorm (0 : Matrix n (Fin k) ℝ) = 0)
    (hmat_rank1 : ∀ {ℓ : n → ℝ}, ∑ i : n, (ℓ i) ^ 2 = 1 →
      ∀ (k : ℕ) (r : ℕ → ℝ), matNorm (recordMatrix k (fun j ↦ (r j) • ℓ)) = l2Norm k r)
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {uBar eps a : ℝ} {ℓ : n → ℝ}
    (hℓ : ∑ i : n, (ℓ i) ^ 2 = 1) (hℓA : ℓ ᵥ* A = a • ℓ) (huBar : 0 < uBar)
    (heps : uBar * (∑ j : m, |(ℓ ᵥ* B) j|) / (1 + Real.sqrt ((1 + a ^ 2) / 2)) < eps) :
    ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ T : ℕ, T₀ ≤ T → ∀ u : ℕ → (m → ℝ),
      ¬ (0 ≤ eps ∧ isMultiBoundedInput uBar T u ∧
        ∀ w : ℕ → (n → ℝ), (0 ≤ eps ∧ matNorm (recordMatrix T w) ≤ eps * Real.sqrt T) →
          IsMultiIndividuallyStabilizable
            { p : Matrix n n ℝ × Matrix n m ℝ |
              matNorm (recordMatrix T (fun k ↦
                multiTrajectory A B u w (k + 1) - p.1 *ᵥ multiTrajectory A B u w k -
                  p.2 *ᵥ u k)) ≤ eps * Real.sqrt T }) := by
  set βℓ : ℝ := uBar * ∑ j : m, |(ℓ ᵥ* B) j|
  have hβℓ_nonneg : 0 ≤ βℓ := mul_nonneg huBar.le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have heps_pos : 0 < eps := lt_of_le_of_lt (by positivity) heps
  have hu_bound : ∀ {T : ℕ} {u : ℕ → (m → ℝ)}, isMultiBoundedInput uBar T u →
      ∀ k < T, |(ℓ ᵥ* B) ⬝ᵥ u k| ≤ βℓ := by
    intro T u hub k hk
    simp only [dotProduct, βℓ]
    calc
      |∑ j : m, (ℓ ᵥ* B) j * u k j| ≤ ∑ j : m, |(ℓ ᵥ* B) j * u k j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : m, |(ℓ ᵥ* B) j| * |u k j| := by simp [abs_mul]
      _ ≤ ∑ j : m, |(ℓ ᵥ* B) j| * uBar :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left ((isMultiBoundedInput_def uBar T u).mp hub k hk j)
              (abs_nonneg _)
      _ = uBar * ∑ j : m, |(ℓ ᵥ* B) j| := by rw [← Finset.sum_mul, mul_comm]
  by_cases hβ0 : βℓ = 0
  · refine ⟨1, le_rfl, fun T _ u ⟨heps0, hub, hcert⟩ ↦ ?_⟩
    let w : ℕ → (n → ℝ) := fun _ ↦ 0
    have hw_adm : 0 ≤ eps ∧ matNorm (recordMatrix T w) ≤ eps * Real.sqrt T := by
      refine ⟨heps0, ?_⟩
      have hzero : recordMatrix T w = 0 := by ext; simp [w]
      rw [hzero, hmat0 T]
      exact mul_nonneg heps0 (Real.sqrt_nonneg T)
    let A' : Matrix n n ℝ := A + (1 - a) • rankOneProj ℓ
    let B' : Matrix n m ℝ := (1 - rankOneProj ℓ) * B
    have hu_scal0 : ∀ k < T, (ℓ ᵥ* B) ⬝ᵥ u k = 0 := fun k hk ↦
      abs_nonpos_iff.mp (hβ0 ▸ hu_bound hub k hk)
    have hres_zero : ∀ k < T,
        multiTrajectory A B u w (k + 1) - A' *ᵥ multiTrajectory A B u w k - B' *ᵥ u k = 0 := by
      intro k hk
      have hw_eq : w = fun j ↦ ((0 : ℝ)) • ℓ := by ext j i; simp [w]
      rw [hw_eq]
      have hres := residual_rankOne_obstruction (B := B) (σ := 1) hℓ hℓA u (fun _ ↦ 0) k
      dsimp only at hres
      rw [hres]
      have htraj0 : ∀ r ≤ T,
          ℓ ⬝ᵥ multiTrajectory A B u (fun j ↦ ((0 : ℝ)) • ℓ) r = 0 := by
        intro r hr
        rw [dotProduct_multiTrajectory_smul_mode hℓ hℓA]
        induction r with
        | zero => simp
        | succ r ih =>
          rw [scalarTrajectory_succ, ih (Nat.le_of_succ_le hr), hu_scal0 r hr]; ring
      rw [htraj0 (k + 1) hk, htraj0 k (Nat.le_of_succ_le hk)]; simp
    have hcons : matNorm (recordMatrix T (fun k ↦ multiTrajectory A B u w (k + 1) -
        A' *ᵥ multiTrajectory A B u w k - B' *ᵥ u k)) ≤ eps * Real.sqrt T := by
      have hmat_zero : recordMatrix T (fun k ↦ multiTrajectory A B u w (k + 1) -
          A' *ᵥ multiTrajectory A B u w k - B' *ᵥ u k) = 0 := by
        ext i k; exact congr_fun (hres_zero k.1 k.2) i
      rw [hmat_zero, hmat0 T]
      exact mul_nonneg heps0 (Real.sqrt_nonneg T)
    obtain ⟨K, hK⟩ := hcert w hw_adm (A', B') hcons
    exact not_isSchurStable_rankOne_obstruction hℓ hℓA (by norm_num) K hK
  · have hβ_pos : 0 < βℓ := lt_of_le_of_ne hβℓ_nonneg (Ne.symm hβ0)
    have hdelta : (1 + Real.sqrt ((1 + a ^ 2) / 2))⁻¹ < eps / βℓ := by
      rw [inv_eq_one_div, div_lt_div_iff₀ (by positivity) hβ_pos]
      rw [div_lt_iff₀ (by positivity)] at heps
      dsimp [βℓ] at heps ⊢; linarith
    obtain ⟨T₀, hT₀, hobs⟩ := exists_normalized_longHorizon_obstruction a (eps / βℓ) hdelta
    refine ⟨T₀, hT₀, fun T hT u ⟨heps0, hub, hcert⟩ ↦ ?_⟩
    let q : ℕ → ℝ := fun k ↦ ((ℓ ᵥ* B) ⬝ᵥ u k) / βℓ
    have hqb : isBoundedInput 1 T q := by
      rw [isBoundedInput_def]
      intro k hk
      rw [Finset.mem_range] at hk
      dsimp [q]
      rw [abs_div, abs_of_pos hβ_pos, div_le_one hβ_pos]
      exact hu_bound hub k hk
    obtain ⟨v, σ, _, hσ_abs, hv_norm, hres_norm⟩ := hobs T hT q hqb
    let wScal : ℕ → ℝ := fun k ↦ βℓ * v k
    let w : ℕ → (n → ℝ) := fun k ↦ (wScal k) • ℓ
    have hw_adm : 0 ≤ eps ∧ matNorm (recordMatrix T w) ≤ eps * Real.sqrt T := by
      refine ⟨heps0, ?_⟩
      rw [hmat_rank1 hℓ T wScal, l2Norm_smul, abs_of_pos hβ_pos]
      calc
        βℓ * l2Norm T v ≤ βℓ * ((eps / βℓ) * Real.sqrt T) :=
          mul_le_mul_of_nonneg_left hv_norm hβ_pos.le
        _ = eps * Real.sqrt T := by field_simp [hβ_pos.ne']
    let A' : Matrix n n ℝ := A + (σ - a) • rankOneProj ℓ
    let B' : Matrix n m ℝ := (1 - rankOneProj ℓ) * B
    have hcons : matNorm (recordMatrix T (fun k ↦ multiTrajectory A B u w (k + 1) -
        A' *ᵥ multiTrajectory A B u w k - B' *ᵥ u k)) ≤ eps * Real.sqrt T := by
      have hres_mat : recordMatrix T (fun k ↦ multiTrajectory A B u w (k + 1) -
          A' *ᵥ multiTrajectory A B u w k - B' *ᵥ u k) =
          recordMatrix T (fun k ↦ (ℓ ⬝ᵥ multiTrajectory A B u w (k + 1) -
            σ * (ℓ ⬝ᵥ multiTrajectory A B u w k)) • ℓ) := by
        ext i k
        have hk := residual_rankOne_obstruction (B := B) (σ := σ) hℓ hℓA u wScal k.1
        dsimp only at hk
        simpa [w, A', B'] using congr_fun hk i
      rw [hres_mat, hmat_rank1 hℓ]
      have htraj_scale : ∀ r : ℕ,
          ℓ ⬝ᵥ multiTrajectory A B u w r = βℓ * scalarTrajectory a 1 q v r := by
        intro r
        dsimp [w]
        rw [dotProduct_multiTrajectory_smul_mode hℓ hℓA]
        induction r with
        | zero => simp
        | succ r ih =>
          rw [scalarTrajectory_succ, scalarTrajectory_succ, ih]
          have hq_r : (ℓ ᵥ* B) ⬝ᵥ u r = βℓ * q r := by
            dsimp [q]; field_simp [hβ_pos.ne']
          dsimp [wScal]; rw [hq_r]; ring
      have hdiff_scale : l2Norm T (fun k ↦ ℓ ⬝ᵥ multiTrajectory A B u w (k + 1) -
          σ * (ℓ ⬝ᵥ multiTrajectory A B u w k)) =
          βℓ * l2Norm T (fun k ↦ scalarTrajectory a 1 q v (k + 1) -
            σ * scalarTrajectory a 1 q v k) := by
        rw [← abs_of_pos hβ_pos, ← l2Norm_smul]
        congr 1; ext k; rw [htraj_scale (k + 1), htraj_scale k]; ring
      rw [hdiff_scale]
      calc
        βℓ * l2Norm T (fun k ↦ scalarTrajectory a 1 q v (k + 1) -
            σ * scalarTrajectory a 1 q v k)
            ≤ βℓ * ((eps / βℓ) * Real.sqrt T) :=
              mul_le_mul_of_nonneg_left hres_norm hβ_pos.le
        _ = eps * Real.sqrt T := by field_simp [hβ_pos.ne']
    obtain ⟨K, hK⟩ := hcert w hw_adm (A', B') hcons
    exact not_isSchurStable_rankOne_obstruction hℓ hℓA hσ_abs K hK

/-- **Real-mode impossibility for sufficiently long horizons** (spectral norm): if `ℓ ᵥ* A = a • ℓ`
with `‖ℓ‖₂ = 1`, `0 < uBar`, and `ε > uBar * ‖ℓ ᵥ* B‖₁ / (1 + √((1 + a²)/2))`, then there exists
`T₀ ≥ 1` such that for all `T ≥ T₀`, every bounded input `u`, and every certification level
`lvl ∈ {1, 2, 3}`, `¬ IsMultiSuccessfulInput lvl A B uBar T u ε`. -/
theorem not_isMultiSuccessfulInput_real_mode_eventually {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {uBar eps a : ℝ} {ℓ : n → ℝ}
    (hℓ : ∑ i : n, (ℓ i) ^ 2 = 1) (hℓA : ℓ ᵥ* A = a • ℓ) (huBar : 0 < uBar)
    (heps : uBar * (∑ j : m, |(ℓ ᵥ* B) j|) / (1 + Real.sqrt ((1 + a ^ 2) / 2)) < eps) :
    ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ T : ℕ, T₀ ≤ T → ∀ (u : ℕ → (m → ℝ)) (lvl : CertLevel),
      ¬ IsMultiSuccessfulInput lvl A B uBar T u eps := by
  obtain ⟨T₀, hT₀, hfail⟩ := not_isSuccessful_real_mode_eventually_of_norm
    (fun {k} M ↦ Matrix.l2OpNorm M) (fun _ ↦ Matrix.l2OpNorm_zero)
    (fun hℓ' k r ↦ l2OpNorm_recordMatrix_smul_unit hℓ' k r) hℓ hℓA huBar heps
  refine ⟨T₀, hT₀, fun T hT u lvl hsucc ↦ ?_⟩
  have hsucc1 := isMultiSuccessfulInput_imp_individual hsucc
  rw [isMultiSuccessfulInput_def] at hsucc1
  exact hfail T hT u hsucc1

/-- **Real-mode impossibility for sufficiently long horizons** (Frobenius norm): if
`ℓ ᵥ* A = a • ℓ` with `‖ℓ‖₂ = 1`, `0 < uBar`, and
`ε > uBar * ‖ℓ ᵥ* B‖₁ / (1 + √((1 + a²)/2))`, then there exists `T₀ ≥ 1` such that for all
`T ≥ T₀`, every bounded input `u`, and every certification level `lvl ∈ {1, 2, 3}`,
`¬ IsMultiFrobeniusSuccessfulInput lvl A B uBar T u ε`. -/
theorem not_isMultiFrobeniusSuccessfulInput_real_mode_eventually {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {uBar eps a : ℝ} {ℓ : n → ℝ}
    (hℓ : ∑ i : n, (ℓ i) ^ 2 = 1) (hℓA : ℓ ᵥ* A = a • ℓ) (huBar : 0 < uBar)
    (heps : uBar * (∑ j : m, |(ℓ ᵥ* B) j|) / (1 + Real.sqrt ((1 + a ^ 2) / 2)) < eps) :
    ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ T : ℕ, T₀ ≤ T → ∀ (u : ℕ → (m → ℝ)) (lvl : CertLevel),
      ¬ IsMultiFrobeniusSuccessfulInput lvl A B uBar T u eps := by
  obtain ⟨T₀, hT₀, hfail⟩ := not_isSuccessful_real_mode_eventually_of_norm
    (fun {k} M ↦ frobeniusNorm M) (fun _ ↦ frobeniusNorm_zero)
    (fun hℓ' k r ↦ frobeniusNorm_recordMatrix_smul_unit hℓ' k r) hℓ hℓA huBar heps
  refine ⟨T₀, hT₀, fun T hT u lvl hsucc ↦ ?_⟩
  have hsucc1 := isMultiFrobeniusSuccessfulInput_imp_individual hsucc
  rw [isMultiFrobeniusSuccessfulInput_def] at hsucc1
  exact hfail T hT u hsucc1

private lemma multiLevelProp_mono {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (lvl : CertLevel) {S₁ S₂ : Set (Matrix n n ℝ × Matrix n m ℝ)} (hsub : S₁ ⊆ S₂)
    (h : multiLevelProp lvl S₂) : multiLevelProp lvl S₁ := by
  cases lvl with
  | individual => exact fun p hp ↦ h p (hsub hp)
  | commonGain => rcases h with ⟨K, hK⟩; exact ⟨K, fun p hp ↦ hK p (hsub hp)⟩
  | commonQuadratic =>
    rcases h with ⟨K, P, hP, hKP⟩
    exact ⟨K, P, hP, fun p hp ↦ hKP p (hsub hp)⟩

/-- Finite-horizon upper bound for Corollary 1 (`\label{cor:real-mode}`, spectral norm): for
every `ε > uBar * ‖ℓ ᵥ* B‖₁ / (1 + √((1 + a²)/2))`, `ε_i(T; A, B) ≤ ε` for all sufficiently
large `T` and every `i ∈ {1, 2, 3}`. -/
theorem multiNoiseThreshold_real_mode_eventually_le {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    (lvl : CertLevel) {A : Matrix n n ℝ} {B : Matrix n m ℝ} {uBar eps a : ℝ} {ℓ : n → ℝ}
    (hℓ : ∑ i : n, (ℓ i) ^ 2 = 1) (hℓA : ℓ ᵥ* A = a • ℓ) (huBar : 0 < uBar)
    (heps : uBar * (∑ j : m, |(ℓ ᵥ* B) j|) / (1 + Real.sqrt ((1 + a ^ 2) / 2)) < eps) :
    ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ T : ℕ, T₀ ≤ T → multiNoiseThreshold lvl A B uBar T ≤ eps := by
  obtain ⟨T₀, hT₀, hfail⟩ :=
    not_isMultiSuccessfulInput_real_mode_eventually hℓ hℓA huBar heps
  refine ⟨T₀, hT₀, fun T hT ↦ ?_⟩
  rw [multiNoiseThreshold_def]
  have hβℓ_nonneg : 0 ≤ uBar * ∑ j : m, |(ℓ ᵥ* B) j| :=
    mul_nonneg huBar.le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have heps0 : 0 ≤ eps := le_trans (by positivity) heps.le
  by_cases hemp : { r : ℝ | ∃ u : ℕ → (m → ℝ), IsMultiSuccessfulInput lvl A B uBar T u r } = ∅
  · rw [hemp, Real.sSup_empty]; exact heps0
  · refine csSup_le (Set.nonempty_iff_ne_empty.mpr hemp) fun r ⟨u, hsucc⟩ ↦ ?_
    by_contra hgt
    push Not at hgt
    rw [isMultiSuccessfulInput_def] at hsucc
    have hsucc_eps : IsMultiSuccessfulInput lvl A B uBar T u eps := by
      rw [isMultiSuccessfulInput_def]
      refine ⟨heps0, hsucc.2.1, fun w hw ↦ ?_⟩
      have hw_r : isMultiAdmissibleDisturbance r T w :=
        (isMultiAdmissibleDisturbance_def r T w).mpr
          ⟨hsucc.1, le_trans ((isMultiAdmissibleDisturbance_def eps T w).mp hw).2
            (mul_le_mul_of_nonneg_right hgt.le (Real.sqrt_nonneg T))⟩
      refine multiLevelProp_mono lvl (fun p hp ↦ ?_) (hsucc.2.2 w hw_r)
      rw [mem_multiConsistentModels_iff] at hp ⊢
      exact le_trans hp (mul_le_mul_of_nonneg_right hgt.le (Real.sqrt_nonneg T))
    exact hfail T hT u lvl hsucc_eps

/-- Finite-horizon upper bound for Corollary 1 (`\label{cor:real-mode}`, Frobenius norm): for
every `ε > uBar * ‖ℓ ᵥ* B‖₁ / (1 + √((1 + a²)/2))`, `ε_{F,i}(T; A, B) ≤ ε` for all sufficiently
large `T` and every `i ∈ {1, 2, 3}`. -/
theorem multiFrobeniusNoiseThreshold_real_mode_eventually_le {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    (lvl : CertLevel) {A : Matrix n n ℝ} {B : Matrix n m ℝ} {uBar eps a : ℝ} {ℓ : n → ℝ}
    (hℓ : ∑ i : n, (ℓ i) ^ 2 = 1) (hℓA : ℓ ᵥ* A = a • ℓ) (huBar : 0 < uBar)
    (heps : uBar * (∑ j : m, |(ℓ ᵥ* B) j|) / (1 + Real.sqrt ((1 + a ^ 2) / 2)) < eps) :
    ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ T : ℕ, T₀ ≤ T →
      multiFrobeniusNoiseThreshold lvl A B uBar T ≤ eps := by
  obtain ⟨T₀, hT₀, hfail⟩ :=
    not_isMultiFrobeniusSuccessfulInput_real_mode_eventually hℓ hℓA huBar heps
  refine ⟨T₀, hT₀, fun T hT ↦ ?_⟩
  rw [multiFrobeniusNoiseThreshold_def]
  have hβℓ_nonneg : 0 ≤ uBar * ∑ j : m, |(ℓ ᵥ* B) j| :=
    mul_nonneg huBar.le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have heps0 : 0 ≤ eps := le_trans (by positivity) heps.le
  by_cases hemp :
      { r : ℝ | ∃ u : ℕ → (m → ℝ), IsMultiFrobeniusSuccessfulInput lvl A B uBar T u r } = ∅
  · rw [hemp, Real.sSup_empty]; exact heps0
  · refine csSup_le (Set.nonempty_iff_ne_empty.mpr hemp) fun r ⟨u, hsucc⟩ ↦ ?_
    by_contra hgt
    push Not at hgt
    rw [isMultiFrobeniusSuccessfulInput_def] at hsucc
    have hsucc_eps : IsMultiFrobeniusSuccessfulInput lvl A B uBar T u eps := by
      rw [isMultiFrobeniusSuccessfulInput_def]
      refine ⟨heps0, hsucc.2.1, fun w hw ↦ ?_⟩
      have hw_r : isMultiFrobeniusAdmissibleDisturbance r T w :=
        (isMultiFrobeniusAdmissibleDisturbance_def r T w).mpr
          ⟨hsucc.1, le_trans ((isMultiFrobeniusAdmissibleDisturbance_def eps T w).mp hw).2
            (mul_le_mul_of_nonneg_right hgt.le (Real.sqrt_nonneg T))⟩
      refine multiLevelProp_mono lvl (fun p hp ↦ ?_) (hsucc.2.2 w hw_r)
      rw [mem_multiFrobeniusConsistentModels_iff] at hp ⊢
      exact le_trans hp (mul_le_mul_of_nonneg_right hgt.le (Real.sqrt_nonneg T))
    exact hfail T hT u lvl hsucc_eps

private lemma not_isSchurStable_one_of_unit {n : Type*} [Fintype n] [DecidableEq n]
    {ℓ : n → ℝ} (hℓ : ∑ i : n, (ℓ i) ^ 2 = 1) :
    ¬ ((1 : Matrix n n ℝ)).IsSchurStable := by
  intro h1
  rw [Matrix.isSchurStable_iff] at h1
  have hℓ_ne : ∃ i₀ : n, ℓ i₀ ≠ 0 := by
    by_contra hall; push Not at hall; simp [hall] at hℓ
  obtain ⟨i₀, _⟩ := hℓ_ne
  have hentry := (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp h1) i₀)) i₀
  have hconst : (fun k : ℕ ↦ ((1 : Matrix n n ℝ) ^ k) i₀ i₀) = fun _ ↦ (1 : ℝ) := by
    ext k; simp
  rw [hconst] at hentry
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hentry)

private lemma multiTrajectory_neg_input {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (u : ℕ → (m → ℝ)) (k : ℕ) :
    multiTrajectory A B u (fun j ↦ -(B *ᵥ u j)) k = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [multiTrajectory_succ, ih, Matrix.mulVec_zero, zero_add, add_neg_cancel]

private lemma bddAbove_multiSuccessful {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    (lvl : CertLevel) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (uBar : ℝ)
    (huBar : 0 < uBar) {ℓ : n → ℝ} (hℓ : ∑ i : n, (ℓ i) ^ 2 = 1) (T : ℕ) :
    BddAbove { r : ℝ | ∃ u : ℕ → (m → ℝ), IsMultiSuccessfulInput lvl A B uBar T u r } := by
  classical
  have hnot_one := not_isSchurStable_one_of_unit hℓ
  refine ⟨Matrix.l2OpNorm B * Real.sqrt (Fintype.card m) * uBar, fun r ⟨u, hsucc⟩ ↦ ?_⟩
  have hsucc1 := isMultiSuccessfulInput_imp_individual hsucc
  rw [isMultiSuccessfulInput_def] at hsucc1
  obtain ⟨hr0, hub, hcert⟩ := hsucc1
  by_contra hgt
  push Not at hgt
  let w : ℕ → (n → ℝ) := fun k ↦ -(B *ᵥ u k)
  have hu_op : Matrix.l2OpNorm (recordMatrix T u) ≤ Real.sqrt (Fintype.card m * T) * uBar := by
    rw [Matrix.l2OpNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hsq : ‖Matrix.toEuclideanRectCLM (recordMatrix T u) v‖ ^ 2 ≤
        (Real.sqrt (Fintype.card m * T) * uBar * ‖v‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hrow : ∀ j : m, ‖(Matrix.toEuclideanRectCLM (recordMatrix T u) v).ofLp j‖ ^ 2 ≤
          (T : ℝ) * uBar ^ 2 * ‖v‖ ^ 2 := by
        intro j
        rw [Real.norm_eq_abs, sq_abs]
        have hj : (Matrix.toEuclideanRectCLM (recordMatrix T u) v).ofLp j =
            ∑ k : Fin T, u k.1 j * v.ofLp k := by
          change (recordMatrix T u *ᵥ v.ofLp) j = _
          simp [Matrix.mulVec, dotProduct]
        rw [hj]
        let rowJ : EuclideanSpace ℝ (Fin T) :=
          (WithLp.equiv 2 (Fin T → ℝ)).symm (fun k : Fin T ↦ u k.1 j)
        have hinner : ∑ k : Fin T, u k.1 j * v.ofLp k = @inner ℝ _ _ rowJ v := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          dsimp [rowJ, WithLp.equiv]; simp [mul_comm]
        rw [hinner]
        have hcs := abs_real_inner_le_norm rowJ v
        have hrow_sq : ‖rowJ‖ ^ 2 ≤ (T : ℝ) * uBar ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          dsimp [rowJ, WithLp.equiv]
          simp only [sq_abs]
          calc
            ∑ k : Fin T, (u k.1 j) ^ 2 ≤ ∑ _k : Fin T, uBar ^ 2 := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              have hk_abs : |u k.1 j| ≤ uBar :=
                (isMultiBoundedInput_def uBar T u).mp hub k.1 k.2 j
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) hk_abs 2
            _ = (T : ℝ) * uBar ^ 2 := by simp
        calc
          (@inner ℝ _ _ rowJ v) ^ 2 = |@inner ℝ _ _ rowJ v| ^ 2 := (sq_abs _).symm
          _ ≤ (‖rowJ‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
          _ = ‖rowJ‖ ^ 2 * ‖v‖ ^ 2 := by ring
          _ ≤ (T : ℝ) * uBar ^ 2 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hrow_sq (sq_nonneg _)
      calc
        ∑ j : m, ‖(Matrix.toEuclideanRectCLM (recordMatrix T u) v).ofLp j‖ ^ 2
            ≤ ∑ _j : m, (T : ℝ) * uBar ^ 2 * ‖v‖ ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ hrow j
        _ = (Fintype.card m : ℝ) * ((T : ℝ) * uBar ^ 2 * ‖v‖ ^ 2) := by simp
        _ = (Real.sqrt (Fintype.card m * T) * uBar * ‖v‖) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    nlinarith [norm_nonneg (Matrix.toEuclideanRectCLM (recordMatrix T u) v),
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg ((Fintype.card m : ℝ) * (T : ℝ))) huBar.le)
        (norm_nonneg v)]
  have hw_adm : isMultiAdmissibleDisturbance r T w := by
    refine (isMultiAdmissibleDisturbance_def r T w).mpr ⟨hr0, ?_⟩
    have hw_mat : recordMatrix T w = -(B * recordMatrix T u) := by
      ext i k; simp [w, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hw_mat, Matrix.l2OpNorm_neg]
    calc
      Matrix.l2OpNorm (B * recordMatrix T u)
          ≤ Matrix.l2OpNorm B * Matrix.l2OpNorm (recordMatrix T u) :=
            Matrix.l2OpNorm_mul_le B (recordMatrix T u)
      _ ≤ Matrix.l2OpNorm B * (Real.sqrt (Fintype.card m * T) * uBar) :=
            mul_le_mul_of_nonneg_left hu_op (Matrix.l2OpNorm_nonneg B)
      _ = (Matrix.l2OpNorm B * Real.sqrt (Fintype.card m) * uBar) * Real.sqrt T := by
            rw [Real.sqrt_mul (Nat.cast_nonneg _)]; ring
      _ ≤ r * Real.sqrt T := mul_le_mul_of_nonneg_right hgt.le (Real.sqrt_nonneg T)
  have hcons : ((1 : Matrix n n ℝ), (0 : Matrix n m ℝ)) ∈
      multiConsistentModels T u (multiTrajectory A B u w) r := by
    rw [mem_multiConsistentModels_iff]
    have hmat0 : recordMatrix T (fun k ↦ multiTrajectory A B u w (k + 1) -
        (1 : Matrix n n ℝ) *ᵥ multiTrajectory A B u w k -
        (0 : Matrix n m ℝ) *ᵥ u k) = 0 := by
      ext i k; simp [w, multiTrajectory_neg_input]
    rw [hmat0, Matrix.l2OpNorm_zero]
    exact mul_nonneg hr0 (Real.sqrt_nonneg T)
  have hcert_w := hcert w hw_adm
  rw [multiLevelProp_individual] at hcert_w
  obtain ⟨K, hK⟩ := hcert_w (1, 0) hcons
  simp only [Matrix.zero_mul, add_zero] at hK
  exact hnot_one hK

private lemma bddAbove_multiFrobeniusSuccessful {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    (lvl : CertLevel) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (uBar : ℝ)
    (huBar : 0 < uBar) {ℓ : n → ℝ} (hℓ : ∑ i : n, (ℓ i) ^ 2 = 1) (T : ℕ) :
    BddAbove
      { r : ℝ | ∃ u : ℕ → (m → ℝ), IsMultiFrobeniusSuccessfulInput lvl A B uBar T u r } := by
  have hnot_one := not_isSchurStable_one_of_unit hℓ
  refine ⟨frobeniusNorm B * Real.sqrt (Fintype.card m) * uBar, fun r ⟨u, hsucc⟩ ↦ ?_⟩
  have hsucc1 := isMultiFrobeniusSuccessfulInput_imp_individual hsucc
  rw [isMultiFrobeniusSuccessfulInput_def] at hsucc1
  obtain ⟨hr0, hub, hcert⟩ := hsucc1
  by_contra hgt
  push Not at hgt
  let w : ℕ → (n → ℝ) := fun k ↦ -(B *ᵥ u k)
  have hu_frob : frobeniusNorm (recordMatrix T u) ≤ Real.sqrt (Fintype.card m * T) * uBar := by
    have hsq : frobeniusNorm (recordMatrix T u) ^ 2 ≤
        (Real.sqrt (Fintype.card m * T) * uBar) ^ 2 := by
      rw [frobeniusNorm_sq]
      calc
        ∑ j : m, ∑ k : Fin T, (recordMatrix T u j k) ^ 2
            ≤ ∑ _j : m, ∑ _k : Fin T, uBar ^ 2 := by
                refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
                have hk_abs : |u k.1 j| ≤ uBar :=
                  (isMultiBoundedInput_def uBar T u).mp hub k.1 k.2 j
                rw [recordMatrix_apply, ← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) hk_abs 2
        _ = (Fintype.card m : ℝ) * (T : ℝ) * uBar ^ 2 := by simp [mul_assoc]
        _ = (Real.sqrt (Fintype.card m * T) * uBar) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [frobeniusNorm_nonneg (recordMatrix T u),
      mul_nonneg (Real.sqrt_nonneg ((Fintype.card m : ℝ) * (T : ℝ))) huBar.le]
  have hw_adm : isMultiFrobeniusAdmissibleDisturbance r T w := by
    refine (isMultiFrobeniusAdmissibleDisturbance_def r T w).mpr ⟨hr0, ?_⟩
    have hw_mat : recordMatrix T w = -(B * recordMatrix T u) := by
      ext i k; simp [w, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hw_mat, frobeniusNorm_neg]
    calc
      frobeniusNorm (B * recordMatrix T u)
          ≤ frobeniusNorm B * frobeniusNorm (recordMatrix T u) :=
            frobeniusNorm_mul_le B (recordMatrix T u)
      _ ≤ frobeniusNorm B * (Real.sqrt (Fintype.card m * T) * uBar) :=
            mul_le_mul_of_nonneg_left hu_frob (frobeniusNorm_nonneg B)
      _ = (frobeniusNorm B * Real.sqrt (Fintype.card m) * uBar) * Real.sqrt T := by
            rw [Real.sqrt_mul (Nat.cast_nonneg _)]; ring
      _ ≤ r * Real.sqrt T := mul_le_mul_of_nonneg_right hgt.le (Real.sqrt_nonneg T)
  have hcons : ((1 : Matrix n n ℝ), (0 : Matrix n m ℝ)) ∈
      multiFrobeniusConsistentModels T u (multiTrajectory A B u w) r := by
    rw [mem_multiFrobeniusConsistentModels_iff]
    have hmat0 : recordMatrix T (fun k ↦ multiTrajectory A B u w (k + 1) -
        (1 : Matrix n n ℝ) *ᵥ multiTrajectory A B u w k -
        (0 : Matrix n m ℝ) *ᵥ u k) = 0 := by
      ext i k; simp [w, multiTrajectory_neg_input]
    rw [hmat0, frobeniusNorm_zero]
    exact mul_nonneg hr0 (Real.sqrt_nonneg T)
  have hcert_w := hcert w hw_adm
  rw [multiLevelProp_individual] at hcert_w
  obtain ⟨K, hK⟩ := hcert_w (1, 0) hcons
  simp only [Matrix.zero_mul, add_zero] at hK
  exact hnot_one hK

private lemma multiNoiseThreshold_nonneg {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    (lvl : CertLevel) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (uBar : ℝ)
    (huBar : 0 < uBar) {ℓ : n → ℝ} (hℓ : ∑ i : n, (ℓ i) ^ 2 = 1) (T : ℕ) :
    0 ≤ multiNoiseThreshold lvl A B uBar T := by
  rw [multiNoiseThreshold_def]
  by_cases hemp :
      { r : ℝ | ∃ u : ℕ → (m → ℝ), IsMultiSuccessfulInput lvl A B uBar T u r } = ∅
  · rw [hemp, Real.sSup_empty]
  · obtain ⟨r, u, hsucc⟩ := Set.nonempty_iff_ne_empty.mpr hemp
    have hr0 : 0 ≤ r := by
      rw [isMultiSuccessfulInput_def] at hsucc; exact hsucc.1
    exact le_trans hr0
      (le_csSup (bddAbove_multiSuccessful lvl A B uBar huBar hℓ T) ⟨u, hsucc⟩)

private lemma multiFrobeniusNoiseThreshold_nonneg {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    (lvl : CertLevel) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (uBar : ℝ)
    (huBar : 0 < uBar) {ℓ : n → ℝ} (hℓ : ∑ i : n, (ℓ i) ^ 2 = 1) (T : ℕ) :
    0 ≤ multiFrobeniusNoiseThreshold lvl A B uBar T := by
  rw [multiFrobeniusNoiseThreshold_def]
  by_cases hemp :
      { r : ℝ | ∃ u : ℕ → (m → ℝ), IsMultiFrobeniusSuccessfulInput lvl A B uBar T u r } = ∅
  · rw [hemp, Real.sSup_empty]
  · obtain ⟨r, u, hsucc⟩ := Set.nonempty_iff_ne_empty.mpr hemp
    have hr0 : 0 ≤ r := by
      rw [isMultiFrobeniusSuccessfulInput_def] at hsucc; exact hsucc.1
    exact le_trans hr0
      (le_csSup (bddAbove_multiFrobeniusSuccessful lvl A B uBar huBar hℓ T) ⟨u, hsucc⟩)

/-- **Corollary 1 (An obstruction in a real mode, `\label{cor:real-mode}`,
`\eqref{eq:real-mode}`)**: for any real left eigenvector `ℓ` with `ℓ A = a ℓ` and `‖ℓ‖₂ = 1`,
and for all three certification levels `i = 1, 2, 3`,
`limsup_{T → ∞} ε_i(T; A, B) ≤ uBar * ‖ℓ B‖₁ / (1 + √((1 + a²)/2))`. -/
theorem real_mode_obstruction {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    (lvl : CertLevel) {A : Matrix n n ℝ} {B : Matrix n m ℝ} {uBar a : ℝ} {ℓ : n → ℝ}
    (hℓ : ∑ i : n, (ℓ i) ^ 2 = 1) (hℓA : ℓ ᵥ* A = a • ℓ) (huBar : 0 < uBar) :
    Filter.limsup (multiNoiseThreshold lvl A B uBar) Filter.atTop ≤
      uBar * (∑ j : m, |(ℓ ᵥ* B) j|) / (1 + Real.sqrt ((1 + a ^ 2) / 2)) := by
  have hbdd_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (multiNoiseThreshold lvl A B uBar) :=
    ⟨0, Filter.eventually_map.mpr
      (Filter.Eventually.of_forall (fun T ↦ multiNoiseThreshold_nonneg lvl A B uBar huBar hℓ T))⟩
  refine le_of_forall_gt_imp_ge_of_dense fun eps heps ↦ ?_
  obtain ⟨T₀, _, hle⟩ := multiNoiseThreshold_real_mode_eventually_le lvl hℓ hℓA huBar heps
  exact Filter.limsup_le_of_le hbdd_below.isCoboundedUnder_le
    (Filter.eventually_atTop.mpr ⟨T₀, hle⟩)

/-- **Corollary 1 under Frobenius disturbance and residual norms (`main.tex:44`)**: for any real
left eigenvector `ℓ` with `ℓ A = a ℓ` and `‖ℓ‖₂ = 1`, and for all three certification levels
`i = 1, 2, 3`,
`limsup_{T → ∞} ε_{F,i}(T; A, B) ≤ uBar * ‖ℓ B‖₁ / (1 + √((1 + a²)/2))`. -/
theorem real_mode_obstruction_frobenius {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    (lvl : CertLevel) {A : Matrix n n ℝ} {B : Matrix n m ℝ} {uBar a : ℝ} {ℓ : n → ℝ}
    (hℓ : ∑ i : n, (ℓ i) ^ 2 = 1) (hℓA : ℓ ᵥ* A = a • ℓ) (huBar : 0 < uBar) :
    Filter.limsup (multiFrobeniusNoiseThreshold lvl A B uBar) Filter.atTop ≤
      uBar * (∑ j : m, |(ℓ ᵥ* B) j|) / (1 + Real.sqrt ((1 + a ^ 2) / 2)) := by
  have hbdd_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (multiFrobeniusNoiseThreshold lvl A B uBar) :=
    ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall
      (fun T ↦ multiFrobeniusNoiseThreshold_nonneg lvl A B uBar huBar hℓ T))⟩
  refine le_of_forall_gt_imp_ge_of_dense fun eps heps ↦ ?_
  obtain ⟨T₀, _, hle⟩ :=
    multiFrobeniusNoiseThreshold_real_mode_eventually_le lvl hℓ hℓA huBar heps
  exact Filter.limsup_le_of_le hbdd_below.isCoboundedUnder_le
    (Filter.eventually_atTop.mpr ⟨T₀, hle⟩)

/-! ### Diagonal-System, Plant-Level Infimum, and Non-Degenerate Witness -/

private lemma diagonal_unit_eigenvector {n m : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℝ) (B : Matrix n m ℝ) (i : n) :
    let ℓ : n → ℝ := Pi.single i (1 : ℝ)
    (∑ k : n, (ℓ k) ^ 2 = 1) ∧
    (ℓ ᵥ* Matrix.diagonal d = (d i) • ℓ) ∧
    (∀ j : m, (ℓ ᵥ* B) j = B i j) := by
  intro ℓ
  refine ⟨by simp [ℓ, Pi.single_apply], ?_, fun j ↦ by
    simp [ℓ, Matrix.vecMul, dotProduct, Pi.single_apply]⟩
  ext j
  simp only [ℓ, Matrix.vecMul, dotProduct, Matrix.diagonal_apply, Pi.single_apply,
    Pi.smul_apply, smul_eq_mul]
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- Plant-level obstruction for diagonal systems (`main.tex:44`, spectral norm): for
`A = Matrix.diagonal d`, every coordinate `i : n` supplies the unit real left eigenvector
`Pi.single i 1` with eigenvalue `d i`, yielding
`limsup_{T → ∞} ε_lvl(T; diag(d), B) ≤ uBar * ∑ j, |B i j| / (1 + √((1 + (d i)²)/2))`. -/
theorem real_mode_obstruction_diagonal {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    (lvl : CertLevel) (d : n → ℝ) (B : Matrix n m ℝ) {uBar : ℝ} (huBar : 0 < uBar) (i : n) :
    Filter.limsup (multiNoiseThreshold lvl (Matrix.diagonal d) B uBar) Filter.atTop ≤
      uBar * (∑ j : m, |B i j|) / (1 + Real.sqrt ((1 + (d i) ^ 2) / 2)) := by
  obtain ⟨hℓ, hℓA, hℓB⟩ := diagonal_unit_eigenvector d B i
  have hmain := real_mode_obstruction lvl (B := B) hℓ hℓA huBar
  simpa only [hℓB] using hmain

/-- Plant-level obstruction for diagonal systems (`main.tex:44`, Frobenius norm): for
`A = Matrix.diagonal d`, every coordinate `i : n` yields
`limsup_{T → ∞} ε_{F,lvl}(T; diag(d), B) ≤ uBar * ∑ j, |B i j| / (1 + √((1 + (d i)²)/2))`. -/
theorem real_mode_obstruction_frobenius_diagonal {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    (lvl : CertLevel) (d : n → ℝ) (B : Matrix n m ℝ) {uBar : ℝ} (huBar : 0 < uBar) (i : n) :
    Filter.limsup (multiFrobeniusNoiseThreshold lvl (Matrix.diagonal d) B uBar) Filter.atTop ≤
      uBar * (∑ j : m, |B i j|) / (1 + Real.sqrt ((1 + (d i) ^ 2) / 2)) := by
  obtain ⟨hℓ, hℓA, hℓB⟩ := diagonal_unit_eigenvector d B i
  have hmain := real_mode_obstruction_frobenius lvl (B := B) hℓ hℓA huBar
  simpa only [hℓB] using hmain

/-- Plant-level obstruction (`main.tex:44`, spectral norm): if `A` admits at least one unit real
left eigenvector, then for every certification level `lvl`, `limsup_{T → ∞} ε_lvl(T; A, B)` is
bounded above by the infimum of `uBar * ‖ℓ ᵥ* B‖₁ / (1 + √((1 + a²)/2))` over all unit real
left eigenpairs `(a, ℓ)`. -/
theorem real_mode_obstruction_sInf {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    (lvl : CertLevel) (A : Matrix n n ℝ) (B : Matrix n m ℝ) {uBar : ℝ} (huBar : 0 < uBar)
    (hex : ∃ (a : ℝ) (ℓ : n → ℝ), ∑ i : n, (ℓ i) ^ 2 = 1 ∧ ℓ ᵥ* A = a • ℓ) :
    Filter.limsup (multiNoiseThreshold lvl A B uBar) Filter.atTop ≤
      sInf { bnd : ℝ | ∃ (a : ℝ) (ℓ : n → ℝ),
        ∑ i : n, (ℓ i) ^ 2 = 1 ∧ ℓ ᵥ* A = a • ℓ ∧
          bnd = uBar * (∑ j : m, |(ℓ ᵥ* B) j|) / (1 + Real.sqrt ((1 + a ^ 2) / 2)) } := by
  rcases hex with ⟨a₀, ℓ₀, hℓ₀, hℓA₀⟩
  refine le_csInf ⟨_, ⟨a₀, ℓ₀, hℓ₀, hℓA₀, rfl⟩⟩ ?_
  rintro bnd ⟨a, ℓ, hℓ, hℓA, rfl⟩
  exact real_mode_obstruction lvl hℓ hℓA huBar

/-- Plant-level obstruction (`main.tex:44`, Frobenius norm): if `A` admits at least one unit real
left eigenvector, then for every certification level `lvl`, `limsup_{T → ∞} ε_{F,lvl}(T; A, B)`
is bounded above by the infimum of `uBar * ‖ℓ ᵥ* B‖₁ / (1 + √((1 + a²)/2))` over all unit real
left eigenpairs `(a, ℓ)`. -/
theorem real_mode_obstruction_frobenius_sInf {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    (lvl : CertLevel) (A : Matrix n n ℝ) (B : Matrix n m ℝ) {uBar : ℝ} (huBar : 0 < uBar)
    (hex : ∃ (a : ℝ) (ℓ : n → ℝ), ∑ i : n, (ℓ i) ^ 2 = 1 ∧ ℓ ᵥ* A = a • ℓ) :
    Filter.limsup (multiFrobeniusNoiseThreshold lvl A B uBar) Filter.atTop ≤
      sInf { bnd : ℝ | ∃ (a : ℝ) (ℓ : n → ℝ),
        ∑ i : n, (ℓ i) ^ 2 = 1 ∧ ℓ ᵥ* A = a • ℓ ∧
          bnd = uBar * (∑ j : m, |(ℓ ᵥ* B) j|) / (1 + Real.sqrt ((1 + a ^ 2) / 2)) } := by
  rcases hex with ⟨a₀, ℓ₀, hℓ₀, hℓA₀⟩
  refine le_csInf ⟨_, ⟨a₀, ℓ₀, hℓ₀, hℓA₀, rfl⟩⟩ ?_
  rintro bnd ⟨a, ℓ, hℓ, hℓA, rfl⟩
  exact real_mode_obstruction_frobenius lvl hℓ hℓA huBar

/-- Non-degenerate `2 × 2` lower-triangular witness (`A = !![2, 0; 1, 1/2]`, `B = !![1; 1]`,
unit left eigenvector `ℓ = ![1, 0]` with eigenvalue `a = 2`, input bound `uBar = 1`): verifies
joint satisfiability of the real-mode hypotheses with strictly positive obstruction bound
`1 / (1 + √(5/2))` for both spectral and Frobenius noise thresholds across all three
certification levels. -/
theorem real_mode_obstruction_nondegenerate_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 1, (1 / 2 : ℝ)]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
    let ℓ : Fin 2 → ℝ := ![1, 0]
    (∑ i : Fin 2, (ℓ i) ^ 2 = 1) ∧
    (ℓ ᵥ* A = (2 : ℝ) • ℓ) ∧
    ((1 : ℝ) * (∑ j : Fin 1, |(ℓ ᵥ* B) j|) / (1 + Real.sqrt ((1 + (2 : ℝ) ^ 2) / 2)) =
      1 / (1 + Real.sqrt (5 / 2))) ∧
    (0 < (1 : ℝ) / (1 + Real.sqrt (5 / 2))) ∧
    (∀ lvl : CertLevel,
      Filter.limsup (multiNoiseThreshold lvl A B 1) Filter.atTop ≤
        1 / (1 + Real.sqrt (5 / 2))) ∧
    (∀ lvl : CertLevel,
      Filter.limsup (multiFrobeniusNoiseThreshold lvl A B 1) Filter.atTop ≤
        1 / (1 + Real.sqrt (5 / 2))) := by
  intro A B ℓ
  have hℓ : ∑ i : Fin 2, (ℓ i) ^ 2 = 1 := by
    simp [ℓ, Fin.sum_univ_two]
  have hℓA : ℓ ᵥ* A = (2 : ℝ) • ℓ := by
    ext j
    fin_cases j <;> simp [ℓ, A, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hℓB : (1 : ℝ) * (∑ j : Fin 1, |(ℓ ᵥ* B) j|) /
      (1 + Real.sqrt ((1 + (2 : ℝ) ^ 2) / 2)) = 1 / (1 + Real.sqrt (5 / 2)) := by
    have hsum : (∑ j : Fin 1, |(ℓ ᵥ* B) j|) = 1 := by
      simp [ℓ, B, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    rw [hsum]
    norm_num
  have hpos : 0 < (1 : ℝ) / (1 + Real.sqrt (5 / 2)) := by positivity
  refine ⟨hℓ, hℓA, hℓB, hpos, fun lvl ↦ ?_, fun lvl ↦ ?_⟩
  · have hmain := real_mode_obstruction lvl (A := A) (B := B) hℓ hℓA zero_lt_one
    simpa only [hℓB] using hmain
  · have hmain := real_mode_obstruction_frobenius lvl (A := A) (B := B) hℓ hℓA zero_lt_one
    simpa only [hℓB] using hmain

end Papers.arxiv_2609_39895
