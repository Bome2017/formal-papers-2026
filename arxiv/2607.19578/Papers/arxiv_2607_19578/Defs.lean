module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Schmitz, Hannes Gernandt, Maria C.
   Honecker, Karl Worthmann, "Data informativity for feedback rectification of switched linear
   systems", arXiv:2607.19578, https://arxiv.org/abs/2607.19578. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import PaperLib.Optimization.Control.WillemsFundamentalLemma
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Shared Definitions for Data-Driven Feedback Rectification of Switched Linear Systems

Core definitions and API lemmas for the formalization of Schmitz, Gernandt, Honecker, and
Worthmann, *Data informativity for feedback rectification of switched linear systems*
(`arXiv:2607.19578v2`).

## Main declarations

- `Papers.arxiv_2607_19578.switchedTraj`, `switchedControlTraj`: trajectories of homogeneous and
  controlled discrete-time switched linear systems (Equations (1)–(3)).
- `Papers.arxiv_2607_19578.quadLyapFun`, `IsCQLF`, `IsAsymptoticallyStable`,
  `IsExponentiallyStable`: common quadratic Lyapunov functions and stability under arbitrary
  switching (Section 2.1).
- `Papers.arxiv_2607_19578.pencilMatrix`, `IsKernelParam`: eigenstructure pencil
  `[\lambda I - A \quad B]` and kernel parameterization `[N(\lambda); M(\lambda)]` (Section 2.2).
- `Papers.arxiv_2607_19578.IsSelfConjugateInvolution`, `IsConjugationCompatible`,
  `IsFeedbackRectifiable`, `IsFeedbackRectifiableOver`: involution conjugacy and feedback
  rectifiability (Definition `def:fbrect`, `thm:informativity_rectification`).
- `Papers.arxiv_2607_19578.vecCols`, `dataX`, `dataXPlus`, `dataU`, `IsFullRowRankData`,
  `consistentSet`, `IsInformativeForRectification`, `dataEigenspaceMode`, `dataEigenspace`,
  `IsLeftAnnihilator`, `reducedDataPencil`, `reducedDataPencilReal`: data-driven rectification
  matrices, consistency set `\Sigma_q`, data eigenspace `\mathcal{E}^{\mathcal{D}}(\lambda)`, and
  reduced pencil `\Phi(\lambda)` (Section 3).
-/

public section

namespace Papers.arxiv_2607_19578

open Filter Matrix

section SwitchedDynamics

variable {Q : Type*} {n m : ℕ}

/-- Trajectory of the homogeneous discrete-time switched linear system
`x_{k+1} = A_{σ(k)} x_k` with initial state `x₀` (Equation (3)). -/
def switchedTraj (A : Q → Matrix (Fin n) (Fin n) ℝ) (σ : ℕ → Q) (x₀ : Fin n → ℝ) :
    ℕ → Fin n → ℝ
  | 0 => x₀
  | k + 1 => A (σ k) *ᵥ switchedTraj A σ x₀ k

theorem switchedTraj_def (A : Q → Matrix (Fin n) (Fin n) ℝ) (σ : ℕ → Q) (x₀ : Fin n → ℝ) :
    switchedTraj A σ x₀ = Nat.rec x₀ (fun k xk ↦ A (σ k) *ᵥ xk) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => rw [switchedTraj, ih]

@[simp]
lemma switchedTraj_zero (A : Q → Matrix (Fin n) (Fin n) ℝ) (σ : ℕ → Q) (x₀ : Fin n → ℝ) :
    switchedTraj A σ x₀ 0 = x₀ := by
  rw [switchedTraj]

@[simp]
lemma switchedTraj_succ (A : Q → Matrix (Fin n) (Fin n) ℝ) (σ : ℕ → Q) (x₀ : Fin n → ℝ) (k : ℕ) :
    switchedTraj A σ x₀ (k + 1) = A (σ k) *ᵥ switchedTraj A σ x₀ k := by
  rw [switchedTraj]

/-- Trajectory of the controlled discrete-time switched linear system
`x_{k+1} = A_{σ(k)} x_k + B_{σ(k)} u_k` with initial state `x₀` (Equation (2)). -/
def switchedControlTraj (A : Q → Matrix (Fin n) (Fin n) ℝ) (B : Q → Matrix (Fin n) (Fin m) ℝ)
    (σ : ℕ → Q) (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) : ℕ → Fin n → ℝ
  | 0 => x₀
  | k + 1 => A (σ k) *ᵥ switchedControlTraj A B σ x₀ u k + B (σ k) *ᵥ u k

theorem switchedControlTraj_def (A : Q → Matrix (Fin n) (Fin n) ℝ)
    (B : Q → Matrix (Fin n) (Fin m) ℝ) (σ : ℕ → Q) (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) :
    switchedControlTraj A B σ x₀ u =
      Nat.rec x₀ (fun k xk ↦ A (σ k) *ᵥ xk + B (σ k) *ᵥ u k) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => rw [switchedControlTraj, ih]

@[simp]
lemma switchedControlTraj_zero (A : Q → Matrix (Fin n) (Fin n) ℝ)
    (B : Q → Matrix (Fin n) (Fin m) ℝ) (σ : ℕ → Q) (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) :
    switchedControlTraj A B σ x₀ u 0 = x₀ := by
  rw [switchedControlTraj]

@[simp]
lemma switchedControlTraj_succ (A : Q → Matrix (Fin n) (Fin n) ℝ)
    (B : Q → Matrix (Fin n) (Fin m) ℝ) (σ : ℕ → Q) (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (k : ℕ) :
    switchedControlTraj A B σ x₀ u (k + 1) =
      A (σ k) *ᵥ switchedControlTraj A B σ x₀ u k + B (σ k) *ᵥ u k := by
  rw [switchedControlTraj]

/-- Applying the mode-dependent state feedback `u_k = F_{σ(k)} x_k` turns the controlled switched
system into the homogeneous closed-loop switched system with matrices `A_q + B_q F_q`. -/
theorem switchedControlTraj_stateFeedback (A : Q → Matrix (Fin n) (Fin n) ℝ)
    (B : Q → Matrix (Fin n) (Fin m) ℝ) (F : Q → Matrix (Fin m) (Fin n) ℝ)
    (σ : ℕ → Q) (x₀ : Fin n → ℝ) :
    let x := switchedTraj (fun q ↦ A q + B q * F q) σ x₀
    switchedControlTraj A B σ x₀ (fun k ↦ F (σ k) *ᵥ x k) = x := by
  intro x
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [switchedControlTraj_succ, ih, x, switchedTraj_succ, Matrix.add_mulVec,
      Matrix.mulVec_mulVec]

/-- Squared Euclidean norm `‖x‖₂² = ∑ i, (x i)^2` on `ℝ^n`. -/
def euclidNormSq (x : Fin n → ℝ) : ℝ := ∑ i : Fin n, (x i) ^ 2

theorem euclidNormSq_def (x : Fin n → ℝ) : euclidNormSq x = ∑ i : Fin n, (x i) ^ 2 := by
  rw [euclidNormSq]

@[simp]
lemma euclidNormSq_zero : euclidNormSq (0 : Fin n → ℝ) = 0 := by
  simp [euclidNormSq]

theorem euclidNormSq_nonneg (x : Fin n → ℝ) : 0 ≤ euclidNormSq x :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)

theorem euclidNormSq_eq_dotProduct (x : Fin n → ℝ) : euclidNormSq x = dotProduct x x := by
  simp [euclidNormSq, dotProduct, sq]

theorem euclidNormSq_eq_zero_iff {x : Fin n → ℝ} : euclidNormSq x = 0 ↔ x = 0 := by
  rw [euclidNormSq_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (x i))]
  simp [funext_iff]

theorem euclidNormSq_eq_norm_sq_toLp (x : Fin n → ℝ) :
    euclidNormSq x = ‖WithLp.toLp 2 x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [euclidNormSq]

/-- Quadratic Lyapunov candidate `V(x) = (1/2) xᵀ P x` (Section 2.1). -/
noncomputable def quadLyapFun (P : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct x (P *ᵥ x)

theorem quadLyapFun_def (P : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quadLyapFun P x = (1 / 2 : ℝ) * dotProduct x (P *ᵥ x) := by
  rw [quadLyapFun]

@[simp]
lemma quadLyapFun_zero (P : Matrix (Fin n) (Fin n) ℝ) : quadLyapFun P 0 = 0 := by
  simp [quadLyapFun]

/-- A real matrix `P ∈ ℝ^{n×n}` defines a common quadratic Lyapunov function (CQLF) for the
homogeneous switched linear system `{A_q}_{q ∈ Q}` if `P` is positive definite and there exists
`α > 0` such that `V(x_{k+1}) - V(x_k) ≤ -α ‖x_k‖₂²` along all switched trajectories
(Section 2.1). -/
def IsCQLF (A : Q → Matrix (Fin n) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  P.PosDef ∧ ∃ α : ℝ, 0 < α ∧
    ∀ (σ : ℕ → Q) (x₀ : Fin n → ℝ) (k : ℕ),
      quadLyapFun P (switchedTraj A σ x₀ (k + 1)) - quadLyapFun P (switchedTraj A σ x₀ k) ≤
        -α * euclidNormSq (switchedTraj A σ x₀ k)

theorem isCQLF_def (A : Q → Matrix (Fin n) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    IsCQLF A P =
      (P.PosDef ∧ ∃ α : ℝ, 0 < α ∧
        ∀ (σ : ℕ → Q) (x₀ : Fin n → ℝ) (k : ℕ),
          quadLyapFun P (switchedTraj A σ x₀ (k + 1)) - quadLyapFun P (switchedTraj A σ x₀ k) ≤
            -α * euclidNormSq (switchedTraj A σ x₀ k)) := by
  rw [IsCQLF]

/-- Characterization of `IsCQLF` by a uniform one-step decrease across all modes `q ∈ Q` and all
states `x ∈ ℝ^n`. -/
theorem isCQLF_iff_forall_mode (A : Q → Matrix (Fin n) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    IsCQLF A P ↔ P.PosDef ∧ ∃ α : ℝ, 0 < α ∧
      ∀ (q : Q) (x : Fin n → ℝ),
        quadLyapFun P (A q *ᵥ x) - quadLyapFun P x ≤ -α * euclidNormSq x := by
  constructor
  · rintro ⟨hP, α, hα, hdec⟩
    refine ⟨hP, α, hα, fun q x ↦ ?_⟩
    simpa [switchedTraj_zero, switchedTraj_succ] using hdec (fun _ ↦ q) x 0
  · rintro ⟨hP, α, hα, hdec⟩
    refine ⟨hP, α, hα, fun σ x₀ k ↦ ?_⟩
    simpa [switchedTraj_succ] using hdec (σ k) (switchedTraj A σ x₀ k)

/-- Asymptotic stability of the origin of the homogeneous switched system under arbitrary
switching: `lim_{k → ∞} x_k = 0` for every switching signal `σ` and initial state `x₀`
(Section 2.1). -/
def IsAsymptoticallyStable (A : Q → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (σ : ℕ → Q) (x₀ : Fin n → ℝ), Tendsto (switchedTraj A σ x₀) atTop (nhds 0)

theorem isAsymptoticallyStable_def (A : Q → Matrix (Fin n) (Fin n) ℝ) :
    IsAsymptoticallyStable A =
      ∀ (σ : ℕ → Q) (x₀ : Fin n → ℝ), Tendsto (switchedTraj A σ x₀) atTop (nhds 0) := by
  rw [IsAsymptoticallyStable]

/-- Uniform exponential stability of the origin of the homogeneous switched system under arbitrary
switching: there exist `C ≥ 0` and `γ ∈ (0, 1)` such that `‖x_k‖₂ ≤ C γ^k ‖x₀‖₂` for all `σ`,
`x₀`, and `k` (Section 2.1). -/
def IsExponentiallyStable (A : Q → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ γ < 1 ∧
    ∀ (σ : ℕ → Q) (x₀ : Fin n → ℝ) (k : ℕ),
      ‖WithLp.toLp 2 (switchedTraj A σ x₀ k)‖ ≤ C * γ ^ k * ‖WithLp.toLp 2 x₀‖

theorem isExponentiallyStable_def (A : Q → Matrix (Fin n) (Fin n) ℝ) :
    IsExponentiallyStable A =
      ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ γ < 1 ∧
        ∀ (σ : ℕ → Q) (x₀ : Fin n → ℝ) (k : ℕ),
          ‖WithLp.toLp 2 (switchedTraj A σ x₀ k)‖ ≤ C * γ ^ k * ‖WithLp.toLp 2 x₀‖ := by
  rw [IsExponentiallyStable]

theorem isExponentiallyStable_iff_pos_nonneg (A : Q → Matrix (Fin n) (Fin n) ℝ) :
    IsExponentiallyStable A ↔
      ∃ C γ : ℝ, 0 < C ∧ 0 ≤ γ ∧ γ < 1 ∧
        ∀ (σ : ℕ → Q) (x₀ : Fin n → ℝ) (k : ℕ),
          ‖WithLp.toLp 2 (switchedTraj A σ x₀ k)‖ ≤ C * γ ^ k * ‖WithLp.toLp 2 x₀‖ := by
  constructor
  · rintro ⟨C, γ, hC, hγ0, hγ1, hbound⟩
    refine ⟨max C 1, γ, lt_of_lt_of_le zero_lt_one (le_max_right C 1), le_of_lt hγ0, hγ1,
      fun σ x₀ k ↦ le_trans (hbound σ x₀ k) ?_⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C 1) (pow_nonneg (le_of_lt hγ0) k))
      (norm_nonneg _)
  · rintro ⟨C, γ, hC, hγ0, hγ1, hbound⟩
    refine ⟨C, max γ (1 / 2), le_of_lt hC, lt_of_lt_of_le (by norm_num) (le_max_right γ _),
      max_lt hγ1 (by norm_num), fun σ x₀ k ↦ le_trans (hbound σ x₀ k) ?_⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγ0 (le_max_left γ _) k) (le_of_lt hC))
      (norm_nonneg _)

end SwitchedDynamics

section EigenstructureAndRectification

variable {Q : Type*} {n m : ℕ}

/-- Assemble `n` complex vectors `v : Fin n → Fin d → ℂ` as the columns of a `d × n` matrix
`[v_1 ... v_n]`. -/
def vecCols {d : ℕ} (v : Fin n → Fin d → ℂ) : Matrix (Fin d) (Fin n) ℂ :=
  Matrix.of fun r c ↦ v c r

theorem vecCols_def {d : ℕ} (v : Fin n → Fin d → ℂ) :
    vecCols v = Matrix.of fun r c ↦ v c r := by
  rw [vecCols]

@[simp]
lemma vecCols_apply {d : ℕ} (v : Fin n → Fin d → ℂ) (r : Fin d) (c : Fin n) :
    vecCols v r c = v c r := by
  rw [vecCols, Matrix.of_apply]

@[simp]
lemma vecCols_col {d : ℕ} (v : Fin n → Fin d → ℂ) (c : Fin n) :
    (vecCols v).col c = v c := by
  ext r
  simp [Matrix.col_apply]

theorem mul_vecCols_col {d k : ℕ} (M : Matrix (Fin k) (Fin d) ℂ) (v : Fin n → Fin d → ℂ)
    (c : Fin n) : (M * vecCols v).col c = M *ᵥ v c := by
  ext r
  simp [Matrix.col_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem vecCols_mul_diagonal_col {d : ℕ} (v : Fin n → Fin d → ℂ) (lam : Fin n → ℂ) (c : Fin n) :
    (vecCols v * Matrix.diagonal lam).col c = lam c • v c := by
  ext r
  simp [Matrix.col_apply, Matrix.mul_apply, Matrix.diagonal, mul_comm]

theorem isUnit_vecCols_iff_linearIndependent (v : Fin n → Fin n → ℂ) :
    IsUnit (vecCols v) ↔ LinearIndependent ℂ v := by
  have hmul : ∀ c : Fin n → ℂ, vecCols v *ᵥ c = ∑ i : Fin n, c i • v i := by
    intro c
    ext r
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [← Matrix.mulVec_injective_iff_isUnit, Fintype.linearIndependent_iff]
  constructor
  · intro hinj c hc
    have h0 : vecCols v *ᵥ c = vecCols v *ᵥ 0 := by rw [hmul, hc, Matrix.mulVec_zero]
    exact congr_fun (hinj h0)
  · intro hlin c₁ c₂ h
    have hdiff : ∑ i : Fin n, (c₁ - c₂) i • v i = 0 := by
      rw [← hmul, Matrix.mulVec_sub, h, sub_self]
    funext i
    exact sub_eq_zero.mp (hlin (c₁ - c₂) hdiff i)

theorem isUnit_det_vecCols_iff_linearIndependent (v : Fin n → Fin n → ℂ) :
    IsUnit (vecCols v).det ↔ LinearIndependent ℂ v := by
  rw [← Matrix.isUnit_iff_isUnit_det, isUnit_vecCols_iff_linearIndependent]

/-- The eigenstructure assignment pencil `[λ I - A, B]` over `ℂ`. -/
def pencilMatrix (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (lam : ℂ) :
    Matrix (Fin n) (Fin n ⊕ Fin m) ℂ :=
  Matrix.fromCols (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - A.map Complex.ofReal)
    (B.map Complex.ofReal)

theorem pencilMatrix_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (lam : ℂ) :
    pencilMatrix A B lam =
      Matrix.fromCols (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - A.map Complex.ofReal)
        (B.map Complex.ofReal) := by
  rw [pencilMatrix]

@[simp]
lemma pencilMatrix_apply_inl (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (lam : ℂ) (i j : Fin n) :
    pencilMatrix A B lam i (Sum.inl j) =
      (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - A.map Complex.ofReal) i j := by
  rw [pencilMatrix, Matrix.fromCols_apply_inl]

@[simp]
lemma pencilMatrix_apply_inr (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (lam : ℂ) (i : Fin n) (j : Fin m) :
    pencilMatrix A B lam i (Sum.inr j) = (B.map Complex.ofReal) i j := by
  rw [pencilMatrix, Matrix.fromCols_apply_inr]

theorem pencilMatrix_mulVec_sumElim (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (lam : ℂ) (v : Fin n → ℂ) (z : Fin m → ℂ) :
    pencilMatrix A B lam *ᵥ Sum.elim v z =
      (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - A.map Complex.ofReal) *ᵥ v +
        (B.map Complex.ofReal) *ᵥ z := by
  ext i
  simp [pencilMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Kernel parameterization `ker [λ I - A, B] = im [N(λ); M(λ)]`. -/
def IsKernelParam {p : Type*} [Fintype p] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (lam : ℂ)
    (N : Matrix (Fin n) p ℂ) (M : Matrix (Fin m) p ℂ) : Prop :=
  LinearMap.ker (pencilMatrix A B lam).mulVecLin =
    LinearMap.range (Matrix.fromRows N M).mulVecLin

theorem isKernelParam_def {p : Type*} [Fintype p] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (lam : ℂ)
    (N : Matrix (Fin n) p ℂ) (M : Matrix (Fin m) p ℂ) :
    IsKernelParam A B lam N M =
      (LinearMap.ker (pencilMatrix A B lam).mulVecLin =
        LinearMap.range (Matrix.fromRows N M).mulVecLin) := by
  rw [IsKernelParam]

@[simp]
lemma isKernelParam_iff {p : Type*} [Fintype p] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (lam : ℂ)
    (N : Matrix (Fin n) p ℂ) (M : Matrix (Fin m) p ℂ) :
    IsKernelParam A B lam N M ↔
      LinearMap.ker (pencilMatrix A B lam).mulVecLin =
        LinearMap.range (Matrix.fromRows N M).mulVecLin := Iff.rfl

/-- Condition (ii) of Moore's theorem (`thm:moore`): `π` is an involution on `Fin n` pairing
eigenvalues and eigenvectors under complex conjugation. -/
def IsSelfConjugateInvolution (π : Fin n → Fin n) (lam : Fin n → ℂ)
    (v : Fin n → Fin n → ℂ) : Prop :=
  (∀ i, π (π i) = i) ∧ (∀ i, lam (π i) = star (lam i)) ∧ (∀ i, v (π i) = star (v i))

theorem isSelfConjugateInvolution_def (π : Fin n → Fin n) (lam : Fin n → ℂ)
    (v : Fin n → Fin n → ℂ) :
    IsSelfConjugateInvolution π lam v =
      ((∀ i, π (π i) = i) ∧ (∀ i, lam (π i) = star (lam i)) ∧ (∀ i, v (π i) = star (v i))) := by
  rw [IsSelfConjugateInvolution]

@[simp]
lemma isSelfConjugateInvolution_iff (π : Fin n → Fin n) (lam : Fin n → ℂ)
    (v : Fin n → Fin n → ℂ) :
    IsSelfConjugateInvolution π lam v ↔
      (∀ i, π (π i) = i) ∧ (∀ i, lam (π i) = star (lam i)) ∧ (∀ i, v (π i) = star (v i)) :=
  Iff.rfl

/-- Joint involution conjugacy for switched eigenvalue tuples `λ_i ∈ ℂ^Q`
and common eigenvectors `v_i`. -/
def IsTupleConjugateInvolution (π : Fin n → Fin n) (lam : Fin n → Q → ℂ)
    (v : Fin n → Fin n → ℂ) : Prop :=
  (∀ i, π (π i) = i) ∧ (∀ i q, lam (π i) q = star (lam i q)) ∧ (∀ i, v (π i) = star (v i))

theorem isTupleConjugateInvolution_def (π : Fin n → Fin n) (lam : Fin n → Q → ℂ)
    (v : Fin n → Fin n → ℂ) :
    IsTupleConjugateInvolution π lam v =
      ((∀ i, π (π i) = i) ∧ (∀ i q, lam (π i) q = star (lam i q)) ∧
        (∀ i, v (π i) = star (v i))) := by
  rw [IsTupleConjugateInvolution]

@[simp]
lemma isTupleConjugateInvolution_iff (π : Fin n → Fin n) (lam : Fin n → Q → ℂ)
    (v : Fin n → Fin n → ℂ) :
    IsTupleConjugateInvolution π lam v ↔
      (∀ i, π (π i) = i) ∧ (∀ i q, lam (π i) q = star (lam i q)) ∧
        (∀ i, v (π i) = star (v i)) := Iff.rfl

/-- A matrix `M ∈ ℂ^{d × n}` is *conjugation-compatible* with respect to an involution `π` on
`Fin n` if `M.col (π i) = star (M.col i)` for all `i` (Section 2.2). -/
def IsConjugationCompatible {d : ℕ} (π : Fin n → Fin n) (M : Matrix (Fin d) (Fin n) ℂ) : Prop :=
  (∀ i, π (π i) = i) ∧ ∀ i, M.col (π i) = star (M.col i)

theorem isConjugationCompatible_def {d : ℕ} (π : Fin n → Fin n) (M : Matrix (Fin d) (Fin n) ℂ) :
    IsConjugationCompatible π M = ((∀ i, π (π i) = i) ∧ ∀ i, M.col (π i) = star (M.col i)) := by
  rw [IsConjugationCompatible]

@[simp]
lemma isConjugationCompatible_iff {d : ℕ} (π : Fin n → Fin n) (M : Matrix (Fin d) (Fin n) ℂ) :
    IsConjugationCompatible π M ↔ (∀ i, π (π i) = i) ∧ ∀ i, M.col (π i) = star (M.col i) :=
  Iff.rfl

/-- **Definition `def:fbrect` (Feedback rectifiability with `{Λ_q}_{q=1}^Q`)**: the family
`{(A_q, B_q)}_{q ∈ Q}` is feedback rectifiable with prescribed eigenvalue tuples
`lam : Fin n → Q → ℂ` if there exist real feedback matrices `F_q ∈ ℝ^{m × n}` and a linearly
independent set `{v_1, ..., v_n}` in `ℂ^n` such that `(A_q + B_q F_q) v_i = λ_{q,i} v_i` for
all `i` and `q`. -/
def IsFeedbackRectifiable (A : Q → Matrix (Fin n) (Fin n) ℝ) (B : Q → Matrix (Fin n) (Fin m) ℝ)
    (lam : Fin n → Q → ℂ) : Prop :=
  ∃ (F : Q → Matrix (Fin m) (Fin n) ℝ) (v : Fin n → Fin n → ℂ),
    LinearIndependent ℂ v ∧
    ∀ (i : Fin n) (q : Q),
      ((A q + B q * F q).map Complex.ofReal) *ᵥ v i = lam i q • v i

theorem isFeedbackRectifiable_def (A : Q → Matrix (Fin n) (Fin n) ℝ)
    (B : Q → Matrix (Fin n) (Fin m) ℝ) (lam : Fin n → Q → ℂ) :
    IsFeedbackRectifiable A B lam =
      ∃ (F : Q → Matrix (Fin m) (Fin n) ℝ) (v : Fin n → Fin n → ℂ),
        LinearIndependent ℂ v ∧
        ∀ (i : Fin n) (q : Q),
          ((A q + B q * F q).map Complex.ofReal) *ᵥ v i = lam i q • v i := by
  rw [IsFeedbackRectifiable]

/-- Existential feedback rectifiability over a target region `D ⊂ ℂ^Q` (used for the free-pole
nonlinear program in Section 3.3). -/
def IsFeedbackRectifiableOver (A : Q → Matrix (Fin n) (Fin n) ℝ)
    (B : Q → Matrix (Fin n) (Fin m) ℝ) (D : Set (Q → ℂ)) : Prop :=
  ∃ lam : Fin n → Q → ℂ, (∀ i, lam i ∈ D) ∧ IsFeedbackRectifiable A B lam

theorem isFeedbackRectifiableOver_def (A : Q → Matrix (Fin n) (Fin n) ℝ)
    (B : Q → Matrix (Fin n) (Fin m) ℝ) (D : Set (Q → ℂ)) :
    IsFeedbackRectifiableOver A B D =
      ∃ lam : Fin n → Q → ℂ, (∀ i, lam i ∈ D) ∧ IsFeedbackRectifiable A B lam := by
  rw [IsFeedbackRectifiableOver]

end EigenstructureAndRectification

section DataMatrices

variable {n m T : ℕ}

/-- Input data matrix `U = [u_0 ... u_{T-1}]` formed via `Dynamics.hankelWindowNat`. -/
def dataU (u : ℕ → Fin m → ℝ) (T : ℕ) : Matrix (Fin m) (Fin T) ℝ :=
  Dynamics.hankelWindowNat u 0 T

theorem dataU_def (u : ℕ → Fin m → ℝ) (T : ℕ) :
    dataU u T = Dynamics.hankelWindowNat u 0 T := by
  rw [dataU]

@[simp]
lemma dataU_apply (u : ℕ → Fin m → ℝ) (T : ℕ) (r : Fin m) (c : Fin T) :
    dataU u T r c = u c r := by
  simp [dataU, Dynamics.hankelWindowNat_apply]

/-- State data matrix `X = [x_0 ... x_{T-1}]` formed via `Dynamics.hankelWindowNat`. -/
def dataX (x : ℕ → Fin n → ℝ) (T : ℕ) : Matrix (Fin n) (Fin T) ℝ :=
  Dynamics.hankelWindowNat x 0 T

theorem dataX_def (x : ℕ → Fin n → ℝ) (T : ℕ) :
    dataX x T = Dynamics.hankelWindowNat x 0 T := by
  rw [dataX]

@[simp]
lemma dataX_apply (x : ℕ → Fin n → ℝ) (T : ℕ) (r : Fin n) (c : Fin T) :
    dataX x T r c = x c r := by
  simp [dataX, Dynamics.hankelWindowNat_apply]

/-- Shifted state data matrix `X_+ = [x_1 ... x_T]` formed from a trajectory via
`Dynamics.hankelWindowNat`. -/
def dataXPlus (x : ℕ → Fin n → ℝ) (T : ℕ) : Matrix (Fin n) (Fin T) ℝ :=
  Dynamics.hankelWindowNat x 1 T

theorem dataXPlus_def (x : ℕ → Fin n → ℝ) (T : ℕ) :
    dataXPlus x T = Dynamics.hankelWindowNat x 1 T := by
  rw [dataXPlus]

@[simp]
lemma dataXPlus_apply (x : ℕ → Fin n → ℝ) (T : ℕ) (r : Fin n) (c : Fin T) :
    dataXPlus x T r c = x (1 + (c : ℕ)) r := by
  simp [dataXPlus, Dynamics.hankelWindowNat_apply]

/-- Data dynamics identity `X_+ = A X + B U` for any trajectory satisfying
`x_{k+1} = A x_k + B u_k` for `k < T`. -/
theorem dataXPlus_eq_mul_add_mul (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (u : ℕ → Fin m → ℝ) (x : ℕ → Fin n → ℝ) (T : ℕ)
    (hx : ∀ k < T, x (k + 1) = A *ᵥ x k + B *ᵥ u k) :
    dataXPlus x T = A * dataX x T + B * dataU u T :=
  Dynamics.hankelWindowNat_succ_eq A B u x T hx

/-- Full-row-rank data informativity condition `rank [X; U] = n + m`. -/
def IsFullRowRankData (X : Matrix (Fin n) (Fin T) ℝ) (U : Matrix (Fin m) (Fin T) ℝ) : Prop :=
  (Matrix.fromRows X U).rank = n + m

theorem isFullRowRankData_def (X : Matrix (Fin n) (Fin T) ℝ) (U : Matrix (Fin m) (Fin T) ℝ) :
    IsFullRowRankData X U = ((Matrix.fromRows X U).rank = n + m) := by
  rw [IsFullRowRankData]

@[simp]
lemma isFullRowRankData_iff (X : Matrix (Fin n) (Fin T) ℝ) (U : Matrix (Fin m) (Fin T) ℝ) :
    IsFullRowRankData X U ↔ (Matrix.fromRows X U).rank = n + m := Iff.rfl

/-- Consistency set `Σ(D) = {(A, B) : X_+ = A X + B U}` of linear systems compatible with data
`(U, X, X_+)` (Section 3.1). -/
def consistentSet (X : Matrix (Fin n) (Fin T) ℝ) (U : Matrix (Fin m) (Fin T) ℝ)
    (XPlus : Matrix (Fin n) (Fin T) ℝ) :
    Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ) :=
  {p | XPlus = p.1 * X + p.2 * U}

theorem consistentSet_def (X : Matrix (Fin n) (Fin T) ℝ) (U : Matrix (Fin m) (Fin T) ℝ)
    (XPlus : Matrix (Fin n) (Fin T) ℝ) :
    consistentSet X U XPlus = {p | XPlus = p.1 * X + p.2 * U} := by
  rw [consistentSet]

@[simp]
lemma mem_consistentSet_iff (X : Matrix (Fin n) (Fin T) ℝ) (U : Matrix (Fin m) (Fin T) ℝ)
    (XPlus : Matrix (Fin n) (Fin T) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    (A, B) ∈ consistentSet X U XPlus ↔ XPlus = A * X + B * U := Iff.rfl

/-- **Definition `def:informative_rectification`**: the data `{(U_q, X_q, X_+^q)}_{q ∈ Q}` are
*informative for feedback rectification with `{Λ_q}_{q=1}^Q`* if there exist a nonsingular,
conjugation-compatible matrix `V ∈ ℂ^{n × n}` and real feedback matrices `F_q ∈ ℝ^{m × n}` such
that `(A + B F_q) V = V Λ_q` for every `(A, B) ∈ Σ_q(D_q)` and every `q ∈ Q`
(`eq:informative_rectification`). -/
def IsInformativeForRectification {Q : Type*} {n m : ℕ} {T : Q → ℕ}
    (X : (q : Q) → Matrix (Fin n) (Fin (T q)) ℝ)
    (U : (q : Q) → Matrix (Fin m) (Fin (T q)) ℝ)
    (XPlus : (q : Q) → Matrix (Fin n) (Fin (T q)) ℝ)
    (lam : Fin n → Q → ℂ) : Prop :=
  ∃ (π : Fin n → Fin n) (V : Matrix (Fin n) (Fin n) ℂ) (F : Q → Matrix (Fin m) (Fin n) ℝ),
    IsUnit V ∧ IsTupleConjugateInvolution π lam (fun i ↦ V.col i) ∧
      ∀ (q : Q) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ),
        (A, B) ∈ consistentSet (X q) (U q) (XPlus q) →
          ((A + B * F q).map Complex.ofReal) * V = V * Matrix.diagonal (fun i ↦ lam i q)

theorem isInformativeForRectification_def {Q : Type*} {n m : ℕ} {T : Q → ℕ}
    (X : (q : Q) → Matrix (Fin n) (Fin (T q)) ℝ)
    (U : (q : Q) → Matrix (Fin m) (Fin (T q)) ℝ)
    (XPlus : (q : Q) → Matrix (Fin n) (Fin (T q)) ℝ)
    (lam : Fin n → Q → ℂ) :
    IsInformativeForRectification X U XPlus lam =
      ∃ (π : Fin n → Fin n) (V : Matrix (Fin n) (Fin n) ℂ) (F : Q → Matrix (Fin m) (Fin n) ℝ),
        IsUnit V ∧ IsTupleConjugateInvolution π lam (fun i ↦ V.col i) ∧
          ∀ (q : Q) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ),
            (A, B) ∈ consistentSet (X q) (U q) (XPlus q) →
              ((A + B * F q).map Complex.ofReal) * V =
                V * Matrix.diagonal (fun i ↦ lam i q) := by
  rw [IsInformativeForRectification]

/-- Single-mode data-driven assignable eigenvector subspace
`E_q^D(λ) = X_q ker(X_+^q - λ X_q)` (Section 3.1). -/
def dataEigenspaceMode (X XPlus : Matrix (Fin n) (Fin T) ℝ) (lam : ℂ) :
    Submodule ℂ (Fin n → ℂ) :=
  Submodule.map (X.map Complex.ofReal).mulVecLin
    (LinearMap.ker (XPlus.map Complex.ofReal - lam • X.map Complex.ofReal).mulVecLin)

theorem dataEigenspaceMode_def (X XPlus : Matrix (Fin n) (Fin T) ℝ) (lam : ℂ) :
    dataEigenspaceMode X XPlus lam =
      Submodule.map (X.map Complex.ofReal).mulVecLin
        (LinearMap.ker (XPlus.map Complex.ofReal - lam • X.map Complex.ofReal).mulVecLin) := by
  rw [dataEigenspaceMode]

theorem mem_dataEigenspaceMode_iff (X XPlus : Matrix (Fin n) (Fin T) ℝ) (lam : ℂ)
    (v : Fin n → ℂ) :
    v ∈ dataEigenspaceMode X XPlus lam ↔
      ∃ g : Fin T → ℂ,
        (XPlus.map Complex.ofReal - lam • X.map Complex.ofReal) *ᵥ g = 0 ∧
        X.map Complex.ofReal *ᵥ g = v := by
  simp only [dataEigenspaceMode, Submodule.mem_map, LinearMap.mem_ker, Matrix.mulVecLin_apply]

theorem mem_dataEigenspaceMode_iff_sub (X XPlus : Matrix (Fin n) (Fin T) ℝ) (lam : ℂ)
    (v : Fin n → ℂ) :
    v ∈ dataEigenspaceMode X XPlus lam ↔
      ∃ g : Fin T → ℂ,
        (lam • X.map Complex.ofReal - XPlus.map Complex.ofReal) *ᵥ g = 0 ∧
        X.map Complex.ofReal *ᵥ g = v := by
  rw [mem_dataEigenspaceMode_iff]
  refine exists_congr fun g ↦ and_congr_left fun _ ↦ ?_
  rw [show lam • X.map Complex.ofReal - XPlus.map Complex.ofReal =
    -(XPlus.map Complex.ofReal - lam • X.map Complex.ofReal) by abel, Matrix.neg_mulVec,
    neg_eq_zero]

/-- Joint data-driven assignable eigenvector subspace
`E^D(λ) = ⋂_{q ∈ Q} E_q^D(λ_q)` across all switching modes `q ∈ Q` (Section 3.1). -/
def dataEigenspace {Q : Type*} {n : ℕ} {T : Q → ℕ}
    (X XPlus : (q : Q) → Matrix (Fin n) (Fin (T q)) ℝ) (lam : Q → ℂ) :
    Submodule ℂ (Fin n → ℂ) :=
  ⨅ q : Q, dataEigenspaceMode (X q) (XPlus q) (lam q)

theorem dataEigenspace_def {Q : Type*} {n : ℕ} {T : Q → ℕ}
    (X XPlus : (q : Q) → Matrix (Fin n) (Fin (T q)) ℝ) (lam : Q → ℂ) :
    dataEigenspace X XPlus lam = ⨅ q : Q, dataEigenspaceMode (X q) (XPlus q) (lam q) := by
  rw [dataEigenspace]

@[simp]
lemma mem_dataEigenspace_iff {Q : Type*} {n : ℕ} {T : Q → ℕ}
    (X XPlus : (q : Q) → Matrix (Fin n) (Fin (T q)) ℝ) (lam : Q → ℂ) (v : Fin n → ℂ) :
    v ∈ dataEigenspace X XPlus lam ↔ ∀ q, v ∈ dataEigenspaceMode (X q) (XPlus q) (lam q) := by
  rw [dataEigenspace_def, Submodule.mem_iInf]

/-- Full-row-rank left annihilator `L = [L₀, L₁] ∈ ℝ^{r × 2n}` satisfying `L [X; X_+] = 0` and
`ker L = im [X; X_+]` (Equation `eq:left_annihilator`). -/
def IsLeftAnnihilator {r : ℕ} (X XPlus : Matrix (Fin n) (Fin T) ℝ)
    (L₀ L₁ : Matrix (Fin r) (Fin n) ℝ) : Prop :=
  (Matrix.fromCols L₀ L₁).rank = r ∧
    Matrix.fromCols L₀ L₁ * Matrix.fromRows X XPlus = 0 ∧
    LinearMap.ker (Matrix.fromCols L₀ L₁).mulVecLin =
      LinearMap.range (Matrix.fromRows X XPlus).mulVecLin

theorem isLeftAnnihilator_def {r : ℕ} (X XPlus : Matrix (Fin n) (Fin T) ℝ)
    (L₀ L₁ : Matrix (Fin r) (Fin n) ℝ) :
    IsLeftAnnihilator X XPlus L₀ L₁ =
      ((Matrix.fromCols L₀ L₁).rank = r ∧
        Matrix.fromCols L₀ L₁ * Matrix.fromRows X XPlus = 0 ∧
        LinearMap.ker (Matrix.fromCols L₀ L₁).mulVecLin =
          LinearMap.range (Matrix.fromRows X XPlus).mulVecLin) := by
  rw [IsLeftAnnihilator]

/-- Length-independent reduced data pencil `Φ(λ)` stacked from `[L_{q,0} + λ_q L_{q,1}]` over all
modes `q ∈ Q` (Equation `eq:curlyX`). -/
def reducedDataPencil {Q : Type*} {n : ℕ} {r : Q → ℕ}
    (L₀ L₁ : ∀ q, Matrix (Fin (r q)) (Fin n) ℝ) (lam : Q → ℂ) :
    Matrix (Σ q : Q, Fin (r q)) (Fin n) ℂ :=
  Matrix.of fun row col ↦
    ((L₀ row.1).map Complex.ofReal + lam row.1 • (L₁ row.1).map Complex.ofReal) row.2 col

theorem reducedDataPencil_def {Q : Type*} {n : ℕ} {r : Q → ℕ}
    (L₀ L₁ : ∀ q, Matrix (Fin (r q)) (Fin n) ℝ) (lam : Q → ℂ) :
    reducedDataPencil L₀ L₁ lam =
      Matrix.of fun row col ↦
        ((L₀ row.1).map Complex.ofReal + lam row.1 • (L₁ row.1).map Complex.ofReal) row.2 col := by
  rw [reducedDataPencil]

@[simp]
lemma reducedDataPencil_apply {Q : Type*} {n : ℕ} {r : Q → ℕ}
    (L₀ L₁ : ∀ q, Matrix (Fin (r q)) (Fin n) ℝ) (lam : Q → ℂ)
    (q : Q) (i : Fin (r q)) (j : Fin n) :
    reducedDataPencil L₀ L₁ lam ⟨q, i⟩ j =
      ((L₀ q).map Complex.ofReal + lam q • (L₁ q).map Complex.ofReal) i j := by
  rw [reducedDataPencil, Matrix.of_apply]

theorem reducedDataPencil_mulVec_eq_zero_iff {Q : Type*} {n : ℕ} {r : Q → ℕ}
    (L₀ L₁ : ∀ q, Matrix (Fin (r q)) (Fin n) ℝ) (lam : Q → ℂ) (v : Fin n → ℂ) :
    reducedDataPencil L₀ L₁ lam *ᵥ v = 0 ↔
      ∀ q, ((L₀ q).map Complex.ofReal + lam q • (L₁ q).map Complex.ofReal) *ᵥ v = 0 := by
  constructor
  · intro h q
    ext i
    have hi := congr_fun h ⟨q, i⟩
    simpa [Matrix.mulVec, dotProduct] using hi
  · intro h
    ext ⟨q, i⟩
    have hi := congr_fun (h q) i
    simpa [Matrix.mulVec, dotProduct] using hi

/-- Real version of `reducedDataPencil` for real pole tuples `λ ∈ ℝ^Q`
(Sections 3.2 and 3.3). -/
def reducedDataPencilReal {Q : Type*} {n : ℕ} {r : Q → ℕ}
    (L₀ L₁ : ∀ q, Matrix (Fin (r q)) (Fin n) ℝ) (lam : Q → ℝ) :
    Matrix (Σ q : Q, Fin (r q)) (Fin n) ℝ :=
  Matrix.of fun row col ↦ (L₀ row.1 + lam row.1 • L₁ row.1) row.2 col

theorem reducedDataPencilReal_def {Q : Type*} {n : ℕ} {r : Q → ℕ}
    (L₀ L₁ : ∀ q, Matrix (Fin (r q)) (Fin n) ℝ) (lam : Q → ℝ) :
    reducedDataPencilReal L₀ L₁ lam =
      Matrix.of fun row col ↦ (L₀ row.1 + lam row.1 • L₁ row.1) row.2 col := by
  rw [reducedDataPencilReal]

@[simp]
lemma reducedDataPencilReal_apply {Q : Type*} {n : ℕ} {r : Q → ℕ}
    (L₀ L₁ : ∀ q, Matrix (Fin (r q)) (Fin n) ℝ) (lam : Q → ℝ)
    (q : Q) (i : Fin (r q)) (j : Fin n) :
    reducedDataPencilReal L₀ L₁ lam ⟨q, i⟩ j = (L₀ q + lam q • L₁ q) i j := by
  rw [reducedDataPencilReal, Matrix.of_apply]

theorem reducedDataPencilReal_map_ofReal {Q : Type*} {n : ℕ} {r : Q → ℕ}
    (L₀ L₁ : ∀ q, Matrix (Fin (r q)) (Fin n) ℝ) (lam : Q → ℝ) :
    (reducedDataPencilReal L₀ L₁ lam).map Complex.ofReal =
      reducedDataPencil L₀ L₁ (fun q ↦ (lam q : ℂ)) := by
  ext ⟨q, i⟩ j
  simp [reducedDataPencilReal_apply, reducedDataPencil_apply]

end DataMatrices

end Papers.arxiv_2607_19578
