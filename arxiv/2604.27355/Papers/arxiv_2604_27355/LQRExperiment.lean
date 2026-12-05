module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brendan Gould, Chih-Yuan Chiu, Antoine P.
   Leeman, Kyriakos G. Vamvoudakis, Samuel Coogan, Glen Chou, "Over-Approximating Minimizer Sets
   of Constrained Convex Programs with Parametric Uncertainty via Reachability Analysis",
   arXiv:2604.27355v1, https://arxiv.org/abs/2604.27355v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2604_27355.ProblemAndPGD
public import Papers.arxiv_2604_27355.SLSErrorSystem
public import Papers.arxiv_2604_27355.SmoothLinearization

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.2: LQR with Intent Uncertainty

Formalization under standard Lean axioms of Section 6.2 ("LQR with Intent Uncertainty") of
`6_Experiments.tex` (`\label{subsec: ex_lqr}` and
`\label{subsubsec:baseline}`, `\eqref{eq:lqr}`–`\eqref{eq:lqr_pgd}`): double-integrator dynamics
(`lqrDynA`, `lqrDynB`, `lqrStateCostQ`, `lqrControlCostR`), trajectory indexing (`LqrIdx`,
`lqrIdxEquiv`, `lqrDim_ten`), corrected Hessians (`lqrHessQ`, `lqrHessR`, `lqrHess`), stagewise
cost expansion (`lqrObj_eq_stagewise_sum`), regularity assumptions (`paramAssumptions_lqrTheta`,
`objAssumptions_lqrObj`), `lqr_pgdContractRate`, exact affine projection
(`metricProj_lqrConstraint`) and PGD update (`pgdStep_lqr`), KKT saddle invertibility
(`isUnit_lqrKktMat`), `HasDerivAt` sensitivity (`hasDerivAt_xiStar_lqr`), operator norm and MVT
baseline bounds `320 / 9` at `T = 10` (`lqr_baseline_bound_ten`, `norm_xiStar_lqr_sub_le_ten`),
and compiled-source discrepancy counterexamples (`lqrHessRTypo`,
`erratum_lqr_HR_terminal_QT_counterexample`, `erratum_lqr_terminal_double_count_counterexample`,
`erratum_lqr_baseline_sens_opNorm_eq_counterexample`).
-/

public section

noncomputable section

open Filter Matrix Metric Set TauCeti Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2604_27355

/-! ### 1. Double-Integrator Dynamics and Trajectory Indexing -/

section DynamicsAndIndexing

/-- Discrete-time double-integrator state transition matrix $A_t \in \mathbb{R}^{4 \times 4}$. -/
def lqrDynA : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, 1, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, 1]]

/-- Definitional formula for `lqrDynA`. -/
theorem lqrDynA_def :
    lqrDynA = Matrix.of ![![1, 1, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, 1]] := by
  rfl

/-- Entry evaluation for `lqrDynA`. -/
@[simp] theorem lqrDynA_apply (i j : Fin 4) :
    lqrDynA i j =
      (Matrix.of ![![1, 1, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, 1]]) i j := by
  rfl

/-- Discrete-time double-integrator control input matrix $B_t \in \mathbb{R}^{4 \times 2}$. -/
def lqrDynB : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of ![![0, 0], ![1, 0], ![0, 0], ![0, 1]]

/-- Definitional formula for `lqrDynB`. -/
theorem lqrDynB_def : lqrDynB = Matrix.of ![![0, 0], ![1, 0], ![0, 0], ![0, 1]] := by rfl

/-- Entry evaluation for `lqrDynB`. -/
@[simp] theorem lqrDynB_apply (i : Fin 4) (j : Fin 2) :
    lqrDynB i j = (Matrix.of ![![0, 0], ![1, 0], ![0, 0], ![0, 1]]) i j := by rfl

/-- Stage and terminal state cost weight matrix $Q_t = 0.1 I_4$. -/
def lqrStateCostQ : Matrix (Fin 4) (Fin 4) ℝ := (0.1 : ℝ) • 1

/-- Definitional formula for `lqrStateCostQ`. -/
theorem lqrStateCostQ_def : lqrStateCostQ = (0.1 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by rfl

/-- Entry evaluation for `lqrStateCostQ`. -/
@[simp] theorem lqrStateCostQ_apply (i j : Fin 4) :
    lqrStateCostQ i j = if i = j then (0.1 : ℝ) else 0 := by
  rw [lqrStateCostQ_def, Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> simp

/-- Stage control cost weight matrix $R_t = 0.1 I_2$. -/
def lqrControlCostR : Matrix (Fin 2) (Fin 2) ℝ := (0.1 : ℝ) • 1

/-- Definitional formula for `lqrControlCostR`. -/
theorem lqrControlCostR_def : lqrControlCostR = (0.1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rfl

/-- Entry evaluation for `lqrControlCostR`. -/
@[simp] theorem lqrControlCostR_apply (i j : Fin 2) :
    lqrControlCostR i j = if i = j then (0.1 : ℝ) else 0 := by
  rw [lqrControlCostR_def, Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> simp

/-- Structured state-control trajectory index splitting $T + 1$ states and $T$ controls. -/
abbrev LqrIdx (T : ℕ) : Type := (Fin (T + 1) × Fin 4) ⊕ (Fin T × Fin 2)

/-- Interleaved trajectory bijection $(x_0, u_0, \ldots, x_{T-1}, u_{T-1}, x_T)$ between
`LqrIdx T` and `Fin (4 * (T + 1) + 2 * T)`. -/
def lqrIdxEquiv (T : ℕ) : LqrIdx T ≃ Fin (4 * (T + 1) + 2 * T) where
  toFun
    | Sum.inl (t, i) => ⟨6 * t.val + i.val, by omega⟩
    | Sum.inr (t, j) => ⟨6 * t.val + 4 + j.val, by omega⟩
  invFun k :=
    if h : k.val < 6 * T then
      if hr : k.val % 6 < 4 then Sum.inl (⟨k.val / 6, by omega⟩, ⟨k.val % 6, hr⟩)
      else Sum.inr (⟨k.val / 6, by omega⟩, ⟨k.val % 6 - 4, by omega⟩)
    else Sum.inl (⟨T, Nat.lt_succ_self T⟩, ⟨k.val - 6 * T, by omega⟩)
  left_inv x := by
    rcases x with ⟨t, i⟩ | ⟨t, j⟩
    · by_cases ht : t.val < T
      · have h1 : 6 * t.val + i.val < 6 * T := by omega
        have hr : (6 * t.val + i.val) % 6 < 4 := by omega
        simp only [h1, ↓reduceDIte, hr]
        exact congrArg Sum.inl (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
      · have h1 : ¬ 6 * t.val + i.val < 6 * T := by omega
        simp only [h1, ↓reduceDIte]
        exact congrArg Sum.inl (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
    · have h1 : 6 * t.val + 4 + j.val < 6 * T := by omega
      have hr : ¬ (6 * t.val + 4 + j.val) % 6 < 4 := by omega
      simp only [h1, ↓reduceDIte, hr]
      exact congrArg Sum.inr (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
  right_inv k := by
    by_cases h : k.val < 6 * T
    · by_cases hr : k.val % 6 < 4 <;>
        simp only [h, ↓reduceDIte, hr] <;> exact Fin.ext (by dsimp; omega)
    · simp only [h, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)

/-- Forward evaluation of `lqrIdxEquiv` on state coordinates. -/
@[simp] theorem lqrIdxEquiv_inl (T : ℕ) (t : Fin (T + 1)) (i : Fin 4) :
    lqrIdxEquiv T (Sum.inl (t, i)) = ⟨6 * t.val + i.val, by omega⟩ := by rfl

/-- Forward evaluation of `lqrIdxEquiv` on control coordinates. -/
@[simp] theorem lqrIdxEquiv_inr (T : ℕ) (t : Fin T) (j : Fin 2) :
    lqrIdxEquiv T (Sum.inr (t, j)) = ⟨6 * t.val + 4 + j.val, by omega⟩ := by rfl

/-- Concrete dimension identity `4 * (10 + 1) + 2 * 10 = 64` for horizon `T = 10`. -/
theorem lqrDim_ten : 4 * (10 + 1) + 2 * 10 = 64 := rfl

end DynamicsAndIndexing

/-! ### 2. Quadratic Hessian, Objective, Parameter Uncertainty Set, and Contraction Rate -/

section ObjectiveAndRegularity

/-- State-cost Hessian $H_Q = \mathrm{blkdiag}(Q_0, O, \ldots, Q_{T-1}, O, Q_T)$. -/
def lqrHessQ (T : ℕ) : Matrix (Fin (4 * (T + 1) + 2 * T)) (Fin (4 * (T + 1) + 2 * T)) ℝ :=
  Matrix.diagonal fun k ↦ match (lqrIdxEquiv T).symm k with
    | Sum.inl (_, i) => lqrStateCostQ i i | Sum.inr _ => 0

/-- Definitional formula for `lqrHessQ`. -/
theorem lqrHessQ_def (T : ℕ) : lqrHessQ T = Matrix.diagonal fun k ↦
    match (lqrIdxEquiv T).symm k with | Sum.inl (_, i) => lqrStateCostQ i i | Sum.inr _ => 0 := by
  rfl

/-- Entry evaluation for `lqrHessQ`. -/
@[simp] theorem lqrHessQ_apply (T : ℕ) (i j : Fin (4 * (T + 1) + 2 * T)) :
    lqrHessQ T i j = if i = j then (match (lqrIdxEquiv T).symm i with
      | Sum.inl (_, p) => lqrStateCostQ p p | Sum.inr _ => 0) else 0 := by
  rw [lqrHessQ_def, Matrix.diagonal_apply]

/-- Corrected control-cost Hessian $H_R = \mathrm{blkdiag}(O, R_0, \ldots, O, R_{T-1}, O)$,
vanishing on all state blocks including the terminal state $x_T$. -/
def lqrHessR (T : ℕ) : Matrix (Fin (4 * (T + 1) + 2 * T)) (Fin (4 * (T + 1) + 2 * T)) ℝ :=
  Matrix.diagonal fun k ↦ match (lqrIdxEquiv T).symm k with
    | Sum.inl _ => 0 | Sum.inr (_, j) => lqrControlCostR j j

/-- Definitional formula for `lqrHessR`. -/
theorem lqrHessR_def (T : ℕ) : lqrHessR T = Matrix.diagonal fun k ↦
    match (lqrIdxEquiv T).symm k with | Sum.inl _ => 0 | Sum.inr (_, j) => lqrControlCostR j j := by
  rfl

/-- Entry evaluation for `lqrHessR`. -/
@[simp] theorem lqrHessR_apply (T : ℕ) (i j : Fin (4 * (T + 1) + 2 * T)) :
    lqrHessR T i j = if i = j then (match (lqrIdxEquiv T).symm i with
      | Sum.inl _ => 0 | Sum.inr (_, q) => lqrControlCostR q q) else 0 := by
  rw [lqrHessR_def, Matrix.diagonal_apply]

/-- Parameterized LQR Hessian $H(\theta_0) := H_Q + \theta_0 H_R$. -/
def lqrHess (T : ℕ) (θ₀ : ℝ) :
    Matrix (Fin (4 * (T + 1) + 2 * T)) (Fin (4 * (T + 1) + 2 * T)) ℝ :=
  lqrHessQ T + θ₀ • lqrHessR T

/-- Definitional formula for `lqrHess`. -/
theorem lqrHess_def (T : ℕ) (θ₀ : ℝ) : lqrHess T θ₀ = lqrHessQ T + θ₀ • lqrHessR T := by rfl

private def lqrHessDiag (T : ℕ) (θ₀ : ℝ) (k : Fin (4 * (T + 1) + 2 * T)) : ℝ :=
  match (lqrIdxEquiv T).symm k with | Sum.inl _ => (0.1 : ℝ) | Sum.inr _ => θ₀ * (0.1 : ℝ)

private lemma lqrHess_eq_diagonal (T : ℕ) (θ₀ : ℝ) :
    lqrHess T θ₀ = Matrix.diagonal (lqrHessDiag T θ₀) := by
  rw [lqrHess_def, lqrHessQ_def, lqrHessR_def]; ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.diagonal_apply, lqrHessDiag]
  split_ifs with hij
  · rcases (lqrIdxEquiv T).symm i with ⟨_, p⟩ | ⟨_, q⟩ <;> simp
  · ring

/-- Entry evaluation of `lqrHess T θ₀`. -/
@[simp] theorem lqrHess_apply (T : ℕ) (θ₀ : ℝ) (i j : Fin (4 * (T + 1) + 2 * T)) :
    lqrHess T θ₀ i j = if i = j then (match (lqrIdxEquiv T).symm i with
      | Sum.inl _ => (0.1 : ℝ) | Sum.inr _ => θ₀ * (0.1 : ℝ)) else 0 := by
  rw [lqrHess_eq_diagonal, Matrix.diagonal_apply]; rfl

/-- Symmetry of `lqrHess T θ₀`. -/
@[simp] theorem lqrHess_isSymm (T : ℕ) (θ₀ : ℝ) : (lqrHess T θ₀).IsSymm := by
  rw [lqrHess_eq_diagonal]; exact Matrix.isSymm_diagonal _

/-- Parameterized LQR objective $J_{\mathrm{LQR}}(\xi, \theta) := \frac{1}{2} \xi^\top
H(\theta_0) \xi$. -/
def lqrObj (T : ℕ) (ξ : EuclideanSpace ℝ (Fin (4 * (T + 1) + 2 * T)))
    (θ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / 2 : ℝ) * (ξ.ofLp ⬝ᵥ (lqrHess T (θ 0) *ᵥ ξ.ofLp))

/-- Unapplied definitional formula for `lqrObj`. -/
theorem lqrObj_def (T : ℕ) :
    lqrObj T = fun ξ θ ↦ (1 / 2 : ℝ) * (ξ.ofLp ⬝ᵥ (lqrHess T (θ 0) *ᵥ ξ.ofLp)) := by rfl

/-- Applied formula for `lqrObj`. -/
@[simp] theorem lqrObj_apply (T : ℕ) (ξ : EuclideanSpace ℝ (Fin (4 * (T + 1) + 2 * T)))
    (θ : EuclideanSpace ℝ (Fin 1)) :
    lqrObj T ξ θ = (1 / 2 : ℝ) * (ξ.ofLp ⬝ᵥ (lqrHess T (θ 0) *ᵥ ξ.ofLp)) := by rfl

/-- Intent uncertainty interval $\Theta_{\mathrm{LQR}} = \{\theta \in \mathbb{R}^1 :
\theta_0 \in [0.9, 1.1]\}$. -/
def lqrTheta : Set (EuclideanSpace ℝ (Fin 1)) := {θ | θ 0 ∈ Set.Icc (0.9 : ℝ) 1.1}

/-- Definitional formula for `lqrTheta`. -/
theorem lqrTheta_def :
    lqrTheta = {θ : EuclideanSpace ℝ (Fin 1) | θ 0 ∈ Set.Icc (0.9 : ℝ) 1.1} := by rfl

/-- Membership characterization for `lqrTheta`. -/
@[simp] theorem mem_lqrTheta_iff (θ : EuclideanSpace ℝ (Fin 1)) :
    θ ∈ lqrTheta ↔ θ 0 ∈ Set.Icc (0.9 : ℝ) 1.1 := by rfl

/-- `lqrTheta` satisfies `ParamAssumptions` (nonempty, convex, compact). -/
theorem paramAssumptions_lqrTheta : ParamAssumptions lqrTheta := by
  have hclosed : IsClosed lqrTheta := isClosed_Icc.preimage (EuclideanSpace.proj 0).continuous
  have hbdd : Bornology.IsBounded lqrTheta :=
    isBounded_iff_forall_norm_le.mpr ⟨1.1, fun θ hθ ↦ by
      rw [mem_lqrTheta_iff, Set.mem_Icc] at hθ
      have hsq : ‖θ‖ ^ 2 = (θ 0) ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]; simp
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 (by nlinarith [hθ.1, hθ.2])⟩
  refine ⟨⟨WithLp.toLp 2 ![1], by norm_num [lqrTheta]⟩,
    fun _ h₁ _ h₂ a b ha hb hab ↦ convex_Icc (0.9 : ℝ) 1.1 h₁ h₂ ha hb hab,
    Metric.isCompact_of_isClosed_isBounded hclosed hbdd⟩

private lemma dotProduct_diagonal_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d x y : ι → ℝ) : x ⬝ᵥ (Matrix.diagonal d *ᵥ y) = ∑ k, d k * (x k * y k) := by
  simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Stagewise trajectory cost expansion of `lqrObj T ξ θ`:
$$\frac{1}{2} x_T^\top Q x_T + \frac{1}{2} \sum_{t=0}^{T-1}
(x_t^\top Q x_t + \theta_0 u_t^\top R u_t).$$ -/
theorem lqrObj_eq_stagewise_sum (T : ℕ) (ξ : EuclideanSpace ℝ (Fin (4 * (T + 1) + 2 * T)))
    (θ : EuclideanSpace ℝ (Fin 1)) :
    let x : Fin (T + 1) → Fin 4 → ℝ := fun t p ↦ ξ.ofLp (lqrIdxEquiv T (Sum.inl (t, p)))
    let u : Fin T → Fin 2 → ℝ := fun t q ↦ ξ.ofLp (lqrIdxEquiv T (Sum.inr (t, q)))
    lqrObj T ξ θ =
      (1 / 2 : ℝ) * (x (Fin.last T) ⬝ᵥ (lqrStateCostQ *ᵥ x (Fin.last T))) +
      (1 / 2 : ℝ) * ∑ t : Fin T,
        (x t.castSucc ⬝ᵥ (lqrStateCostQ *ᵥ x t.castSucc) +
          θ 0 * (u t ⬝ᵥ (lqrControlCostR *ᵥ u t))) := by
  intro x u
  rw [lqrObj_apply, lqrHess_eq_diagonal, dotProduct_diagonal_mulVec,
    ← Equiv.sum_comp (lqrIdxEquiv T), Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type, Fin.sum_univ_castSucc]
  have hQ : ∀ t : Fin (T + 1),
      x t ⬝ᵥ (lqrStateCostQ *ᵥ x t) = ∑ p : Fin 4, (0.1 : ℝ) * (x t p * x t p) := fun t ↦ by
    rw [lqrStateCostQ_def, Matrix.smul_mulVec, dotProduct_smul, Matrix.one_mulVec,
      dotProduct, smul_eq_mul, Finset.mul_sum]
  have hR : ∀ t : Fin T,
      u t ⬝ᵥ (lqrControlCostR *ᵥ u t) = ∑ q : Fin 2, (0.1 : ℝ) * (u t q * u t q) := fun t ↦ by
    rw [lqrControlCostR_def, Matrix.smul_mulVec, dotProduct_smul, Matrix.one_mulVec,
      dotProduct, smul_eq_mul, Finset.mul_sum]
  have hsum_u :
      ∑ t : Fin T, ∑ q : Fin 2, (θ 0 * 0.1) * (u t q * u t q) =
      ∑ t : Fin T, θ 0 * ∑ q : Fin 2, (0.1 : ℝ) * (u t q * u t q) :=
    Finset.sum_congr rfl fun t _ ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
  simp only [lqrHessDiag, Equiv.symm_apply_apply, hQ, hR, x, u]
  rw [hsum_u, Finset.sum_add_distrib]
  ring

/-- Uniform Rayleigh bounds `0.09 ‖ξ‖² ≤ ξᵀ H(θ₀) ξ ≤ 0.11 ‖ξ‖²` for `θ₀ ∈ [0.9, 1.1]`. -/
theorem lqrHess_rayleigh_bounds (T : ℕ) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Icc (0.9 : ℝ) 1.1)
    (ξ : EuclideanSpace ℝ (Fin (4 * (T + 1) + 2 * T))) :
    0.09 * ‖ξ‖ ^ 2 ≤ ξ.ofLp ⬝ᵥ (lqrHess T θ₀ *ᵥ ξ.ofLp) ∧
      ξ.ofLp ⬝ᵥ (lqrHess T θ₀ *ᵥ ξ.ofLp) ≤ 0.11 * ‖ξ‖ ^ 2 := by
  have hquad : ξ.ofLp ⬝ᵥ (lqrHess T θ₀ *ᵥ ξ.ofLp) =
      ∑ k, lqrHessDiag T θ₀ k * (ξ.ofLp k) ^ 2 := by
    rw [lqrHess_eq_diagonal, dotProduct_diagonal_mulVec]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hnorm : ‖ξ‖ ^ 2 = ∑ k, (ξ.ofLp k) ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]
  have hdiag : ∀ k, (0.09 : ℝ) ≤ lqrHessDiag T θ₀ k ∧ lqrHessDiag T θ₀ k ≤ 0.11 := fun k ↦ by
    dsimp only [lqrHessDiag]; rcases (lqrIdxEquiv T).symm k with _ | _
    · constructor <;> norm_num
    · constructor <;> nlinarith [hθ₀.1, hθ₀.2]
  rw [hquad, hnorm, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hdiag k).1 (sq_nonneg _),
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hdiag k).2 (sq_nonneg _)⟩

/-- Positive definiteness of `lqrHess T θ₀` for every `θ₀ > 0`. -/
theorem lqrHess_posDef (T : ℕ) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) : (lqrHess T θ₀).PosDef := by
  rw [lqrHess_eq_diagonal, Matrix.posDef_diagonal_iff]
  intro k; dsimp only [lqrHessDiag]
  rcases (lqrIdxEquiv T).symm k with _ | _ <;> [norm_num; positivity]

/-- Exact gradient of `lqrObj T`: `∇_ξ J_LQR(ξ, θ) = H(θ₀) ξ`. -/
theorem gradXi_lqrObj (T : ℕ) (ξ : EuclideanSpace ℝ (Fin (4 * (T + 1) + 2 * T)))
    (θ : EuclideanSpace ℝ (Fin 1)) :
    gradXi (lqrObj T) ξ θ = WithLp.toLp 2 (lqrHess T (θ 0) *ᵥ ξ.ofLp) := by
  let n := 4 * (T + 1) + 2 * T
  have hobj : (fun z : EuclideanSpace ℝ (Fin n) ↦ lqrObj T z θ) =
      fun z ↦ ∑ k : Fin n, (1 / 2 : ℝ) * lqrHessDiag T (θ 0) k * (z.ofLp k) ^ 2 := by
    ext1 z; rw [lqrObj_apply, lqrHess_eq_diagonal, dotProduct_diagonal_mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hsum : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ lqrObj T z θ)
      (innerSL ℝ (WithLp.toLp 2 (lqrHess T (θ 0) *ᵥ ξ.ofLp))) ξ := by
    rw [hobj]
    refine (HasFDerivAt.fun_sum fun k _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) k).hasFDerivAt.pow 2).const_mul
        ((1 / 2 : ℝ) * lqrHessDiag T (θ 0) k)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, PiLp.proj_apply,
      innerSL_apply_apply, PiLp.inner_apply, lqrHess_eq_diagonal, Matrix.mulVec_diagonal,
      RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [gradXi_def]
  exact ((hasGradientAt_iff_hasFDerivAt).mpr (by convert hsum using 1; ext1 v; simp)).gradient

private lemma lqrObj_taylor_identity (T : ℕ)
    (ξ ξ' : EuclideanSpace ℝ (Fin (4 * (T + 1) + 2 * T))) (θ : EuclideanSpace ℝ (Fin 1)) :
    lqrObj T ξ' θ = lqrObj T ξ θ + ⟪gradXi (lqrObj T) ξ θ, ξ' - ξ⟫_ℝ +
      (1 / 2 : ℝ) * ((ξ' - ξ).ofLp ⬝ᵥ (lqrHess T (θ 0) *ᵥ (ξ' - ξ).ofLp)) := by
  rw [gradXi_lqrObj, lqrObj_apply, lqrObj_apply, lqrHess_eq_diagonal, dotProduct_diagonal_mulVec,
    dotProduct_diagonal_mulVec, dotProduct_diagonal_mulVec, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.mulVec_diagonal, PiLp.sub_apply]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma lqrObj_contDiff_and_lipschitz (T : ℕ) :
    ContDiff ℝ 2 (Function.uncurry (lqrObj T)) ∧
      ∃ L₂ : ℝ≥0, LipschitzWith L₂ (fderiv ℝ (fderiv ℝ (Function.uncurry (lqrObj T)))) := by
  let n := 4 * (T + 1) + 2 * T
  let E := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)
  let projX : Fin n → E →L[ℝ] ℝ :=
    fun k ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) k).comp (ContinuousLinearMap.fst ℝ _ _)
  let projTh : E →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).comp (ContinuousLinearMap.snd ℝ _ _)
  let cQ : Fin n → ℝ := fun k ↦ match (lqrIdxEquiv T).symm k with
    | Sum.inl _ => (0.05 : ℝ) | Sum.inr _ => 0
  let cR : Fin n → ℝ := fun k ↦ match (lqrIdxEquiv T).symm k with
    | Sum.inl _ => 0 | Sum.inr _ => (0.05 : ℝ)
  let Q : (Fin n → ℝ) → E → ℝ := fun c p ↦ ∑ k : Fin n, c k * (projX k p) ^ 2
  let LQ : (Fin n → ℝ) → E →L[ℝ] (E →L[ℝ] ℝ) :=
    fun c ↦ ∑ k : Fin n, (2 * c k) • (projX k).smulRight (projX k)
  have hQ_c2 : ∀ c, ContDiff ℝ 2 (Q c) :=
    fun c ↦ ContDiff.sum fun k _ ↦ contDiff_const.mul ((projX k).contDiff.pow 2)
  have hQ_fd : ∀ c (p : E), HasFDerivAt (Q c) (LQ c p) p := fun c p ↦ by
    refine (HasFDerivAt.fun_sum fun k _ ↦
      ((projX k).hasFDerivAt.pow 2).const_mul (c k)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [LQ, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.smulRight_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hfun : Function.uncurry (lqrObj T) = fun p : E ↦ Q cQ p + projTh p * Q cR p := by
    ext1 p
    rw [Function.uncurry_apply_pair, lqrObj_apply, lqrHess_eq_diagonal, dotProduct_diagonal_mulVec,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [Q, projX, projTh, cQ, cR, ContinuousLinearMap.comp_apply, PiLp.proj_apply]
    change (1 / 2 : ℝ) * (lqrHessDiag T (p.2.ofLp 0) k * (p.1.ofLp k * p.1.ofLp k)) =
      (match (lqrIdxEquiv T).symm k with | Sum.inl _ => (0.05 : ℝ) | Sum.inr _ => 0) *
        (p.1.ofLp k) ^ 2 + p.2.ofLp 0 * ((match (lqrIdxEquiv T).symm k with
        | Sum.inl _ => 0 | Sum.inr _ => (0.05 : ℝ)) * (p.1.ofLp k) ^ 2)
    dsimp only [lqrHessDiag]; cases (lqrIdxEquiv T).symm k <;> ring
  have hfd1 : fderiv ℝ (Function.uncurry (lqrObj T)) =
      fun p ↦ LQ cQ p + ((Q cR p) • projTh + (projTh p) • LQ cR p) := funext fun p ↦ by
    rw [hfun]
    exact ((hQ_fd cQ p).add ((projTh.hasFDerivAt.mul (hQ_fd cR p)).congr_fderiv
      (by rw [add_comm]))).fderiv
  have hfd2 : fderiv ℝ (fderiv ℝ (Function.uncurry (lqrObj T))) =
      fun p ↦ LQ cQ +
        ((LQ cR p).smulRight projTh + projTh.smulRight (LQ cR p) + (projTh p) • LQ cR) :=
    funext fun p ↦ by
      rw [hfd1]
      have h2 :=
        ((hQ_fd cR p).smul_const projTh).add (projTh.hasFDerivAt.smul (LQ cR).hasFDerivAt)
      refine (((LQ cQ).hasFDerivAt.add h2).congr_fderiv
        (ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_)).fderiv
      simp; abel
  refine ⟨by rw [hfun]; exact (hQ_c2 cQ).add (projTh.contDiff.mul (hQ_c2 cR)),
    ‖LQ cR‖₊ * ‖projTh‖₊ + ‖projTh‖₊ * ‖LQ cR‖₊ + ‖projTh‖₊ * ‖LQ cR‖₊, ?_⟩
  rw [hfd2]
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [dist_add_left, dist_eq_norm, dist_eq_norm]
  have hsub :
      ((LQ cR p).smulRight projTh + projTh.smulRight (LQ cR p) + (projTh p) • LQ cR) -
      ((LQ cR q).smulRight projTh + projTh.smulRight (LQ cR q) + (projTh q) • LQ cR) =
      (LQ cR (p - q)).smulRight projTh + projTh.smulRight (LQ cR (p - q)) +
        (projTh (p - q)) • LQ cR := by
    apply ContinuousLinearMap.ext; intro u
    apply ContinuousLinearMap.ext; intro v
    simp [map_sub]; ring
  rw [hsub]
  have h1 : ‖(LQ cR (p - q)).smulRight projTh‖ ≤ ‖LQ cR‖ * ‖projTh‖ * ‖p - q‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
      Real.norm_eq_abs, abs_mul]
    have ha : |LQ cR (p - q) u| ≤ ‖LQ cR‖ * ‖p - q‖ * ‖u‖ :=
      (Real.norm_eq_abs _ ▸ (LQ cR (p - q)).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right ((LQ cR).le_opNorm (p - q)) (norm_nonneg u))
    have hb : |projTh v| ≤ ‖projTh‖ * ‖v‖ := Real.norm_eq_abs _ ▸ projTh.le_opNorm v
    calc |LQ cR (p - q) u| * |projTh v|
        ≤ (‖LQ cR‖ * ‖p - q‖ * ‖u‖) * (‖projTh‖ * ‖v‖) :=
          mul_le_mul ha hb (abs_nonneg _) (by positivity)
      _ = ‖LQ cR‖ * ‖projTh‖ * ‖p - q‖ * ‖u‖ * ‖v‖ := by ring
  have h2 : ‖projTh.smulRight (LQ cR (p - q))‖ ≤ ‖projTh‖ * ‖LQ cR‖ * ‖p - q‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
      Real.norm_eq_abs, abs_mul]
    have ha : |projTh u| ≤ ‖projTh‖ * ‖u‖ := Real.norm_eq_abs _ ▸ projTh.le_opNorm u
    have hb : |LQ cR (p - q) v| ≤ ‖LQ cR‖ * ‖p - q‖ * ‖v‖ :=
      (Real.norm_eq_abs _ ▸ (LQ cR (p - q)).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right ((LQ cR).le_opNorm (p - q)) (norm_nonneg v))
    calc |projTh u| * |LQ cR (p - q) v|
        ≤ (‖projTh‖ * ‖u‖) * (‖LQ cR‖ * ‖p - q‖ * ‖v‖) :=
          mul_le_mul ha hb (abs_nonneg _) (by positivity)
      _ = ‖projTh‖ * ‖LQ cR‖ * ‖p - q‖ * ‖u‖ * ‖v‖ := by ring
  have h3 : ‖(projTh (p - q)) • LQ cR‖ ≤ ‖projTh‖ * ‖LQ cR‖ * ‖p - q‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have ha : |projTh (p - q)| ≤ ‖projTh‖ * ‖p - q‖ := Real.norm_eq_abs _ ▸ projTh.le_opNorm (p - q)
    calc |projTh (p - q)| * ‖LQ cR‖
        ≤ (‖projTh‖ * ‖p - q‖) * ‖LQ cR‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg _)
      _ = ‖projTh‖ * ‖LQ cR‖ * ‖p - q‖ := by ring
  have htri : ‖(LQ cR (p - q)).smulRight projTh + projTh.smulRight (LQ cR (p - q)) +
        (projTh (p - q)) • LQ cR‖ ≤
      ‖(LQ cR (p - q)).smulRight projTh‖ + ‖projTh.smulRight (LQ cR (p - q))‖ +
        ‖(projTh (p - q)) • LQ cR‖ :=
    (norm_add_le _ ((projTh (p - q)) • LQ cR)).trans (add_le_add (norm_add_le _ _) le_rfl)
  calc _ ≤ ‖LQ cR‖ * ‖projTh‖ * ‖p - q‖ + ‖projTh‖ * ‖LQ cR‖ * ‖p - q‖ +
        ‖projTh‖ * ‖LQ cR‖ * ‖p - q‖ := htri.trans (by linarith)
    _ = ((‖LQ cR‖₊ * ‖projTh‖₊ + ‖projTh‖₊ * ‖LQ cR‖₊ + ‖projTh‖₊ * ‖LQ cR‖₊ : ℝ≥0) : ℝ) *
        ‖p - q‖ := by
      simp only [NNReal.coe_add, NNReal.coe_mul, coe_nnNorm]; ring

/-- `lqrObj T` satisfies `ObjAssumptions (lqrObj T) lqrTheta 0.09 0.11`. -/
theorem objAssumptions_lqrObj (T : ℕ) : ObjAssumptions (lqrObj T) lqrTheta 0.09 0.11 := by
  obtain ⟨hc2, hlip⟩ := lqrObj_contDiff_and_lipschitz T
  refine ⟨by norm_num, by norm_num, hc2, hlip, ?_, ?_⟩
  · intro θ hθ ξ ξ'
    have hray := (lqrHess_rayleigh_bounds T hθ (ξ' - ξ)).1
    rw [lqrObj_taylor_identity T ξ ξ' θ]; linarith
  · intro θ hθ ξ ξ'
    have hray := (lqrHess_rayleigh_bounds T hθ (ξ' - ξ)).2
    rw [lqrObj_taylor_identity T ξ ξ' θ]; linarith

/-- Uniform PGD contraction rate `pgdContractRate 0.09 0.11 9.9 10.1 = 0.111 < 1`
with `10.1 < 2 / 0.11`. -/
theorem lqr_pgdContractRate :
    pgdContractRate 0.09 0.11 9.9 10.1 = 0.111 ∧
      pgdContractRate 0.09 0.11 9.9 10.1 < 1 ∧ (10.1 : ℝ) < 2 / 0.11 := by
  norm_num [pgdContractRate_def]

end ObjectiveAndRegularity

/-! ### 3. Affine Dynamics Constraints and Exact Projection Formula -/

section ConstraintsAndProjection

/-- Equality-constraint matrix $M$ encoding $x_0 = \bar{x}_0$ and
$x_{t+1} - A x_t - B u_t = 0$. -/
def lqrConstraintMat (T : ℕ) : Matrix (Fin (T + 1) × Fin 4) (Fin (4 * (T + 1) + 2 * T)) ℝ :=
  Matrix.of fun (t, i) k ↦ Fin.cases
    (fun j ↦ match (lqrIdxEquiv T).symm j with
      | Sum.inl (s, p) => if s = 0 ∧ i = p then 1 else 0 | Sum.inr _ => 0)
    (fun m j ↦ match (lqrIdxEquiv T).symm j with
      | Sum.inl (s, p) => if s = m.succ then (if i = p then 1 else 0)
        else if s = m.castSucc then -lqrDynA i p else 0
      | Sum.inr (s, q) => if s = m then -lqrDynB i q else 0) t k

/-- Definitional formula for `lqrConstraintMat`. -/
theorem lqrConstraintMat_def (T : ℕ) :
    lqrConstraintMat T = Matrix.of fun (t, i) k ↦ Fin.cases
      (fun j ↦ match (lqrIdxEquiv T).symm j with
        | Sum.inl (s, p) => if s = 0 ∧ i = p then 1 else 0 | Sum.inr _ => 0)
      (fun m j ↦ match (lqrIdxEquiv T).symm j with
        | Sum.inl (s, p) => if s = m.succ then (if i = p then 1 else 0)
          else if s = m.castSucc then -lqrDynA i p else 0
        | Sum.inr (s, q) => if s = m then -lqrDynB i q else 0) t k := by rfl

/-- Initial-step row evaluation of `lqrConstraintMat T *ᵥ v`. -/
@[simp] theorem lqrConstraintMat_mulVec_zero (T : ℕ) (v : Fin (4 * (T + 1) + 2 * T) → ℝ)
    (i : Fin 4) : (lqrConstraintMat T *ᵥ v) (0, i) = v (lqrIdxEquiv T (Sum.inl (0, i))) := by
  rw [mulVec, dotProduct, ← (lqrIdxEquiv T).sum_comp]
  simp only [lqrConstraintMat_def, Matrix.of_apply, Fin.cases_zero, Equiv.symm_apply_apply]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hz : ∑ x : Fin T, ∑ y : Fin 2, (0 : ℝ) * v (lqrIdxEquiv T (Sum.inr (x, y))) = 0 := by simp
  rw [hz, add_zero, Finset.sum_eq_single (0 : Fin (T + 1))]
  · rw [Finset.sum_eq_single i] <;> simp (config := { contextual := true }) [ne_comm]
  · intro s _ hs0; exact Finset.sum_eq_zero fun p _ ↦ by simp [hs0]
  · intro h0; exact False.elim (h0 (Finset.mem_univ _))

/-- Dynamics-step row evaluation of `lqrConstraintMat T *ᵥ v`. -/
@[simp] theorem lqrConstraintMat_mulVec_succ (T : ℕ) (v : Fin (4 * (T + 1) + 2 * T) → ℝ)
    (m : Fin T) (i : Fin 4) :
    (lqrConstraintMat T *ᵥ v) (m.succ, i) =
      v (lqrIdxEquiv T (Sum.inl (m.succ, i))) -
        (lqrDynA *ᵥ fun p ↦ v (lqrIdxEquiv T (Sum.inl (m.castSucc, p)))) i -
        (lqrDynB *ᵥ fun q ↦ v (lqrIdxEquiv T (Sum.inr (m, q)))) i := by
  rw [mulVec, dotProduct, ← (lqrIdxEquiv T).sum_comp]
  simp only [lqrConstraintMat_def, Matrix.of_apply, Fin.cases_succ, Equiv.symm_apply_apply]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hne : m.succ ≠ m.castSucc := fun h ↦ by
    have := congrArg Fin.val h; simp [Fin.succ, Fin.castSucc] at this
  have hstate : (∑ s : Fin (T + 1), ∑ p : Fin 4,
      (if s = m.succ then (if i = p then (1 : ℝ) else 0)
        else if s = m.castSucc then -lqrDynA i p else 0) *
        v (lqrIdxEquiv T (Sum.inl (s, p)))) =
      v (lqrIdxEquiv T (Sum.inl (m.succ, i))) -
        (lqrDynA *ᵥ fun p ↦ v (lqrIdxEquiv T (Sum.inl (m.castSucc, p)))) i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m.succ)]
    have h1 : (∑ p : Fin 4, (if m.succ = m.succ then (if i = p then (1 : ℝ) else 0)
        else if m.succ = m.castSucc then -lqrDynA i p else 0) *
        v (lqrIdxEquiv T (Sum.inl (m.succ, p)))) = v (lqrIdxEquiv T (Sum.inl (m.succ, i))) := by
      rw [Finset.sum_eq_single i] <;> simp (config := { contextual := true }) [ne_comm]
    have h2 : (∑ s ∈ Finset.univ.erase m.succ, ∑ p : Fin 4,
        (if s = m.succ then (if i = p then (1 : ℝ) else 0)
          else if s = m.castSucc then -lqrDynA i p else 0) *
          v (lqrIdxEquiv T (Sum.inl (s, p)))) =
        -(lqrDynA *ᵥ fun p ↦ v (lqrIdxEquiv T (Sum.inl (m.castSucc, p)))) i := by
      rw [Finset.sum_eq_single m.castSucc]
      · simp [hne.symm, mulVec, dotProduct, Finset.sum_neg_distrib]
      · intro s hs hsm; rw [Finset.mem_erase] at hs
        exact Finset.sum_eq_zero fun p _ ↦ by simp [hs.1, hsm]
      · intro hm; exact False.elim (hm (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩))
    rw [h1, h2, sub_eq_add_neg]
  have hctrl : (∑ s : Fin T, ∑ q : Fin 2,
      (if s = m then -lqrDynB i q else 0) * v (lqrIdxEquiv T (Sum.inr (s, q)))) =
      -(lqrDynB *ᵥ fun q ↦ v (lqrIdxEquiv T (Sum.inr (m, q)))) i := by
    rw [Finset.sum_eq_single m]
    · simp [mulVec, dotProduct, Finset.sum_neg_distrib]
    · intro s _ hsm; simp [hsm]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  rw [hstate, hctrl]; ring

/-- Affine constraint right-hand side $b = (\bar{x}_0, 0, \ldots, 0)$. -/
def lqrConstraintRhs (T : ℕ) (xBar0 : Fin 4 → ℝ) : (Fin (T + 1) × Fin 4) → ℝ :=
  fun (t, i) ↦ if t = 0 then xBar0 i else 0

/-- Definitional formula for `lqrConstraintRhs`. -/
theorem lqrConstraintRhs_def (T : ℕ) (xBar0 : Fin 4 → ℝ) :
    lqrConstraintRhs T xBar0 = fun (t, i) ↦ if t = 0 then xBar0 i else 0 := by rfl

/-- Evaluation of `lqrConstraintRhs` at `t = 0`. -/
@[simp] theorem lqrConstraintRhs_apply_zero (T : ℕ) (xBar0 : Fin 4 → ℝ) (i : Fin 4) :
    lqrConstraintRhs T xBar0 (0, i) = xBar0 i := by rw [lqrConstraintRhs_def]; simp

/-- Evaluation of `lqrConstraintRhs` at `t = m.succ`. -/
@[simp] theorem lqrConstraintRhs_apply_succ (T : ℕ) (xBar0 : Fin 4 → ℝ) (m : Fin T) (i : Fin 4) :
    lqrConstraintRhs T xBar0 (m.succ, i) = 0 := by
  rw [lqrConstraintRhs_def]; simp [Fin.succ_ne_zero m]

/-- LQR dynamics affine constraint set $\mathcal{S}_C = \{\xi : M \xi = b\}$. -/
def lqrConstraint (T : ℕ) (xBar0 : Fin 4 → ℝ) :
    Set (EuclideanSpace ℝ (Fin (4 * (T + 1) + 2 * T))) :=
  {ξ | lqrConstraintMat T *ᵥ ξ.ofLp = lqrConstraintRhs T xBar0}

/-- Definitional formula for `lqrConstraint`. -/
theorem lqrConstraint_def (T : ℕ) (xBar0 : Fin 4 → ℝ) :
    lqrConstraint T xBar0 = {ξ | lqrConstraintMat T *ᵥ ξ.ofLp = lqrConstraintRhs T xBar0} := by
  rfl

/-- Membership characterization for `lqrConstraint`. -/
@[simp] theorem mem_lqrConstraint_iff (T : ℕ) (xBar0 : Fin 4 → ℝ)
    (ξ : EuclideanSpace ℝ (Fin (4 * (T + 1) + 2 * T))) :
    ξ ∈ lqrConstraint T xBar0 ↔ lqrConstraintMat T *ᵥ ξ.ofLp = lqrConstraintRhs T xBar0 := by
  rfl

private def lqrFwdState (T : ℕ) (y : Fin (T + 1) × Fin 4 → ℝ) : ℕ → Fin 4 → ℝ
  | 0 => fun i ↦ y (0, i)
  | t + 1 => if ht : t < T then
      lqrDynA *ᵥ lqrFwdState T y t + fun i ↦ y (⟨t + 1, Nat.succ_lt_succ ht⟩, i) else 0

/-- `lqrConstraintMat T` has full row rank, proved by forward recursion with zero controls. -/
theorem lqrConstraintMat_hasFullRowRank (T : ℕ) : (lqrConstraintMat T).HasFullRowRank := by
  rw [Matrix.hasFullRowRank_iff_surjective_mulVec]; intro y
  let v : Fin (4 * (T + 1) + 2 * T) → ℝ := fun k ↦ match (lqrIdxEquiv T).symm k with
    | Sum.inl (t, i) => lqrFwdState T y t.val i | Sum.inr _ => 0
  refine ⟨v, ?_⟩; ext ⟨t, i⟩; refine Fin.cases ?_ ?_ t
  · rw [lqrConstraintMat_mulVec_zero]
    simp only [v, Equiv.symm_apply_apply, Fin.val_zero, lqrFwdState]
  · intro m; rw [lqrConstraintMat_mulVec_succ]
    have hsucc : v (lqrIdxEquiv T (Sum.inl (m.succ, i))) = lqrFwdState T y (m.val + 1) i := by
      simp only [v, Equiv.symm_apply_apply, Fin.val_succ]
    have hcast : (fun p ↦ v (lqrIdxEquiv T (Sum.inl (m.castSucc, p)))) =
        lqrFwdState T y m.val := funext fun p ↦ by
      simp only [v, Equiv.symm_apply_apply, Fin.val_castSucc]
    have hctrl : (fun q ↦ v (lqrIdxEquiv T (Sum.inr (m, q)))) = 0 := funext fun q ↦ by
      simp only [v, Equiv.symm_apply_apply]; rfl
    rw [hsucc, hcast, hctrl, mulVec_zero, Pi.zero_apply, sub_zero]
    simp only [lqrFwdState, m.isLt, ↓reduceDIte, Pi.add_apply]
    change (lqrDynA *ᵥ lqrFwdState T y m.val) i + y (m.succ, i) -
      (lqrDynA *ᵥ lqrFwdState T y m.val) i = y (m.succ, i); ring

/-- The constraint Gram matrix `M Mᵀ` is positive definite. -/
theorem lqrConstraintMat_mul_transpose_posDef (T : ℕ) :
    (lqrConstraintMat T * (lqrConstraintMat T)ᵀ).PosDef :=
  (lqrConstraintMat_hasFullRowRank T).posDef_mul_transpose

/-- Nonemptiness of `lqrConstraint T xBar0`. -/
theorem lqrConstraint_nonempty (T : ℕ) (xBar0 : Fin 4 → ℝ) :
    (lqrConstraint T xBar0).Nonempty := by
  obtain ⟨v, hv⟩ := (lqrConstraintMat_hasFullRowRank T).surjective_mulVec (lqrConstraintRhs T xBar0)
  exact ⟨WithLp.toLp 2 v, hv⟩

/-- `lqrConstraint T xBar0` is an affine subspace constraint. -/
theorem isAffineConstraint_lqrConstraint (T : ℕ) (xBar0 : Fin 4 → ℝ) :
    IsAffineConstraint (lqrConstraint T xBar0) := by
  obtain ⟨ξ₀, hξ₀⟩ := lqrConstraint_nonempty T xBar0
  rw [mem_lqrConstraint_iff] at hξ₀
  let L : EuclideanSpace ℝ (Fin (4 * (T + 1) + 2 * T)) →ₗ[ℝ] (Fin (T + 1) × Fin 4 → ℝ) :=
    { toFun := fun x ↦ lqrConstraintMat T *ᵥ x.ofLp
      map_add' := fun x y ↦ by simp [Matrix.mulVec_add]
      map_smul' := fun c x ↦ by simp [Matrix.mulVec_smul] }
  refine ⟨AffineSubspace.mk' ξ₀ (LinearMap.ker L), ?_⟩; ext ξ
  simp only [SetLike.mem_coe, AffineSubspace.mem_mk', LinearMap.mem_ker, L, LinearMap.coe_mk,
    AddHom.coe_mk, vsub_eq_sub, mem_lqrConstraint_iff]
  rw [show (ξ - ξ₀).ofLp = ξ.ofLp - ξ₀.ofLp from rfl, Matrix.mulVec_sub, hξ₀, sub_eq_zero]

/-- `lqrConstraint T xBar0` satisfies `ConstraintAssumptions`. -/
theorem constraintAssumptions_lqrConstraint (T : ℕ) (xBar0 : Fin 4 → ℝ) :
    ConstraintAssumptions (lqrConstraint T xBar0) :=
  (isAffineConstraint_lqrConstraint T xBar0).constraintAssumptions (lqrConstraint_nonempty T xBar0)

/-- Orthogonal projection matrix $P := I - M^\top (M M^\top)^{-1} M$ onto $\ker M$. -/
def lqrProjMat (T : ℕ) : Matrix (Fin (4 * (T + 1) + 2 * T)) (Fin (4 * (T + 1) + 2 * T)) ℝ :=
  1 - (lqrConstraintMat T)ᵀ * (lqrConstraintMat T * (lqrConstraintMat T)ᵀ)⁻¹ * lqrConstraintMat T

/-- Definitional formula for `lqrProjMat`. -/
theorem lqrProjMat_def (T : ℕ) : lqrProjMat T = 1 - (lqrConstraintMat T)ᵀ *
    (lqrConstraintMat T * (lqrConstraintMat T)ᵀ)⁻¹ * lqrConstraintMat T := by rfl

/-- Affine projection offset $d := M^\top (M M^\top)^{-1} b$. -/
def lqrProjOffset (T : ℕ) (xBar0 : Fin 4 → ℝ) : Fin (4 * (T + 1) + 2 * T) → ℝ :=
  ((lqrConstraintMat T)ᵀ * (lqrConstraintMat T * (lqrConstraintMat T)ᵀ)⁻¹) *ᵥ
    lqrConstraintRhs T xBar0

/-- Definitional formula for `lqrProjOffset`. -/
theorem lqrProjOffset_def (T : ℕ) (xBar0 : Fin 4 → ℝ) : lqrProjOffset T xBar0 =
    ((lqrConstraintMat T)ᵀ * (lqrConstraintMat T * (lqrConstraintMat T)ᵀ)⁻¹) *ᵥ
      lqrConstraintRhs T xBar0 := by rfl

/-- Exact affine projection formula $\mathrm{proj}_{\mathcal{S}_C}(z) = P z + d$. -/
theorem metricProj_lqrConstraint (T : ℕ) (xBar0 : Fin 4 → ℝ)
    (z : EuclideanSpace ℝ (Fin (4 * (T + 1) + 2 * T))) :
    Optimization.metricProj (lqrConstraint T xBar0) z =
      WithLp.toLp 2 (lqrProjMat T *ᵥ z.ofLp + lqrProjOffset T xBar0) := by
  set M := lqrConstraintMat T; set b := lqrConstraintRhs T xBar0; set S := M * Mᵀ
  have hSS : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S
    ((Matrix.isUnit_iff_isUnit_det S).mp (lqrConstraintMat_mul_transpose_posDef T).isUnit)
  have hP : M * lqrProjMat T = 0 := by
    rw [lqrProjMat_def, Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc M (Mᵀ * S⁻¹) M, ← Matrix.mul_assoc M Mᵀ S⁻¹]
    change M - S * S⁻¹ * M = 0; rw [hSS, Matrix.one_mul, sub_self]
  have hd : M *ᵥ lqrProjOffset T xBar0 = b := by
    rw [lqrProjOffset_def, mulVec_mulVec]; change (M * (Mᵀ * S⁻¹)) *ᵥ b = b
    rw [← Matrix.mul_assoc M Mᵀ S⁻¹, hSS, one_mulVec]
  let p : EuclideanSpace ℝ (Fin (4 * (T + 1) + 2 * T)) :=
    WithLp.toLp 2 (lqrProjMat T *ᵥ z.ofLp + lqrProjOffset T xBar0)
  have hp_mem : p ∈ lqrConstraint T xBar0 := by
    rw [mem_lqrConstraint_iff]; change M *ᵥ (lqrProjMat T *ᵥ z.ofLp + lqrProjOffset T xBar0) = b
    rw [mulVec_add, mulVec_mulVec, hP, zero_mulVec, zero_add, hd]
  have hC := constraintAssumptions_lqrConstraint T xBar0
  rw [eq_comm, Optimization.eq_metricProj_iff hC.nonempty hC.isClosed hC.convex]
  refine ⟨hp_mem, fun y hy ↦ ?_⟩
  rw [mem_lqrConstraint_iff] at hy hp_mem
  have hzp : z.ofLp - p.ofLp = (Mᵀ * S⁻¹) *ᵥ (M *ᵥ z.ofLp - b) := by
    change z.ofLp - (lqrProjMat T *ᵥ z.ofLp + lqrProjOffset T xBar0) = _
    rw [lqrProjMat_def, lqrProjOffset_def, sub_mulVec, one_mulVec, mulVec_sub, mulVec_mulVec]; abel
  have hMy : M *ᵥ (y.ofLp - p.ofLp) = 0 := by rw [mulVec_sub, hy, hp_mem, sub_self]
  have hinner : ⟪z - p, y - p⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp only [star_trivial]
    rw [show (z - p).ofLp = z.ofLp - p.ofLp from rfl,
      show (y - p).ofLp = y.ofLp - p.ofLp from rfl, hzp, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose, hMy, zero_dotProduct]
  exact hinner.le

/-- Exact affine PGD update formula $f_{\mathrm{PGD}}(\xi, \theta, \alpha) =
P(I - \alpha H(\theta_0))\xi + d$. -/
theorem pgdStep_lqr (T : ℕ) (xBar0 : Fin 4 → ℝ)
    (ξ : EuclideanSpace ℝ (Fin (4 * (T + 1) + 2 * T))) (θ : EuclideanSpace ℝ (Fin 1)) (α : ℝ) :
    pgdStep (lqrObj T) (lqrConstraint T xBar0) ξ θ α =
      WithLp.toLp 2 ((lqrProjMat T * (1 - α • lqrHess T (θ 0))) *ᵥ ξ.ofLp +
        lqrProjOffset T xBar0) := by
  rw [pgdStep_def, gradXi_lqrObj, metricProj_lqrConstraint]; congr 1
  change lqrProjMat T *ᵥ (ξ.ofLp - α • (lqrHess T (θ 0) *ᵥ ξ.ofLp)) + lqrProjOffset T xBar0 = _
  rw [← mulVec_mulVec, sub_mulVec, one_mulVec, Matrix.smul_mulVec]

end ConstraintsAndProjection

/-! ### 4. Baseline KKT System, Sensitivity, Derivatives, and Lipschitz Bound -/

section BaselineKKT

/-- Saddle-point KKT block matrix `[[H, Mᵀ], [M, 0]]`. -/
def lqrKktMat {n m : Type*} (H : Matrix n n ℝ) (M : Matrix m n ℝ) :
    Matrix (n ⊕ m) (n ⊕ m) ℝ := Matrix.fromBlocks H Mᵀ M 0

/-- Definitional formula for `lqrKktMat`. -/
theorem lqrKktMat_def {n m : Type*} (H : Matrix n n ℝ) (M : Matrix m n ℝ) :
    lqrKktMat H M = Matrix.fromBlocks H Mᵀ M 0 := by rfl

/-- Block matrix-vector product for `lqrKktMat`. -/
@[simp] theorem lqrKktMat_mulVec_sumElim {n m : Type*} [Fintype n] [Fintype m]
    (H : Matrix n n ℝ) (M : Matrix m n ℝ) (x : n → ℝ) (lam : m → ℝ) :
    lqrKktMat H M *ᵥ Sum.elim x lam = Sum.elim (H *ᵥ x + Mᵀ *ᵥ lam) (M *ᵥ x) := by
  rw [lqrKktMat_def, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero]

/-- KKT sensitivity operator $\mathcal{P} := H^{-1} M^\top (M H^{-1} M^\top)^{-1} M H^{-1} -
H^{-1}$. -/
def lqrKktSensOp {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (H : Matrix n n ℝ) (M : Matrix m n ℝ) : Matrix n n ℝ :=
  H⁻¹ * Mᵀ * (M * H⁻¹ * Mᵀ)⁻¹ * M * H⁻¹ - H⁻¹

/-- Definitional formula for `lqrKktSensOp`. -/
theorem lqrKktSensOp_def {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (H : Matrix n n ℝ) (M : Matrix m n ℝ) :
    lqrKktSensOp H M = H⁻¹ * Mᵀ * (M * H⁻¹ * Mᵀ)⁻¹ * M * H⁻¹ - H⁻¹ := by rfl

/-- Positive definiteness of the KKT Schur complement $M H(\theta_0)^{-1} M^\top$ for
$\theta_0 > 0$. -/
theorem lqrSchur_posDef (T : ℕ) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) :
    (lqrConstraintMat T * (lqrHess T θ₀)⁻¹ * (lqrConstraintMat T)ᵀ).PosDef :=
  (lqrConstraintMat_hasFullRowRank T).posDef_mul_inv_mul_transpose (lqrHess_posDef T hθ₀)

/-- Invertibility of the KKT saddle matrix `[[H, Mᵀ], [M, 0]]` whenever `H.PosDef` and
`M.HasFullRowRank`. -/
theorem isUnit_lqrKktMat_of_posDef {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {H : Matrix n n ℝ} {M : Matrix m n ℝ}
    (hH : H.PosDef) (hM : M.HasFullRowRank) : IsUnit (lqrKktMat H M) := by
  let _ : Invertible H := hH.isUnit.invertible
  rw [lqrKktMat_def, Matrix.isUnit_fromBlocks_iff_of_invertible₁₁,
    Matrix.invOf_eq_nonsing_inv, zero_sub, IsUnit.neg_iff]
  exact (hM.posDef_mul_inv_mul_transpose hH).isUnit

/-- Invertibility of `lqrKktMat (lqrHess T θ₀) (lqrConstraintMat T)` for `θ₀ > 0`. -/
theorem isUnit_lqrKktMat (T : ℕ) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) :
    IsUnit (lqrKktMat (lqrHess T θ₀) (lqrConstraintMat T)) :=
  isUnit_lqrKktMat_of_posDef (lqrHess_posDef T hθ₀) (lqrConstraintMat_hasFullRowRank T)

private lemma mulVec_injective_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A) : Function.Injective A.mulVec := by
  obtain ⟨U, rfl⟩ := hA; intro u v huv
  calc u = ((U⁻¹ * U : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ) *ᵥ u := by
        rw [inv_mul_cancel, Units.val_one, one_mulVec]
    _ = ((U⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ) *ᵥ ((U : Matrix ι ι ℝ) *ᵥ u) := by
        rw [Units.val_mul U⁻¹ U, mulVec_mulVec]
    _ = ((U⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ) *ᵥ ((U : Matrix ι ι ℝ) *ᵥ v) := by rw [huv]
    _ = ((U⁻¹ * U : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ) *ᵥ v := by
        rw [Units.val_mul U⁻¹ U, mulVec_mulVec]
    _ = v := by rw [inv_mul_cancel, Units.val_one, one_mulVec]

private theorem lqr_kkt_closed_form (T : ℕ) (xBar0 : Fin 4 → ℝ) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) :
    lqrKktMat (lqrHess T θ₀) (lqrConstraintMat T) *ᵥ
        Sum.elim (((lqrHess T θ₀)⁻¹ * (lqrConstraintMat T)ᵀ *
            (lqrConstraintMat T * (lqrHess T θ₀)⁻¹ * (lqrConstraintMat T)ᵀ)⁻¹) *ᵥ
            lqrConstraintRhs T xBar0)
          (-((lqrConstraintMat T * (lqrHess T θ₀)⁻¹ * (lqrConstraintMat T)ᵀ)⁻¹ *ᵥ
            lqrConstraintRhs T xBar0)) =
      Sum.elim (0 : Fin (4 * (T + 1) + 2 * T) → ℝ) (lqrConstraintRhs T xBar0) := by
  set H := lqrHess T θ₀; set M := lqrConstraintMat T; set b := lqrConstraintRhs T xBar0
  set S := M * H⁻¹ * Mᵀ
  have hHH : H * H⁻¹ = 1 :=
    Matrix.mul_nonsing_inv H ((Matrix.isUnit_iff_isUnit_det H).mp (lqrHess_posDef T hθ₀).isUnit)
  have hSS : S * S⁻¹ = 1 :=
    Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp (lqrSchur_posDef T hθ₀).isUnit)
  rw [lqrKktMat_mulVec_sumElim]; congr 1
  · rw [mulVec_neg, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc,
      ← Matrix.mul_assoc H H⁻¹ (Mᵀ * S⁻¹), hHH, Matrix.one_mul, add_neg_cancel]
  · rw [mulVec_mulVec, ← Matrix.mul_assoc M (H⁻¹ * Mᵀ) S⁻¹, ← Matrix.mul_assoc M H⁻¹ Mᵀ,
      show M * H⁻¹ * Mᵀ = S from rfl, hSS, one_mulVec]

/-- Unique KKT characterization of `xiStar (lqrObj T) (lqrConstraint T xBar0) θ` for any
parameter `θ` with `0 < θ 0`. -/
theorem xiStar_lqr_iff_existsUnique_kkt (T : ℕ) (xBar0 : Fin 4 → ℝ)
    {θ : EuclideanSpace ℝ (Fin 1)} (hθ : 0 < θ 0)
    (ξ : EuclideanSpace ℝ (Fin (4 * (T + 1) + 2 * T))) :
    ξ = xiStar (lqrObj T) (lqrConstraint T xBar0) θ ↔
      ∃! lam : Fin (T + 1) × Fin 4 → ℝ,
        lqrKktMat (lqrHess T (θ 0)) (lqrConstraintMat T) *ᵥ Sum.elim ξ.ofLp lam =
          Sum.elim (0 : Fin (4 * (T + 1) + 2 * T) → ℝ) (lqrConstraintRhs T xBar0) := by
  let H := lqrHess T (θ 0); let M := lqrConstraintMat T; let b := lqrConstraintRhs T xBar0
  let S := M * H⁻¹ * Mᵀ
  let ξ₀ : EuclideanSpace ℝ (Fin (4 * (T + 1) + 2 * T)) :=
    WithLp.toLp 2 ((H⁻¹ * Mᵀ * S⁻¹) *ᵥ b)
  let lam₀ : Fin (T + 1) × Fin 4 → ℝ := -(S⁻¹ *ᵥ b)
  have hkkt₀ := lqr_kkt_closed_form T xBar0 hθ
  have hrows := hkkt₀; rw [lqrKktMat_mulVec_sumElim] at hrows
  have hstat : H *ᵥ ξ₀.ofLp + Mᵀ *ᵥ lam₀ = 0 := funext fun i ↦ congrFun hrows (Sum.inl i)
  have hfeas : M *ᵥ ξ₀.ofLp = b := funext fun j ↦ congrFun hrows (Sum.inr j)
  have hinner_zero : ∀ y ∈ lqrConstraint T xBar0, ⟪gradXi (lqrObj T) ξ₀ θ, y - ξ₀⟫_ℝ = 0 := by
    intro y hy; rw [mem_lqrConstraint_iff] at hy
    have hMy : M *ᵥ (y.ofLp - ξ₀.ofLp) = 0 := by rw [mulVec_sub, hy, hfeas, sub_self]
    rw [gradXi_lqrObj, EuclideanSpace.inner_eq_star_dotProduct]; simp only [star_trivial]
    change (y.ofLp - ξ₀.ofLp) ⬝ᵥ (H *ᵥ ξ₀.ofLp) = 0
    rw [eq_neg_of_add_eq_zero_left hstat, dotProduct_neg, dotProduct_mulVec, vecMul_transpose,
      hMy, zero_dotProduct, neg_zero]
  have hmin₀ : ξ₀ ∈ argMinSet (lqrObj T) (lqrConstraint T xBar0) θ := by
    refine ⟨hfeas, fun y hy ↦ ?_⟩
    have hpos : 0 ≤ (y - ξ₀).ofLp ⬝ᵥ (H *ᵥ (y - ξ₀).ofLp) := by
      simpa only [star_trivial] using (lqrHess_posDef T hθ).posSemidef.dotProduct_mulVec_nonneg _
    change lqrObj T ξ₀ θ ≤ lqrObj T y θ
    rw [lqrObj_taylor_identity T ξ₀ y θ, hinner_zero y hy, add_zero]; linarith
  have huniq_min : ∀ y ∈ argMinSet (lqrObj T) (lqrConstraint T xBar0) θ, y = ξ₀ := fun y hy ↦ by
    by_contra hne
    have hsub_ne : (y - ξ₀).ofLp ≠ 0 := fun h ↦ hne (sub_eq_zero.mp (WithLp.ofLp_injective _ h))
    have hlt : 0 < (y - ξ₀).ofLp ⬝ᵥ (H *ᵥ (y - ξ₀).ofLp) := by
      simpa only [star_trivial] using (lqrHess_posDef T hθ).dotProduct_mulVec_pos hsub_ne
    have hle : lqrObj T y θ ≤ lqrObj T ξ₀ θ := hy.2 hmin₀.1
    rw [lqrObj_taylor_identity T ξ₀ y θ, hinner_zero y hy.1, add_zero] at hle; linarith
  have hxiStar_eq : xiStar (lqrObj T) (lqrConstraint T xBar0) θ = ξ₀ := by
    have hex : ∃ z, z ∈ argMinSet (lqrObj T) (lqrConstraint T xBar0) θ := ⟨ξ₀, hmin₀⟩
    rw [xiStar_def, dite_eq_left hex]; exact huniq_min _ (Classical.choose_spec hex)
  have hinj := mulVec_injective_of_isUnit (isUnit_lqrKktMat T hθ)
  rw [hxiStar_eq]
  exact ⟨fun h ↦ ⟨lam₀, h ▸ hkkt₀, fun lam hl ↦ funext fun j ↦
      congrFun (hinj (hl.trans hkkt₀.symm)) (Sum.inr j)⟩,
    fun ⟨_, hl, _⟩ ↦ WithLp.ofLp_injective _ (funext fun i ↦
      congrFun (hinj (hl.trans hkkt₀.symm)) (Sum.inl i))⟩

/-- Closed-form formula for `xiStar (lqrObj T) (lqrConstraint T xBar0) θ` when `0 < θ 0`. -/
theorem xiStar_lqr_eq (T : ℕ) (xBar0 : Fin 4 → ℝ) {θ : EuclideanSpace ℝ (Fin 1)}
    (hθ : 0 < θ 0) :
    xiStar (lqrObj T) (lqrConstraint T xBar0) θ =
      WithLp.toLp 2 (((lqrHess T (θ 0))⁻¹ * (lqrConstraintMat T)ᵀ *
        (lqrConstraintMat T * (lqrHess T (θ 0))⁻¹ * (lqrConstraintMat T)ᵀ)⁻¹) *ᵥ
        lqrConstraintRhs T xBar0) := by
  have h0 := lqr_kkt_closed_form T xBar0 hθ
  have hinj := mulVec_injective_of_isUnit (isUnit_lqrKktMat T hθ)
  exact ((xiStar_lqr_iff_existsUnique_kkt T xBar0 hθ _).2 ⟨_, h0, fun lam hl ↦
    funext fun j ↦ congrFun (hinj (hl.trans h0.symm)) (Sum.inr j)⟩).symm

/-- `lqrKktSensOp H M *ᵥ w` and `-((M * H⁻¹ * Mᵀ)⁻¹ * M * H⁻¹) *ᵥ w` solve the sensitivity KKT
system `[[H, Mᵀ], [M, 0]] *ᵥ (vXi, vLam) = (-w, 0)`. -/
theorem lqrKktSensOp_solves_kkt {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {H : Matrix n n ℝ} {M : Matrix m n ℝ}
    (hH : H.PosDef) (hM : M.HasFullRowRank) (w : n → ℝ) :
    lqrKktMat H M *ᵥ Sum.elim (lqrKktSensOp H M *ᵥ w) (-((M * H⁻¹ * Mᵀ)⁻¹ * M * H⁻¹) *ᵥ w) =
      Sum.elim (-w) (0 : m → ℝ) := by
  set S := M * H⁻¹ * Mᵀ
  have hHH : H * H⁻¹ = 1 :=
    Matrix.mul_nonsing_inv H ((Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit)
  have hSS : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S
    ((Matrix.isUnit_iff_isUnit_det S).mp (hM.posDef_mul_inv_mul_transpose hH).isUnit)
  have h1 : H * lqrKktSensOp H M - Mᵀ * (S⁻¹ * M * H⁻¹) = -1 := by
    rw [lqrKktSensOp_def, Matrix.mul_sub, hHH]
    change H * (H⁻¹ * Mᵀ * S⁻¹ * M * H⁻¹) - 1 - Mᵀ * (S⁻¹ * M * H⁻¹) = -1
    rw [Matrix.mul_assoc H⁻¹ Mᵀ S⁻¹, Matrix.mul_assoc H⁻¹ (Mᵀ * S⁻¹) M,
      Matrix.mul_assoc H⁻¹ (Mᵀ * S⁻¹ * M) H⁻¹, ← Matrix.mul_assoc H H⁻¹ _, hHH,
      Matrix.one_mul, ← Matrix.mul_assoc Mᵀ (S⁻¹ * M) H⁻¹, ← Matrix.mul_assoc Mᵀ S⁻¹ M]; abel
  have h2 : M * lqrKktSensOp H M = 0 := by
    rw [lqrKktSensOp_def, Matrix.mul_sub]
    change M * (H⁻¹ * Mᵀ * S⁻¹ * M * H⁻¹) - M * H⁻¹ = 0
    rw [← Matrix.mul_assoc M (((H⁻¹ * Mᵀ) * S⁻¹) * M) H⁻¹,
      ← Matrix.mul_assoc M ((H⁻¹ * Mᵀ) * S⁻¹) M, ← Matrix.mul_assoc M (H⁻¹ * Mᵀ) S⁻¹,
      ← Matrix.mul_assoc M H⁻¹ Mᵀ, show M * H⁻¹ * Mᵀ = S from rfl, hSS, Matrix.one_mul, sub_self]
  rw [lqrKktMat_mulVec_sumElim]; congr 1
  · rw [neg_mulVec, mulVec_neg, mulVec_mulVec, mulVec_mulVec, ← sub_eq_add_neg, ← sub_mulVec, h1,
      neg_mulVec, one_mulVec]
  · rw [mulVec_mulVec, h2, zero_mulVec]

private lemma differentiableAt_finset_prod {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) {θ₀ : ℝ} (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) θ₀) :
    DifferentiableAt ℝ (fun t ↦ ∏ k ∈ s, f k t) θ₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | insert a s ha ih =>
    have heq : (fun t ↦ ∏ k ∈ insert a s, f k t) = fun t ↦ f a t * ∏ k ∈ s, f k t := by
      ext t; exact Finset.prod_insert ha
    rw [heq]; exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma differentiableAt_matrix_inv_apply {m : Type*} [Fintype m] [DecidableEq m]
    (A : ℝ → Matrix m m ℝ) {θ₀ : ℝ} (hA : ∀ i j, DifferentiableAt ℝ (fun t ↦ A t i j) θ₀)
    (hunit : IsUnit (A θ₀)) (i j : m) : DifferentiableAt ℝ (fun t ↦ (A t)⁻¹ i j) θ₀ := by
  have hdet_fn : ∀ B : ℝ → Matrix m m ℝ, (∀ a b, DifferentiableAt ℝ (fun t ↦ B t a b) θ₀) →
      DifferentiableAt ℝ (fun t ↦ (B t).det) θ₀ := fun B hB ↦ by
    simp_rw [Matrix.det_apply]
    exact DifferentiableAt.fun_sum fun σ _ ↦ (differentiableAt_finset_prod Finset.univ
      (fun k t ↦ B t (σ k) k) fun k _ ↦ hB (σ k) k).const_smul _
  have hadj : DifferentiableAt ℝ (fun t ↦ (A t).adjugate i j) θ₀ := by
    simp_rw [Matrix.adjugate_apply]
    refine hdet_fn (fun t ↦ (A t).updateRow j (Pi.single i 1)) fun a b ↦ ?_
    by_cases ha : a = j
    · simp only [Matrix.updateRow_apply, ha, ↓reduceIte]; exact differentiableAt_const _
    · simp only [Matrix.updateRow_apply, ha, ↓reduceIte]; exact hA a b
  have hinv_eq : (fun t ↦ (A t)⁻¹ i j) = fun t ↦ ((A t).det)⁻¹ * (A t).adjugate i j := by
    ext t; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul]; simp [Ring.inverse_eq_inv]
  rw [hinv_eq]
  exact ((hdet_fn A hA).inv ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero).mul hadj

private lemma differentiableAt_matrix_mul {l m n : Type*} [Fintype m]
    (A : ℝ → Matrix l m ℝ) (B : ℝ → Matrix m n ℝ) {θ₀ : ℝ}
    (hA : ∀ i k, DifferentiableAt ℝ (fun t ↦ A t i k) θ₀)
    (hB : ∀ k j, DifferentiableAt ℝ (fun t ↦ B t k j) θ₀) (i : l) (j : n) :
    DifferentiableAt ℝ (fun t ↦ (A t * B t) i j) θ₀ := by
  have heq : (fun t ↦ (A t * B t) i j) = fun t ↦ ∑ k, A t i k * B t k j :=
    funext fun t ↦ Matrix.mul_apply
  rw [heq]; exact DifferentiableAt.fun_sum fun k _ ↦ (hA i k).mul (hB k j)

private lemma differentiableAt_mulVec {m n : Type*} [Fintype n]
    (A : ℝ → Matrix m n ℝ) (v : ℝ → n → ℝ) {θ₀ : ℝ}
    (hA : ∀ i k, DifferentiableAt ℝ (fun t ↦ A t i k) θ₀)
    (hv : ∀ k, DifferentiableAt ℝ (fun t ↦ v t k) θ₀) (i : m) :
    DifferentiableAt ℝ (fun t ↦ (A t *ᵥ v t) i) θ₀ := by
  have heq : (fun t ↦ (A t *ᵥ v t) i) = fun t ↦ ∑ k, A t i k * v t k := rfl
  rw [heq]; exact DifferentiableAt.fun_sum fun k _ ↦ (hA i k).mul (hv k)

private lemma hasDerivAt_apply {n : ℕ} (f : ℝ → Fin n → ℝ) (f' : Fin n → ℝ) {t₀ : ℝ}
    (hf : HasDerivAt f f' t₀) (i : Fin n) : HasDerivAt (fun t ↦ f t i) (f' i) t₀ := by
  have h := (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp_hasDerivAt t₀ hf; exact h

/-- Exact derivative of the parameterized LQR minimizer $\xi^\star(\theta_0)$ with respect to
$\theta_0 > 0$: $\nabla_{\theta_0} \xi^\star(\theta_0) = \mathcal{P} H_R \xi^\star(\theta_0)$. -/
theorem hasDerivAt_xiStar_lqr (T : ℕ) (xBar0 : Fin 4 → ℝ) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) :
    HasDerivAt
      (fun t : ℝ ↦ (xiStar (lqrObj T) (lqrConstraint T xBar0) (WithLp.toLp 2 ![t])).ofLp)
      (lqrKktSensOp (lqrHess T θ₀) (lqrConstraintMat T) *ᵥ
        (lqrHessR T *ᵥ (xiStar (lqrObj T) (lqrConstraint T xBar0) (WithLp.toLp 2 ![θ₀])).ofLp))
      θ₀ := by
  let n := 4 * (T + 1) + 2 * T
  let M := lqrConstraintMat T; let b := lqrConstraintRhs T xBar0
  let H : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ lqrHess T t
  let S : ℝ → Matrix (Fin (T + 1) × Fin 4) (Fin (T + 1) × Fin 4) ℝ := fun t ↦ M * (H t)⁻¹ * Mᵀ
  let ξ : ℝ → Fin n → ℝ := fun t ↦ ((H t)⁻¹ * Mᵀ * (S t)⁻¹) *ᵥ b
  let lam : ℝ → Fin (T + 1) × Fin 4 → ℝ := fun t ↦ -((S t)⁻¹ *ᵥ b)
  have hH_diff : ∀ i j : Fin n, DifferentiableAt ℝ (fun t ↦ H t i j) θ₀ := fun i j ↦ by
    have heq : (fun t ↦ H t i j) = fun t ↦ if i = j then lqrHessDiag T t i else 0 :=
      funext fun t ↦ lqrHess_apply T t i j
    rw [heq]; split_ifs with hij
    · dsimp only [lqrHessDiag]; rcases (lqrIdxEquiv T).symm i with _ | _
      · exact differentiableAt_const _
      · exact differentiableAt_id.mul_const (0.1 : ℝ)
    · exact differentiableAt_const _
  have hH_inv_diff : ∀ i j : Fin n, DifferentiableAt ℝ (fun t ↦ (H t)⁻¹ i j) θ₀ :=
    fun i j ↦ differentiableAt_matrix_inv_apply H hH_diff (lqrHess_posDef T hθ₀).isUnit i j
  have hS_diff : ∀ a b', DifferentiableAt ℝ (fun t ↦ S t a b') θ₀ :=
    differentiableAt_matrix_mul (fun t ↦ M * (H t)⁻¹) (fun _ ↦ Mᵀ)
      (differentiableAt_matrix_mul (fun _ ↦ M) (fun t ↦ (H t)⁻¹)
        (fun _ _ ↦ differentiableAt_const _) hH_inv_diff)
      (fun _ _ ↦ differentiableAt_const _)
  have hS_inv_diff : ∀ a b', DifferentiableAt ℝ (fun t ↦ (S t)⁻¹ a b') θ₀ :=
    fun a b' ↦ differentiableAt_matrix_inv_apply S hS_diff (lqrSchur_posDef T hθ₀).isUnit a b'
  have hξ_diff : DifferentiableAt ℝ ξ θ₀ := differentiableAt_pi.mpr
    (differentiableAt_mulVec (fun t ↦ (H t)⁻¹ * Mᵀ * (S t)⁻¹) (fun _ ↦ b)
      (differentiableAt_matrix_mul (fun t ↦ (H t)⁻¹ * Mᵀ) (fun t ↦ (S t)⁻¹)
        (differentiableAt_matrix_mul (fun t ↦ (H t)⁻¹) (fun _ ↦ Mᵀ)
          hH_inv_diff (fun _ _ ↦ differentiableAt_const _))
        hS_inv_diff)
      (fun _ ↦ differentiableAt_const _))
  have hlam_diff : DifferentiableAt ℝ lam θ₀ := differentiableAt_pi.mpr fun a ↦
    (differentiableAt_mulVec (fun t ↦ (S t)⁻¹) (fun _ ↦ b)
      hS_inv_diff (fun _ ↦ differentiableAt_const _) a).neg
  let vXi : Fin n → ℝ := deriv ξ θ₀; let vLam : Fin (T + 1) × Fin 4 → ℝ := deriv lam θ₀
  have hvXi : HasDerivAt ξ vXi θ₀ := hξ_diff.hasDerivAt
  have hvLam : HasDerivAt lam vLam θ₀ := hlam_diff.hasDerivAt
  have hkkt_t : ∀ᶠ t in 𝓝 θ₀, H t *ᵥ ξ t + Mᵀ *ᵥ lam t = 0 ∧ M *ᵥ ξ t = b := by
    filter_upwards [Ioi_mem_nhds hθ₀] with t ht
    have hk := lqr_kkt_closed_form T xBar0 ht; rw [lqrKktMat_mulVec_sumElim] at hk
    exact ⟨funext fun i ↦ congrFun hk (Sum.inl i), funext fun j ↦ congrFun hk (Sum.inr j)⟩
  have hd_feas : M *ᵥ vXi = 0 := by
    ext r
    have h1 : HasDerivAt (fun t ↦ (M *ᵥ ξ t) r) ((M *ᵥ vXi) r) θ₀ := by
      simpa [mulVec, dotProduct] using HasDerivAt.fun_sum fun k _ ↦
        (hasDerivAt_apply ξ vXi hvXi k).const_mul (M r k)
    exact h1.unique
      ((hasDerivAt_const θ₀ (b r)).congr_of_eventuallyEq (hkkt_t.mono fun t ht ↦ congrFun ht.2 r))
  have hd_stat : H θ₀ *ᵥ vXi + Mᵀ *ᵥ vLam = -(lqrHessR T *ᵥ ξ θ₀) := by
    ext i
    have hdiag_d : HasDerivAt (fun t ↦ lqrHessDiag T t i) (lqrHessR T i i) θ₀ := by
      dsimp only [lqrHessDiag]; simp only [lqrHessR_apply, ↓reduceIte]
      rcases (lqrIdxEquiv T).symm i with _ | ⟨_, q⟩
      · exact hasDerivAt_const θ₀ (0.1 : ℝ)
      · simp only [lqrControlCostR_apply, ↓reduceIte]
        simpa using (hasDerivAt_id θ₀).mul_const (0.1 : ℝ)
    have hHξ : HasDerivAt (fun t ↦ (H t *ᵥ ξ t) i)
        ((lqrHessR T *ᵥ ξ θ₀) i + (H θ₀ *ᵥ vXi) i) θ₀ := by
      have heq : (fun t ↦ (H t *ᵥ ξ t) i) = fun t ↦ lqrHessDiag T t i * ξ t i := by
        ext t; rw [show H t = lqrHess T t from rfl, lqrHess_eq_diagonal, Matrix.mulVec_diagonal]
      have hHR : (lqrHessR T *ᵥ ξ θ₀) i = lqrHessR T i i * ξ θ₀ i := by
        rw [lqrHessR_def, Matrix.mulVec_diagonal]; simp
      have hH0 : (H θ₀ *ᵥ vXi) i = lqrHessDiag T θ₀ i * vXi i := by
        rw [show H θ₀ = lqrHess T θ₀ from rfl, lqrHess_eq_diagonal, Matrix.mulVec_diagonal]
      rw [heq, hHR, hH0]; exact hdiag_d.mul (hasDerivAt_apply ξ vXi hvXi i)
    have hMlam : HasDerivAt (fun t ↦ (Mᵀ *ᵥ lam t) i) ((Mᵀ *ᵥ vLam) i) θ₀ := by
      simpa [mulVec, dotProduct] using HasDerivAt.fun_sum fun r _ ↦
        ((ContinuousLinearMap.proj (R := ℝ) r).hasFDerivAt.comp_hasDerivAt θ₀ hvLam).const_mul
          (Mᵀ i r)
    have hsum0 : HasDerivAt (fun t ↦ (H t *ᵥ ξ t + Mᵀ *ᵥ lam t) i) 0 θ₀ :=
      (hasDerivAt_const θ₀ (0 : ℝ)).congr_of_eventuallyEq (hkkt_t.mono fun t ht ↦ congrFun ht.1 i)
    have heq := (hHξ.add hMlam).unique hsum0
    change (H θ₀ *ᵥ vXi) i + (Mᵀ *ᵥ vLam) i = -(lqrHessR T *ᵥ ξ θ₀) i; linarith
  have hkkt_v : lqrKktMat (H θ₀) M *ᵥ Sum.elim vXi vLam =
      Sum.elim (-(lqrHessR T *ᵥ ξ θ₀)) (0 : Fin (T + 1) × Fin 4 → ℝ) := by
    rw [lqrKktMat_mulVec_sumElim, hd_stat, hd_feas]
  have hsol := lqrKktSensOp_solves_kkt (lqrHess_posDef T hθ₀)
    (lqrConstraintMat_hasFullRowRank T) (lqrHessR T *ᵥ ξ θ₀)
  have hv_eq : vXi = lqrKktSensOp (H θ₀) M *ᵥ (lqrHessR T *ᵥ ξ θ₀) := funext fun i ↦
    congrFun (mulVec_injective_of_isUnit (isUnit_lqrKktMat T hθ₀) (hkkt_v.trans hsol.symm))
      (Sum.inl i)
  have hstar_eq : ∀ t : ℝ, 0 < t →
      (xiStar (lqrObj T) (lqrConstraint T xBar0) (WithLp.toLp 2 ![t])).ofLp = ξ t := fun t ht ↦ by
    rw [xiStar_lqr_eq T xBar0 (by simpa using ht)]; simp [ξ, H, S, M, b]
  rw [hstar_eq θ₀ hθ₀, ← hv_eq]
  exact hvXi.congr_of_eventuallyEq
    (Filter.Eventually.mono (Ioi_mem_nhds hθ₀) fun t ht ↦ hstar_eq t ht)

/-- Operator-norm bound for `lqrKktSensOp`:
`‖lqrKktSensOp (lqrHess T θ₀) M *ᵥ v‖₂ ≤ (1 / 0.09) * ‖v‖₂` for `θ₀ ∈ [0.9, 1.1]`. -/
theorem norm_lqrKktSensOp_mulVec_le (T : ℕ) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Icc (0.9 : ℝ) 1.1)
    (v : Fin (4 * (T + 1) + 2 * T) → ℝ) :
    ‖WithLp.toLp 2 (lqrKktSensOp (lqrHess T θ₀) (lqrConstraintMat T) *ᵥ v)‖ ≤
      (1 / 0.09 : ℝ) * ‖WithLp.toLp 2 v‖ := by
  let H := lqrHess T θ₀; let M := lqrConstraintMat T
  let z := lqrKktSensOp H M *ᵥ v; let μ := -((M * H⁻¹ * Mᵀ)⁻¹ * M * H⁻¹) *ᵥ v
  have hkkt := lqrKktSensOp_solves_kkt (lqrHess_posDef T (by linarith [hθ₀.1]))
    (lqrConstraintMat_hasFullRowRank T) v
  rw [lqrKktMat_mulVec_sumElim] at hkkt
  have hstat : H *ᵥ z + Mᵀ *ᵥ μ = -v := funext fun i ↦ congrFun hkkt (Sum.inl i)
  have hfeas : M *ᵥ z = 0 := funext fun j ↦ congrFun hkkt (Sum.inr j)
  have hzM : z ⬝ᵥ (Mᵀ *ᵥ μ) = 0 :=
    (dotProduct_mulVec z Mᵀ μ).trans (by rw [vecMul_transpose, hfeas, zero_dotProduct])
  have hzHz : z ⬝ᵥ (H *ᵥ z) = -(z ⬝ᵥ v) := by
    rw [eq_sub_of_add_eq hstat, dotProduct_sub, dotProduct_neg, hzM, sub_zero]
  have hray := (lqrHess_rayleigh_bounds T hθ₀ (WithLp.toLp 2 z)).1
  have hcs : -(z ⬝ᵥ v) ≤ ‖WithLp.toLp 2 z‖ * ‖WithLp.toLp 2 v‖ := by
    have hinner : ⟪WithLp.toLp 2 (-z), WithLp.toLp 2 v⟫_ℝ = -(z ⬝ᵥ v) := by
      simp only [PiLp.inner_apply, Pi.neg_apply, RCLike.inner_apply, conj_trivial, dotProduct]
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [← hinner]; simpa [norm_neg] using real_inner_le_norm (WithLp.toLp 2 (-z)) (WithLp.toLp 2 v)
  have hquad : (0.09 : ℝ) * ‖WithLp.toLp 2 z‖ ^ 2 ≤ ‖WithLp.toLp 2 z‖ * ‖WithLp.toLp 2 v‖ := by
    linarith [hray, hzHz, hcs]
  by_cases hz0 : ‖WithLp.toLp 2 z‖ = 0
  · rw [hz0]; positivity
  · have hzpos : 0 < ‖WithLp.toLp 2 z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz0)
    have hmul : (0.09 * ‖WithLp.toLp 2 z‖) * ‖WithLp.toLp 2 z‖ ≤
        ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 z‖ := by
      linarith [hquad, show (0.09 * ‖WithLp.toLp 2 z‖) * ‖WithLp.toLp 2 z‖ =
        0.09 * ‖WithLp.toLp 2 z‖ ^ 2 by ring,
        show ‖WithLp.toLp 2 z‖ * ‖WithLp.toLp 2 v‖ = ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 z‖ by ring]
    exact ((le_div_iff₀' (by norm_num : (0 : ℝ) < 0.09)).2
      (le_of_mul_le_mul_right hmul hzpos)).trans_eq (by ring)

/-- Euclidean norm bound `‖H_R v‖₂ ≤ 0.1 * ‖v‖₂`. -/
theorem norm_lqrHessR_mulVec_le (T : ℕ) (v : Fin (4 * (T + 1) + 2 * T) → ℝ) :
    ‖WithLp.toLp 2 (lqrHessR T *ᵥ v)‖ ≤ 0.1 * ‖WithLp.toLp 2 v‖ := by
  have hsq : ‖WithLp.toLp 2 (lqrHessR T *ᵥ v)‖ ^ 2 ≤ (0.1 * ‖WithLp.toLp 2 v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    simp only [lqrHessR_def, Matrix.mulVec_diagonal]
    rcases (lqrIdxEquiv T).symm k with _ | ⟨_, q⟩
    · rw [zero_mul, zero_pow two_ne_zero]; positivity
    · simp only [lqrControlCostR_apply, ↓reduceIte]; nlinarith [sq_nonneg (v k)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq

/-- Exact numerical evaluation `(1 / 0.09) * 0.1 * 0.2 * (20 * Real.sqrt 64) = 320 / 9`. -/
theorem lqr_baseline_bound_ten_eq :
    (1 / 0.09 : ℝ) * 0.1 * 0.2 * (20 * Real.sqrt 64) = 320 / 9 := by
  have hsqrt : Real.sqrt 64 = 8 := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt]; norm_num

/-- Combined baseline IFT sensitivity bound on `[-20, 20] ^ 64` for `T = 10`. -/
theorem lqr_baseline_bound_ten {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Icc (0.9 : ℝ) 1.1)
    {ξ : EuclideanSpace ℝ (Fin (4 * (10 + 1) + 2 * 10))} (hξ : vecLInfNorm ξ.ofLp ≤ 20) :
    0.2 * ‖WithLp.toLp 2 (lqrKktSensOp (lqrHess 10 θ₀) (lqrConstraintMat 10) *ᵥ
      (lqrHessR 10 *ᵥ ξ.ofLp))‖ ≤ 320 / 9 := by
  have h1 := norm_lqrKktSensOp_mulVec_le 10 hθ₀ (lqrHessR 10 *ᵥ ξ.ofLp)
  have h2 := norm_lqrHessR_mulVec_le 10 ξ.ofLp
  have h3 : ‖ξ‖ ≤ 20 * Real.sqrt 64 := by
    have h := euclidNorm_le_sqrt_mul_vecLInfNorm ξ
    rw [Fintype.card_fin] at h
    exact (h.trans (mul_le_mul_of_nonneg_left hξ (Real.sqrt_nonneg _))).trans_eq
      (by norm_num [mul_comm])
  calc 0.2 * ‖WithLp.toLp 2 (lqrKktSensOp (lqrHess 10 θ₀) (lqrConstraintMat 10) *ᵥ
        (lqrHessR 10 *ᵥ ξ.ofLp))‖
      ≤ 0.2 * ((1 / 0.09) * (0.1 * (20 * Real.sqrt 64))) := by
        gcongr; exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans (by gcongr)) (by norm_num))
    _ = (1 / 0.09 : ℝ) * 0.1 * 0.2 * (20 * Real.sqrt 64) := by ring
    _ = 320 / 9 := lqr_baseline_bound_ten_eq

/-- Mean-value-theorem baseline optimizer variation bound at `T = 10` (`dim = 64`): if
`‖ξ*(θ)‖_∞ ≤ 20` for all `θ ∈ lqrTheta`, then for all `θ₁, θ₂ ∈ lqrTheta`,
`‖ξ*(θ₁) - ξ*(θ₂)‖₂ ≤ (1600 / 9) * ‖θ₁ - θ₂‖₂ ≤ 320 / 9`. -/
theorem norm_xiStar_lqr_sub_le_ten (xBar0 : Fin 4 → ℝ)
    (hbox : ∀ θ ∈ lqrTheta,
      vecLInfNorm (xiStar (lqrObj 10) (lqrConstraint 10 xBar0) θ).ofLp ≤ 20)
    {θ₁ θ₂ : EuclideanSpace ℝ (Fin 1)} (hθ₁ : θ₁ ∈ lqrTheta) (hθ₂ : θ₂ ∈ lqrTheta) :
    ‖xiStar (lqrObj 10) (lqrConstraint 10 xBar0) θ₁ -
        xiStar (lqrObj 10) (lqrConstraint 10 xBar0) θ₂‖ ≤
      (1600 / 9 : ℝ) * ‖θ₁ - θ₂‖ ∧
    ‖xiStar (lqrObj 10) (lqrConstraint 10 xBar0) θ₁ -
        xiStar (lqrObj 10) (lqrConstraint 10 xBar0) θ₂‖ ≤
      320 / 9 := by
  let f : ℝ → EuclideanSpace ℝ (Fin (4 * (10 + 1) + 2 * 10)) := fun t ↦
    xiStar (lqrObj 10) (lqrConstraint 10 xBar0) (WithLp.toLp 2 ![t])
  let df : ℝ → EuclideanSpace ℝ (Fin (4 * (10 + 1) + 2 * 10)) := fun t ↦
    WithLp.toLp 2 (lqrKktSensOp (lqrHess 10 t) (lqrConstraintMat 10) *ᵥ
      (lqrHessR 10 *ᵥ (xiStar (lqrObj 10) (lqrConstraint 10 xBar0)
        (WithLp.toLp 2 ![t])).ofLp))
  have hθ₁_eq : (WithLp.toLp 2 ![θ₁ 0] : EuclideanSpace ℝ (Fin 1)) = θ₁ := by
    ext i; fin_cases i; rfl
  have hθ₂_eq : (WithLp.toLp 2 ![θ₂ 0] : EuclideanSpace ℝ (Fin 1)) = θ₂ := by
    ext i; fin_cases i; rfl
  have hdist_θ : ‖θ₁ 0 - θ₂ 0‖ = ‖θ₁ - θ₂‖ := by
    rw [Real.norm_eq_abs, EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs]
  have hθ_diam : ‖θ₁ - θ₂‖ ≤ 0.2 := by
    rw [← hdist_θ, Real.norm_eq_abs, abs_le]
    rw [mem_lqrTheta_iff, Set.mem_Icc] at hθ₁ hθ₂
    exact ⟨by linarith [hθ₁.1, hθ₂.2], by linarith [hθ₁.2, hθ₂.1]⟩
  have hle1 : ‖xiStar (lqrObj 10) (lqrConstraint 10 xBar0) θ₁ -
      xiStar (lqrObj 10) (lqrConstraint 10 xBar0) θ₂‖ ≤ (1600 / 9 : ℝ) * ‖θ₁ - θ₂‖ := by
    rw [← hdist_θ, Real.norm_eq_abs, ← hθ₁_eq, ← hθ₂_eq]
    change ‖f (θ₁ 0) - f (θ₂ 0)‖ ≤ (1600 / 9 : ℝ) * |θ₁ 0 - θ₂ 0|
    by_cases heq : θ₁ 0 = θ₂ 0
    · simp [heq]
    · set w : EuclideanSpace ℝ (Fin (4 * (10 + 1) + 2 * 10)) := f (θ₁ 0) - f (θ₂ 0)
      let g : ℝ → ℝ := fun t ↦ ⟪f t, w⟫_ℝ
      let dg : ℝ → ℝ := fun t ↦ ⟪df t, w⟫_ℝ
      have hderiv_g : ∀ t : ℝ, 0 < t → HasDerivAt g (dg t) t := fun t ht ↦ by
        have hd := hasDerivAt_xiStar_lqr 10 xBar0 ht
        have hsum : HasDerivAt (fun s : ℝ ↦ ∑ i, (f s).ofLp i * w.ofLp i)
            (∑ i, (df t).ofLp i * w.ofLp i) t :=
          HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_apply _ _ hd i).mul_const (w.ofLp i)
        simpa [g, dg, PiLp.inner_apply, mul_comm] using hsum
      have hbound_interval : ∀ {a b : ℝ},
          a ∈ Set.Icc (0.9 : ℝ) 1.1 → b ∈ Set.Icc (0.9 : ℝ) 1.1 → a < b →
          |g b - g a| ≤ (1600 / 9 : ℝ) * ‖w‖ * (b - a) := fun {a b} ha hb hab ↦ by
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g dg hab
          (fun s hs ↦ (hderiv_g s (by linarith [ha.1, hs.1])).continuousAt.continuousWithinAt)
          (fun s hs ↦ hderiv_g s (by linarith [ha.1, hs.1]))
        have hc_mem : c ∈ Set.Icc (0.9 : ℝ) 1.1 :=
          ⟨by linarith [ha.1, hc.1], by linarith [hb.2, hc.2]⟩
        have hθc : (WithLp.toLp 2 ![c] : EuclideanSpace ℝ (Fin 1)) ∈ lqrTheta := by
          simpa [lqrTheta] using hc_mem
        have hbd := lqr_baseline_bound_ten hc_mem (hbox _ hθc)
        have hdfc : ‖df c‖ ≤ 1600 / 9 := by
          change ‖WithLp.toLp 2 (lqrKktSensOp (lqrHess 10 c) (lqrConstraintMat 10) *ᵥ
            (lqrHessR 10 *ᵥ (xiStar (lqrObj 10) (lqrConstraint 10 xBar0)
              (WithLp.toLp 2 ![c])).ofLp))‖ ≤ 1600 / 9
          linarith
        have hcs : |dg c| ≤ (1600 / 9 : ℝ) * ‖w‖ :=
          (abs_real_inner_le_norm (df c) w).trans (mul_le_mul_of_nonneg_right hdfc (norm_nonneg w))
        have hgb : g b - g a = dg c * (b - a) :=
          (div_eq_iff (sub_ne_zero.2 hab.ne')).1 hslope.symm
        rw [hgb, abs_mul, abs_of_pos (sub_pos.2 hab)]
        exact mul_le_mul_of_nonneg_right hcs (sub_nonneg.2 hab.le)
      have hgw : g (θ₁ 0) - g (θ₂ 0) = ‖w‖ ^ 2 := by
        have hsub : g (θ₁ 0) - g (θ₂ 0) = ⟪w, w⟫_ℝ := by
          dsimp only [g, w]; rw [inner_sub_left]
        rw [hsub, real_inner_self_eq_norm_sq]
      have hgw_le : ‖w‖ ^ 2 ≤ (1600 / 9 : ℝ) * ‖w‖ * |θ₁ 0 - θ₂ 0| := by
        rcases lt_trichotomy (θ₁ 0) (θ₂ 0) with hlt | heq' | hgt
        · have hb := hbound_interval hθ₁ hθ₂ hlt
          rw [abs_sub_comm, hgw, abs_of_nonneg (sq_nonneg _)] at hb
          rw [abs_sub_comm, abs_of_pos (sub_pos.2 hlt)]
          exact hb
        · exact False.elim (heq heq')
        · have hb := hbound_interval hθ₂ hθ₁ hgt
          rw [hgw, abs_of_nonneg (sq_nonneg _)] at hb
          rw [abs_of_pos (sub_pos.2 hgt)]
          exact hb
      by_cases hw0 : ‖w‖ = 0
      · rw [hw0]; positivity
      · have hwpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0)
        nlinarith [sq (‖w‖), hgw_le]
  exact ⟨hle1, hle1.trans (by nlinarith)⟩

end BaselineKKT

/-! ### 5. Compiled-Source Discrepancy Counterexamples -/

section Erratum

/-- Erroneous `H_R` matrix from the compiled source placing `Q_T = 0.1 I_4` on the terminal
state block `t = Fin.last T`. -/
def lqrHessRTypo (T : ℕ) :
    Matrix (Fin (4 * (T + 1) + 2 * T)) (Fin (4 * (T + 1) + 2 * T)) ℝ :=
  Matrix.diagonal fun k ↦ match (lqrIdxEquiv T).symm k with
    | Sum.inl (t, _) => if t = Fin.last T then (0.1 : ℝ) else 0 | Sum.inr _ => (0.1 : ℝ)

/-- Definitional formula for `lqrHessRTypo`. -/
theorem lqrHessRTypo_def (T : ℕ) : lqrHessRTypo T = Matrix.diagonal fun k ↦
    match (lqrIdxEquiv T).symm k with
    | Sum.inl (t, _) => if t = Fin.last T then (0.1 : ℝ) else 0 | Sum.inr _ => (0.1 : ℝ) := by rfl

/-- Entry evaluation for `lqrHessRTypo`. -/
@[simp] theorem lqrHessRTypo_apply (T : ℕ) (i j : Fin (4 * (T + 1) + 2 * T)) :
    lqrHessRTypo T i j = if i = j then (match (lqrIdxEquiv T).symm i with
      | Sum.inl (t, _) => if t = Fin.last T then (0.1 : ℝ) else 0
      | Sum.inr _ => (0.1 : ℝ)) else 0 := by
  rw [lqrHessRTypo_def, Matrix.diagonal_apply]

/-- **Compiled-source erratum counterexample (`Q_T` in `H_R`, Sec. 6.2)**: placing
`Q_T = 0.1 • 1` on the terminal `x_T` block of `H_R` gives Rayleigh quotient `0.21 > 0.11` at
`θ₀ = 1.1` on a unit terminal-state coordinate vector. -/
theorem erratum_lqr_HR_terminal_QT_counterexample (T : ℕ) :
    ∃ ξ : EuclideanSpace ℝ (Fin (4 * (T + 1) + 2 * T)),
      ‖ξ‖ = 1 ∧
      (0.11 : ℝ) < ξ.ofLp ⬝ᵥ ((lqrHessQ T + (1.1 : ℝ) • lqrHessRTypo T) *ᵥ ξ.ofLp) ∧
      ξ.ofLp ⬝ᵥ ((lqrHessQ T + (1.1 : ℝ) • lqrHessRTypo T) *ᵥ ξ.ofLp) = 0.21 := by
  let idx := lqrIdxEquiv T (Sum.inl (Fin.last T, 0))
  let ξ : EuclideanSpace ℝ (Fin (4 * (T + 1) + 2 * T)) := EuclideanSpace.single idx 1
  have hsingle : ∀ k, ξ.ofLp k = if k = idx then (1 : ℝ) else 0 := fun k ↦ by
    simp [ξ, EuclideanSpace.single, PiLp.single_apply]
  have hray : ξ.ofLp ⬝ᵥ ((lqrHessQ T + (1.1 : ℝ) • lqrHessRTypo T) *ᵥ ξ.ofLp) = 0.21 := by
    rw [add_mulVec, dotProduct_add, lqrHessQ_def, dotProduct_diagonal_mulVec,
      Matrix.smul_mulVec, dotProduct_smul, lqrHessRTypo_def, dotProduct_diagonal_mulVec]
    simp_rw [hsingle]; rw [Finset.sum_eq_single idx, Finset.sum_eq_single idx]
    · simp only [↓reduceIte, mul_one, idx, Equiv.symm_apply_apply, lqrStateCostQ_apply,
        smul_eq_mul]; norm_num
    · intro k _ hk; simp [hk]
    · intro hk; exact False.elim (hk (Finset.mem_univ _))
    · intro k _ hk; simp [hk]
    · intro hk; exact False.elim (hk (Finset.mem_univ _))
  exact ⟨ξ, by simp [ξ, EuclideanSpace.single, PiLp.norm_single], by linarith, hray⟩

/-- Stagewise LQR cost with the printed upper summation limit `\sum_{t=0}^T` on state terms in
`\eqref{eq:lqr_cost}`, double-counting `\frac{1}{2} x_T^\top Q_T x_T`. -/
def lqrObjDoubleCount (T : ℕ) (ξ : EuclideanSpace ℝ (Fin (4 * (T + 1) + 2 * T)))
    (θ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  let x : Fin (T + 1) → Fin 4 → ℝ := fun t p ↦ ξ.ofLp (lqrIdxEquiv T (Sum.inl (t, p)))
  let u : Fin T → Fin 2 → ℝ := fun t q ↦ ξ.ofLp (lqrIdxEquiv T (Sum.inr (t, q)))
  (1 / 2 : ℝ) * (x (Fin.last T) ⬝ᵥ (lqrStateCostQ *ᵥ x (Fin.last T))) +
  (1 / 2 : ℝ) * (∑ t : Fin (T + 1), x t ⬝ᵥ (lqrStateCostQ *ᵥ x t) +
    θ 0 * ∑ t : Fin T, u t ⬝ᵥ (lqrControlCostR *ᵥ u t))

/-- Definitional formula for `lqrObjDoubleCount`. -/
theorem lqrObjDoubleCount_def (T : ℕ) :
    lqrObjDoubleCount T = fun ξ θ ↦
      let x : Fin (T + 1) → Fin 4 → ℝ := fun t p ↦ ξ.ofLp (lqrIdxEquiv T (Sum.inl (t, p)))
      let u : Fin T → Fin 2 → ℝ := fun t q ↦ ξ.ofLp (lqrIdxEquiv T (Sum.inr (t, q)))
      (1 / 2 : ℝ) * (x (Fin.last T) ⬝ᵥ (lqrStateCostQ *ᵥ x (Fin.last T))) +
      (1 / 2 : ℝ) * (∑ t : Fin (T + 1), x t ⬝ᵥ (lqrStateCostQ *ᵥ x t) +
        θ 0 * ∑ t : Fin T, u t ⬝ᵥ (lqrControlCostR *ᵥ u t)) := by rfl

/-- Applied evaluation formula for `lqrObjDoubleCount`. -/
@[simp] theorem lqrObjDoubleCount_apply (T : ℕ)
    (ξ : EuclideanSpace ℝ (Fin (4 * (T + 1) + 2 * T))) (θ : EuclideanSpace ℝ (Fin 1)) :
    lqrObjDoubleCount T ξ θ =
      let x : Fin (T + 1) → Fin 4 → ℝ := fun t p ↦ ξ.ofLp (lqrIdxEquiv T (Sum.inl (t, p)))
      let u : Fin T → Fin 2 → ℝ := fun t q ↦ ξ.ofLp (lqrIdxEquiv T (Sum.inr (t, q)))
      (1 / 2 : ℝ) * (x (Fin.last T) ⬝ᵥ (lqrStateCostQ *ᵥ x (Fin.last T))) +
      (1 / 2 : ℝ) * (∑ t : Fin (T + 1), x t ⬝ᵥ (lqrStateCostQ *ᵥ x t) +
        θ 0 * ∑ t : Fin T, u t ⬝ᵥ (lqrControlCostR *ᵥ u t)) := by rfl

/-- **Compiled-source erratum counterexample (`\eqref{eq:lqr_cost}` terminal double-counting)**:
summing `x_t^\top Q_t x_t` over `t = 0, \dots, T` together with the explicit terminal term
`\frac{1}{2} x_T^\top Q_T x_T` gives effective terminal Hessian weight `0.2 > 0.11` at a unit
terminal-state coordinate vector (violating the stated `0.11` smoothness constant). -/
theorem erratum_lqr_terminal_double_count_counterexample (T : ℕ) :
    ∃ (ξ : EuclideanSpace ℝ (Fin (4 * (T + 1) + 2 * T))) (θ : EuclideanSpace ℝ (Fin 1)),
      θ ∈ lqrTheta ∧ ‖ξ‖ = 1 ∧
      lqrObj T ξ θ = 0.05 ∧
      2 * lqrObjDoubleCount T ξ θ = 0.2 ∧
      (0.11 : ℝ) < 2 * lqrObjDoubleCount T ξ θ := by
  let idx := lqrIdxEquiv T (Sum.inl (Fin.last T, 0))
  let ξ : EuclideanSpace ℝ (Fin (4 * (T + 1) + 2 * T)) := EuclideanSpace.single idx 1
  let θ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hθ : θ ∈ lqrTheta := by norm_num [lqrTheta, θ]
  have hξ_norm : ‖ξ‖ = 1 := by simp [ξ, EuclideanSpace.single, PiLp.norm_single]
  have hx : ∀ t : Fin (T + 1), ∀ p : Fin 4,
      ξ.ofLp (lqrIdxEquiv T (Sum.inl (t, p))) =
        if t = Fin.last T ∧ p = 0 then (1 : ℝ) else 0 := fun t p ↦ by
    simp only [ξ, EuclideanSpace.single, PiLp.single_apply, idx,
      (lqrIdxEquiv T).apply_eq_iff_eq, Sum.inl.injEq, Prod.ext_iff]
  have hu : ∀ t : Fin T, ∀ q : Fin 2, ξ.ofLp (lqrIdxEquiv T (Sum.inr (t, q))) = 0 := fun t q ↦ by
    simp only [ξ, EuclideanSpace.single, PiLp.single_apply, idx]
    split_ifs with h
    · exact absurd ((lqrIdxEquiv T).injective h) (by simp)
    · rfl
  have hdot_x : ∀ t : Fin (T + 1),
      (fun p ↦ ξ.ofLp (lqrIdxEquiv T (Sum.inl (t, p)))) ⬝ᵥ
        (lqrStateCostQ *ᵥ fun p ↦ ξ.ofLp (lqrIdxEquiv T (Sum.inl (t, p)))) =
        if t = Fin.last T then (0.1 : ℝ) else 0 := fun t ↦ by
    rw [lqrStateCostQ_def, Matrix.smul_mulVec, dotProduct_smul, Matrix.one_mulVec, dotProduct,
      smul_eq_mul]
    simp_rw [hx]
    split_ifs with ht
    · rw [Finset.sum_eq_single (0 : Fin 4)]
      · simp [ht]
      · intro p _ hp; simp [hp]
      · intro hp; exact False.elim (hp (Finset.mem_univ _))
    · simp [ht]
  have hdot_u : ∀ t : Fin T,
      (fun q ↦ ξ.ofLp (lqrIdxEquiv T (Sum.inr (t, q)))) ⬝ᵥ
        (lqrControlCostR *ᵥ fun q ↦ ξ.ofLp (lqrIdxEquiv T (Sum.inr (t, q)))) = 0 := fun t ↦ by
    simp_rw [dotProduct, mulVec, dotProduct, hu]; simp
  have hj : lqrObj T ξ θ = 0.05 := by
    rw [lqrObj_eq_stagewise_sum]; dsimp only; simp_rw [hdot_x, hdot_u]
    have hsum_cast : ∑ t : Fin T, (if t.castSucc = Fin.last T then (0.1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun t _ ↦ by simp [Fin.castSucc_lt_last t |>.ne]
    simp only [mul_zero, add_zero, ↓reduceIte]; rw [hsum_cast]; norm_num
  have hdc : 2 * lqrObjDoubleCount T ξ θ = 0.2 := by
    rw [lqrObjDoubleCount_apply]; dsimp only; simp_rw [hdot_x, hdot_u]
    rw [Finset.sum_eq_single (Fin.last T)]
    · norm_num
    · intro t _ ht; simp [ht]
    · intro ht; exact False.elim (ht (Finset.mem_univ _))
  exact ⟨ξ, θ, hθ, hξ_norm, hj, hdc, by linarith⟩

/-- Continuous linear map induced by a square matrix on `EuclideanSpace ℝ (Fin n)`. -/
def lqrEuclidOp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (A *ᵥ v.ofLp)
      map_add' := fun u v ↦ by ext i; simp [mulVec_add]
      map_smul' := fun c u ↦ by ext i; simp [Matrix.mulVec_smul] }

/-- Definitional formula for `lqrEuclidOp`. -/
theorem lqrEuclidOp_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    lqrEuclidOp A = LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ WithLp.toLp 2 (A *ᵥ v.ofLp)
        map_add' := fun u v ↦ by ext i; simp [mulVec_add]
        map_smul' := fun c u ↦ by ext i; simp [Matrix.mulVec_smul] } := by rfl

/-- Applied formula for `lqrEuclidOp`. -/
@[simp] theorem lqrEuclidOp_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : lqrEuclidOp A v = WithLp.toLp 2 (A *ᵥ v.ofLp) := by
  rw [lqrEuclidOp_def, LinearMap.coe_toContinuousLinearMap']; rfl

/-- **Compiled-source erratum counterexample (Sec. 6.2.1 `‖P‖₂ = ‖H⁻¹‖₂`)**: at `T = 10` and
`θ₀ = 0.9`, equality-constrained vectors `z ∈ ker M` satisfy `‖z_u‖² ≤ 4 ‖z_x‖²`, yielding
`zᵀ H z ≥ (23 / 250) ‖z‖²` and `‖P‖₂ ≤ 250 / 23`, whereas the unit control coordinate vector
gives `‖H⁻¹‖₂ ≥ 100 / 9 > 250 / 23`, so `‖P‖₂ ≠ ‖H⁻¹‖₂`. -/
theorem erratum_lqr_baseline_sens_opNorm_eq_counterexample :
    let H := lqrHess 10 0.9
    let M := lqrConstraintMat 10
    ‖lqrEuclidOp (lqrKktSensOp H M)‖ ≤ (250 / 23 : ℝ) ∧
      (100 / 9 : ℝ) ≤ ‖lqrEuclidOp H⁻¹‖ ∧
      ‖lqrEuclidOp (lqrKktSensOp H M)‖ < ‖lqrEuclidOp H⁻¹‖ ∧
      ‖lqrEuclidOp (lqrKktSensOp H M)‖ ≠ ‖lqrEuclidOp H⁻¹‖ := by
  intro H M
  have hH_pos : H.PosDef := lqrHess_posDef 10 (by norm_num)
  have hP_le : ‖lqrEuclidOp (lqrKktSensOp H M)‖ ≤ (250 / 23 : ℝ) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    let z := lqrKktSensOp H M *ᵥ v.ofLp
    let μ := -((M * H⁻¹ * Mᵀ)⁻¹ * M * H⁻¹) *ᵥ v.ofLp
    have hkkt := lqrKktSensOp_solves_kkt hH_pos (lqrConstraintMat_hasFullRowRank 10) v.ofLp
    rw [lqrKktMat_mulVec_sumElim] at hkkt
    have hstat : H *ᵥ z + Mᵀ *ᵥ μ = -v.ofLp := funext fun i ↦ congrFun hkkt (Sum.inl i)
    have hfeas : M *ᵥ z = 0 := funext fun j ↦ congrFun hkkt (Sum.inr j)
    let zx : Fin 11 → Fin 4 → ℝ := fun t i ↦ z (lqrIdxEquiv 10 (Sum.inl (t, i)))
    let zu : Fin 10 → Fin 2 → ℝ := fun m q ↦ z (lqrIdxEquiv 10 (Sum.inr (m, q)))
    have hdyn1 : ∀ m : Fin 10, zu m 0 = zx m.succ 1 - zx m.castSucc 1 := fun m ↦ by
      have hm := congrFun hfeas (m.succ, 1); rw [lqrConstraintMat_mulVec_succ, Pi.zero_apply] at hm
      have hA : (lqrDynA *ᵥ fun p ↦ z (lqrIdxEquiv 10 (Sum.inl (m.castSucc, p)))) 1 =
          zx m.castSucc 1 := by simp [mulVec, dotProduct, Fin.sum_univ_four, zx]
      have hB : (lqrDynB *ᵥ fun q ↦ z (lqrIdxEquiv 10 (Sum.inr (m, q)))) 1 = zu m 0 := by
        simp [mulVec, dotProduct, Fin.sum_univ_two, zu]
      change zx m.succ 1 - _ - _ = 0 at hm; rw [hA, hB] at hm; linarith
    have hdyn3 : ∀ m : Fin 10, zu m 1 = zx m.succ 3 - zx m.castSucc 3 := fun m ↦ by
      have hm := congrFun hfeas (m.succ, 3); rw [lqrConstraintMat_mulVec_succ, Pi.zero_apply] at hm
      have hA : (lqrDynA *ᵥ fun p ↦ z (lqrIdxEquiv 10 (Sum.inl (m.castSucc, p)))) 3 =
          zx m.castSucc 3 := by simp [mulVec, dotProduct, Fin.sum_univ_four, zx]
      have hB : (lqrDynB *ᵥ fun q ↦ z (lqrIdxEquiv 10 (Sum.inr (m, q)))) 3 = zu m 1 := by
        simp [mulVec, dotProduct, Fin.sum_univ_two, zu]
      change zx m.succ 3 - _ - _ = 0 at hm; rw [hA, hB] at hm; linarith
    let Sx : ℝ := ∑ t : Fin 11, ∑ i : Fin 4, (zx t i) ^ 2
    let Su : ℝ := ∑ m : Fin 10, ∑ q : Fin 2, (zu m q) ^ 2
    have hsum_cast : ∀ p : Fin 4,
        ∑ m : Fin 10, (zx m.castSucc p) ^ 2 ≤ ∑ t : Fin 11, (zx t p) ^ 2 := fun p ↦ by
      conv_rhs => rw [Fin.sum_univ_castSucc]
      exact le_add_of_nonneg_right (sq_nonneg (zx (Fin.last 10) p))
    have hsum_succ : ∀ p : Fin 4,
        ∑ m : Fin 10, (zx m.succ p) ^ 2 ≤ ∑ t : Fin 11, (zx t p) ^ 2 := fun p ↦ by
      conv_rhs => rw [Fin.sum_univ_succ]
      exact le_add_of_nonneg_left (sq_nonneg (zx 0 p))
    have hsum_bd : ∀ (u : Fin 10 → ℝ) (i : Fin 4),
        (∀ m : Fin 10, u m = zx m.succ i - zx m.castSucc i) →
        ∑ m : Fin 10, (u m) ^ 2 ≤ 4 * ∑ t : Fin 11, (zx t i) ^ 2 := fun u i hu ↦ by
      calc ∑ m : Fin 10, (u m) ^ 2
          ≤ ∑ m : Fin 10, 2 * ((zx m.succ i) ^ 2 + (zx m.castSucc i) ^ 2) :=
            Finset.sum_le_sum fun m _ ↦ by
              rw [hu m]; nlinarith [sq_nonneg (zx m.succ i + zx m.castSucc i)]
        _ = 2 * (∑ m : Fin 10, (zx m.succ i) ^ 2 + ∑ m : Fin 10, (zx m.castSucc i) ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ 2 * (∑ t : Fin 11, (zx t i) ^ 2 + ∑ t : Fin 11, (zx t i) ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add (hsum_succ i) (hsum_cast i)) (by norm_num)
        _ = 4 * ∑ t : Fin 11, (zx t i) ^ 2 := by ring
    have hSu_le : Su ≤ 4 * Sx := by
      have h0 := hsum_bd (fun m ↦ zu m 0) 1 hdyn1
      have h1 := hsum_bd (fun m ↦ zu m 1) 3 hdyn3
      have hSx_sub : ∑ t : Fin 11, ((zx t 1) ^ 2 + (zx t 3) ^ 2) ≤ Sx := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        rw [Fin.sum_univ_four]; nlinarith [sq_nonneg (zx t 0), sq_nonneg (zx t 2)]
      calc Su = ∑ m : Fin 10, ((zu m 0) ^ 2 + (zu m 1) ^ 2) :=
            Finset.sum_congr rfl fun m _ ↦ Fin.sum_univ_two _
        _ = ∑ m : Fin 10, (zu m 0) ^ 2 + ∑ m : Fin 10, (zu m 1) ^ 2 := Finset.sum_add_distrib
        _ ≤ 4 * (∑ t : Fin 11, (zx t 1) ^ 2 + ∑ t : Fin 11, (zx t 3) ^ 2) := by linarith
        _ = 4 * ∑ t : Fin 11, ((zx t 1) ^ 2 + (zx t 3) ^ 2) := by rw [Finset.sum_add_distrib]
        _ ≤ 4 * Sx := by linarith
    have hnorm_z : ‖WithLp.toLp 2 z‖ ^ 2 = Sx + Su := by
      rw [EuclideanSpace.real_norm_sq_eq, ← (lqrIdxEquiv 10).sum_comp, Fintype.sum_sum_type,
        Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hzHz_eq : z ⬝ᵥ (H *ᵥ z) = (0.1 : ℝ) * Sx + (0.09 : ℝ) * Su := by
      rw [show H = lqrHess 10 0.9 from rfl, lqrHess_eq_diagonal, dotProduct_diagonal_mulVec,
        ← (lqrIdxEquiv 10).sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Fintype.sum_prod_type]
      simp only [lqrHessDiag, Equiv.symm_apply_apply]
      have hL : (∑ t : Fin 11, ∑ i : Fin 4, (0.1 : ℝ) * (zx t i * zx t i)) = (0.1 : ℝ) * Sx := by
        simp only [Sx, ← Finset.mul_sum, sq]
      have hR : (∑ m : Fin 10, ∑ q : Fin 2, (0.9 * (0.1 : ℝ)) * (zu m q * zu m q)) =
          (0.09 : ℝ) * Su := by
        have hc : (0.9 * (0.1 : ℝ)) = 0.09 := by norm_num
        simp only [hc, Su, ← Finset.mul_sum, sq]
      exact congrArg₂ (· + ·) hL hR
    have hray : (23 / 250 : ℝ) * ‖WithLp.toLp 2 z‖ ^ 2 ≤ z ⬝ᵥ (H *ᵥ z) := by
      rw [hnorm_z, hzHz_eq]; linarith
    have hzM : z ⬝ᵥ (Mᵀ *ᵥ μ) = 0 :=
      (dotProduct_mulVec z Mᵀ μ).trans (by rw [vecMul_transpose, hfeas, zero_dotProduct])
    have hzHz : z ⬝ᵥ (H *ᵥ z) = -(z ⬝ᵥ v.ofLp) := by
      rw [eq_sub_of_add_eq hstat, dotProduct_sub, dotProduct_neg, hzM, sub_zero]
    have hcs : -(z ⬝ᵥ v.ofLp) ≤ ‖WithLp.toLp 2 z‖ * ‖v‖ := by
      have hinner : ⟪WithLp.toLp 2 (-z), v⟫_ℝ = -(z ⬝ᵥ v.ofLp) := by
        simp only [PiLp.inner_apply, Pi.neg_apply, RCLike.inner_apply, conj_trivial, dotProduct]
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [← hinner]; simpa [norm_neg] using real_inner_le_norm (WithLp.toLp 2 (-z)) v
    have hquad : (23 / 250 : ℝ) * ‖WithLp.toLp 2 z‖ ^ 2 ≤ ‖WithLp.toLp 2 z‖ * ‖v‖ := by
      linarith [hray, hzHz, hcs]
    change ‖WithLp.toLp 2 z‖ ≤ (250 / 23 : ℝ) * ‖v‖
    by_cases hz0 : ‖WithLp.toLp 2 z‖ = 0
    · rw [hz0]; positivity
    · have hzpos : 0 < ‖WithLp.toLp 2 z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz0)
      nlinarith [sq ‖WithLp.toLp 2 z‖, hquad]
  have hHinv_ge : (100 / 9 : ℝ) ≤ ‖lqrEuclidOp H⁻¹‖ := by
    let idx := lqrIdxEquiv 10 (Sum.inr (0, 0))
    let e : EuclideanSpace ℝ (Fin (4 * (10 + 1) + 2 * 10)) := EuclideanSpace.single idx 1
    have he_norm : ‖e‖ = 1 := by simp [e, EuclideanSpace.single, PiLp.norm_single]
    have hHu : H *ᵥ ((100 / 9 : ℝ) • e.ofLp) = e.ofLp := by
      rw [show H = lqrHess 10 0.9 from rfl, lqrHess_eq_diagonal]; ext k; rw [Matrix.mulVec_diagonal]
      by_cases hk : k = idx
      · subst hk; simp only [Pi.smul_apply, smul_eq_mul, lqrHessDiag, idx, Equiv.symm_apply_apply]
        ring
      · simp [e, EuclideanSpace.single, hk]
    have hinv_e : H⁻¹ *ᵥ e.ofLp = (100 / 9 : ℝ) • e.ofLp := by
      have hHH : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H
        ((Matrix.isUnit_iff_isUnit_det H).mp hH_pos.isUnit)
      calc H⁻¹ *ᵥ e.ofLp = H⁻¹ *ᵥ (H *ᵥ ((100 / 9 : ℝ) • e.ofLp)) := by rw [hHu]
        _ = (H⁻¹ * H) *ᵥ ((100 / 9 : ℝ) • e.ofLp) := by rw [mulVec_mulVec]
        _ = (100 / 9 : ℝ) • e.ofLp := by rw [hHH, one_mulVec]
    have hev : ‖lqrEuclidOp H⁻¹ e‖ = 100 / 9 := by
      rw [lqrEuclidOp_apply, hinv_e]; change ‖(100 / 9 : ℝ) • e‖ = 100 / 9
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), he_norm, mul_one]
    have hle := (lqrEuclidOp H⁻¹).le_opNorm e; rw [hev, he_norm, mul_one] at hle; exact hle
  have hlt : ‖lqrEuclidOp (lqrKktSensOp H M)‖ < ‖lqrEuclidOp H⁻¹‖ :=
    lt_of_le_of_lt hP_le (lt_of_lt_of_le (by norm_num) hHinv_ge)
  exact ⟨hP_le, hHinv_ge, hlt, hlt.ne⟩

end Erratum

end Papers.arxiv_2604_27355

end
