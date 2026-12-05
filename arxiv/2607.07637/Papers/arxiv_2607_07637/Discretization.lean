module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C G Krishnanunni, Thomas Scott, Tan
   Bui-Thanh, "An optimal control approach for neural network architecture adaptation with a
   posteriori error estimation", arXiv:2607.07637 (v1), https://arxiv.org/abs/2607.07637v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07637.ErrorEstimation
public import PaperLib.NumericalAnalysis.FiniteElement.AdaptiveMarking

/-!
# Two-Level Discretization and Algorithm 1 Adaptive Refinement

Two-level forward/adjoint sub-discretization (§5.2), `K = 1` reduction to the coarse discrete
ResNet, Algorithm 1 (`Algo_full`) error-maximization and function-preserving midpoint layer
insertion, and exact two-level substep refinement invariants.

## Main declarations

* Two-level discretization (§5.2): `substepTime`, `polygonalInterp_substepTime_eq`,
  `twoLevelInputState`, `twoLevelIntervalSubstates`, `twoLevelForwardHidden`,
  `twoLevelForwardOutput`, `twoLevelForwardLoss`, `twoLevelForwardHidden_one_eq_discrete`,
  `twoLevelForwardLoss_one_eq_discrete`, `twoLevelBackwardSubstep`, `twoLevelIntervalAdjoints`,
  `twoLevelBackwardAdjoint`, `twoLevelBackwardAdjoint_one_eq`, `twoLevelSubstepInterp`,
  `twoLevelSubstepInterp_node`, `twoLevelSubstepInterp_mem_paramFemSpace`.
* Algorithm 1 (`Algo_full`): `maxErrorInterval`, `le_maxErrorInterval`,
  `error_maxErrorInterval_eq_maxIndicator`, `insertMidpointNodes`, `insertMidpointValues`,
  `strictMono_insertMidpointNodes`, `polygonalInterp_insertMidpoint`,
  `paramFemSpace_le_insertMidpoint`, `stepSize_insertMidpointNodes_castSucc`,
  `stepSize_insertMidpointNodes_mid_left`, `stepSize_insertMidpointNodes_mid_right`,
  `stepSize_insertMidpointNodes_succ`, `twoLevelIntervalSubstates_insertMidpoint_lt`,
  `twoLevelIntervalSubstates_insertMidpoint_gt`, `twoLevelIntervalSubstates_insertMidpoint_mid`,
  `twoLevelForwardHidden_insertMidpoint_le`, `twoLevelIntervalAdjoints_insertMidpoint_lt`,
  `twoLevelIntervalAdjoints_insertMidpoint_gt`, `twoLevelIntervalAdjoints_insertMidpoint_mid`,
  `AlgoArchitecture`, `algoRefineStep`, `algoRefineStep_preserves_polygonalInterp`,
  `algoRefineStep_preserves_hidden_le`, `algoWhileGuard`, `algo_while_loop_terminates`.

## Source correspondence

* `main.tex`:
  `\label{substep_times}`, `\label{Algo_full}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_07637

open MeasureTheory Set
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Two-Level Forward and Adjoint Discretization (§5.2) -/

section TwoLevelDiscretization

/-- Substep time point `t_k^{(r)} = t_k + (r * h_k) / K` for `r = 0, ..., K`
(`substep_times`). -/
def substepTime {N : ℕ} (t : Fin (N + 2) → ℝ) (K : ℕ) (k : Fin (N + 1)) (r : ℕ) : ℝ :=
  t k.castSucc + ((r : ℝ) * stepSize t k) / (K : ℝ)

lemma substepTime_def {N : ℕ} (t : Fin (N + 2) → ℝ) (K : ℕ) (k : Fin (N + 1)) (r : ℕ) :
    substepTime t K k r = t k.castSucc + ((r : ℝ) * stepSize t k) / (K : ℝ) := by rfl

@[simp]
lemma substepTime_zero {N : ℕ} (t : Fin (N + 2) → ℝ) (K : ℕ) (k : Fin (N + 1)) :
    substepTime t K k 0 = t k.castSucc := by
  simp [substepTime_def]

lemma substepTime_last {N : ℕ} (t : Fin (N + 2) → ℝ) {K : ℕ} (hK : 0 < K) (k : Fin (N + 1)) :
    substepTime t K k K = t k.succ := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [substepTime_def, stepSize_def]
  field_simp [hK0]
  ring

theorem substepTime_mem_Icc {N : ℕ} {t : Fin (N + 2) → ℝ} (ht : StrictMono t)
    {K r : ℕ} (hK : 0 < K) (hr : r ≤ K) (k : Fin (N + 1)) :
    substepTime t K k r ∈ Icc (t k.castSucc) (t k.succ) := by
  have hstep : 0 ≤ stepSize t k := (stepSize_pos ht k).le
  have hK0 : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hr_le : (r : ℝ) ≤ K := Nat.cast_le.mpr hr
  have hdiv : ((r : ℝ) * stepSize t k) / (K : ℝ) ≤ stepSize t k := by
    rw [div_le_iff₀ hK0, mul_comm (stepSize t k)]
    exact mul_le_mul_of_nonneg_right hr_le hstep
  rw [substepTime_def]
  refine ⟨le_add_of_nonneg_right (div_nonneg (mul_nonneg (Nat.cast_nonneg r) hstep) hK0.le), ?_⟩
  rw [stepSize_def] at hdiv ⊢
  linarith

theorem strictMono_substepTime {N : ℕ} {t : Fin (N + 2) → ℝ} (ht : StrictMono t)
    {K : ℕ} (hK : 0 < K) (k : Fin (N + 1)) :
    StrictMono (fun r : Fin (K + 1) ↦ substepTime t K k r) := by
  intro a b hab
  have hstep : 0 < stepSize t k := stepSize_pos ht k
  have hK0 : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have habR : (a : ℝ) < b := Nat.cast_lt.mpr hab
  have hdiv : ((a : ℝ) * stepSize t k) / (K : ℝ) < ((b : ℝ) * stepSize t k) / (K : ℝ) :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right habR hstep) hK0
  simp only [substepTime_def]
  linarith

/-- At each substep `t_k^{(r)}`, the piecewise-linear interpolant evaluates directly to the
convex combination `(1 - r / K) • v_k + (r / K) • v_{k+1}` (`rep_new`). -/
theorem polygonalInterp_substepTime_eq {N : ℕ} {t : Fin (N + 2) → ℝ} (ht : StrictMono t)
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E]
    (v : Fin (N + 2) → E) {K r : ℕ} (hK : 0 < K) (hr : r ≤ K) (k : Fin (N + 1)) :
    TauCeti.polygonalInterp t v (substepTime t K k r) =
      (1 - (r : ℝ) / K) • v k.castSucc + ((r : ℝ) / K) • v k.succ := by
  have hmem := substepTime_mem_Icc ht hK hr k
  have hlt : t k.castSucc < t k.succ := ht k.castSucc_lt_succ
  have hne : t k.succ - t k.castSucc ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [TauCeti.polygonalInterp_eq_secantAffineMap ht v k hmem, TauCeti.secantAffineMap_apply,
    substepTime_def, stepSize_def]
  have hcoeff : (t k.succ - t k.castSucc)⁻¹ *
      (t k.castSucc + ((r : ℝ) * (t k.succ - t k.castSucc)) / (K : ℝ) - t k.castSucc) =
      (r : ℝ) / K := by
    field_simp [hne, hK0]
    ring
  rw [hcoeff, smul_sub, sub_smul, one_smul]
  abel

/-- Input-layer state `x̃_s^h(t_1) = σ_1(W̃_0 x_{s;0} + b̃_0)` (`input_l`). -/
def twoLevelInputState {n₀ n₁ : ℕ}
    (σ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (W₀ : Matrix (Fin n₁) (Fin n₀) ℝ) (b₀ : EuclideanSpace ℝ (Fin n₁))
    (xIn : EuclideanSpace ℝ (Fin n₀)) : EuclideanSpace ℝ (Fin n₁) :=
  σ₁ (Matrix.toEuclideanLin W₀ xIn + b₀)

lemma twoLevelInputState_def {n₀ n₁ : ℕ}
    (σ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (W₀ : Matrix (Fin n₁) (Fin n₀) ℝ) (b₀ : EuclideanSpace ℝ (Fin n₁))
    (xIn : EuclideanSpace ℝ (Fin n₀)) :
    twoLevelInputState σ₁ W₀ b₀ xIn = σ₁ (Matrix.toEuclideanLin W₀ xIn + b₀) := by rfl

/-- Fine forward Euler substep propagation on interval `I_k` for `r = 0, ..., K` (`discrete`). -/
def twoLevelIntervalSubstates {N n₁ : ℕ}
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (t : Fin (N + 2) → ℝ) (K : ℕ)
    (W : Fin (N + 2) → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : Fin (N + 2) → EuclideanSpace ℝ (Fin n₁))
    (k : Fin (N + 1)) (x₀ : EuclideanSpace ℝ (Fin n₁)) :
    Fin (K + 1) → EuclideanSpace ℝ (Fin n₁) :=
  Fin.induction x₀ fun r ih ↦
    discreteForwardStep σVec (stepSize t k / (K : ℝ))
      (TauCeti.polygonalInterp t W (substepTime t K k r))
      (TauCeti.polygonalInterp t b (substepTime t K k r)) ih

lemma twoLevelIntervalSubstates_def {N n₁ : ℕ}
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (t : Fin (N + 2) → ℝ) (K : ℕ)
    (W : Fin (N + 2) → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : Fin (N + 2) → EuclideanSpace ℝ (Fin n₁))
    (k : Fin (N + 1)) (x₀ : EuclideanSpace ℝ (Fin n₁)) :
    twoLevelIntervalSubstates σVec t K W b k x₀ =
      Fin.induction x₀ fun r ih ↦
        discreteForwardStep σVec (stepSize t k / (K : ℝ))
          (TauCeti.polygonalInterp t W (substepTime t K k r))
          (TauCeti.polygonalInterp t b (substepTime t K k r)) ih := by rfl

@[simp]
lemma twoLevelIntervalSubstates_zero {N n₁ : ℕ}
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (t : Fin (N + 2) → ℝ) (K : ℕ)
    (W : Fin (N + 2) → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : Fin (N + 2) → EuclideanSpace ℝ (Fin n₁))
    (k : Fin (N + 1)) (x₀ : EuclideanSpace ℝ (Fin n₁)) :
    twoLevelIntervalSubstates σVec t K W b k x₀ 0 = x₀ := by
  simp [twoLevelIntervalSubstates]

@[simp]
lemma twoLevelIntervalSubstates_succ {N n₁ : ℕ}
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (t : Fin (N + 2) → ℝ) (K : ℕ)
    (W : Fin (N + 2) → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : Fin (N + 2) → EuclideanSpace ℝ (Fin n₁))
    (k : Fin (N + 1)) (x₀ : EuclideanSpace ℝ (Fin n₁)) (r : Fin K) :
    twoLevelIntervalSubstates σVec t K W b k x₀ r.succ =
      discreteForwardStep σVec (stepSize t k / (K : ℝ))
        (TauCeti.polygonalInterp t W (substepTime t K k r))
        (TauCeti.polygonalInterp t b (substepTime t K k r))
        (twoLevelIntervalSubstates σVec t K W b k x₀ r.castSucc) := by
  simp [twoLevelIntervalSubstates]

/-- Coarse-node hidden states generated by the two-level sub-discretized forward Euler
scheme (`input_l`, `discrete`). -/
def twoLevelForwardHidden {N n₀ n₁ : ℕ}
    (σ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (t : Fin (N + 2) → ℝ) (K : ℕ)
    (W₀ : Matrix (Fin n₁) (Fin n₀) ℝ) (b₀ : EuclideanSpace ℝ (Fin n₁))
    (W : Fin (N + 2) → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : Fin (N + 2) → EuclideanSpace ℝ (Fin n₁))
    (xIn : EuclideanSpace ℝ (Fin n₀)) : Fin (N + 2) → EuclideanSpace ℝ (Fin n₁) :=
  Fin.induction (twoLevelInputState σ₁ W₀ b₀ xIn)
    (fun k ih ↦ twoLevelIntervalSubstates σVec t K W b k ih (Fin.last K))

lemma twoLevelForwardHidden_def {N n₀ n₁ : ℕ}
    (σ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (t : Fin (N + 2) → ℝ) (K : ℕ)
    (W₀ : Matrix (Fin n₁) (Fin n₀) ℝ) (b₀ : EuclideanSpace ℝ (Fin n₁))
    (W : Fin (N + 2) → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : Fin (N + 2) → EuclideanSpace ℝ (Fin n₁))
    (xIn : EuclideanSpace ℝ (Fin n₀)) :
    twoLevelForwardHidden σ₁ σVec t K W₀ b₀ W b xIn =
      Fin.induction (twoLevelInputState σ₁ W₀ b₀ xIn)
        (fun k ih ↦ twoLevelIntervalSubstates σVec t K W b k ih (Fin.last K)) := by rfl

@[simp]
lemma twoLevelForwardHidden_zero {N n₀ n₁ : ℕ}
    (σ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (t : Fin (N + 2) → ℝ) (K : ℕ)
    (W₀ : Matrix (Fin n₁) (Fin n₀) ℝ) (b₀ : EuclideanSpace ℝ (Fin n₁))
    (W : Fin (N + 2) → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : Fin (N + 2) → EuclideanSpace ℝ (Fin n₁))
    (xIn : EuclideanSpace ℝ (Fin n₀)) :
    twoLevelForwardHidden σ₁ σVec t K W₀ b₀ W b xIn 0 =
      twoLevelInputState σ₁ W₀ b₀ xIn := by
  simp [twoLevelForwardHidden]

@[simp]
lemma twoLevelForwardHidden_succ {N n₀ n₁ : ℕ}
    (σ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (t : Fin (N + 2) → ℝ) (K : ℕ)
    (W₀ : Matrix (Fin n₁) (Fin n₀) ℝ) (b₀ : EuclideanSpace ℝ (Fin n₁))
    (W : Fin (N + 2) → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : Fin (N + 2) → EuclideanSpace ℝ (Fin n₁))
    (xIn : EuclideanSpace ℝ (Fin n₀)) (k : Fin (N + 1)) :
    twoLevelForwardHidden σ₁ σVec t K W₀ b₀ W b xIn k.succ =
      twoLevelIntervalSubstates σVec t K W b k
        (twoLevelForwardHidden σ₁ σVec t K W₀ b₀ W b xIn k.castSucc) (Fin.last K) := by
  simp [twoLevelForwardHidden]

/-- Output-layer map `x̃_s^h(t_{T+1}) = σ_{T+1}(W̃_T x̃_s^h(t_T) + b̃_T)` (`output_l`). -/
def twoLevelForwardOutput {N n₀ n₁ nOut : ℕ}
    (σ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (σOut : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut))
    (t : Fin (N + 2) → ℝ) (K : ℕ)
    (W₀ : Matrix (Fin n₁) (Fin n₀) ℝ) (b₀ : EuclideanSpace ℝ (Fin n₁))
    (W : Fin (N + 2) → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : Fin (N + 2) → EuclideanSpace ℝ (Fin n₁))
    (WT : Matrix (Fin nOut) (Fin n₁) ℝ) (bT : EuclideanSpace ℝ (Fin nOut))
    (xIn : EuclideanSpace ℝ (Fin n₀)) : EuclideanSpace ℝ (Fin nOut) :=
  σOut (Matrix.toEuclideanLin WT
    (twoLevelForwardHidden σ₁ σVec t K W₀ b₀ W b xIn (Fin.last (N + 1))) + bT)

lemma twoLevelForwardOutput_def {N n₀ n₁ nOut : ℕ}
    (σ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (σOut : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut))
    (t : Fin (N + 2) → ℝ) (K : ℕ)
    (W₀ : Matrix (Fin n₁) (Fin n₀) ℝ) (b₀ : EuclideanSpace ℝ (Fin n₁))
    (W : Fin (N + 2) → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : Fin (N + 2) → EuclideanSpace ℝ (Fin n₁))
    (WT : Matrix (Fin nOut) (Fin n₁) ℝ) (bT : EuclideanSpace ℝ (Fin nOut))
    (xIn : EuclideanSpace ℝ (Fin n₀)) :
    twoLevelForwardOutput σ₁ σVec σOut t K W₀ b₀ W b WT bT xIn =
      σOut (Matrix.toEuclideanLin WT
        (twoLevelForwardHidden σ₁ σVec t K W₀ b₀ W b xIn (Fin.last (N + 1))) + bT) := by rfl

/-- Empirical objective of the two-level discretized ResNet architecture. -/
def twoLevelForwardLoss {N S n₀ n₁ nOut : ℕ}
    (loss : Fin S → EuclideanSpace ℝ (Fin nOut) → ℝ)
    (σ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (σOut : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut))
    (t : Fin (N + 2) → ℝ) (K : ℕ)
    (W₀ : Matrix (Fin n₁) (Fin n₀) ℝ) (b₀ : EuclideanSpace ℝ (Fin n₁))
    (W : Fin (N + 2) → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : Fin (N + 2) → EuclideanSpace ℝ (Fin n₁))
    (WT : Matrix (Fin nOut) (Fin n₁) ℝ) (bT : EuclideanSpace ℝ (Fin nOut))
    (xIn : Fin S → EuclideanSpace ℝ (Fin n₀)) : ℝ :=
  nnReducedLoss loss σOut WT bT fun s ↦
    twoLevelForwardHidden σ₁ σVec t K W₀ b₀ W b (xIn s) (Fin.last (N + 1))

lemma twoLevelForwardLoss_def {N S n₀ n₁ nOut : ℕ}
    (loss : Fin S → EuclideanSpace ℝ (Fin nOut) → ℝ)
    (σ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (σOut : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut))
    (t : Fin (N + 2) → ℝ) (K : ℕ)
    (W₀ : Matrix (Fin n₁) (Fin n₀) ℝ) (b₀ : EuclideanSpace ℝ (Fin n₁))
    (W : Fin (N + 2) → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : Fin (N + 2) → EuclideanSpace ℝ (Fin n₁))
    (WT : Matrix (Fin nOut) (Fin n₁) ℝ) (bT : EuclideanSpace ℝ (Fin nOut))
    (xIn : Fin S → EuclideanSpace ℝ (Fin n₀)) :
    twoLevelForwardLoss loss σ₁ σVec σOut t K W₀ b₀ W b WT bT xIn =
      nnReducedLoss loss σOut WT bT fun s ↦
        twoLevelForwardHidden σ₁ σVec t K W₀ b₀ W b (xIn s) (Fin.last (N + 1)) := by rfl

/-- When `K = 1`, `twoLevelForwardHidden` reduces identically to `discreteHiddenState` with
left-endpoint nodal parameters. -/
theorem twoLevelForwardHidden_one_eq_discrete {N n₀ n₁ : ℕ}
    (σ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    {t : Fin (N + 2) → ℝ} (ht : StrictMono t)
    (W₀ : Matrix (Fin n₁) (Fin n₀) ℝ) (b₀ : EuclideanSpace ℝ (Fin n₁))
    (W : Fin (N + 2) → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : Fin (N + 2) → EuclideanSpace ℝ (Fin n₁))
    (xIn : EuclideanSpace ℝ (Fin n₀)) (k : Fin (N + 2)) :
    twoLevelForwardHidden σ₁ σVec t 1 W₀ b₀ W b xIn k =
      discreteHiddenState σ₁ σVec t W₀ b₀
        (fun j ↦ W j.castSucc) (fun j ↦ b j.castSucc) xIn k := by
  induction k using Fin.induction with
  | zero => simp [twoLevelInputState]
  | succ k ih =>
    have hstep : twoLevelIntervalSubstates σVec t 1 W b k
        (twoLevelForwardHidden σ₁ σVec t 1 W₀ b₀ W b xIn k.castSucc) (Fin.last 1) =
        discreteForwardStep σVec (stepSize t k) (W k.castSucc) (b k.castSucc)
          (twoLevelForwardHidden σ₁ σVec t 1 W₀ b₀ W b xIn k.castSucc) := by
      have h1 : (Fin.last 1 : Fin 2) = (0 : Fin 1).succ := rfl
      rw [h1, twoLevelIntervalSubstates_succ, Fin.castSucc_zero,
        twoLevelIntervalSubstates_zero]
      simp [substepTime_zero, TauCeti.polygonalInterp_node ht]
    rw [twoLevelForwardHidden_succ, discreteHiddenState_succ, hstep, ih]

/-- When `K = 1`, `twoLevelForwardLoss` coincides with `discreteLoss`. -/
theorem twoLevelForwardLoss_one_eq_discrete {N S n₀ n₁ nOut : ℕ}
    (loss : Fin S → EuclideanSpace ℝ (Fin nOut) → ℝ)
    (σ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (σOut : EuclideanSpace ℝ (Fin nOut) → EuclideanSpace ℝ (Fin nOut))
    {t : Fin (N + 2) → ℝ} (ht : StrictMono t)
    (W₀ : Matrix (Fin n₁) (Fin n₀) ℝ) (b₀ : EuclideanSpace ℝ (Fin n₁))
    (W : Fin (N + 2) → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : Fin (N + 2) → EuclideanSpace ℝ (Fin n₁))
    (WT : Matrix (Fin nOut) (Fin n₁) ℝ) (bT : EuclideanSpace ℝ (Fin nOut))
    (xIn : Fin S → EuclideanSpace ℝ (Fin n₀)) :
    twoLevelForwardLoss loss σ₁ σVec σOut t 1 W₀ b₀ W b WT bT xIn =
      discreteLoss loss σ₁ σVec σOut t W₀ b₀
        (fun j ↦ W j.castSucc) (fun j ↦ b j.castSucc) WT bT xIn := by
  simp only [twoLevelForwardLoss, discreteLoss_def, nnReducedLoss_def]
  congr 2
  ext s
  rw [twoLevelForwardHidden_one_eq_discrete σ₁ σVec ht]

/-- Single backward Euler step from `t_k^{(r+1)}` to `t_k^{(r)}` for the adjoint ODE
`z' = -[∂σ(Wx + b)/∂x]ᵀ z` (`discretize_state`). -/
def twoLevelBackwardSubstep {n₁ : ℕ}
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (Δt : ℝ) (W : Matrix (Fin n₁) (Fin n₁) ℝ)
    (x b z : EuclideanSpace ℝ (Fin n₁)) : EuclideanSpace ℝ (Fin n₁) :=
  z + Δt • dSigmaDxTranspose σVec W x b z

lemma twoLevelBackwardSubstep_def {n₁ : ℕ}
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (Δt : ℝ) (W : Matrix (Fin n₁) (Fin n₁) ℝ)
    (x b z : EuclideanSpace ℝ (Fin n₁)) :
    twoLevelBackwardSubstep σVec Δt W x b z = z + Δt • dSigmaDxTranspose σVec W x b z := by rfl

/-- Reverse-time substep adjoint states on interval `I_k` indexed by backward step count
`m = 0, ..., K` (representing `t_k^{(K - m)}`). -/
def twoLevelIntervalAdjoints {N n₁ : ℕ}
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (t : Fin (N + 2) → ℝ) (K : ℕ)
    (W : Fin (N + 2) → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : Fin (N + 2) → EuclideanSpace ℝ (Fin n₁))
    (k : Fin (N + 1)) (xSub : Fin (K + 1) → EuclideanSpace ℝ (Fin n₁))
    (zEnd : EuclideanSpace ℝ (Fin n₁)) : Fin (K + 1) → EuclideanSpace ℝ (Fin n₁) :=
  Fin.induction zEnd fun m ih ↦
    let r : Fin (K + 1) := ⟨K - m, by omega⟩
    twoLevelBackwardSubstep σVec (stepSize t k / (K : ℝ))
      (TauCeti.polygonalInterp t W (substepTime t K k r))
      (xSub r) (TauCeti.polygonalInterp t b (substepTime t K k r)) ih

lemma twoLevelIntervalAdjoints_def {N n₁ : ℕ}
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (t : Fin (N + 2) → ℝ) (K : ℕ)
    (W : Fin (N + 2) → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : Fin (N + 2) → EuclideanSpace ℝ (Fin n₁))
    (k : Fin (N + 1)) (xSub : Fin (K + 1) → EuclideanSpace ℝ (Fin n₁))
    (zEnd : EuclideanSpace ℝ (Fin n₁)) :
    twoLevelIntervalAdjoints σVec t K W b k xSub zEnd =
      Fin.induction zEnd fun m ih ↦
        let r : Fin (K + 1) := ⟨K - m, by omega⟩
        twoLevelBackwardSubstep σVec (stepSize t k / (K : ℝ))
          (TauCeti.polygonalInterp t W (substepTime t K k r))
          (xSub r) (TauCeti.polygonalInterp t b (substepTime t K k r)) ih := by rfl

/-- Backward coarse-node adjoint propagation across intervals `I_N, ..., I_0`, indexed by
reverse step count `m = 0, ..., N + 1` (representing node `t_{N + 1 - m}`). -/
def twoLevelBackwardAdjoint {N n₁ : ℕ}
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (t : Fin (N + 2) → ℝ) (K : ℕ)
    (W : Fin (N + 2) → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : Fin (N + 2) → EuclideanSpace ℝ (Fin n₁))
    (xSub : Fin (N + 1) → Fin (K + 1) → EuclideanSpace ℝ (Fin n₁))
    (zTerm : EuclideanSpace ℝ (Fin n₁)) : Fin (N + 2) → EuclideanSpace ℝ (Fin n₁) :=
  Fin.induction zTerm fun m ih ↦
    let k : Fin (N + 1) := ⟨N - m, by omega⟩
    twoLevelIntervalAdjoints σVec t K W b k (xSub k) ih (Fin.last K)

lemma twoLevelBackwardAdjoint_def {N n₁ : ℕ}
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (t : Fin (N + 2) → ℝ) (K : ℕ)
    (W : Fin (N + 2) → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : Fin (N + 2) → EuclideanSpace ℝ (Fin n₁))
    (xSub : Fin (N + 1) → Fin (K + 1) → EuclideanSpace ℝ (Fin n₁))
    (zTerm : EuclideanSpace ℝ (Fin n₁)) :
    twoLevelBackwardAdjoint σVec t K W b xSub zTerm =
      Fin.induction zTerm fun m ih ↦
        let k : Fin (N + 1) := ⟨N - m, by omega⟩
        twoLevelIntervalAdjoints σVec t K W b k (xSub k) ih (Fin.last K) := by rfl

@[simp]
lemma twoLevelIntervalAdjoints_zero {N n₁ : ℕ}
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (t : Fin (N + 2) → ℝ) (K : ℕ)
    (W : Fin (N + 2) → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : Fin (N + 2) → EuclideanSpace ℝ (Fin n₁))
    (k : Fin (N + 1)) (xSub : Fin (K + 1) → EuclideanSpace ℝ (Fin n₁))
    (zEnd : EuclideanSpace ℝ (Fin n₁)) :
    twoLevelIntervalAdjoints σVec t K W b k xSub zEnd 0 = zEnd := by
  simp [twoLevelIntervalAdjoints]

@[simp]
lemma twoLevelIntervalAdjoints_succ {N n₁ : ℕ}
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (t : Fin (N + 2) → ℝ) (K : ℕ)
    (W : Fin (N + 2) → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : Fin (N + 2) → EuclideanSpace ℝ (Fin n₁))
    (k : Fin (N + 1)) (xSub : Fin (K + 1) → EuclideanSpace ℝ (Fin n₁))
    (zEnd : EuclideanSpace ℝ (Fin n₁)) (m : Fin K) :
    twoLevelIntervalAdjoints σVec t K W b k xSub zEnd m.succ =
      let r : Fin (K + 1) := ⟨K - m, by omega⟩
      twoLevelBackwardSubstep σVec (stepSize t k / (K : ℝ))
        (TauCeti.polygonalInterp t W (substepTime t K k r))
        (xSub r) (TauCeti.polygonalInterp t b (substepTime t K k r))
        (twoLevelIntervalAdjoints σVec t K W b k xSub zEnd m.castSucc) := by
  simp [twoLevelIntervalAdjoints]

@[simp]
lemma twoLevelBackwardAdjoint_zero {N n₁ : ℕ}
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (t : Fin (N + 2) → ℝ) (K : ℕ)
    (W : Fin (N + 2) → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : Fin (N + 2) → EuclideanSpace ℝ (Fin n₁))
    (xSub : Fin (N + 1) → Fin (K + 1) → EuclideanSpace ℝ (Fin n₁))
    (zTerm : EuclideanSpace ℝ (Fin n₁)) :
    twoLevelBackwardAdjoint σVec t K W b xSub zTerm 0 = zTerm := by
  simp [twoLevelBackwardAdjoint]

@[simp]
lemma twoLevelBackwardAdjoint_succ {N n₁ : ℕ}
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (t : Fin (N + 2) → ℝ) (K : ℕ)
    (W : Fin (N + 2) → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : Fin (N + 2) → EuclideanSpace ℝ (Fin n₁))
    (xSub : Fin (N + 1) → Fin (K + 1) → EuclideanSpace ℝ (Fin n₁))
    (zTerm : EuclideanSpace ℝ (Fin n₁)) (m : Fin (N + 1)) :
    twoLevelBackwardAdjoint σVec t K W b xSub zTerm m.succ =
      let k : Fin (N + 1) := ⟨N - m, by omega⟩
      twoLevelIntervalAdjoints σVec t K W b k (xSub k)
        (twoLevelBackwardAdjoint σVec t K W b xSub zTerm m.castSucc) (Fin.last K) := by
  simp [twoLevelBackwardAdjoint]

/-- When `K = 1`, one reverse step of `twoLevelBackwardAdjoint` evaluates a single backward
Euler substep on interval `k = ⟨N - m, _⟩` using the right-endpoint nodal parameters `W k.succ`,
`b k.succ`, and substep state `xSub k (Fin.last 1)` (`discretize_state`). -/
theorem twoLevelBackwardAdjoint_one_eq {N n₁ : ℕ}
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    {t : Fin (N + 2) → ℝ} (ht : StrictMono t)
    (W : Fin (N + 2) → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : Fin (N + 2) → EuclideanSpace ℝ (Fin n₁))
    (xSub : Fin (N + 1) → Fin 2 → EuclideanSpace ℝ (Fin n₁))
    (zTerm : EuclideanSpace ℝ (Fin n₁)) (m : Fin (N + 1)) :
    twoLevelBackwardAdjoint σVec t 1 W b xSub zTerm m.succ =
      let k : Fin (N + 1) := ⟨N - m, by omega⟩
      twoLevelBackwardSubstep σVec (stepSize t k) (W k.succ) (xSub k (Fin.last 1)) (b k.succ)
        (twoLevelBackwardAdjoint σVec t 1 W b xSub zTerm m.castSucc) := by
  rw [twoLevelBackwardAdjoint_succ]
  dsimp only
  set k : Fin (N + 1) := ⟨N - m, by omega⟩
  have h1 : (Fin.last 1 : Fin 2) = (0 : Fin 1).succ := rfl
  rw [h1, twoLevelIntervalAdjoints_succ]
  dsimp only
  have hr : (⟨1 - (0 : Fin 1), by omega⟩ : Fin 2) = Fin.last 1 := rfl
  rw [hr, Fin.castSucc_zero, twoLevelIntervalAdjoints_zero]
  simp [substepTime_last t Nat.one_pos k, TauCeti.polygonalInterp_node ht]

/-- Piecewise-linear interpolant of a discrete substep trajectory on interval `I_k`
(`procedure_n`). -/
def twoLevelSubstepInterp {N n₁ : ℕ} (t : Fin (N + 2) → ℝ) (K : ℕ) (k : Fin (N + 1))
    (xSub : Fin (K + 1) → EuclideanSpace ℝ (Fin n₁)) : ℝ → EuclideanSpace ℝ (Fin n₁) :=
  if hK : 0 < K then
    TauCeti.polygonalInterp
      (fun r : Fin ((K - 1) + 2) ↦
        substepTime t K k (r.cast (by omega : (K - 1) + 2 = K + 1)))
      (fun r : Fin ((K - 1) + 2) ↦
        xSub (r.cast (by omega : (K - 1) + 2 = K + 1)))
  else
    fun _ ↦ xSub 0

lemma twoLevelSubstepInterp_def {N n₁ : ℕ} (t : Fin (N + 2) → ℝ) (K : ℕ) (k : Fin (N + 1))
    (xSub : Fin (K + 1) → EuclideanSpace ℝ (Fin n₁)) :
    twoLevelSubstepInterp t K k xSub =
      if hK : 0 < K then
        TauCeti.polygonalInterp
          (fun r : Fin ((K - 1) + 2) ↦
            substepTime t K k (r.cast (by omega : (K - 1) + 2 = K + 1)))
          (fun r : Fin ((K - 1) + 2) ↦
            xSub (r.cast (by omega : (K - 1) + 2 = K + 1)))
      else
        fun _ ↦ xSub 0 := by rfl

/-- Nodal interpolation property of `twoLevelSubstepInterp` at every substep point `t_k^{(r)}`
(`procedure_n`). -/
theorem twoLevelSubstepInterp_node {N n₁ : ℕ} {t : Fin (N + 2) → ℝ} (ht : StrictMono t)
    {K : ℕ} (hK : 0 < K) (k : Fin (N + 1))
    (xSub : Fin (K + 1) → EuclideanSpace ℝ (Fin n₁)) (r : Fin (K + 1)) :
    twoLevelSubstepInterp t K k xSub (substepTime t K k r) = xSub r := by
  have hInterp : twoLevelSubstepInterp t K k xSub =
      TauCeti.polygonalInterp
        (fun i : Fin ((K - 1) + 2) ↦
          substepTime t K k (i.cast (by omega : (K - 1) + 2 = K + 1)))
        (fun i : Fin ((K - 1) + 2) ↦
          xSub (i.cast (by omega : (K - 1) + 2 = K + 1))) :=
    dite_eq_left hK
  rw [hInterp]
  let r' : Fin ((K - 1) + 2) := r.cast (by omega : K + 1 = (K - 1) + 2)
  have hmono : StrictMono (fun i : Fin ((K - 1) + 2) ↦
      substepTime t K k (i.cast (by omega : (K - 1) + 2 = K + 1))) :=
    fun a b hab ↦ strictMono_substepTime ht hK k hab
  have hr : substepTime t K k r =
      substepTime t K k (r'.cast (by omega : (K - 1) + 2 = K + 1)) := by
    congr 1
  rw [hr, TauCeti.polygonalInterp_node hmono]
  rfl

/-- The substep interpolant `twoLevelSubstepInterp` belongs to `ParamFemSpace` on the substep mesh
(`procedure_n`). -/
theorem twoLevelSubstepInterp_mem_paramFemSpace {N n₁ : ℕ} {t : Fin (N + 2) → ℝ}
    (ht : StrictMono t) {K : ℕ} (hK : 0 < K) (k : Fin (N + 1))
    (xSub : Fin (K + 1) → EuclideanSpace ℝ (Fin n₁)) :
    twoLevelSubstepInterp t K k xSub ∈
      ParamFemSpace
        (fun r : Fin ((K - 1) + 2) ↦
          substepTime t K k (r.cast (by omega : (K - 1) + 2 = K + 1)))
        (EuclideanSpace ℝ (Fin n₁)) := by
  have hInterp : twoLevelSubstepInterp t K k xSub =
      TauCeti.polygonalInterp
        (fun i : Fin ((K - 1) + 2) ↦
          substepTime t K k (i.cast (by omega : (K - 1) + 2 = K + 1)))
        (fun i : Fin ((K - 1) + 2) ↦
          xSub (i.cast (by omega : (K - 1) + 2 = K + 1))) :=
    dite_eq_left hK
  rw [hInterp]
  have hmono : StrictMono (fun i : Fin ((K - 1) + 2) ↦
      substepTime t K k (i.cast (by omega : (K - 1) + 2 = K + 1))) :=
    fun a b hab ↦ strictMono_substepTime ht hK k hab
  exact polygonalInterp_mem_paramFemSpace hmono _

end TwoLevelDiscretization

/-! ### 2. Algorithm 1: Error Maximization, Midpoint Refinement, and Substep Invariants -/

section AlgorithmOne

/-- Interval index `n* = arg max_n E_n` maximizing the interval error indicator
(`Algo_full`, line 6). -/
def maxErrorInterval {N : ℕ} (E : Fin (N + 1) → ℝ) : Fin (N + 1) :=
  Classical.choose
    (Finset.exists_max_image (Finset.univ : Finset (Fin (N + 1))) E Finset.univ_nonempty)

lemma maxErrorInterval_def {N : ℕ} (E : Fin (N + 1) → ℝ) :
    maxErrorInterval E = Classical.choose
      (Finset.exists_max_image (Finset.univ : Finset (Fin (N + 1))) E
        Finset.univ_nonempty) := by rfl

/-- Maximality of `maxErrorInterval E` over all intervals `n : Fin (N + 1)`. -/
theorem le_maxErrorInterval {N : ℕ} (E : Fin (N + 1) → ℝ) (n : Fin (N + 1)) :
    E n ≤ E (maxErrorInterval E) :=
  (Classical.choose_spec
    (Finset.exists_max_image (Finset.univ : Finset (Fin (N + 1))) E
      Finset.univ_nonempty)).2 n (Finset.mem_univ n)

/-- Bridge to `FiniteElement.maxIndicator` from `AdaptiveMarking`: `maxErrorInterval E`
attains the global maximum indicator value `FiniteElement.maxIndicator Finset.univ E`. -/
theorem error_maxErrorInterval_eq_maxIndicator {N : ℕ} (E : Fin (N + 1) → ℝ) :
    E (maxErrorInterval E) = FiniteElement.maxIndicator Finset.univ E := by
  refine le_antisymm ?_ ?_
  · exact FiniteElement.le_maxIndicator (Finset.mem_univ (maxErrorInterval E))
  · obtain ⟨k, -, hk⟩ := FiniteElement.exists_mem_eq_maxIndicator
      (Finset.univ_nonempty : (Finset.univ : Finset (Fin (N + 1))).Nonempty) (η := E)
    rw [← hk]
    exact le_maxErrorInterval E k

/-- Refined mesh obtained by inserting the midpoint `(t_{n*} + t_{n* + 1}) / 2` between
nodes `n*` and `n* + 1` (`Algo_full`, lines 7-8). -/
def insertMidpointNodes {N : ℕ} (t : Fin (N + 2) → ℝ) (nStar : Fin (N + 1)) :
    Fin (N + 3) → ℝ :=
  Fin.insertNth nStar.castSucc.succ ((t nStar.castSucc + t nStar.succ) / 2) t

lemma insertMidpointNodes_def {N : ℕ} (t : Fin (N + 2) → ℝ) (nStar : Fin (N + 1)) :
    insertMidpointNodes t nStar =
      Fin.insertNth nStar.castSucc.succ ((t nStar.castSucc + t nStar.succ) / 2) t := by rfl

/-- Refined nodal parameter array inserting the midpoint average `(v_{n*} + v_{n* + 1}) / 2`
(`Algo_full`, line 7). -/
def insertMidpointValues {N : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (v : Fin (N + 2) → E) (nStar : Fin (N + 1)) : Fin (N + 3) → E :=
  Fin.insertNth nStar.castSucc.succ ((1 / 2 : ℝ) • (v nStar.castSucc + v nStar.succ)) v

lemma insertMidpointValues_def {N : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (v : Fin (N + 2) → E) (nStar : Fin (N + 1)) :
    insertMidpointValues v nStar =
      Fin.insertNth nStar.castSucc.succ
        ((1 / 2 : ℝ) • (v nStar.castSucc + v nStar.succ)) v := by rfl

@[simp]
lemma insertMidpointNodes_mid {N : ℕ} (t : Fin (N + 2) → ℝ) (nStar : Fin (N + 1)) :
    insertMidpointNodes t nStar nStar.castSucc.succ =
      (t nStar.castSucc + t nStar.succ) / 2 :=
  Fin.insertNth_apply_same _ _ _

lemma insertMidpointNodes_castSucc_of_le {N : ℕ} (t : Fin (N + 2) → ℝ)
    (nStar : Fin (N + 1)) {j : Fin (N + 2)} (hj : j ≤ nStar.castSucc) :
    insertMidpointNodes t nStar j.castSucc = t j := by
  rw [insertMidpointNodes, ← Fin.succAbove_succ_of_le nStar.castSucc j hj,
    Fin.insertNth_apply_succAbove]

lemma insertMidpointNodes_succ_of_lt {N : ℕ} (t : Fin (N + 2) → ℝ)
    (nStar : Fin (N + 1)) {j : Fin (N + 2)} (hj : nStar.castSucc < j) :
    insertMidpointNodes t nStar j.succ = t j := by
  rw [insertMidpointNodes, ← Fin.succAbove_succ_of_lt nStar.castSucc j hj,
    Fin.insertNth_apply_succAbove]

lemma insertMidpointValues_mid {N : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (v : Fin (N + 2) → E) (nStar : Fin (N + 1)) :
    insertMidpointValues v nStar nStar.castSucc.succ =
      (1 / 2 : ℝ) • (v nStar.castSucc + v nStar.succ) :=
  Fin.insertNth_apply_same _ _ _

lemma insertMidpointValues_castSucc_of_le {N : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (v : Fin (N + 2) → E) (nStar : Fin (N + 1)) {j : Fin (N + 2)} (hj : j ≤ nStar.castSucc) :
    insertMidpointValues v nStar j.castSucc = v j := by
  rw [insertMidpointValues, ← Fin.succAbove_succ_of_le nStar.castSucc j hj,
    Fin.insertNth_apply_succAbove]

lemma insertMidpointValues_succ_of_lt {N : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (v : Fin (N + 2) → E) (nStar : Fin (N + 1)) {j : Fin (N + 2)} (hj : nStar.castSucc < j) :
    insertMidpointValues v nStar j.succ = v j := by
  rw [insertMidpointValues, ← Fin.succAbove_succ_of_lt nStar.castSucc j hj,
    Fin.insertNth_apply_succAbove]

/-- Midpoint insertion preserves the initial node `tFirst`. -/
@[simp]
theorem tFirst_insertMidpointNodes {N : ℕ} (t : Fin (N + 2) → ℝ) (nStar : Fin (N + 1)) :
    tFirst (insertMidpointNodes t nStar) = tFirst t := by
  rw [tFirst_def, tFirst_def]
  exact insertMidpointNodes_castSucc_of_le t nStar (Fin.zero_le _)

/-- Midpoint insertion preserves the final node `tLast`. -/
@[simp]
theorem tLast_insertMidpointNodes {N : ℕ} (t : Fin (N + 2) → ℝ) (nStar : Fin (N + 1)) :
    tLast (insertMidpointNodes t nStar) = tLast t := by
  rw [tLast_def, tLast_def]
  have hlt : nStar.castSucc < Fin.last (N + 1) := by
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_last]
    exact nStar.isLt
  exact insertMidpointNodes_succ_of_lt t nStar hlt

private lemma insertMidpointNodes_eval {N : ℕ} (t : Fin (N + 2) → ℝ) (nStar : Fin (N + 1))
    (j : Fin (N + 3)) :
    (j < nStar.castSucc.succ →
      ∃ j' : Fin (N + 2), j'.castSucc = j ∧ j' ≤ nStar.castSucc ∧
        insertMidpointNodes t nStar j = t j') ∧
    (nStar.castSucc.succ < j →
      ∃ j' : Fin (N + 2), j'.succ = j ∧ nStar.castSucc < j' ∧
        insertMidpointNodes t nStar j = t j') := by
  refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · have hle : (j : ℕ) ≤ nStar := by
      simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at hlt
      omega
    let j' : Fin (N + 2) := ⟨j, by omega⟩
    have hj'_le : j' ≤ nStar.castSucc := hle
    exact ⟨j', Fin.ext rfl, hj'_le, insertMidpointNodes_castSucc_of_le t nStar hj'_le⟩
  · have hgt' : (nStar : ℕ) + 1 < j := hgt
    let j' : Fin (N + 2) := ⟨(j : ℕ) - 1, by omega⟩
    have hj'_eq : j'.succ = j := Fin.ext (by simp [j']; omega)
    have hj'_gt : nStar.castSucc < j' := by
      simp only [Fin.lt_def, Fin.val_castSucc, j']
      omega
    exact ⟨j', hj'_eq, hj'_gt, hj'_eq ▸ insertMidpointNodes_succ_of_lt t nStar hj'_gt⟩

/-- Midpoint insertion preserves strict monotonicity of the mesh. -/
theorem strictMono_insertMidpointNodes {N : ℕ} {t : Fin (N + 2) → ℝ} (ht : StrictMono t)
    (nStar : Fin (N + 1)) :
    StrictMono (insertMidpointNodes t nStar) := by
  intro a b hab
  let mid : Fin (N + 3) := nStar.castSucc.succ
  rcases lt_trichotomy a mid with ha | rfl | ha <;>
      rcases lt_trichotomy b mid with hb | rfl | hb
  · obtain ⟨a', haeq_a, -, haeq⟩ := (insertMidpointNodes_eval t nStar a).1 ha
    obtain ⟨b', hbeq_b, -, hbeq⟩ := (insertMidpointNodes_eval t nStar b).1 hb
    have hab' : a' < b' := by
      have ha_val := congrArg Fin.val haeq_a
      have hb_val := congrArg Fin.val hbeq_b
      simp only [Fin.val_castSucc] at ha_val hb_val
      omega
    rw [haeq, hbeq]
    exact ht hab'
  · obtain ⟨a', -, ha_le, haeq⟩ := (insertMidpointNodes_eval t nStar a).1 ha
    rw [haeq, insertMidpointNodes_mid]
    have hta : t a' ≤ t nStar.castSucc := ht.monotone ha_le
    have hstep : t nStar.castSucc < t nStar.succ := ht nStar.castSucc_lt_succ
    linarith
  · obtain ⟨a', -, ha_le, haeq⟩ := (insertMidpointNodes_eval t nStar a).1 ha
    obtain ⟨b', -, hb_gt, hbeq⟩ := (insertMidpointNodes_eval t nStar b).2 hb
    rw [haeq, hbeq]
    exact ht (lt_of_le_of_lt ha_le hb_gt)
  · exact absurd hab (lt_asymm hb)
  · exact absurd hab (lt_irrefl _)
  · obtain ⟨b', -, hb_gt, hbeq⟩ := (insertMidpointNodes_eval t nStar b).2 hb
    rw [insertMidpointNodes_mid, hbeq]
    have hnb : nStar.succ ≤ b' := by
      simp only [Fin.lt_def, Fin.val_castSucc] at hb_gt
      exact hb_gt
    have htb : t nStar.succ ≤ t b' := ht.monotone hnb
    have hstep : t nStar.castSucc < t nStar.succ := ht nStar.castSucc_lt_succ
    linarith
  · exact absurd (ha.trans hab) (lt_asymm hb)
  · exact absurd hab (lt_asymm ha)
  · obtain ⟨a', haeq_idx, -, haeq⟩ := (insertMidpointNodes_eval t nStar a).2 ha
    obtain ⟨b', hbeq_idx, -, hbeq⟩ := (insertMidpointNodes_eval t nStar b).2 hb
    have hab' : a' < b' := by
      have ha_val := congrArg Fin.val haeq_idx
      have hb_val := congrArg Fin.val hbeq_idx
      simp only [Fin.val_succ] at ha_val hb_val
      omega
    rw [haeq, hbeq]
    exact ht hab'

private lemma secant_left_half {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {a b r : ℝ} (hab : a < b) (v₀ v₁ : E) :
    let m := (a + b) / 2
    TauCeti.secantAffineMap ![a, m] ![v₀, (1 / 2 : ℝ) • (v₀ + v₁)] 0 r =
      AffineMap.lineMap v₀ v₁ ((r - a) / (b - a)) := by
  intro m
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [TauCeti.secantAffineMap_apply]
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 : (m - a)⁻¹ * (r - a) = 2 * ((r - a) / (b - a)) := by
    have : m - a = (b - a) / 2 := by simp only [m]; ring
    rw [this]
    field_simp [hne]
  rw [h1, AffineMap.lineMap_apply_module']
  have hvec : (1 / 2 : ℝ) • (v₀ + v₁) - v₀ = (1 / 2 : ℝ) • (v₁ - v₀) := by
    rw [smul_add, smul_sub]
    module
  rw [hvec, smul_smul]
  have hc : 2 * ((r - a) / (b - a)) * (1 / 2 : ℝ) = (r - a) / (b - a) := by ring
  rw [hc]
  module

private lemma secant_right_half {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {a b r : ℝ} (hab : a < b) (v₀ v₁ : E) :
    let m := (a + b) / 2
    TauCeti.secantAffineMap ![m, b] ![(1 / 2 : ℝ) • (v₀ + v₁), v₁] 0 r =
      AffineMap.lineMap v₀ v₁ ((r - a) / (b - a)) := by
  intro m
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [TauCeti.secantAffineMap_apply]
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hm : b - m = (b - a) / 2 := by simp only [m]; ring
  have hcoeff : (b - m)⁻¹ * (r - m) = 2 * ((r - a) / (b - a)) - 1 := by
    have hrm : r - m = (r - a) - (b - a) / 2 := by simp only [m]; ring
    rw [hm, hrm]
    field_simp [hne]
  rw [hcoeff, AffineMap.lineMap_apply_module']
  have hvec : v₁ - (1 / 2 : ℝ) • (v₀ + v₁) = (1 / 2 : ℝ) • (v₁ - v₀) := by
    rw [smul_add, smul_sub]
    module
  rw [hvec, sub_smul, one_smul, smul_smul]
  have hc : 2 * ((r - a) / (b - a)) * (1 / 2 : ℝ) = (r - a) / (b - a) := by ring
  rw [hc]
  module

/-- **Function-preserving midpoint insertion (`Algo_full`, line 7)**: inserting a node at the
midpoint of `I_{n*}` with parameter values `(v_{n*} + v_{n*+1}) / 2` leaves the piecewise-linear
interpolant `TauCeti.polygonalInterp` identically unchanged everywhere on `ℝ`. -/
theorem polygonalInterp_insertMidpoint {N : ℕ} {t : Fin (N + 2) → ℝ} (ht : StrictMono t)
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] (v : Fin (N + 2) → E) (nStar : Fin (N + 1)) (r : ℝ) :
    TauCeti.polygonalInterp (insertMidpointNodes t nStar) (insertMidpointValues v nStar) r =
      TauCeti.polygonalInterp t v r := by
  set t' := insertMidpointNodes t nStar
  set v' := insertMidpointValues v nStar
  have ht' : StrictMono t' := strictMono_insertMidpointNodes ht nStar
  by_cases hle0 : r ≤ t 0
  · have hle0' : r ≤ t' 0 := by simpa [t', ← tFirst_def, tFirst_insertMidpointNodes] using hle0
    rw [TauCeti.polygonalInterp_of_le_first v' hle0', TauCeti.polygonalInterp_of_le_first v hle0]
    exact insertMidpointValues_castSucc_of_le v nStar (Fin.zero_le _)
  · by_cases hleLast : t (Fin.last (N + 1)) ≤ r
    · have hleLast' : t' (Fin.last (N + 2)) ≤ r := by
        simpa [t', ← tLast_def, tLast_insertMidpointNodes] using hleLast
      rw [TauCeti.polygonalInterp_of_last_le ht' v' hleLast',
        TauCeti.polygonalInterp_of_last_le ht v hleLast]
      have hlt : nStar.castSucc < Fin.last (N + 1) := by
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_last]; exact nStar.isLt
      exact insertMidpointValues_succ_of_lt v nStar hlt
    · have hr_icc : r ∈ Icc (tFirst t) (tLast t) := by
        rw [tFirst_def, tLast_def]
        exact ⟨(lt_of_not_ge hle0).le, (lt_of_not_ge hleLast).le⟩
      have hsub : Order.IsStrictIntervalSubdivision t (tFirst t) (tLast t) :=
        Order.isStrictIntervalSubdivision_iff.mpr
          ⟨ht, (tFirst_def t).symm, (tLast_def t).symm⟩
      rw [← hsub.isIntervalSubdivision.iUnion_Icc_castSucc_succ (Nat.succ_pos N)] at hr_icc
      obtain ⟨k, hk⟩ := mem_iUnion.mp hr_icc
      rcases lt_trichotomy k nStar with hlt | heq | hgt
      · let k' : Fin (N + 2) := k.castSucc
        have hle1 : k.castSucc ≤ nStar.castSucc := Fin.castSucc_le_castSucc_iff.mpr hlt.le
        have hle2 : k.succ ≤ nStar.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
        have ht1 : t' k'.castSucc = t k.castSucc := insertMidpointNodes_castSucc_of_le t nStar hle1
        have ht2 : t' k'.succ = t k.succ := insertMidpointNodes_castSucc_of_le t nStar hle2
        have hv1 : v' k'.castSucc = v k.castSucc := insertMidpointValues_castSucc_of_le v nStar hle1
        have hv2 : v' k'.succ = v k.succ := insertMidpointValues_castSucc_of_le v nStar hle2
        have hk' : r ∈ Icc (t' k'.castSucc) (t' k'.succ) := by rwa [ht1, ht2]
        rw [TauCeti.polygonalInterp_eq_secantAffineMap ht' v' k' hk',
          TauCeti.polygonalInterp_eq_secantAffineMap ht v k hk,
          TauCeti.secantAffineMap_apply, TauCeti.secantAffineMap_apply, ht1, ht2, hv1, hv2]
      · rw [heq] at hk
        let m := (t nStar.castSucc + t nStar.succ) / 2
        have hlt_step : t nStar.castSucc < t nStar.succ := ht nStar.castSucc_lt_succ
        by_cases hrm : r ≤ m
        · let k' : Fin (N + 2) := nStar.castSucc
          have ht1 : t' k'.castSucc = t nStar.castSucc :=
            insertMidpointNodes_castSucc_of_le t nStar Fin.le_rfl
          have ht2 : t' k'.succ = m := insertMidpointNodes_mid t nStar
          have hv1 : v' k'.castSucc = v nStar.castSucc :=
            insertMidpointValues_castSucc_of_le v nStar Fin.le_rfl
          have hv2 : v' k'.succ = (1 / 2 : ℝ) • (v nStar.castSucc + v nStar.succ) :=
            insertMidpointValues_mid v nStar
          have hk' : r ∈ Icc (t' k'.castSucc) (t' k'.succ) := by rw [ht1, ht2]; exact ⟨hk.1, hrm⟩
          rw [TauCeti.polygonalInterp_eq_secantAffineMap ht' v' k' hk',
            TauCeti.polygonalInterp_eq_secantAffineMap ht v nStar hk]
          have hsec1 : TauCeti.secantAffineMap t' v' k' r =
              TauCeti.secantAffineMap ![t nStar.castSucc, m]
                ![v nStar.castSucc, (1 / 2 : ℝ) • (v nStar.castSucc + v nStar.succ)] 0 r := by
            simp only [TauCeti.secantAffineMap_apply, Fin.castSucc_zero, Fin.succ_zero_eq_one,
              Matrix.cons_val_zero, Matrix.cons_val_one, ht1, ht2, hv1, hv2]
          have hsec2 : TauCeti.secantAffineMap t v nStar r =
              AffineMap.lineMap (v nStar.castSucc) (v nStar.succ)
                ((r - t nStar.castSucc) / (t nStar.succ - t nStar.castSucc)) := by
            rw [TauCeti.secantAffineMap_apply, AffineMap.lineMap_apply_module', div_eq_inv_mul]
            module
          rw [hsec1, hsec2]
          exact secant_left_half hlt_step (v nStar.castSucc) (v nStar.succ)
        · let k' : Fin (N + 2) := nStar.succ
          have hgt2 : nStar.castSucc < nStar.succ := nStar.castSucc_lt_succ
          have ht1 : t' k'.castSucc = m := insertMidpointNodes_mid t nStar
          have ht2 : t' k'.succ = t nStar.succ := insertMidpointNodes_succ_of_lt t nStar hgt2
          have hv1 : v' k'.castSucc = (1 / 2 : ℝ) • (v nStar.castSucc + v nStar.succ) :=
            insertMidpointValues_mid v nStar
          have hv2 : v' k'.succ = v nStar.succ := insertMidpointValues_succ_of_lt v nStar hgt2
          have hk' : r ∈ Icc (t' k'.castSucc) (t' k'.succ) := by
            rw [ht1, ht2]; exact ⟨(lt_of_not_ge hrm).le, hk.2⟩
          rw [TauCeti.polygonalInterp_eq_secantAffineMap ht' v' k' hk',
            TauCeti.polygonalInterp_eq_secantAffineMap ht v nStar hk]
          have hsec1 : TauCeti.secantAffineMap t' v' k' r =
              TauCeti.secantAffineMap ![m, t nStar.succ]
                ![(1 / 2 : ℝ) • (v nStar.castSucc + v nStar.succ), v nStar.succ] 0 r := by
            simp only [TauCeti.secantAffineMap_apply, Fin.castSucc_zero, Fin.succ_zero_eq_one,
              Matrix.cons_val_zero, Matrix.cons_val_one, ht1, ht2, hv1, hv2]
          have hsec2 : TauCeti.secantAffineMap t v nStar r =
              AffineMap.lineMap (v nStar.castSucc) (v nStar.succ)
                ((r - t nStar.castSucc) / (t nStar.succ - t nStar.castSucc)) := by
            rw [TauCeti.secantAffineMap_apply, AffineMap.lineMap_apply_module', div_eq_inv_mul]
            module
          rw [hsec1, hsec2]
          exact secant_right_half hlt_step (v nStar.castSucc) (v nStar.succ)
      · let k' : Fin (N + 2) := k.succ
        have hgt1 : nStar.castSucc < k.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hgt
        have hgt2 : nStar.castSucc < k.succ := Fin.lt_trans hgt1 k.castSucc_lt_succ
        have ht1 : t' k'.castSucc = t k.castSucc := insertMidpointNodes_succ_of_lt t nStar hgt1
        have ht2 : t' k'.succ = t k.succ := insertMidpointNodes_succ_of_lt t nStar hgt2
        have hv1 : v' k'.castSucc = v k.castSucc := insertMidpointValues_succ_of_lt v nStar hgt1
        have hv2 : v' k'.succ = v k.succ := insertMidpointValues_succ_of_lt v nStar hgt2
        have hk' : r ∈ Icc (t' k'.castSucc) (t' k'.succ) := by rwa [ht1, ht2]
        rw [TauCeti.polygonalInterp_eq_secantAffineMap ht' v' k' hk',
          TauCeti.polygonalInterp_eq_secantAffineMap ht v k hk,
          TauCeti.secantAffineMap_apply, TauCeti.secantAffineMap_apply, ht1, ht2, hv1, hv2]

/-- Nested finite element space inclusion `U_h(t) ⊆ U_h(insertMidpointNodes t nStar)` under
Algorithm 1 refinement. -/
theorem paramFemSpace_le_insertMidpoint {N : ℕ} {t : Fin (N + 2) → ℝ} (ht : StrictMono t)
    (nStar : Fin (N + 1)) (E : Type*)
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] :
    ParamFemSpace t E ≤ ParamFemSpace (insertMidpointNodes t nStar) E := by
  intro f hf
  rw [mem_paramFemSpace_iff] at hf ⊢
  refine ⟨by simpa [tFirst_insertMidpointNodes, tLast_insertMidpointNodes] using hf.1, fun m ↦ ?_⟩
  set t' := insertMidpointNodes t nStar
  rcases lt_or_ge (m : ℕ) (nStar : ℕ) with hlt | hge
  · let k : Fin (N + 1) := ⟨m, by omega⟩
    have hle1 : k.castSucc ≤ nStar.castSucc := hlt.le
    have hle2 : k.succ ≤ nStar.castSucc := by simp [Fin.le_def, k]; omega
    have ht1 : t' m.castSucc = t k.castSucc := insertMidpointNodes_castSucc_of_le t nStar hle1
    have ht2 : t' m.succ = t k.succ := insertMidpointNodes_castSucc_of_le t nStar hle2
    obtain ⟨A, hA⟩ := hf.2 k
    exact ⟨A, fun r hr ↦ hA (by simpa [ht1, ht2] using hr)⟩
  · rcases eq_or_lt_of_le hge with heq | hgt
    · obtain ⟨A, hA⟩ := hf.2 nStar
      have ht1 : t' m.castSucc = t nStar.castSucc := by
        have hm : m.castSucc = nStar.castSucc.castSucc := Fin.ext (by simp [heq])
        rw [hm]
        exact insertMidpointNodes_castSucc_of_le t nStar Fin.le_rfl
      have ht2 : t' m.succ = (t nStar.castSucc + t nStar.succ) / 2 := by
        have hm : m.succ = nStar.castSucc.succ := Fin.ext (by simp [heq])
        rw [hm]
        exact insertMidpointNodes_mid t nStar
      have hm_lt : (t nStar.castSucc + t nStar.succ) / 2 < t nStar.succ := by
        linarith [ht nStar.castSucc_lt_succ]
      exact ⟨A, fun r hr ↦ hA ⟨by linarith [hr.1, ht1], by linarith [hr.2, ht2, hm_lt]⟩⟩
    · have hge1 : (nStar : ℕ) + 1 ≤ m := hgt
      rcases eq_or_lt_of_le hge1 with heq1 | hgt1
      · obtain ⟨A, hA⟩ := hf.2 nStar
        have ht1 : t' m.castSucc = (t nStar.castSucc + t nStar.succ) / 2 := by
          have hm : m.castSucc = nStar.castSucc.succ := Fin.ext (by simp [← heq1])
          rw [hm]
          exact insertMidpointNodes_mid t nStar
        have ht2 : t' m.succ = t nStar.succ := by
          have hm : m.succ = nStar.succ.succ := Fin.ext (by simp; omega)
          rw [hm]
          exact insertMidpointNodes_succ_of_lt t nStar nStar.castSucc_lt_succ
        have hm_gt : t nStar.castSucc < (t nStar.castSucc + t nStar.succ) / 2 := by
          linarith [ht nStar.castSucc_lt_succ]
        exact ⟨A, fun r hr ↦ hA ⟨by linarith [hr.1, ht1, hm_gt], by linarith [hr.2, ht2]⟩⟩
      · let k : Fin (N + 1) := ⟨(m : ℕ) - 1, by omega⟩
        have hgt_1 : nStar.castSucc < k.castSucc := by simp [Fin.lt_def, k]; omega
        have hgt_2 : nStar.castSucc < k.succ := by simp [Fin.lt_def, k]; omega
        have hm1 : m.castSucc = k.castSucc.succ := Fin.ext (by simp [k]; omega)
        have hm2 : m.succ = k.succ.succ := Fin.ext (by simp [k]; omega)
        have ht1 : t' m.castSucc = t k.castSucc :=
          hm1 ▸ insertMidpointNodes_succ_of_lt t nStar hgt_1
        have ht2 : t' m.succ = t k.succ :=
          hm2 ▸ insertMidpointNodes_succ_of_lt t nStar hgt_2
        obtain ⟨A, hA⟩ := hf.2 k
        exact ⟨A, fun r hr ↦ hA (by simpa [ht1, ht2] using hr)⟩

/-- Intervals strictly left of `nStar` preserve their exact step size under midpoint insertion
(`Algo_full`). -/
theorem stepSize_insertMidpointNodes_castSucc {N : ℕ} (t : Fin (N + 2) → ℝ)
    (nStar k : Fin (N + 1)) (hk : k < nStar) :
    stepSize (insertMidpointNodes t nStar) k.castSucc = stepSize t k := by
  have hle1 : k.castSucc ≤ nStar.castSucc := Fin.castSucc_le_castSucc_iff.mpr hk.le
  have hle2 : k.succ ≤ nStar.castSucc := Fin.succ_le_castSucc_iff.mpr hk
  have hs : (k.castSucc : Fin (N + 2)).succ = k.succ.castSucc := Fin.ext rfl
  simp only [stepSize_def]
  rw [hs, insertMidpointNodes_castSucc_of_le t nStar hle1,
    insertMidpointNodes_castSucc_of_le t nStar hle2]

/-- Left sub-interval created by splitting `I_{n*}` at its midpoint has step size `h_{n*} / 2`
(`Algo_full`, lines 7-8). -/
theorem stepSize_insertMidpointNodes_mid_left {N : ℕ} (t : Fin (N + 2) → ℝ)
    (nStar : Fin (N + 1)) :
    stepSize (insertMidpointNodes t nStar) nStar.castSucc = stepSize t nStar / 2 := by
  simp only [stepSize_def]
  rw [insertMidpointNodes_mid, insertMidpointNodes_castSucc_of_le t nStar Fin.le_rfl]
  ring

/-- Right sub-interval created by splitting `I_{n*}` at its midpoint has step size `h_{n*} / 2`
(`Algo_full`, lines 7-8). -/
theorem stepSize_insertMidpointNodes_mid_right {N : ℕ} (t : Fin (N + 2) → ℝ)
    (nStar : Fin (N + 1)) :
    stepSize (insertMidpointNodes t nStar) nStar.succ = stepSize t nStar / 2 := by
  have hmid : (nStar.succ : Fin (N + 2)).castSucc = nStar.castSucc.succ := Fin.ext rfl
  simp only [stepSize_def]
  rw [hmid, insertMidpointNodes_mid,
    insertMidpointNodes_succ_of_lt t nStar nStar.castSucc_lt_succ]
  ring

/-- Intervals strictly right of `nStar` preserve their exact step size under midpoint insertion
(`Algo_full`). -/
theorem stepSize_insertMidpointNodes_succ {N : ℕ} (t : Fin (N + 2) → ℝ)
    (nStar k : Fin (N + 1)) (hk : nStar < k) :
    stepSize (insertMidpointNodes t nStar) k.succ = stepSize t k := by
  have hgt1 : nStar.castSucc < k.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hk
  have hgt2 : nStar.castSucc < k.succ := Fin.lt_trans hgt1 k.castSucc_lt_succ
  have hc : (k.succ : Fin (N + 2)).castSucc = k.castSucc.succ := Fin.ext rfl
  simp only [stepSize_def]
  rw [hc, insertMidpointNodes_succ_of_lt t nStar hgt1,
    insertMidpointNodes_succ_of_lt t nStar hgt2]

/-- Substep times on intervals `k < nStar` are invariant under midpoint insertion. -/
theorem substepTime_insertMidpointNodes_castSucc {N : ℕ} (t : Fin (N + 2) → ℝ)
    (K : ℕ) (nStar k : Fin (N + 1)) (hk : k < nStar) (r : ℕ) :
    substepTime (insertMidpointNodes t nStar) K k.castSucc r = substepTime t K k r := by
  have hle1 : k.castSucc ≤ nStar.castSucc := Fin.castSucc_le_castSucc_iff.mpr hk.le
  simp only [substepTime_def]
  rw [insertMidpointNodes_castSucc_of_le t nStar hle1,
    stepSize_insertMidpointNodes_castSucc t nStar k hk]

/-- Substep times on the left half of `I_{n*}` with `K` substeps match the first `K` of `2 * K`
substeps on `I_{n*}`. -/
theorem substepTime_insertMidpointNodes_mid_left {N : ℕ} (t : Fin (N + 2) → ℝ)
    (K : ℕ) (nStar : Fin (N + 1)) (r : ℕ) :
    substepTime (insertMidpointNodes t nStar) K nStar.castSucc r =
      substepTime t (2 * K) nStar r := by
  simp only [substepTime_def]
  rw [insertMidpointNodes_castSucc_of_le t nStar Fin.le_rfl,
    stepSize_insertMidpointNodes_mid_left t nStar]
  push_cast
  ring

/-- Substep times on the right half of `I_{n*}` with `K > 0` substeps match the trailing `K` of
`2 * K` substeps on `I_{n*}`. -/
theorem substepTime_insertMidpointNodes_mid_right {N : ℕ} (t : Fin (N + 2) → ℝ)
    {K : ℕ} (hK : 0 < K) (nStar : Fin (N + 1)) (r : ℕ) :
    substepTime (insertMidpointNodes t nStar) K nStar.succ r =
      substepTime t (2 * K) nStar (K + r) := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hmid : (nStar.succ : Fin (N + 2)).castSucc = nStar.castSucc.succ := Fin.ext rfl
  simp only [substepTime_def]
  rw [hmid, insertMidpointNodes_mid, stepSize_insertMidpointNodes_mid_right t nStar, stepSize_def]
  push_cast
  field_simp [hK0]
  ring

/-- Substep times on intervals `k > nStar` are invariant under midpoint insertion. -/
theorem substepTime_insertMidpointNodes_succ {N : ℕ} (t : Fin (N + 2) → ℝ)
    (K : ℕ) (nStar k : Fin (N + 1)) (hk : nStar < k) (r : ℕ) :
    substepTime (insertMidpointNodes t nStar) K k.succ r = substepTime t K k r := by
  have hgt1 : nStar.castSucc < k.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hk
  have hc : (k.succ : Fin (N + 2)).castSucc = k.castSucc.succ := Fin.ext rfl
  simp only [substepTime_def]
  rw [hc, insertMidpointNodes_succ_of_lt t nStar hgt1,
    stepSize_insertMidpointNodes_succ t nStar k hk]

/-- Two-level forward substep trajectories on intervals strictly left of `nStar` are preserved
identically after Algorithm 1 refinement. -/
theorem twoLevelIntervalSubstates_insertMidpoint_lt {N n₁ : ℕ}
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    {t : Fin (N + 2) → ℝ} (ht : StrictMono t) (K : ℕ)
    (W : Fin (N + 2) → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : Fin (N + 2) → EuclideanSpace ℝ (Fin n₁))
    (nStar k : Fin (N + 1)) (hk : k < nStar) (x₀ : EuclideanSpace ℝ (Fin n₁)) :
    twoLevelIntervalSubstates σVec (insertMidpointNodes t nStar) K
        (insertMidpointValues W nStar) (insertMidpointValues b nStar) k.castSucc x₀ =
      twoLevelIntervalSubstates σVec t K W b k x₀ := by
  funext r
  induction r using Fin.induction with
  | zero => simp
  | succ r ih =>
    rw [twoLevelIntervalSubstates_succ, twoLevelIntervalSubstates_succ,
      stepSize_insertMidpointNodes_castSucc t nStar k hk,
      substepTime_insertMidpointNodes_castSucc t K nStar k hk,
      polygonalInterp_insertMidpoint ht W nStar,
      polygonalInterp_insertMidpoint ht b nStar, ih]

/-- Two-level forward substep trajectories on intervals strictly right of `nStar` are preserved
identically after Algorithm 1 refinement. -/
theorem twoLevelIntervalSubstates_insertMidpoint_gt {N n₁ : ℕ}
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    {t : Fin (N + 2) → ℝ} (ht : StrictMono t) (K : ℕ)
    (W : Fin (N + 2) → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : Fin (N + 2) → EuclideanSpace ℝ (Fin n₁))
    (nStar k : Fin (N + 1)) (hk : nStar < k) (x₀ : EuclideanSpace ℝ (Fin n₁)) :
    twoLevelIntervalSubstates σVec (insertMidpointNodes t nStar) K
        (insertMidpointValues W nStar) (insertMidpointValues b nStar) k.succ x₀ =
      twoLevelIntervalSubstates σVec t K W b k x₀ := by
  funext r
  induction r using Fin.induction with
  | zero => simp
  | succ r ih =>
    rw [twoLevelIntervalSubstates_succ, twoLevelIntervalSubstates_succ,
      stepSize_insertMidpointNodes_succ t nStar k hk,
      substepTime_insertMidpointNodes_succ t K nStar k hk,
      polygonalInterp_insertMidpoint ht W nStar,
      polygonalInterp_insertMidpoint ht b nStar, ih]

private theorem twoLevelIntervalSubstates_insertMidpoint_mid_left {N n₁ : ℕ}
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    {t : Fin (N + 2) → ℝ} (ht : StrictMono t) (K : ℕ)
    (W : Fin (N + 2) → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : Fin (N + 2) → EuclideanSpace ℝ (Fin n₁))
    (nStar : Fin (N + 1)) (x₀ : EuclideanSpace ℝ (Fin n₁)) (r : Fin (K + 1)) :
    twoLevelIntervalSubstates σVec (insertMidpointNodes t nStar) K
        (insertMidpointValues W nStar) (insertMidpointValues b nStar) nStar.castSucc x₀ r =
      twoLevelIntervalSubstates σVec t (2 * K) W b nStar x₀ ⟨r, by omega⟩ := by
  induction r using Fin.induction with
  | zero => rfl
  | succ r ih =>
    let r' : Fin (2 * K) := ⟨r, by omega⟩
    have hr_succ : (⟨r.succ, by omega⟩ : Fin (2 * K + 1)) = r'.succ := Fin.ext rfl
    have hΔ : stepSize (insertMidpointNodes t nStar) nStar.castSucc / (K : ℝ) =
        stepSize t nStar / ((2 * K : ℕ) : ℝ) := by
      rw [stepSize_insertMidpointNodes_mid_left]
      push_cast
      ring
    rw [hr_succ, twoLevelIntervalSubstates_succ, twoLevelIntervalSubstates_succ, hΔ,
      substepTime_insertMidpointNodes_mid_left, polygonalInterp_insertMidpoint ht W nStar,
      polygonalInterp_insertMidpoint ht b nStar, ih]
    rfl

private theorem twoLevelIntervalSubstates_insertMidpoint_mid_right {N n₁ : ℕ}
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    {t : Fin (N + 2) → ℝ} (ht : StrictMono t) {K : ℕ} (hK : 0 < K)
    (W : Fin (N + 2) → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : Fin (N + 2) → EuclideanSpace ℝ (Fin n₁))
    (nStar : Fin (N + 1)) (x₀ : EuclideanSpace ℝ (Fin n₁)) (r : Fin (K + 1)) :
    twoLevelIntervalSubstates σVec (insertMidpointNodes t nStar) K
        (insertMidpointValues W nStar) (insertMidpointValues b nStar) nStar.succ
        (twoLevelIntervalSubstates σVec (insertMidpointNodes t nStar) K
          (insertMidpointValues W nStar) (insertMidpointValues b nStar) nStar.castSucc x₀
          (Fin.last K)) r =
      twoLevelIntervalSubstates σVec t (2 * K) W b nStar x₀ ⟨K + r, by omega⟩ := by
  induction r using Fin.induction with
  | zero =>
    rw [twoLevelIntervalSubstates_zero, twoLevelIntervalSubstates_insertMidpoint_mid_left σVec ht]
    refine congrArg (twoLevelIntervalSubstates σVec t (2 * K) W b nStar x₀) (Fin.ext ?_)
    simp [Fin.val_last]
  | succ r ih =>
    let r' : Fin (2 * K) := ⟨K + r, by omega⟩
    have hr_succ : (⟨K + r.succ, by omega⟩ : Fin (2 * K + 1)) = r'.succ :=
      Fin.ext (by simp [r']; omega)
    have hΔ : stepSize (insertMidpointNodes t nStar) nStar.succ / (K : ℝ) =
        stepSize t nStar / ((2 * K : ℕ) : ℝ) := by
      rw [stepSize_insertMidpointNodes_mid_right]
      push_cast
      ring
    rw [hr_succ, twoLevelIntervalSubstates_succ, twoLevelIntervalSubstates_succ, hΔ,
      substepTime_insertMidpointNodes_mid_right t hK nStar r,
      polygonalInterp_insertMidpoint ht W nStar, polygonalInterp_insertMidpoint ht b nStar, ih]
    rfl

/-- Across the refined interval `I_{n*}`, running `K` substeps on the left half `[t_{n*}, m]`
followed by `K` substeps on the right half `[m, t_{n*+1}]` equals running `2 * K` substeps on
the unsplit interval `I_{n*}` (`Algo_full`, `fig:discretization`). -/
theorem twoLevelIntervalSubstates_insertMidpoint_mid {N n₁ : ℕ}
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    {t : Fin (N + 2) → ℝ} (ht : StrictMono t) {K : ℕ} (hK : 0 < K)
    (W : Fin (N + 2) → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : Fin (N + 2) → EuclideanSpace ℝ (Fin n₁))
    (nStar : Fin (N + 1)) (x₀ : EuclideanSpace ℝ (Fin n₁)) :
    twoLevelIntervalSubstates σVec (insertMidpointNodes t nStar) K
        (insertMidpointValues W nStar) (insertMidpointValues b nStar) nStar.succ
        (twoLevelIntervalSubstates σVec (insertMidpointNodes t nStar) K
          (insertMidpointValues W nStar) (insertMidpointValues b nStar) nStar.castSucc x₀
          (Fin.last K)) (Fin.last K) =
      twoLevelIntervalSubstates σVec t (2 * K) W b nStar x₀ (Fin.last (2 * K)) := by
  convert twoLevelIntervalSubstates_insertMidpoint_mid_right σVec ht hK W b nStar x₀
    (Fin.last K) using 2
  ext
  simp [two_mul]

/-- Coarse-node hidden states up to `t_{n*}` remain identical after Algorithm 1 refinement at
`n* = maxErrorInterval E`. -/
theorem twoLevelForwardHidden_insertMidpoint_le {N n₀ n₁ : ℕ}
    (σ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    {t : Fin (N + 2) → ℝ} (ht : StrictMono t) (K : ℕ)
    (W₀ : Matrix (Fin n₁) (Fin n₀) ℝ) (b₀ : EuclideanSpace ℝ (Fin n₁))
    (W : Fin (N + 2) → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : Fin (N + 2) → EuclideanSpace ℝ (Fin n₁))
    (nStar : Fin (N + 1)) (xIn : EuclideanSpace ℝ (Fin n₀))
    (k : Fin (N + 2)) (hk : (k : ℕ) ≤ (nStar : ℕ)) :
    twoLevelForwardHidden σ₁ σVec (insertMidpointNodes t nStar) K W₀ b₀
        (insertMidpointValues W nStar) (insertMidpointValues b nStar) xIn k.castSucc =
      twoLevelForwardHidden σ₁ σVec t K W₀ b₀ W b xIn k := by
  induction k using Fin.induction with
  | zero => simp [twoLevelInputState]
  | succ k ih =>
    have hk_lt : k < nStar := hk
    have hk_le : (k.castSucc : ℕ) ≤ (nStar : ℕ) := Nat.le_of_lt hk_lt
    have hs : (k.succ : Fin (N + 2)).castSucc = k.castSucc.succ := Fin.ext rfl
    rw [hs, twoLevelForwardHidden_succ, twoLevelForwardHidden_succ,
      twoLevelIntervalSubstates_insertMidpoint_lt σVec ht K W b nStar k hk_lt, ih hk_le]

/-- Two-level backward adjoint trajectories on intervals strictly left of `nStar` are preserved
identically after Algorithm 1 refinement (`discretize_state`, `Algo_full`). -/
theorem twoLevelIntervalAdjoints_insertMidpoint_lt {N n₁ : ℕ}
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    {t : Fin (N + 2) → ℝ} (ht : StrictMono t) (K : ℕ)
    (W : Fin (N + 2) → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : Fin (N + 2) → EuclideanSpace ℝ (Fin n₁))
    (nStar k : Fin (N + 1)) (hk : k < nStar)
    (xSub : Fin (K + 1) → EuclideanSpace ℝ (Fin n₁))
    (zEnd : EuclideanSpace ℝ (Fin n₁)) :
    twoLevelIntervalAdjoints σVec (insertMidpointNodes t nStar) K
        (insertMidpointValues W nStar) (insertMidpointValues b nStar) k.castSucc xSub zEnd =
      twoLevelIntervalAdjoints σVec t K W b k xSub zEnd := by
  funext m
  induction m using Fin.induction with
  | zero => simp
  | succ m ih =>
    rw [twoLevelIntervalAdjoints_succ, twoLevelIntervalAdjoints_succ]
    dsimp only
    rw [stepSize_insertMidpointNodes_castSucc t nStar k hk,
      substepTime_insertMidpointNodes_castSucc t K nStar k hk,
      polygonalInterp_insertMidpoint ht W nStar,
      polygonalInterp_insertMidpoint ht b nStar, ih]

/-- Two-level backward adjoint trajectories on intervals strictly right of `nStar` are preserved
identically after Algorithm 1 refinement (`discretize_state`, `Algo_full`). -/
theorem twoLevelIntervalAdjoints_insertMidpoint_gt {N n₁ : ℕ}
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    {t : Fin (N + 2) → ℝ} (ht : StrictMono t) (K : ℕ)
    (W : Fin (N + 2) → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : Fin (N + 2) → EuclideanSpace ℝ (Fin n₁))
    (nStar k : Fin (N + 1)) (hk : nStar < k)
    (xSub : Fin (K + 1) → EuclideanSpace ℝ (Fin n₁))
    (zEnd : EuclideanSpace ℝ (Fin n₁)) :
    twoLevelIntervalAdjoints σVec (insertMidpointNodes t nStar) K
        (insertMidpointValues W nStar) (insertMidpointValues b nStar) k.succ xSub zEnd =
      twoLevelIntervalAdjoints σVec t K W b k xSub zEnd := by
  funext m
  induction m using Fin.induction with
  | zero => simp
  | succ m ih =>
    rw [twoLevelIntervalAdjoints_succ, twoLevelIntervalAdjoints_succ]
    dsimp only
    rw [stepSize_insertMidpointNodes_succ t nStar k hk,
      substepTime_insertMidpointNodes_succ t K nStar k hk,
      polygonalInterp_insertMidpoint ht W nStar,
      polygonalInterp_insertMidpoint ht b nStar, ih]

private abbrev midLeftSubstates {N n₁ : ℕ}
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (t : Fin (N + 2) → ℝ) (K : ℕ)
    (W : Fin (N + 2) → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : Fin (N + 2) → EuclideanSpace ℝ (Fin n₁))
    (nStar : Fin (N + 1)) (x₀ : EuclideanSpace ℝ (Fin n₁)) :
    Fin (K + 1) → EuclideanSpace ℝ (Fin n₁) :=
  twoLevelIntervalSubstates σVec (insertMidpointNodes t nStar) K
    (insertMidpointValues W nStar) (insertMidpointValues b nStar) nStar.castSucc x₀

private abbrev midRightSubstates {N n₁ : ℕ}
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (t : Fin (N + 2) → ℝ) (K : ℕ)
    (W : Fin (N + 2) → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : Fin (N + 2) → EuclideanSpace ℝ (Fin n₁))
    (nStar : Fin (N + 1)) (x₀ : EuclideanSpace ℝ (Fin n₁)) :
    Fin (K + 1) → EuclideanSpace ℝ (Fin n₁) :=
  twoLevelIntervalSubstates σVec (insertMidpointNodes t nStar) K
    (insertMidpointValues W nStar) (insertMidpointValues b nStar) nStar.succ
    (midLeftSubstates σVec t K W b nStar x₀ (Fin.last K))

private theorem twoLevelIntervalAdjoints_insertMidpoint_mid_right {N n₁ : ℕ}
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    {t : Fin (N + 2) → ℝ} (ht : StrictMono t) {K : ℕ} (hK : 0 < K)
    (W : Fin (N + 2) → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : Fin (N + 2) → EuclideanSpace ℝ (Fin n₁))
    (nStar : Fin (N + 1)) (x₀ zEnd : EuclideanSpace ℝ (Fin n₁)) (m : Fin (K + 1)) :
    twoLevelIntervalAdjoints σVec (insertMidpointNodes t nStar) K
        (insertMidpointValues W nStar) (insertMidpointValues b nStar) nStar.succ
        (midRightSubstates σVec t K W b nStar x₀) zEnd m =
      twoLevelIntervalAdjoints σVec t (2 * K) W b nStar
        (twoLevelIntervalSubstates σVec t (2 * K) W b nStar x₀) zEnd ⟨m, by omega⟩ := by
  induction m using Fin.induction with
  | zero => rfl
  | succ m ih =>
    let m' : Fin (2 * K) := ⟨m, by omega⟩
    have hm_succ : (⟨m.succ, by omega⟩ : Fin (2 * K + 1)) = m'.succ := Fin.ext rfl
    have hΔ : stepSize (insertMidpointNodes t nStar) nStar.succ / (K : ℝ) =
        stepSize t nStar / ((2 * K : ℕ) : ℝ) := by
      rw [stepSize_insertMidpointNodes_mid_right]; push_cast; ring
    have hr_idx : (⟨K + (K - (m : ℕ)), by omega⟩ : Fin (2 * K + 1)) =
        ⟨2 * K - (m' : ℕ), by omega⟩ := Fin.ext (by simp only [m']; omega)
    have hx_eq : midRightSubstates σVec t K W b nStar x₀ ⟨K - (m : ℕ), by omega⟩ =
        twoLevelIntervalSubstates σVec t (2 * K) W b nStar x₀ ⟨2 * K - (m' : ℕ), by omega⟩ := by
      rw [← hr_idx]
      exact twoLevelIntervalSubstates_insertMidpoint_mid_right σVec ht hK W b nStar x₀ _
    have ht_eq : substepTime (insertMidpointNodes t nStar) K nStar.succ (K - (m : ℕ)) =
        substepTime t (2 * K) nStar (2 * K - (m' : ℕ)) := by
      rw [substepTime_insertMidpointNodes_mid_right t hK nStar (K - (m : ℕ))]
      congr 1; simp only [m']; omega
    rw [hm_succ, twoLevelIntervalAdjoints_succ, twoLevelIntervalAdjoints_succ]
    dsimp only
    rw [hΔ, ht_eq, hx_eq, ih, polygonalInterp_insertMidpoint ht W nStar,
      polygonalInterp_insertMidpoint ht b nStar]
    rfl

private theorem twoLevelIntervalAdjoints_insertMidpoint_mid_left {N n₁ : ℕ}
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    {t : Fin (N + 2) → ℝ} (ht : StrictMono t) {K : ℕ} (hK : 0 < K)
    (W : Fin (N + 2) → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : Fin (N + 2) → EuclideanSpace ℝ (Fin n₁))
    (nStar : Fin (N + 1)) (x₀ zEnd : EuclideanSpace ℝ (Fin n₁)) (m : Fin (K + 1)) :
    let zMid := twoLevelIntervalAdjoints σVec (insertMidpointNodes t nStar) K
      (insertMidpointValues W nStar) (insertMidpointValues b nStar) nStar.succ
      (midRightSubstates σVec t K W b nStar x₀) zEnd (Fin.last K)
    twoLevelIntervalAdjoints σVec (insertMidpointNodes t nStar) K
        (insertMidpointValues W nStar) (insertMidpointValues b nStar) nStar.castSucc
        (midLeftSubstates σVec t K W b nStar x₀) zMid m =
      twoLevelIntervalAdjoints σVec t (2 * K) W b nStar
        (twoLevelIntervalSubstates σVec t (2 * K) W b nStar x₀) zEnd ⟨K + m, by omega⟩ := by
  intro zMid
  induction m using Fin.induction with
  | zero =>
    rw [twoLevelIntervalAdjoints_zero]
    exact twoLevelIntervalAdjoints_insertMidpoint_mid_right σVec ht hK W b nStar x₀ zEnd _
  | succ m ih =>
    let m' : Fin (2 * K) := ⟨K + m, by omega⟩
    have hm_succ : (⟨K + m.succ, by omega⟩ : Fin (2 * K + 1)) = m'.succ :=
      Fin.ext (by simp only [Fin.val_succ, m']; omega)
    have hΔ : stepSize (insertMidpointNodes t nStar) nStar.castSucc / (K : ℝ) =
        stepSize t nStar / ((2 * K : ℕ) : ℝ) := by
      rw [stepSize_insertMidpointNodes_mid_left]; push_cast; ring
    have hr_idx : (⟨K - (m : ℕ), by omega⟩ : Fin (2 * K + 1)) =
        ⟨2 * K - (m' : ℕ), by omega⟩ := Fin.ext (by simp only [m']; omega)
    have hx_eq : midLeftSubstates σVec t K W b nStar x₀ ⟨K - (m : ℕ), by omega⟩ =
        twoLevelIntervalSubstates σVec t (2 * K) W b nStar x₀ ⟨2 * K - (m' : ℕ), by omega⟩ := by
      rw [← hr_idx]
      exact twoLevelIntervalSubstates_insertMidpoint_mid_left σVec ht K W b nStar x₀ _
    have ht_eq : substepTime (insertMidpointNodes t nStar) K nStar.castSucc (K - (m : ℕ)) =
        substepTime t (2 * K) nStar (2 * K - (m' : ℕ)) := by
      rw [substepTime_insertMidpointNodes_mid_left t K nStar (K - (m : ℕ))]
      congr 1; simp only [m']; omega
    rw [hm_succ, twoLevelIntervalAdjoints_succ, twoLevelIntervalAdjoints_succ]
    dsimp only
    rw [hΔ, ht_eq, hx_eq, ih, polygonalInterp_insertMidpoint ht W nStar,
      polygonalInterp_insertMidpoint ht b nStar]
    rfl

/-- Across the refined interval `I_{n*}`, running `K` backward adjoint steps on the right half
`[m, t_{n*+1}]` followed by `K` backward adjoint steps on the left half `[t_{n*}, m]` equals
running `2 * K` backward adjoint steps on the unsplit interval `I_{n*}` (`discretize_state`,
`Algo_full`). -/
theorem twoLevelIntervalAdjoints_insertMidpoint_mid {N n₁ : ℕ}
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    {t : Fin (N + 2) → ℝ} (ht : StrictMono t) {K : ℕ} (hK : 0 < K)
    (W : Fin (N + 2) → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b : Fin (N + 2) → EuclideanSpace ℝ (Fin n₁))
    (nStar : Fin (N + 1)) (x₀ zEnd : EuclideanSpace ℝ (Fin n₁)) :
    let t' := insertMidpointNodes t nStar
    let W' := insertMidpointValues W nStar
    let b' := insertMidpointValues b nStar
    let xLeft := twoLevelIntervalSubstates σVec t' K W' b' nStar.castSucc x₀
    let xRight := twoLevelIntervalSubstates σVec t' K W' b' nStar.succ (xLeft (Fin.last K))
    let xFull := twoLevelIntervalSubstates σVec t (2 * K) W b nStar x₀
    twoLevelIntervalAdjoints σVec t' K W' b' nStar.castSucc xLeft
        (twoLevelIntervalAdjoints σVec t' K W' b' nStar.succ xRight zEnd (Fin.last K))
        (Fin.last K) =
      twoLevelIntervalAdjoints σVec t (2 * K) W b nStar xFull zEnd (Fin.last (2 * K)) := by
  intro t' W' b' xLeft xRight xFull
  convert twoLevelIntervalAdjoints_insertMidpoint_mid_left σVec ht hK W b nStar x₀ zEnd
    (Fin.last K) using 2
  ext
  simp [two_mul]

/-- Single adaptive refinement step of Algorithm 1 (`Algo_full`, lines 6-8): selects
`n* = maxErrorInterval E`, inserts the midpoint node `(t_{n*} + t_{n*+1}) / 2` with averaged
nodal weights and biases, and preserves the frozen input/output layer parameters. -/
def algoRefineStep {N n₀ n₁ nOut : ℕ} (arch : AlgoArchitecture N n₀ n₁ nOut)
    (E : Fin (N + 1) → ℝ) : AlgoArchitecture (N + 1) n₀ n₁ nOut where
  t := insertMidpointNodes arch.t (maxErrorInterval E)
  ht := strictMono_insertMidpointNodes arch.ht (maxErrorInterval E)
  W₀ := arch.W₀
  b₀ := arch.b₀
  W := insertMidpointValues arch.W (maxErrorInterval E)
  b := insertMidpointValues arch.b (maxErrorInterval E)
  WT := arch.WT
  bT := arch.bT

/-- Algorithm 1 refinement preserves the piecewise-linear weight and bias functions
`TauCeti.polygonalInterp` identically for all `r : ℝ` (`Algo_full`, line 7). -/
theorem algoRefineStep_preserves_polygonalInterp {N n₀ n₁ nOut : ℕ}
    (arch : AlgoArchitecture N n₀ n₁ nOut) (E : Fin (N + 1) → ℝ) (r : ℝ) :
    TauCeti.polygonalInterp (algoRefineStep arch E).t (algoRefineStep arch E).W r =
        TauCeti.polygonalInterp arch.t arch.W r ∧
      TauCeti.polygonalInterp (algoRefineStep arch E).t (algoRefineStep arch E).b r =
        TauCeti.polygonalInterp arch.t arch.b r :=
  ⟨polygonalInterp_insertMidpoint arch.ht arch.W (maxErrorInterval E) r,
   polygonalInterp_insertMidpoint arch.ht arch.b (maxErrorInterval E) r⟩

/-- Algorithm 1 refinement preserves all coarse-node hidden states up to `n* = maxErrorInterval E`
(`Algo_full`, lines 6-8). -/
theorem algoRefineStep_preserves_hidden_le {N n₀ n₁ nOut : ℕ}
    (σ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (arch : AlgoArchitecture N n₀ n₁ nOut) (E : Fin (N + 1) → ℝ) (K : ℕ)
    (xIn : EuclideanSpace ℝ (Fin n₀)) (k : Fin (N + 2))
    (hk : (k : ℕ) ≤ (maxErrorInterval E : ℕ)) :
    twoLevelForwardHidden σ₁ σVec (algoRefineStep arch E).t K
        (algoRefineStep arch E).W₀ (algoRefineStep arch E).b₀
        (algoRefineStep arch E).W (algoRefineStep arch E).b xIn k.castSucc =
      twoLevelForwardHidden σ₁ σVec arch.t K arch.W₀ arch.b₀ arch.W arch.b xIn k :=
  twoLevelForwardHidden_insertMidpoint_le σ₁ σVec arch.ht K arch.W₀ arch.b₀ arch.W arch.b
    (maxErrorInterval E) xIn k hk

/-- Continuation guard `i ≤ N_n ∧ (ε_v)^i ≤ (ε_v)^{i-1}` of the `while` loop in Algorithm 1
(`Algo_full`, line 4). -/
def algoWhileGuard (N_n : ℕ) (ε_v : ℕ → ℝ) (i : ℕ) : Prop :=
  i ≤ N_n ∧ ε_v i ≤ ε_v (i - 1)

lemma algoWhileGuard_def (N_n : ℕ) (ε_v : ℕ → ℝ) (i : ℕ) :
    algoWhileGuard N_n ε_v i ↔ i ≤ N_n ∧ ε_v i ≤ ε_v (i - 1) := by rfl

/-- Finite termination of Algorithm 1's `while` loop (`Algo_full`, lines 4-11): starting from
`i = 1`, there exists a first iteration `k ∈ [1, N_n + 1]` at which `algoWhileGuard N_n ε_v k`
fails while holding for all earlier iterations `1 ≤ j < k`. -/
theorem algo_while_loop_terminates (N_n : ℕ) (ε_v : ℕ → ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ N_n + 1 ∧
      (∀ j, 1 ≤ j → j < k → algoWhileGuard N_n ε_v j) ∧
      ¬ algoWhileGuard N_n ε_v k := by
  classical
  let P : ℕ → Prop := fun k ↦ 1 ≤ k ∧ ¬ algoWhileGuard N_n ε_v k
  have hEx : ∃ k, P k := ⟨N_n + 1, by omega, fun h ↦ by have := h.1; omega⟩
  refine ⟨Nat.find hEx, (Nat.find_spec hEx).1,
    Nat.find_min' hEx ⟨by omega, fun h ↦ by have := h.1; omega⟩, fun j hj1 hjk ↦ ?_,
    (Nat.find_spec hEx).2⟩
  by_contra hnot
  exact Nat.find_min hEx hjk ⟨hj1, hnot⟩

end AlgorithmOne

end Papers.arxiv_2607_07637

end

end
