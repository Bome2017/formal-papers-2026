module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oswin So, Eric Yu, Chuchu Fan, "LEAP-CBF: A
   Safety Filter for Uncertain Systems with Least-Effort Adversarial Potentials",
   arXiv:2609.28364 (v1), https://arxiv.org/abs/2609.28364. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2609_28364.DisturbedSafety

/-!
# Disturbance-Budget CBF-QP Filter (Theorem 4) and Quadratic-Effort QP Reduction

Formalizes the second part of Section IV of *LEAP-CBF: A Safety Filter for Uncertain Systems with
Least-Effort Adversarial Potentials* (`arXiv:2609.28364v1`, lines 401–437, Eqs. 14–15):

1. **Budget-augmented barrier and QP constraint (Eq. 14, `\label{eq:budget_qp}`)**:
   `budgetBarrier` ($H(x, A) \coloneqq J^{\pi_{\mathrm{fb}}}(x) - D + A$),
   `budgetDirectionalInf` ($\inf_{d \in \mathcal{D}} \{\nabla J(x)^\top f(x, u, d) + \ell(d)\}$),
   `budgetQPFeasibleSet`, and `IsBudgetQPMinimizer`.
2. **Theorem 4 (`\label{thm:budget_qp}`)**:
   - **Part 1 (Feasibility)**: both for general HJB-satisfying potentials
     (`fallback_mem_budgetQPFeasibleSet`, `budgetQPFeasibleSet_nonempty`) and directly specialized
     to the exact LEAP value `leapValue` via trajectory-concatenation HJB
     (`leapValue_fallback_mem_budgetQPFeasibleSet`, `leapValue_budgetQPFeasibleSet_nonempty`).
   - **Part 2 (Barrier invariance and disturbance-budget safety, Eq. 15)**: proved for
     interval-integrable right-continuous effort profiles (and continuous effort profiles as a
     corollary), both for general potentials (`budgetQP_preserves_barrier_and_safety`) and directly
     specialized to `leapValue`
     (`leapValue_budgetQP_preserves_barrier_and_safety_of_rightContinuous`,
     `leapValue_budgetQP_preserves_barrier_and_safety`,
     `leapValue_budgetQP_disturbanceBudgetSafe_of_rightContinuous`,
     `leapValue_budgetQP_disturbanceBudgetSafe`,
     `leapValue_budgetQP_disturbanceBudgetSafe_of_strict_interior`), restricting QP optimality
     strictly to Theorem 4's feasibility domain $\{H \geq 0, A < D\}$.
3. **Post-Theorem-4 Control-Affine Quadratic-Effort QP Reduction (line 432)**:
   For control-affine dynamics with additive disturbances
   $f(x, u, d) = f_0(x) + g(x) u + E(x) d$ and quadratic effort
   $\ell(d) = \frac{1}{2} d^\top R d$ with symmetric positive-definite $R \succ 0$ on
   $\mathcal{D} = W$ (real Hilbert space, and Euclidean matrix corollary
   $R \in \mathbb{R}^{n_d \times n_d}$, $R \succ 0$), proves exact completion of squares
   (`controlAffine_quadraticEffort_completeSquare`), exact minimization at
   $d^\ast = -R^{-1} E(x)^\top \nabla J(x)$ (`controlAffine_quadraticEffort_min_attained`), exact
   closed-form evaluation of `budgetDirectionalInf`
   (`budgetDirectionalInf_controlAffine_quadraticEffort`), exact linear-in-$u$ characterization of
   `budgetQPFeasibleSet` (`mem_budgetQPFeasibleSet_controlAffine_quadraticEffort_iff`), and the
   finite-dimensional Euclidean positive-definite matrix corollary
   (`budgetDirectionalInf_controlAffine_matrixPosDef`,
   `mem_budgetQPFeasibleSet_controlAffine_matrixPosDef_iff`).

## Main declarations

* `Papers.«arxiv-2609.28364».budgetBarrier`, `Papers.«arxiv-2609.28364».budgetDirectionalInf`,
  `Papers.«arxiv-2609.28364».budgetQPFeasibleSet`, `Papers.«arxiv-2609.28364».IsBudgetQPMinimizer`
* `Papers.«arxiv-2609.28364».fallback_mem_budgetQPFeasibleSet`,
  `Papers.«arxiv-2609.28364».budgetQPFeasibleSet_nonempty`,
  `Papers.«arxiv-2609.28364».leapValue_fallback_mem_budgetQPFeasibleSet`,
  `Papers.«arxiv-2609.28364».leapValue_budgetQPFeasibleSet_nonempty`
* `Papers.«arxiv-2609.28364».budgetQP_preserves_barrier_and_safety`,
  `Papers.«arxiv-2609.28364».leapValue_budgetQP_preserves_barrier_and_safety_of_rightContinuous`,
  `Papers.«arxiv-2609.28364».leapValue_budgetQP_preserves_barrier_and_safety`,
  `Papers.«arxiv-2609.28364».leapValue_budgetQP_disturbanceBudgetSafe_of_rightContinuous`,
  `Papers.«arxiv-2609.28364».leapValue_budgetQP_disturbanceBudgetSafe`,
  `Papers.«arxiv-2609.28364».leapValue_budgetQP_disturbanceBudgetSafe_of_strict_interior`
* `Papers.«arxiv-2609.28364».controlAffine_quadraticEffort_completeSquare`,
  `Papers.«arxiv-2609.28364».budgetDirectionalInf_controlAffine_quadraticEffort`,
  `Papers.«arxiv-2609.28364».mem_budgetQPFeasibleSet_controlAffine_quadraticEffort_iff`,
  `Papers.«arxiv-2609.28364».budgetDirectionalInf_controlAffine_matrixPosDef`,
  `Papers.«arxiv-2609.28364».mem_budgetQPFeasibleSet_controlAffine_matrixPosDef_iff`
-/

public section

namespace Papers.arxiv_2609_28364

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

/-! ## 1. Budget-Augmented Barrier and Disturbance-Budget CBF-QP Constraint (Eq. 14) -/

section BudgetQPDefs

variable {E U_type D_type : Type*}

/-- **Budget-augmented barrier function** $H(x, A) \coloneqq J^{\pi_{\mathrm{fb}}}(x) - D + A$
(Section IV, Theorem 4, line 406). -/
def budgetBarrier (J : E → ℝ) (D : ℝ) (x : E) (A : ℝ) : ℝ :=
  J x - D + A

theorem budgetBarrier_def (J : E → ℝ) (D : ℝ) (x : E) (A : ℝ) :
    budgetBarrier J D x A = J x - D + A := by rfl

@[simp, grind =]
theorem budgetBarrier_apply (J : E → ℝ) (D : ℝ) (x : E) (A : ℝ) :
    budgetBarrier J D x A = J x - D + A := by rfl

theorem budgetBarrier_zero_budget (J : E → ℝ) (D : ℝ) (x : E) :
    budgetBarrier J D x 0 = shiftedLEAP J D x := by
  simp [budgetBarrier_apply, shiftedLEAP_apply]

/-- When $H(x, A) \geq 0$ and $A < D$, we have $J^{\pi_{\mathrm{fb}}}(x) \geq D - A > 0$
(Section IV, Theorem 4 proof, lines 422 & 430). -/
theorem pos_of_budgetBarrier_nonneg_of_lt {J : E → ℝ} {D A : ℝ} {x : E}
    (hH : 0 ≤ budgetBarrier J D x A) (hA : A < D) :
    0 < D - A ∧ D - A ≤ J x ∧ 0 < J x := by
  rw [budgetBarrier_apply] at hH
  refine ⟨by linarith, by linarith, by linarith⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Extended-real infimum $\inf_{d \in \mathcal{D}} \{\nabla J(x)^\top f(x, u, d) + \ell(d)\}$
appearing in the disturbance-budget CBF-QP constraint (Eq. 14). -/
noncomputable def budgetDirectionalInf (f : E → U_type → D_type → E) (D_set : Set D_type)
    (ℓ : D_type → ℝ) (J : E → ℝ) (x : E) (u : U_type) : EReal :=
  ⨅ d ∈ D_set, ((fderiv ℝ J x (f x u d) + ℓ d : ℝ) : EReal)

theorem budgetDirectionalInf_def (f : E → U_type → D_type → E) (D_set : Set D_type)
    (ℓ : D_type → ℝ) (J : E → ℝ) (x : E) (u : U_type) :
    budgetDirectionalInf f D_set ℓ J x u =
      ⨅ d ∈ D_set, ((fderiv ℝ J x (f x u d) + ℓ d : ℝ) : EReal) := by rfl

@[simp]
theorem coe_le_budgetDirectionalInf_iff {f : E → U_type → D_type → E} {D_set : Set D_type}
    {ℓ : D_type → ℝ} {J : E → ℝ} {x : E} {u : U_type} {c : ℝ} :
    ((c : ℝ) : EReal) ≤ budgetDirectionalInf f D_set ℓ J x u ↔
      ∀ d ∈ D_set, c ≤ fderiv ℝ J x (f x u d) + ℓ d := by
  simp only [budgetDirectionalInf_def, le_iInf_iff, EReal.coe_le_coe_iff]

/-- **Disturbance-budget CBF-QP feasible control set** at state `x` and accumulated effort `A`
(Section IV, Eq. 14, `\label{eq:budget_qp}`): consists of all $u \in \mathcal{U}$ such that
$\inf_{d \in \mathcal{D}} \{\nabla J^{\pi_{\mathrm{fb}}}(x)^\top f(x, u, d) + \ell(d)\} \geq
-\kappa H(x, A)$. -/
def budgetQPFeasibleSet (f : E → U_type → D_type → E) (U : Set U_type) (D_set : Set D_type)
    (ℓ : D_type → ℝ) (J : E → ℝ) (D κ : ℝ) (x : E) (A : ℝ) : Set U_type :=
  {u ∈ U | ((-κ * budgetBarrier J D x A : ℝ) : EReal) ≤ budgetDirectionalInf f D_set ℓ J x u}

theorem budgetQPFeasibleSet_def (f : E → U_type → D_type → E) (U : Set U_type)
    (D_set : Set D_type) (ℓ : D_type → ℝ) (J : E → ℝ) (D κ : ℝ) (x : E) (A : ℝ) :
    budgetQPFeasibleSet f U D_set ℓ J D κ x A =
      {u ∈ U | ((-κ * budgetBarrier J D x A : ℝ) : EReal) ≤
        budgetDirectionalInf f D_set ℓ J x u} := by rfl

@[simp, grind =]
theorem mem_budgetQPFeasibleSet_iff {f : E → U_type → D_type → E} {U : Set U_type}
    {D_set : Set D_type} {ℓ : D_type → ℝ} {J : E → ℝ} {D κ : ℝ} {x : E} {A : ℝ} {u : U_type} :
    u ∈ budgetQPFeasibleSet f U D_set ℓ J D κ x A ↔
      u ∈ U ∧ ∀ d ∈ D_set, -κ * budgetBarrier J D x A ≤ fderiv ℝ J x (f x u d) + ℓ d := by
  change (u ∈ U ∧ ((-κ * budgetBarrier J D x A : ℝ) : EReal) ≤
    budgetDirectionalInf f D_set ℓ J x u) ↔ _
  rw [coe_le_budgetDirectionalInf_iff]

/-- A control `uStar` is a **disturbance-budget CBF-QP minimizer**
$\pi_{\mathrm{D\text{-}safe\ qp}}(x, A)$ (Section IV, Theorem 4, Eq. 14) if it belongs to
`budgetQPFeasibleSet` and minimizes $\frac{1}{2} \|u - \pi_{\mathrm{nom}}(x)\|^2$ over
`budgetQPFeasibleSet`. -/
def IsBudgetQPMinimizer [NormedAddCommGroup U_type]
    (f : E → U_type → D_type → E) (U : Set U_type) (D_set : Set D_type)
    (ℓ : D_type → ℝ) (J : E → ℝ) (D κ : ℝ) (π_nom : E → U_type)
    (x : E) (A : ℝ) (uStar : U_type) : Prop :=
  uStar ∈ budgetQPFeasibleSet f U D_set ℓ J D κ x A ∧
    ∀ u ∈ budgetQPFeasibleSet f U D_set ℓ J D κ x A,
      cbfQPObjective π_nom x uStar ≤ cbfQPObjective π_nom x u

theorem isBudgetQPMinimizer_def [NormedAddCommGroup U_type]
    (f : E → U_type → D_type → E) (U : Set U_type) (D_set : Set D_type)
    (ℓ : D_type → ℝ) (J : E → ℝ) (D κ : ℝ) (π_nom : E → U_type)
    (x : E) (A : ℝ) (uStar : U_type) :
    IsBudgetQPMinimizer f U D_set ℓ J D κ π_nom x A uStar =
      (uStar ∈ budgetQPFeasibleSet f U D_set ℓ J D κ x A ∧
        ∀ u ∈ budgetQPFeasibleSet f U D_set ℓ J D κ x A,
          cbfQPObjective π_nom x uStar ≤ cbfQPObjective π_nom x u) := by rfl

end BudgetQPDefs

/-! ## 2. Theorem 4: Feasibility, Barrier Invariance, and Safety (`\label{thm:budget_qp}`) -/

section Theorem4

variable {E U_type D_type : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Theorem 4, Part 1 (Feasibility of the disturbance-budget CBF-QP constraint, general `J`)**
(Section IV, lines 417 & 421–422):
Suppose the fallback HJB inequality $\inf_{d \in \mathcal{D}} \{\nabla J(x)^\top
f(x, \pi_{\mathrm{fb}}(x), d) + \ell(d)\} \geq 0$ holds wherever $J(x) > 0$.
Then whenever $H(x, A) \geq 0$ and $A < D$ (with $\kappa > 0$), $J(x) > 0$ and the fallback command
$u = \pi_{\mathrm{fb}}(x)$ satisfies the constraint (14). -/
theorem fallback_mem_budgetQPFeasibleSet
    {f : E → U_type → D_type → E} {X : Set E} {U : Set U_type} {D_set : Set D_type}
    {π_fb : E → U_type} {ℓ : D_type → ℝ} {J : E → ℝ} {D κ : ℝ} {x : E} {A : ℝ}
    (hκ : 0 < κ) (hx : x ∈ X) (hπ_fb : π_fb x ∈ U)
    (hHJB : ∀ z ∈ X, 0 < J z → ∀ d ∈ D_set, 0 ≤ fderiv ℝ J z (f z (π_fb z) d) + ℓ d)
    (hH : 0 ≤ budgetBarrier J D x A) (hA : A < D) :
    0 < J x ∧ π_fb x ∈ budgetQPFeasibleSet f U D_set ℓ J D κ x A := by
  have hJ_pos : 0 < J x := (pos_of_budgetBarrier_nonneg_of_lt hH hA).2.2
  refine ⟨hJ_pos, mem_budgetQPFeasibleSet_iff.mpr ⟨hπ_fb, fun d hd ↦ ?_⟩⟩
  have h0 : 0 ≤ fderiv ℝ J x (f x (π_fb x) d) + ℓ d := hHJB x hx hJ_pos d hd
  have hneg : -κ * budgetBarrier J D x A ≤ 0 := by nlinarith
  exact hneg.trans h0

/-- Nonemptiness of `budgetQPFeasibleSet` whenever $H(x, A) \geq 0$ and $A < D$ (Theorem 4,
line 417). -/
theorem budgetQPFeasibleSet_nonempty
    {f : E → U_type → D_type → E} {X : Set E} {U : Set U_type} {D_set : Set D_type}
    {π_fb : E → U_type} {ℓ : D_type → ℝ} {J : E → ℝ} {D κ : ℝ} {x : E} {A : ℝ}
    (hκ : 0 < κ) (hx : x ∈ X) (hπ_fb : π_fb x ∈ U)
    (hHJB : ∀ z ∈ X, 0 < J z → ∀ d ∈ D_set, 0 ≤ fderiv ℝ J z (f z (π_fb z) d) + ℓ d)
    (hH : 0 ≤ budgetBarrier J D x A) (hA : A < D) :
    (budgetQPFeasibleSet f U D_set ℓ J D κ x A).Nonempty :=
  ⟨π_fb x, (fallback_mem_budgetQPFeasibleSet hκ hx hπ_fb hHJB hH hA).2⟩

/-- **Theorem 4, Part 1 specialized directly to `leapValue`** (Section IV, lines 404–422):
derives the fallback HJB inequality directly from trajectory concatenation
(`leapValue_hjb_inequality_of_hasFDerivAt`) with zero abstract HJB hypothesis, proving that
whenever $H(x, A) \geq 0$ and $A < D$, we have $J^{\pi_{\mathrm{fb}}}(x) > 0$ and
$\pi_{\mathrm{fb}}(x)$ is feasible in Eq. (14). -/
theorem leapValue_fallback_mem_budgetQPFeasibleSet
    {f : E → U_type → D_type → E} {X : Set E} {U : Set U_type} {D_set : Set D_type} {F : Set E}
    {π_fb : E → U_type} {ℓ : D_type → ℝ} {D κ : ℝ} {x : E} {A : ℝ}
    (hκ : 0 < κ) (hx : x ∈ X) (hπ_fb : π_fb x ∈ U)
    (hℓ : ∀ w ∈ D_set, 0 ≤ ℓ w)
    (hfin : ∀ z ∈ X, leapValueENNReal f X D_set F π_fb ℓ z ≠ ⊤)
    (hJ_diff_pos : ∀ z ∈ X, 0 < leapValue f X D_set F π_fb ℓ z →
      DifferentiableAt ℝ (leapValue f X D_set F π_fb ℓ) z)
    (hflow : ∀ z ∈ X, 0 < leapValue f X D_set F π_fb ℓ z → ∀ d ∈ D_set,
      ∃ δ > 0, ∃ x₁ : ℝ → E, x₁ 0 = z ∧
        IsDisturbedTrajectoryOn f X δ x₁ (fun t ↦ π_fb (x₁ t)) (fun _ ↦ d))
    (hH : 0 ≤ budgetBarrier (leapValue f X D_set F π_fb ℓ) D x A) (hA : A < D) :
    0 < leapValue f X D_set F π_fb ℓ x ∧
      π_fb x ∈ budgetQPFeasibleSet f U D_set ℓ (leapValue f X D_set F π_fb ℓ) D κ x A := by
  refine fallback_mem_budgetQPFeasibleSet hκ hx hπ_fb (fun z hz hJz d hd ↦ ?_) hH hA
  obtain ⟨δ, hδ, x₁, hx₁_zero, hx₁⟩ := hflow z hz hJz d hd
  have h := leapValue_hjb_inequality_of_hasFDerivAt hℓ hfin hd hδ hx₁_zero hx₁
    (hJ_diff_pos z hz hJz)
  linarith

/-- Nonemptiness of the disturbance-budget CBF-QP feasible set directly for `leapValue`
(Theorem 4, Part 1, line 417). -/
theorem leapValue_budgetQPFeasibleSet_nonempty
    {f : E → U_type → D_type → E} {X : Set E} {U : Set U_type} {D_set : Set D_type} {F : Set E}
    {π_fb : E → U_type} {ℓ : D_type → ℝ} {D κ : ℝ} {x : E} {A : ℝ}
    (hκ : 0 < κ) (hx : x ∈ X) (hπ_fb : π_fb x ∈ U)
    (hℓ : ∀ w ∈ D_set, 0 ≤ ℓ w)
    (hfin : ∀ z ∈ X, leapValueENNReal f X D_set F π_fb ℓ z ≠ ⊤)
    (hJ_diff_pos : ∀ z ∈ X, 0 < leapValue f X D_set F π_fb ℓ z →
      DifferentiableAt ℝ (leapValue f X D_set F π_fb ℓ) z)
    (hflow : ∀ z ∈ X, 0 < leapValue f X D_set F π_fb ℓ z → ∀ d ∈ D_set,
      ∃ δ > 0, ∃ x₁ : ℝ → E, x₁ 0 = z ∧
        IsDisturbedTrajectoryOn f X δ x₁ (fun t ↦ π_fb (x₁ t)) (fun _ ↦ d))
    (hH : 0 ≤ budgetBarrier (leapValue f X D_set F π_fb ℓ) D x A) (hA : A < D) :
    (budgetQPFeasibleSet f U D_set ℓ (leapValue f X D_set F π_fb ℓ) D κ x A).Nonempty :=
  ⟨π_fb x,
    (leapValue_fallback_mem_budgetQPFeasibleSet hκ hx hπ_fb hℓ hfin hJ_diff_pos hflow hH hA).2⟩

/-- **Theorem 4, Part 2 (Invariance of $H(x_t, A_t) \geq 0$ and disturbance-budget safety,
right-continuous effort profile)** (Section IV, lines 418–431, Eq. 15):
Supports both continuous and piecewise-continuous / step-pulse disturbances whose effort profile
$t \mapsto \ell(d_t)$ is interval-integrable on $[0, T]$ and strongly measurable and
right-continuous at every $t \in [0, T)$. -/
theorem budgetQP_preserves_barrier_and_safety_of_rightContinuous
    {f : E → U_type → D_type → E} {X : Set E} {U : Set U_type} {D_set : Set D_type} {F : Set E}
    {ℓ : D_type → ℝ} {J : E → ℝ} {D κ T : ℝ} {x₀ : E}
    {x : ℝ → E} {u : ℝ → U_type} {d : ℝ → D_type}
    (hJ_cont : ContinuousOn J X)
    (hJ_diff_pos : ∀ z ∈ X, 0 < J z → DifferentiableAt ℝ J z)
    (hJ_zero_F : ∀ z ∈ X, z ∈ F → J z = 0)
    (hx₀_safe : x₀ ∈ leapSafeSet X J D)
    (hx₀_init : x 0 = x₀)
    (hx : IsDisturbedTrajectoryOn f X T x u d)
    (hd_mem : ∀ t ∈ Icc 0 T, d t ∈ D_set)
    (hℓ_int : IntervalIntegrable (fun t ↦ ℓ (d t)) volume 0 T)
    (hℓ_meas : ∀ t ∈ Ico 0 T, StronglyMeasurableAtFilter (fun s ↦ ℓ (d s)) (𝓝[Ici t] t) volume)
    (hℓ_rc : ∀ t ∈ Ico 0 T, ContinuousWithinAt (fun s ↦ ℓ (d s)) (Ici t) t)
    (hA_lt : ∀ t ∈ Icc 0 T, disturbanceBudget ℓ d t < D)
    (hu_qp : ∀ t ∈ Ico 0 T, 0 < J (x t) →
      u t ∈ budgetQPFeasibleSet f U D_set ℓ J D κ (x t) (disturbanceBudget ℓ d t)) :
    ∀ t ∈ Icc 0 T,
      budgetBarrier J D x₀ 0 * Real.exp (-κ * t) ≤
        budgetBarrier J D (x t) (disturbanceBudget ℓ d t) ∧
      0 ≤ budgetBarrier J D (x t) (disturbanceBudget ℓ d t) ∧
      D - disturbanceBudget ℓ d t ≤ J (x t) ∧
      0 < J (x t) ∧
      x t ∉ F := by
  have hT : 0 ≤ T := hx.nonneg
  let A : ℝ → ℝ := disturbanceBudget ℓ d
  let H : ℝ → ℝ := fun t ↦ budgetBarrier J D (x t) (A t)
  have hJx_cont : ContinuousOn (fun t ↦ J (x t)) (Icc 0 T) :=
    hJ_cont.comp hx.continuousOn fun t ht ↦ hx.mem_domain ht
  have hA_cont : ContinuousOn A (Icc 0 T) :=
    continuousOn_disturbanceBudget_of_integrable hT hℓ_int
  have hH_cont : ContinuousOn H (Icc 0 T) :=
    (hJx_cont.sub continuousOn_const).add hA_cont
  have hH0_eq : H 0 = budgetBarrier J D x₀ 0 := by
    simp [H, A, hx₀_init]
  have hH0_nonneg : 0 ≤ H 0 := by
    rw [hH0_eq, budgetBarrier_zero_budget, shiftedLEAP_apply, sub_nonneg]
    exact (mem_leapSafeSet_iff.mp hx₀_safe).2
  have hJ_pos_all : ∀ t ∈ Icc 0 T, 0 < J (x t) := by
    intro t ht
    by_contra hnot_pos
    have hD_pos : 0 < D := by
      have hA0 := hA_lt 0 ⟨le_rfl, hT⟩
      simpa [A] using hA0
    have hJ0_pos : 0 < J (x 0) := by
      rw [hx₀_init]
      exact hD_pos.trans_le (mem_leapSafeSet_iff.mp hx₀_safe).2
    let Z : Set ℝ := {s ∈ Icc 0 T | J (x s) ≤ 0}
    have hZ_closed : IsClosed Z :=
      hJx_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    let t₁ := sInf Z
    have ht₁_mem : t₁ ∈ Z :=
      hZ_closed.csInf_mem ⟨t, ht, not_lt.mp hnot_pos⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h ↦
      not_lt_of_ge (h ▸ ht₁_mem.2) hJ0_pos
    have hpos_before : ∀ s ∈ Ico 0 t₁, 0 < J (x s) := fun s hs ↦ by_contra fun hle ↦
      not_le_of_gt hs.2 (csInf_le ⟨0, fun _ h ↦ h.1.1⟩
        ⟨⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩, not_lt.mp hle⟩)
    have hJt₁_ge : 0 ≤ J (x t₁) := by
      have hcont : ContinuousWithinAt (fun s ↦ J (x s)) (Ico 0 t₁) t₁ :=
        (hJx_cont t₁ ht₁_mem.1).mono fun s hs ↦ ⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩
      have hne : (𝓝[Ico 0 t₁] t₁).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT ht₁_pos]; infer_instance
      exact ge_of_tendsto hcont
        (eventually_nhdsWithin_of_forall fun s hs ↦ (hpos_before s hs).le)
    have hJt₁_zero : J (x t₁) = 0 := le_antisymm ht₁_mem.2 hJt₁_ge
    have hH_deriv_t₁ : ∀ s ∈ Ico 0 t₁,
        HasDerivWithinAt H
          (fderiv ℝ J (x s) (f (x s) (u s) (d s)) + ℓ (d s)) (Ici s) s := by
      intro s hs
      have hs_T : s ∈ Ico 0 T := ⟨hs.1, hs.2.trans_le ht₁_mem.1.2⟩
      have hJ_d := (hJ_diff_pos (x s) (hx.mem_domain (Ico_subset_Icc_self hs_T))
        (hpos_before s hs)).hasFDerivAt.comp_hasDerivWithinAt s (hx.hasDerivWithinAt_Ici hs_T)
      have hA_d := hasDerivWithinAt_disturbanceBudget_of_rightContinuous hℓ_int
        (hℓ_meas s hs_T) (hℓ_rc s hs_T) hs_T
      exact (hJ_d.sub_const D).add hA_d
    have hH_ge_t₁ : ∀ s ∈ Ico 0 t₁,
        -κ * H s ≤ fderiv ℝ J (x s) (f (x s) (u s) (d s)) + ℓ (d s) := by
      intro s hs
      have hs_T : s ∈ Ico 0 T := ⟨hs.1, hs.2.trans_le ht₁_mem.1.2⟩
      have hqp := (mem_budgetQPFeasibleSet_iff.mp (hu_qp s hs_T (hpos_before s hs))).2
      exact hqp (d s) (hd_mem s (Ico_subset_Icc_self hs_T))
    have hHt₁_ge := mul_exp_le_of_neg_mul_le_hasDerivWithinAt_Icc
      (hH_cont.mono (Icc_subset_Icc_right ht₁_mem.1.2))
      hH_deriv_t₁ hH_ge_t₁ ⟨ht₁_pos.le, le_rfl⟩
    have hHt₁_nonneg : 0 ≤ H t₁ :=
      (mul_nonneg hH0_nonneg (Real.exp_nonneg _)).trans hHt₁_ge
    have hHt₁_neg : H t₁ < 0 := by
      dsimp only [H]
      rw [budgetBarrier_apply, hJt₁_zero]
      linarith [hA_lt t₁ ht₁_mem.1]
    exact not_lt_of_ge hHt₁_nonneg hHt₁_neg
  have hH_deriv : ∀ s ∈ Ico 0 T,
      HasDerivWithinAt H
        (fderiv ℝ J (x s) (f (x s) (u s) (d s)) + ℓ (d s)) (Ici s) s := by
    intro s hs
    have hJ_d := (hJ_diff_pos (x s) (hx.mem_domain (Ico_subset_Icc_self hs))
      (hJ_pos_all s (Ico_subset_Icc_self hs))).hasFDerivAt.comp_hasDerivWithinAt s
      (hx.hasDerivWithinAt_Ici hs)
    have hA_d := hasDerivWithinAt_disturbanceBudget_of_rightContinuous hℓ_int
      (hℓ_meas s hs) (hℓ_rc s hs) hs
    exact (hJ_d.sub_const D).add hA_d
  have hH_ge : ∀ s ∈ Ico 0 T,
      -κ * H s ≤ fderiv ℝ J (x s) (f (x s) (u s) (d s)) + ℓ (d s) := by
    intro s hs
    have hqp := (mem_budgetQPFeasibleSet_iff.mp
      (hu_qp s hs (hJ_pos_all s (Ico_subset_Icc_self hs)))).2
    exact hqp (d s) (hd_mem s (Ico_subset_Icc_self hs))
  intro t ht
  have hHt_exp := mul_exp_le_of_neg_mul_le_hasDerivWithinAt_Icc hH_cont hH_deriv hH_ge ht
  rw [hH0_eq, sub_zero] at hHt_exp
  have hHt_nonneg : 0 ≤ H t :=
    (mul_nonneg (hH0_eq ▸ hH0_nonneg) (Real.exp_nonneg _)).trans hHt_exp
  have hpos_info := pos_of_budgetBarrier_nonneg_of_lt hHt_nonneg (hA_lt t ht)
  refine ⟨hHt_exp, hHt_nonneg, hpos_info.2.1, hpos_info.2.2, fun hxtF ↦ ?_⟩
  have hzero := hJ_zero_F (x t) (hx.mem_domain ht) hxtF
  exact (ne_of_gt hpos_info.2.2) hzero

/-- **Theorem 4, Part 2 (continuous effort profile corollary)** (Section IV, lines 418–431,
Eq. 15). -/
theorem budgetQP_preserves_barrier_and_safety
    {f : E → U_type → D_type → E} {X : Set E} {U : Set U_type} {D_set : Set D_type} {F : Set E}
    {ℓ : D_type → ℝ} {J : E → ℝ} {D κ T : ℝ} {x₀ : E}
    {x : ℝ → E} {u : ℝ → U_type} {d : ℝ → D_type}
    (hJ_cont : ContinuousOn J X)
    (hJ_diff_pos : ∀ z ∈ X, 0 < J z → DifferentiableAt ℝ J z)
    (hJ_zero_F : ∀ z ∈ X, z ∈ F → J z = 0)
    (hx₀_safe : x₀ ∈ leapSafeSet X J D)
    (hx₀_init : x 0 = x₀)
    (hx : IsDisturbedTrajectoryOn f X T x u d)
    (hd_mem : ∀ t ∈ Icc 0 T, d t ∈ D_set)
    (hℓ_cont : ContinuousOn (fun t ↦ ℓ (d t)) (Icc 0 T))
    (hA_lt : ∀ t ∈ Icc 0 T, disturbanceBudget ℓ d t < D)
    (hu_qp : ∀ t ∈ Ico 0 T, 0 < J (x t) →
      u t ∈ budgetQPFeasibleSet f U D_set ℓ J D κ (x t) (disturbanceBudget ℓ d t)) :
    ∀ t ∈ Icc 0 T,
      budgetBarrier J D x₀ 0 * Real.exp (-κ * t) ≤
        budgetBarrier J D (x t) (disturbanceBudget ℓ d t) ∧
      0 ≤ budgetBarrier J D (x t) (disturbanceBudget ℓ d t) ∧
      D - disturbanceBudget ℓ d t ≤ J (x t) ∧
      0 < J (x t) ∧
      x t ∉ F := by
  have hT := hx.nonneg
  have hℓ_int : IntervalIntegrable (fun t ↦ ℓ (d t)) volume 0 T :=
    (by rwa [uIcc_of_le hT] : ContinuousOn (fun s ↦ ℓ (d s)) (uIcc 0 T)).intervalIntegrable
  have hmem_nhds : ∀ t ∈ Ico 0 T, Icc 0 T ∈ 𝓝[Ici t] t := fun t ht ↦
    mem_of_superset (inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds ht.2))
      fun s hs ↦ ⟨ht.1.trans hs.1, hs.2.le⟩
  refine budgetQP_preserves_barrier_and_safety_of_rightContinuous hJ_cont hJ_diff_pos hJ_zero_F
    hx₀_safe hx₀_init hx hd_mem hℓ_int ?_ ?_ hA_lt hu_qp
  · intro t ht
    exact (hℓ_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t).filter_mono
      (nhdsWithin_le_iff.mpr (hmem_nhds t ht))
  · intro t ht
    exact (hℓ_cont t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hmem_nhds t ht)

/-- **Theorem 4, Part 2 specialized directly to `leapValue` (right-continuous effort profile)**
(Section IV, lines 418–431, Eq. 15): supports piecewise-continuous / step-pulse disturbances as
well as continuous disturbances, deriving vanishing on $\mathcal{F}$ automatically from
`leapValue_eq_zero_of_mem_failureSet`. -/
theorem leapValue_budgetQP_preserves_barrier_and_safety_of_rightContinuous
    {f : E → U_type → D_type → E} {X : Set E} {U : Set U_type} {D_set : Set D_type} {F : Set E}
    {π_fb : E → U_type} {ℓ : D_type → ℝ} {D κ T : ℝ} {x₀ : E}
    {x : ℝ → E} {u : ℝ → U_type} {d : ℝ → D_type}
    (hJ_cont : ContinuousOn (leapValue f X D_set F π_fb ℓ) X)
    (hJ_diff_pos : ∀ z ∈ X, 0 < leapValue f X D_set F π_fb ℓ z →
      DifferentiableAt ℝ (leapValue f X D_set F π_fb ℓ) z)
    (hx₀_safe : x₀ ∈ leapSafeSet X (leapValue f X D_set F π_fb ℓ) D)
    (hx₀_init : x 0 = x₀)
    (hx : IsDisturbedTrajectoryOn f X T x u d)
    (hd_mem : ∀ t ∈ Icc 0 T, d t ∈ D_set)
    (hℓ_int : IntervalIntegrable (fun t ↦ ℓ (d t)) volume 0 T)
    (hℓ_meas : ∀ t ∈ Ico 0 T, StronglyMeasurableAtFilter (fun s ↦ ℓ (d s)) (𝓝[Ici t] t) volume)
    (hℓ_rc : ∀ t ∈ Ico 0 T, ContinuousWithinAt (fun s ↦ ℓ (d s)) (Ici t) t)
    (hA_lt : ∀ t ∈ Icc 0 T, disturbanceBudget ℓ d t < D)
    (hu_qp : ∀ t ∈ Ico 0 T, 0 < leapValue f X D_set F π_fb ℓ (x t) →
      u t ∈ budgetQPFeasibleSet f U D_set ℓ (leapValue f X D_set F π_fb ℓ) D κ
        (x t) (disturbanceBudget ℓ d t)) :
    ∀ t ∈ Icc 0 T,
      budgetBarrier (leapValue f X D_set F π_fb ℓ) D x₀ 0 * Real.exp (-κ * t) ≤
        budgetBarrier (leapValue f X D_set F π_fb ℓ) D (x t) (disturbanceBudget ℓ d t) ∧
      0 ≤ budgetBarrier (leapValue f X D_set F π_fb ℓ) D (x t) (disturbanceBudget ℓ d t) ∧
      D - disturbanceBudget ℓ d t ≤ leapValue f X D_set F π_fb ℓ (x t) ∧
      0 < leapValue f X D_set F π_fb ℓ (x t) ∧
      x t ∉ F :=
  budgetQP_preserves_barrier_and_safety_of_rightContinuous hJ_cont hJ_diff_pos
    (fun _ hzX hzF ↦ leapValue_eq_zero_of_mem_failureSet (hd_mem 0 ⟨le_rfl, hx.nonneg⟩) hzX hzF)
    hx₀_safe hx₀_init hx hd_mem hℓ_int hℓ_meas hℓ_rc hA_lt hu_qp

/-- **Theorem 4, Part 2 specialized directly to `leapValue` (continuous effort profile)**
(Section IV, lines 418–431, Eq. 15): requires no separate `hJ_zero_F` hypothesis (vanishing on
$\mathcal{F}$ is proved automatically from `d 0 ∈ D_set` via
`leapValue_eq_zero_of_mem_failureSet`). -/
theorem leapValue_budgetQP_preserves_barrier_and_safety
    {f : E → U_type → D_type → E} {X : Set E} {U : Set U_type} {D_set : Set D_type} {F : Set E}
    {π_fb : E → U_type} {ℓ : D_type → ℝ} {D κ T : ℝ} {x₀ : E}
    {x : ℝ → E} {u : ℝ → U_type} {d : ℝ → D_type}
    (hJ_cont : ContinuousOn (leapValue f X D_set F π_fb ℓ) X)
    (hJ_diff_pos : ∀ z ∈ X, 0 < leapValue f X D_set F π_fb ℓ z →
      DifferentiableAt ℝ (leapValue f X D_set F π_fb ℓ) z)
    (hx₀_safe : x₀ ∈ leapSafeSet X (leapValue f X D_set F π_fb ℓ) D)
    (hx₀_init : x 0 = x₀)
    (hx : IsDisturbedTrajectoryOn f X T x u d)
    (hd_mem : ∀ t ∈ Icc 0 T, d t ∈ D_set)
    (hℓ_cont : ContinuousOn (fun t ↦ ℓ (d t)) (Icc 0 T))
    (hA_lt : ∀ t ∈ Icc 0 T, disturbanceBudget ℓ d t < D)
    (hu_qp : ∀ t ∈ Ico 0 T, 0 < leapValue f X D_set F π_fb ℓ (x t) →
      u t ∈ budgetQPFeasibleSet f U D_set ℓ (leapValue f X D_set F π_fb ℓ) D κ
        (x t) (disturbanceBudget ℓ d t)) :
    ∀ t ∈ Icc 0 T,
      budgetBarrier (leapValue f X D_set F π_fb ℓ) D x₀ 0 * Real.exp (-κ * t) ≤
        budgetBarrier (leapValue f X D_set F π_fb ℓ) D (x t) (disturbanceBudget ℓ d t) ∧
      0 ≤ budgetBarrier (leapValue f X D_set F π_fb ℓ) D (x t) (disturbanceBudget ℓ d t) ∧
      D - disturbanceBudget ℓ d t ≤ leapValue f X D_set F π_fb ℓ (x t) ∧
      0 < leapValue f X D_set F π_fb ℓ (x t) ∧
      x t ∉ F :=
  budgetQP_preserves_barrier_and_safety hJ_cont hJ_diff_pos
    (fun _ hzX hzF ↦ leapValue_eq_zero_of_mem_failureSet (hd_mem 0 ⟨le_rfl, hx.nonneg⟩) hzX hzF)
    hx₀_safe hx₀_init hx hd_mem hℓ_cont hA_lt hu_qp

/-- **Theorem 4 closed-loop disturbance-budget safety (right-continuous effort profile)**
(Section IV, lines 407–431, Eqs. 14–15):
requires `IsBudgetQPMinimizer` strictly on Theorem 4's actual feasibility domain
$\{H(z, A) \geq 0, A < D\}$ (where feasibility holds even for bounded control sets $\mathcal{U}$),
reverting to the fallback policy $\pi_{\mathrm{fb}}$ if $H(z, A) < 0$. The HJB inequality for
$\pi_{\mathrm{fb}}$ is derived directly from `leapValue` trajectory concatenation, proving that
every filtered trajectory from $x_0 \in \mathcal{S}_D$ remains in $\{H \geq 0\}$, satisfies the
exponential decay bound $H(x_t, A_t) \geq e^{-\kappa t} H(x_0, 0) \geq 0$, and avoids
$\mathcal{F}$ on $[0, T]$. -/
theorem leapValue_budgetQP_disturbanceBudgetSafe_of_rightContinuous [NormedAddCommGroup U_type]
    {f : E → U_type → D_type → E} {X : Set E} {U : Set U_type} {D_set : Set D_type} {F : Set E}
    {π_nom π_fb : E → U_type} {π_filter : E → ℝ → U_type} {ℓ : D_type → ℝ} {D κ : ℝ} {x₀ : E}
    (hℓ : ∀ w ∈ D_set, 0 ≤ ℓ w)
    (hfin : ∀ z ∈ X, leapValueENNReal f X D_set F π_fb ℓ z ≠ ⊤)
    (hJ_cont : ContinuousOn (leapValue f X D_set F π_fb ℓ) X)
    (hJ_diff_pos : ∀ z ∈ X, 0 < leapValue f X D_set F π_fb ℓ z →
      DifferentiableAt ℝ (leapValue f X D_set F π_fb ℓ) z)
    (hflow : ∀ z ∈ X, 0 < leapValue f X D_set F π_fb ℓ z → ∀ d ∈ D_set,
      ∃ δ > 0, ∃ x₁ : ℝ → E, x₁ 0 = z ∧
        IsDisturbedTrajectoryOn f X δ x₁ (fun t ↦ π_fb (x₁ t)) (fun _ ↦ d))
    (hfilter : ∀ z ∈ X, ∀ A < D,
      0 ≤ budgetBarrier (leapValue f X D_set F π_fb ℓ) D z A →
      IsBudgetQPMinimizer f U D_set ℓ (leapValue f X D_set F π_fb ℓ) D κ π_nom z A (π_filter z A))
    (hfallback : ∀ z ∈ X, ∀ A < D,
      budgetBarrier (leapValue f X D_set F π_fb ℓ) D z A < 0 →
      0 < leapValue f X D_set F π_fb ℓ z → π_filter z A = π_fb z)
    (hx₀_safe : x₀ ∈ leapSafeSet X (leapValue f X D_set F π_fb ℓ) D) :
    ∀ d ∈ admissibleDisturbances D_set ℓ D, ∀ T ≥ 0,
      (∀ t ∈ Ico 0 T, StronglyMeasurableAtFilter (fun s ↦ ℓ (d s)) (𝓝[Ici t] t) volume) →
      (∀ t ∈ Ico 0 T, ContinuousWithinAt (fun s ↦ ℓ (d s)) (Ici t) t) →
      ∀ x : ℝ → E, x 0 = x₀ →
        IsDisturbedTrajectoryOn f X T x (fun t ↦ π_filter (x t) (disturbanceBudget ℓ d t)) d →
        ∀ t ∈ Icc 0 T,
          budgetBarrier (leapValue f X D_set F π_fb ℓ) D x₀ 0 * Real.exp (-κ * t) ≤
            budgetBarrier (leapValue f X D_set F π_fb ℓ) D (x t) (disturbanceBudget ℓ d t) ∧
          0 ≤ budgetBarrier (leapValue f X D_set F π_fb ℓ) D (x t) (disturbanceBudget ℓ d t) ∧
          D - disturbanceBudget ℓ d t ≤ leapValue f X D_set F π_fb ℓ (x t) ∧
          0 < leapValue f X D_set F π_fb ℓ (x t) ∧
          x t ∉ F := by
  intro d hd T hT hℓ_meas hℓ_rc x hx₀_init hx
  let J := leapValue f X D_set F π_fb ℓ
  let A : ℝ → ℝ := disturbanceBudget ℓ d
  let H : ℝ → ℝ := fun t ↦ budgetBarrier J D (x t) (A t)
  have hd' := mem_admissibleDisturbances_iff.mp hd
  have hℓ_int : IntervalIntegrable (fun s ↦ ℓ (d s)) volume 0 T := hd'.2.1 T hT
  have hJx_cont : ContinuousOn (fun s ↦ J (x s)) (Icc 0 T) :=
    hJ_cont.comp hx.continuousOn fun s hs ↦ hx.mem_domain hs
  have hA_cont : ContinuousOn A (Icc 0 T) :=
    continuousOn_disturbanceBudget_of_integrable hT hℓ_int
  have hH_cont : ContinuousOn H (Icc 0 T) :=
    (hJx_cont.sub continuousOn_const).add hA_cont
  have hH0_nonneg : 0 ≤ H 0 := by
    dsimp only [H, A]
    rw [hx₀_init, disturbanceBudget_zero, budgetBarrier_zero_budget, shiftedLEAP_apply, sub_nonneg]
    exact (mem_leapSafeSet_iff.mp hx₀_safe).2
  -- First prove H t ≥ 0 on all of [0, T] by ruling out any excursion below 0 via κ = 0 Grönwall.
  have hH_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ H t := by
    intro t ht
    by_contra hneg
    have hHt_neg : H t < 0 := not_le.mp hneg
    let S : Set ℝ := {s ∈ Icc 0 t | 0 ≤ H s}
    have hH_cont_t : ContinuousOn H (Icc 0 t) := hH_cont.mono (Icc_subset_Icc_right ht.2)
    have hS_closed : IsClosed S := hH_cont_t.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let s₀ := sSup S
    have hs₀_mem : s₀ ∈ S := hS_closed.csSup_mem ⟨0, ⟨le_rfl, ht.1⟩, hH0_nonneg⟩
      ⟨t, fun _ hs ↦ hs.1.2⟩
    have hs₀_lt : s₀ < t := lt_of_le_of_ne hs₀_mem.1.2 fun h ↦
      not_lt_of_ge (h ▸ hs₀_mem.2) hHt_neg
    have hneg_after : ∀ s ∈ Ioc s₀ t, H s < 0 := fun s hs ↦ by_contra fun hnot ↦
      not_le_of_gt hs.1 (le_csSup ⟨t, fun _ h ↦ h.1.2⟩
        ⟨⟨hs₀_mem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hnot⟩)
    have hHs₀_le : H s₀ ≤ 0 := by
      have hcont : ContinuousWithinAt H (Ioc s₀ t) s₀ :=
        (hH_cont_t s₀ hs₀_mem.1).mono fun s hs ↦ ⟨hs₀_mem.1.1.trans hs.1.le, hs.2⟩
      have hne : (𝓝[Ioc s₀ t] s₀).NeBot := by
        rw [nhdsWithin_Ioc_eq_nhdsGT hs₀_lt]; infer_instance
      exact le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ (hneg_after s hs).le)
    have hHs₀_eq : H s₀ = 0 := le_antisymm hHs₀_le hs₀_mem.2
    have hJs₀_pos : 0 < J (x s₀) :=
      (pos_of_budgetBarrier_nonneg_of_lt hs₀_mem.2 (hd'.2.2 s₀ hs₀_mem.1.1)).2.2
    -- Restrict to [s₀, b] where J(x s) > 0 on [s₀, b) and b ∈ (s₀, t].
    have hb_exists : ∃ b ∈ Ioc s₀ t, ∀ s ∈ Ico s₀ b, 0 < J (x s) := by
      let Z : Set ℝ := {s ∈ Icc s₀ t | J (x s) ≤ 0}
      by_cases hZ : Z.Nonempty
      · have hJx_cont_st : ContinuousOn (fun s ↦ J (x s)) (Icc s₀ t) :=
          hJx_cont.mono (Icc_subset_Icc hs₀_mem.1.1 ht.2)
        have hZ_closed : IsClosed Z :=
          hJx_cont_st.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
        let b := sInf Z
        have hb_mem : b ∈ Z := hZ_closed.csInf_mem hZ ⟨s₀, fun _ hs ↦ hs.1.1⟩
        have hs₀_lt_b : s₀ < b := lt_of_le_of_ne hb_mem.1.1 fun h ↦
          not_lt_of_ge (h ▸ hb_mem.2) hJs₀_pos
        refine ⟨b, ⟨hs₀_lt_b, hb_mem.1.2⟩, fun s hs ↦ by_contra fun hle ↦ ?_⟩
        exact not_le_of_gt hs.2 (csInf_le ⟨s₀, fun _ h ↦ h.1.1⟩
          ⟨⟨hs.1, hs.2.le.trans hb_mem.1.2⟩, not_lt.mp hle⟩)
      · refine ⟨t, ⟨hs₀_lt, le_rfl⟩, fun s hs ↦ by_contra fun hle ↦ hZ ?_⟩
        exact ⟨s, ⟨hs.1, hs.2.le⟩, not_lt.mp hle⟩
    obtain ⟨b, hb_Ioc, hJ_pos_sb⟩ := hb_exists
    have hH_deriv_sb : ∀ s ∈ Ico s₀ b,
        HasDerivWithinAt H
          (fderiv ℝ J (x s) (f (x s) (π_filter (x s) (A s)) (d s)) + ℓ (d s)) (Ici s) s := by
      intro s hs
      have hs_T : s ∈ Ico 0 T := ⟨hs₀_mem.1.1.trans hs.1, (hs.2.trans_le hb_Ioc.2).trans_le ht.2⟩
      have hJ_d := (hJ_diff_pos (x s) (hx.mem_domain (Ico_subset_Icc_self hs_T))
        (hJ_pos_sb s hs)).hasFDerivAt.comp_hasDerivWithinAt s (hx.hasDerivWithinAt_Ici hs_T)
      have hA_d := hasDerivWithinAt_disturbanceBudget_of_rightContinuous hℓ_int
        (hℓ_meas s hs_T) (hℓ_rc s hs_T) hs_T
      exact (hJ_d.sub_const D).add hA_d
    have hH_ge_sb : ∀ s ∈ Ico s₀ b,
        -(0 : ℝ) * H s ≤ fderiv ℝ J (x s) (f (x s) (π_filter (x s) (A s)) (d s)) + ℓ (d s) := by
      intro s hs
      have hs0 : 0 ≤ s := hs₀_mem.1.1.trans hs.1
      have hs_T : s ∈ Icc 0 T := ⟨hs0, (hs.2.le.trans hb_Ioc.2).trans ht.2⟩
      rw [neg_zero, zero_mul]
      rcases hs.1.eq_or_lt with h_eq | hgt
      · have hqp := (mem_budgetQPFeasibleSet_iff.mp
          (hfilter (x s) (hx.mem_domain hs_T) (A s) (hd'.2.2 s hs0)
            (h_eq ▸ hs₀_mem.2)).1).2
        have h0 := hqp (d s) (hd'.1 s hs0)
        have hHs_eq : H s = 0 := h_eq ▸ hHs₀_eq
        simpa only [J, H, hHs_eq, mul_zero] using h0
      · have hHs_neg : H s < 0 := hneg_after s ⟨hgt, hs.2.le.trans hb_Ioc.2⟩
        have hfb_eq : π_filter (x s) (A s) = π_fb (x s) :=
          hfallback (x s) (hx.mem_domain hs_T) (A s) (hd'.2.2 s hs0) hHs_neg (hJ_pos_sb s hs)
        rw [hfb_eq]
        obtain ⟨δ, hδ, x₁, hx₁_zero, hx₁⟩ :=
          hflow (x s) (hx.mem_domain hs_T) (hJ_pos_sb s hs) (d s) (hd'.1 s hs0)
        have hHJB := leapValue_hjb_inequality_of_hasFDerivAt hℓ hfin (hd'.1 s hs0) hδ hx₁_zero hx₁
          (hJ_diff_pos (x s) (hx.mem_domain hs_T) (hJ_pos_sb s hs))
        linarith
    have hHb_ge := mul_exp_le_of_neg_mul_le_hasDerivWithinAt_Icc
      (hH_cont.mono (Icc_subset_Icc hs₀_mem.1.1 (hb_Ioc.2.trans ht.2)))
      hH_deriv_sb hH_ge_sb ⟨hb_Ioc.1.le, le_rfl⟩
    rw [hHs₀_eq, zero_mul] at hHb_ge
    exact not_lt_of_ge hHb_ge (hneg_after b hb_Ioc)
  -- Since H t ≥ 0 on all of [0, T], the QP filter is active everywhere on [0, T).
  exact leapValue_budgetQP_preserves_barrier_and_safety_of_rightContinuous hJ_cont hJ_diff_pos
    hx₀_safe hx₀_init hx (fun s hs ↦ hd'.1 s hs.1) hℓ_int hℓ_meas hℓ_rc
    (fun s hs ↦ hd'.2.2 s hs.1)
    (fun s hs _ ↦ (hfilter (x s) (hx.mem_domain (Ico_subset_Icc_self hs))
      (A s) (hd'.2.2 s hs.1) (hH_nonneg s (Ico_subset_Icc_self hs))).1)

/-- **Theorem 4 closed-loop disturbance-budget safety (continuous effort profile)**
(Section IV, lines 407–431, Eqs. 14–15):
requires `IsBudgetQPMinimizer` strictly on Theorem 4's actual feasibility domain
$\{H(z, A) \geq 0, A < D\}$ (so it is satisfiable on bounded control sets $\mathcal{U}$),
reverting to $\pi_{\mathrm{fb}}$ when $H(z, A) < 0$, and derives the fallback HJB inequality
directly from `leapValue` trajectory concatenation. -/
theorem leapValue_budgetQP_disturbanceBudgetSafe [NormedAddCommGroup U_type]
    {f : E → U_type → D_type → E} {X : Set E} {U : Set U_type} {D_set : Set D_type} {F : Set E}
    {π_nom π_fb : E → U_type} {π_filter : E → ℝ → U_type} {ℓ : D_type → ℝ} {D κ : ℝ} {x₀ : E}
    (hℓ : ∀ w ∈ D_set, 0 ≤ ℓ w)
    (hfin : ∀ z ∈ X, leapValueENNReal f X D_set F π_fb ℓ z ≠ ⊤)
    (hJ_cont : ContinuousOn (leapValue f X D_set F π_fb ℓ) X)
    (hJ_diff_pos : ∀ z ∈ X, 0 < leapValue f X D_set F π_fb ℓ z →
      DifferentiableAt ℝ (leapValue f X D_set F π_fb ℓ) z)
    (hflow : ∀ z ∈ X, 0 < leapValue f X D_set F π_fb ℓ z → ∀ d ∈ D_set,
      ∃ δ > 0, ∃ x₁ : ℝ → E, x₁ 0 = z ∧
        IsDisturbedTrajectoryOn f X δ x₁ (fun t ↦ π_fb (x₁ t)) (fun _ ↦ d))
    (hfilter : ∀ z ∈ X, ∀ A < D,
      0 ≤ budgetBarrier (leapValue f X D_set F π_fb ℓ) D z A →
      IsBudgetQPMinimizer f U D_set ℓ (leapValue f X D_set F π_fb ℓ) D κ π_nom z A (π_filter z A))
    (hfallback : ∀ z ∈ X, ∀ A < D,
      budgetBarrier (leapValue f X D_set F π_fb ℓ) D z A < 0 →
      0 < leapValue f X D_set F π_fb ℓ z → π_filter z A = π_fb z)
    (hx₀_safe : x₀ ∈ leapSafeSet X (leapValue f X D_set F π_fb ℓ) D) :
    ∀ d ∈ admissibleDisturbances D_set ℓ D, ∀ T ≥ 0,
      ContinuousOn (fun t ↦ ℓ (d t)) (Icc 0 T) →
      ∀ x : ℝ → E, x 0 = x₀ →
        IsDisturbedTrajectoryOn f X T x (fun t ↦ π_filter (x t) (disturbanceBudget ℓ d t)) d →
        ∀ t ∈ Icc 0 T,
          budgetBarrier (leapValue f X D_set F π_fb ℓ) D x₀ 0 * Real.exp (-κ * t) ≤
            budgetBarrier (leapValue f X D_set F π_fb ℓ) D (x t) (disturbanceBudget ℓ d t) ∧
          0 ≤ budgetBarrier (leapValue f X D_set F π_fb ℓ) D (x t) (disturbanceBudget ℓ d t) ∧
          D - disturbanceBudget ℓ d t ≤ leapValue f X D_set F π_fb ℓ (x t) ∧
          0 < leapValue f X D_set F π_fb ℓ (x t) ∧
          x t ∉ F := by
  intro d hd T hT hℓ_cont x hx₀_init hx
  have hmem_nhds : ∀ t ∈ Ico 0 T, Icc 0 T ∈ 𝓝[Ici t] t := fun t ht ↦
    mem_of_superset (inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds ht.2))
      fun s hs ↦ ⟨ht.1.trans hs.1, hs.2.le⟩
  exact leapValue_budgetQP_disturbanceBudgetSafe_of_rightContinuous hℓ hfin hJ_cont hJ_diff_pos
    hflow hfilter hfallback hx₀_safe d hd T hT
    (fun t ht ↦ (hℓ_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t).filter_mono
      (nhdsWithin_le_iff.mpr (hmem_nhds t ht)))
    (fun t ht ↦ (hℓ_cont t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hmem_nhds t ht))
    x hx₀_init hx

/-- **Theorem 4 strict-interior closed-loop safety (zero assumption on $\{H < 0\}$)**
(Section IV, lines 407–431, Eqs. 14–15):
starting in the strict interior $J^{\pi_{\mathrm{fb}}}(x_0) > D$ (so $H(x_0, 0) > 0$),
requiring `IsBudgetQPMinimizer` strictly on $\{H(z, A) \geq 0, A < D\}$ with **no** hypothesis
whatsoever on $\{H(z, A) < 0\}$ already guarantees $H(x_t, A_t) \geq e^{-\kappa t} H(x_0, 0) > 0$
and $x_t \notin \mathcal{F}$ along every trajectory with right-continuous effort profile. -/
theorem leapValue_budgetQP_disturbanceBudgetSafe_of_strict_interior [NormedAddCommGroup U_type]
    {f : E → U_type → D_type → E} {X : Set E} {U : Set U_type} {D_set : Set D_type} {F : Set E}
    {π_nom π_fb : E → U_type} {π_filter : E → ℝ → U_type} {ℓ : D_type → ℝ} {D κ : ℝ} {x₀ : E}
    (hJ_cont : ContinuousOn (leapValue f X D_set F π_fb ℓ) X)
    (hJ_diff_pos : ∀ z ∈ X, 0 < leapValue f X D_set F π_fb ℓ z →
      DifferentiableAt ℝ (leapValue f X D_set F π_fb ℓ) z)
    (hfilter : ∀ z ∈ X, ∀ A < D,
      0 ≤ budgetBarrier (leapValue f X D_set F π_fb ℓ) D z A →
      IsBudgetQPMinimizer f U D_set ℓ (leapValue f X D_set F π_fb ℓ) D κ π_nom z A (π_filter z A))
    (hx₀_X : x₀ ∈ X) (hx₀_gt : D < leapValue f X D_set F π_fb ℓ x₀) :
    ∀ d ∈ admissibleDisturbances D_set ℓ D, ∀ T ≥ 0,
      (∀ t ∈ Ico 0 T, StronglyMeasurableAtFilter (fun s ↦ ℓ (d s)) (𝓝[Ici t] t) volume) →
      (∀ t ∈ Ico 0 T, ContinuousWithinAt (fun s ↦ ℓ (d s)) (Ici t) t) →
      ∀ x : ℝ → E, x 0 = x₀ →
        IsDisturbedTrajectoryOn f X T x (fun t ↦ π_filter (x t) (disturbanceBudget ℓ d t)) d →
        ∀ t ∈ Icc 0 T,
          budgetBarrier (leapValue f X D_set F π_fb ℓ) D x₀ 0 * Real.exp (-κ * t) ≤
            budgetBarrier (leapValue f X D_set F π_fb ℓ) D (x t) (disturbanceBudget ℓ d t) ∧
          0 < budgetBarrier (leapValue f X D_set F π_fb ℓ) D (x t) (disturbanceBudget ℓ d t) ∧
          x t ∉ F := by
  intro d hd T hT hℓ_meas hℓ_rc x hx₀_init hx
  let J := leapValue f X D_set F π_fb ℓ
  let A : ℝ → ℝ := disturbanceBudget ℓ d
  let H : ℝ → ℝ := fun t ↦ budgetBarrier J D (x t) (A t)
  have hd' := mem_admissibleDisturbances_iff.mp hd
  have hℓ_int : IntervalIntegrable (fun s ↦ ℓ (d s)) volume 0 T := hd'.2.1 T hT
  have hJx_cont : ContinuousOn (fun s ↦ J (x s)) (Icc 0 T) :=
    hJ_cont.comp hx.continuousOn fun s hs ↦ hx.mem_domain hs
  have hA_cont : ContinuousOn A (Icc 0 T) :=
    continuousOn_disturbanceBudget_of_integrable hT hℓ_int
  have hH_cont : ContinuousOn H (Icc 0 T) :=
    (hJx_cont.sub continuousOn_const).add hA_cont
  have hH0_pos : 0 < H 0 := by
    dsimp only [H, A]
    rw [hx₀_init, disturbanceBudget_zero, budgetBarrier_zero_budget, shiftedLEAP_apply]
    linarith
  have hH_pos : ∀ t ∈ Icc 0 T, 0 < H t := by
    intro t ht
    by_contra hnot_pos
    let Z : Set ℝ := {s ∈ Icc 0 T | H s ≤ 0}
    have hZ_closed : IsClosed Z := hH_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    let t₁ := sInf Z
    have ht₁_mem : t₁ ∈ Z := hZ_closed.csInf_mem ⟨t, ht, not_lt.mp hnot_pos⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h ↦
      not_lt_of_ge (h ▸ ht₁_mem.2) hH0_pos
    have hpos_before : ∀ s ∈ Ico 0 t₁, 0 < H s := fun s hs ↦ by_contra fun hle ↦
      not_le_of_gt hs.2 (csInf_le ⟨0, fun _ h ↦ h.1.1⟩
        ⟨⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩, not_lt.mp hle⟩)
    have hH_deriv_t₁ : ∀ s ∈ Ico 0 t₁,
        HasDerivWithinAt H
          (fderiv ℝ J (x s) (f (x s) (π_filter (x s) (A s)) (d s)) + ℓ (d s)) (Ici s) s := by
      intro s hs
      have hs_T : s ∈ Ico 0 T := ⟨hs.1, hs.2.trans_le ht₁_mem.1.2⟩
      have hJs_pos : 0 < J (x s) :=
        (pos_of_budgetBarrier_nonneg_of_lt (hpos_before s hs).le (hd'.2.2 s hs.1)).2.2
      have hJ_d := (hJ_diff_pos (x s) (hx.mem_domain (Ico_subset_Icc_self hs_T))
        hJs_pos).hasFDerivAt.comp_hasDerivWithinAt s (hx.hasDerivWithinAt_Ici hs_T)
      have hA_d := hasDerivWithinAt_disturbanceBudget_of_rightContinuous hℓ_int
        (hℓ_meas s hs_T) (hℓ_rc s hs_T) hs_T
      exact (hJ_d.sub_const D).add hA_d
    have hH_ge_t₁ : ∀ s ∈ Ico 0 t₁,
        -κ * H s ≤ fderiv ℝ J (x s) (f (x s) (π_filter (x s) (A s)) (d s)) + ℓ (d s) := by
      intro s hs
      have hs_T : s ∈ Ico 0 T := ⟨hs.1, hs.2.trans_le ht₁_mem.1.2⟩
      have hqp := (mem_budgetQPFeasibleSet_iff.mp
        (hfilter (x s) (hx.mem_domain (Ico_subset_Icc_self hs_T))
          (A s) (hd'.2.2 s hs.1) (hpos_before s hs).le).1).2
      exact hqp (d s) (hd'.1 s hs.1)
    have hHt₁_ge := mul_exp_le_of_neg_mul_le_hasDerivWithinAt_Icc
      (hH_cont.mono (Icc_subset_Icc_right ht₁_mem.1.2)) hH_deriv_t₁ hH_ge_t₁ ⟨ht₁_pos.le, le_rfl⟩
    have hHt₁_pos : 0 < H t₁ :=
      (mul_pos hH0_pos (Real.exp_pos _)).trans_le hHt₁_ge
    exact not_lt_of_ge ht₁_mem.2 hHt₁_pos
  have hx₀_safe : x₀ ∈ leapSafeSet X J D := mem_leapSafeSet_iff.mpr ⟨hx₀_X, hx₀_gt.le⟩
  intro t ht
  have hall := leapValue_budgetQP_preserves_barrier_and_safety_of_rightContinuous hJ_cont
    hJ_diff_pos hx₀_safe hx₀_init hx (fun s hs ↦ hd'.1 s hs.1) hℓ_int hℓ_meas hℓ_rc
    (fun s hs ↦ hd'.2.2 s hs.1)
    (fun s hs _ ↦ (hfilter (x s) (hx.mem_domain (Ico_subset_Icc_self hs))
      (A s) (hd'.2.2 s hs.1) (hH_pos s (Ico_subset_Icc_self hs)).le).1) t ht
  exact ⟨hall.1, hH_pos t ht, hall.2.2.2.2⟩

end Theorem4

/-! ## 3. Control-Affine Quadratic-Effort QP Reduction (Section IV, line 432) -/

section QuadraticEffortReduction

variable {E U_type W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U_type] [NormedSpace ℝ U_type]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- Riesz representative $v_{\mathrm{dist}}(x) = E(x)^\top \nabla J(x) \in W$ of the linear
functional $d \mapsto \nabla J(x)^\top E(x) d$ on a real Hilbert disturbance space `W`. -/
noncomputable def disturbanceGradient (J : E → ℝ) (E_dist : E → (W →L[ℝ] E)) (x : E) : W :=
  (InnerProductSpace.toDual ℝ W).symm ((fderiv ℝ J x).comp (E_dist x))

theorem inner_disturbanceGradient (J : E → ℝ) (E_dist : E → (W →L[ℝ] E)) (x : E) (d : W) :
    ⟪disturbanceGradient J E_dist x, d⟫ = fderiv ℝ J x (E_dist x d) := by
  simp [disturbanceGradient, InnerProductSpace.toDual_symm_apply]

/-- **Control-affine additive-disturbance quadratic-effort completion of squares** (Section IV,
line 432): for $f(x, u, d) = f_0(x) + g(x) u + E(x) d$ and quadratic effort
$\ell(d) = \frac{1}{2} \langle d, R d \rangle$ where $R : W \simeq_L W$ is a symmetric invertible
operator on a real Hilbert disturbance space $W$, with $v = E(x)^\top \nabla J(x)$,
$$\nabla J(x)^\top (f_0(x) + g(x) u + E(x) d) + \tfrac{1}{2} \langle d, R d \rangle
  = \nabla J(x)^\top f_0(x) + \nabla J(x)^\top g(x) u - \tfrac{1}{2} \langle v, R^{-1} v \rangle
    + \tfrac{1}{2} \langle d + R^{-1} v, R (d + R^{-1} v) \rangle.$$ -/
theorem controlAffine_quadraticEffort_completeSquare
    (J : E → ℝ) (f₀ : E → E) (g : E → (U_type →L[ℝ] E)) (E_dist : E → (W →L[ℝ] E))
    (R : W ≃L[ℝ] W) (hR_symm : ∀ w₁ w₂ : W, ⟪R w₁, w₂⟫ = ⟪w₁, R w₂⟫)
    (x : E) (u : U_type) (d : W) :
    let v := disturbanceGradient J E_dist x
    fderiv ℝ J x (f₀ x + g x u + E_dist x d) + (1 / 2 : ℝ) * ⟪d, R d⟫ =
      fderiv ℝ J x (f₀ x) + ((fderiv ℝ J x).comp (g x)) u -
        (1 / 2 : ℝ) * ⟪v, R.symm v⟫ +
        (1 / 2 : ℝ) * ⟪d + R.symm v, R (d + R.symm v)⟫ := by
  intro v
  have hv : fderiv ℝ J x (E_dist x d) = ⟪v, d⟫ := (inner_disturbanceGradient J E_dist x d).symm
  have h1 : fderiv ℝ J x (f₀ x + g x u + E_dist x d) =
      fderiv ℝ J x (f₀ x) + ((fderiv ℝ J x).comp (g x)) u + ⟪v, d⟫ := by
    rw [map_add, fderiv_controlAffine_nominal, hv]
  have hR_apply : R (d + R.symm v) = R d + v := by
    rw [map_add, ContinuousLinearEquiv.apply_symm_apply]
  have hquad : ⟪d + R.symm v, R (d + R.symm v)⟫ =
      ⟪d, R d⟫ + 2 * ⟪v, d⟫ + ⟪v, R.symm v⟫ := by
    rw [hR_apply, inner_add_left, inner_add_right, inner_add_right]
    have hsym1 : ⟪R.symm v, R d⟫ = ⟪v, d⟫ := by
      rw [← hR_symm, ContinuousLinearEquiv.apply_symm_apply]
    have hsym2 : ⟪d, v⟫ = ⟪v, d⟫ := real_inner_comm v d
    have hsym3 : ⟪R.symm v, v⟫ = ⟪v, R.symm v⟫ := real_inner_comm v (R.symm v)
    rw [hsym1, hsym2, hsym3]
    ring
  rw [h1, hquad]
  ring

/-- **Global minimum attainment for quadratic disturbance effort** (Section IV, line 432):
when $R : W \simeq_L W$ is symmetric and positive semidefinite ($\langle w, R w \rangle \geq 0$),
the exact global minimum over all $d \in W$ is attained at $d^\ast = -R^{-1} E(x)^\top \nabla J(x)$
and equals the affine expression
$\nabla J(x)^\top f_0(x) + \nabla J(x)^\top g(x) u - \frac{1}{2} \langle v, R^{-1} v \rangle$. -/
theorem controlAffine_quadraticEffort_min_attained
    (J : E → ℝ) (f₀ : E → E) (g : E → (U_type →L[ℝ] E)) (E_dist : E → (W →L[ℝ] E))
    (R : W ≃L[ℝ] W) (hR_symm : ∀ w₁ w₂ : W, ⟪R w₁, w₂⟫ = ⟪w₁, R w₂⟫)
    (hR_pos : ∀ w : W, 0 ≤ ⟪w, R w⟫) (x : E) (u : U_type) :
    let v := disturbanceGradient J E_dist x
    (∀ d : W,
      fderiv ℝ J x (f₀ x) + ((fderiv ℝ J x).comp (g x)) u - (1 / 2 : ℝ) * ⟪v, R.symm v⟫ ≤
        fderiv ℝ J x (f₀ x + g x u + E_dist x d) + (1 / 2 : ℝ) * ⟪d, R d⟫) ∧
    (let dStar := -(R.symm v)
     fderiv ℝ J x (f₀ x + g x u + E_dist x dStar) + (1 / 2 : ℝ) * ⟪dStar, R dStar⟫ =
       fderiv ℝ J x (f₀ x) + ((fderiv ℝ J x).comp (g x)) u - (1 / 2 : ℝ) * ⟪v, R.symm v⟫) := by
  intro v
  refine ⟨fun d ↦ ?_, ?_⟩
  · rw [controlAffine_quadraticEffort_completeSquare J f₀ g E_dist R hR_symm x u d]
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * ⟪d + R.symm v, R (d + R.symm v)⟫ :=
      mul_nonneg (by norm_num) (hR_pos _)
    linarith
  · dsimp only
    rw [controlAffine_quadraticEffort_completeSquare J f₀ g E_dist R hR_symm x u (-(R.symm v)),
      neg_add_cancel, map_zero, inner_zero_right]
    ring

/-- **Exact closed-form evaluation of `budgetDirectionalInf`** for control-affine systems with
additive disturbances and quadratic effort $\ell(d) = \frac{1}{2} \langle d, R d \rangle$ on
$\mathcal{D} = W$ (Section IV, line 432). -/
theorem budgetDirectionalInf_controlAffine_quadraticEffort
    (J : E → ℝ) (f₀ : E → E) (g : E → (U_type →L[ℝ] E)) (E_dist : E → (W →L[ℝ] E))
    (R : W ≃L[ℝ] W) (hR_symm : ∀ w₁ w₂ : W, ⟪R w₁, w₂⟫ = ⟪w₁, R w₂⟫)
    (hR_pos : ∀ w : W, 0 ≤ ⟪w, R w⟫) (x : E) (u : U_type) :
    let v := disturbanceGradient J E_dist x
    budgetDirectionalInf (fun z u' d' ↦ f₀ z + g z u' + E_dist z d') univ
        (fun d' ↦ (1 / 2 : ℝ) * ⟪d', R d'⟫) J x u =
      ((fderiv ℝ J x (f₀ x) + ((fderiv ℝ J x).comp (g x)) u -
        (1 / 2 : ℝ) * ⟪v, R.symm v⟫ : ℝ) : EReal) := by
  intro v
  obtain ⟨hle, hatt⟩ :=
    controlAffine_quadraticEffort_min_attained J f₀ g E_dist R hR_symm hR_pos x u
  refine le_antisymm ?_ ?_
  · rw [budgetDirectionalInf_def]
    refine (iInf_le_of_le (-(R.symm v)) (iInf_le _ (mem_univ _))).trans ?_
    exact le_of_eq (congrArg ((↑) : ℝ → EReal) hatt)
  · rw [coe_le_budgetDirectionalInf_iff]
    exact fun d _ ↦ hle d

/-- **Exact linear-in-$u$ characterization of `budgetQPFeasibleSet`** (Section IV, line 432):
for control-affine dynamics $f(x, u, d) = f_0(x) + g(x) u + E(x) d$, quadratic effort
$\ell(d) = \frac{1}{2} \langle d, R d \rangle$ ($R \succ 0$), and $\mathcal{D} = W$, the
disturbance-budget constraint (14) reduces to a single linear inequality in $u$, yielding a
quadratic program whenever $\mathcal{U}$ is a polytope. -/
theorem mem_budgetQPFeasibleSet_controlAffine_quadraticEffort_iff
    (J : E → ℝ) (f₀ : E → E) (g : E → (U_type →L[ℝ] E)) (E_dist : E → (W →L[ℝ] E))
    (R : W ≃L[ℝ] W) (hR_symm : ∀ w₁ w₂ : W, ⟪R w₁, w₂⟫ = ⟪w₁, R w₂⟫)
    (hR_pos : ∀ w : W, 0 ≤ ⟪w, R w⟫)
    (U : Set U_type) (D κ : ℝ) (x : E) (A : ℝ) (u : U_type) :
    let v := disturbanceGradient J E_dist x
    u ∈ budgetQPFeasibleSet (fun z u' d' ↦ f₀ z + g z u' + E_dist z d') U univ
        (fun d' ↦ (1 / 2 : ℝ) * ⟪d', R d'⟫) J D κ x A ↔
      u ∈ U ∧
        -κ * budgetBarrier J D x A + (1 / 2 : ℝ) * ⟪v, R.symm v⟫ - fderiv ℝ J x (f₀ x) ≤
          ((fderiv ℝ J x).comp (g x)) u := by
  intro v
  rw [budgetQPFeasibleSet_def, Set.mem_sep_iff,
    budgetDirectionalInf_controlAffine_quadraticEffort J f₀ g E_dist R hR_symm hR_pos x u,
    EReal.coe_le_coe_iff]
  constructor <;> rintro ⟨huU, h⟩ <;> exact ⟨huU, by linarith⟩

/-- Continuous linear equivalence on `EuclideanSpace ℝ (Fin n_d)` induced by a symmetric
positive-definite real matrix $R \succ 0$ (`R.PosDef`). -/
noncomputable def posDefMatrixCLE {n_d : ℕ} (R : Matrix (Fin n_d) (Fin n_d) ℝ) (hR : R.PosDef) :
    EuclideanSpace ℝ (Fin n_d) ≃L[ℝ] EuclideanSpace ℝ (Fin n_d) :=
  let toLin : EuclideanSpace ℝ (Fin n_d) →ₗ[ℝ] EuclideanSpace ℝ (Fin n_d) :=
    (EuclideanSpace.equiv (Fin n_d) ℝ).symm.toLinearMap.comp
      ((Matrix.toLin' R).comp (EuclideanSpace.equiv (Fin n_d) ℝ).toLinearMap)
  let invLin : EuclideanSpace ℝ (Fin n_d) →ₗ[ℝ] EuclideanSpace ℝ (Fin n_d) :=
    (EuclideanSpace.equiv (Fin n_d) ℝ).symm.toLinearMap.comp
      ((Matrix.toLin' R⁻¹).comp (EuclideanSpace.equiv (Fin n_d) ℝ).toLinearMap)
  LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := toLin
      invFun := invLin
      left_inv := fun w ↦ by
        ext i
        change (R⁻¹.mulVec (R.mulVec w.ofLp)) i = w.ofLp i
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul R hR.det_pos.ne'.isUnit,
          Matrix.one_mulVec]
      right_inv := fun w ↦ by
        ext i
        change (R.mulVec (R⁻¹.mulVec w.ofLp)) i = w.ofLp i
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv R hR.det_pos.ne'.isUnit,
          Matrix.one_mulVec] }

private theorem posDefMatrixCLE_inner {n_d : ℕ} (R : Matrix (Fin n_d) (Fin n_d) ℝ)
    (hR : R.PosDef) (w₁ w₂ : EuclideanSpace ℝ (Fin n_d)) :
    ⟪w₁, posDefMatrixCLE R hR w₂⟫ = dotProduct w₁.ofLp (R.mulVec w₂.ofLp) := by
  rw [PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  change (R.mulVec w₂.ofLp) i * w₁.ofLp i = w₁.ofLp i * (R.mulVec w₂.ofLp) i
  ring

private theorem posDefMatrixCLE_symm_inner {n_d : ℕ} (R : Matrix (Fin n_d) (Fin n_d) ℝ)
    (hR : R.PosDef) (w₁ w₂ : EuclideanSpace ℝ (Fin n_d)) :
    ⟪posDefMatrixCLE R hR w₁, w₂⟫ = ⟪w₁, posDefMatrixCLE R hR w₂⟫ := by
  have hRt : R.transpose = R := by
    ext i j
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hR.isHermitian.eq i) j
  rw [real_inner_comm, posDefMatrixCLE_inner, posDefMatrixCLE_inner, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hRt, dotProduct_comm]

private theorem posDefMatrixCLE_nonneg {n_d : ℕ} (R : Matrix (Fin n_d) (Fin n_d) ℝ)
    (hR : R.PosDef) (w : EuclideanSpace ℝ (Fin n_d)) :
    0 ≤ ⟪w, posDefMatrixCLE R hR w⟫ := by
  rw [posDefMatrixCLE_inner]
  simpa [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg w.ofLp

/-- **Finite-dimensional Euclidean matrix corollary** (Section IV, line 432):
for $W = \mathbb{R}^{n_d}$ (`EuclideanSpace ℝ (Fin n_d)`), control-affine dynamics
$f(x, u, d) = f_0(x) + g(x) u + E(x) d$, and quadratic effort
$\ell(d) = \frac{1}{2} d^\top R d$ with $R \in \mathbb{R}^{n_d \times n_d}$ symmetric
positive-definite (`R.PosDef`), `budgetDirectionalInf` evaluates in closed form to an affine
function of $u$. -/
theorem budgetDirectionalInf_controlAffine_matrixPosDef {n_d : ℕ}
    (J : E → ℝ) (f₀ : E → E) (g : E → (U_type →L[ℝ] E))
    (E_dist : E → (EuclideanSpace ℝ (Fin n_d) →L[ℝ] E))
    (R : Matrix (Fin n_d) (Fin n_d) ℝ) (hR : R.PosDef) (x : E) (u : U_type) :
    let v := disturbanceGradient J E_dist x
    budgetDirectionalInf (fun z u' d' ↦ f₀ z + g z u' + E_dist z d') univ
        (fun d' ↦ (1 / 2 : ℝ) * dotProduct d'.ofLp (R.mulVec d'.ofLp)) J x u =
      ((fderiv ℝ J x (f₀ x) + ((fderiv ℝ J x).comp (g x)) u -
        (1 / 2 : ℝ) * dotProduct v.ofLp (R⁻¹.mulVec v.ofLp) : ℝ) : EReal) := by
  intro v
  have hℓ_eq : (fun d' : EuclideanSpace ℝ (Fin n_d) ↦
      (1 / 2 : ℝ) * dotProduct d'.ofLp (R.mulVec d'.ofLp)) =
      fun d' ↦ (1 / 2 : ℝ) * ⟪d', posDefMatrixCLE R hR d'⟫ := by
    ext d'; rw [posDefMatrixCLE_inner]
  rw [hℓ_eq, budgetDirectionalInf_controlAffine_quadraticEffort J f₀ g E_dist
    (posDefMatrixCLE R hR) (posDefMatrixCLE_symm_inner R hR) (posDefMatrixCLE_nonneg R hR) x u]
  congr 1
  have hinv_inner :
      ⟪v, (posDefMatrixCLE R hR).symm v⟫ = dotProduct v.ofLp (R⁻¹.mulVec v.ofLp) := by
    rw [PiLp.inner_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    change (R⁻¹.mulVec v.ofLp) i * v.ofLp i = v.ofLp i * (R⁻¹.mulVec v.ofLp) i
    ring
  rw [hinv_inner]

/-- **Linear-in-$u$ characterization of `budgetQPFeasibleSet` for positive-definite matrix
$R \succ 0$ on $\mathbb{R}^{n_d}$** (Section IV, line 432). -/
theorem mem_budgetQPFeasibleSet_controlAffine_matrixPosDef_iff {n_d : ℕ}
    (J : E → ℝ) (f₀ : E → E) (g : E → (U_type →L[ℝ] E))
    (E_dist : E → (EuclideanSpace ℝ (Fin n_d) →L[ℝ] E))
    (R : Matrix (Fin n_d) (Fin n_d) ℝ) (hR : R.PosDef)
    (U : Set U_type) (D κ : ℝ) (x : E) (A : ℝ) (u : U_type) :
    let v := disturbanceGradient J E_dist x
    u ∈ budgetQPFeasibleSet (fun z u' d' ↦ f₀ z + g z u' + E_dist z d') U univ
        (fun d' ↦ (1 / 2 : ℝ) * dotProduct d'.ofLp (R.mulVec d'.ofLp)) J D κ x A ↔
      u ∈ U ∧
        -κ * budgetBarrier J D x A + (1 / 2 : ℝ) * dotProduct v.ofLp (R⁻¹.mulVec v.ofLp) -
            fderiv ℝ J x (f₀ x) ≤
          ((fderiv ℝ J x).comp (g x)) u := by
  intro v
  rw [budgetQPFeasibleSet_def, Set.mem_sep_iff,
    budgetDirectionalInf_controlAffine_matrixPosDef J f₀ g E_dist R hR x u,
    EReal.coe_le_coe_iff]
  constructor <;> rintro ⟨huU, h⟩ <;> exact ⟨huU, by linarith⟩

end QuadraticEffortReduction

end Papers.arxiv_2609_28364
