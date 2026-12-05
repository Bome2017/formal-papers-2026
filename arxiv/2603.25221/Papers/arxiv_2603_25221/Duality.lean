module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tan-Hau Nguyen, Thu-Le Tran, Kien Trung
   Nguyen, "Gap Safe Screening Rules for Fast Training of Robust Support Vector Machines under
   Feature Noise", arXiv:2603.25221 (v1), https://arxiv.org/abs/2603.25221. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SecondOrderCone
public import Papers.arxiv_2603_25221.Primal

import PaperLib.Optimization.Minimax.SionMinimax

/-!
# SOCP Reformulation, Lagrangian Duality, Slater's Condition, and KKT Conditions

This module formalizes Section 3 of Tan-Hau Nguyen, Thu-Le Tran, and
Kien Trung Nguyen, *Gap Safe Screening Rules for Fast Training of Robust Support Vector Machines
under Feature Noise* (`arXiv:2603.25221v1`):

1. **Second-order cone program (SOCP) reformulation**: `IsSocpFeasible`, `socpObj`,
   `norm_le_iff_mem_secondOrderCone`, and exact equivalence with the unconstrained R-SVM primal
   (`robustSvmObj_le_socpObj_of_isSocpFeasible`, `isSocpOptimal_iff`).
2. **Lagrangian, dual vectors, and primal stationarity**: `dualVec`, `dualRadiusSum`,
   `lagrangian`, `primalWeightOfDual`, and closed-form minimization of the $w$-subproblem
   (`phiObj_primalWeightOfDual_eq`, `isMinOn_phiObj_iff`).
3. **Closed-form R-SVM dual and dual attainment**: `dualBox`, `dualObj`,
   `dualObj_eq_lagrangian_stationary`, and `exists_isMaxOn_dualObj`.
4. **Weak duality, Slater's condition, strong duality, and KKT characterization**:
   `weak_duality_socp`, `weak_duality_primal`, `exists_slaterPoint`,
   `strong_duality_of_isMinOn`, `IsKktTuple`, `isKktTuple_imp_optimal`, and
   `isKktTuple_of_zero_duality_gap`.

## Main declarations

- `Papers.arxiv_2603_25221.IsSocpFeasible`, `Papers.arxiv_2603_25221.socpObj`,
  `Papers.arxiv_2603_25221.norm_le_iff_mem_secondOrderCone`,
  `Papers.arxiv_2603_25221.isSocpOptimal_iff`.
- `Papers.arxiv_2603_25221.dualVec`, `Papers.arxiv_2603_25221.dualRadiusSum`,
  `Papers.arxiv_2603_25221.lagrangian`, `Papers.arxiv_2603_25221.primalWeightOfDual`.
- `Papers.arxiv_2603_25221.dualBox`, `Papers.arxiv_2603_25221.dualObj`,
  `Papers.arxiv_2603_25221.exists_isMaxOn_dualObj`.
- `Papers.arxiv_2603_25221.weak_duality_socp`, `Papers.arxiv_2603_25221.weak_duality_primal`,
  `Papers.arxiv_2603_25221.exists_slaterPoint`,
  `Papers.arxiv_2603_25221.strong_duality_of_isMinOn`,
  `Papers.arxiv_2603_25221.IsKktTuple`, `Papers.arxiv_2603_25221.isKktTuple_imp_optimal`,
  `Papers.arxiv_2603_25221.isKktTuple_of_zero_duality_gap`.

## Source correspondence

From `doc2-main.tex` (`arXiv:2603.25221v1`, Section 3,
):

- : `IsSocpFeasible`, `socpObj`, `isSocpOptimal_iff`.
- , , : `lagrangian`, `dualVec`,
  `dualRadiusSum`, `lagrangian_eq_expanded`.
- , , ,
  , : `primalWeightOfDual`, `isMinOn_phiObj_iff`.
- , , : `dualBox`,
  `dualObj`, `phiObj_primalWeightOfDual_eq`, `exists_isMaxOn_dualObj`.
- : `weak_duality_socp`, `weak_duality_primal`.
- Section 3.3 Slater's condition: `exists_slaterPoint`.
- , , :
  `IsKktTuple`, `isKktTuple_imp_optimal`, `isKktTuple_of_zero_duality_gap`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_25221

open Set
open scoped BigOperators InnerProductSpace

section SecondOrderConeBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Second-order cone constraint $\|w\| \le t$ expressed via `ProperCone.secondOrderCone E`. -/
theorem norm_le_iff_mem_secondOrderCone (w : E) (t : ℝ) :
    ‖w‖ ≤ t ↔ (WithLp.toLp 2 (t, w)) ∈ ProperCone.secondOrderCone E :=
  (ProperCone.mem_secondOrderCone_iff (z := WithLp.toLp 2 (t, w))).symm

end SecondOrderConeBridge

section SocpObjective

variable {E : Type*} [NormedAddCommGroup E]

/-- Primal SOCP objective $\frac{1}{2}\|w\|^2 + C \sum_{i \in \iota} \xi_i$. -/
noncomputable def socpObj {ι : Type*} [Fintype ι] (C : ℝ) (w : E) (ξ : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖w‖ ^ 2 + C * ∑ i : ι, ξ i

/-- Definitional unfolding of `socpObj`. -/
theorem socpObj_def {ι : Type*} [Fintype ι] (C : ℝ) (w : E) (ξ : ι → ℝ) :
    socpObj C w ξ = (1 / 2 : ℝ) * ‖w‖ ^ 2 + C * ∑ i : ι, ξ i := rfl

end SocpObjective

section SocpFormulation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Feasibility of a primal triple $(w, \xi, t)$ for the R-SVM second-order cone program. -/
def IsSocpFeasible {ι : Type*} (x : ι → E) (y ρ : ι → ℝ) (w : E) (ξ : ι → ℝ) (t : ℝ) : Prop :=
  (∀ i, 1 - y i * linearScore w (x i) + ρ i * t - ξ i ≤ 0) ∧
    (∀ i, 0 ≤ ξ i) ∧ ‖w‖ ≤ t ∧ 0 ≤ t

/-- Definitional unfolding of `IsSocpFeasible`. -/
theorem isSocpFeasible_def {ι : Type*} (x : ι → E) (y ρ : ι → ℝ) (w : E) (ξ : ι → ℝ) (t : ℝ) :
    IsSocpFeasible x y ρ w ξ t ↔
      (∀ i, 1 - y i * linearScore w (x i) + ρ i * t - ξ i ≤ 0) ∧
        (∀ i, 0 ≤ ξ i) ∧ ‖w‖ ≤ t ∧ 0 ≤ t := Iff.rfl

/-- Any SOCP-feasible triple $(w, \xi, t)$ upper-bounds the unconstrained R-SVM objective
$\mathcal{P}(w)$. -/
theorem robustSvmObj_le_socpObj_of_isSocpFeasible {ι : Type*} [Fintype ι] {C : ℝ} (hC : 0 ≤ C)
    {x : ι → E} {y ρ : ι → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) (hρ : ∀ i, 0 ≤ ρ i)
    {w : E} {ξ : ι → ℝ} {t : ℝ} (hf : IsSocpFeasible x y ρ w ξ t) :
    robustSvmObj C x y ρ w ≤ socpObj C w ξ := by
  rw [robustSvmObj_eq_closedForm C hy hρ w, socpObj_def]
  have hsum :
      ∑ i : ι, hingeLoss (1 - y i * linearScore w (x i) + ρ i * ‖w‖) ≤ ∑ i : ι, ξ i := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hingeLoss_apply]
    refine max_le ?_ (hf.2.1 i)
    have h1 := hf.1 i
    have h2 : ρ i * ‖w‖ ≤ ρ i * t := mul_le_mul_of_nonneg_left hf.2.2.1 (hρ i)
    linarith
  nlinarith

/-- Canonical SOCP lifting of any weight vector $w \in E$ via $t = \|w\|$ and
$\xi_i = [1 - y_i \langle w, \tilde{x}_i \rangle + \rho_i \|w\|]_+$. -/
theorem isSocpFeasible_canonical {ι : Type*} (x : ι → E) (y ρ : ι → ℝ) (w : E) :
    IsSocpFeasible x y ρ w
      (fun i ↦ hingeLoss (1 - y i * linearScore w (x i) + ρ i * ‖w‖)) ‖w‖ := by
  refine ⟨fun i ↦ ?_, fun i ↦ hingeLoss_nonneg _, le_rfl, norm_nonneg w⟩
  dsimp only
  have hle := le_max_left (1 - y i * linearScore w (x i) + ρ i * ‖w‖) 0
  rw [hingeLoss_apply]
  linarith

/-- The canonical SOCP lifting achieves the exact unconstrained R-SVM objective value. -/
theorem socpObj_canonical_eq_robustSvmObj {ι : Type*} [Fintype ι] (C : ℝ) {x : ι → E}
    {y ρ : ι → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) (hρ : ∀ i, 0 ≤ ρ i) (w : E) :
    socpObj C w (fun i ↦ hingeLoss (1 - y i * linearScore w (x i) + ρ i * ‖w‖)) =
      robustSvmObj C x y ρ w := by
  rw [socpObj_def, robustSvmObj_eq_closedForm C hy hρ w]

/-- Optimality predicate for the SOCP formulation. -/
def IsSocpOptimal {ι : Type*} [Fintype ι] (C : ℝ) (x : ι → E) (y ρ : ι → ℝ)
    (wStar : E) (ξStar : ι → ℝ) (tStar : ℝ) : Prop :=
  IsSocpFeasible x y ρ wStar ξStar tStar ∧
    ∀ w ξ t, IsSocpFeasible x y ρ w ξ t → socpObj C wStar ξStar ≤ socpObj C w ξ

/-- Equivalence between SOCP optimality and unconstrained R-SVM primal optimality. -/
theorem isSocpOptimal_iff {ι : Type*} [Fintype ι] {C : ℝ} (hC : 0 ≤ C) {x : ι → E}
    {y ρ : ι → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) (hρ : ∀ i, 0 ≤ ρ i)
    {wStar : E} {ξStar : ι → ℝ} {tStar : ℝ} :
    IsSocpOptimal C x y ρ wStar ξStar tStar ↔
      IsSocpFeasible x y ρ wStar ξStar tStar ∧
        IsMinOn (robustSvmObj C x y ρ) univ wStar ∧
        socpObj C wStar ξStar = robustSvmObj C x y ρ wStar := by
  constructor
  · rintro ⟨hf, hopt⟩
    have hcanon := hopt wStar _ ‖wStar‖ (isSocpFeasible_canonical x y ρ wStar)
    rw [socpObj_canonical_eq_robustSvmObj C hy hρ wStar] at hcanon
    have hle := robustSvmObj_le_socpObj_of_isSocpFeasible hC hy hρ hf
    have heq : socpObj C wStar ξStar = robustSvmObj C x y ρ wStar := le_antisymm hcanon hle
    refine ⟨hf, fun w _ ↦ ?_, heq⟩
    change robustSvmObj C x y ρ wStar ≤ robustSvmObj C x y ρ w
    rw [← heq, ← socpObj_canonical_eq_robustSvmObj C hy hρ w]
    exact hopt w _ ‖w‖ (isSocpFeasible_canonical x y ρ w)
  · rintro ⟨hf, hmin, heq⟩
    refine ⟨hf, fun w ξ t hft ↦ ?_⟩
    calc
      socpObj C wStar ξStar = robustSvmObj C x y ρ wStar := heq
      _ ≤ robustSvmObj C x y ρ w := hmin (mem_univ w)
      _ ≤ socpObj C w ξ := robustSvmObj_le_socpObj_of_isSocpFeasible hC hy hρ hft

/-- **Slater's condition** (Section 3.3): when $\rho_i \ge 0$, the triple
$\bar{w} = 0$, $\bar{t} = 1$, $\bar{\xi}_i = 2 + \rho_i$ strictly satisfies every constraint
of the SOCP. -/
theorem exists_slaterPoint {ι : Type*} {x : ι → E} {y ρ : ι → ℝ} (hρ : ∀ i, 0 ≤ ρ i) :
    ∃ (w : E) (ξ : ι → ℝ) (t : ℝ),
      (∀ i, 1 - y i * linearScore w (x i) + ρ i * t - ξ i < 0) ∧
        (∀ i, 0 < ξ i) ∧ ‖w‖ < t ∧ 0 < t := by
  refine ⟨0, fun i ↦ 2 + ρ i, 1, fun i ↦ ?_, fun i ↦ ?_, ?_, zero_lt_one⟩
  · simp only [linearScore_apply, inner_zero_left, mul_zero, sub_zero, mul_one]
    linarith
  · linarith [hρ i]
  · simp

end SocpFormulation

section LagrangianAndDual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Dual aggregate weight vector $d(\alpha) = \sum_{i \in \iota} \alpha_i y_i \tilde{x}_i$. -/
def dualVec {ι : Type*} [Fintype ι] (x : ι → E) (y α : ι → ℝ) : E :=
  ∑ i : ι, (α i * y i) • x i

/-- Definitional unfolding of `dualVec`. -/
theorem dualVec_def {ι : Type*} [Fintype ι] (x : ι → E) (y α : ι → ℝ) :
    dualVec x y α = ∑ i : ι, (α i * y i) • x i := rfl

/-- Dual aggregate uncertainty radius $s(\alpha) = \sum_{i \in \iota} \alpha_i \rho_i$. -/
def dualRadiusSum {ι : Type*} [Fintype ι] (ρ α : ι → ℝ) : ℝ :=
  ∑ i : ι, α i * ρ i

/-- Definitional unfolding of `dualRadiusSum`. -/
theorem dualRadiusSum_def {ι : Type*} [Fintype ι] (ρ α : ι → ℝ) :
    dualRadiusSum ρ α = ∑ i : ι, α i * ρ i := rfl

/-- Nonnegativity of `dualRadiusSum` when $\alpha_i \ge 0$ and $\rho_i \ge 0$. -/
theorem dualRadiusSum_nonneg {ι : Type*} [Fintype ι] {ρ α : ι → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hρ : ∀ i, 0 ≤ ρ i) :
    0 ≤ dualRadiusSum ρ α :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hα i) (hρ i)

/-- Lagrangian function of the R-SVM SOCP:
$\mathcal{L}(w, \xi, t; \alpha, \mu, \gamma) = \frac{1}{2}\|w\|^2 - \langle d, w \rangle +
\gamma \|w\| + t(s - \gamma) + \sum_i \xi_i (C - \alpha_i - \mu_i) + \sum_i \alpha_i$. -/
noncomputable def lagrangian {ι : Type*} [Fintype ι] (C : ℝ) (x : ι → E) (y ρ : ι → ℝ)
    (w : E) (ξ : ι → ℝ) (t : ℝ) (α μ : ι → ℝ) (γ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖w‖ ^ 2 - linearScore (dualVec x y α) w + γ * ‖w‖ +
    t * (dualRadiusSum ρ α - γ) + ∑ i : ι, ξ i * (C - α i - μ i) + ∑ i : ι, α i

/-- Definitional unfolding of `lagrangian`. -/
theorem lagrangian_def {ι : Type*} [Fintype ι] (C : ℝ) (x : ι → E) (y ρ : ι → ℝ)
    (w : E) (ξ : ι → ℝ) (t : ℝ) (α μ : ι → ℝ) (γ : ℝ) :
    lagrangian C x y ρ w ξ t α μ γ =
      (1 / 2 : ℝ) * ‖w‖ ^ 2 - linearScore (dualVec x y α) w + γ * ‖w‖ +
        t * (dualRadiusSum ρ α - γ) + ∑ i : ι, ξ i * (C - α i - μ i) + ∑ i : ι, α i := rfl

/-- Exact algebraic equivalence between `lagrangian` and the constraint
multiplier form of . -/
theorem lagrangian_eq_expanded {ι : Type*} [Fintype ι] (C : ℝ) (x : ι → E) (y ρ : ι → ℝ)
    (w : E) (ξ : ι → ℝ) (t : ℝ) (α μ : ι → ℝ) (γ : ℝ) :
    lagrangian C x y ρ w ξ t α μ γ =
      socpObj C w ξ +
        ∑ i : ι, α i * (1 - y i * linearScore w (x i) + ρ i * t - ξ i) -
        ∑ i : ι, μ i * ξ i + γ * (‖w‖ - t) := by
  rw [lagrangian_def, socpObj_def, dualVec_def, dualRadiusSum_def, linearScore_apply, sum_inner]
  have hinner :
      ∑ i : ι, ⟪(α i * y i) • x i, w⟫_ℝ = ∑ i : ι, α i * (y i * linearScore w (x i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left, real_inner_comm, linearScore_apply]
    ring
  rw [hinner]
  have htsum : t * ∑ i : ι, α i * ρ i = ∑ i : ι, α i * (ρ i * t) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hcsum : C * ∑ i : ι, ξ i = ∑ i : ι, C * ξ i := Finset.mul_sum Finset.univ ξ C
  have hmul : t * (∑ i : ι, α i * ρ i - γ) = t * ∑ i : ι, α i * ρ i - t * γ := by ring
  rw [hmul, htsum, hcsum]
  have hzero :
      ∑ i : ι,
        ((-(α i * (y i * linearScore w (x i))) + α i * (ρ i * t) +
            ξ i * (C - α i - μ i) + α i) -
          (C * ξ i + α i * (1 - y i * linearScore w (x i) + ρ i * t - ξ i) -
            μ i * ξ i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ by ring
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_neg_distrib] at hzero
  have hγ : γ * (‖w‖ - t) = γ * ‖w‖ - t * γ := by ring
  rw [hγ]
  linarith

/-- Dual-to-primal weight recovery map:
$w(\alpha) = 0$ if $\|d(\alpha)\| \le s(\alpha)$ and
$w(\alpha) = (1 - s(\alpha)/\|d(\alpha)\|) d(\alpha)$ if $\|d(\alpha)\| > s(\alpha)$. -/
noncomputable def primalWeightOfDual {ι : Type*} [Fintype ι] (x : ι → E) (y ρ α : ι → ℝ) : E :=
  if ‖dualVec x y α‖ ≤ dualRadiusSum ρ α then 0
  else (1 - dualRadiusSum ρ α / ‖dualVec x y α‖) • dualVec x y α

/-- Definitional unfolding of `primalWeightOfDual`. -/
theorem primalWeightOfDual_def {ι : Type*} [Fintype ι] (x : ι → E) (y ρ α : ι → ℝ) :
    primalWeightOfDual x y ρ α =
      if ‖dualVec x y α‖ ≤ dualRadiusSum ρ α then 0
      else (1 - dualRadiusSum ρ α / ‖dualVec x y α‖) • dualVec x y α := rfl

/-- Primal $w$-subproblem objective $\Phi(w) = \frac{1}{2}\|w\|^2 - \langle d, w \rangle +
s\|w\|$. -/
noncomputable def phiObj {ι : Type*} [Fintype ι] (x : ι → E) (y ρ α : ι → ℝ) (w : E) : ℝ :=
  (1 / 2 : ℝ) * ‖w‖ ^ 2 - linearScore (dualVec x y α) w + dualRadiusSum ρ α * ‖w‖

/-- Definitional unfolding of `phiObj`. -/
theorem phiObj_def {ι : Type*} [Fintype ι] (x : ι → E) (y ρ α : ι → ℝ) (w : E) :
    phiObj x y ρ α w =
      (1 / 2 : ℝ) * ‖w‖ ^ 2 - linearScore (dualVec x y α) w + dualRadiusSum ρ α * ‖w‖ := rfl

/-- Evaluation of `phiObj` at `primalWeightOfDual` equals
$-\frac{1}{2}[\|d(\alpha)\| - s(\alpha)]_+^2$. -/
theorem phiObj_primalWeightOfDual_eq {ι : Type*} [Fintype ι] (x : ι → E) (y ρ α : ι → ℝ)
    (hs : 0 ≤ dualRadiusSum ρ α) :
    phiObj x y ρ α (primalWeightOfDual x y ρ α) =
      -(1 / 2 : ℝ) * hingeLoss (‖dualVec x y α‖ - dualRadiusSum ρ α) ^ 2 := by
  rw [phiObj_def, primalWeightOfDual_def, hingeLoss_apply]
  set d := dualVec x y α
  set s := dualRadiusSum ρ α
  split_ifs with hle
  · have hsub : max (‖d‖ - s) 0 = 0 := max_eq_right (sub_nonpos.mpr hle)
    simp [hsub]
  · push Not at hle
    have hdpos : 0 < ‖d‖ := lt_of_le_of_lt hs hle
    have hcoeff : 0 < 1 - s / ‖d‖ := by
      rw [sub_pos, div_lt_one hdpos]
      exact hle
    have hnorm : ‖(1 - s / ‖d‖) • d‖ = ‖d‖ - s := by
      rw [norm_smul, Real.norm_of_nonneg hcoeff.le]
      field_simp [hdpos.ne']
    have hinner : linearScore d ((1 - s / ‖d‖) • d) = (1 - s / ‖d‖) * ‖d‖ ^ 2 := by
      rw [linearScore_apply, inner_smul_right, real_inner_self_eq_norm_sq]
    have hmax : max (‖d‖ - s) 0 = ‖d‖ - s := max_eq_left (sub_nonneg.mpr hle.le)
    rw [hnorm, hinner, hmax]
    field_simp [hdpos.ne']
    ring

/-- Global optimality characterization for the $w$-subproblem $\Phi(w)$: for $s(\alpha) \ge 0$,
`primalWeightOfDual` is the unique global minimizer of `phiObj`. -/
theorem isMinOn_phiObj_iff {ι : Type*} [Fintype ι] (x : ι → E) (y ρ α : ι → ℝ)
    (hs : 0 ≤ dualRadiusSum ρ α) (w : E) :
    IsMinOn (phiObj x y ρ α) univ w ↔ w = primalWeightOfDual x y ρ α := by
  set d := dualVec x y α
  set s := dualRadiusSum ρ α
  have hquad : ∀ v : E,
      -(1 / 2 : ℝ) * hingeLoss (‖d‖ - s) ^ 2 + (1 / 2 : ℝ) * ‖v - primalWeightOfDual x y ρ α‖ ^ 2 ≤
        phiObj x y ρ α v := by
    intro v
    rw [phiObj_def, primalWeightOfDual_def, hingeLoss_apply, linearScore_apply]
    split_ifs with hle
    · have hsub : max (‖d‖ - s) 0 = 0 := max_eq_right (sub_nonpos.mpr hle)
      have hcs : ⟪d, v⟫_ℝ ≤ ‖d‖ * ‖v‖ := real_inner_le_norm d v
      have h1 : ‖d‖ * ‖v‖ ≤ s * ‖v‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg v)
      simp only [hsub, sub_zero]
      nlinarith
    · push Not at hle
      have hdpos : 0 < ‖d‖ := lt_of_le_of_lt hs hle
      have hmax : max (‖d‖ - s) 0 = ‖d‖ - s := max_eq_left (sub_nonneg.mpr hle.le)
      rw [hmax]
      let c := 1 - s / ‖d‖
      have hc : 0 < c := by
        dsimp [c]
        rw [sub_pos, div_lt_one hdpos]
        exact hle
      have hcs : ⟪d, v⟫_ℝ ≤ ‖d‖ * ‖v‖ := real_inner_le_norm d v
      have hexp :
          ‖v - c • d‖ ^ 2 = ‖v‖ ^ 2 - 2 * c * ⟪d, v⟫_ℝ + c ^ 2 * ‖d‖ ^ 2 := by
        rw [norm_sub_sq_real, real_inner_comm, inner_smul_left, norm_smul,
          Real.norm_of_nonneg hc.le]
        simp only [conj_trivial]
        ring
      rw [hexp]
      have hcd : c * ‖d‖ = ‖d‖ - s := by
        dsimp [c]
        field_simp [hdpos.ne']
      have h1 : c * ⟪d, v⟫_ℝ ≤ c * (‖d‖ * ‖v‖) := mul_le_mul_of_nonneg_left hcs hc.le
      have h2 : 0 ≤ (‖v‖ - (‖d‖ - s)) ^ 2 := sq_nonneg _
      have h3 : c ^ 2 * ‖d‖ ^ 2 = (‖d‖ - s) ^ 2 := by
        calc
          c ^ 2 * ‖d‖ ^ 2 = (c * ‖d‖) ^ 2 := by ring
          _ = (‖d‖ - s) ^ 2 := by rw [hcd]
      have h4 : c * (‖d‖ * ‖v‖) = (‖d‖ - s) * ‖v‖ := by
        calc
          c * (‖d‖ * ‖v‖) = (c * ‖d‖) * ‖v‖ := by ring
          _ = (‖d‖ - s) * ‖v‖ := by rw [hcd]
      nlinarith
  constructor
  · intro hmin
    have hle := hmin (mem_univ (primalWeightOfDual x y ρ α))
    change phiObj x y ρ α w ≤ phiObj x y ρ α (primalWeightOfDual x y ρ α) at hle
    rw [phiObj_primalWeightOfDual_eq x y ρ α hs] at hle
    have hq := hquad w
    have hsq0 : ‖w - primalWeightOfDual x y ρ α‖ ^ 2 ≤ 0 := by linarith
    have hnorm0 : ‖w - primalWeightOfDual x y ρ α‖ = 0 := by
      nlinarith [norm_nonneg (w - primalWeightOfDual x y ρ α)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  · rintro rfl v _
    change phiObj x y ρ α (primalWeightOfDual x y ρ α) ≤ phiObj x y ρ α v
    rw [phiObj_primalWeightOfDual_eq x y ρ α hs]
    have hq := hquad v
    nlinarith [sq_nonneg ‖v - primalWeightOfDual x y ρ α‖]

/-- Dual box constraint set $\mathcal{Z} = [0, C]^\iota$. -/
def dualBox {ι : Type*} (C : ℝ) : Set (ι → ℝ) :=
  Set.pi univ fun _ : ι ↦ Set.Icc (0 : ℝ) C

/-- Definitional unfolding of `dualBox`. -/
theorem dualBox_def {ι : Type*} (C : ℝ) :
    dualBox (ι := ι) C = Set.pi univ fun _ : ι ↦ Set.Icc (0 : ℝ) C := rfl

/-- Membership characterization for `dualBox`. -/
@[simp, grind =]
theorem mem_dualBox_iff {ι : Type*} {C : ℝ} {α : ι → ℝ} :
    α ∈ dualBox C ↔ ∀ i, 0 ≤ α i ∧ α i ≤ C := by
  simp [dualBox_def, Pi.le_def, forall_and]

/-- Nonemptiness of `dualBox C` for $C \ge 0$. -/
theorem dualBox_nonempty {ι : Type*} {C : ℝ} (hC : 0 ≤ C) : (dualBox (ι := ι) C).Nonempty :=
  ⟨fun _ ↦ 0, mem_dualBox_iff.mpr fun _ ↦ ⟨le_rfl, hC⟩⟩

/-- Convexity of `dualBox C`. -/
theorem convex_dualBox {ι : Type*} (C : ℝ) : Convex ℝ (dualBox (ι := ι) C) :=
  convex_pi fun _ _ ↦ convex_Icc 0 C

/-- Compactness of `dualBox C`. -/
theorem isCompact_dualBox {ι : Type*} (C : ℝ) : IsCompact (dualBox (ι := ι) C) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Dual objective function:
$\mathcal{D}(\alpha) = \sum_{i \in \iota} \alpha_i - \frac{1}{2}[\|d(\alpha)\| - s(\alpha)]_+^2$. -/
noncomputable def dualObj {ι : Type*} [Fintype ι] (x : ι → E) (y ρ α : ι → ℝ) : ℝ :=
  ∑ i : ι, α i - (1 / 2 : ℝ) * hingeLoss (‖dualVec x y α‖ - dualRadiusSum ρ α) ^ 2

/-- Definitional unfolding of `dualObj`. -/
theorem dualObj_def {ι : Type*} [Fintype ι] (x : ι → E) (y ρ α : ι → ℝ) :
    dualObj x y ρ α =
      ∑ i : ι, α i - (1 / 2 : ℝ) * hingeLoss (‖dualVec x y α‖ - dualRadiusSum ρ α) ^ 2 := rfl

/-- Evaluation of the Lagrangian at the stationary multiplier choices $\mu_i = C - \alpha_i$,
$\gamma = s(\alpha)$, and $w = w(\alpha)$ equals $\mathcal{D}(\alpha)$. -/
theorem dualObj_eq_lagrangian_stationary {ι : Type*} [Fintype ι] (C : ℝ) (x : ι → E)
    (y ρ α : ι → ℝ) (ξ : ι → ℝ) (t : ℝ) (hs : 0 ≤ dualRadiusSum ρ α) :
    dualObj x y ρ α =
      lagrangian C x y ρ (primalWeightOfDual x y ρ α) ξ t α (fun i ↦ C - α i)
        (dualRadiusSum ρ α) := by
  rw [dualObj_def, lagrangian_def, ← phiObj_def, phiObj_primalWeightOfDual_eq x y ρ α hs]
  simp only [sub_self, mul_zero, add_zero, Finset.sum_const_zero]
  ring

/-- Continuity of the dual objective $\mathcal{D}(\alpha)$. -/
theorem continuous_dualObj {ι : Type*} [Fintype ι] (x : ι → E) (y ρ : ι → ℝ) :
    Continuous (dualObj x y ρ) := by
  have heq : dualObj x y ρ = fun α : ι → ℝ ↦ ∑ i : ι, α i -
      (1 / 2 : ℝ) * max (‖∑ i : ι, (α i * y i) • x i‖ - ∑ i : ι, α i * ρ i) 0 ^ 2 := by
    ext α
    rw [dualObj_def, dualVec_def, dualRadiusSum_def, hingeLoss_apply]
  rw [heq]
  fun_prop

/-- **Theorem 2, Part 2**: for $C \ge 0$, the dual problem
$\max_{\alpha \in [0, C]^\iota} \mathcal{D}(\alpha)$ always admits at least one optimal
solution $\alpha^\star$. -/
theorem exists_isMaxOn_dualObj {ι : Type*} [Fintype ι] {C : ℝ} (hC : 0 ≤ C)
    (x : ι → E) (y ρ : ι → ℝ) :
    ∃ αStar ∈ dualBox C, IsMaxOn (dualObj x y ρ) (dualBox C) αStar :=
  (isCompact_dualBox C).exists_isMaxOn (dualBox_nonempty hC) (continuous_dualObj x y ρ).continuousOn

end LagrangianAndDual

section DualityAndKkt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Weak duality for the SOCP**: for any primal feasible
$(w, \xi, t)$ and any dual feasible $\alpha \in [0, C]^\iota$,
$\mathcal{D}(\alpha) \le \frac{1}{2}\|w\|^2 + C \sum_{i \in \iota} \xi_i$. -/
theorem weak_duality_socp {ι : Type*} [Fintype ι] {C : ℝ} {x : ι → E} {y ρ : ι → ℝ}
    (hρ : ∀ i, 0 ≤ ρ i) {w : E} {ξ : ι → ℝ} {t : ℝ} (hf : IsSocpFeasible x y ρ w ξ t)
    {α : ι → ℝ} (hα : α ∈ dualBox C) :
    dualObj x y ρ α ≤ socpObj C w ξ := by
  rw [mem_dualBox_iff] at hα
  have hs : 0 ≤ dualRadiusSum ρ α := dualRadiusSum_nonneg (fun i ↦ (hα i).1) hρ
  have hmin : phiObj x y ρ α (primalWeightOfDual x y ρ α) ≤ phiObj x y ρ α w :=
    (isMinOn_phiObj_iff x y ρ α hs _).mpr rfl (mem_univ w)
  have hlag :
      lagrangian C x y ρ (primalWeightOfDual x y ρ α) ξ t α (fun i ↦ C - α i)
          (dualRadiusSum ρ α) ≤
        lagrangian C x y ρ w ξ t α (fun i ↦ C - α i) (dualRadiusSum ρ α) := by
    rw [lagrangian_def, lagrangian_def, ← phiObj_def, ← phiObj_def]
    linarith
  rw [dualObj_eq_lagrangian_stationary C x y ρ α ξ t hs]
  refine hlag.trans ?_
  rw [lagrangian_eq_expanded]
  have hterm1 :
      ∑ i : ι, α i * (1 - y i * linearScore w (x i) + ρ i * t - ξ i) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hα i).1 (hf.1 i)
  have hterm2 : 0 ≤ ∑ i : ι, (C - α i) * ξ i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hα i).2) (hf.2.1 i)
  have hterm3 : dualRadiusSum ρ α * (‖w‖ - t) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr hf.2.2.1)
  linarith

/-- **Weak duality for the unconstrained primal**: for any $w \in E$ and $\alpha \in [0, C]^\iota$,
$\mathcal{D}(\alpha) \le \mathcal{P}(w)$. -/
theorem weak_duality_primal {ι : Type*} [Fintype ι] {C : ℝ} {x : ι → E} {y ρ : ι → ℝ}
    (hy : ∀ i, y i = 1 ∨ y i = -1) (hρ : ∀ i, 0 ≤ ρ i) (w : E)
    {α : ι → ℝ} (hα : α ∈ dualBox C) :
    dualObj x y ρ α ≤ robustSvmObj C x y ρ w := by
  rw [← socpObj_canonical_eq_robustSvmObj C hy hρ w]
  exact weak_duality_socp hρ (isSocpFeasible_canonical x y ρ w) hα

/-- Reduced primal-dual saddle kernel
$L(w, \alpha) = \frac{1}{2}\|w\|^2 +
\sum_{i \in \iota} \alpha_i (1 - y_i \langle w, \tilde{x}_i \rangle + \rho_i \|w\|)$. -/
noncomputable def saddleKernel {ι : Type*} [Fintype ι] (x : ι → E) (y ρ : ι → ℝ)
    (w : E) (α : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖w‖ ^ 2 + ∑ i : ι, α i * (1 - y i * linearScore w (x i) + ρ i * ‖w‖)

private lemma saddleKernel_eq_phiObj_add_sum {ι : Type*} [Fintype ι] (x : ι → E) (y ρ : ι → ℝ)
    (w : E) (α : ι → ℝ) :
    saddleKernel x y ρ w α = phiObj x y ρ α w + ∑ i : ι, α i := by
  rw [saddleKernel, phiObj_def, dualVec_def, dualRadiusSum_def, linearScore_apply, sum_inner,
    Finset.sum_mul]
  have hinner :
      ∑ i : ι, ⟪(α i * y i) • x i, w⟫_ℝ = ∑ i : ι, α i * (y i * linearScore w (x i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left, real_inner_comm, linearScore_apply]
    ring
  rw [hinner]
  have hzero :
      ∑ i : ι,
        (α i * (1 - y i * linearScore w (x i) + ρ i * ‖w‖) -
          (-(α i * (y i * linearScore w (x i))) + α i * ρ i * ‖w‖ + α i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ by ring
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_neg_distrib] at hzero
  linarith

private lemma iSup_saddleKernel_eq_robustSvmObj {ι : Type*} [Fintype ι] {C : ℝ} (hC : 0 ≤ C)
    {x : ι → E} {y ρ : ι → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) (hρ : ∀ i, 0 ≤ ρ i) (w : E) :
    (⨆ α ∈ dualBox C, (saddleKernel x y ρ w α : EReal)) = (robustSvmObj C x y ρ w : EReal) := by
  apply le_antisymm
  · refine iSup₂_le fun α hα ↦ EReal.coe_le_coe_iff.mpr ?_
    rw [mem_dualBox_iff] at hα
    rw [saddleKernel, robustSvmObj_eq_closedForm C hy hρ w, Finset.mul_sum]
    refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [hingeLoss_apply]
    by_cases hm : 0 ≤ 1 - y i * linearScore w (x i) + ρ i * ‖w‖
    · rw [max_eq_left hm]
      exact mul_le_mul_of_nonneg_right (hα i).2 hm
    · push Not at hm
      rw [max_eq_right hm.le, mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (hα i).1 hm.le
  · classical
    let αw : ι → ℝ :=
      fun i ↦ if 0 ≤ 1 - y i * linearScore w (x i) + ρ i * ‖w‖ then C else 0
    have hαw : αw ∈ dualBox C := by
      rw [mem_dualBox_iff]
      intro i
      dsimp only [αw]
      split_ifs
      · exact ⟨hC, le_rfl⟩
      · exact ⟨le_rfl, hC⟩
    refine le_iSup₂_of_le αw hαw (EReal.coe_le_coe_iff.mpr ?_)
    rw [saddleKernel, robustSvmObj_eq_closedForm C hy hρ w, Finset.mul_sum]
    refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
    dsimp only [αw]
    rw [hingeLoss_apply]
    split_ifs with hm
    · rw [max_eq_left hm]
    · push Not at hm
      rw [max_eq_right hm.le, mul_zero, zero_mul]

private lemma iInf_saddleKernel_eq_dualObj {ι : Type*} [Fintype ι] (x : ι → E) (y ρ : ι → ℝ)
    {α : ι → ℝ} (hs : 0 ≤ dualRadiusSum ρ α) :
    (⨅ w ∈ univ, (saddleKernel x y ρ w α : EReal)) = (dualObj x y ρ α : EReal) := by
  apply le_antisymm
  · refine iInf₂_le_of_le (primalWeightOfDual x y ρ α) (mem_univ _) (EReal.coe_le_coe_iff.mpr ?_)
    rw [saddleKernel_eq_phiObj_add_sum, phiObj_primalWeightOfDual_eq x y ρ α hs, dualObj_def]
    ring_nf
    exact le_rfl
  · refine le_iInf₂ fun w _ ↦ EReal.coe_le_coe_iff.mpr ?_
    have hmin : phiObj x y ρ α (primalWeightOfDual x y ρ α) ≤ phiObj x y ρ α w :=
      (isMinOn_phiObj_iff x y ρ α hs _).mpr rfl (mem_univ w)
    rw [saddleKernel_eq_phiObj_add_sum, dualObj_def]
    rw [phiObj_primalWeightOfDual_eq x y ρ α hs] at hmin
    linarith

/-- **Strong duality** (Section 3.3): when $C \ge 0$, $y_i \in \{-1, +1\}$, and $\rho_i \ge 0$,
for any global minimizer $w^\star$ of the R-SVM primal objective $\mathcal{P}$, there exists
$\alpha^\star \in [0, C]^\iota$ attaining zero duality gap $\mathcal{D}(\alpha^\star) =
\mathcal{P}(w^\star)$ (and hence maximizing $\mathcal{D}$ over $[0, C]^\iota$). -/
theorem strong_duality_of_isMinOn {ι : Type*} [Fintype ι] {C : ℝ} (hC : 0 ≤ C) {x : ι → E}
    {y ρ : ι → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) (hρ : ∀ i, 0 ≤ ρ i) {wStar : E}
    (hwStar : IsMinOn (robustSvmObj C x y ρ) univ wStar) :
    ∃ αStar ∈ dualBox C,
      dualObj x y ρ αStar = robustSvmObj C x y ρ wStar ∧
        IsMaxOn (dualObj x y ρ) (dualBox C) αStar := by
  have hcont_w : ∀ α ∈ dualBox C, ContinuousOn (fun w : E ↦ saddleKernel x y ρ w α) univ := by
    intro α _
    have heq : (fun w : E ↦ saddleKernel x y ρ w α) = fun w : E ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 +
        ∑ i : ι, α i * (1 - y i * ⟪w, x i⟫_ℝ + ρ i * ‖w‖) := by
      ext w
      simp [saddleKernel, linearScore_apply]
    rw [heq]
    exact (by fun_prop : Continuous _).continuousOn
  have hconv_w : ∀ α ∈ dualBox C, ConvexOn ℝ univ (fun w : E ↦ saddleKernel x y ρ w α) := by
    intro α hα
    rw [mem_dualBox_iff] at hα
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simp only [saddleKernel, smul_eq_mul, linearScore_apply, inner_add_left,
      real_inner_smul_left]
    have hq :
        (1 / 2 : ℝ) * ‖a • u + b • v‖ ^ 2 ≤
          a * ((1 / 2 : ℝ) * ‖u‖ ^ 2) + b * ((1 / 2 : ℝ) * ‖v‖ ^ 2) := by
      have hquad : ConvexOn ℝ univ (fun w : E ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) := by
        have hsc : StrongConvexOn univ 1 (fun w : E ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) := by
          rw [strongConvexOn_iff_convex]
          convert convexOn_const (0 : ℝ) convex_univ using 2
          ring
        exact hsc.convexOn fun r ↦ by positivity
      simpa [smul_eq_mul] using hquad.2 (mem_univ u) (mem_univ v) ha hb hab
    have hnorm : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ := by
      calc
        ‖a • u + b • v‖ ≤ ‖a • u‖ + ‖b • v‖ := norm_add_le _ _
        _ = a * ‖u‖ + b * ‖v‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hsum :
        ∑ i : ι, α i * (1 - y i * (a * ⟪u, x i⟫_ℝ + b * ⟪v, x i⟫_ℝ) + ρ i * ‖a • u + b • v‖) ≤
          a * ∑ i : ι, α i * (1 - y i * ⟪u, x i⟫_ℝ + ρ i * ‖u‖) +
            b * ∑ i : ι, α i * (1 - y i * ⟪v, x i⟫_ℝ + ρ i * ‖v‖) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hαi := (hα i).1
      have hρi := hρ i
      have h1 : α i * ρ i * ‖a • u + b • v‖ ≤ α i * ρ i * (a * ‖u‖ + b * ‖v‖) :=
        mul_le_mul_of_nonneg_left hnorm (mul_nonneg hαi hρi)
      have hid :
          α i * (1 - y i * (a * ⟪u, x i⟫_ℝ + b * ⟪v, x i⟫_ℝ)) +
              α i * ρ i * (a * ‖u‖ + b * ‖v‖) =
            a * (α i * (1 - y i * ⟪u, x i⟫_ℝ + ρ i * ‖u‖)) +
              b * (α i * (1 - y i * ⟪v, x i⟫_ℝ + ρ i * ‖v‖)) := by
        calc
          α i * (1 - y i * (a * ⟪u, x i⟫_ℝ + b * ⟪v, x i⟫_ℝ)) +
              α i * ρ i * (a * ‖u‖ + b * ‖v‖)
              = α i * ((a + b) * 1 - y i * (a * ⟪u, x i⟫_ℝ + b * ⟪v, x i⟫_ℝ)) +
                  α i * ρ i * (a * ‖u‖ + b * ‖v‖) := by rw [hab, one_mul]
          _ = a * (α i * (1 - y i * ⟪u, x i⟫_ℝ + ρ i * ‖u‖)) +
                b * (α i * (1 - y i * ⟪v, x i⟫_ℝ + ρ i * ‖v‖)) := by ring
      linarith
    linarith
  have hcont_α : ∀ w ∈ univ, ContinuousOn (fun α : ι → ℝ ↦ saddleKernel x y ρ w α) (dualBox C) := by
    intro w _
    unfold saddleKernel
    exact (by fun_prop : Continuous _).continuousOn
  have hconc_α : ∀ w ∈ univ, ConcaveOn ℝ (dualBox C) (fun α : ι → ℝ ↦ saddleKernel x y ρ w α) := by
    intro w _
    refine ⟨convex_dualBox C, fun α _ β _ a b ha hb hab ↦ ?_⟩
    simp only [saddleKernel, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
    have hq :
        a * ((1 / 2 : ℝ) * ‖w‖ ^ 2) + b * ((1 / 2 : ℝ) * ‖w‖ ^ 2) = (1 / 2 : ℝ) * ‖w‖ ^ 2 := by
      calc
        a * ((1 / 2 : ℝ) * ‖w‖ ^ 2) + b * ((1 / 2 : ℝ) * ‖w‖ ^ 2)
            = (a + b) * ((1 / 2 : ℝ) * ‖w‖ ^ 2) := by ring
        _ = (1 / 2 : ℝ) * ‖w‖ ^ 2 := by rw [hab, one_mul]
    have hs :
        a * ∑ i : ι, α i * (1 - y i * linearScore w (x i) + ρ i * ‖w‖) +
            b * ∑ i : ι, β i * (1 - y i * linearScore w (x i) + ρ i * ‖w‖) =
          ∑ i : ι, (a * α i + b * β i) * (1 - y i * linearScore w (x i) + ρ i * ‖w‖) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  obtain ⟨αStar, hαStar, hminimax⟩ :=
    Optimization.exists_iInf_eq_iInf_iSup_of_convexOn_concaveOn
      (dualBox_nonempty hC) (convex_dualBox C) (isCompact_dualBox C)
      hcont_w hconv_w hcont_α hconc_α
  have hαBox := mem_dualBox_iff.mp hαStar
  have hsStar : 0 ≤ dualRadiusSum ρ αStar :=
    dualRadiusSum_nonneg (fun i ↦ (hαBox i).1) hρ
  have hLHS :
      (⨅ w ∈ univ, (saddleKernel x y ρ w αStar : EReal)) = (dualObj x y ρ αStar : EReal) :=
    iInf_saddleKernel_eq_dualObj x y ρ hsStar
  have hRHS :
      (⨅ w ∈ univ, ⨆ α ∈ dualBox C, (saddleKernel x y ρ w α : EReal)) =
        (robustSvmObj C x y ρ wStar : EReal) := by
    apply le_antisymm
    · refine iInf₂_le_of_le wStar (mem_univ wStar) ?_
      exact (iSup_saddleKernel_eq_robustSvmObj hC hy hρ wStar).le
    · refine le_iInf₂ fun w _ ↦ ?_
      rw [iSup_saddleKernel_eq_robustSvmObj hC hy hρ w, EReal.coe_le_coe_iff]
      exact hwStar (mem_univ w)
  have heq : dualObj x y ρ αStar = robustSvmObj C x y ρ wStar := by
    rw [hLHS, hRHS, EReal.coe_eq_coe_iff] at hminimax
    exact hminimax
  refine ⟨αStar, hαStar, heq, fun α hα ↦ ?_⟩
  change dualObj x y ρ α ≤ dualObj x y ρ αStar
  rw [heq]
  exact weak_duality_primal hy hρ wStar hα

/-- Full Karush–Kuhn–Tucker (KKT) optimality system for a primal--dual tuple $(w, \xi, t;
\alpha, \mu, \gamma)$. -/
def IsKktTuple {ι : Type*} [Fintype ι] (C : ℝ) (x : ι → E) (y ρ : ι → ℝ)
    (w : E) (ξ : ι → ℝ) (t : ℝ) (α μ : ι → ℝ) (γ : ℝ) : Prop :=
  IsSocpFeasible x y ρ w ξ t ∧
    (∀ i, 0 ≤ α i ∧ 0 ≤ μ i) ∧ 0 ≤ γ ∧
    w = primalWeightOfDual x y ρ α ∧
    (∀ i, μ i = C - α i) ∧
    γ = dualRadiusSum ρ α ∧
    (∀ i, α i * (y i * linearScore w (x i) - ρ i * t + ξ i - 1) = 0) ∧
    (∀ i, μ i * ξ i = 0) ∧
    γ * (t - ‖w‖) = 0

/-- **KKT sufficiency**: any KKT tuple $(w, \xi, t; \alpha, \mu, \gamma)$
attains zero duality gap, SOCP optimality, primal optimality, and dual optimality. -/
theorem isKktTuple_imp_optimal {ι : Type*} [Fintype ι] {C : ℝ} (hC : 0 ≤ C) {x : ι → E}
    {y ρ : ι → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) (hρ : ∀ i, 0 ≤ ρ i)
    {w : E} {ξ : ι → ℝ} {t : ℝ} {α μ : ι → ℝ} {γ : ℝ}
    (hkkt : IsKktTuple C x y ρ w ξ t α μ γ) :
    α ∈ dualBox C ∧
      dualObj x y ρ α = socpObj C w ξ ∧
      IsSocpOptimal C x y ρ w ξ t ∧
      IsMinOn (robustSvmObj C x y ρ) univ w ∧
      IsMaxOn (dualObj x y ρ) (dualBox C) α := by
  rcases hkkt with ⟨hf, hdual_nn, hγ_nn, hw_eq, hμ_eq, hγ_eq, hcs1, hcs2, hcs3⟩
  have hαBox : α ∈ dualBox C := mem_dualBox_iff.mpr fun i ↦ by
    refine ⟨(hdual_nn i).1, ?_⟩
    have := (hdual_nn i).2
    rw [hμ_eq i] at this
    linarith
  have hs : 0 ≤ dualRadiusSum ρ α := dualRadiusSum_nonneg (fun i ↦ (hdual_nn i).1) hρ
  have hgap : dualObj x y ρ α = socpObj C w ξ := by
    rw [dualObj_eq_lagrangian_stationary C x y ρ α ξ t hs, ← hw_eq, ← hγ_eq,
      lagrangian_eq_expanded]
    have hsum1 : ∑ i : ι, α i * (1 - y i * linearScore w (x i) + ρ i * t - ξ i) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have h1 := hcs1 i
      calc
        α i * (1 - y i * linearScore w (x i) + ρ i * t - ξ i)
            = -(α i * (y i * linearScore w (x i) - ρ i * t + ξ i - 1)) := by ring
        _ = 0 := by rw [h1, neg_zero]
    have hsum2 : ∑ i : ι, (C - α i) * ξ i = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← hμ_eq i]
      exact hcs2 i
    have hterm3 : γ * (‖w‖ - t) = 0 := by
      calc
        γ * (‖w‖ - t) = -(γ * (t - ‖w‖)) := by ring
        _ = 0 := by rw [hcs3, neg_zero]
    rw [hsum1, hsum2, hterm3]
    ring
  have hsocpOpt : IsSocpOptimal C x y ρ w ξ t := by
    refine ⟨hf, fun w' ξ' t' hf' ↦ ?_⟩
    rw [← hgap]
    exact weak_duality_socp hρ hf' hαBox
  have hprimalOpt : IsMinOn (robustSvmObj C x y ρ) univ w :=
    ((isSocpOptimal_iff hC hy hρ).mp hsocpOpt).2.1
  have hdualOpt : IsMaxOn (dualObj x y ρ) (dualBox C) α := by
    intro α' hα'
    change dualObj x y ρ α' ≤ dualObj x y ρ α
    rw [hgap]
    exact weak_duality_socp hρ hf hα'
  exact ⟨hαBox, hgap, hsocpOpt, hprimalOpt, hdualOpt⟩

/-- **KKT necessity from zero duality gap**: if $w^\star$ minimizes
$\mathcal{P}$ and $\alpha^\star \in [0, C]^\iota$ satisfies
$\mathcal{D}(\alpha^\star) = \mathcal{P}(w^\star)$, then $w^\star = w(\alpha^\star)$,
complementary slackness holds coordinatewise, and canonical lifting produces a KKT tuple. -/
theorem isKktTuple_of_zero_duality_gap {ι : Type*} [Fintype ι] {C : ℝ} {x : ι → E}
    {y ρ : ι → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) (hρ : ∀ i, 0 ≤ ρ i)
    {wStar : E} {αStar : ι → ℝ} (hαStar : αStar ∈ dualBox C)
    (hgap : dualObj x y ρ αStar = robustSvmObj C x y ρ wStar) :
    wStar = primalWeightOfDual x y ρ αStar ∧
      (∀ i, αStar i * (1 - y i * linearScore wStar (x i) + ρ i * ‖wStar‖) =
        C * hingeLoss (1 - y i * linearScore wStar (x i) + ρ i * ‖wStar‖)) ∧
      IsKktTuple C x y ρ wStar
        (fun i ↦ hingeLoss (1 - y i * linearScore wStar (x i) + ρ i * ‖wStar‖))
        ‖wStar‖ αStar (fun i ↦ C - αStar i) (dualRadiusSum ρ αStar) := by
  have hαBox := mem_dualBox_iff.mp hαStar
  have hsStar : 0 ≤ dualRadiusSum ρ αStar :=
    dualRadiusSum_nonneg (fun i ↦ (hαBox i).1) hρ
  have hle1 : dualObj x y ρ αStar ≤ saddleKernel x y ρ wStar αStar := by
    have hmin : phiObj x y ρ αStar (primalWeightOfDual x y ρ αStar) ≤ phiObj x y ρ αStar wStar :=
      (isMinOn_phiObj_iff x y ρ αStar hsStar _).mpr rfl (mem_univ wStar)
    rw [dualObj_def, saddleKernel_eq_phiObj_add_sum,
      phiObj_primalWeightOfDual_eq x y ρ αStar hsStar] at *
    linarith
  have hle2 : saddleKernel x y ρ wStar αStar ≤ robustSvmObj C x y ρ wStar := by
    rw [saddleKernel, robustSvmObj_eq_closedForm C hy hρ wStar, Finset.mul_sum]
    refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [hingeLoss_apply]
    by_cases hm : 0 ≤ 1 - y i * linearScore wStar (x i) + ρ i * ‖wStar‖
    · rw [max_eq_left hm]
      exact mul_le_mul_of_nonneg_right (hαBox i).2 hm
    · push Not at hm
      rw [max_eq_right hm.le, mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (hαBox i).1 hm.le
  have heq1 : dualObj x y ρ αStar = saddleKernel x y ρ wStar αStar :=
    le_antisymm hle1 (hle2.trans_eq hgap.symm)
  have heq2 : saddleKernel x y ρ wStar αStar = robustSvmObj C x y ρ wStar :=
    le_antisymm hle2 (hgap.symm.trans_le hle1)
  have hw_eq : wStar = primalWeightOfDual x y ρ αStar := by
    have hmin : IsMinOn (phiObj x y ρ αStar) univ wStar := by
      intro v _
      change phiObj x y ρ αStar wStar ≤ phiObj x y ρ αStar v
      have hphi_eq :
          phiObj x y ρ αStar wStar = phiObj x y ρ αStar (primalWeightOfDual x y ρ αStar) := by
        rw [phiObj_primalWeightOfDual_eq x y ρ αStar hsStar]
        rw [dualObj_def, saddleKernel_eq_phiObj_add_sum] at heq1
        linarith
      rw [hphi_eq]
      exact (isMinOn_phiObj_iff x y ρ αStar hsStar _).mpr rfl (mem_univ v)
    exact (isMinOn_phiObj_iff x y ρ αStar hsStar wStar).mp hmin
  have hcs_term : ∀ i : ι,
      αStar i * (1 - y i * linearScore wStar (x i) + ρ i * ‖wStar‖) =
        C * hingeLoss (1 - y i * linearScore wStar (x i) + ρ i * ‖wStar‖) := by
    have hsum_eq :
        ∑ i : ι, αStar i * (1 - y i * linearScore wStar (x i) + ρ i * ‖wStar‖) =
          ∑ i : ι, C * hingeLoss (1 - y i * linearScore wStar (x i) + ρ i * ‖wStar‖) := by
      rw [saddleKernel, robustSvmObj_eq_closedForm C hy hρ wStar, Finset.mul_sum] at heq2
      linarith
    have hterm_le : ∀ i ∈ (Finset.univ : Finset ι),
        αStar i * (1 - y i * linearScore wStar (x i) + ρ i * ‖wStar‖) ≤
          C * hingeLoss (1 - y i * linearScore wStar (x i) + ρ i * ‖wStar‖) := by
      intro i _
      rw [hingeLoss_apply]
      by_cases hm : 0 ≤ 1 - y i * linearScore wStar (x i) + ρ i * ‖wStar‖
      · rw [max_eq_left hm]
        exact mul_le_mul_of_nonneg_right (hαBox i).2 hm
      · push Not at hm
        rw [max_eq_right hm.le, mul_zero]
        exact mul_nonpos_of_nonneg_of_nonpos (hαBox i).1 hm.le
    intro i
    exact (Finset.sum_eq_sum_iff_of_le hterm_le).mp hsum_eq i (Finset.mem_univ i)
  refine ⟨hw_eq, hcs_term, ?_⟩
  refine ⟨isSocpFeasible_canonical x y ρ wStar,
    fun i ↦ ⟨(hαBox i).1, sub_nonneg.mpr (hαBox i).2⟩,
    hsStar, hw_eq, fun _ ↦ rfl, rfl, fun i ↦ ?_, fun i ↦ ?_, by simp⟩
  · have hi := hcs_term i
    dsimp only
    rw [hingeLoss_apply] at hi ⊢
    by_cases hm : 0 ≤ 1 - y i * linearScore wStar (x i) + ρ i * ‖wStar‖
    · rw [max_eq_left hm] at hi ⊢
      have hzero : 1 - y i * linearScore wStar (x i) + ρ i * ‖wStar‖ = 0 ∨ αStar i = C := by
        have hfac :
            (αStar i - C) * (1 - y i * linearScore wStar (x i) + ρ i * ‖wStar‖) = 0 := by
          calc
            (αStar i - C) * (1 - y i * linearScore wStar (x i) + ρ i * ‖wStar‖)
                = αStar i * (1 - y i * linearScore wStar (x i) + ρ i * ‖wStar‖) -
                    C * (1 - y i * linearScore wStar (x i) + ρ i * ‖wStar‖) := by ring
            _ = 0 := sub_eq_zero.mpr hi
        rcases mul_eq_zero.mp hfac with h | h
        · exact Or.inr (sub_eq_zero.mp h)
        · exact Or.inl h
      rcases hzero with h0 | hCeq
      · have hlin :
            y i * linearScore wStar (x i) - ρ i * ‖wStar‖ +
              (1 - y i * linearScore wStar (x i) + ρ i * ‖wStar‖) - 1 = 0 := by
          linarith
        rw [hlin, mul_zero]
      · rw [hCeq]
        ring
    · push Not at hm
      rw [max_eq_right hm.le, mul_zero] at hi
      have hα0 : αStar i = 0 := (mul_eq_zero.mp hi).resolve_right (by linarith)
      rw [hα0, zero_mul]
  · dsimp only
    rw [hingeLoss_apply]
    by_cases hm : 0 ≤ 1 - y i * linearScore wStar (x i) + ρ i * ‖wStar‖
    · rw [max_eq_left hm]
      have hi := hcs_term i
      rw [hingeLoss_apply, max_eq_left hm] at hi
      calc
        (C - αStar i) * (1 - y i * linearScore wStar (x i) + ρ i * ‖wStar‖)
            = C * (1 - y i * linearScore wStar (x i) + ρ i * ‖wStar‖) -
                αStar i * (1 - y i * linearScore wStar (x i) + ρ i * ‖wStar‖) := by ring
        _ = 0 := sub_eq_zero.mpr hi.symm
    · push Not at hm
      rw [max_eq_right hm.le, mul_zero]

end DualityAndKkt

end Papers.arxiv_2603_25221
