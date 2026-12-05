module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Shen, Mengxin Yu, "Conditional
   Predictive Inference for General Structured Data with Group Symmetries", arXiv:2605.17934
   (v1), https://arxiv.org/abs/2605.17934. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2605_17934.PinballOptimality

/-!
# Appendix F: Fenchel-Dual Formulation for Weighted Quantile Regression

This module formalizes the Fenchel-dual formulation, Lagrangian feasibility and infeasibility
(`-\infty`) trichotomy, RKHS quadratic Fenchel conjugate, primal-dual complementary slackness,
dual coordinate monotonicity, binary-search threshold recovery (Algorithm F.1 and Remark F.2), and
a non-degenerate strong-duality witness for regularized weighted quantile regression from
Appendix F and Sections G.8–G.10 of `arXiv:2605.17934v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_17934.weightedQuantilePrimalObj`,
  `Papers.arxiv_2605_17934.weightedQuantileSlackObj`,
  `Papers.arxiv_2605_17934.empiricalFenchelConjugate`, and
  `Papers.arxiv_2605_17934.weightedQuantileDualObj`: primal, slack-reformulated, and
  Fenchel-dual formulations of regularized weighted quantile regression.
* `Papers.arxiv_2605_17934.not_bddBelow_weightedQuantileLagrangian_of_ne`,
  `Papers.arxiv_2605_17934.bddBelow_weightedQuantileLagrangian_iff`,
  `Papers.arxiv_2605_17934.csInf_weightedQuantileLagrangian_eq_dualObj`, and
  `Papers.arxiv_2605_17934.weightedQuantileDualObj_le_weightedQuantilePrimalObj`: complete
  Lagrangian boundedness characterization (`-\infty` off the dual box), dual objective derivation,
  and weak duality (Proposition F.1).
* `Papers.arxiv_2605_17934.rkhsQuadraticConjugate_eq`: closed-form quadratic Fenchel conjugate
  $\sup_{c} (\gamma^\top K c - \lambda c^\top K c) = \frac{1}{4\lambda} \gamma^\top K \gamma$ for
  any positive semidefinite RKHS Gram matrix $K$ (Remark F.1).
* `Papers.arxiv_2605_17934.dualOpt_eq_neg_alpha_of_lt`,
  `Papers.arxiv_2605_17934.dualOpt_mem_Icc_of_eq`,
  `Papers.arxiv_2605_17934.dualOpt_eq_one_sub_alpha_of_gt`,
  `Papers.arxiv_2605_17934.mem_primal_of_dualOpt_lt`, and
  `Papers.arxiv_2605_17934.dualOpt_lt_of_score_lt`: primal-dual complementary slackness
  characterization and prediction-region correspondence (Proposition F.2).
* `Papers.arxiv_2605_17934.monotone_dualOpt_coord`,
  `Papers.arxiv_2605_17934.dualScoreThreshold`,
  `Papers.arxiv_2605_17934.thresholdPredictionRegion`, and
  `Papers.arxiv_2605_17934.thresholdPredictionRegion_abs_sub_eq_Icc`: monotonicity of the
  $n$-th dual coordinate $\hat{\lambda}_n(s_n)$ (Proposition F.3), Algorithm F.1 binary-search
  threshold recovery, and the absolute-residual closed-form interval (Remark F.2).
* `Papers.arxiv_2605_17934.exists_strongDuality_twoPoint_witness`: non-degenerate `n = 2`
  intended-domain strong-duality witness satisfying all hypotheses of Propositions F.2 and F.3
  jointly.

## Source correspondence

* Appendix F, Proposition F.1 &
  Section G.8 (`\label{sec:proof_dual_problem}`, `appendix.tex:955-975`) ->
  `weightedQuantilePrimalObj`, `weightedQuantileSlackObj`, `weightedQuantileLagrangian`,
  `not_bddBelow_weightedQuantileLagrangian_of_ne`, `bddBelow_weightedQuantileLagrangian_iff`,
  `csInf_weightedQuantileLagrangian_eq_dualObj`,
  `weightedQuantileDualObj_le_weightedQuantilePrimalObj`
* Appendix F, Remark F.1 -> `rkhsQuadraticObj_le`, `rkhsQuadraticObj_eval_opt`,
  `rkhsQuadraticConjugate_eq`
* Appendix F, Proposition F.2 & Section G.9 ->
  `dualOpt_eq_neg_alpha_of_lt`, `dualOpt_mem_Icc_of_eq`, `dualOpt_eq_one_sub_alpha_of_gt`,
  `mem_primal_of_dualOpt_lt`, `dualOpt_lt_of_score_lt`
* Appendix F, Proposition F.3, Algorithm F.1
  (`\label{alg:dual_prediction_region}`, `appendix.tex:444-465`), Remark F.2
  (`appendix.tex:468-470`), & Section G.10 ->
  `mul_sub_dualOpt_coord_nonneg`, `monotone_dualOpt_coord`, `dualScoreThreshold`,
  `thresholdPredictionRegion`, `thresholdPredictionRegion_abs_sub_eq_Icc`
-/

public section

namespace Papers.arxiv_2605_17934

open scoped BigOperators Matrix

/-! ### Section 1: Primal, Slack-Reformulated, and Dual Formulations (Proposition F.1) -/

/-- The regularized weighted quantile regression primal objective
$\sum_{i=1}^n w_i \ell_\alpha(t(x_i), s_i) + \mathcal{R}(t)$. -/
def weightedQuantilePrimalObj {X : Type*} {n : ℕ} (α : ℝ) (w : Fin n → ℝ) (x : Fin n → X)
    (s : Fin n → ℝ) (R : (X → ℝ) → ℝ) (t : X → ℝ) : ℝ :=
  (∑ i : Fin n, w i * pinballLoss α (t (x i)) (s i)) + R t

theorem weightedQuantilePrimalObj_def {X : Type*} {n : ℕ} (α : ℝ) (w : Fin n → ℝ)
    (x : Fin n → X) (s : Fin n → ℝ) (R : (X → ℝ) → ℝ) (t : X → ℝ) :
    weightedQuantilePrimalObj α w x s R t =
      (∑ i : Fin n, w i * pinballLoss α (t (x i)) (s i)) + R t := by
  rw [weightedQuantilePrimalObj]

/-- The slack-reformulated primal objective
$\sum_{i=1}^n w_i ((1 - \alpha) p_i + \alpha q_i) + \mathcal{R}(t)$. -/
def weightedQuantileSlackObj {X : Type*} {n : ℕ} (α : ℝ) (w : Fin n → ℝ)
    (R : (X → ℝ) → ℝ) (p q : Fin n → ℝ) (t : X → ℝ) : ℝ :=
  (∑ i : Fin n, w i * ((1 - α) * p i + α * q i)) + R t

theorem weightedQuantileSlackObj_def {X : Type*} {n : ℕ} (α : ℝ) (w : Fin n → ℝ)
    (R : (X → ℝ) → ℝ) (p q : Fin n → ℝ) (t : X → ℝ) :
    weightedQuantileSlackObj α w R p q t =
      (∑ i : Fin n, w i * ((1 - α) * p i + α * q i)) + R t := by
  rw [weightedQuantileSlackObj]

/-- Feasibility predicate for the slack-reformulated primal problem:
$s_i - t(x_i) - p_i + q_i = 0$ and $p_i, q_i \ge 0$ for all $i = 1, \dots, n$. -/
def IsSlackFeasible {X : Type*} {n : ℕ} (x : Fin n → X) (s : Fin n → ℝ)
    (p q : Fin n → ℝ) (t : X → ℝ) : Prop :=
  ∀ i : Fin n, s i - t (x i) - p i + q i = 0 ∧ 0 ≤ p i ∧ 0 ≤ q i

theorem IsSlackFeasible_def {X : Type*} {n : ℕ} (x : Fin n → X) (s : Fin n → ℝ)
    (p q : Fin n → ℝ) (t : X → ℝ) :
    IsSlackFeasible x s p q t ↔
      ∀ i : Fin n, s i - t (x i) - p i + q i = 0 ∧ 0 ≤ p i ∧ 0 ≤ q i := by
  rw [IsSlackFeasible]

/-- For any function $t : \mathcal{X} \to \mathbb{R}$, setting $p_i = \max(s_i - t(x_i), 0)$ and
$q_i = \max(t(x_i) - s_i, 0)$ satisfies `IsSlackFeasible`. -/
theorem isSlackFeasible_max {X : Type*} {n : ℕ} (x : Fin n → X) (s : Fin n → ℝ) (t : X → ℝ) :
    IsSlackFeasible x s (fun i ↦ max (s i - t (x i)) 0) (fun i ↦ max (t (x i) - s i) 0) t := by
  rw [IsSlackFeasible_def]
  intro i
  refine ⟨?_, le_max_right _ _, le_max_right _ _⟩
  rcases le_total (t (x i)) (s i) with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring

/-- With $p_i = \max(s_i - t(x_i), 0)$ and $q_i = \max(t(x_i) - s_i, 0)$, the slack-reformulated
objective equals `weightedQuantilePrimalObj`. -/
theorem weightedQuantileSlackObj_max_eq_primalObj {X : Type*} {n : ℕ} (α : ℝ) (w : Fin n → ℝ)
    (x : Fin n → X) (s : Fin n → ℝ) (R : (X → ℝ) → ℝ) (t : X → ℝ) :
    weightedQuantileSlackObj α w R
      (fun i ↦ max (s i - t (x i)) 0) (fun i ↦ max (t (x i) - s i) 0) t =
      weightedQuantilePrimalObj α w x s R t := by
  rw [weightedQuantileSlackObj_def, weightedQuantilePrimalObj_def]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pinballLoss_def]; ring

/-- For any feasible triple $(p, q, t)$ with $0 \le \alpha \le 1$ and $w_i \ge 0$, the primal
objective is bounded above by the slack-reformulated objective. -/
theorem weightedQuantilePrimalObj_le_weightedQuantileSlackObj {X : Type*} {n : ℕ} {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (x : Fin n → X)
    (s : Fin n → ℝ) (R : (X → ℝ) → ℝ) {p q : Fin n → ℝ} {t : X → ℝ}
    (hfeas : IsSlackFeasible x s p q t) :
    weightedQuantilePrimalObj α w x s R t ≤ weightedQuantileSlackObj α w R p q t := by
  rw [weightedQuantilePrimalObj_def, weightedQuantileSlackObj_def]
  rw [IsSlackFeasible_def] at hfeas
  refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) le_rfl
  obtain ⟨heq, hp, hq⟩ := hfeas i
  have hp_ge : max (s i - t (x i)) 0 ≤ p i := max_le (by linarith) hp
  have hq_ge : max (t (x i) - s i) 0 ≤ q i := max_le (by linarith) hq
  rw [pinballLoss_def]
  refine mul_le_mul_of_nonneg_left ?_ (hw i)
  have h1 : α * max (t (x i) - s i) 0 ≤ α * q i := mul_le_mul_of_nonneg_left hq_ge hα₀
  have h2 : (1 - α) * max (s i - t (x i)) 0 ≤ (1 - α) * p i :=
    mul_le_mul_of_nonneg_left hp_ge (sub_nonneg.mpr hα₁)
  linarith

/-- The empirical Fenchel conjugate
$\mathcal{R}^*(\gamma) = \sup_{t : \mathcal{X} \to \mathbb{R}} \left(\sum_{i=1}^n \gamma_i t(x_i)
- \mathcal{R}(t)\right)$ of $\mathcal{R}$ at sample points $x_1, \dots, x_n$. -/
noncomputable def empiricalFenchelConjugate {X : Type*} {n : ℕ} (x : Fin n → X)
    (R : (X → ℝ) → ℝ) (γ : Fin n → ℝ) : ℝ :=
  sSup (Set.range fun t : X → ℝ ↦ (∑ i : Fin n, γ i * t (x i)) - R t)

theorem empiricalFenchelConjugate_def {X : Type*} {n : ℕ} (x : Fin n → X)
    (R : (X → ℝ) → ℝ) (γ : Fin n → ℝ) :
    empiricalFenchelConjugate x R γ =
      sSup (Set.range fun t : X → ℝ ↦ (∑ i : Fin n, γ i * t (x i)) - R t) := by
  rw [empiricalFenchelConjugate]

/-- Domain predicate stating that $\left\{\sum_{i=1}^n \gamma_i t(x_i) - \mathcal{R}(t) :
t \in \mathcal{X} \to \mathbb{R}\right\}$ is bounded above in $\mathbb{R}$. -/
def IsConjugateBounded {X : Type*} {n : ℕ} (x : Fin n → X)
    (R : (X → ℝ) → ℝ) (γ : Fin n → ℝ) : Prop :=
  BddAbove (Set.range fun t : X → ℝ ↦ (∑ i : Fin n, γ i * t (x i)) - R t)

theorem IsConjugateBounded_def {X : Type*} {n : ℕ} (x : Fin n → X)
    (R : (X → ℝ) → ℝ) (γ : Fin n → ℝ) :
    IsConjugateBounded x R γ ↔
      BddAbove (Set.range fun t : X → ℝ ↦ (∑ i : Fin n, γ i * t (x i)) - R t) := by
  rw [IsConjugateBounded]

/-- Fenchel-Young inequality for `empiricalFenchelConjugate`: when `IsConjugateBounded x R γ`
holds, $\sum_{i=1}^n \gamma_i t(x_i) - \mathcal{R}(t) \le \mathcal{R}^*(\gamma)$ for every
$t : \mathcal{X} \to \mathbb{R}$. -/
theorem sub_le_empiricalFenchelConjugate {X : Type*} {n : ℕ} {x : Fin n → X}
    {R : (X → ℝ) → ℝ} {γ : Fin n → ℝ} (hbdd : IsConjugateBounded x R γ) (t : X → ℝ) :
    (∑ i : Fin n, γ i * t (x i)) - R t ≤ empiricalFenchelConjugate x R γ := by
  rw [empiricalFenchelConjugate_def]
  rw [IsConjugateBounded_def] at hbdd
  exact le_csSup hbdd (Set.mem_range_self t)

/-- The box feasible set $\{\lambda \in \mathbb{R}^n : -\alpha \le \lambda_i \le 1 - \alpha\}$ of
the dual quantile regression problem. -/
def weightedQuantileDualFeasibleSet (n : ℕ) (α : ℝ) : Set (Fin n → ℝ) :=
  {lam : Fin n → ℝ | ∀ i : Fin n, -α ≤ lam i ∧ lam i ≤ 1 - α}

theorem weightedQuantileDualFeasibleSet_def (n : ℕ) (α : ℝ) :
    weightedQuantileDualFeasibleSet n α =
      {lam : Fin n → ℝ | ∀ i : Fin n, -α ≤ lam i ∧ lam i ≤ 1 - α} := by
  rw [weightedQuantileDualFeasibleSet]

@[simp, grind =]
theorem mem_weightedQuantileDualFeasibleSet_iff {n : ℕ} {α : ℝ} {lam : Fin n → ℝ} :
    lam ∈ weightedQuantileDualFeasibleSet n α ↔ ∀ i : Fin n, -α ≤ lam i ∧ lam i ≤ 1 - α := by
  rw [weightedQuantileDualFeasibleSet_def]; rfl

/-- The dual objective $(w \odot \lambda)^\top s - \mathcal{R}^*(w \odot \lambda)$ of regularized
weighted quantile regression. -/
noncomputable def weightedQuantileDualObj {X : Type*} {n : ℕ} (w : Fin n → ℝ)
    (x : Fin n → X) (s : Fin n → ℝ) (R : (X → ℝ) → ℝ) (lam : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, (w i * lam i) * s i) - empiricalFenchelConjugate x R (fun i ↦ w i * lam i)

theorem weightedQuantileDualObj_def {X : Type*} {n : ℕ} (w : Fin n → ℝ)
    (x : Fin n → X) (s : Fin n → ℝ) (R : (X → ℝ) → ℝ) (lam : Fin n → ℝ) :
    weightedQuantileDualObj w x s R lam =
      (∑ i : Fin n, (w i * lam i) * s i) -
        empiricalFenchelConjugate x R (fun i ↦ w i * lam i) := by
  rw [weightedQuantileDualObj]

/-- The Lagrangian $L(p, q, t, \lambda, \mu, \nu)$ of the slack-reformulated weighted quantile
regression problem. -/
def weightedQuantileLagrangian {X : Type*} {n : ℕ} (α : ℝ) (w : Fin n → ℝ) (x : Fin n → X)
    (s : Fin n → ℝ) (R : (X → ℝ) → ℝ) (p q : Fin n → ℝ) (t : X → ℝ)
    (lam μ ν : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, w i * ((1 - α) * p i + α * q i)) + R t +
    (∑ i : Fin n, w i * lam i * (s i - t (x i) - p i + q i)) -
    (∑ i : Fin n, w i * μ i * p i) - (∑ i : Fin n, w i * ν i * q i)

theorem weightedQuantileLagrangian_def {X : Type*} {n : ℕ} (α : ℝ) (w : Fin n → ℝ)
    (x : Fin n → X) (s : Fin n → ℝ) (R : (X → ℝ) → ℝ) (p q : Fin n → ℝ) (t : X → ℝ)
    (lam μ ν : Fin n → ℝ) :
    weightedQuantileLagrangian α w x s R p q t lam μ ν =
      (∑ i : Fin n, w i * ((1 - α) * p i + α * q i)) + R t +
        (∑ i : Fin n, w i * lam i * (s i - t (x i) - p i + q i)) -
        (∑ i : Fin n, w i * μ i * p i) - (∑ i : Fin n, w i * ν i * q i) := by
  rw [weightedQuantileLagrangian]

/-- Separable decomposition of the Lagrangian into linear terms in $p$, linear terms in $q$, and
the Fenchel conjugate term in $t$. -/
theorem weightedQuantileLagrangian_eq {X : Type*} {n : ℕ} (α : ℝ) (w : Fin n → ℝ)
    (x : Fin n → X) (s : Fin n → ℝ) (R : (X → ℝ) → ℝ) (p q : Fin n → ℝ) (t : X → ℝ)
    (lam μ ν : Fin n → ℝ) :
    weightedQuantileLagrangian α w x s R p q t lam μ ν =
      (∑ i : Fin n, w i * ((1 - α) - lam i - μ i) * p i) +
      (∑ i : Fin n, w i * (α + lam i - ν i) * q i) +
      (∑ i : Fin n, (w i * lam i) * s i) +
      (R t - ∑ i : Fin n, (w i * lam i) * t (x i)) := by
  rw [weightedQuantileLagrangian_def]
  have hsum :
      (∑ i : Fin n, w i * ((1 - α) * p i + α * q i)) +
        (∑ i : Fin n, w i * lam i * (s i - t (x i) - p i + q i)) -
        (∑ i : Fin n, w i * μ i * p i) - (∑ i : Fin n, w i * ν i * q i) =
      (∑ i : Fin n, w i * ((1 - α) - lam i - μ i) * p i) +
      (∑ i : Fin n, w i * (α + lam i - ν i) * q i) +
      (∑ i : Fin n, (w i * lam i) * s i) - (∑ i : Fin n, (w i * lam i) * t (x i)) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Stationarity of the Lagrangian in $(p, q)$ under dual multiplier non-negativity
$\mu_i = (1 - \alpha) - \lambda_i \ge 0$ and $\nu_i = \alpha + \lambda_i \ge 0$ is equivalent to
$\lambda \in [-\alpha, 1 - \alpha]^n$. -/
theorem dualMultipliers_nonneg_iff_mem_dualFeasibleSet {n : ℕ} (α : ℝ) (lam : Fin n → ℝ) :
    (∀ i : Fin n, 0 ≤ (1 - α) - lam i ∧ 0 ≤ α + lam i) ↔
      lam ∈ weightedQuantileDualFeasibleSet n α := by
  rw [mem_weightedQuantileDualFeasibleSet_iff]
  refine forall_congr' fun i ↦ ?_
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Lagrangian infeasibility ($-\infty$ case of Proposition F.1, `appendix.tex:955-975`): whenever
some coordinate $i$ with $w_i \ne 0$ violates either $(1 - \alpha) - \lambda_i - \mu_i = 0$ or
$\alpha + \lambda_i - \nu_i = 0$, the Lagrangian is unbounded below over $(p, q, t)$. -/
theorem not_bddBelow_weightedQuantileLagrangian_of_ne {X : Type*} {n : ℕ} (α : ℝ)
    (w : Fin n → ℝ) (x : Fin n → X) (s : Fin n → ℝ) (R : (X → ℝ) → ℝ)
    (lam μ ν : Fin n → ℝ)
    (hne : ∃ i : Fin n, w i ≠ 0 ∧ ((1 - α) - lam i - μ i ≠ 0 ∨ α + lam i - ν i ≠ 0)) :
    ¬ BddBelow (Set.range fun pqt : (Fin n → ℝ) × (Fin n → ℝ) × (X → ℝ) ↦
      weightedQuantileLagrangian α w x s R pqt.1 pqt.2.1 pqt.2.2 lam μ ν) := by
  classical
  rintro ⟨m, hm⟩
  obtain ⟨i, hwi, hi⟩ := hne
  set base : ℝ := (∑ j : Fin n, (w j * lam j) * s j) + R 0
  rcases hi with hp_ne | hq_ne
  · set a : ℝ := w i * ((1 - α) - lam i - μ i)
    have ha : a ≠ 0 := mul_ne_zero hwi hp_ne
    set c : ℝ := (m - 1 - base) / a
    let p0 : Fin n → ℝ := fun j ↦ if j = i then c else 0
    have hmem : weightedQuantileLagrangian α w x s R p0 0 0 lam μ ν ∈
        Set.range (fun pqt : (Fin n → ℝ) × (Fin n → ℝ) × (X → ℝ) ↦
          weightedQuantileLagrangian α w x s R pqt.1 pqt.2.1 pqt.2.2 lam μ ν) :=
      ⟨(p0, 0, 0), rfl⟩
    have hle := hm hmem
    rw [weightedQuantileLagrangian_eq] at hle
    have hp_sum :
        (∑ j : Fin n, w j * ((1 - α) - lam j - μ j) * p0 j) = a * c := by
      have hsingle : ∀ j : Fin n,
          w j * ((1 - α) - lam j - μ j) * p0 j = if j = i then a * c else 0 := by
        intro j
        by_cases hj : j = i
        · subst hj; simp [p0, a]
        · simp [p0, hj]
      simp_rw [hsingle]
      exact (Finset.sum_ite_eq' Finset.univ i (fun _ ↦ a * c)).trans
        (ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i) h)
    have hq_sum : (∑ j : Fin n, w j * (α + lam j - ν j) * (0 : Fin n → ℝ) j) = 0 := by simp
    have ht_sum : (∑ j : Fin n, (w j * lam j) * (0 : X → ℝ) (x j)) = 0 := by simp
    rw [hp_sum, hq_sum, ht_sum] at hle
    have hac : a * c = m - 1 - base := mul_div_cancel₀ _ ha
    linarith
  · set b : ℝ := w i * (α + lam i - ν i)
    have hb : b ≠ 0 := mul_ne_zero hwi hq_ne
    set c : ℝ := (m - 1 - base) / b
    let q0 : Fin n → ℝ := fun j ↦ if j = i then c else 0
    have hmem : weightedQuantileLagrangian α w x s R 0 q0 0 lam μ ν ∈
        Set.range (fun pqt : (Fin n → ℝ) × (Fin n → ℝ) × (X → ℝ) ↦
          weightedQuantileLagrangian α w x s R pqt.1 pqt.2.1 pqt.2.2 lam μ ν) :=
      ⟨(0, q0, 0), rfl⟩
    have hle := hm hmem
    rw [weightedQuantileLagrangian_eq] at hle
    have hp_sum : (∑ j : Fin n, w j * ((1 - α) - lam j - μ j) * (0 : Fin n → ℝ) j) = 0 := by simp
    have hq_sum :
        (∑ j : Fin n, w j * (α + lam j - ν j) * q0 j) = b * c := by
      have hsingle : ∀ j : Fin n,
          w j * (α + lam j - ν j) * q0 j = if j = i then b * c else 0 := by
        intro j
        by_cases hj : j = i
        · subst hj; simp [q0, b]
        · simp [q0, hj]
      simp_rw [hsingle]
      exact (Finset.sum_ite_eq' Finset.univ i (fun _ ↦ b * c)).trans
        (ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i) h)
    have ht_sum : (∑ j : Fin n, (w j * lam j) * (0 : X → ℝ) (x j)) = 0 := by simp
    rw [hp_sum, hq_sum, ht_sum] at hle
    have hbc : b * c = m - 1 - base := mul_div_cancel₀ _ hb
    linarith

/-- Exact Lagrangian boundedness characterization for Proposition F.1: when $w_i > 0$ for all $i$
and the Fenchel conjugate at $w \odot \lambda$ is bounded above, the Lagrangian is bounded below
over $(p, q, t)$ if and only if $\mu_i = (1 - \alpha) - \lambda_i$ and $\nu_i = \alpha + \lambda_i$
for all $i$ (which, together with $\mu_i, \nu_i \ge 0$, forces $\lambda \in [-\alpha,
1 - \alpha]^n$). -/
theorem bddBelow_weightedQuantileLagrangian_iff {X : Type*} {n : ℕ} (α : ℝ)
    {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (x : Fin n → X) (s : Fin n → ℝ) (R : (X → ℝ) → ℝ)
    (lam μ ν : Fin n → ℝ) (hbdd : IsConjugateBounded x R (fun i ↦ w i * lam i)) :
    BddBelow (Set.range fun pqt : (Fin n → ℝ) × (Fin n → ℝ) × (X → ℝ) ↦
        weightedQuantileLagrangian α w x s R pqt.1 pqt.2.1 pqt.2.2 lam μ ν) ↔
      ∀ i : Fin n, μ i = (1 - α) - lam i ∧ ν i = α + lam i := by
  constructor
  · intro hlow i
    by_contra hnot
    apply not_bddBelow_weightedQuantileLagrangian_of_ne α w x s R lam μ ν
    · refine ⟨i, ne_of_gt (hw i), ?_⟩
      by_cases h1 : (1 - α) - lam i - μ i = 0
      · right; intro h2; exact hnot ⟨by linarith, by linarith⟩
      · left; exact h1
    · exact hlow
  · intro hstat
    refine ⟨(∑ i : Fin n, (w i * lam i) * s i) -
      empiricalFenchelConjugate x R (fun i ↦ w i * lam i), ?_⟩
    rintro _ ⟨⟨p, q, t⟩, rfl⟩
    dsimp only
    rw [weightedQuantileLagrangian_eq]
    have hp0 : (∑ i : Fin n, w i * ((1 - α) - lam i - μ i) * p i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [(hstat i).1]; ring
    have hq0 : (∑ i : Fin n, w i * (α + lam i - ν i) * q i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [(hstat i).2]; ring
    have hconj := sub_le_empiricalFenchelConjugate hbdd t
    linarith

/-- Lagrangian derivation of the dual objective: when $\mu_i = (1 - \alpha) - \lambda_i$ and
$\nu_i = \alpha + \lambda_i$, the infimum of `weightedQuantileLagrangian` over all primal
variables $(p, q, t)$ equals `weightedQuantileDualObj w x s R lam`. -/
theorem csInf_weightedQuantileLagrangian_eq_dualObj {X : Type*} {n : ℕ} (α : ℝ)
    (w : Fin n → ℝ) (x : Fin n → X) (s : Fin n → ℝ) (R : (X → ℝ) → ℝ)
    (lam : Fin n → ℝ) (hbdd : IsConjugateBounded x R (fun i ↦ w i * lam i)) :
    sInf (Set.range fun pqt : (Fin n → ℝ) × (Fin n → ℝ) × (X → ℝ) ↦
      weightedQuantileLagrangian α w x s R pqt.1 pqt.2.1 pqt.2.2 lam
        (fun i ↦ (1 - α) - lam i) (fun i ↦ α + lam i)) =
      weightedQuantileDualObj w x s R lam := by
  set C := ∑ i : Fin n, (w i * lam i) * s i
  set f : (X → ℝ) → ℝ := fun t ↦ (∑ i : Fin n, (w i * lam i) * t (x i)) - R t
  have hrange :
      (Set.range fun pqt : (Fin n → ℝ) × (Fin n → ℝ) × (X → ℝ) ↦
        weightedQuantileLagrangian α w x s R pqt.1 pqt.2.1 pqt.2.2 lam
          (fun i ↦ (1 - α) - lam i) (fun i ↦ α + lam i)) =
      Set.range (fun t : X → ℝ ↦ C - f t) := by
    ext y
    simp only [Set.mem_range, Prod.exists, weightedQuantileLagrangian_eq, C, f]
    refine ⟨fun ⟨p, q, t, h⟩ ↦ ⟨t, by rw [← h]; simp [sub_self]; ring⟩,
      fun ⟨t, h⟩ ↦ ⟨0, 0, t, by rw [← h]; simp [sub_self]; ring⟩⟩
  rw [hrange]
  have hdual : weightedQuantileDualObj w x s R lam = C - sSup (Set.range f) := by
    rw [weightedQuantileDualObj_def, empiricalFenchelConjugate_def]
  rw [hdual]
  have hlow : ∀ y ∈ Set.range (fun t : X → ℝ ↦ C - f t), C - sSup (Set.range f) ≤ y := by
    rintro _ ⟨t, rfl⟩
    rw [IsConjugateBounded_def] at hbdd
    exact sub_le_sub_left (le_csSup hbdd (Set.mem_range_self t)) C
  have hbdd_below : BddBelow (Set.range fun t : X → ℝ ↦ C - f t) := ⟨C - sSup (Set.range f), hlow⟩
  apply le_antisymm
  · have hsup_le : sSup (Set.range f) ≤ C - sInf (Set.range fun t : X → ℝ ↦ C - f t) := by
      refine csSup_le (Set.range_nonempty f) ?_
      rintro _ ⟨t, rfl⟩
      have hle := csInf_le hbdd_below (Set.mem_range_self t)
      linarith
    rwa [le_sub_comm]
  · exact le_csInf (Set.range_nonempty fun t : X → ℝ ↦ C - f t) hlow

/-- Weak duality for regularized weighted quantile regression: for any dual-feasible
$\lambda \in [-\alpha, 1 - \alpha]^n$ with bounded Fenchel conjugate and any primal threshold
function $t : \mathcal{X} \to \mathbb{R}$ (with $w_i \ge 0$), the dual objective is bounded above
by the primal objective. -/
theorem weightedQuantileDualObj_le_weightedQuantilePrimalObj {X : Type*} {n : ℕ} {α : ℝ}
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (x : Fin n → X) (s : Fin n → ℝ)
    (R : (X → ℝ) → ℝ) {lam : Fin n → ℝ} (hlam : lam ∈ weightedQuantileDualFeasibleSet n α)
    (hbdd : IsConjugateBounded x R (fun i ↦ w i * lam i)) (t : X → ℝ) :
    weightedQuantileDualObj w x s R lam ≤ weightedQuantilePrimalObj α w x s R t := by
  rw [weightedQuantileDualObj_def, weightedQuantilePrimalObj_def]
  have hconj := sub_le_empiricalFenchelConjugate hbdd t
  have hsum :
      ∑ i : Fin n, w i * (lam i * (s i - t (x i))) ≤
        ∑ i : Fin n, w i * pinballLoss α (t (x i)) (s i) :=
    Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (mul_sub_le_pinballLoss (hlam i) (t (x i)) (s i)) (hw i)
  have hlin :
      (∑ i : Fin n, (w i * lam i) * s i) - (∑ i : Fin n, (w i * lam i) * t (x i)) =
        ∑ i : Fin n, w i * (lam i * (s i - t (x i))) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-! ### Section 2: RKHS Gram Matrix Quadratic Fenchel Conjugate (Remark F.1) -/

/-- For any positive semidefinite Gram matrix $K \in \mathbb{R}^{n \times n}$, regularization
weight $\lambda > 0$, dual vector $\gamma \in \mathbb{R}^n$, and expansion coefficients
$c \in \mathbb{R}^n$,
$\gamma^\top K c - \lambda c^\top K c \le \frac{1}{4\lambda} \gamma^\top K \gamma$. -/
theorem rkhsQuadraticObj_le {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) (γ c : Fin n → ℝ) :
    dotProduct γ (K.mulVec c) - lam * dotProduct c (K.mulVec c) ≤
      (1 / (4 * lam)) * dotProduct γ (K.mulVec γ) := by
  set a : ℝ := 1 / (2 * lam)
  have hnonneg : 0 ≤ dotProduct (c - a • γ) (K.mulVec (c - a • γ)) := by
    simpa using hK.dotProduct_mulVec_nonneg (c - a • γ)
  have hsymm : dotProduct c (K.mulVec γ) = dotProduct γ (K.mulVec c) := by
    simpa using hK.isHermitian.star_dotProduct_mulVec_comm c γ
  have hexpand :
      dotProduct (c - a • γ) (K.mulVec (c - a • γ)) =
        dotProduct c (K.mulVec c) - 2 * a * dotProduct γ (K.mulVec c) +
          a ^ 2 * dotProduct γ (K.mulVec γ) := by
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct,
      dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hsymm]
    ring
  have hmul : 0 ≤ lam * dotProduct (c - a • γ) (K.mulVec (c - a • γ)) :=
    mul_nonneg hlam.le hnonneg
  rw [hexpand] at hmul
  have hlam0 : lam ≠ 0 := ne_of_gt hlam
  have hid :
      lam * (dotProduct c (K.mulVec c) - 2 * a * dotProduct γ (K.mulVec c) +
        a ^ 2 * dotProduct γ (K.mulVec γ)) =
      (1 / (4 * lam)) * dotProduct γ (K.mulVec γ) -
        (dotProduct γ (K.mulVec c) - lam * dotProduct c (K.mulVec c)) := by
    dsimp [a]; field_simp [hlam0]; ring
  linarith

/-- At $c = \frac{1}{2\lambda} \gamma$, the RKHS quadratic conjugate objective achieves the upper
bound $\frac{1}{4\lambda} \gamma^\top K \gamma$. -/
theorem rkhsQuadraticObj_eval_opt {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    {lam : ℝ} (hlam : 0 < lam) (γ : Fin n → ℝ) :
    dotProduct γ (K.mulVec ((1 / (2 * lam)) • γ)) -
      lam * dotProduct ((1 / (2 * lam)) • γ) (K.mulVec ((1 / (2 * lam)) • γ)) =
      (1 / (4 * lam)) * dotProduct γ (K.mulVec γ) := by
  have hlam0 : lam ≠ 0 := ne_of_gt hlam
  simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  field_simp [hlam0]; ring

/-- Closed-form Fenchel conjugate for an RKHS regularizer $\mathcal{R}(c) = \lambda c^\top K c$
with positive semidefinite Gram matrix $K$:
$\sup_{c \in \mathbb{R}^n} (\gamma^\top K c - \lambda c^\top K c) =
\frac{1}{4\lambda} \gamma^\top K \gamma$. -/
theorem rkhsQuadraticConjugate_eq {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) (γ : Fin n → ℝ) :
    sSup (Set.range fun c : Fin n → ℝ ↦
      dotProduct γ (K.mulVec c) - lam * dotProduct c (K.mulVec c)) =
      (1 / (4 * lam)) * dotProduct γ (K.mulVec γ) := by
  apply le_antisymm
  · refine csSup_le ⟨_, Set.mem_range_self (0 : Fin n → ℝ)⟩ ?_
    rintro _ ⟨c, rfl⟩; exact rkhsQuadraticObj_le hK hlam γ c
  · rw [← rkhsQuadraticObj_eval_opt K hlam γ]
    refine le_csSup ⟨(1 / (4 * lam)) * dotProduct γ (K.mulVec γ), ?_⟩
      (Set.mem_range_self ((1 / (2 * lam)) • γ))
    rintro _ ⟨c, rfl⟩; exact rkhsQuadraticObj_le hK hlam γ c

/-! ### Section 3: Primal-Dual Solution Characterization, Monotonicity, and Algorithm F.1 -/

/-- Under strong duality between a primal solution $\hat{t}$ and a dual-feasible solution
$\hat{\lambda} \in [-\alpha, 1 - \alpha]^n$, complementary slackness holds at every coordinate
$k$ with $w_k > 0$: $\hat{\lambda}_k (s_k - \hat{t}(x_k)) = \ell_\alpha(\hat{t}(x_k), s_k)$. -/
theorem mul_sub_eq_pinballLoss_of_strongDuality {X : Type*} {n : ℕ} {α : ℝ}
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) {x : Fin n → X} {s : Fin n → ℝ} {R : (X → ℝ) → ℝ}
    {t_hat : X → ℝ} {lam_hat : Fin n → ℝ} (hlam : lam_hat ∈ weightedQuantileDualFeasibleSet n α)
    (hbdd : IsConjugateBounded x R (fun i ↦ w i * lam_hat i))
    (hstrong : weightedQuantilePrimalObj α w x s R t_hat =
      weightedQuantileDualObj w x s R lam_hat) {k : Fin n} (hwk : 0 < w k) :
    lam_hat k * (s k - t_hat (x k)) = pinballLoss α (t_hat (x k)) (s k) := by
  have hconj := sub_le_empiricalFenchelConjugate hbdd t_hat
  have hterm_le : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      w i * (lam_hat i * (s i - t_hat (x i))) ≤ w i * pinballLoss α (t_hat (x i)) (s i) :=
    fun i _ ↦ mul_le_mul_of_nonneg_left
      (mul_sub_le_pinballLoss (hlam i) (t_hat (x i)) (s i)) (hw i)
  have hsum_le := Finset.sum_le_sum hterm_le
  have hlin :
      (∑ i : Fin n, (w i * lam_hat i) * s i) - (∑ i : Fin n, (w i * lam_hat i) * t_hat (x i)) =
        ∑ i : Fin n, w i * (lam_hat i * (s i - t_hat (x i))) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [weightedQuantilePrimalObj_def, weightedQuantileDualObj_def] at hstrong
  have hsum_eq :
      ∑ i : Fin n, w i * (lam_hat i * (s i - t_hat (x i))) =
        ∑ i : Fin n, w i * pinballLoss α (t_hat (x i)) (s i) := by linarith
  exact mul_left_cancel₀ (ne_of_gt hwk)
    ((Finset.sum_eq_sum_iff_of_le hterm_le).mp hsum_eq k (Finset.mem_univ k))

/-- Under strong duality, if $s_k < \hat{t}(x_k)$ and $w_k > 0$, then
$\hat{\lambda}_k = -\alpha$. -/
theorem dualOpt_eq_neg_alpha_of_lt {X : Type*} {n : ℕ} {α : ℝ}
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) {x : Fin n → X} {s : Fin n → ℝ} {R : (X → ℝ) → ℝ}
    {t_hat : X → ℝ} {lam_hat : Fin n → ℝ} (hlam : lam_hat ∈ weightedQuantileDualFeasibleSet n α)
    (hbdd : IsConjugateBounded x R (fun i ↦ w i * lam_hat i))
    (hstrong : weightedQuantilePrimalObj α w x s R t_hat =
      weightedQuantileDualObj w x s R lam_hat)
    {k : Fin n} (hwk : 0 < w k) (hlt : s k < t_hat (x k)) : lam_hat k = -α :=
  ((mul_sub_eq_pinballLoss_iff α (lam_hat k) (t_hat (x k)) (s k)).mp
    (mul_sub_eq_pinballLoss_of_strongDuality hw hlam hbdd hstrong hwk)).1 hlt

/-- For any dual-feasible solution $\hat{\lambda}$, if $s_k = \hat{t}(x_k)$, then
$\hat{\lambda}_k \in [-\alpha, 1 - \alpha]$ and $\hat{\lambda}_k (s_k - \hat{t}(x_k)) = 0$. -/
theorem dualOpt_mem_Icc_of_eq {X : Type*} {n : ℕ} {α : ℝ}
    {x : Fin n → X} {s : Fin n → ℝ} {t_hat : X → ℝ} {lam_hat : Fin n → ℝ}
    (hlam : lam_hat ∈ weightedQuantileDualFeasibleSet n α)
    {k : Fin n} (heq : s k = t_hat (x k)) :
    lam_hat k ∈ Set.Icc (-α) (1 - α) ∧ lam_hat k * (s k - t_hat (x k)) = 0 :=
  ⟨hlam k, by rw [heq, sub_self, mul_zero]⟩

/-- Under strong duality, if $\hat{t}(x_k) < s_k$ and $w_k > 0$, then
$\hat{\lambda}_k = 1 - \alpha$. -/
theorem dualOpt_eq_one_sub_alpha_of_gt {X : Type*} {n : ℕ} {α : ℝ}
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) {x : Fin n → X} {s : Fin n → ℝ} {R : (X → ℝ) → ℝ}
    {t_hat : X → ℝ} {lam_hat : Fin n → ℝ} (hlam : lam_hat ∈ weightedQuantileDualFeasibleSet n α)
    (hbdd : IsConjugateBounded x R (fun i ↦ w i * lam_hat i))
    (hstrong : weightedQuantilePrimalObj α w x s R t_hat =
      weightedQuantileDualObj w x s R lam_hat)
    {k : Fin n} (hwk : 0 < w k) (hgt : t_hat (x k) < s k) :
    lam_hat k = 1 - α :=
  ((mul_sub_eq_pinballLoss_iff α (lam_hat k) (t_hat (x k)) (s k)).mp
    (mul_sub_eq_pinballLoss_of_strongDuality hw hlam hbdd hstrong hwk)).2 hgt

/-- The primal prediction region $\hat{C}(x_n) = \{y : s(x_n, y) \le \hat{t}(x_n)\}$. -/
def primalPredictionRegion {X Y : Type*} (score : X → Y → ℝ) (t_hat : X → ℝ) (xn : X) : Set Y :=
  {y : Y | score xn y ≤ t_hat xn}

theorem primalPredictionRegion_def {X Y : Type*} (score : X → Y → ℝ) (t_hat : X → ℝ) (xn : X) :
    primalPredictionRegion score t_hat xn = {y : Y | score xn y ≤ t_hat xn} := by
  rw [primalPredictionRegion]

@[simp, grind =]
theorem mem_primalPredictionRegion_iff {X Y : Type*} {score : X → Y → ℝ} {t_hat : X → ℝ}
    {xn : X} {y : Y} : y ∈ primalPredictionRegion score t_hat xn ↔ score xn y ≤ t_hat xn := by
  rw [primalPredictionRegion_def]; rfl

/-- The dual prediction region
$\hat{C}^*(x_n) = \{y : \hat{\lambda}_n(s(x_n, y)) < 1 - \alpha\}$. -/
def dualPredictionRegion {X Y : Type*} (α : ℝ) (score : X → Y → ℝ)
    (lam_n : ℝ → ℝ) (xn : X) : Set Y := {y : Y | lam_n (score xn y) < 1 - α}

theorem dualPredictionRegion_def {X Y : Type*} (α : ℝ) (score : X → Y → ℝ)
    (lam_n : ℝ → ℝ) (xn : X) :
    dualPredictionRegion α score lam_n xn = {y : Y | lam_n (score xn y) < 1 - α} := by
  rw [dualPredictionRegion]

@[simp, grind =]
theorem mem_dualPredictionRegion_iff {X Y : Type*} {α : ℝ} {score : X → Y → ℝ}
    {lam_n : ℝ → ℝ} {xn : X} {y : Y} :
    y ∈ dualPredictionRegion α score lam_n xn ↔ lam_n (score xn y) < 1 - α := by
  rw [dualPredictionRegion_def]; rfl

/-- Under strong duality with $w_k > 0$, any point satisfying the strict dual threshold condition
$\hat{\lambda}_k < 1 - \alpha$ satisfies the primal threshold condition $s_k \le \hat{t}(x_k)$. -/
theorem mem_primal_of_dualOpt_lt {X : Type*} {n : ℕ} {α : ℝ}
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) {x : Fin n → X} {s : Fin n → ℝ} {R : (X → ℝ) → ℝ}
    {t_hat : X → ℝ} {lam_hat : Fin n → ℝ} (hlam : lam_hat ∈ weightedQuantileDualFeasibleSet n α)
    (hbdd : IsConjugateBounded x R (fun i ↦ w i * lam_hat i))
    (hstrong : weightedQuantilePrimalObj α w x s R t_hat =
      weightedQuantileDualObj w x s R lam_hat)
    {k : Fin n} (hwk : 0 < w k) (hlt : lam_hat k < 1 - α) : s k ≤ t_hat (x k) := by
  by_contra hnot
  have heq := dualOpt_eq_one_sub_alpha_of_gt hw hlam hbdd hstrong hwk (not_le.mp hnot)
  exact lt_irrefl (1 - α) (heq ▸ hlt)

/-- Under strong duality with $w_k > 0$, any point strictly inside the primal threshold
($s_k < \hat{t}(x_k)$) satisfies $\hat{\lambda}_k < 1 - \alpha$. -/
theorem dualOpt_lt_of_score_lt {X : Type*} {n : ℕ} {α : ℝ}
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) {x : Fin n → X} {s : Fin n → ℝ} {R : (X → ℝ) → ℝ}
    {t_hat : X → ℝ} {lam_hat : Fin n → ℝ} (hlam : lam_hat ∈ weightedQuantileDualFeasibleSet n α)
    (hbdd : IsConjugateBounded x R (fun i ↦ w i * lam_hat i))
    (hstrong : weightedQuantilePrimalObj α w x s R t_hat =
      weightedQuantileDualObj w x s R lam_hat)
    {k : Fin n} (hwk : 0 < w k) (hlt : s k < t_hat (x k)) : lam_hat k < 1 - α := by
  have heq := dualOpt_eq_neg_alpha_of_lt hw hlam hbdd hstrong hwk hlt
  rw [heq]; linarith

/-- Exact difference of the dual objective under a perturbation of the $k$-th score parameter. -/
theorem weightedQuantileDualObj_update_sub {X : Type*} {n : ℕ} (w : Fin n → ℝ)
    (x : Fin n → X) (s₀ : Fin n → ℝ) (R : (X → ℝ) → ℝ) (k : Fin n) (sn₁ sn₂ : ℝ)
    (lam : Fin n → ℝ) :
    weightedQuantileDualObj w x (Function.update s₀ k sn₂) R lam -
      weightedQuantileDualObj w x (Function.update s₀ k sn₁) R lam =
      w k * lam k * (sn₂ - sn₁) := by
  rw [weightedQuantileDualObj_def, weightedQuantileDualObj_def]
  rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
  have hsum :
      (∑ i : Fin n, ((w i * lam i) * Function.update s₀ k sn₂ i -
        (w i * lam i) * Function.update s₀ k sn₁ i)) =
      (w k * lam k) * Function.update s₀ k sn₂ k -
        (w k * lam k) * Function.update s₀ k sn₁ k :=
    Finset.sum_eq_single k (fun i _ hik ↦ by simp [Function.update_of_ne hik])
      (fun hk ↦ (hk (Finset.mem_univ k)).elim)
  rw [hsum, Function.update_self, Function.update_self, ← mul_sub]

/-- Monotone-operator inequality for the $k$-th dual optimal coordinate as a function of $s_k$:
$0 \le (s_n' - s_n)(\hat{\lambda}_k(s_n') - \hat{\lambda}_k(s_n))$. -/
theorem mul_sub_dualOpt_coord_nonneg {X : Type*} {n : ℕ} {α : ℝ}
    {w : Fin n → ℝ} {x : Fin n → X} {s₀ : Fin n → ℝ} {R : (X → ℝ) → ℝ}
    {k : Fin n} (hwk : 0 < w k) {lam_hat : ℝ → Fin n → ℝ}
    (hfeas : ∀ sn : ℝ, lam_hat sn ∈ weightedQuantileDualFeasibleSet n α)
    (hopt : ∀ sn : ℝ, ∀ lam ∈ weightedQuantileDualFeasibleSet n α,
      weightedQuantileDualObj w x (Function.update s₀ k sn) R lam ≤
        weightedQuantileDualObj w x (Function.update s₀ k sn) R (lam_hat sn))
    (sn sn' : ℝ) : 0 ≤ (sn' - sn) * (lam_hat sn' k - lam_hat sn k) := by
  have h1 := hopt sn (lam_hat sn') (hfeas sn')
  have h2 := hopt sn' (lam_hat sn) (hfeas sn)
  have hdiff1 := weightedQuantileDualObj_update_sub w x s₀ R k sn sn' (lam_hat sn)
  have hdiff2 := weightedQuantileDualObj_update_sub w x s₀ R k sn sn' (lam_hat sn')
  have hmul : 0 ≤ w k * ((sn' - sn) * (lam_hat sn' k - lam_hat sn k)) := by linarith
  exact nonneg_of_mul_nonneg_right hmul hwk

/-- Monotonicity of the $k$-th dual optimal solution coordinate $\hat{\lambda}_k(s_k)$ with
respect to the $k$-th score parameter $s_k$ when $w_k > 0$. -/
theorem monotone_dualOpt_coord {X : Type*} {n : ℕ} {α : ℝ}
    {w : Fin n → ℝ} {x : Fin n → X} {s₀ : Fin n → ℝ} {R : (X → ℝ) → ℝ}
    {k : Fin n} (hwk : 0 < w k) {lam_hat : ℝ → Fin n → ℝ}
    (hfeas : ∀ sn : ℝ, lam_hat sn ∈ weightedQuantileDualFeasibleSet n α)
    (hopt : ∀ sn : ℝ, ∀ lam ∈ weightedQuantileDualFeasibleSet n α,
      weightedQuantileDualObj w x (Function.update s₀ k sn) R lam ≤
        weightedQuantileDualObj w x (Function.update s₀ k sn) R (lam_hat sn)) :
    Monotone (fun sn : ℝ ↦ lam_hat sn k) := by
  intro sn sn' hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · have hprod := mul_sub_dualOpt_coord_nonneg hwk hfeas hopt sn sn'
    have hdiff := nonneg_of_mul_nonneg_right hprod (sub_pos.mpr hlt)
    linarith

/-- Binary-search dual score threshold $s^* = \sup\{s_n : \hat{\lambda}_n(s_n) < 1 - \alpha\}$
from Algorithm F.1 (`appendix.tex:444-463`). -/
noncomputable def dualScoreThreshold (α : ℝ) (lam_n : ℝ → ℝ) : ℝ :=
  sSup {sn : ℝ | lam_n sn < 1 - α}

theorem dualScoreThreshold_def (α : ℝ) (lam_n : ℝ → ℝ) :
    dualScoreThreshold α lam_n = sSup {sn : ℝ | lam_n sn < 1 - α} := by
  rw [dualScoreThreshold]

/-- Threshold prediction region $\hat{C}^*(x_n) = \{y : s(x_n, y) \le s^*\}$ returned by
Algorithm F.1 (`appendix.tex:463`). -/
def thresholdPredictionRegion {X Y : Type*} (score : X → Y → ℝ) (s_star : ℝ) (xn : X) : Set Y :=
  {y : Y | score xn y ≤ s_star}

theorem thresholdPredictionRegion_def {X Y : Type*} (score : X → Y → ℝ) (s_star : ℝ) (xn : X) :
    thresholdPredictionRegion score s_star xn = {y : Y | score xn y ≤ s_star} := by
  rw [thresholdPredictionRegion]

@[simp, grind =]
theorem mem_thresholdPredictionRegion_iff {X Y : Type*} {score : X → Y → ℝ} {s_star : ℝ}
    {xn : X} {y : Y} :
    y ∈ thresholdPredictionRegion score s_star xn ↔ score xn y ≤ s_star := by
  rw [thresholdPredictionRegion_def]; rfl

/-- When `lam_n` is monotone and attains a value `< 1 - α` at some `s_lo` and `≥ 1 - α` at
some `s_hi`, the sublevel set `{sn : ℝ | lam_n sn < 1 - α}` is both `Nonempty` and `BddAbove`. -/
theorem dualScoreSublevel_nonempty_bddAbove {α : ℝ} {lam_n : ℝ → ℝ} (hmono : Monotone lam_n)
    {s_lo s_hi : ℝ} (hlo : lam_n s_lo < 1 - α) (hhi : 1 - α ≤ lam_n s_hi) :
    {sn : ℝ | lam_n sn < 1 - α}.Nonempty ∧ BddAbove {sn : ℝ | lam_n sn < 1 - α} := by
  refine ⟨⟨s_lo, hlo⟩, s_hi, fun sn hsn ↦ ?_⟩
  by_contra hlt
  exact absurd (lt_of_le_of_lt (hhi.trans (hmono (not_le.mp hlt).le)) hsn) (lt_irrefl _)

/-- When $\hat{\lambda}_n$ is monotone and the strict sublevel set $\{s_n : \hat{\lambda}_n(s_n) <
1 - \alpha\}$ is nonempty, any score strictly below `dualScoreThreshold α lam_n` belongs to
`dualPredictionRegion α score lam_n xn`. -/
theorem mem_dualPredictionRegion_of_lt_dualScoreThreshold {X Y : Type*} {α : ℝ}
    {score : X → Y → ℝ} {lam_n : ℝ → ℝ} (hmono : Monotone lam_n)
    (hne : {sn : ℝ | lam_n sn < 1 - α}.Nonempty) {xn : X} {y : Y}
    (hlt : score xn y < dualScoreThreshold α lam_n) :
    y ∈ dualPredictionRegion α score lam_n xn := by
  rw [mem_dualPredictionRegion_iff]
  rw [dualScoreThreshold_def] at hlt
  obtain ⟨sn, hsn_mem, hlt_sn⟩ := exists_lt_of_lt_csSup hne hlt
  exact lt_of_le_of_lt (hmono hlt_sn.le) hsn_mem

/-- When the strict sublevel set $\{s_n : \hat{\lambda}_n(s_n) < 1 - \alpha\}$ is bounded above,
every point in `dualPredictionRegion α score lam_n xn` has score at most
`dualScoreThreshold α lam_n`. -/
theorem dualPredictionRegion_subset_thresholdPredictionRegion {X Y : Type*} {α : ℝ}
    (score : X → Y → ℝ) {lam_n : ℝ → ℝ}
    (hbdd : BddAbove {sn : ℝ | lam_n sn < 1 - α}) (xn : X) :
    dualPredictionRegion α score lam_n xn ⊆
      thresholdPredictionRegion score (dualScoreThreshold α lam_n) xn := by
  intro y hy
  rw [mem_dualPredictionRegion_iff] at hy
  rw [mem_thresholdPredictionRegion_iff, dualScoreThreshold_def]
  exact le_csSup hbdd hy

/-- Remark F.2 (`appendix.tex:468-470`): for the absolute-residual nonconformity score
$s(x, y) = |\hat{\mu}(x) - y|$, the threshold prediction region recovers the closed interval
$[\hat{\mu}(x_n) - s^*, \hat{\mu}(x_n) + s^*]$. -/
theorem thresholdPredictionRegion_abs_sub_eq_Icc {X : Type*} (μ_hat : X → ℝ)
    (s_star : ℝ) (xn : X) :
    thresholdPredictionRegion (fun x (y : ℝ) ↦ |μ_hat x - y|) s_star xn =
      Set.Icc (μ_hat xn - s_star) (μ_hat xn + s_star) := by
  ext y
  rw [mem_thresholdPredictionRegion_iff, Set.mem_Icc, abs_sub_comm, abs_le]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-! ### Section 4: Intended-Domain Joint Non-Vacuity Witness (`n = 2`) -/

/-- Non-degenerate intended-domain witness for Propositions F.2 and F.3: for $n = 2$,
uniform positive weights $w = [1/2, 1/2]$, distinct covariates $x : \mathrm{Fin}\,2 \to
\mathrm{Bool}$, $\alpha = 1/2$, scores $s = [-1, 1]$, and quadratic regularizer
$\mathcal{R}(t) = \sum_i w_i t(x_i)^2$, there exist explicit primal and dual solutions
$\hat{t}$ and $\hat{\lambda} \in [-\alpha, 1 - \alpha]^2$ attaining strong duality
(`weightedQuantilePrimalObj = weightedQuantileDualObj`) with `IsConjugateBounded`. -/
theorem exists_strongDuality_twoPoint_witness :
    let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let x : Fin 2 → Bool := ![false, true]
    let s : Fin 2 → ℝ := ![-1, 1]
    let R : (Bool → ℝ) → ℝ := fun t ↦ ∑ i : Fin 2, w i * (t (x i)) ^ 2
    ∃ (t_hat : Bool → ℝ) (lam_hat : Fin 2 → ℝ),
      (∀ i : Fin 2, 0 < w i) ∧
      (∑ i : Fin 2, w i = 1) ∧
      x 0 ≠ x 1 ∧
      IsConvexDirDiff R ∧
      lam_hat ∈ weightedQuantileDualFeasibleSet 2 (1 / 2) ∧
      IsConjugateBounded x R (fun i ↦ w i * lam_hat i) ∧
      (∀ t : Bool → ℝ, weightedQuantilePrimalObj (1 / 2) w x s R t_hat ≤
        weightedQuantilePrimalObj (1 / 2) w x s R t) ∧
      weightedQuantilePrimalObj (1 / 2) w x s R t_hat =
        weightedQuantileDualObj w x s R lam_hat := by
  intro w x s R
  let t_hat : Bool → ℝ := fun b ↦ if b then (1 / 4 : ℝ) else (-1 / 4 : ℝ)
  let lam_hat : Fin 2 → ℝ := ![-1 / 2, 1 / 2]
  refine ⟨t_hat, lam_hat, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [w]
  · simp [w, Fin.sum_univ_two]; norm_num
  · simp [x]
  · exact isConvexDirDiff_weightedSqNorm (fun i ↦ by fin_cases i <;> simp [w]) x
  · rw [mem_weightedQuantileDualFeasibleSet_iff]
    intro i; fin_cases i <;> simp [lam_hat] <;> norm_num
  · rw [IsConjugateBounded_def]
    refine ⟨(1 / 16 : ℝ), ?_⟩
    rintro _ ⟨t, rfl⟩
    simp only [Fin.sum_univ_two, w, x, lam_hat, R, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0 : 0 ≤ (t false + 1 / 4) ^ 2 := sq_nonneg _
    have h1 : 0 ≤ (t true - 1 / 4) ^ 2 := sq_nonneg _
    linarith
  · intro t
    rw [weightedQuantilePrimalObj_def, weightedQuantilePrimalObj_def]
    simp only [Fin.sum_univ_two, w, x, s, R, t_hat, Matrix.cons_val_zero, Matrix.cons_val_one,
      Bool.false_eq_true, ↓reduceIte]
    have hp0 : -(1 / 2 : ℝ) * ((-1 : ℝ) - t false) ≤ pinballLoss (1 / 2) (t false) (-1) :=
      mul_sub_le_pinballLoss ⟨by norm_num, by norm_num⟩ (t false) (-1)
    have hp1 : (1 / 2 : ℝ) * ((1 : ℝ) - t true) ≤ pinballLoss (1 / 2) (t true) 1 :=
      mul_sub_le_pinballLoss ⟨by norm_num, by norm_num⟩ (t true) 1
    have hpin0 : pinballLoss (1 / 2) (-1 / 4 : ℝ) (-1) = 3 / 8 := by
      rw [pinballLoss_eq_of_ge (1 / 2) (-1 / 4) (-1) (by norm_num)]; norm_num
    have hpin1 : pinballLoss (1 / 2) (1 / 4 : ℝ) 1 = 3 / 8 := by
      rw [pinballLoss_eq_of_le (1 / 2) (1 / 4) 1 (by norm_num)]; norm_num
    have hsq0 : 0 ≤ (t false + 1 / 4) ^ 2 := sq_nonneg _
    have hsq1 : 0 ≤ (t true - 1 / 4) ^ 2 := sq_nonneg _
    rw [hpin0, hpin1]
    linarith
  · have hconj : empiricalFenchelConjugate x R (fun i ↦ w i * lam_hat i) = 1 / 16 := by
      rw [empiricalFenchelConjugate_def]
      apply le_antisymm
      · refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨t, rfl⟩
        simp only [Fin.sum_univ_two, w, x, lam_hat, R, Matrix.cons_val_zero, Matrix.cons_val_one]
        have h0 : 0 ≤ (t false + 1 / 4) ^ 2 := sq_nonneg _
        have h1 : 0 ≤ (t true - 1 / 4) ^ 2 := sq_nonneg _
        linarith
      · have hbdd_r : BddAbove (Set.range fun t : Bool → ℝ ↦
            (∑ i : Fin 2, (w i * lam_hat i) * t (x i)) - R t) := by
          refine ⟨(1 / 16 : ℝ), ?_⟩
          rintro _ ⟨t, rfl⟩
          simp only [Fin.sum_univ_two, w, x, lam_hat, R, Matrix.cons_val_zero, Matrix.cons_val_one]
          have h0 : 0 ≤ (t false + 1 / 4) ^ 2 := sq_nonneg _
          have h1 : 0 ≤ (t true - 1 / 4) ^ 2 := sq_nonneg _
          linarith
        have heval : (∑ i : Fin 2, (w i * lam_hat i) * t_hat (x i)) - R t_hat = 1 / 16 := by
          simp [Fin.sum_univ_two, w, x, lam_hat, R, t_hat]
          norm_num
        rw [← heval]
        exact le_csSup hbdd_r (Set.mem_range_self t_hat)
    rw [weightedQuantilePrimalObj_def, weightedQuantileDualObj_def, hconj]
    simp only [Fin.sum_univ_two, w, x, s, lam_hat, R, t_hat, Matrix.cons_val_zero,
      Matrix.cons_val_one, Bool.false_eq_true, ↓reduceIte]
    have hpin0 : pinballLoss (1 / 2) (-1 / 4 : ℝ) (-1) = 3 / 8 := by
      rw [pinballLoss_eq_of_ge (1 / 2) (-1 / 4) (-1) (by norm_num)]; norm_num
    have hpin1 : pinballLoss (1 / 2) (1 / 4 : ℝ) 1 = 3 / 8 := by
      rw [pinballLoss_eq_of_le (1 / 2) (1 / 4) 1 (by norm_num)]; norm_num
    rw [hpin0, hpin1]
    norm_num

end Papers.arxiv_2605_17934
