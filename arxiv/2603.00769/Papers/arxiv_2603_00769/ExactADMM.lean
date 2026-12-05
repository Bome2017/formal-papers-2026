module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haiming Song, Jinda Yang, Yuran Yang,
   Jianhua Yuan, "An Inexact Alternating Direction Method of Multipliers for Constrained
   Parabolic Optimal Distributed Control Problems", arXiv:2603.00769,
   https://arxiv.org/abs/2603.00769. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00769.PenaltySchedules
public import Papers.arxiv_2603_00769.ProblemFormulation

/-!
# Exact ADMM Subproblem Optimality, Descent Estimates, and Linear Convergence Rate

This module formalizes Section 3.2 of Song, Yang, Yang, and Yuan (`arXiv:2603.00769`),
establishing the KKT variational estimates, strong-convexity and $L$-smoothness descent
inequalities, and uniform $M_k$-norm contraction rate $q_1 \in (0, 1)$ for the exact alternating
direction method of multipliers (ADMM) iteration.

## Main declarations

- **Exact ADMM iteration and subproblem solvability**:
  `Papers.«arxiv-2603.00769».IsExactAdmmStep`,
  `Papers.«arxiv-2603.00769».isExactAdmmStep_iff_lpBoxSoft`,
  `Papers.«arxiv-2603.00769».existsUnique_exactAdmmStep`,
  `Papers.«arxiv-2603.00769».IsExactAdmmTraj`,
  `Papers.«arxiv-2603.00769».memSubdiffNonsmoothReg_neg_of_isExactAdmmStep`.
- **Exact ADMM KKT and descent estimates**:
  `Papers.«arxiv-2603.00769».exact_admm_kkt_inner_le`,
  `Papers.«arxiv-2603.00769».exact_admm_kkt_inner_le_succ`,
  `Papers.«arxiv-2603.00769».exact_admm_descent_strong_convex`,
  `Papers.«arxiv-2603.00769».exact_admm_descent_lip`.
- **Uniform $M_k$-norm linear contraction rate**:
  `Papers.«arxiv-2603.00769».exactContractionFactor`,
  `Papers.«arxiv-2603.00769».exactContractionFactor_pos`,
  `Papers.«arxiv-2603.00769».exactContractionFactor_lt_one`,
  `Papers.«arxiv-2603.00769».exact_admm_step_contraction`,
  `Papers.«arxiv-2603.00769».exact_admm_contraction`.
- **Step-$0$ dual-subgradient initialization counterexample**:
  `Papers.«arxiv-2603.00769».exists_exactAdmm_step_zero_counterexample`.

## Source correspondence

Corresponds to `Manuscript.tex` (`arXiv:2603.00769`):
- Section 2, eqs. `\label{eq:classic ADMM-u}`–`\label{eq:classic ADMM-lambda}`, Section 3.1,
  `\label{eq: OptCondition of Classic ADMM-u}`–`\label{eq: OptCondition of Classic ADMM-lambda}`:
  `IsExactAdmmStep`, `isExactAdmmStep_iff_lpBoxSoft`, `existsUnique_exactAdmmStep`,
  `IsExactAdmmTraj`, `memSubdiffNonsmoothReg_neg_of_isExactAdmmStep`.
- Section 3.2, Lemma `\label{lem:estimate for KKT}` (`\label{eq:estimate for KKT}`):
  `exact_admm_kkt_inner_le`, `exact_admm_kkt_inner_le_succ`.
- Section 3.2, Lemma `\label{lem: exact KKT est}` (`\label{eq: desent of KKT strong con }` and
  `\label{eq: desent of KKT L-Lip}`):
  `exact_admm_descent_strong_convex`, `exact_admm_descent_lip`.
- Section 3.2, Theorem `\label{thm: exact Convergence rate}`:
  `exactContractionFactor`, `exactContractionFactor_pos`, `exactContractionFactor_lt_one`,
  `exact_admm_step_contraction`, `exact_admm_contraction`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2603_00769

/-! ### 1. Exact ADMM step optimality conditions and unique solvability -/

section ExactAdmmStep

variable {α : Type*} [MeasurableSpace α] {Y : Type*}
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Exact ADMM single-step optimality conditions at penalty parameter $\beta_k$:
1. $DJ(\hat{u}^{k+1}) - (\hat{\lambda}^k - \beta_k(\hat{u}^{k+1} - \hat{z}^k)) = 0$,
2. $\hat{z}^{k+1} \in \mathcal{C}$ and
   $\gamma_s \|z\|_1 - \gamma_s \|\hat{z}^{k+1}\|_1 + \langle z - \hat{z}^{k+1},
   \hat{\lambda}^k - \beta_k(\hat{u}^{k+1} - \hat{z}^{k+1}) \rangle \ge 0$
   for all $z \in \mathcal{C}$,
3. $\hat{\lambda}^{k+1} = \hat{\lambda}^k - \beta_k(\hat{u}^{k+1} - \hat{z}^{k+1})$. -/
def IsExactAdmmStep {μ : Measure α} (SBar : Lp ℝ 2 μ →L[ℝ] Y) (y₀ y_d : Y)
    (γ_d γ_s a b β_k : ℝ) (_uPrev zPrev lamPrev uNext zNext lamNext : Lp ℝ 2 μ) : Prop :=
  smoothObjectiveGrad SBar y₀ y_d γ_d uNext - (lamPrev - β_k • (uNext - zPrev)) = 0 ∧
    (zNext ∈ admissibleBox μ a b ∧
      ∀ z ∈ admissibleBox μ a b,
        0 ≤ γ_s * l1NormLp z - γ_s * l1NormLp zNext +
          ⟪z - zNext, lamPrev - β_k • (uNext - zNext)⟫_ℝ) ∧
    lamNext = lamPrev - β_k • (uNext - zNext)

lemma isExactAdmmStep_def {μ : Measure α} (SBar : Lp ℝ 2 μ →L[ℝ] Y) (y₀ y_d : Y)
    (γ_d γ_s a b β_k : ℝ) (uPrev zPrev lamPrev uNext zNext lamNext : Lp ℝ 2 μ) :
    IsExactAdmmStep SBar y₀ y_d γ_d γ_s a b β_k uPrev zPrev lamPrev uNext zNext lamNext =
      (smoothObjectiveGrad SBar y₀ y_d γ_d uNext - (lamPrev - β_k • (uNext - zPrev)) = 0 ∧
        (zNext ∈ admissibleBox μ a b ∧
          ∀ z ∈ admissibleBox μ a b,
            0 ≤ γ_s * l1NormLp z - γ_s * l1NormLp zNext +
              ⟪z - zNext, lamPrev - β_k • (uNext - zNext)⟫_ℝ) ∧
        lamNext = lamPrev - β_k • (uNext - zNext)) := rfl

/-- Any exact ADMM step yields $-\hat{\lambda}^{k+1} \in \partial R(\hat{z}^{k+1})$. -/
theorem memSubdiffNonsmoothReg_neg_of_isExactAdmmStep {μ : Measure α}
    {SBar : Lp ℝ 2 μ →L[ℝ] Y} {y₀ y_d : Y} {γ_d γ_s a b β_k : ℝ}
    {uPrev zPrev lamPrev uNext zNext lamNext : Lp ℝ 2 μ}
    (hstep : IsExactAdmmStep SBar y₀ y_d γ_d γ_s a b β_k uPrev zPrev lamPrev uNext zNext lamNext) :
    MemSubdiffNonsmoothReg μ γ_s a b zNext (-lamNext) := by
  obtain ⟨_, ⟨hz_mem, hz_vi⟩, hlam_next⟩ := hstep
  refine ⟨hz_mem, fun w hw ↦ ?_⟩
  have h := hz_vi w hw
  rw [← hlam_next] at h
  rw [inner_neg_left, real_inner_comm]
  linarith

/-- Closed-form reformulation of `IsExactAdmmStep` via `lpBoxSoft` when $a \le b$, $0 \le \gamma_s$,
and $0 < \beta_k$. -/
theorem isExactAdmmStep_iff_lpBoxSoft {μ : Measure α} [IsFiniteMeasure μ]
    (SBar : Lp ℝ 2 μ →L[ℝ] Y) (y₀ y_d : Y) {γ_d γ_s a b β_k : ℝ}
    (hab : a ≤ b) (hγs : 0 ≤ γ_s) (hβk : 0 < β_k)
    (uPrev zPrev lamPrev uNext zNext lamNext : Lp ℝ 2 μ) :
    IsExactAdmmStep SBar y₀ y_d γ_d γ_s a b β_k uPrev zPrev lamPrev uNext zNext lamNext ↔
      smoothObjectiveGrad SBar y₀ y_d γ_d uNext - (lamPrev - β_k • (uNext - zPrev)) = 0 ∧
        zNext = lpBoxSoft μ hab (γ_s / β_k) (uNext - β_k⁻¹ • lamPrev) ∧
        lamNext = lamPrev - β_k • (uNext - zNext) := by
  rw [isExactAdmmStep_def, vi_iff_eq_lpBoxSoft hab hγs hβk uNext lamPrev zNext]

/-- Existence and uniqueness of the exact ADMM update `(uNext, zNext, lamNext)` from any
`(uPrev, zPrev, lamPrev)` when $a \le b$, $0 \le \gamma_d$, $0 \le \gamma_s$, and $0 < \beta_k$. -/
theorem existsUnique_exactAdmmStep {μ : Measure α} [IsFiniteMeasure μ]
    (SBar : Lp ℝ 2 μ →L[ℝ] Y) (y₀ y_d : Y) {γ_d γ_s a b β_k : ℝ}
    (hab : a ≤ b) (hγd : 0 ≤ γ_d) (hγs : 0 ≤ γ_s) (hβk : 0 < β_k)
    (uPrev zPrev lamPrev : Lp ℝ 2 μ) :
    ∃! p : Lp ℝ 2 μ × Lp ℝ 2 μ × Lp ℝ 2 μ,
      IsExactAdmmStep SBar y₀ y_d γ_d γ_s a b β_k uPrev zPrev lamPrev p.1 p.2.1 p.2.2 := by
  set G : Lp ℝ 2 μ → Lp ℝ 2 μ := fun u ↦
    smoothObjectiveGrad SBar y₀ y_d γ_d u - (lamPrev - β_k • (u - zPrev))
  have hG_sub : ∀ u₁ u₂ : Lp ℝ 2 μ,
      G u₁ - G u₂ =
        (smoothObjectiveGrad SBar y₀ y_d γ_d u₁ - smoothObjectiveGrad SBar y₀ y_d γ_d u₂) +
          β_k • (u₁ - u₂) := by
    intro u₁ u₂
    dsimp only [G]
    rw [smul_sub, smul_sub, smul_sub]
    abel
  have hstrong : GameTheory.IsStronglyMonotoneOperatorOn Set.univ (1 + β_k) G := by
    intro u₁ _ u₂ _
    rw [hG_sub, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hmono := inner_smoothObjectiveGrad_sub_ge SBar y₀ y_d hγd u₁ u₂
    linarith
  set L_G : ℝ := smoothLipConst SBar γ_d + β_k
  have hL_ge : 1 + β_k ≤ L_G := by
    dsimp only [L_G]
    linarith [one_le_smoothLipConst SBar hγd]
  have hlip : ∀ u₁ ∈ (Set.univ : Set (Lp ℝ 2 μ)), ∀ u₂ ∈ (Set.univ : Set (Lp ℝ 2 μ)),
      ‖G u₁ - G u₂‖ ≤ L_G * ‖u₁ - u₂‖ := by
    intro u₁ _ u₂ _
    rw [hG_sub]
    calc
      ‖(smoothObjectiveGrad SBar y₀ y_d γ_d u₁ - smoothObjectiveGrad SBar y₀ y_d γ_d u₂) +
          β_k • (u₁ - u₂)‖
          ≤ ‖smoothObjectiveGrad SBar y₀ y_d γ_d u₁ - smoothObjectiveGrad SBar y₀ y_d γ_d u₂‖ +
              ‖β_k • (u₁ - u₂)‖ := norm_add_le _ _
      _ ≤ smoothLipConst SBar γ_d * ‖u₁ - u₂‖ + β_k * ‖u₁ - u₂‖ := by
          rw [norm_smul, Real.norm_of_nonneg hβk.le]
          linarith [norm_smoothObjectiveGrad_sub_le SBar y₀ y_d hγd u₁ u₂]
      _ = L_G * ‖u₁ - u₂‖ := by dsimp only [L_G]; ring
  obtain ⟨uNext, hu_vi, hu_uniq⟩ :=
    GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone
      Set.univ_nonempty isComplete_univ convex_univ (by linarith) hL_ge hstrong hlip
  have hu_eq_zero : G uNext = 0 := by
    apply ext_inner_right ℝ
    intro d
    rw [inner_zero_left]
    have h1 := (GameTheory.isVariationalInequalitySol_iff.mp hu_vi).2 (uNext + d) (Set.mem_univ _)
    have h2 := (GameTheory.isVariationalInequalitySol_iff.mp hu_vi).2 (uNext - d) (Set.mem_univ _)
    rw [add_sub_cancel_left] at h1
    rw [sub_sub_cancel_left, inner_neg_right] at h2
    linarith
  set zNext := lpBoxSoft μ hab (γ_s / β_k) (uNext - β_k⁻¹ • lamPrev)
  set lamNext := lamPrev - β_k • (uNext - zNext)
  refine ⟨⟨uNext, zNext, lamNext⟩,
    (isExactAdmmStep_iff_lpBoxSoft SBar y₀ y_d hab hγs hβk _ _ _ _ _ _).mpr
      ⟨hu_eq_zero, rfl, rfl⟩, ?_⟩
  rintro ⟨u', z', lam'⟩ h'
  obtain ⟨hu', hz', hlam'⟩ :=
    (isExactAdmmStep_iff_lpBoxSoft SBar y₀ y_d hab hγs hβk _ _ _ _ _ _).mp h'
  dsimp only at hu' hz' hlam'
  have hu_eq : u' = uNext := hu_uniq u'
    ((GameTheory.isVariationalInequalitySol_iff).mpr ⟨Set.mem_univ _, fun y _ ↦ by
      have hu'' : G u' = 0 := hu'
      rw [hu'', inner_zero_left]⟩)
  subst hu_eq hz' hlam'
  rfl

/-- Sequence predicate for the exact ADMM trajectory $\{\hat{\omega}^k = (\hat{u}^k, \hat{z}^k,
\hat{\lambda}^k)\}_{k=0}^\infty$ under penalty schedule $\{\beta_k\}$. -/
def IsExactAdmmTraj {μ : Measure α} (SBar : Lp ℝ 2 μ →L[ℝ] Y) (y₀ y_d : Y)
    (γ_d γ_s a b : ℝ) (β : ℕ → ℝ) (uHat zHat lamHat : ℕ → Lp ℝ 2 μ) : Prop :=
  ∀ k : ℕ, IsExactAdmmStep SBar y₀ y_d γ_d γ_s a b (β k)
    (uHat k) (zHat k) (lamHat k) (uHat (k + 1)) (zHat (k + 1)) (lamHat (k + 1))

lemma isExactAdmmTraj_def {μ : Measure α} (SBar : Lp ℝ 2 μ →L[ℝ] Y) (y₀ y_d : Y)
    (γ_d γ_s a b : ℝ) (β : ℕ → ℝ) (uHat zHat lamHat : ℕ → Lp ℝ 2 μ) :
    IsExactAdmmTraj SBar y₀ y_d γ_d γ_s a b β uHat zHat lamHat =
      (∀ k : ℕ, IsExactAdmmStep SBar y₀ y_d γ_d γ_s a b (β k)
        (uHat k) (zHat k) (lamHat k) (uHat (k + 1)) (zHat (k + 1)) (lamHat (k + 1))) := rfl

end ExactAdmmStep

/-! ### 2. Exact ADMM KKT and descent inequalities (Lemmas 1 and 2) -/

section ExactDescent

variable {α : Type*} [MeasurableSpace α] {Y : Type*}
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **Lemma 1 (`lem:estimate for KKT`)**: along an exact ADMM step at penalty $\beta_k > 0$ from
a dual-subgradient pair $-\hat{\lambda}^k \in \partial R(\hat{z}^k)$,
$\langle DJ(\hat{u}^{k+1}), \hat{u}^{k+1} - u^* \rangle +
\langle -\hat{\lambda}^{k+1}, \hat{z}^{k+1} - z^* \rangle -
\langle \lambda^*, \hat{u}^{k+1} - \hat{z}^{k+1} \rangle \le
\frac{1}{2} (\|\hat{v}^k - v^*\|_{M_k}^2 - \|\hat{v}^{k+1} - v^*\|_{M_k}^2 -
\|\hat{v}^{k+1} - \hat{v}^k\|_{M_k}^2)$. -/
theorem exact_admm_kkt_inner_le {μ : Measure α} {SBar : Lp ℝ 2 μ →L[ℝ] Y}
    {y₀ y_d : Y} {γ_d γ_s a b β_k : ℝ} (hγd : 0 ≤ γ_d) (hβk : 0 < β_k)
    {uStar zStar lamStar : Lp ℝ 2 μ}
    (hopt : IsOptimalSaddlePoint SBar y₀ y_d γ_d γ_s a b uStar zStar lamStar)
    {uPrev zPrev lamPrev uNext zNext lamNext : Lp ℝ 2 μ}
    (hsubPrev : MemSubdiffNonsmoothReg μ γ_s a b zPrev (-lamPrev))
    (hstep : IsExactAdmmStep SBar y₀ y_d γ_d γ_s a b β_k uPrev zPrev lamPrev uNext zNext lamNext) :
    ⟪smoothObjectiveGrad SBar y₀ y_d γ_d uNext, uNext - uStar⟫_ℝ +
        ⟪-lamNext, zNext - zStar⟫_ℝ - ⟪lamStar, uNext - zNext⟫_ℝ ≤
      (1 / 2) * (weightedNormSqM β_k (zPrev - zStar, lamPrev - lamStar) -
        weightedNormSqM β_k (zNext - zStar, lamNext - lamStar) -
        weightedNormSqM β_k (zNext - zPrev, lamNext - lamPrev)) := by
  obtain ⟨huzStar, _, _⟩ :=
    (isOptimalSaddlePoint_iff_kkt SBar y₀ y_d hγd γ_s a b uStar zStar lamStar).mp hopt
  have hsub_next : MemSubdiffNonsmoothReg μ γ_s a b zNext (-lamNext) :=
    memSubdiffNonsmoothReg_neg_of_isExactAdmmStep hstep
  obtain ⟨hu_opt, _, hlam_next⟩ := hstep
  have hDJ_next : smoothObjectiveGrad SBar y₀ y_d γ_d uNext =
      lamNext - β_k • (zNext - zPrev) := by
    have h1 := sub_eq_zero.mp hu_opt
    have h2 : lamPrev - β_k • (uNext - zPrev) = lamNext - β_k • (zNext - zPrev) := by
      rw [hlam_next, smul_sub, smul_sub, smul_sub]
      abel
    rw [h1, h2]
  have hu_sub_z : uNext - zNext = β_k⁻¹ • (lamPrev - lamNext) := by
    have h1 : β_k • (uNext - zNext) = lamPrev - lamNext := by
      rw [hlam_next]; abel
    rw [← h1, inv_smul_smul₀ hβk.ne']
  have hmono_R : ⟪zNext - zPrev, lamNext - lamPrev⟫_ℝ ≤ 0 := by
    have h1 := inner_sub_nonneg_of_memSubdiffNonsmoothReg hsub_next hsubPrev
    have h2 : -lamNext - -lamPrev = -(lamNext - lamPrev) := by abel
    rw [h2, inner_neg_left, real_inner_comm] at h1
    linarith
  have hid : ⟪smoothObjectiveGrad SBar y₀ y_d γ_d uNext, uNext - uStar⟫_ℝ +
      ⟪-lamNext, zNext - zStar⟫_ℝ - ⟪lamStar, uNext - zNext⟫_ℝ =
      β_k⁻¹ * ⟪lamPrev - lamNext, lamNext - lamStar⟫_ℝ +
        ⟪zNext - zPrev, lamNext - lamPrev⟫_ℝ +
        β_k * ⟪zPrev - zNext, zNext - zStar⟫_ℝ := by
    have hsplit_u : uNext - uStar = (uNext - zNext) + (zNext - zStar) := by
      rw [huzStar]; abel
    rw [hDJ_next, hsplit_u, inner_sub_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, inner_neg_left]
    have h1 : ⟪lamNext, uNext - zNext⟫_ℝ - ⟪lamStar, uNext - zNext⟫_ℝ =
        ⟪lamNext - lamStar, uNext - zNext⟫_ℝ := by
      rw [inner_sub_left]
    have h2 : ⟪lamNext - lamStar, uNext - zNext⟫_ℝ =
        β_k⁻¹ * ⟪lamPrev - lamNext, lamNext - lamStar⟫_ℝ := by
      rw [hu_sub_z, real_inner_smul_right, real_inner_comm]
    have h3 : β_k * ⟪zNext - zPrev, uNext - zNext⟫_ℝ =
        -⟪zNext - zPrev, lamNext - lamPrev⟫_ℝ := by
      rw [hu_sub_z, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hβk.ne', one_mul,
        show lamPrev - lamNext = -(lamNext - lamPrev) by abel, inner_neg_right]
    have h4 : β_k * ⟪zNext - zPrev, zNext - zStar⟫_ℝ =
        -(β_k * ⟪zPrev - zNext, zNext - zStar⟫_ℝ) := by
      rw [show zNext - zPrev = -(zPrev - zNext) by abel, inner_neg_left]
      ring
    linarith
  have hpol := weightedNormSqM_polarization β_k (zNext, lamNext) (zPrev, lamPrev) (zStar, lamStar)
  simp only [Prod.sub_def] at hpol
  have hrev : weightedNormSqM β_k (zPrev - zNext, lamPrev - lamNext) =
      weightedNormSqM β_k (zNext - zPrev, lamNext - lamPrev) := by
    simp only [weightedNormSqM_def, norm_sub_rev]
  rw [hrev] at hpol
  linarith

/-- **Lemma 1 along an exact trajectory (`k + 1` step)**: for any $k \ge 0$, the dual-subgradient
condition $-\hat{\lambda}^{k+1} \in \partial R(\hat{z}^{k+1})$ holds automatically from step $k$,
so `exact_admm_kkt_inner_le` applies unconditionally at step $k + 1$. -/
theorem exact_admm_kkt_inner_le_succ {μ : Measure α} {SBar : Lp ℝ 2 μ →L[ℝ] Y}
    {y₀ y_d : Y} {γ_d γ_s a b : ℝ} {β : ℕ → ℝ} {uHat zHat lamHat : ℕ → Lp ℝ 2 μ}
    (hγd : 0 ≤ γ_d) (hβ : ∀ k, 0 < β k)
    {uStar zStar lamStar : Lp ℝ 2 μ}
    (hopt : IsOptimalSaddlePoint SBar y₀ y_d γ_d γ_s a b uStar zStar lamStar)
    (htraj : IsExactAdmmTraj SBar y₀ y_d γ_d γ_s a b β uHat zHat lamHat) (k : ℕ) :
    ⟪smoothObjectiveGrad SBar y₀ y_d γ_d (uHat (k + 2)), uHat (k + 2) - uStar⟫_ℝ +
        ⟪-lamHat (k + 2), zHat (k + 2) - zStar⟫_ℝ -
        ⟪lamStar, uHat (k + 2) - zHat (k + 2)⟫_ℝ ≤
      (1 / 2) *
        (weightedNormSqM (β (k + 1)) (zHat (k + 1) - zStar, lamHat (k + 1) - lamStar) -
          weightedNormSqM (β (k + 1)) (zHat (k + 2) - zStar, lamHat (k + 2) - lamStar) -
          weightedNormSqM (β (k + 1))
            (zHat (k + 2) - zHat (k + 1), lamHat (k + 2) - lamHat (k + 1))) :=
  exact_admm_kkt_inner_le hγd (hβ (k + 1)) hopt
    (memSubdiffNonsmoothReg_neg_of_isExactAdmmStep (htraj k)) (htraj (k + 1))

/-- **Lemma 2 (`lem: exact KKT est`, strong-convexity descent
`\label{eq: desent of KKT strong con }`)**:
$J(\hat{u}^{k+1}) + R(\hat{z}^{k+1}) - J(u^*) - R(z^*) -
\langle \lambda^*, \hat{u}^{k+1} - \hat{z}^{k+1} \rangle \le
\frac{1}{2}(\|\hat{v}^k - v^*\|_{M_k}^2 - \|\hat{v}^{k+1} - v^*\|_{M_k}^2 -
\|\hat{v}^{k+1} - \hat{v}^k\|_{M_k}^2 - \|\hat{u}^{k+1} - u^*\|^2)$. -/
theorem exact_admm_descent_strong_convex {μ : Measure α} {SBar : Lp ℝ 2 μ →L[ℝ] Y}
    {y₀ y_d : Y} {γ_d γ_s a b β_k : ℝ} (hγd : 0 ≤ γ_d) (hβk : 0 < β_k)
    {uStar zStar lamStar : Lp ℝ 2 μ}
    (hopt : IsOptimalSaddlePoint SBar y₀ y_d γ_d γ_s a b uStar zStar lamStar)
    {uPrev zPrev lamPrev uNext zNext lamNext : Lp ℝ 2 μ}
    (hsubPrev : MemSubdiffNonsmoothReg μ γ_s a b zPrev (-lamPrev))
    (hstep : IsExactAdmmStep SBar y₀ y_d γ_d γ_s a b β_k uPrev zPrev lamPrev uNext zNext lamNext) :
    smoothObjective SBar y₀ y_d γ_d uNext + γ_s * l1NormLp zNext -
        smoothObjective SBar y₀ y_d γ_d uStar - γ_s * l1NormLp zStar -
        ⟪lamStar, uNext - zNext⟫_ℝ ≤
      (1 / 2) * (weightedNormSqM β_k (zPrev - zStar, lamPrev - lamStar) -
        weightedNormSqM β_k (zNext - zStar, lamNext - lamStar) -
        weightedNormSqM β_k (zNext - zPrev, lamNext - lamPrev) -
        ‖uNext - uStar‖ ^ 2) := by
  have hsc := smoothObjective_sub_ge_strongConvex SBar y₀ y_d hγd uStar uNext
  rw [show uStar - uNext = -(uNext - uStar) by abel, inner_neg_right, norm_neg] at hsc
  have hsub_next := memSubdiffNonsmoothReg_neg_of_isExactAdmmStep hstep
  have hR := hsub_next.2 zStar hopt.2.1
  rw [show zStar - zNext = -(zNext - zStar) by abel, inner_neg_right] at hR
  have hkkt := exact_admm_kkt_inner_le hγd hβk hopt hsubPrev hstep
  linarith

/-- **Lemma 2 (`lem: exact KKT est`, $L$-smoothness descent
eq. `\label{eq: desent of KKT L-Lip}`)**:
$J(\hat{u}^{k+1}) + R(\hat{z}^{k+1}) - J(u^*) - R(z^*) -
\langle \lambda^*, \hat{u}^{k+1} - \hat{z}^{k+1} \rangle \le
\frac{1}{2}(\|\hat{v}^k - v^*\|_{M_k}^2 - \|\hat{v}^{k+1} - v^*\|_{M_k}^2 -
\|\hat{v}^{k+1} - \hat{v}^k\|_{M_k}^2 - \frac{1}{L}\|DJ(\hat{u}^{k+1}) - DJ(u^*)\|^2)$. -/
theorem exact_admm_descent_lip {μ : Measure α} {SBar : Lp ℝ 2 μ →L[ℝ] Y}
    {y₀ y_d : Y} {γ_d γ_s a b β_k : ℝ} (hγd : 0 ≤ γ_d) (hβk : 0 < β_k)
    {uStar zStar lamStar : Lp ℝ 2 μ}
    (hopt : IsOptimalSaddlePoint SBar y₀ y_d γ_d γ_s a b uStar zStar lamStar)
    {uPrev zPrev lamPrev uNext zNext lamNext : Lp ℝ 2 μ}
    (hsubPrev : MemSubdiffNonsmoothReg μ γ_s a b zPrev (-lamPrev))
    (hstep : IsExactAdmmStep SBar y₀ y_d γ_d γ_s a b β_k uPrev zPrev lamPrev uNext zNext lamNext) :
    smoothObjective SBar y₀ y_d γ_d uNext + γ_s * l1NormLp zNext -
        smoothObjective SBar y₀ y_d γ_d uStar - γ_s * l1NormLp zStar -
        ⟪lamStar, uNext - zNext⟫_ℝ ≤
      (1 / 2) * (weightedNormSqM β_k (zPrev - zStar, lamPrev - lamStar) -
        weightedNormSqM β_k (zNext - zStar, lamNext - lamStar) -
        weightedNormSqM β_k (zNext - zPrev, lamNext - lamPrev) -
        (1 / smoothLipConst SBar γ_d) *
          ‖smoothObjectiveGrad SBar y₀ y_d γ_d uNext -
            smoothObjectiveGrad SBar y₀ y_d γ_d uStar‖ ^ 2) := by
  have hlip := smoothObjective_sub_ge_lip SBar y₀ y_d hγd uStar uNext
  rw [show uStar - uNext = -(uNext - uStar) by abel, inner_neg_right, norm_sub_rev] at hlip
  have hsub_next := memSubdiffNonsmoothReg_neg_of_isExactAdmmStep hstep
  have hR := hsub_next.2 zStar hopt.2.1
  rw [show zStar - zNext = -(zNext - zStar) by abel, inner_neg_right] at hR
  have hdiv_eq : 1 / (2 * smoothLipConst SBar γ_d) =
      (1 / 2 : ℝ) * (1 / smoothLipConst SBar γ_d) := by ring
  rw [hdiv_eq] at hlip
  have hkkt := exact_admm_kkt_inner_le hγd hβk hopt hsubPrev hstep
  linarith

end ExactDescent

/-! ### 3. Uniform $M_k$-norm linear contraction rate (Theorem 1) -/

section ExactContraction

/-- Young-type squared-norm lower bound $\|a + b\|^2 \ge (1 - \varepsilon)\|a\|^2 +
(1 - \varepsilon^{-1})\|b\|^2$ for any $\varepsilon > 0$ in a real inner-product space. -/
private theorem norm_add_sq_ge_young {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ε : ℝ} (hε : 0 < ε) (a b : H) :
    (1 - ε) * ‖a‖ ^ 2 + (1 - ε⁻¹) * ‖b‖ ^ 2 ≤ ‖a + b‖ ^ 2 := by
  have hnonneg : 0 ≤ ‖Real.sqrt ε • a + (Real.sqrt ε)⁻¹ • b‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), real_inner_smul_left,
    real_inner_smul_right, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hε.le] at hnonneg
  have hcancel : Real.sqrt ε * ((Real.sqrt ε)⁻¹ * ⟪a, b⟫_ℝ) = ⟪a, b⟫_ℝ := by
    rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hε), one_mul]
  rw [norm_add_sq_real]
  linarith

/-- Explicit uniform $M_k$-norm contraction factor $q_1 \in (0, 1)$ from Theorem 1
(`thm: exact Convergence rate`), constructed with $\varepsilon_1 = \frac{1}{2}(1 + (1 + L /
\overline{\beta})^{-1})$ and $\varepsilon_2 = \frac{1}{2}(1 + (1 + \underline{\beta})^{-1})$. -/
noncomputable def exactContractionFactor (L β_low β_high : ℝ) : ℝ :=
  let ε₁ := (1 / (1 + L / β_high) + 1) / 2
  let ε₂ := (1 / (1 + β_low) + 1) / 2
  Real.sqrt (1 / (1 + ((1 - ε₁) * (1 - ε₂) * β_low) /
    ((1 - ε₁) * β_high ^ 2 + (1 - ε₂) * L)))

lemma exactContractionFactor_def (L β_low β_high : ℝ) :
    exactContractionFactor L β_low β_high =
      let ε₁ := (1 / (1 + L / β_high) + 1) / 2
      let ε₂ := (1 / (1 + β_low) + 1) / 2
      Real.sqrt (1 / (1 + ((1 - ε₁) * (1 - ε₂) * β_low) /
        ((1 - ε₁) * β_high ^ 2 + (1 - ε₂) * L))) := rfl

/-- Positivity $0 < q_1$ of `exactContractionFactor` whenever $0 < L$, $0 < \underline{\beta}$,
and $0 < \overline{\beta}$. -/
theorem exactContractionFactor_pos {L β_low β_high : ℝ}
    (hL : 0 < L) (hlow : 0 < β_low) (hhigh : 0 < β_high) :
    0 < exactContractionFactor L β_low β_high := by
  rw [exactContractionFactor_def]
  dsimp only
  set ε₁ := (1 / (1 + L / β_high) + 1) / 2
  set ε₂ := (1 / (1 + β_low) + 1) / 2
  have hε₁_lt : ε₁ < 1 := by
    dsimp only [ε₁]
    have h1 : 1 / (1 + L / β_high) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [div_pos hL hhigh]
    linarith
  have hε₂_lt : ε₂ < 1 := by
    dsimp only [ε₂]
    have h1 : 1 / (1 + β_low) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    linarith
  have hnum : 0 < (1 - ε₁) * (1 - ε₂) * β_low := by
    have : 0 < 1 - ε₁ := by linarith
    have : 0 < 1 - ε₂ := by linarith
    positivity
  have hden : 0 < (1 - ε₁) * β_high ^ 2 + (1 - ε₂) * L := by
    have : 0 < 1 - ε₁ := by linarith
    have : 0 < 1 - ε₂ := by linarith
    positivity
  exact Real.sqrt_pos.mpr (one_div_pos.mpr (by positivity))

/-- Strict contraction $q_1 < 1$ of `exactContractionFactor` whenever $0 < L$,
$0 < \underline{\beta}$, and $0 < \overline{\beta}$. -/
theorem exactContractionFactor_lt_one {L β_low β_high : ℝ}
    (hL : 0 < L) (hlow : 0 < β_low) (hhigh : 0 < β_high) :
    exactContractionFactor L β_low β_high < 1 := by
  rw [exactContractionFactor_def]
  dsimp only
  set ε₁ := (1 / (1 + L / β_high) + 1) / 2
  set ε₂ := (1 / (1 + β_low) + 1) / 2
  have hε₁_lt : ε₁ < 1 := by
    dsimp only [ε₁]
    have h1 : 1 / (1 + L / β_high) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [div_pos hL hhigh]
    linarith
  have hε₂_lt : ε₂ < 1 := by
    dsimp only [ε₂]
    have h1 : 1 / (1 + β_low) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    linarith
  have hnum : 0 < (1 - ε₁) * (1 - ε₂) * β_low := by
    have : 0 < 1 - ε₁ := by linarith
    have : 0 < 1 - ε₂ := by linarith
    positivity
  have hden : 0 < (1 - ε₁) * β_high ^ 2 + (1 - ε₂) * L := by
    have : 0 < 1 - ε₁ := by linarith
    have : 0 < 1 - ε₂ := by linarith
    positivity
  rw [Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one (by positivity)]
  linarith [div_pos hnum hden]

/-- **Theorem 1 (`thm: exact Convergence rate`, single-step form)**: for any penalty bounds
$0 < \underline{\beta} \le \beta_k \le \overline{\beta}$ and dual-subgradient step
$-\hat{\lambda}^k \in \partial R(\hat{z}^k)$,
$\|\hat{v}^{k+1} - v^*\|_{M_k} \le q_1 \|\hat{v}^k - v^*\|_{M_k}$ with
$q_1 = \mathrm{exactContractionFactor}\ L\ \underline{\beta}\ \overline{\beta} \in (0, 1)$. -/
theorem exact_admm_step_contraction {α : Type*} [MeasurableSpace α] {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {μ : Measure α} {SBar : Lp ℝ 2 μ →L[ℝ] Y}
    {y₀ y_d : Y} {γ_d γ_s a b β_low β_k β_high : ℝ}
    (hγd : 0 ≤ γ_d) (hlow_pos : 0 < β_low) (hlow : β_low ≤ β_k) (hhigh : β_k ≤ β_high)
    {uStar zStar lamStar : Lp ℝ 2 μ}
    (hopt : IsOptimalSaddlePoint SBar y₀ y_d γ_d γ_s a b uStar zStar lamStar)
    {uPrev zPrev lamPrev uNext zNext lamNext : Lp ℝ 2 μ}
    (hsubPrev : MemSubdiffNonsmoothReg μ γ_s a b zPrev (-lamPrev))
    (hstep : IsExactAdmmStep SBar y₀ y_d γ_d γ_s a b β_k uPrev zPrev lamPrev uNext zNext lamNext) :
    weightedNormM β_k (zNext - zStar, lamNext - lamStar) ≤
      exactContractionFactor (smoothLipConst SBar γ_d) β_low β_high *
        weightedNormM β_k (zPrev - zStar, lamPrev - lamStar) := by
  have hβk : 0 < β_k := lt_of_lt_of_le hlow_pos hlow
  have hhigh_pos : 0 < β_high := lt_of_lt_of_le hβk hhigh
  set L := smoothLipConst SBar γ_d
  have hL_ge : 1 ≤ L := one_le_smoothLipConst SBar hγd
  have hL_pos : 0 < L := smoothLipConst_pos SBar hγd
  set ε₁ := (1 / (1 + L / β_high) + 1) / 2
  set ε₂ := (1 / (1 + β_low) + 1) / 2
  have hε₁_pos : 0 < ε₁ := by dsimp only [ε₁]; positivity
  have hε₂_pos : 0 < ε₂ := by dsimp only [ε₂]; positivity
  have hε₁_gt : 1 / (1 + L / β_high) < ε₁ := by
    dsimp only [ε₁]
    have h1 : 1 / (1 + L / β_high) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [div_pos hL_pos hhigh_pos]
    linarith
  have hε₂_gt : 1 / (1 + β_low) < ε₂ := by
    dsimp only [ε₂]
    have h1 : 1 / (1 + β_low) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    linarith
  have hε₁_lt : ε₁ < 1 := by
    dsimp only [ε₁]
    have h1 : 1 / (1 + L / β_high) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [div_pos hL_pos hhigh_pos]
    linarith
  have hε₂_lt : ε₂ < 1 := by
    dsimp only [ε₂]
    have h1 : 1 / (1 + β_low) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    linarith
  obtain ⟨huzStar, hDJ_star, _⟩ :=
    (isOptimalSaddlePoint_iff_kkt SBar y₀ y_d hγd γ_s a b uStar zStar lamStar).mp hopt
  have hstep' := hstep
  obtain ⟨hu_opt, ⟨hz_mem, _⟩, hlam_next⟩ := hstep'
  have hDJ_diff : smoothObjectiveGrad SBar y₀ y_d γ_d uNext -
      smoothObjectiveGrad SBar y₀ y_d γ_d uStar =
      (lamNext - lamStar) + β_k • (zPrev - zNext) := by
    have h1 := sub_eq_zero.mp hu_opt
    have h2 : lamPrev - β_k • (uNext - zPrev) = lamNext + β_k • (zPrev - zNext) := by
      rw [hlam_next, smul_sub, smul_sub, smul_sub]
      abel
    rw [h1, h2, hDJ_star]
    abel
  have hu_diff : uNext - uStar = (zNext - zStar) + β_k⁻¹ • (lamPrev - lamNext) := by
    have h1 : β_k • (uNext - zNext) = lamPrev - lamNext := by
      rw [hlam_next]; abel
    have h2 : uNext - zNext = β_k⁻¹ • (lamPrev - lamNext) := by
      rw [← h1, inv_smul_smul₀ hβk.ne']
    rw [huzStar, show uNext - zStar = (zNext - zStar) + (uNext - zNext) by abel, h2]
  have hyoung1 : (1 - ε₁) * ‖lamNext - lamStar‖ ^ 2 +
      β_k ^ 2 * (1 - ε₁⁻¹) * ‖zNext - zPrev‖ ^ 2 ≤
      ‖smoothObjectiveGrad SBar y₀ y_d γ_d uNext -
        smoothObjectiveGrad SBar y₀ y_d γ_d uStar‖ ^ 2 := by
    have h := norm_add_sq_ge_young hε₁_pos (lamNext - lamStar) (β_k • (zPrev - zNext))
    rw [← hDJ_diff, norm_smul, Real.norm_of_nonneg hβk.le, norm_sub_rev (zPrev) (zNext),
      mul_pow] at h
    linarith
  have hyoung2 : (1 - ε₂) * ‖zNext - zStar‖ ^ 2 +
      β_k⁻¹ ^ 2 * (1 - ε₂⁻¹) * ‖lamNext - lamPrev‖ ^ 2 ≤
      ‖uNext - uStar‖ ^ 2 := by
    have h := norm_add_sq_ge_young hε₂_pos (zNext - zStar) (β_k⁻¹ • (lamPrev - lamNext))
    rw [← hu_diff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hβk.le),
      norm_sub_rev lamPrev lamNext, mul_pow] at h
    linarith
  have hvi_nonneg : 0 ≤ smoothObjective SBar y₀ y_d γ_d uNext + γ_s * l1NormLp zNext -
      smoothObjective SBar y₀ y_d γ_d uStar - γ_s * l1NormLp zStar -
      ⟪lamStar, uNext - zNext⟫_ℝ := hopt.2.2 uNext hz_mem
  have hcoeff1 : (β_k ^ 2 * (ε₁⁻¹ - 1)) / (2 * L) ≤ β_k / 2 := by
    have hinv1 : ε₁⁻¹ < 1 + L / β_high := by
      have h := inv_strictAnti₀ (by positivity) hε₁_gt
      rwa [one_div, inv_inv] at h
    have hinv2 : ε₁⁻¹ - 1 ≤ L / β_k := by
      have : L / β_high ≤ L / β_k := div_le_div_of_nonneg_left hL_pos.le hβk hhigh
      linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : β_k ^ 2 * (ε₁⁻¹ - 1) ≤ β_k ^ 2 * (L / β_k) :=
      mul_le_mul_of_nonneg_left hinv2 (sq_nonneg β_k)
    have h2 : β_k ^ 2 * (L / β_k) * 2 = β_k * (2 * L) := by
      field_simp [hβk.ne']
    linarith
  have hcoeff2 : ((ε₂⁻¹ - 1) * β_k⁻¹ ^ 2) / 2 ≤ β_k⁻¹ / 2 := by
    have hinv1 : ε₂⁻¹ < 1 + β_low := by
      have h := inv_strictAnti₀ (by positivity) hε₂_gt
      rwa [one_div, inv_inv] at h
    have hinv2 : ε₂⁻¹ - 1 ≤ β_k := by linarith
    have hsq_nonneg : 0 ≤ β_k⁻¹ ^ 2 := sq_nonneg _
    have hmul : (ε₂⁻¹ - 1) * β_k⁻¹ ^ 2 ≤ β_k * β_k⁻¹ ^ 2 :=
      mul_le_mul_of_nonneg_right hinv2 hsq_nonneg
    have hid : β_k * β_k⁻¹ ^ 2 = β_k⁻¹ := by field_simp [hβk.ne']
    linarith
  have hest1 : ((1 - ε₁) / (2 * L)) * ‖lamNext - lamStar‖ ^ 2 ≤
      (1 / 2) * (weightedNormSqM β_k (zPrev - zStar, lamPrev - lamStar) -
        weightedNormSqM β_k (zNext - zStar, lamNext - lamStar)) := by
    have hdesc := exact_admm_descent_lip hγd hβk hopt hsubPrev hstep
    have hgrad_mul : (1 / L) * ((1 - ε₁) * ‖lamNext - lamStar‖ ^ 2 +
        β_k ^ 2 * (1 - ε₁⁻¹) * ‖zNext - zPrev‖ ^ 2) ≤
        (1 / L) * ‖smoothObjectiveGrad SBar y₀ y_d γ_d uNext -
          smoothObjectiveGrad SBar y₀ y_d γ_d uStar‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hyoung1 (one_div_nonneg.mpr hL_pos.le)
    have hterm_z : ((β_k ^ 2 * (ε₁⁻¹ - 1)) / (2 * L) - β_k / 2) * ‖zNext - zPrev‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    have hterm_lam : 0 ≤ (β_k⁻¹ / 2) * ‖lamNext - lamPrev‖ ^ 2 := by positivity
    have hexpand : (1 / 2) * (weightedNormSqM β_k (zPrev - zStar, lamPrev - lamStar) -
        weightedNormSqM β_k (zNext - zStar, lamNext - lamStar) -
        weightedNormSqM β_k (zNext - zPrev, lamNext - lamPrev) -
        (1 / L) * ‖smoothObjectiveGrad SBar y₀ y_d γ_d uNext -
          smoothObjectiveGrad SBar y₀ y_d γ_d uStar‖ ^ 2) ≤
        (1 / 2) * (weightedNormSqM β_k (zPrev - zStar, lamPrev - lamStar) -
          weightedNormSqM β_k (zNext - zStar, lamNext - lamStar)) -
        ((1 - ε₁) / (2 * L)) * ‖lamNext - lamStar‖ ^ 2 := by
      simp only [weightedNormSqM_def] at hterm_z hterm_lam ⊢
      have hring : (1 / 2) * ((1 / L) * ((1 - ε₁) * ‖lamNext - lamStar‖ ^ 2 +
          β_k ^ 2 * (1 - ε₁⁻¹) * ‖zNext - zPrev‖ ^ 2)) =
          ((1 - ε₁) / (2 * L)) * ‖lamNext - lamStar‖ ^ 2 -
          ((β_k ^ 2 * (ε₁⁻¹ - 1)) / (2 * L)) * ‖zNext - zPrev‖ ^ 2 := by ring
      linarith
    linarith
  have hest2 : ((1 - ε₂) / 2) * ‖zNext - zStar‖ ^ 2 ≤
      (1 / 2) * (weightedNormSqM β_k (zPrev - zStar, lamPrev - lamStar) -
        weightedNormSqM β_k (zNext - zStar, lamNext - lamStar)) := by
    have hdesc := exact_admm_descent_strong_convex hγd hβk hopt hsubPrev hstep
    have hterm_lam : (((ε₂⁻¹ - 1) * β_k⁻¹ ^ 2) / 2 - β_k⁻¹ / 2) * ‖lamNext - lamPrev‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    have hterm_z : 0 ≤ (β_k / 2) * ‖zNext - zPrev‖ ^ 2 := by positivity
    have hexpand : (1 / 2) * (weightedNormSqM β_k (zPrev - zStar, lamPrev - lamStar) -
        weightedNormSqM β_k (zNext - zStar, lamNext - lamStar) -
        weightedNormSqM β_k (zNext - zPrev, lamNext - lamPrev) -
        ‖uNext - uStar‖ ^ 2) ≤
        (1 / 2) * (weightedNormSqM β_k (zPrev - zStar, lamPrev - lamStar) -
          weightedNormSqM β_k (zNext - zStar, lamNext - lamStar)) -
        ((1 - ε₂) / 2) * ‖zNext - zStar‖ ^ 2 := by
      simp only [weightedNormSqM_def] at hterm_lam hterm_z ⊢
      have hring : (1 / 2) * ((1 - ε₂) * ‖zNext - zStar‖ ^ 2 +
          β_k⁻¹ ^ 2 * (1 - ε₂⁻¹) * ‖lamNext - lamPrev‖ ^ 2) =
          ((1 - ε₂) / 2) * ‖zNext - zStar‖ ^ 2 -
          (((ε₂⁻¹ - 1) * β_k⁻¹ ^ 2) / 2) * ‖lamNext - lamPrev‖ ^ 2 := by ring
      linarith
    linarith
  have h1mε₁ : 0 < 1 - ε₁ := by linarith
  have h1mε₂ : 0 < 1 - ε₂ := by linarith
  set D := L * (1 - ε₂) + β_k ^ 2 * (1 - ε₁)
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  set t_k := (L * (1 - ε₂)) / D
  have ht_nonneg : 0 ≤ t_k := div_nonneg (by positivity) hD_pos.le
  have h1mt_eq : 1 - t_k = (β_k ^ 2 * (1 - ε₁)) / D := by
    dsimp only [t_k, D]
    field_simp [hD_pos.ne']
    ring
  have h1mt_nonneg : 0 ≤ 1 - t_k := by
    rw [h1mt_eq]; positivity
  have hcomb : t_k * (((1 - ε₁) / (2 * L)) * ‖lamNext - lamStar‖ ^ 2) +
      (1 - t_k) * (((1 - ε₂) / 2) * ‖zNext - zStar‖ ^ 2) ≤
      (1 / 2) * (weightedNormSqM β_k (zPrev - zStar, lamPrev - lamStar) -
        weightedNormSqM β_k (zNext - zStar, lamNext - lamStar)) := by
    have h1 := mul_le_mul_of_nonneg_left hest1 ht_nonneg
    have h2 := mul_le_mul_of_nonneg_left hest2 h1mt_nonneg
    have hsum : t_k + (1 - t_k) = 1 := by ring
    calc
      t_k * (((1 - ε₁) / (2 * L)) * ‖lamNext - lamStar‖ ^ 2) +
          (1 - t_k) * (((1 - ε₂) / 2) * ‖zNext - zStar‖ ^ 2)
          ≤ t_k * ((1 / 2) * (weightedNormSqM β_k (zPrev - zStar, lamPrev - lamStar) -
              weightedNormSqM β_k (zNext - zStar, lamNext - lamStar))) +
            (1 - t_k) * ((1 / 2) * (weightedNormSqM β_k (zPrev - zStar, lamPrev - lamStar) -
              weightedNormSqM β_k (zNext - zStar, lamNext - lamStar))) := add_le_add h1 h2
      _ = (t_k + (1 - t_k)) * ((1 / 2) *
            (weightedNormSqM β_k (zPrev - zStar, lamPrev - lamStar) -
              weightedNormSqM β_k (zNext - zStar, lamNext - lamStar))) := by ring
      _ = (1 / 2) * (weightedNormSqM β_k (zPrev - zStar, lamPrev - lamStar) -
            weightedNormSqM β_k (zNext - zStar, lamNext - lamStar)) := by rw [hsum, one_mul]
  set δ_k := ((1 - ε₁) * (1 - ε₂) * β_k) / ((1 - ε₁) * β_k ^ 2 + (1 - ε₂) * L)
  set δ_min := ((1 - ε₁) * (1 - ε₂) * β_low) / ((1 - ε₁) * β_high ^ 2 + (1 - ε₂) * L)
  have hδ_min_pos : 0 < δ_min := by dsimp only [δ_min]; positivity
  have hδ_le : δ_min ≤ δ_k := by
    dsimp only [δ_min, δ_k]
    apply div_le_div₀ (by positivity)
    · exact mul_le_mul_of_nonneg_left hlow (by positivity)
    · positivity
    · have hsq : β_k ^ 2 ≤ β_high ^ 2 := by nlinarith
      linarith [mul_le_mul_of_nonneg_left hsq h1mε₁.le]
  have hcoeff_lam : t_k * ((1 - ε₁) / (2 * L)) + β_k⁻¹ / 2 = (β_k⁻¹ / 2) * (1 + δ_k) := by
    dsimp only [t_k, D, δ_k]
    field_simp [hD_pos.ne', hβk.ne', hL_pos.ne']
    ring
  have hcoeff_z : (1 - t_k) * ((1 - ε₂) / 2) + β_k / 2 = (β_k / 2) * (1 + δ_k) := by
    rw [h1mt_eq]
    dsimp only [D, δ_k]
    field_simp [hD_pos.ne', hβk.ne']
    ring
  have hsq_bound : (1 + δ_min) * weightedNormSqM β_k (zNext - zStar, lamNext - lamStar) ≤
      weightedNormSqM β_k (zPrev - zStar, lamPrev - lamStar) := by
    have h1 : (1 + δ_min) * weightedNormSqM β_k (zNext - zStar, lamNext - lamStar) ≤
        (1 + δ_k) * weightedNormSqM β_k (zNext - zStar, lamNext - lamStar) :=
      mul_le_mul_of_nonneg_right (by linarith) (weightedNormSqM_nonneg hβk _)
    have h2 : (1 + δ_k) * weightedNormSqM β_k (zNext - zStar, lamNext - lamStar) ≤
        weightedNormSqM β_k (zPrev - zStar, lamPrev - lamStar) := by
      simp only [weightedNormSqM_def] at hcomb ⊢
      have hlin : (1 / 2) * ((1 + δ_k) *
          (β_k * ‖zNext - zStar‖ ^ 2 + β_k⁻¹ * ‖lamNext - lamStar‖ ^ 2)) =
          ((β_k / 2) * (1 + δ_k)) * ‖zNext - zStar‖ ^ 2 +
            ((β_k⁻¹ / 2) * (1 + δ_k)) * ‖lamNext - lamStar‖ ^ 2 := by ring
      rw [← hcoeff_z, ← hcoeff_lam] at hlin
      linarith
    exact h1.trans h2
  set q₁ := exactContractionFactor L β_low β_high
  have hq₁_eq : q₁ = Real.sqrt (1 / (1 + δ_min)) := rfl
  have hq₁_nonneg : 0 ≤ q₁ := (exactContractionFactor_pos hL_pos hlow_pos hhigh_pos).le
  rw [← sq_le_sq₀ (weightedNormM_nonneg β_k _)
      (mul_nonneg hq₁_nonneg (weightedNormM_nonneg β_k _)),
    weightedNormM_sq hβk, mul_pow, weightedNormM_sq hβk, hq₁_eq,
    Real.sq_sqrt (one_div_nonneg.mpr (by positivity)), one_div]
  exact (le_inv_mul_iff₀ (by positivity : 0 < 1 + δ_min)).mpr hsq_bound

/-- **Theorem 1 (`thm: exact Convergence rate`, trajectory form under Assumption 1)**:
along an exact ADMM trajectory $\{\hat{\omega}^k\}$ with dual-subgradient initialization
$-\hat{\lambda}^0 \in \partial R(\hat{z}^0)$ and penalty schedule `IsPenaltySchedule β η`,
$\|\hat{v}^{k+1} - v^*\|_{M_k} \le q_1 \|\hat{v}^k - v^*\|_{M_k}$ for all $k \ge 0$, where
$q_1 = \mathrm{exactContractionFactor}\ L\ \underline{\beta}\ \overline{\beta} \in (0, 1)$. -/
theorem exact_admm_contraction {α : Type*} [MeasurableSpace α] {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {μ : Measure α} {SBar : Lp ℝ 2 μ →L[ℝ] Y}
    {y₀ y_d : Y} {γ_d γ_s a b : ℝ} (hγd : 0 ≤ γ_d)
    {β η : ℕ → ℝ} (hpen : IsPenaltySchedule β η)
    {uStar zStar lamStar : Lp ℝ 2 μ}
    (hopt : IsOptimalSaddlePoint SBar y₀ y_d γ_d γ_s a b uStar zStar lamStar)
    {uHat zHat lamHat : ℕ → Lp ℝ 2 μ}
    (hsub0 : MemSubdiffNonsmoothReg μ γ_s a b (zHat 0) (-lamHat 0))
    (htraj : IsExactAdmmTraj SBar y₀ y_d γ_d γ_s a b β uHat zHat lamHat) (k : ℕ) :
    weightedNormM (β k) (zHat (k + 1) - zStar, lamHat (k + 1) - lamStar) ≤
      exactContractionFactor (smoothLipConst SBar γ_d)
        (betaLower β η) (betaUpper β η) *
        weightedNormM (β k) (zHat k - zStar, lamHat k - lamStar) := by
  have hsub_k : ∀ n : ℕ, MemSubdiffNonsmoothReg μ γ_s a b (zHat n) (-lamHat n) := by
    intro n
    induction n with
    | zero => exact hsub0
    | succ m _ => exact memSubdiffNonsmoothReg_neg_of_isExactAdmmStep (htraj m)
  exact exact_admm_step_contraction hγd (betaLower_pos hpen) (betaLower_le hpen k)
    (le_betaUpper hpen k) hopt (hsub_k k) (htraj k)

end ExactContraction

/-! ### 4. Step-0 dual-subgradient initialization counterexample -/

section Counterexample

/-- Explicit counterexample on `Fin 1` showing that at iteration $k = 0$, if the initial pair
$(\hat{z}^0, \hat{\lambda}^0)$ does not satisfy $-\hat{\lambda}^0 \in \partial R(\hat{z}^0)$,
Lemma 1 (`eq:estimate for KKT`) can fail at $k = 0$: with $\mathcal{C} = [0, 1]$,
$\gamma_d = \gamma_s = 0$, $\beta_0 = 1$, $(u^*, z^*, \lambda^*) = (0, 0, 0)$, and
$(\hat{u}^0, \hat{z}^0, \hat{\lambda}^0) = (0, 0, -1)$, the exact step gives
$(\hat{u}^1, \hat{z}^1, \hat{\lambda}^1) = (-1/2, 1/2, 0)$, where the left-hand side of
eq. `\label{eq:estimate for KKT}` equals $+1/4$ while the right-hand side equals $-1/4$. -/
theorem exists_exactAdmm_step_zero_counterexample :
    ∃ (uStar zStar lamStar u0 z0 lam0 u1 z1 lam1 : Lp ℝ 2 (Measure.count : Measure (Fin 1))),
      IsOptimalSaddlePoint (0 : Lp ℝ 2 (Measure.count : Measure (Fin 1)) →L[ℝ] ℝ) 0 0 0 0 0 1
        uStar zStar lamStar ∧
      IsExactAdmmStep (0 : Lp ℝ 2 (Measure.count : Measure (Fin 1)) →L[ℝ] ℝ) 0 0 0 0 0 1 1
        u0 z0 lam0 u1 z1 lam1 ∧
      ¬ (⟪smoothObjectiveGrad (0 : Lp ℝ 2 (Measure.count : Measure (Fin 1)) →L[ℝ] ℝ) 0 0 0 u1,
            u1 - uStar⟫_ℝ +
          ⟪-lam1, z1 - zStar⟫_ℝ - ⟪lamStar, u1 - z1⟫_ℝ ≤
        (1 / 2) * (weightedNormSqM 1 (z0 - zStar, lam0 - lamStar) -
          weightedNormSqM 1 (z1 - zStar, lam1 - lamStar) -
          weightedNormSqM 1 (z1 - z0, lam1 - lam0))) := by
  let μ : Measure (Fin 1) := Measure.count
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let oneLp : Lp ℝ 2 μ := constControlLp μ 1
  have hone_sq : ‖oneLp‖ ^ 2 = (1 : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hae : (fun p : Fin 1 ↦ ⟪oneLp p, oneLp p⟫_ℝ) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
      filter_upwards [constControlLp_ae_eq μ 1] with p hp
      rw [hp, real_inner_self_eq_norm_sq]
      norm_num
    rw [integral_congr_ae hae, integral_const]
    simp [μ, Measure.real]
  have hone_norm : ‖oneLp‖ = 1 := by
    have hmul : ‖oneLp‖ * ‖oneLp‖ = 1 := by simpa [sq] using hone_sq
    rcases mul_self_eq_one_iff.mp hmul with h | h
    · exact h
    · linarith [norm_nonneg oneLp]
  have hmem_const : ∀ c : ℝ, 0 ≤ c → c ≤ 1 → constControlLp μ c ∈ admissibleBox μ 0 1 :=
    fun c hc0 hc1 ↦ constControlLp_mem_admissibleBox μ hc0 hc1
  have hone_mem_0 : (0 : Lp ℝ 2 μ) ∈ admissibleBox μ 0 1 := by
    have h0 := hmem_const 0 le_rfl zero_le_one
    rwa [constControlLp_zero] at h0
  let z1 : Lp ℝ 2 μ := constControlLp μ (1 / 2)
  have hz1_mem : z1 ∈ admissibleBox μ 0 1 :=
    hmem_const (1 / 2) (by norm_num) (by norm_num)
  have hz1_eq : z1 = (1 / 2 : ℝ) • oneLp := by
    apply Lp.ext
    filter_upwards [constControlLp_ae_eq μ (1 / 2), constControlLp_ae_eq μ 1,
      Lp.coeFn_smul (1 / 2 : ℝ) oneLp] with p hp1 hp2 hp3
    rw [hp1, hp3, Pi.smul_apply, hp2, smul_eq_mul, mul_one]
  let u1 : Lp ℝ 2 μ := (-1 / 2 : ℝ) • oneLp
  let lam0 : Lp ℝ 2 μ := (-1 : ℝ) • oneLp
  let lam1 : Lp ℝ 2 μ := 0
  have hopt : IsOptimalSaddlePoint (0 : Lp ℝ 2 μ →L[ℝ] ℝ) 0 0 0 0 0 1 0 0 0 := by
    refine ⟨rfl, hone_mem_0, fun u {z} _ ↦ ?_⟩
    rw [smoothObjective_apply, smoothObjective_apply]
    simp only [zero_div, zero_mul, zero_add, l1NormLp_zero, mul_zero, inner_zero_left, sub_zero,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  have hstep : IsExactAdmmStep (0 : Lp ℝ 2 μ →L[ℝ] ℝ) 0 0 0 0 0 1 1 0 0 lam0 u1 z1 lam1 := by
    refine ⟨?_, ⟨hz1_mem, fun z _ ↦ ?_⟩, ?_⟩
    · rw [smoothObjectiveGrad_apply, zero_smul, add_zero, sub_zero, one_smul]
      dsimp only [u1, lam0]
      module
    · have hvec : lam0 - (1 : ℝ) • (u1 - z1) = 0 := by
        rw [hz1_eq]
        dsimp only [lam0, u1]
        module
      rw [hvec, inner_zero_right]
      norm_num
    · rw [hz1_eq]
      dsimp only [lam1, lam0, u1]
      module
  refine ⟨0, 0, 0, 0, 0, lam0, u1, z1, lam1, hopt, hstep, ?_⟩
  have hnorm_u1 : ‖u1‖ ^ 2 = (1 / 4 : ℝ) := by
    dsimp only [u1]
    rw [norm_smul, Real.norm_eq_abs, hone_norm, mul_one, sq_abs]
    norm_num
  have hnorm_z1 : ‖z1‖ ^ 2 = (1 / 4 : ℝ) := by
    rw [hz1_eq, norm_smul, Real.norm_eq_abs, hone_norm, mul_one, sq_abs]
    norm_num
  have hnorm_lam0 : ‖lam0‖ ^ 2 = 1 := by
    dsimp only [lam0]
    rw [norm_smul, Real.norm_eq_abs, hone_norm, mul_one, sq_abs]
    norm_num
  have hnorm_lam1_sub : ‖lam1 - lam0‖ ^ 2 = 1 := by
    change ‖(0 : Lp ℝ 2 μ) - lam0‖ ^ 2 = 1
    rwa [zero_sub, norm_neg]
  have hlhs : ⟪smoothObjectiveGrad (0 : Lp ℝ 2 μ →L[ℝ] ℝ) 0 0 0 u1, u1 - 0⟫_ℝ +
      ⟪-lam1, z1 - 0⟫_ℝ - ⟪(0 : Lp ℝ 2 μ), u1 - z1⟫_ℝ = 1 / 4 := by
    have hgrad_u1 : smoothObjectiveGrad (0 : Lp ℝ 2 μ →L[ℝ] ℝ) 0 0 0 u1 = u1 := by
      rw [smoothObjectiveGrad_apply, zero_smul, add_zero]
    have hlam1_zero : lam1 = 0 := rfl
    rw [hgrad_u1, hlam1_zero, neg_zero, inner_zero_left, inner_zero_left, sub_zero, sub_zero,
      add_zero, real_inner_self_eq_norm_sq, hnorm_u1]
  have hrhs : (1 / 2 : ℝ) * (weightedNormSqM 1 ((0 : Lp ℝ 2 μ) - 0, lam0 - 0) -
      weightedNormSqM 1 (z1 - 0, lam1 - 0) - weightedNormSqM 1 (z1 - 0, lam1 - lam0)) = -1 / 4 := by
    have hlam1_zero : lam1 = 0 := rfl
    simp only [weightedNormSqM_def, sub_self, sub_zero, one_mul, inv_one, norm_zero,
      zero_pow (by norm_num : 2 ≠ 0), zero_add, hlam1_zero, add_zero]
    rw [hnorm_lam0, hnorm_z1, hnorm_lam1_sub]
    norm_num
  rw [hlhs, hrhs]
  norm_num

end Counterexample

end Papers.arxiv_2603_00769
