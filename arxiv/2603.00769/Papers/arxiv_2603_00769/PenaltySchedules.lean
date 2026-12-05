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

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.PSeries

/-!
# Adaptive Penalty Schedules, Summable Inexactness Tolerances, and $M_k$-Weighted Norms

This module formalizes the standing parameter assumptions, adaptive penalty-parameter update
rule, summable inexactness schedules, and time-varying $M_k$-weighted Hilbert product norms used in
the convergence analysis of the inexact alternating direction method of multipliers (ADMM) in
Song, Yang, Yang, and Yuan (`arXiv:2603.00769`).

## Main declarations

- **Penalty schedules and uniform bounds**:
  `Papers.«arxiv-2603.00769».IsPenaltySchedule`,
  `Papers.«arxiv-2603.00769».isPenaltySchedule_const`,
  `Papers.«arxiv-2603.00769».beta_pos_of_isPenaltySchedule`,
  `Papers.«arxiv-2603.00769».penaltyInfProd`,
  `Papers.«arxiv-2603.00769».betaLower`, `Papers.«arxiv-2603.00769».betaUpper`,
  `Papers.«arxiv-2603.00769».betaLower_le`, `Papers.«arxiv-2603.00769».le_betaUpper`,
  `Papers.«arxiv-2603.00769».adaptiveBetaStep`,
  `Papers.«arxiv-2603.00769».isPenaltySchedule_of_adaptiveBetaStep`.
- **Summable inexactness tolerances**:
  `Papers.«arxiv-2603.00769».IsSummableTolerance`,
  `Papers.«arxiv-2603.00769».tendsto_zero_of_isSummableTolerance`,
  `Papers.«arxiv-2603.00769».isSummableTolerance_geometric`,
  `Papers.«arxiv-2603.00769».isSummableTolerance_rpow`.
- **$M_k$-weighted product norms and polarization**:
  `Papers.«arxiv-2603.00769».weightedNormSqM`, `Papers.«arxiv-2603.00769».weightedNormM`,
  `Papers.«arxiv-2603.00769».weightedNormM_triangle`,
  `Papers.«arxiv-2603.00769».norm_sq_add_le_mul_weightedNormSqM`,
  `Papers.«arxiv-2603.00769».weightedNormSqM_succ_le`,
  `Papers.«arxiv-2603.00769».weightedNormSqM_succ_sub_le`,
  `Papers.«arxiv-2603.00769».weightedNormM_succ_le`,
  `Papers.«arxiv-2603.00769».weightedNormSqM_polarization`.

## Source correspondence

Corresponds to `Manuscript.tex` (`arXiv:2603.00769`):
- Section 3.1, Assumptions `\label{assume:augmented parameter}` and
  `\label{assume:criterion parameter}`, eq. `\label{eq:induced norm}`, Section 3.3, Lemma
  `\label{lem:inexact solution bounded}`, eqs. `\label{eq:Assump 1 vk-v*}`,
  `\label{eq: uniform_bound}`, Remark 2, and Section 4.1 (`\label{eq:update of beta}`):
  `IsPenaltySchedule`, `penaltyInfProd`, `betaLower`, `betaUpper`, `adaptiveBetaStep`,
  `isPenaltySchedule_of_adaptiveBetaStep`, `IsSummableTolerance`,
  `isSummableTolerance_geometric`, `isSummableTolerance_rpow`, `weightedNormSqM`,
  `weightedNormM`, `weightedNormSqM_succ_sub_le`, `weightedNormM_succ_le`,
  `weightedNormSqM_polarization`.
-/

@[expose] public section

open Filter Finset
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2603_00769

/-! ### 1. Adaptive penalty schedules and uniform bounds -/

section Schedules

/-- Adaptive ADMM penalty-schedule condition: $\beta_0 > 0$, $\eta_k \ge 0$,
$\sum_{k=0}^\infty \eta_k < \infty$, and
$(1 + \eta_k)^{-1} \beta_k \le \beta_{k+1} \le (1 + \eta_k) \beta_k$ for all $k \in \mathbb{N}$. -/
def IsPenaltySchedule (β η : ℕ → ℝ) : Prop :=
  0 < β 0 ∧ (∀ k, 0 ≤ η k) ∧ Summable η ∧
    ∀ k, (1 / (1 + η k)) * β k ≤ β (k + 1) ∧ β (k + 1) ≤ (1 + η k) * β k

lemma isPenaltySchedule_def (β η : ℕ → ℝ) :
    IsPenaltySchedule β η = (0 < β 0 ∧ (∀ k, 0 ≤ η k) ∧ Summable η ∧
      ∀ k, (1 / (1 + η k)) * β k ≤ β (k + 1) ∧ β (k + 1) ≤ (1 + η k) * β k) := rfl

@[simp, grind =]
lemma isPenaltySchedule_iff {β η : ℕ → ℝ} :
    IsPenaltySchedule β η ↔ 0 < β 0 ∧ (∀ k, 0 ≤ η k) ∧ Summable η ∧
      ∀ k, (1 / (1 + η k)) * β k ≤ β (k + 1) ∧ β (k + 1) ≤ (1 + η k) * β k := Iff.rfl

/-- Any constant positive penalty $\beta_k \equiv \beta_0 > 0$ with $\eta_k \equiv 0$ satisfies
`IsPenaltySchedule`. -/
theorem isPenaltySchedule_const {β₀ : ℝ} (hβ₀ : 0 < β₀) :
    IsPenaltySchedule (fun _ ↦ β₀) (fun _ ↦ 0) :=
  ⟨hβ₀, fun _ ↦ le_rfl, summable_zero, fun _ ↦ by simp⟩

/-- Under `IsPenaltySchedule β η`, every iterate penalty $\beta_k$ is strictly positive. -/
theorem beta_pos_of_isPenaltySchedule {β η : ℕ → ℝ} (h : IsPenaltySchedule β η) (k : ℕ) :
    0 < β k := by
  induction k with
  | zero => exact h.1
  | succ k ih =>
    exact lt_of_lt_of_le (mul_pos (one_div_pos.mpr (by linarith [h.2.1 k])) ih) (h.2.2.2 k).1

/-- Partial products $\prod_{i=0}^{n-1} (1 + \eta_i)$ are at least $1$ when $\eta_k \ge 0$. -/
theorem one_le_prod_one_add {η : ℕ → ℝ} (hη : ∀ k, 0 ≤ η k) (n : ℕ) :
    1 ≤ ∏ i ∈ range n, (1 + η i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [prod_range_succ]; nlinarith [hη n]

/-- Exponential upper bound $\prod_{i \in s} (1 + \eta_i) \le \exp(\sum_{k=0}^\infty \eta_k)$ for
every finite index set $s \subseteq \mathbb{N}$ when $\eta \ge 0$ is summable. -/
theorem prod_one_add_le_exp_tsum {η : ℕ → ℝ} (hη : ∀ k, 0 ≤ η k) (hsum : Summable η)
    (s : Finset ℕ) : ∏ i ∈ s, (1 + η i) ≤ Real.exp (∑' k, η k) := by
  calc
    ∏ i ∈ s, (1 + η i) ≤ ∏ i ∈ s, Real.exp (η i) := by
      classical
      refine Finset.induction_on s (by simp) fun k t hkt ih ↦ ?_
      rw [prod_insert hkt, prod_insert hkt]
      exact mul_le_mul (by linarith [Real.add_one_le_exp (η k)]) ih
        (prod_nonneg fun i _ ↦ by linarith [hη i]) (Real.exp_nonneg _)
    _ = Real.exp (∑ i ∈ s, η i) := (Real.exp_sum s η).symm
    _ ≤ Real.exp (∑' k, η k) := Real.exp_le_exp.mpr (hsum.sum_le_tsum s fun i _ ↦ hη i)

/-- Finite partial-product lower bound $(\prod_{i < k} (1 + \eta_i))^{-1} \beta_0 \le \beta_k$. -/
theorem inv_prod_mul_beta_zero_le_of_isPenaltySchedule {β η : ℕ → ℝ}
    (h : IsPenaltySchedule β η) (k : ℕ) : (∏ i ∈ range k, (1 + η i))⁻¹ * β 0 ≤ β k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      (∏ i ∈ range (k + 1), (1 + η i))⁻¹ * β 0
          = (1 / (1 + η k)) * ((∏ i ∈ range k, (1 + η i))⁻¹ * β 0) := by
            rw [prod_range_succ, mul_inv]; ring
      _ ≤ (1 / (1 + η k)) * β k :=
        mul_le_mul_of_nonneg_left ih (one_div_nonneg.mpr (by linarith [h.2.1 k]))
      _ ≤ β (k + 1) := (h.2.2.2 k).1

/-- Finite partial-product upper bound $\beta_k \le (\prod_{i < k} (1 + \eta_i)) \beta_0$. -/
theorem beta_le_prod_mul_beta_zero_of_isPenaltySchedule {β η : ℕ → ℝ}
    (h : IsPenaltySchedule β η) (k : ℕ) : β k ≤ (∏ i ∈ range k, (1 + η i)) * β 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      β (k + 1) ≤ (1 + η k) * β k := (h.2.2.2 k).2
      _ ≤ (1 + η k) * ((∏ i ∈ range k, (1 + η i)) * β 0) :=
        mul_le_mul_of_nonneg_left ih (by linarith [h.2.1 k])
      _ = (∏ i ∈ range (k + 1), (1 + η i)) * β 0 := by rw [prod_range_succ]; ring

/-- Infinite-product factor $\prod_{k=0}^\infty (1 + \eta_k)$ governing uniform penalty bounds. -/
noncomputable def penaltyInfProd (η : ℕ → ℝ) : ℝ := ∏' k, (1 + η k)

lemma penaltyInfProd_def (η : ℕ → ℝ) : penaltyInfProd η = ∏' k, (1 + η k) := rfl

private lemma multipliable_one_add {η : ℕ → ℝ} (hη : ∀ k, 0 ≤ η k) (hsum : Summable η) :
    Multipliable (fun k ↦ 1 + η k) := by
  have hmono : Monotone (fun s : Finset ℕ ↦ ∏ i ∈ s, (1 + η i)) := fun s t hst ↦
    Finset.prod_le_prod_of_subset_of_one_le₀ hst (fun i _ ↦ by linarith [hη i])
      (fun i _ _ ↦ by linarith [hη i])
  refine ⟨_, tendsto_atTop_ciSup hmono ⟨Real.exp (∑' k, η k), ?_⟩⟩
  rintro _ ⟨s, rfl⟩
  exact prod_one_add_le_exp_tsum hη hsum s

/-- When $\eta \ge 0$ is summable, $\prod_{k=0}^\infty (1 + \eta_k)$ converges unconditionally to
`penaltyInfProd η`. -/
theorem hasProd_penaltyInfProd {η : ℕ → ℝ} (hη : ∀ k, 0 ≤ η k) (hsum : Summable η) :
    HasProd (fun k ↦ 1 + η k) (penaltyInfProd η) :=
  (multipliable_one_add hη hsum).hasProd

/-- For any nonnegative sequence $\eta$, $1 \le \prod_{k=0}^\infty (1 + \eta_k)$. -/
theorem one_le_penaltyInfProd {η : ℕ → ℝ} (hη : ∀ k, 0 ≤ η k) : 1 ≤ penaltyInfProd η := by
  rw [penaltyInfProd_def]
  by_cases hm : Multipliable (fun k ↦ 1 + η k)
  · simpa using hm.prod_le_tprod_of_nonneg (s := ∅) (by simp) (fun i _ ↦ by linarith [hη i])
  · rw [tprod_eq_one_of_not_multipliable hm]

/-- For any nonnegative sequence $\eta$, `penaltyInfProd η` is strictly positive. -/
theorem penaltyInfProd_pos {η : ℕ → ℝ} (hη : ∀ k, 0 ≤ η k) : 0 < penaltyInfProd η :=
  lt_of_lt_of_le zero_lt_one (one_le_penaltyInfProd hη)

/-- Exponential upper bound $\prod_{k=0}^\infty (1 + \eta_k) \le \exp(\sum_{k=0}^\infty \eta_k)$. -/
theorem penaltyInfProd_le_exp {η : ℕ → ℝ} (hη : ∀ k, 0 ≤ η k) (hsum : Summable η) :
    penaltyInfProd η ≤ Real.exp (∑' k, η k) :=
  hasProd_le_of_prod_le (hasProd_penaltyInfProd hη hsum) (prod_one_add_le_exp_tsum hη hsum)

/-- Uniform positive lower bound
$\underline{\beta} = (\prod_{k=0}^\infty (1 + \eta_k))^{-1} \beta_0$ for an adaptive penalty. -/
noncomputable def betaLower (β η : ℕ → ℝ) : ℝ := (penaltyInfProd η)⁻¹ * β 0

lemma betaLower_def (β η : ℕ → ℝ) : betaLower β η = (penaltyInfProd η)⁻¹ * β 0 := rfl

/-- Uniform finite upper bound $\overline{\beta} = (\prod_{k=0}^\infty (1 + \eta_k)) \beta_0$
for an adaptive penalty. -/
noncomputable def betaUpper (β η : ℕ → ℝ) : ℝ := penaltyInfProd η * β 0

lemma betaUpper_def (β η : ℕ → ℝ) : betaUpper β η = penaltyInfProd η * β 0 := rfl

/-- Under `IsPenaltySchedule β η`, `betaLower β η` is strictly positive. -/
theorem betaLower_pos {β η : ℕ → ℝ} (h : IsPenaltySchedule β η) : 0 < betaLower β η :=
  mul_pos (inv_pos.mpr (penaltyInfProd_pos h.2.1)) h.1

/-- Under `IsPenaltySchedule β η`, `betaUpper β η` is strictly positive. -/
theorem betaUpper_pos {β η : ℕ → ℝ} (h : IsPenaltySchedule β η) : 0 < betaUpper β η :=
  mul_pos (penaltyInfProd_pos h.2.1) h.1

/-- Uniform lower bound $\underline{\beta} \le \beta_k$ for all $k \in \mathbb{N}$ under
`IsPenaltySchedule β η`. -/
theorem betaLower_le {β η : ℕ → ℝ} (h : IsPenaltySchedule β η) (k : ℕ) :
    betaLower β η ≤ β k := by
  have hPk_pos : 0 < ∏ i ∈ range k, (1 + η i) :=
    lt_of_lt_of_le zero_lt_one (one_le_prod_one_add h.2.1 k)
  have hPk_le : (∏ i ∈ range k, (1 + η i)) ≤ penaltyInfProd η :=
    (multipliable_one_add h.2.1 h.2.2.1).prod_le_tprod_of_nonneg (s := range k)
      (fun i _ ↦ by linarith [h.2.1 i]) (fun i _ ↦ by linarith [h.2.1 i])
  exact (mul_le_mul_of_nonneg_right (inv_anti₀ hPk_pos hPk_le) h.1.le).trans
    (inv_prod_mul_beta_zero_le_of_isPenaltySchedule h k)

/-- Uniform upper bound $\beta_k \le \overline{\beta}$ for all $k \in \mathbb{N}$ under
`IsPenaltySchedule β η`. -/
theorem le_betaUpper {β η : ℕ → ℝ} (h : IsPenaltySchedule β η) (k : ℕ) :
    β k ≤ betaUpper β η := by
  have hPk_le : (∏ i ∈ range k, (1 + η i)) ≤ penaltyInfProd η :=
    (multipliable_one_add h.2.1 h.2.2.1).prod_le_tprod_of_nonneg (s := range k)
      (fun i _ ↦ by linarith [h.2.1 i]) (fun i _ ↦ by linarith [h.2.1 i])
  exact (beta_le_prod_mul_beta_zero_of_isPenaltySchedule h k).trans
    (mul_le_mul_of_nonneg_right hPk_le h.1.le)

/-- Under `IsPenaltySchedule β η`, $\underline{\beta} \le \overline{\beta}$. -/
theorem betaLower_le_betaUpper {β η : ℕ → ℝ} (h : IsPenaltySchedule β η) :
    betaLower β η ≤ betaUpper β η :=
  (betaLower_le h 0).trans (le_betaUpper h 0)

/-- Counterexample showing why the infinite product bounding $\beta_k$ must start at $k = 0$
rather than $k = 1$: for $\eta_0 = 1$, $\eta_{k+1} = 0$, $\beta_0 = 1$, and $\beta_{k+1} = 2$,
`IsPenaltySchedule β η` holds yet
$\beta_1 = 2 > 1 = (\prod_{k=0}^\infty (1 + \eta_{k+1}))\beta_0$. -/
theorem exists_isPenaltySchedule_not_le_prod_from_one :
    ∃ β η : ℕ → ℝ, IsPenaltySchedule β η ∧
      ¬ (β 1 ≤ (∏' k, (1 + η (k + 1))) * β 0) := by
  refine ⟨fun k ↦ if k = 0 then 1 else 2, fun k ↦ if k = 0 then 1 else 0, ?_, ?_⟩
  · refine ⟨by simp, fun k ↦ by by_cases hk : k = 0 <;> simp [hk], ?_, fun k ↦ ?_⟩
    · refine (hasSum_single 0 (f := fun k : ℕ ↦ if k = 0 then (1 : ℝ) else 0)
        fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk).summable
    · cases k with
      | zero => norm_num
      | succ k => simp
  · have hcongr : (fun k : ℕ ↦ 1 + (if k + 1 = 0 then (1 : ℝ) else 0)) = fun _ ↦ 1 := by
      ext k; simp
    rw [hcongr, tprod_one]
    norm_num

/-- Adaptive residual-balancing update step for $\beta_{k+1}$ (`k ≥ 1`) given primal residual norm
`primalRes = ‖u^k - z^k‖`, scaled dual change `dualChange = β_{k-1} * ‖z^{k-1} - z^k‖`, current
penalty `β_k`, and step-control parameter `η_k`. -/
noncomputable def adaptiveBetaStep (η_k β_k dualChange primalRes : ℝ) : ℝ :=
  if dualChange < (1 / 4 : ℝ) * primalRes then (1 + η_k) * β_k
  else if (1 / 4 : ℝ) * primalRes < dualChange then β_k / (1 + η_k)
  else β_k

lemma adaptiveBetaStep_def (η_k β_k dualChange primalRes : ℝ) :
    adaptiveBetaStep η_k β_k dualChange primalRes =
      if dualChange < (1 / 4 : ℝ) * primalRes then (1 + η_k) * β_k
      else if (1 / 4 : ℝ) * primalRes < dualChange then β_k / (1 + η_k)
      else β_k := rfl

/-- Each `adaptiveBetaStep` satisfies the two-sided multiplicative bracket
`(1 / (1 + η_k)) * β_k ≤ β_{k+1} ≤ (1 + η_k) * β_k` whenever `0 ≤ η_k` and `0 ≤ β_k`. -/
theorem adaptiveBetaStep_bounds {η_k β_k : ℝ} (hη : 0 ≤ η_k) (hβ : 0 ≤ β_k)
    (dualChange primalRes : ℝ) :
    (1 / (1 + η_k)) * β_k ≤ adaptiveBetaStep η_k β_k dualChange primalRes ∧
      adaptiveBetaStep η_k β_k dualChange primalRes ≤ (1 + η_k) * β_k := by
  have h1 : 1 ≤ 1 + η_k := by linarith
  have hlow_le_mid : (1 / (1 + η_k)) * β_k ≤ β_k := by
    rw [one_div, inv_mul_eq_div]
    exact div_le_self hβ h1
  have hmid_le_high : β_k ≤ (1 + η_k) * β_k := le_mul_of_one_le_left hβ h1
  rw [adaptiveBetaStep_def]
  split_ifs
  · exact ⟨hlow_le_mid.trans hmid_le_high, le_rfl⟩
  · have hdiv_eq : β_k / (1 + η_k) = (1 / (1 + η_k)) * β_k := by ring
    rw [hdiv_eq]
    exact ⟨le_rfl, hlow_le_mid.trans hmid_le_high⟩
  · exact ⟨hlow_le_mid, hmid_le_high⟩

/-- Any sequence $\{\beta_k\}$ initialized with $\beta_0 > 0$ and $(1 + \eta_0)^{-1} \beta_0 \le
\beta_1 \le (1 + \eta_0)\beta_0$ and updated for $k \ge 1$ by `adaptiveBetaStep` satisfies
`IsPenaltySchedule β η` whenever $\eta_k \ge 0$ is summable. -/
theorem isPenaltySchedule_of_adaptiveBetaStep {β η : ℕ → ℝ} {dualChange primalRes : ℕ → ℝ}
    (hβ₀ : 0 < β 0) (hη_nonneg : ∀ k, 0 ≤ η k) (hη_sum : Summable η)
    (hβ₁ : (1 / (1 + η 0)) * β 0 ≤ β 1 ∧ β 1 ≤ (1 + η 0) * β 0)
    (hrec : ∀ k : ℕ, 1 ≤ k →
      β (k + 1) = adaptiveBetaStep (η k) (β k) (dualChange k) (primalRes k)) :
    IsPenaltySchedule β η := by
  have hstep : ∀ k : ℕ, 0 < β k ∧ (1 / (1 + η k)) * β k ≤ β (k + 1) ∧
      β (k + 1) ≤ (1 + η k) * β k := by
    intro k
    induction k with
    | zero => exact ⟨hβ₀, hβ₁⟩
    | succ k ih =>
      have hβk1 : 0 < β (k + 1) :=
        lt_of_lt_of_le (mul_pos (one_div_pos.mpr (by linarith [hη_nonneg k])) ih.1) ih.2.1
      refine ⟨hβk1, ?_⟩
      rw [hrec (k + 1) (Nat.succ_le_succ (Nat.zero_le k))]
      exact adaptiveBetaStep_bounds (hη_nonneg (k + 1)) hβk1.le _ _
  exact ⟨hβ₀, hη_nonneg, hη_sum, fun k ↦ (hstep k).2⟩

/-! ### 2. Summable inexactness tolerances -/

/-- Summable nonnegative inexactness tolerance condition: $\theta_k \ge 0$ for all $k$ and
$\sum_{k=0}^\infty \theta_k < \infty$. -/
def IsSummableTolerance (θ : ℕ → ℝ) : Prop := (∀ k, 0 ≤ θ k) ∧ Summable θ

lemma isSummableTolerance_def (θ : ℕ → ℝ) :
    IsSummableTolerance θ = ((∀ k, 0 ≤ θ k) ∧ Summable θ) := rfl

@[simp, grind =]
lemma isSummableTolerance_iff {θ : ℕ → ℝ} :
    IsSummableTolerance θ ↔ (∀ k, 0 ≤ θ k) ∧ Summable θ := Iff.rfl

/-- Any sequence satisfying `IsSummableTolerance` converges to $0$ as $k \to \infty$. -/
theorem tendsto_zero_of_isSummableTolerance {θ : ℕ → ℝ} (h : IsSummableTolerance θ) :
    Tendsto θ atTop (𝓝 0) :=
  h.2.tendsto_atTop_zero

/-- Geometric tolerance schedule $\theta_k = \theta_0 q_2^k$ satisfies `IsSummableTolerance`
whenever $\theta_0 \ge 0$ and $0 \le q_2 < 1$. -/
theorem isSummableTolerance_geometric {θ₀ q₂ : ℝ} (hθ₀ : 0 ≤ θ₀) (hq₀ : 0 ≤ q₂) (hq₁ : q₂ < 1) :
    IsSummableTolerance (fun k ↦ θ₀ * q₂ ^ k) :=
  ⟨fun k ↦ mul_nonneg hθ₀ (pow_nonneg hq₀ k), (summable_geometric_of_lt_one hq₀ hq₁).mul_left θ₀⟩

/-- Algebraic $p$-series tolerance schedule $\theta_k = \theta_0 / (k + 1)^\alpha$ satisfies
`IsSummableTolerance` whenever $\theta_0 \ge 0$ and $1 < \alpha$. -/
theorem isSummableTolerance_rpow {θ₀ α : ℝ} (hθ₀ : 0 ≤ θ₀) (hα : 1 < α) :
    IsSummableTolerance (fun k ↦ θ₀ / ((k + 1 : ℝ) ^ α)) := by
  refine ⟨fun k ↦ div_nonneg hθ₀ (Real.rpow_nonneg (by positivity) α), ?_⟩
  have h1 : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℝ) ^ α)) := by
    have hshift := (Real.summable_one_div_nat_rpow.mpr hα).comp_injective (add_left_injective 1)
    refine hshift.congr fun k ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Nat.cast_add, Nat.cast_one]
  exact (h1.mul_left θ₀).congr fun k ↦ by ring

end Schedules

/-! ### 3. $M_k$-weighted Hilbert product norms and polarization -/

section WeightedNormM

variable {H : Type*} [NormedAddCommGroup H]

/-- Squared $M$-weighted product norm $\|v\|_M^2 = \beta \|v_1\|^2 + \beta^{-1} \|v_2\|^2$ on
$H \times H$. -/
noncomputable def weightedNormSqM (β_val : ℝ) (v : H × H) : ℝ :=
  β_val * ‖v.1‖ ^ 2 + β_val⁻¹ * ‖v.2‖ ^ 2

lemma weightedNormSqM_def (β_val : ℝ) (v : H × H) :
    weightedNormSqM β_val v = β_val * ‖v.1‖ ^ 2 + β_val⁻¹ * ‖v.2‖ ^ 2 := rfl

@[simp, grind =]
lemma weightedNormSqM_zero (β_val : ℝ) : weightedNormSqM β_val (0 : H × H) = 0 := by
  rw [weightedNormSqM_def, Prod.fst_zero, Prod.snd_zero, norm_zero]; ring

@[simp, grind =]
lemma weightedNormSqM_neg (β_val : ℝ) (v : H × H) :
    weightedNormSqM β_val (-v) = weightedNormSqM β_val v := by
  rw [weightedNormSqM_def, weightedNormSqM_def, Prod.fst_neg, Prod.snd_neg, norm_neg, norm_neg]

/-- For $0 < \beta_{\mathrm{val}}$, `weightedNormSqM β_val v` is nonnegative. -/
theorem weightedNormSqM_nonneg {β_val : ℝ} (hβ : 0 < β_val) (v : H × H) :
    0 ≤ weightedNormSqM β_val v := by
  rw [weightedNormSqM_def]; positivity

/-- $M$-weighted product norm $\|v\|_M = (\beta \|v_1\|^2 + \beta^{-1} \|v_2\|^2)^{1/2}$ on
$H \times H$. -/
noncomputable def weightedNormM (β_val : ℝ) (v : H × H) : ℝ := Real.sqrt (weightedNormSqM β_val v)

lemma weightedNormM_def (β_val : ℝ) (v : H × H) :
    weightedNormM β_val v = Real.sqrt (weightedNormSqM β_val v) := rfl

/-- `weightedNormM β_val v` is always nonnegative. -/
theorem weightedNormM_nonneg (β_val : ℝ) (v : H × H) : 0 ≤ weightedNormM β_val v :=
  Real.sqrt_nonneg _

/-- Squaring `weightedNormM` recovers `weightedNormSqM` when $0 < \beta_{\mathrm{val}}$. -/
theorem weightedNormM_sq {β_val : ℝ} (hβ : 0 < β_val) (v : H × H) :
    weightedNormM β_val v ^ 2 = weightedNormSqM β_val v :=
  Real.sq_sqrt (weightedNormSqM_nonneg hβ v)

@[simp, grind =]
lemma weightedNormM_zero (β_val : ℝ) : weightedNormM β_val (0 : H × H) = 0 := by
  rw [weightedNormM_def, weightedNormSqM_zero, Real.sqrt_zero]

@[simp, grind =]
lemma weightedNormM_neg (β_val : ℝ) (v : H × H) :
    weightedNormM β_val (-v) = weightedNormM β_val v := by
  rw [weightedNormM_def, weightedNormSqM_neg, ← weightedNormM_def]

/-- Triangle inequality for the $M$-weighted norm on $H \times H$ for $0 < \beta_{\mathrm{val}}$. -/
theorem weightedNormM_triangle {β_val : ℝ} (hβ : 0 < β_val) (u v : H × H) :
    weightedNormM β_val (u + v) ≤ weightedNormM β_val u + weightedNormM β_val v := by
  have h_rhs : 0 ≤ weightedNormM β_val u + weightedNormM β_val v :=
    add_nonneg (weightedNormM_nonneg β_val u) (weightedNormM_nonneg β_val v)
  rw [← sq_le_sq₀ (weightedNormM_nonneg β_val (u + v)) h_rhs, weightedNormM_sq hβ]
  set a₁ := Real.sqrt β_val * ‖u.1‖
  set b₁ := Real.sqrt β_val * ‖v.1‖
  set a₂ := Real.sqrt β_val⁻¹ * ‖u.2‖
  set b₂ := Real.sqrt β_val⁻¹ * ‖v.2‖
  have hsq_u : weightedNormSqM β_val u = a₁ ^ 2 + a₂ ^ 2 := by
    dsimp only [a₁, a₂, weightedNormSqM]
    rw [mul_pow, mul_pow, Real.sq_sqrt hβ.le, Real.sq_sqrt (inv_nonneg.mpr hβ.le)]
  have hsq_v : weightedNormSqM β_val v = b₁ ^ 2 + b₂ ^ 2 := by
    dsimp only [b₁, b₂, weightedNormSqM]
    rw [mul_pow, mul_pow, Real.sq_sqrt hβ.le, Real.sq_sqrt (inv_nonneg.mpr hβ.le)]
  have hstep1 : weightedNormSqM β_val (u + v) ≤ (a₁ + b₁) ^ 2 + (a₂ + b₂) ^ 2 := by
    rw [weightedNormSqM_def]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u.1 v.1) 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u.2 v.2) 2
    have h3 : (a₁ + b₁) ^ 2 = β_val * (‖u.1‖ + ‖v.1‖) ^ 2 := by
      dsimp only [a₁, b₁]; rw [← mul_add, mul_pow, Real.sq_sqrt hβ.le]
    have h4 : (a₂ + b₂) ^ 2 = β_val⁻¹ * (‖u.2‖ + ‖v.2‖) ^ 2 := by
      dsimp only [a₂, b₂]; rw [← mul_add, mul_pow, Real.sq_sqrt (inv_nonneg.mpr hβ.le)]
    rw [h3, h4]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 hβ.le)
      (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hβ.le))
  have hcs : a₁ * b₁ + a₂ * b₂ ≤ weightedNormM β_val u * weightedNormM β_val v := by
    rw [← sq_le_sq₀ (by positivity)
      (mul_nonneg (weightedNormM_nonneg β_val u) (weightedNormM_nonneg β_val v)),
      mul_pow, weightedNormM_sq hβ u, weightedNormM_sq hβ v, hsq_u, hsq_v]
    nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)]
  have hexpand : (weightedNormM β_val u + weightedNormM β_val v) ^ 2 =
      a₁ ^ 2 + a₂ ^ 2 + (b₁ ^ 2 + b₂ ^ 2) +
        2 * (weightedNormM β_val u * weightedNormM β_val v) := by
    rw [add_sq, weightedNormM_sq hβ u, weightedNormM_sq hβ v, hsq_u, hsq_v]; ring
  linarith

/-- Component-norm upper bound in terms of `weightedNormSqM`: when
$0 < \beta_{\mathrm{low}} \le \beta_{\mathrm{val}} \le \beta_{\mathrm{high}}$,
$\|v_1\|^2 + \|v_2\|^2 \le \max(\beta_{\mathrm{high}}, \beta_{\mathrm{low}}^{-1}) \, \|v\|_M^2$. -/
theorem norm_sq_add_le_mul_weightedNormSqM {β_low β_val β_high : ℝ}
    (hlow_pos : 0 < β_low) (hlow : β_low ≤ β_val) (hhigh : β_val ≤ β_high) (v : H × H) :
    ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 ≤ max β_high β_low⁻¹ * weightedNormSqM β_val v := by
  have hβ_pos : 0 < β_val := lt_of_lt_of_le hlow_pos hlow
  have h1 : ‖v.1‖ ^ 2 ≤ max β_high β_low⁻¹ * (β_val * ‖v.1‖ ^ 2) := by
    calc
      ‖v.1‖ ^ 2 = β_val⁻¹ * (β_val * ‖v.1‖ ^ 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ hβ_pos.ne', one_mul]
      _ ≤ max β_high β_low⁻¹ * (β_val * ‖v.1‖ ^ 2) :=
        mul_le_mul_of_nonneg_right ((inv_anti₀ hlow_pos hlow).trans (le_max_right _ _))
          (by positivity)
  have h2 : ‖v.2‖ ^ 2 ≤ max β_high β_low⁻¹ * (β_val⁻¹ * ‖v.2‖ ^ 2) := by
    calc
      ‖v.2‖ ^ 2 = β_val * (β_val⁻¹ * ‖v.2‖ ^ 2) := by
        rw [← mul_assoc, mul_inv_cancel₀ hβ_pos.ne', one_mul]
      _ ≤ max β_high β_low⁻¹ * (β_val⁻¹ * ‖v.2‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (hhigh.trans (le_max_left _ _)) (by positivity)
  rw [weightedNormSqM_def, mul_add]
  exact add_le_add h1 h2

/-- Reverse comparison `weightedNormSqM β_val v ≤ max β_high β_low⁻¹ * (‖v.1‖^2 + ‖v.2‖^2)` when
$0 < \beta_{\mathrm{low}} \le \beta_{\mathrm{val}} \le \beta_{\mathrm{high}}$. -/
theorem weightedNormSqM_le_mul_norm_sq_add {β_low β_val β_high : ℝ}
    (hlow_pos : 0 < β_low) (hlow : β_low ≤ β_val) (hhigh : β_val ≤ β_high) (v : H × H) :
    weightedNormSqM β_val v ≤ max β_high β_low⁻¹ * (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) := by
  rw [weightedNormSqM_def, mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (hhigh.trans (le_max_left _ _)) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right ((inv_anti₀ hlow_pos hlow).trans (le_max_right _ _)) (sq_nonneg _))

/-- One-step squared $M_k$-norm growth bound $\|v\|_{M_{k+1}}^2 \le (1 + \eta_k) \|v\|_{M_k}^2$
under `IsPenaltySchedule β η`. -/
theorem weightedNormSqM_succ_le {β η : ℕ → ℝ} (h : IsPenaltySchedule β η) (k : ℕ) (v : H × H) :
    weightedNormSqM (β (k + 1)) v ≤ (1 + η k) * weightedNormSqM (β k) v := by
  have hβk : 0 < β k := beta_pos_of_isPenaltySchedule h k
  have hη1 : 0 < 1 + η k := by linarith [h.2.1 k]
  have hinv : (β (k + 1))⁻¹ ≤ (1 + η k) * (β k)⁻¹ := by
    have hinv1 := inv_anti₀ (mul_pos (one_div_pos.mpr hη1) hβk) (h.2.2.2 k).1
    rwa [mul_inv, one_div, inv_inv] at hinv1
  rw [weightedNormSqM_def, weightedNormSqM_def]
  have h1 := mul_le_mul_of_nonneg_right (h.2.2.2 k).2 (sq_nonneg ‖v.1‖)
  have h2 := mul_le_mul_of_nonneg_right hinv (sq_nonneg ‖v.2‖)
  linarith

/-- Telescoping squared $M_k$-norm increment bound
$\|v\|_{M_{k+1}}^2 - \|v\|_{M_k}^2 \le \eta_k \|v\|_{M_k}^2$ under `IsPenaltySchedule β η`. -/
theorem weightedNormSqM_succ_sub_le {β η : ℕ → ℝ} (h : IsPenaltySchedule β η) (k : ℕ) (v : H × H) :
    weightedNormSqM (β (k + 1)) v - weightedNormSqM (β k) v ≤ η k * weightedNormSqM (β k) v := by
  linarith [weightedNormSqM_succ_le h k v]

/-- One-step $M_k$-norm growth bound $\|v\|_{M_{k+1}} \le (1 + \eta_k) \|v\|_{M_k}$ under
`IsPenaltySchedule β η`. -/
theorem weightedNormM_succ_le {β η : ℕ → ℝ} (h : IsPenaltySchedule β η) (k : ℕ) (v : H × H) :
    weightedNormM (β (k + 1)) v ≤ (1 + η k) * weightedNormM (β k) v := by
  have hβk : 0 < β k := beta_pos_of_isPenaltySchedule h k
  have hβk1 : 0 < β (k + 1) := beta_pos_of_isPenaltySchedule h (k + 1)
  have hη : 0 ≤ η k := h.2.1 k
  have h_rhs : 0 ≤ (1 + η k) * weightedNormM (β k) v :=
    mul_nonneg (by linarith) (weightedNormM_nonneg (β k) v)
  rw [← sq_le_sq₀ (weightedNormM_nonneg (β (k + 1)) v) h_rhs,
    weightedNormM_sq hβk1 v, mul_pow, weightedNormM_sq hβk v]
  exact (weightedNormSqM_succ_le h k v).trans
    (mul_le_mul_of_nonneg_right (by nlinarith) (weightedNormSqM_nonneg hβk v))

end WeightedNormM

section WeightedPolarization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Polarization identity for `weightedNormSqM` on a real inner product space $H \times H$:
$\beta \langle b_1 - a_1, a_1 - c_1 \rangle + \beta^{-1} \langle b_2 - a_2, a_2 - c_2 \rangle =
\frac{1}{2} (\|b - c\|_M^2 - \|a - c\|_M^2 - \|b - a\|_M^2)$. -/
theorem weightedNormSqM_polarization (β_val : ℝ) (a b c : H × H) :
    β_val * ⟪b.1 - a.1, a.1 - c.1⟫_ℝ + β_val⁻¹ * ⟪b.2 - a.2, a.2 - c.2⟫_ℝ =
      (1 / 2) * (weightedNormSqM β_val (b - c) - weightedNormSqM β_val (a - c) -
        weightedNormSqM β_val (b - a)) := by
  have h1 : ‖b.1 - c.1‖ ^ 2 = ‖b.1 - a.1‖ ^ 2 + 2 * ⟪b.1 - a.1, a.1 - c.1⟫_ℝ + ‖a.1 - c.1‖ ^ 2 := by
    rw [show b.1 - c.1 = (b.1 - a.1) + (a.1 - c.1) by abel, norm_add_sq_real]
  have h2 : ‖b.2 - c.2‖ ^ 2 = ‖b.2 - a.2‖ ^ 2 + 2 * ⟪b.2 - a.2, a.2 - c.2⟫_ℝ + ‖a.2 - c.2‖ ^ 2 := by
    rw [show b.2 - c.2 = (b.2 - a.2) + (a.2 - c.2) by abel, norm_add_sq_real]
  simp only [weightedNormSqM_def, Prod.fst_sub, Prod.snd_sub]
  linear_combination -(1 / 2) * β_val * h1 - (1 / 2) * β_val⁻¹ * h2

end WeightedPolarization

end Papers.arxiv_2603_00769
