module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilun Chen, Jiaqi Lu, "Bandit Allocational
   Instability", arXiv:2602.07472 (v1), https://arxiv.org/abs/2602.07472v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07472.Preliminary

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Bandit Allocational Instability: Fluid Balance System and Exploration Regimes

This module formalizes the deterministic fluid balance approximation system for arm pull counts,
its monotonicity and uniform asymptotic growth properties over the sub-Gaussian bandit instance
class, the admissible exploration function class and power-logarithmic exploration schedules, and
sharp counterexamples documenting statement discrepancies in the informal conditions from:

* Yilun Chen, Jiaqi Lu, *"Bandit Allocational Instability"*, arXiv:2602.07472v1.

All declarations are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_07472.fluidPhi`, `Papers.arxiv_2602_07472.fluidScale`,
  `Papers.arxiv_2602_07472.fluidPulls`, `Papers.arxiv_2602_07472.secondBestFluidPulls`,
  `Papers.arxiv_2602_07472.sum_fluidPulls`, `Papers.arxiv_2602_07472.fluid_balance_eq`:
  fluid balance system `(n_i^t)_{i ∈ [K]}` solving `\mu_i + f(t) / \sqrt{n_i^t} = \text{const}`
  and `\sum_{i = 1}^K n_i^t = t`.
* `Papers.arxiv_2602_07472.sqrt_fluidPulls_div_f_mono`,
  `Papers.arxiv_2602_07472.fluidPulls_div_f_mono`, `Papers.arxiv_2602_07472.fluidPulls_mono`,
  `Papers.arxiv_2602_07472.tendsto_sInf_fluidPulls_atTop`,
  `Papers.arxiv_2602_07472.tendsto_sInf_secondBestFluidPulls_div_f_atTop`,
  `Papers.arxiv_2602_07472.sSup_fluidPulls_mul_armGap_le`: fluid monotonicity and uniform
  asymptotic bounds over `SubgaussianClass M σ K`.
* `Papers.arxiv_2602_07472.IsAdmissibleExploration`,
  `Papers.arxiv_2602_07472.powLogExploration`,
  `Papers.arxiv_2602_07472.isAdmissibleExploration_powLogExploration`,
  `Papers.arxiv_2602_07472.HasSubgaussianFluidGrowth`,
  `Papers.arxiv_2602_07472.IsAdmissibleExploration.hasSubgaussianFluidGrowth`,
  `Papers.arxiv_2602_07472.hasSubgaussianFluidGrowth_powLogExploration_half`,
  `Papers.arxiv_2602_07472.hasSubgaussianFluidGrowth_powLogExploration`: admissible exploration
  functions and structural fluid growth covering both `\gamma ∈ [0, 1 / 2)` and the boundary
  schedule `f(t) = \sqrt{t} \log t` (`\gamma = 1 / 2`).
* `Papers.arxiv_2602_07472.no_pos_exploration_global_from_two`,
  `Papers.arxiv_2602_07472.sqrt_div_powLogExploration_half_strictAnti`,
  `Papers.arxiv_2602_07472.lemma_n_i_asymptotics_bounded_counterexample`: counterexamples
  establishing the necessity of eventual monotonicity, structural fluid growth at `\gamma = 1 / 2`,
  and `f(T) \to \infty` in the fluid asymptotics.

## Source correspondence

* `Arxiv_main.tex`, Section 4,
  Section 5, and Appendix C:
  Equation, and
  `\label{lem:n_i_asymptotics}`.

## Formalization notes

* In `\label{thm:ucb-f}` and `\label{lem:N_i_tail_bound}`, requiring both `f(t) / \log t` and
  `\sqrt{t} / f(t)` to be non-decreasing globally for all `t \ge 2` admits no positive function
  (`no_pos_exploration_global_from_two`); eventual monotonicity (`IsAdmissibleExploration`) repairs
  this while including `f(t) = t^\gamma \log t` for `\gamma \in [0, 1 / 2)`.
* At `\rho = 2` in `\label{cor:platform-value-lower-bound}`, `f(t) = \sqrt{t} \log t` has
  `\sqrt{t} / f(t) = 1 / \log t` strictly decreasing (`sqrt_div_powLogExploration_half_strictAnti`),
  but still satisfies `HasSubgaussianFluidGrowth`
  (`hasSubgaussianFluidGrowth_powLogExploration_half`).
* In `\label{lem:n_i_asymptotics}`, assuming only `f(t)` and `\sqrt{t} / f(t)` increasing without
  `f(T) \to \infty` allows `n_2^T` and `n_2^T / f(T)` to remain bounded on
  `SubgaussianClass M σ 2` (`lemma_n_i_asymptotics_bounded_counterexample`).
-/

public section

namespace Papers.arxiv_2602_07472

open Set Filter
open scoped Topology

/-! ### 1. Fluid Balance Potential, Scale, and Pull Counts -/

/-- Auxiliary potential function `\Phi_ν(u) = \sum_{i=1}^K (u / (1 + u Δ_i))^2` governing the fluid
balance system `\sum_{i=1}^K n_i^t = t`. -/
noncomputable def fluidPhi {K : ℕ} (ν : BanditInstance K) (u : ℝ) : ℝ :=
  ∑ i : Fin K, (u / (1 + u * armGap ν i)) ^ 2

theorem fluidPhi_def {K : ℕ} (ν : BanditInstance K) (u : ℝ) :
    fluidPhi ν u = ∑ i : Fin K, (u / (1 + u * armGap ν i)) ^ 2 := by rfl

@[simp]
private lemma fluidPhi_zero {K : ℕ} (ν : BanditInstance K) : fluidPhi ν 0 = 0 := by simp [fluidPhi]

private lemma one_add_mul_armGap_pos {K : ℕ} (ν : BanditInstance K) (i : Fin K) {u : ℝ}
    (hu : 0 ≤ u) : 0 < 1 + u * armGap ν i := by have hΔ := armGap_nonneg ν i; positivity

private lemma one_le_one_add_mul_armGap {K : ℕ} (ν : BanditInstance K) (i : Fin K) {u : ℝ}
    (hu : 0 ≤ u) : 1 ≤ 1 + u * armGap ν i := by
  have hΔ := armGap_nonneg ν i; linarith [mul_nonneg hu hΔ]

private lemma div_one_add_mul_armGap_mono {K : ℕ} (ν : BanditInstance K) (i : Fin K) {u₁ u₂ : ℝ}
    (hu₁ : 0 ≤ u₁) (hle : u₁ ≤ u₂) :
    u₁ / (1 + u₁ * armGap ν i) ≤ u₂ / (1 + u₂ * armGap ν i) := by
  rw [div_le_div_iff₀ (one_add_mul_armGap_pos ν i hu₁)
    (one_add_mul_armGap_pos ν i (hu₁.trans hle))]; nlinarith

private lemma div_one_add_mul_armGap_strictMono {K : ℕ} (ν : BanditInstance K) (i : Fin K)
    {u₁ u₂ : ℝ} (hu₁ : 0 ≤ u₁) (hlt : u₁ < u₂) :
    u₁ / (1 + u₁ * armGap ν i) < u₂ / (1 + u₂ * armGap ν i) := by
  rw [div_lt_div_iff₀ (one_add_mul_armGap_pos ν i hu₁)
    (one_add_mul_armGap_pos ν i (hu₁.trans hlt.le))]; nlinarith

private lemma sq_le_fluidPhi {K : ℕ} [Nonempty (Fin K)] (ν : BanditInstance K) (u : ℝ) :
    u ^ 2 ≤ fluidPhi ν u := by
  obtain ⟨i₀, hi₀⟩ := exists_armGap_eq_zero ν
  have hterm : (u / (1 + u * armGap ν i₀)) ^ 2 = u ^ 2 := by simp [hi₀]
  rw [← hterm, fluidPhi]
  exact Finset.single_le_sum (f := fun i : Fin K ↦ (u / (1 + u * armGap ν i)) ^ 2)
    (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i₀)

private lemma fluidPhi_le_card_mul_sq {K : ℕ} (ν : BanditInstance K) {u : ℝ} (hu : 0 ≤ u) :
    fluidPhi ν u ≤ (K : ℝ) * u ^ 2 := by
  unfold fluidPhi
  calc ∑ i : Fin K, (u / (1 + u * armGap ν i)) ^ 2 ≤ ∑ _i : Fin K, u ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h0 := div_nonneg hu (one_add_mul_armGap_pos ν i hu).le
        have hle := div_le_self hu (one_le_one_add_mul_armGap ν i hu); nlinarith
    _ = (K : ℝ) * u ^ 2 := by simp

private lemma strictMonoOn_fluidPhi {K : ℕ} [Nonempty (Fin K)] (ν : BanditInstance K) :
    StrictMonoOn (fluidPhi ν) (Set.Ici 0) := by
  intro u₁ hu₁ u₂ _ hlt; unfold fluidPhi
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
  have hpos₁ := div_nonneg hu₁ (one_add_mul_armGap_pos ν i hu₁).le
  have hstep := div_one_add_mul_armGap_strictMono ν i hu₁ hlt; nlinarith

private lemma continuousOn_fluidPhi {K : ℕ} (ν : BanditInstance K) :
    ContinuousOn (fluidPhi ν) (Set.Ici 0) := by
  unfold fluidPhi
  have hterm : ∀ i : Fin K,
      ContinuousOn (fun u : ℝ ↦ (u / (1 + u * armGap ν i)) ^ 2) (Set.Ici 0) := fun i ↦
    (ContinuousOn.div continuousOn_id
      (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
      fun u hu ↦ (one_add_mul_armGap_pos ν i hu).ne').pow 2
  induction (Finset.univ : Finset (Fin K)) using Finset.cons_induction with
  | empty => simpa using continuousOn_const
  | cons a s _ ih => simp_rw [Finset.sum_cons]; exact (hterm a).add ih

/-- Existence of a nonnegative solution `u ≥ 0` to `\Phi_ν(u) = y` whenever `0 < K` and `0 ≤ y`. -/
theorem exists_fluidPhi_eq {K : ℕ} (ν : BanditInstance K) (hK : 0 < K) {y : ℝ} (hy : 0 ≤ y) :
    ∃ u ≥ 0, fluidPhi ν u = y := by
  have _ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hcont := (continuousOn_fluidPhi ν).mono (Set.Icc_subset_Ici_self : Set.Icc 0 (√y) ⊆ _)
  have h1 : y ≤ fluidPhi ν (√y) := by
    have hsq := sq_le_fluidPhi ν (√y); rwa [Real.sq_sqrt hy] at hsq
  rcases intermediate_value_Icc (Real.sqrt_nonneg y) hcont ⟨by simpa using hy, h1⟩ with ⟨u, hu, hfu⟩
  exact ⟨u, hu.1, hfu⟩

/-- The fluid scale parameter `u = \sqrt{n_*^t} / f(t) ≥ 0` uniquely solving
`\Phi_ν(u) = \sum_{i=1}^K (u / (1 + u Δ_i))^2 = t / f(t)^2` when `0 < K`. -/
noncomputable def fluidScale {K : ℕ} (ν : BanditInstance K) (f : ℕ → ℝ) (t : ℕ) : ℝ :=
  if hK : 0 < K then
    Classical.choose (exists_fluidPhi_eq ν hK (div_nonneg (Nat.cast_nonneg t) (sq_nonneg (f t))))
  else 0

/-- The fluid scale parameter `fluidScale ν f t` is always nonnegative. -/
theorem fluidScale_nonneg {K : ℕ} (ν : BanditInstance K) (f : ℕ → ℝ) (t : ℕ) :
    0 ≤ fluidScale ν f t := by
  unfold fluidScale; split_ifs with hK
  · exact (Classical.choose_spec
      (exists_fluidPhi_eq ν hK (div_nonneg (Nat.cast_nonneg t) (sq_nonneg (f t))))).1
  · exact le_rfl

/-- Defining equation `\Phi_ν(\mathrm{fluidScale}\ ν\ f\ t) = t / f(t)^2` when `0 < K`. -/
theorem fluidPhi_fluidScale {K : ℕ} (ν : BanditInstance K) (f : ℕ → ℝ) (t : ℕ) (hK : 0 < K) :
    fluidPhi ν (fluidScale ν f t) = (t : ℝ) / (f t) ^ 2 := by
  unfold fluidScale; split_ifs
  exact (Classical.choose_spec
    (exists_fluidPhi_eq ν hK (div_nonneg (Nat.cast_nonneg t) (sq_nonneg (f t))))).2

/-- Strict positivity of `fluidScale ν f t` when `0 < K`, `0 < t`, and `0 < f t`. -/
theorem fluidScale_pos {K : ℕ} (ν : BanditInstance K) (f : ℕ → ℝ) {t : ℕ} (hK : 0 < K)
    (ht : 0 < t) (hft : 0 < f t) : 0 < fluidScale ν f t := by
  refine lt_of_le_of_ne (fluidScale_nonneg ν f t) fun h0 ↦ ?_
  have hphi := fluidPhi_fluidScale ν f t hK; rw [← h0, fluidPhi_zero] at hphi
  linarith [div_pos (Nat.cast_pos.mpr ht) (sq_pos_of_pos hft)]

/-- Monotonicity comparison for `fluidScale ν f t` from `\Phi_ν(u) ≤ t / f(t)^2`. -/
theorem le_fluidScale_of_fluidPhi_le {K : ℕ} (ν : BanditInstance K) (f : ℕ → ℝ) (t : ℕ)
    (hK : 0 < K) {u : ℝ} (hu : 0 ≤ u) (hle : fluidPhi ν u ≤ (t : ℝ) / (f t) ^ 2) :
    u ≤ fluidScale ν f t := by
  have _ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  rw [← fluidPhi_fluidScale ν f t hK] at hle
  by_contra! hlt
  exact not_lt_of_ge hle (strictMonoOn_fluidPhi ν (fluidScale_nonneg ν f t) hu hlt)

/-- Monotonicity of `fluidScale ν f t` in `t / f(t)^2`. -/
theorem fluidScale_mono {K : ℕ} (ν : BanditInstance K) (f : ℕ → ℝ) {t₁ t₂ : ℕ}
    (hle : (t₁ : ℝ) / (f t₁) ^ 2 ≤ (t₂ : ℝ) / (f t₂) ^ 2) :
    fluidScale ν f t₁ ≤ fluidScale ν f t₂ := by
  by_cases hK : 0 < K
  · exact le_fluidScale_of_fluidPhi_le ν f t₂ hK (fluidScale_nonneg ν f t₁)
      ((fluidPhi_fluidScale ν f t₁ hK).le.trans hle)
  · unfold fluidScale; split_ifs; exact le_rfl

/-- Upper bound `fluidScale ν f t ≤ √t / f(t)` when `0 < K` and `0 < f t`. -/
theorem fluidScale_le_sqrt_div {K : ℕ} (ν : BanditInstance K) (f : ℕ → ℝ) (t : ℕ)
    (hK : 0 < K) (hft : 0 < f t) : fluidScale ν f t ≤ √(t : ℝ) / f t := by
  have _ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hsq : (fluidScale ν f t) ^ 2 ≤ (√(t : ℝ) / f t) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg t), ← fluidPhi_fluidScale ν f t hK]
    exact sq_le_fluidPhi ν (fluidScale ν f t)
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (fluidScale_nonneg ν f t),
    Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg _) hft.le)] at hsqrt

/-- Lower bound `√(t / K) / f(t) ≤ fluidScale ν f t` when `0 < K` and `0 < f t`. -/
theorem sqrt_div_le_fluidScale {K : ℕ} (ν : BanditInstance K) (f : ℕ → ℝ) (t : ℕ)
    (hK : 0 < K) (hft : 0 < f t) : √((t : ℝ) / (K : ℝ)) / f t ≤ fluidScale ν f t := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hub := fluidPhi_le_card_mul_sq ν (fluidScale_nonneg ν f t)
  rw [fluidPhi_fluidScale ν f t hK] at hub
  have hmul := (div_le_iff₀ (sq_pos_of_pos hft)).mp hub
  have hsq : (√((t : ℝ) / (K : ℝ)) / f t) ^ 2 ≤ (fluidScale ν f t) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg t) hKpos.le), div_div,
      div_le_iff₀ (mul_pos hKpos (sq_pos_of_pos hft))]; linarith
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg _) hft.le),
    Real.sqrt_sq (fluidScale_nonneg ν f t)] at hsqrt

/-- The fluid pull count `n_i^t` of arm `i : Fin K` at time `t` under exploration function `f`,
defined as `(f(t) u / (1 + u Δ_i))^2` where `u = fluidScale ν f t`. -/
noncomputable def fluidPulls {K : ℕ} (ν : BanditInstance K) (f : ℕ → ℝ) (t : ℕ) (i : Fin K) : ℝ :=
  (f t * fluidScale ν f t / (1 + fluidScale ν f t * armGap ν i)) ^ 2

theorem fluidPulls_def {K : ℕ} (ν : BanditInstance K) (f : ℕ → ℝ) (t : ℕ) (i : Fin K) :
    fluidPulls ν f t i = (f t * fluidScale ν f t / (1 + fluidScale ν f t * armGap ν i)) ^ 2 := by
  rfl

theorem fluidPulls_nonneg {K : ℕ} (ν : BanditInstance K) (f : ℕ → ℝ) (t : ℕ) (i : Fin K) :
    0 ≤ fluidPulls ν f t i := by exact sq_nonneg _

theorem fluidPulls_pos {K : ℕ} (ν : BanditInstance K) (f : ℕ → ℝ) {t : ℕ} (ht : 0 < t)
    (hft : 0 < f t) (i : Fin K) : 0 < fluidPulls ν f t i := by
  have hu := fluidScale_pos ν f (Fin.pos i) ht hft
  exact sq_pos_of_pos (div_pos (mul_pos hft hu) (one_add_mul_armGap_pos ν i hu.le))

theorem sqrt_fluidPulls {K : ℕ} (ν : BanditInstance K) (f : ℕ → ℝ) (t : ℕ) (i : Fin K)
    (hft : 0 ≤ f t) :
    √(fluidPulls ν f t i) = f t * fluidScale ν f t / (1 + fluidScale ν f t * armGap ν i) := by
  have hu := fluidScale_nonneg ν f t
  exact Real.sqrt_sq (div_nonneg (mul_nonneg hft hu) (one_add_mul_armGap_pos ν i hu).le)

theorem sqrt_fluidPulls_div_f {K : ℕ} (ν : BanditInstance K) (f : ℕ → ℝ) (t : ℕ) (i : Fin K)
    (hft : 0 < f t) :
    √(fluidPulls ν f t i) / f t = fluidScale ν f t / (1 + fluidScale ν f t * armGap ν i) := by
  rw [sqrt_fluidPulls ν f t i hft.le, mul_div_assoc, mul_div_cancel_left₀ _ hft.ne']

/-- The fluid pull counts `n_i^t` sum to `t` across all `K` arms (`\sum_{i=1}^K n_i^t = t`). -/
theorem sum_fluidPulls {K : ℕ} (ν : BanditInstance K) (f : ℕ → ℝ) (t : ℕ) (hK : 0 < K)
    (hft : 0 < f t) : ∑ i : Fin K, fluidPulls ν f t i = (t : ℝ) := by
  have hrew : ∀ i : Fin K, fluidPulls ν f t i =
      (f t) ^ 2 * (fluidScale ν f t / (1 + fluidScale ν f t * armGap ν i)) ^ 2 := fun i ↦ by
    unfold fluidPulls; ring
  simp_rw [hrew, ← Finset.mul_sum]
  change (f t) ^ 2 * fluidPhi ν (fluidScale ν f t) = (t : ℝ)
  rw [fluidPhi_fluidScale ν f t hK, mul_div_cancel₀ _ (sq_pos_of_pos hft).ne']

theorem fluidPulls_le {K : ℕ} (ν : BanditInstance K) (f : ℕ → ℝ) (t : ℕ) (i : Fin K)
    (hft : 0 < f t) : fluidPulls ν f t i ≤ (t : ℝ) := by
  rw [← sum_fluidPulls ν f t (Fin.pos i) hft]
  exact Finset.single_le_sum (f := fluidPulls ν f t) (fun j _ ↦ fluidPulls_nonneg ν f t j)
    (Finset.mem_univ i)

theorem f_div_sqrt_fluidPulls {K : ℕ} (ν : BanditInstance K) (f : ℕ → ℝ) {t : ℕ} (ht : 0 < t)
    (hft : 0 < f t) (i : Fin K) :
    f t / √(fluidPulls ν f t i) = 1 / fluidScale ν f t + armGap ν i := by
  have hu := fluidScale_pos ν f (Fin.pos i) ht hft
  have hden := one_add_mul_armGap_pos ν i hu.le
  rw [sqrt_fluidPulls ν f t i hft.le]; field_simp [hft.ne', hu.ne', hden.ne']

/-- The fluid pull counts `n_i^t` satisfy the fluid balance equations
`\mu_i + f(t) / \sqrt{n_i^t} = \mu_j + f(t) / \sqrt{n_j^t}` for all arms `i, j ∈ [K]`. -/
theorem fluid_balance_eq {K : ℕ} (ν : BanditInstance K) (f : ℕ → ℝ) {t : ℕ} (ht : 0 < t)
    (hft : 0 < f t) (i j : Fin K) :
    armMean ν i + f t / √(fluidPulls ν f t i) = armMean ν j + f t / √(fluidPulls ν f t j) := by
  rw [f_div_sqrt_fluidPulls ν f ht hft i, f_div_sqrt_fluidPulls ν f ht hft j,
    armGap_def, armGap_def]; ring

theorem fluidPulls_le_of_armGap_le {K : ℕ} (ν : BanditInstance K) (f : ℕ → ℝ) (t : ℕ)
    {i j : Fin K} (hgap : armGap ν i ≤ armGap ν j) :
    fluidPulls ν f t j ≤ fluidPulls ν f t i := by
  unfold fluidPulls; have hu := fluidScale_nonneg ν f t
  have h1 := one_add_mul_armGap_pos ν i hu; have h2 := one_add_mul_armGap_pos ν j hu
  have hle : fluidScale ν f t / (1 + fluidScale ν f t * armGap ν j) ≤
      fluidScale ν f t / (1 + fluidScale ν f t * armGap ν i) :=
    div_le_div_of_nonneg_left hu h1 (by nlinarith)
  have h0 : 0 ≤ fluidScale ν f t / (1 + fluidScale ν f t * armGap ν j) := div_nonneg hu h2.le
  have hsq : (fluidScale ν f t / (1 + fluidScale ν f t * armGap ν j)) ^ 2 ≤
      (fluidScale ν f t / (1 + fluidScale ν f t * armGap ν i)) ^ 2 := by nlinarith
  calc (f t * fluidScale ν f t / (1 + fluidScale ν f t * armGap ν j)) ^ 2
      = (f t) ^ 2 * (fluidScale ν f t / (1 + fluidScale ν f t * armGap ν j)) ^ 2 := by ring
    _ ≤ (f t) ^ 2 * (fluidScale ν f t / (1 + fluidScale ν f t * armGap ν i)) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (sq_nonneg (f t))
    _ = (f t * fluidScale ν f t / (1 + fluidScale ν f t * armGap ν i)) ^ 2 := by ring

/-- A canonical optimal arm `i^* ∈ \mathrm{Fin}\ K` attaining `armGap ν i^* = 0`. -/
noncomputable def optArm {K : ℕ} [NeZero K] (ν : BanditInstance K) : Fin K :=
  have _ : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp (NeZero.pos K)
  Classical.choose (exists_armGap_eq_zero ν)

@[simp]
theorem armGap_optArm {K : ℕ} [NeZero K] (ν : BanditInstance K) : armGap ν (optArm ν) = 0 := by
  have _ : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp (NeZero.pos K)
  exact Classical.choose_spec (exists_armGap_eq_zero ν)

theorem erase_optArm_nonempty {K : ℕ} (ν : BanditInstance K) (hK : 2 ≤ K) :
    have _ : NeZero K := ⟨by omega⟩; (Finset.univ.erase (optArm ν)).Nonempty := by
  let _ : NeZero K := ⟨by omega⟩
  rw [Finset.erase_nonempty (Finset.mem_univ (optArm ν)), ← Finset.one_lt_card_iff_nontrivial]
  simp; omega

/-- A second-best arm `i_2 ≠ i^*` minimizing `armGap ν j` among all arms `j ≠ optArm ν`. -/
noncomputable def secondOptArm {K : ℕ} (ν : BanditInstance K) (hK : 2 ≤ K) : Fin K :=
  let _ : NeZero K := ⟨by omega⟩
  Classical.choose (Finset.exists_min_image (Finset.univ.erase (optArm ν)) (armGap ν)
    (erase_optArm_nonempty ν hK))

theorem secondOptArm_ne_optArm {K : ℕ} (ν : BanditInstance K) (hK : 2 ≤ K) :
    have _ : NeZero K := ⟨by omega⟩; secondOptArm ν hK ≠ optArm ν := by
  let _ : NeZero K := ⟨by omega⟩
  exact (Finset.mem_erase.mp (Classical.choose_spec
    (Finset.exists_min_image (Finset.univ.erase (optArm ν)) (armGap ν)
      (erase_optArm_nonempty ν hK))).1).1

theorem armGap_secondOptArm_le {K : ℕ} (ν : BanditInstance K) (hK : 2 ≤ K) {j : Fin K}
    (hj : let _ : NeZero K := ⟨by omega⟩; j ≠ optArm ν) :
    armGap ν (secondOptArm ν hK) ≤ armGap ν j := by
  let _ : NeZero K := ⟨by omega⟩
  exact (Classical.choose_spec (Finset.exists_min_image (Finset.univ.erase (optArm ν))
    (armGap ν) (erase_optArm_nonempty ν hK))).2 j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)

/-- The second-best fluid pull count `n_2^t`: the fluid pull count of `secondOptArm ν hK`. -/
noncomputable def secondBestFluidPulls {K : ℕ} (ν : BanditInstance K) (f : ℕ → ℝ) (t : ℕ) : ℝ :=
  if hK : 2 ≤ K then fluidPulls ν f t (secondOptArm ν hK) else 0

theorem secondBestFluidPulls_def {K : ℕ} (ν : BanditInstance K) (f : ℕ → ℝ) (t : ℕ) :
    secondBestFluidPulls ν f t =
      if hK : 2 ≤ K then fluidPulls ν f t (secondOptArm ν hK) else 0 := by rfl

theorem secondBestFluidPulls_eq {K : ℕ} (ν : BanditInstance K) (f : ℕ → ℝ) (t : ℕ) (hK : 2 ≤ K) :
    secondBestFluidPulls ν f t = fluidPulls ν f t (secondOptArm ν hK) := by
  unfold secondBestFluidPulls; split_ifs; rfl

theorem secondBestFluidPulls_nonneg {K : ℕ} (ν : BanditInstance K) (f : ℕ → ℝ) (t : ℕ) :
    0 ≤ secondBestFluidPulls ν f t := by
  unfold secondBestFluidPulls; split_ifs with hK
  · exact fluidPulls_nonneg ν f t (secondOptArm ν hK)
  · exact le_rfl

theorem secondBestFluidPulls_le {K : ℕ} (ν : BanditInstance K) (f : ℕ → ℝ) (t : ℕ)
    (hft : 0 < f t) : secondBestFluidPulls ν f t ≤ (t : ℝ) := by
  unfold secondBestFluidPulls; split_ifs with hK
  · exact fluidPulls_le ν f t (secondOptArm ν hK) hft
  · exact Nat.cast_nonneg t

theorem fluidPulls_le_secondBestFluidPulls {K : ℕ} (ν : BanditInstance K) (f : ℕ → ℝ) (t : ℕ)
    (hK : 2 ≤ K) {j : Fin K} (hj : let _ : NeZero K := ⟨by omega⟩; j ≠ optArm ν) :
    fluidPulls ν f t j ≤ secondBestFluidPulls ν f t := by
  rw [secondBestFluidPulls_eq ν f t hK]
  exact fluidPulls_le_of_armGap_le ν f t (armGap_secondOptArm_le ν hK hj)

theorem min_fluidPulls_le_min_secondBestFluidPulls {K : ℕ} (ν : BanditInstance K) (f : ℕ → ℝ)
    (t : ℕ) (hK : 2 ≤ K) {i j : Fin K} (hne : j ≠ i) :
    min (fluidPulls ν f t i) (fluidPulls ν f t j) ≤
      min (fluidPulls ν f t i) (secondBestFluidPulls ν f t) := by
  let _ : NeZero K := ⟨by omega⟩
  by_cases hi : i = optArm ν
  · have hj : j ≠ optArm ν := by rwa [← hi]
    exact min_le_min_left _ (fluidPulls_le_secondBestFluidPulls ν f t hK hj)
  · exact (min_le_left _ _).trans (le_min le_rfl (fluidPulls_le_secondBestFluidPulls ν f t hK hi))

/-! ### 2. Fluid Monotonicity and Uniform Sub-Gaussian Asymptotics -/

/-- **Monotonicity of `\sqrt{n_i^t} / f(t)`** when `\sqrt{t} / f(t)` increases. -/
theorem sqrt_fluidPulls_div_f_mono {K : ℕ} (ν : BanditInstance K) (f : ℕ → ℝ) {t₁ t₂ : ℕ}
    (hf₁ : 0 < f t₁) (hf₂ : 0 < f t₂) (hsqrt : √(t₁ : ℝ) / f t₁ ≤ √(t₂ : ℝ) / f t₂) (i : Fin K) :
    √(fluidPulls ν f t₁ i) / f t₁ ≤ √(fluidPulls ν f t₂ i) / f t₂ := by
  have h0 : 0 ≤ √(t₁ : ℝ) / f t₁ := div_nonneg (Real.sqrt_nonneg _) hf₁.le
  have hsq : (t₁ : ℝ) / (f t₁) ^ 2 ≤ (t₂ : ℝ) / (f t₂) ^ 2 := by
    have h := mul_le_mul hsqrt hsqrt h0 (h0.trans hsqrt)
    simpa [← sq, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)] using h
  rw [sqrt_fluidPulls_div_f ν f t₁ i hf₁, sqrt_fluidPulls_div_f ν f t₂ i hf₂]
  exact div_one_add_mul_armGap_mono ν i (fluidScale_nonneg ν f t₁) (fluidScale_mono ν f hsq)

/-- **Monotonicity of `n_i^t / f(t)`** when `f(t)` and `\sqrt{t} / f(t)` increase. -/
theorem fluidPulls_div_f_mono {K : ℕ} (ν : BanditInstance K) (f : ℕ → ℝ) {t₁ t₂ : ℕ}
    (hf₁ : 0 < f t₁) (hf : f t₁ ≤ f t₂) (hsqrt : √(t₁ : ℝ) / f t₁ ≤ √(t₂ : ℝ) / f t₂) (i : Fin K) :
    fluidPulls ν f t₁ i / f t₁ ≤ fluidPulls ν f t₂ i / f t₂ := by
  have hf₂ : 0 < f t₂ := hf₁.trans_le hf
  have hstep := sqrt_fluidPulls_div_f_mono ν f hf₁ hf₂ hsqrt i
  have h0 : 0 ≤ √(fluidPulls ν f t₁ i) / f t₁ := div_nonneg (Real.sqrt_nonneg _) hf₁.le
  have hsq : (√(fluidPulls ν f t₁ i) / f t₁) ^ 2 ≤ (√(fluidPulls ν f t₂ i) / f t₂) ^ 2 := by
    have h := mul_le_mul hstep hstep h0 (h0.trans hstep); simpa [← sq] using h
  have hrew₁ : fluidPulls ν f t₁ i / f t₁ = f t₁ * (√(fluidPulls ν f t₁ i) / f t₁) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (fluidPulls_nonneg ν f t₁ i)]; field_simp [hf₁.ne']
  have hrew₂ : fluidPulls ν f t₂ i / f t₂ = f t₂ * (√(fluidPulls ν f t₂ i) / f t₂) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (fluidPulls_nonneg ν f t₂ i)]; field_simp [hf₂.ne']
  rw [hrew₁, hrew₂]; exact mul_le_mul hf hsq (sq_nonneg _) hf₂.le

/-- **Monotonicity of `n_i^t`** when `f(t)` and `\sqrt{t} / f(t)` increase. -/
theorem fluidPulls_mono {K : ℕ} (ν : BanditInstance K) (f : ℕ → ℝ) {t₁ t₂ : ℕ}
    (hf₁ : 0 < f t₁) (hf : f t₁ ≤ f t₂) (hsqrt : √(t₁ : ℝ) / f t₁ ≤ √(t₂ : ℝ) / f t₂) (i : Fin K) :
    fluidPulls ν f t₁ i ≤ fluidPulls ν f t₂ i := by
  have hf₂ : 0 < f t₂ := hf₁.trans_le hf
  have hstep := sqrt_fluidPulls_div_f_mono ν f hf₁ hf₂ hsqrt i
  have hmul : √(fluidPulls ν f t₁ i) ≤ √(fluidPulls ν f t₂ i) := by
    calc √(fluidPulls ν f t₁ i) = f t₁ * (√(fluidPulls ν f t₁ i) / f t₁) := by
          rw [mul_div_cancel₀ _ hf₁.ne']
      _ ≤ f t₂ * (√(fluidPulls ν f t₂ i) / f t₂) :=
        mul_le_mul hf hstep (div_nonneg (Real.sqrt_nonneg _) hf₁.le) hf₂.le
      _ = √(fluidPulls ν f t₂ i) := by rw [mul_div_cancel₀ _ hf₂.ne']
  have h := mul_le_mul hmul hmul (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  simpa [Real.mul_self_sqrt (fluidPulls_nonneg ν f _ i)] using h

theorem secondBestFluidPulls_div_f_mono {K : ℕ} (ν : BanditInstance K) (f : ℕ → ℝ) {t₁ t₂ : ℕ}
    (hf₁ : 0 < f t₁) (hf : f t₁ ≤ f t₂) (hsqrt : √(t₁ : ℝ) / f t₁ ≤ √(t₂ : ℝ) / f t₂) :
    secondBestFluidPulls ν f t₁ / f t₁ ≤ secondBestFluidPulls ν f t₂ / f t₂ := by
  unfold secondBestFluidPulls; split_ifs with hK
  · exact fluidPulls_div_f_mono ν f hf₁ hf hsqrt (secondOptArm ν hK)
  · simp

/-- Fluid regret contribution bound `n_i^t Δ_i ≤ √t * f(t)` whenever `0 ≤ f t`. -/
theorem fluidPulls_mul_armGap_le {K : ℕ} (ν : BanditInstance K) (f : ℕ → ℝ) (t : ℕ) (i : Fin K)
    (hft : 0 ≤ f t) : fluidPulls ν f t i * armGap ν i ≤ √(t : ℝ) * f t := by
  rcases eq_or_lt_of_le hft with h0 | hpos
  · simp [fluidPulls, ← h0]
  · have hle_t := Real.sqrt_le_sqrt (fluidPulls_le ν f t i hpos)
    have hu := fluidScale_nonneg ν f t; have hΔ := armGap_nonneg ν i
    have hden := one_add_mul_armGap_pos ν i hu
    have hle_f : √(fluidPulls ν f t i) * armGap ν i ≤ f t := by
      rw [sqrt_fluidPulls ν f t i hpos.le, div_mul_eq_mul_div, div_le_iff₀ hden]; nlinarith
    calc fluidPulls ν f t i * armGap ν i
        = √(fluidPulls ν f t i) * (√(fluidPulls ν f t i) * armGap ν i) := by
          rw [← mul_assoc, Real.mul_self_sqrt (fluidPulls_nonneg ν f t i)]
      _ ≤ √(t : ℝ) * f t :=
        mul_le_mul hle_t hle_f (mul_nonneg (Real.sqrt_nonneg _) hΔ) (Real.sqrt_nonneg _)

/-- Uniform `O(T^{1/2} f(T))` upper bound on `\sup_{ν ∈ \mathfrak{P}_{\mathrm{sg}}} (n_i^T Δ_i)`. -/
theorem sSup_fluidPulls_mul_armGap_le {M σ : ℝ} {K : ℕ} (hK : 2 ≤ K) (hM : 0 < M) (hσ : 0 < σ)
    (f : ℕ → ℝ) (T : ℕ) (i : Fin K) (hfT : 0 ≤ f T) :
    sSup ((fun ν ↦ fluidPulls ν f T i * armGap ν i) '' SubgaussianClass M σ K) ≤
      √(T : ℝ) * f T := by
  refine csSup_le ((subgaussianClass_nonempty hK hM hσ).image _) ?_
  rintro _ ⟨ν, _, rfl⟩; exact fluidPulls_mul_armGap_le ν f T i hfT

/-- Uniform lower bound on `\sqrt{n_i^t}` for any instance `ν ∈ SubgaussianClass M σ K`. -/
theorem div_le_sqrt_fluidPulls_of_subgaussian {M σ : ℝ} {K : ℕ} {ν : BanditInstance K}
    (hν : IsSubgaussianInstance M σ ν) (f : ℕ → ℝ) {t : ℕ} (ht : 0 < t) (hft : 0 < f t)
    (i : Fin K) : f t / (√(K : ℝ) * (f t / √(t : ℝ)) + 2 * M) ≤ √(fluidPulls ν f t i) := by
  have hK : 0 < K := by have := hν.two_le_arms; omega
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK; have htpos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hM : 0 < M := hν.M_pos; have hu_ge := sqrt_div_le_fluidScale ν f t hK hft
  rw [Real.sqrt_div htpos.le] at hu_ge
  set u₀ := √(t : ℝ) / √(K : ℝ) / f t; set u := fluidScale ν f t
  have hu₀_pos : 0 < u₀ := div_pos (div_pos (Real.sqrt_pos.mpr htpos) (Real.sqrt_pos.mpr hKpos)) hft
  have hu_pos : 0 < u := hu₀_pos.trans_le hu_ge; have hgap := hν.armGap_le_two_mul i
  have hden1 : 0 < 1 + u * armGap ν i := one_add_mul_armGap_pos ν i hu_pos.le
  have hden2 : 0 < 1 + u * (2 * M) := by positivity
  have hden3 : 0 < 1 + u₀ * (2 * M) := by positivity
  have hstep1 : u / (1 + u * (2 * M)) ≤ u / (1 + u * armGap ν i) :=
    div_le_div_of_nonneg_left hu_pos.le hden1 (by nlinarith)
  have hstep2 : u₀ / (1 + u₀ * (2 * M)) ≤ u / (1 + u * (2 * M)) := by
    rw [div_le_div_iff₀ hden3 hden2]; nlinarith
  have hrew : f t * (u₀ / (1 + u₀ * (2 * M))) = f t / (√(K : ℝ) * (f t / √(t : ℝ)) + 2 * M) := by
    dsimp [u₀]; field_simp [(Real.sqrt_pos.mpr htpos).ne', (Real.sqrt_pos.mpr hKpos).ne', hft.ne']
  rw [sqrt_fluidPulls ν f t i hft.le, mul_div_assoc, ← hrew]
  exact mul_le_mul_of_nonneg_left (hstep2.trans hstep1) hft.le

/-- Uniform quadratic lower bound `(f t / (√K * (f t₀ / √t₀) + 2 M)) ^ 2 ≤ n_i^t` for `t ≥ t₀`. -/
theorem sq_div_le_fluidPulls_of_subgaussian {M σ : ℝ} {K : ℕ} {ν : BanditInstance K}
    (hν : IsSubgaussianInstance M σ ν) {f : ℕ → ℝ} {t₀ t : ℕ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t)
    (hft : 0 < f t) (hft₀ : 0 < f t₀) (hsqrt : √(t₀ : ℝ) / f t₀ ≤ √(t : ℝ) / f t) (i : Fin K) :
    (f t / (√(K : ℝ) * (f t₀ / √(t₀ : ℝ)) + 2 * M)) ^ 2 ≤ fluidPulls ν f t i := by
  have ht_pos : 0 < t := ht₀.trans_le ht
  have hM : 0 < M := hν.M_pos
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by have := hν.two_le_arms; omega)
  have hratio : f t / √(t : ℝ) ≤ f t₀ / √(t₀ : ℝ) := by
    have ht₀pos : (0 : ℝ) < √(t₀ : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht₀)
    have htpos : (0 : ℝ) < √(t : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht_pos)
    rw [div_le_div_iff₀ hft₀ hft] at hsqrt; rw [div_le_div_iff₀ htpos ht₀pos]; linarith
  have hden_pos : 0 < √(K : ℝ) * (f t / √(t : ℝ)) + 2 * M := by positivity
  have hle : f t / (√(K : ℝ) * (f t₀ / √(t₀ : ℝ)) + 2 * M) ≤ √(fluidPulls ν f t i) :=
    (div_le_div_of_nonneg_left hft.le hden_pos (by gcongr)).trans
      (div_le_sqrt_fluidPulls_of_subgaussian hν f ht_pos hft i)
  have h0 : 0 ≤ f t / (√(K : ℝ) * (f t₀ / √(t₀ : ℝ)) + 2 * M) := by positivity
  have hsq := mul_le_mul hle hle h0 (h0.trans hle)
  rwa [← sq, Real.mul_self_sqrt (fluidPulls_nonneg ν f t i)] at hsq

/-- Uniform divergence `\inf_{ν ∈ \mathfrak{P}_{\mathrm{sg}}} n_i^T → ∞` as `T → ∞` when `f` and
`\sqrt{t} / f(t)` are eventually non-decreasing and `f(T) → ∞`. -/
theorem tendsto_sInf_fluidPulls_atTop {M σ : ℝ} {K : ℕ} (hK : 2 ≤ K) (hM : 0 < M) (hσ : 0 < σ)
    {f : ℕ → ℝ} {t₀ : ℕ} (ht₀ : 0 < t₀) (hft₀ : 0 < f t₀)
    (hf_mono : ∀ ⦃t₁ t₂ : ℕ⦄, t₀ ≤ t₁ → t₁ ≤ t₂ → f t₁ ≤ f t₂)
    (hf_sqrt : ∀ ⦃t₁ t₂ : ℕ⦄, t₀ ≤ t₁ → t₁ ≤ t₂ → √(t₁ : ℝ) / f t₁ ≤ √(t₂ : ℝ) / f t₂)
    (hf_top : Tendsto f atTop atTop) (i : Fin K) :
    Tendsto (fun T : ℕ ↦ sInf ((fun ν ↦ fluidPulls ν f T i) '' SubgaussianClass M σ K))
      atTop atTop := by
  have ht₀_pos : (0 : ℝ) < √(t₀ : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht₀)
  set C := √(K : ℝ) * (f t₀ / √(t₀ : ℝ)) + 2 * M; have hC : 0 < C := by positivity
  have hlow : ∀ᶠ T : ℕ in atTop, (f T / C) ^ 2 ≤
      sInf ((fun ν ↦ fluidPulls ν f T i) '' SubgaussianClass M σ K) := by
    filter_upwards [eventually_ge_atTop t₀] with T hT
    refine le_csInf ((subgaussianClass_nonempty hK hM hσ).image _) ?_; rintro _ ⟨ν, hν, rfl⟩
    exact sq_div_le_fluidPulls_of_subgaussian hν ht₀ hT (hft₀.trans_le (hf_mono le_rfl hT))
      hft₀ (hf_sqrt le_rfl hT) i
  exact tendsto_atTop_mono' atTop hlow
    ((tendsto_pow_atTop (by norm_num)).comp (hf_top.atTop_div_const hC))

/-- Uniform divergence `\inf_{ν ∈ \mathfrak{P}_{\mathrm{sg}}} (n_i^T / f(T)) → ∞` as `T → ∞` when
`f` and `\sqrt{t} / f(t)` are eventually non-decreasing and `f(T) → ∞`. -/
theorem tendsto_sInf_fluidPulls_div_f_atTop {M σ : ℝ} {K : ℕ} (hK : 2 ≤ K) (hM : 0 < M)
    (hσ : 0 < σ) {f : ℕ → ℝ} {t₀ : ℕ} (ht₀ : 0 < t₀) (hft₀ : 0 < f t₀)
    (hf_mono : ∀ ⦃t₁ t₂ : ℕ⦄, t₀ ≤ t₁ → t₁ ≤ t₂ → f t₁ ≤ f t₂)
    (hf_sqrt : ∀ ⦃t₁ t₂ : ℕ⦄, t₀ ≤ t₁ → t₁ ≤ t₂ → √(t₁ : ℝ) / f t₁ ≤ √(t₂ : ℝ) / f t₂)
    (hf_top : Tendsto f atTop atTop) (i : Fin K) :
    Tendsto (fun T : ℕ ↦ sInf ((fun ν ↦ fluidPulls ν f T i / f T) '' SubgaussianClass M σ K))
      atTop atTop := by
  have ht₀_pos : (0 : ℝ) < √(t₀ : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht₀)
  set C := √(K : ℝ) * (f t₀ / √(t₀ : ℝ)) + 2 * M; have hC : 0 < C := by positivity
  have hlow : ∀ᶠ T : ℕ in atTop, f T / C ^ 2 ≤
      sInf ((fun ν ↦ fluidPulls ν f T i / f T) '' SubgaussianClass M σ K) := by
    filter_upwards [eventually_ge_atTop t₀] with T hT
    have hfT : 0 < f T := hft₀.trans_le (hf_mono le_rfl hT)
    refine le_csInf ((subgaussianClass_nonempty hK hM hσ).image _) ?_
    rintro _ ⟨ν, hν, rfl⟩
    have hsq := sq_div_le_fluidPulls_of_subgaussian hν ht₀ hT hfT hft₀ (hf_sqrt le_rfl hT) i
    calc f T / C ^ 2 = (f T / C) ^ 2 / f T := by field_simp [hfT.ne']
      _ ≤ fluidPulls ν f T i / f T := div_le_div_of_nonneg_right hsq hfT.le
  exact tendsto_atTop_mono' atTop hlow (hf_top.atTop_div_const (sq_pos_of_pos hC))

/-- Uniform divergence `\inf_{ν ∈ \mathfrak{P}_{\mathrm{sg}}} (n_2^T / f(T)) → ∞` as `T → ∞`. -/
theorem tendsto_sInf_secondBestFluidPulls_div_f_atTop {M σ : ℝ} {K : ℕ} (hK : 2 ≤ K) (hM : 0 < M)
    (hσ : 0 < σ) {f : ℕ → ℝ} {t₀ : ℕ} (ht₀ : 0 < t₀) (hft₀ : 0 < f t₀)
    (hf_mono : ∀ ⦃t₁ t₂ : ℕ⦄, t₀ ≤ t₁ → t₁ ≤ t₂ → f t₁ ≤ f t₂)
    (hf_sqrt : ∀ ⦃t₁ t₂ : ℕ⦄, t₀ ≤ t₁ → t₁ ≤ t₂ → √(t₁ : ℝ) / f t₁ ≤ √(t₂ : ℝ) / f t₂)
    (hf_top : Tendsto f atTop atTop) :
    Tendsto
      (fun T : ℕ ↦ sInf ((fun ν ↦ secondBestFluidPulls ν f T / f T) '' SubgaussianClass M σ K))
      atTop atTop := by
  have ht₀_pos : (0 : ℝ) < √(t₀ : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht₀)
  set C := √(K : ℝ) * (f t₀ / √(t₀ : ℝ)) + 2 * M; have hC : 0 < C := by positivity
  have hlow : ∀ᶠ T : ℕ in atTop, f T / C ^ 2 ≤
      sInf ((fun ν ↦ secondBestFluidPulls ν f T / f T) '' SubgaussianClass M σ K) := by
    filter_upwards [eventually_ge_atTop t₀] with T hT
    have hfT : 0 < f T := hft₀.trans_le (hf_mono le_rfl hT)
    refine le_csInf ((subgaussianClass_nonempty hK hM hσ).image _) ?_
    rintro _ ⟨ν, hν, rfl⟩; dsimp only; rw [secondBestFluidPulls_eq ν f T hK]
    have hsq := sq_div_le_fluidPulls_of_subgaussian hν ht₀ hT hfT hft₀ (hf_sqrt le_rfl hT)
      (secondOptArm ν hK)
    calc f T / C ^ 2 = (f T / C) ^ 2 / f T := by field_simp [hfT.ne']
      _ ≤ fluidPulls ν f T (secondOptArm ν hK) / f T := div_le_div_of_nonneg_right hsq hfT.le
  exact tendsto_atTop_mono' atTop hlow (hf_top.atTop_div_const (sq_pos_of_pos hC))

/-! ### 3. Admissible Exploration Functions, Power-Log Family, and Structural Fluid Growth -/

/-- **Admissible exploration function** for `UCB-f`: an exploration schedule `f : ℕ → ℝ` for which
there exists `t₀ ≥ 2` with `0 < f t₀` such that both `f(t) / \log t` and `\sqrt{t} / f(t)` are
non-decreasing on `t ≥ t₀`. -/
def IsAdmissibleExploration (f : ℕ → ℝ) : Prop :=
  ∃ t₀ ≥ 2, 0 < f t₀ ∧
    (∀ ⦃t₁ t₂ : ℕ⦄, t₀ ≤ t₁ → t₁ ≤ t₂ →
      f t₁ / Real.log (t₁ : ℝ) ≤ f t₂ / Real.log (t₂ : ℝ)) ∧
    (∀ ⦃t₁ t₂ : ℕ⦄, t₀ ≤ t₁ → t₁ ≤ t₂ → √(t₁ : ℝ) / f t₁ ≤ √(t₂ : ℝ) / f t₂)

theorem isAdmissibleExploration_def (f : ℕ → ℝ) :
    IsAdmissibleExploration f ↔
      ∃ t₀ ≥ 2, 0 < f t₀ ∧
        (∀ ⦃t₁ t₂ : ℕ⦄, t₀ ≤ t₁ → t₁ ≤ t₂ →
          f t₁ / Real.log (t₁ : ℝ) ≤ f t₂ / Real.log (t₂ : ℝ)) ∧
        (∀ ⦃t₁ t₂ : ℕ⦄, t₀ ≤ t₁ → t₁ ≤ t₂ → √(t₁ : ℝ) / f t₁ ≤ √(t₂ : ℝ) / f t₂) := by
  rfl

private lemma mono_of_div_log_mono {f : ℕ → ℝ} {t₀ : ℕ} (ht₀ : 2 ≤ t₀) (hft₀ : 0 < f t₀)
    (hlog : ∀ ⦃t₁ t₂ : ℕ⦄, t₀ ≤ t₁ → t₁ ≤ t₂ →
      f t₁ / Real.log (t₁ : ℝ) ≤ f t₂ / Real.log (t₂ : ℝ))
    ⦃t₁ t₂ : ℕ⦄ (h1 : t₀ ≤ t₁) (h2 : t₁ ≤ t₂) : f t₁ ≤ f t₂ := by
  have hlog0 : 0 < Real.log (t₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t₀))
  have hlog1 : 0 < Real.log (t₁ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t₁))
  have hlog2 : 0 < Real.log (t₂ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t₂))
  have hlog_le : Real.log (t₁ : ℝ) ≤ Real.log (t₂ : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast h2)
  have hpos0 : 0 < f t₀ / Real.log (t₀ : ℝ) := div_pos hft₀ hlog0
  calc f t₁ = (f t₁ / Real.log (t₁ : ℝ)) * Real.log (t₁ : ℝ) :=
        (div_mul_cancel₀ _ hlog1.ne').symm
    _ ≤ (f t₂ / Real.log (t₂ : ℝ)) * Real.log (t₂ : ℝ) :=
        mul_le_mul (hlog h1 h2) hlog_le hlog1.le
          (hpos0.le.trans ((hlog le_rfl h1).trans (hlog h1 h2)))
    _ = f t₂ := div_mul_cancel₀ _ hlog2.ne'

/-- Every admissible exploration function is eventually strictly positive. -/
theorem IsAdmissibleExploration.eventually_pos {f : ℕ → ℝ} (hf : IsAdmissibleExploration f) :
    ∀ᶠ t : ℕ in atTop, 0 < f t := by
  rcases hf with ⟨t₀, ht₀, hft₀, hlog, _⟩
  filter_upwards [eventually_ge_atTop t₀] with t ht
  exact hft₀.trans_le (mono_of_div_log_mono ht₀ hft₀ hlog le_rfl ht)

/-- Every admissible exploration function diverges to `+∞` as `t → ∞`. -/
theorem IsAdmissibleExploration.tendsto_atTop {f : ℕ → ℝ} (hf : IsAdmissibleExploration f) :
    Tendsto f atTop atTop := by
  rcases hf with ⟨t₀, ht₀, hft₀, hlog, _⟩
  have hlog0 : 0 < Real.log (t₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t₀))
  set c₁ := f t₀ / Real.log (t₀ : ℝ)
  have hc₁ : 0 < c₁ := div_pos hft₀ hlog0
  have hlow : ∀ᶠ t : ℕ in atTop, c₁ * Real.log (t : ℝ) ≤ f t := by
    filter_upwards [eventually_ge_atTop t₀] with t ht
    have hlogt : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
    exact (mul_le_mul_of_nonneg_right (hlog le_rfl ht) hlogt.le).trans_eq
      (div_mul_cancel₀ _ hlogt.ne')
  exact tendsto_atTop_mono' atTop hlow
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc₁)

/-- The canonical power-logarithmic exploration family `f_\gamma(t) = t^\gamma \log t`. -/
noncomputable def powLogExploration (γ : ℝ) (t : ℕ) : ℝ := (t : ℝ) ^ γ * Real.log (t : ℝ)

theorem powLogExploration_def (γ : ℝ) :
    powLogExploration γ = fun t : ℕ ↦ (t : ℝ) ^ γ * Real.log (t : ℝ) := by rfl

@[simp, grind =]
theorem powLogExploration_apply (γ : ℝ) (t : ℕ) :
    powLogExploration γ t = (t : ℝ) ^ γ * Real.log (t : ℝ) := by rfl

/-- At `\gamma = 1 / 2`, `powLogExploration (1 / 2) t = \sqrt{t} \log t`. -/
theorem powLogExploration_half_eq_sqrt_mul_log (t : ℕ) :
    powLogExploration (1 / 2) t = √(t : ℝ) * Real.log (t : ℝ) := by
  rw [powLogExploration_apply, ← Real.sqrt_eq_rpow]

private lemma exp_div_self_mono {u₁ u₂ : ℝ} (hu₁ : 1 ≤ u₁) (hle : u₁ ≤ u₂) :
    Real.exp u₁ / u₁ ≤ Real.exp u₂ / u₂ := by
  have hu₁_pos : 0 < u₁ := zero_lt_one.trans_le hu₁
  have hu₂_pos : 0 < u₂ := hu₁_pos.trans_le hle
  rw [div_le_div_iff₀ hu₁_pos hu₂_pos]
  have hd : 0 ≤ u₂ - u₁ := sub_nonneg.mpr hle
  have hexp_d : 1 + (u₂ - u₁) ≤ Real.exp (u₂ - u₁) := by linarith [Real.add_one_le_exp (u₂ - u₁)]
  have h1 : u₂ ≤ u₁ * Real.exp (u₂ - u₁) := by
    calc u₂ = u₁ + (u₂ - u₁) := by ring
      _ ≤ u₁ + u₁ * (u₂ - u₁) := by nlinarith
      _ = u₁ * (1 + (u₂ - u₁)) := by ring
      _ ≤ u₁ * Real.exp (u₂ - u₁) := mul_le_mul_of_nonneg_left hexp_d hu₁_pos.le
  calc Real.exp u₁ * u₂
      ≤ Real.exp u₁ * (u₁ * Real.exp (u₂ - u₁)) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = (Real.exp u₁ * Real.exp (u₂ - u₁)) * u₁ := by ring
    _ = Real.exp u₂ * u₁ := by rw [← Real.exp_add, add_sub_cancel]

/-- For every `\gamma ∈ [0, 1 / 2)`, `powLogExploration γ` (`f(t) = t^\gamma \log t`) is an
admissible exploration function. -/
theorem isAdmissibleExploration_powLogExploration {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) (1 / 2)) :
    IsAdmissibleExploration (powLogExploration γ) := by
  set δ := (1 : ℝ) / 2 - γ
  have hδ : 0 < δ := by dsimp [δ]; linarith [hγ.2]
  set t₀ := max 2 ⌈Real.exp (1 / δ)⌉₊
  have ht₀_ge2 : 2 ≤ t₀ := le_max_left _ _
  have ht₀_exp : Real.exp (1 / δ) ≤ (t₀ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 ⌈Real.exp (1 / δ)⌉₊)
  refine ⟨t₀, ht₀_ge2, ?_, ?_, ?_⟩
  · rw [powLogExploration_apply]
    exact mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) γ)
      (Real.log_pos (by exact_mod_cast (by omega : 1 < t₀)))
  · intro t₁ t₂ h1 h2
    have hlog1 : 0 < Real.log (t₁ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t₁))
    have hlog2 : 0 < Real.log (t₂ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t₂))
    rw [powLogExploration_apply, powLogExploration_apply, mul_div_cancel_right₀ _ hlog1.ne',
      mul_div_cancel_right₀ _ hlog2.ne']
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h2) hγ.1
  · intro t₁ t₂ h1 h2
    have ht1_pos : (0 : ℝ) < t₁ := Nat.cast_pos.mpr (by omega)
    have ht2_pos : (0 : ℝ) < t₂ := Nat.cast_pos.mpr (by omega)
    have hlog1 : 0 < Real.log (t₁ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t₁))
    have hlog2 : 0 < Real.log (t₂ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t₂))
    have hrew : ∀ {t : ℕ} (ht_pos : (0 : ℝ) < t) (hlog : 0 < Real.log (t : ℝ)),
        √(t : ℝ) / powLogExploration γ t =
          δ * (Real.exp (δ * Real.log (t : ℝ)) / (δ * Real.log (t : ℝ))) := by
      intro t ht_pos hlog
      rw [powLogExploration_apply, Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht_pos,
        Real.rpow_def_of_pos ht_pos]
      have hexp : Real.exp (Real.log (t : ℝ) * (1 / 2)) / Real.exp (Real.log (t : ℝ) * γ) =
          Real.exp (δ * Real.log (t : ℝ)) := by
        rw [← Real.exp_sub]; congr 1; dsimp [δ]; ring
      calc Real.exp (Real.log (t : ℝ) * (1 / 2)) /
            (Real.exp (Real.log (t : ℝ) * γ) * Real.log (t : ℝ))
          = (Real.exp (Real.log (t : ℝ) * (1 / 2)) / Real.exp (Real.log (t : ℝ) * γ)) /
              Real.log (t : ℝ) := div_mul_eq_div_div _ _ _
        _ = Real.exp (δ * Real.log (t : ℝ)) / Real.log (t : ℝ) := by rw [hexp]
        _ = δ * (Real.exp (δ * Real.log (t : ℝ)) / (δ * Real.log (t : ℝ))) := by
            field_simp [hδ.ne', hlog.ne']
    rw [hrew ht1_pos hlog1, hrew ht2_pos hlog2]
    have hexp_le1 : Real.exp (1 / δ) ≤ (t₁ : ℝ) := ht₀_exp.trans (by exact_mod_cast h1)
    have h1_le_u1 : 1 ≤ δ * Real.log (t₁ : ℝ) := by
      have hlog_ge : 1 / δ ≤ Real.log (t₁ : ℝ) := by
        rw [← Real.log_exp (1 / δ)]; exact Real.log_le_log (Real.exp_pos _) hexp_le1
      have := mul_le_mul_of_nonneg_left hlog_ge hδ.le
      rwa [mul_one_div_cancel hδ.ne'] at this
    have hu_le : δ * Real.log (t₁ : ℝ) ≤ δ * Real.log (t₂ : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log ht1_pos (by exact_mod_cast h2)) hδ.le
    exact mul_le_mul_of_nonneg_left (exp_div_self_mono h1_le_u1 hu_le) hδ.le

/-- **Structural fluid growth property** over `SubgaussianClass M σ K`: eventual monotonicity and
logarithmic lower growth of `f`, eventual monotonicity of both `n_i^t` and `n_i^t / f(t)` across
all `ν ∈ SubgaussianClass M σ K`, and uniform divergence of `n_i^T`, `n_i^T / f(T)`, and
`n_2^T / f(T)` as `T → ∞`. -/
def HasSubgaussianFluidGrowth (M : ℝ) (K : ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ t₀ ≥ 2, ∃ c₁ > 0, 0 < f t₀ ∧
    (∀ ⦃t₁ t₂ : ℕ⦄, t₀ ≤ t₁ → t₁ ≤ t₂ → f t₁ ≤ f t₂) ∧
    (∀ t : ℕ, t₀ ≤ t → c₁ * Real.log (t : ℝ) ≤ f t) ∧
    (∀ {σ : ℝ}, 0 < σ → ∀ ν ∈ SubgaussianClass M σ K, ∀ i : Fin K,
      ∀ ⦃t₁ t₂ : ℕ⦄, t₀ ≤ t₁ → t₁ ≤ t₂ → fluidPulls ν f t₁ i ≤ fluidPulls ν f t₂ i) ∧
    (∀ {σ : ℝ}, 0 < σ → ∀ ν ∈ SubgaussianClass M σ K, ∀ i : Fin K,
      ∀ ⦃t₁ t₂ : ℕ⦄, t₀ ≤ t₁ → t₁ ≤ t₂ →
        fluidPulls ν f t₁ i / f t₁ ≤ fluidPulls ν f t₂ i / f t₂) ∧
    (∀ {σ : ℝ}, 0 < σ → ∀ i : Fin K,
      Tendsto (fun T : ℕ ↦ sInf ((fun ν ↦ fluidPulls ν f T i) '' SubgaussianClass M σ K))
        atTop atTop) ∧
    (∀ {σ : ℝ}, 0 < σ → ∀ i : Fin K,
      Tendsto (fun T : ℕ ↦ sInf ((fun ν ↦ fluidPulls ν f T i / f T) '' SubgaussianClass M σ K))
        atTop atTop) ∧
    (∀ {σ : ℝ}, 0 < σ →
      Tendsto
        (fun T : ℕ ↦ sInf ((fun ν ↦ secondBestFluidPulls ν f T / f T) '' SubgaussianClass M σ K))
        atTop atTop)

theorem hasSubgaussianFluidGrowth_def (M : ℝ) (K : ℕ) (f : ℕ → ℝ) :
    HasSubgaussianFluidGrowth M K f ↔
      ∃ t₀ ≥ 2, ∃ c₁ > 0, 0 < f t₀ ∧
        (∀ ⦃t₁ t₂ : ℕ⦄, t₀ ≤ t₁ → t₁ ≤ t₂ → f t₁ ≤ f t₂) ∧
        (∀ t : ℕ, t₀ ≤ t → c₁ * Real.log (t : ℝ) ≤ f t) ∧
        (∀ {σ : ℝ}, 0 < σ → ∀ ν ∈ SubgaussianClass M σ K, ∀ i : Fin K,
          ∀ ⦃t₁ t₂ : ℕ⦄, t₀ ≤ t₁ → t₁ ≤ t₂ → fluidPulls ν f t₁ i ≤ fluidPulls ν f t₂ i) ∧
        (∀ {σ : ℝ}, 0 < σ → ∀ ν ∈ SubgaussianClass M σ K, ∀ i : Fin K,
          ∀ ⦃t₁ t₂ : ℕ⦄, t₀ ≤ t₁ → t₁ ≤ t₂ →
            fluidPulls ν f t₁ i / f t₁ ≤ fluidPulls ν f t₂ i / f t₂) ∧
        (∀ {σ : ℝ}, 0 < σ → ∀ i : Fin K,
          Tendsto (fun T : ℕ ↦ sInf ((fun ν ↦ fluidPulls ν f T i) '' SubgaussianClass M σ K))
            atTop atTop) ∧
        (∀ {σ : ℝ}, 0 < σ → ∀ i : Fin K,
          Tendsto
            (fun T : ℕ ↦ sInf ((fun ν ↦ fluidPulls ν f T i / f T) '' SubgaussianClass M σ K))
            atTop atTop) ∧
        (∀ {σ : ℝ}, 0 < σ →
          Tendsto
            (fun T : ℕ ↦ sInf ((fun ν ↦ secondBestFluidPulls ν f T / f T) ''
              SubgaussianClass M σ K))
            atTop atTop) := by
  rfl

/-- Every `IsAdmissibleExploration f` satisfies `HasSubgaussianFluidGrowth M K f` for all `0 < M`
and `2 ≤ K`. -/
theorem IsAdmissibleExploration.hasSubgaussianFluidGrowth {M : ℝ} {K : ℕ} {f : ℕ → ℝ}
    (hf : IsAdmissibleExploration f) (hM : 0 < M) (hK : 2 ≤ K) :
    HasSubgaussianFluidGrowth M K f := by
  have hf_top := hf.tendsto_atTop
  rcases hf with ⟨t₀, ht₀, hft₀, hlog, hsqrt⟩
  have hlog0 : 0 < Real.log (t₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t₀))
  have hf_mono := mono_of_div_log_mono ht₀ hft₀ hlog
  refine ⟨t₀, ht₀, f t₀ / Real.log (t₀ : ℝ), div_pos hft₀ hlog0, hft₀, hf_mono, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro t ht
    have hlogt : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
    exact (mul_le_mul_of_nonneg_right (hlog le_rfl ht) hlogt.le).trans_eq
      (div_mul_cancel₀ _ hlogt.ne')
  · intro σ _ ν _ i t₁ t₂ h1 h2
    exact fluidPulls_mono ν f (hft₀.trans_le (hf_mono le_rfl h1)) (hf_mono h1 h2) (hsqrt h1 h2) i
  · intro σ _ ν _ i t₁ t₂ h1 h2
    exact fluidPulls_div_f_mono ν f (hft₀.trans_le (hf_mono le_rfl h1)) (hf_mono h1 h2)
      (hsqrt h1 h2) i
  · intro σ hσ i
    exact tendsto_sInf_fluidPulls_atTop hK hM hσ (by omega) hft₀ hf_mono hsqrt hf_top i
  · intro σ hσ i
    exact tendsto_sInf_fluidPulls_div_f_atTop hK hM hσ (by omega) hft₀ hf_mono hsqrt hf_top i
  · intro σ hσ
    exact tendsto_sInf_secondBestFluidPulls_div_f_atTop hK hM hσ (by omega) hft₀ hf_mono hsqrt
      hf_top

private lemma log_le_four_mul_sqrt_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 4 * √(√x) := by
  have hs1 : 0 < √x := Real.sqrt_pos.mpr hx
  have hs2 : 0 < √(√x) := Real.sqrt_pos.mpr hs1
  have hp4 : (√(√x)) ^ 4 = x := by
    calc (√(√x)) ^ 4 = ((√(√x)) ^ 2) ^ 2 := by ring
      _ = x := by rw [Real.sq_sqrt hs1.le, Real.sq_sqrt hx.le]
  calc Real.log x = Real.log ((√(√x)) ^ 4) := by rw [hp4]
    _ = 4 * Real.log (√(√x)) := by rw [Real.log_pow]; norm_num
    _ ≤ 4 * (√(√x) - 1) := by linarith [Real.log_le_sub_one_of_pos hs2]
    _ ≤ 4 * √(√x) := by linarith

private lemma powLog_half_step_fluidScale {M σ : ℝ} {K : ℕ} {ν : BanditInstance K}
    (hν : IsSubgaussianInstance M σ ν) {t : ℕ} (ht2 : 2 ≤ t)
    (hlog_ge : 16 * (1 + M) ≤ Real.log (t : ℝ)) :
    let f := powLogExploration (1 / 2)
    √(f t) * fluidScale ν f t ≤ √(f (t + 1)) * fluidScale ν f (t + 1) := by
  intro f
  have hK : 0 < K := by have := hν.two_le_arms; omega
  have hM : 0 < M := hν.M_pos
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have ht1_pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_t : 0 < Real.log (t : ℝ) := by linarith
  have hlog_t1 : 0 < Real.log ((t + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < t + 1))
  have hf_t_eq : f t = √(t : ℝ) * Real.log (t : ℝ) := powLogExploration_half_eq_sqrt_mul_log t
  have hf_t1_eq : f (t + 1) = √((t + 1 : ℕ) : ℝ) * Real.log ((t + 1 : ℕ) : ℝ) :=
    powLogExploration_half_eq_sqrt_mul_log (t + 1)
  have hf_t : 0 < f t := by rw [hf_t_eq]; positivity
  have hf_t1 : 0 < f (t + 1) := by rw [hf_t1_eq]; positivity
  have hf_le : f t ≤ f (t + 1) := by
    rw [hf_t_eq, hf_t1_eq]
    exact mul_le_mul (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ t))
      (Real.log_le_log ht_pos (by exact_mod_cast Nat.le_succ t)) hlog_t.le (Real.sqrt_nonneg _)
  set ε : ℝ := 1 / (16 * (t : ℝ))
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 32 := by
    dsimp [ε]
    have ht_ge2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  have hinv_tlog : 1 / ((t : ℝ) * Real.log (t : ℝ)) ≤ ε := by
    dsimp [ε]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
  have hM_tlog : M / ((t : ℝ) * Real.log (t : ℝ)) ≤ ε := by
    dsimp [ε]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hsqrt_rat : √(((t + 1 : ℕ) : ℝ) / (t : ℝ)) ≤ 1 + 8 * ε := by
    have hnn : 0 ≤ 1 + 8 * ε := by positivity
    rw [← Real.sqrt_sq hnn]
    refine Real.sqrt_le_sqrt ?_
    have h1 : ((t + 1 : ℕ) : ℝ) / (t : ℝ) = 1 + 1 / (t : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one, add_div, div_self ht_pos.ne']
    have h2 : 8 * ε = 1 / (2 * (t : ℝ)) := by dsimp [ε]; ring
    rw [h1, h2]
    have : 0 ≤ (1 / (2 * (t : ℝ))) ^ 2 := sq_nonneg _
    linarith [add_sq (1 : ℝ) (1 / (2 * (t : ℝ))),
      show 2 * (1 : ℝ) * (1 / (2 * (t : ℝ))) = 1 / (t : ℝ) by ring]
  have hlog_rat : Real.log ((t + 1 : ℕ) : ℝ) / Real.log (t : ℝ) ≤ 1 + ε := by
    have hdiff : Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ) ≤ 1 / (t : ℝ) := by
      rw [← Real.log_div ht1_pos.ne' ht_pos.ne']
      refine (Real.log_le_sub_one_of_pos (div_pos ht1_pos ht_pos)).trans_eq ?_
      rw [Nat.cast_add, Nat.cast_one, add_div, div_self ht_pos.ne', add_sub_cancel_left]
    have hdiv : Real.log ((t + 1 : ℕ) : ℝ) / Real.log (t : ℝ) ≤
        1 + 1 / ((t : ℝ) * Real.log (t : ℝ)) := by
      rw [div_le_iff₀ hlog_t]
      have : (1 + 1 / ((t : ℝ) * Real.log (t : ℝ))) * Real.log (t : ℝ) =
          Real.log (t : ℝ) + 1 / (t : ℝ) := by field_simp [ht_pos.ne', hlog_t.ne']
      linarith
    linarith
  have hf_rat : f (t + 1) / f t ≤ (1 + 8 * ε) * (1 + ε) := by
    have hrew : f (t + 1) / f t =
        √(((t + 1 : ℕ) : ℝ) / (t : ℝ)) * (Real.log ((t + 1 : ℕ) : ℝ) / Real.log (t : ℝ)) := by
      rw [hf_t_eq, hf_t1_eq, Real.sqrt_div ht1_pos.le]; ring
    rw [hrew]
    exact mul_le_mul hsqrt_rat hlog_rat (by positivity) (by positivity)
  set r : ℝ := √(f t / f (t + 1))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hf_t hf_t1)
  have hr_le1 : r ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hf_t1).mpr hf_le)
  have hr_sq : r ^ 2 = f t / f (t + 1) := Real.sq_sqrt (div_nonneg hf_t.le hf_t1.le)
  have hone_sub_r : 1 - r ≤ 1 / (2 * (t : ℝ)) := by
    have hinv_r : 1 / r ≤ 1 + 8 * ε := by
      have hinv_eq : 1 / r = √(f (t + 1) / f t) := by
        dsimp [r]; rw [Real.sqrt_div hf_t.le, one_div_div, ← Real.sqrt_div hf_t1.le]
      rw [hinv_eq, ← Real.sqrt_sq (by positivity : 0 ≤ 1 + 8 * ε)]
      exact Real.sqrt_le_sqrt (hf_rat.trans (by nlinarith))
    have hmul := mul_le_mul_of_nonneg_right hinv_r hr_pos.le
    rw [one_div_mul_cancel hr_pos.ne'] at hmul
    have h8 : 8 * ε = 1 / (2 * (t : ℝ)) := by dsimp [ε]; ring
    nlinarith
  set u := fluidScale ν f t
  have hu_nn : 0 ≤ u := fluidScale_nonneg ν f t
  have hu_le : u ≤ 1 / Real.log (t : ℝ) := by
    refine (fluidScale_le_sqrt_div ν f t hK hf_t).trans_eq ?_
    rw [hf_t_eq]; field_simp [(Real.sqrt_pos.mpr ht_pos).ne', hlog_t.ne']
  have hterm_le : ∀ j : Fin K,
      (r * u / (1 + r * u * armGap ν j)) ^ 2 ≤
        r ^ 2 * (1 + ε) ^ 2 * (u / (1 + u * armGap ν j)) ^ 2 := fun j ↦ by
    have hΔ_nn : 0 ≤ armGap ν j := armGap_nonneg ν j
    have hΔ_le : armGap ν j ≤ 2 * M := hν.armGap_le_two_mul j
    have hden_r : 1 ≤ 1 + r * u * armGap ν j := one_le_one_add_mul_armGap ν j (by positivity)
    have hden_u : 0 < 1 + u * armGap ν j := one_add_mul_armGap_pos ν j hu_nn
    have hprod_le : (1 - r) * u * armGap ν j ≤ ε := by
      have h1 : (1 - r) * u * armGap ν j ≤ (1 / (2 * (t : ℝ))) * (1 / Real.log (t : ℝ)) *
          (2 * M) := by
        have h12 : (1 - r) * u ≤ (1 / (2 * (t : ℝ))) * (1 / Real.log (t : ℝ)) :=
          mul_le_mul hone_sub_r hu_le hu_nn (by positivity)
        exact mul_le_mul h12 hΔ_le hΔ_nn (by positivity)
      refine h1.trans ?_
      have : (1 / (2 * (t : ℝ))) * (1 / Real.log (t : ℝ)) * (2 * M) =
          M / ((t : ℝ) * Real.log (t : ℝ)) := by field_simp [ht_pos.ne', hlog_t.ne']
      linarith
    have hrat_den : (1 + u * armGap ν j) / (1 + r * u * armGap ν j) ≤ 1 + ε := by
      rw [div_le_iff₀ (by linarith)]
      have : 1 + u * armGap ν j = 1 + r * u * armGap ν j + (1 - r) * u * armGap ν j := by ring
      nlinarith
    have hbase : r * u / (1 + r * u * armGap ν j) =
        r * ((1 + u * armGap ν j) / (1 + r * u * armGap ν j)) * (u / (1 + u * armGap ν j)) := by
      field_simp [hden_u.ne', (by linarith : (1 + r * u * armGap ν j) ≠ 0)]
    rw [hbase]
    have hprod : r * ((1 + u * armGap ν j) / (1 + r * u * armGap ν j)) ≤ r * (1 + ε) :=
      mul_le_mul_of_nonneg_left hrat_den hr_pos.le
    have hsq1 : (r * ((1 + u * armGap ν j) / (1 + r * u * armGap ν j))) ^ 2 ≤
        (r * (1 + ε)) ^ 2 := pow_le_pow_left₀ (by positivity) hprod 2
    calc (r * ((1 + u * armGap ν j) / (1 + r * u * armGap ν j)) *
          (u / (1 + u * armGap ν j))) ^ 2
        = (r * ((1 + u * armGap ν j) / (1 + r * u * armGap ν j))) ^ 2 *
            (u / (1 + u * armGap ν j)) ^ 2 := mul_pow _ _ 2
      _ ≤ (r * (1 + ε)) ^ 2 * (u / (1 + u * armGap ν j)) ^ 2 :=
          mul_le_mul_of_nonneg_right hsq1 (sq_nonneg _)
      _ = r ^ 2 * (1 + ε) ^ 2 * (u / (1 + u * armGap ν j)) ^ 2 := by ring
  have hpoly : (1 + 8 * ε) * (1 + ε) ^ 3 ≤ 1 + 16 * ε := by
    have hident : 1 + 16 * ε - (1 + 8 * ε) * (1 + ε) ^ 3 =
        ε * (5 - 27 * ε - 25 * ε ^ 2 - 8 * ε ^ 3) := by ring
    have h2 : ε ^ 2 ≤ ε := by nlinarith
    have h3 : ε ^ 3 ≤ ε := by nlinarith
    have h5 : 0 ≤ 5 - 27 * ε - 25 * ε ^ 2 - 8 * ε ^ 3 := by linarith
    linarith [mul_nonneg hε_pos.le h5]
  have hphi_le : fluidPhi ν (r * u) ≤ ((t + 1 : ℕ) : ℝ) / (f (t + 1)) ^ 2 := by
    have hsum : fluidPhi ν (r * u) ≤ r ^ 2 * (1 + ε) ^ 2 * fluidPhi ν u := by
      unfold fluidPhi
      refine (Finset.sum_le_sum fun j _ ↦ hterm_le j).trans_eq ?_
      rw [← Finset.mul_sum]
    rw [fluidPhi_fluidScale ν f t hK, hr_sq] at hsum
    refine hsum.trans ?_
    rw [le_div_iff₀ (sq_pos_of_pos hf_t1)]
    calc f t / f (t + 1) * (1 + ε) ^ 2 * ((t : ℝ) / (f t) ^ 2) * (f (t + 1)) ^ 2
        = (t : ℝ) * ((f (t + 1) / f t) * (1 + ε) ^ 2) := by
          field_simp [hf_t.ne', hf_t1.ne']
      _ ≤ (t : ℝ) * (((1 + 8 * ε) * (1 + ε)) * (1 + ε) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf_rat (sq_nonneg _)) ht_pos.le
      _ = (t : ℝ) * ((1 + 8 * ε) * (1 + ε) ^ 3) := by ring
      _ ≤ (t : ℝ) * (1 + 16 * ε) := mul_le_mul_of_nonneg_left hpoly ht_pos.le
      _ = ((t + 1 : ℕ) : ℝ) := by
          dsimp [ε]; rw [Nat.cast_add, Nat.cast_one]; field_simp [ht_pos.ne']
  have hscale_le : r * u ≤ fluidScale ν f (t + 1) :=
    le_fluidScale_of_fluidPhi_le ν f (t + 1) hK (by positivity) hphi_le
  have hmul := mul_le_mul_of_nonneg_left hscale_le (Real.sqrt_nonneg (f (t + 1)))
  have hleft : √(f (t + 1)) * (r * u) = √(f t) * u := by
    dsimp [r]
    rw [Real.sqrt_div hf_t.le, ← mul_assoc, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hf_t1).ne']
  rwa [hleft] at hmul

private lemma fluidPulls_div_f_mono_of_sqrt_f_mul_scale {K : ℕ} (ν : BanditInstance K)
    (f : ℕ → ℝ) {t₁ t₂ : ℕ} (hf₁ : 0 < f t₁) (hf : f t₁ ≤ f t₂)
    (hw : √(f t₁) * fluidScale ν f t₁ ≤ √(f t₂) * fluidScale ν f t₂) (i : Fin K) :
    fluidPulls ν f t₁ i / f t₁ ≤ fluidPulls ν f t₂ i / f t₂ := by
  have hf₂ : 0 < f t₂ := hf₁.trans_le hf
  have hsf₁ : 0 < √(f t₁) := Real.sqrt_pos.mpr hf₁
  have hsf₂ : 0 < √(f t₂) := Real.sqrt_pos.mpr hf₂
  have hsf_le : √(f t₁) ≤ √(f t₂) := Real.sqrt_le_sqrt hf
  set w₁ := √(f t₁) * fluidScale ν f t₁
  set w₂ := √(f t₂) * fluidScale ν f t₂
  have hw₁_nn : 0 ≤ w₁ := mul_nonneg hsf₁.le (fluidScale_nonneg ν f t₁)
  have hw₂_nn : 0 ≤ w₂ := hw₁_nn.trans hw
  have hΔ_nn : 0 ≤ armGap ν i := armGap_nonneg ν i
  have hrew : ∀ {t : ℕ} (hft : 0 < f t),
      fluidPulls ν f t i / f t =
        ((√(f t) * fluidScale ν f t) /
          (1 + ((√(f t) * fluidScale ν f t) / √(f t)) * armGap ν i)) ^ 2 := by
    intro t hft
    have hsf : 0 < √(f t) := Real.sqrt_pos.mpr hft
    have hsf_sq : (√(f t)) ^ 2 = f t := Real.sq_sqrt hft.le
    rw [mul_div_cancel_left₀ _ hsf.ne', fluidPulls_def, div_pow, div_pow, mul_pow, mul_pow, hsf_sq]
    field_simp [hft.ne', (one_add_mul_armGap_pos ν i (fluidScale_nonneg ν f t)).ne']
  rw [hrew hf₁, hrew hf₂]
  have hden1_pos : 0 < 1 + (w₁ / √(f t₁)) * armGap ν i := by positivity
  have hden2_pos : 0 < 1 + (w₁ / √(f t₂)) * armGap ν i := by positivity
  have hden3_pos : 0 < 1 + (w₂ / √(f t₂)) * armGap ν i := by positivity
  have hstep1 : w₁ / (1 + (w₁ / √(f t₁)) * armGap ν i) ≤
      w₁ / (1 + (w₁ / √(f t₂)) * armGap ν i) := by
    refine div_le_div_of_nonneg_left hw₁_nn hden2_pos (add_le_add_right ?_ _)
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hw₁_nn hsf₁ hsf_le) hΔ_nn
  have hstep2 : w₁ / (1 + (w₁ / √(f t₂)) * armGap ν i) ≤
      w₂ / (1 + (w₂ / √(f t₂)) * armGap ν i) := by
    rw [div_le_div_iff₀ hden2_pos hden3_pos]
    linarith [show w₂ * (1 + (w₁ / √(f t₂)) * armGap ν i) -
      w₁ * (1 + (w₂ / √(f t₂)) * armGap ν i) = w₂ - w₁ by ring]
  exact pow_le_pow_left₀ (by positivity) (hstep1.trans hstep2) 2

/-- **Boundary structural fluid growth at `\gamma = 1 / 2`**: `powLogExploration (1 / 2)`
(`f(t) = \sqrt{t} \log t`) satisfies `HasSubgaussianFluidGrowth M K (powLogExploration (1 / 2))`
for all `0 < M` and `2 ≤ K`. -/
theorem hasSubgaussianFluidGrowth_powLogExploration_half {M : ℝ} {K : ℕ} (hM : 0 < M)
    (hK : 2 ≤ K) : HasSubgaussianFluidGrowth M K (powLogExploration (1 / 2)) := by
  set f := powLogExploration (1 / 2)
  set t₀ := max 2 ⌈Real.exp (16 * (1 + M))⌉₊
  have ht₀_ge2 : 2 ≤ t₀ := le_max_left _ _
  have ht₀_exp : Real.exp (16 * (1 + M)) ≤ (t₀ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 ⌈Real.exp (16 * (1 + M))⌉₊)
  have hf_eq : ∀ t : ℕ, f t = √(t : ℝ) * Real.log (t : ℝ) := powLogExploration_half_eq_sqrt_mul_log
  have hft₀ : 0 < f t₀ := by
    rw [hf_eq]
    exact mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
      (Real.log_pos (by exact_mod_cast (by omega : 1 < t₀)))
  have hf_mono : ∀ ⦃t₁ t₂ : ℕ⦄, t₀ ≤ t₁ → t₁ ≤ t₂ → f t₁ ≤ f t₂ := by
    intro t₁ t₂ h1 h2
    rw [hf_eq, hf_eq]
    have hlog1 : 0 ≤ Real.log (t₁ : ℝ) :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < t₁))).le
    exact mul_le_mul (Real.sqrt_le_sqrt (by exact_mod_cast h2))
      (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast h2)) hlog1
      (Real.sqrt_nonneg _)
  have hf_log : ∀ t : ℕ, t₀ ≤ t → 1 * Real.log (t : ℝ) ≤ f t := by
    intro t ht; rw [hf_eq]
    have hlogt : 0 ≤ Real.log (t : ℝ) :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < t))).le
    have h1 : (1 : ℝ) ≤ √(t : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ t))
    exact mul_le_mul_of_nonneg_right h1 hlogt
  have hw_mono : ∀ {σ : ℝ}, 0 < σ → ∀ ν ∈ SubgaussianClass M σ K,
      ∀ ⦃t₁ t₂ : ℕ⦄, t₀ ≤ t₁ → t₁ ≤ t₂ →
        √(f t₁) * fluidScale ν f t₁ ≤ √(f t₂) * fluidScale ν f t₂ := by
    intro σ _ ν hν t₁ t₂ h1 h2
    induction t₂, h2 using Nat.le_induction with
    | base => exact le_rfl
    | succ s hs ih =>
      refine ih.trans (powLog_half_step_fluidScale hν (ht₀_ge2.trans (h1.trans hs)) ?_)
      rw [← Real.log_exp (16 * (1 + M))]
      exact Real.log_le_log (Real.exp_pos _) (ht₀_exp.trans (by exact_mod_cast (h1.trans hs)))
  have hdiv_mono : ∀ {σ : ℝ}, 0 < σ → ∀ ν ∈ SubgaussianClass M σ K, ∀ i : Fin K,
      ∀ ⦃t₁ t₂ : ℕ⦄, t₀ ≤ t₁ → t₁ ≤ t₂ →
        fluidPulls ν f t₁ i / f t₁ ≤ fluidPulls ν f t₂ i / f t₂ := by
    intro σ hσ ν hν i t₁ t₂ h1 h2
    exact fluidPulls_div_f_mono_of_sqrt_f_mul_scale ν f
      (hft₀.trans_le (hf_mono le_rfl h1)) (hf_mono h1 h2) (hw_mono hσ ν hν h1 h2) i
  have hpull_mono : ∀ {σ : ℝ}, 0 < σ → ∀ ν ∈ SubgaussianClass M σ K, ∀ i : Fin K,
      ∀ ⦃t₁ t₂ : ℕ⦄, t₀ ≤ t₁ → t₁ ≤ t₂ → fluidPulls ν f t₁ i ≤ fluidPulls ν f t₂ i := by
    intro σ hσ ν hν i t₁ t₂ h1 h2
    have hf1 : 0 < f t₁ := hft₀.trans_le (hf_mono le_rfl h1)
    have hf2 : 0 < f t₂ := hf1.trans_le (hf_mono h1 h2)
    calc fluidPulls ν f t₁ i = (fluidPulls ν f t₁ i / f t₁) * f t₁ :=
          (div_mul_cancel₀ _ hf1.ne').symm
      _ ≤ (fluidPulls ν f t₂ i / f t₂) * f t₂ :=
          mul_le_mul (hdiv_mono hσ ν hν i h1 h2) (hf_mono h1 h2) hf1.le
            (div_nonneg (fluidPulls_nonneg _ _ _ _) hf2.le)
      _ = fluidPulls ν f t₂ i := div_mul_cancel₀ _ hf2.ne'
  have hpull_lb : ∀ {σ : ℝ} {ν : BanditInstance K}, IsSubgaussianInstance M σ ν →
      ∀ {T : ℕ}, t₀ ≤ T → ∀ i : Fin K,
        (T : ℝ) / (√(K : ℝ) + 2 * M) ^ 2 ≤ fluidPulls ν f T i := by
    intro σ ν hν T hT i
    have hT_pos : 0 < T := by omega
    have hfT : 0 < f T := hft₀.trans_le (hf_mono le_rfl hT)
    have hlogT : 1 ≤ Real.log (T : ℝ) := by
      have : 16 * (1 + M) ≤ Real.log (T : ℝ) := by
        rw [← Real.log_exp (16 * (1 + M))]
        exact Real.log_le_log (Real.exp_pos _) (ht₀_exp.trans (by exact_mod_cast hT))
      linarith
    have hKpos : 0 < √(K : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hT_rpos : 0 < √(T : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT_pos)
    have hstep := div_le_sqrt_fluidPulls_of_subgaussian hν f hT_pos hfT i
    have hden : √(K : ℝ) * (f T / √(T : ℝ)) + 2 * M ≤
        (√(K : ℝ) + 2 * M) * Real.log (T : ℝ) := by
      rw [hf_eq T, mul_div_cancel_left₀ _ hT_rpos.ne']; nlinarith
    have hlb : √(T : ℝ) / (√(K : ℝ) + 2 * M) ≤ √(fluidPulls ν f T i) := by
      calc √(T : ℝ) / (√(K : ℝ) + 2 * M)
          = f T / ((√(K : ℝ) + 2 * M) * Real.log (T : ℝ)) := by
            rw [hf_eq T]; field_simp [(by positivity : (√(K : ℝ) + 2 * M) ≠ 0),
              (by linarith : Real.log (T : ℝ) ≠ 0)]
        _ ≤ f T / (√(K : ℝ) * (f T / √(T : ℝ)) + 2 * M) :=
            div_le_div_of_nonneg_left hfT.le (by positivity) hden
        _ ≤ √(fluidPulls ν f T i) := hstep
    have h0 : 0 ≤ √(T : ℝ) / (√(K : ℝ) + 2 * M) := by positivity
    have hsq := mul_le_mul hlb hlb h0 (h0.trans hlb)
    rwa [← sq, div_pow, Real.sq_sqrt (Nat.cast_nonneg T),
      Real.mul_self_sqrt (fluidPulls_nonneg ν f T i)] at hsq
  have hdiv_tend : Tendsto (fun T : ℕ ↦ √(√(T : ℝ)) / (4 * (√(K : ℝ) + 2 * M) ^ 2))
      atTop atTop :=
    ((Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop).comp
      tendsto_natCast_atTop_atTop).atTop_div_const (by positivity)
  have hdiv_lb : ∀ {σ : ℝ} {ν : BanditInstance K}, IsSubgaussianInstance M σ ν →
      ∀ {T : ℕ}, t₀ ≤ T → ∀ i : Fin K,
        √(√(T : ℝ)) / (4 * (√(K : ℝ) + 2 * M) ^ 2) ≤ fluidPulls ν f T i / f T := by
    intro σ ν hν T hT i
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
    have hs1 : 0 < √(T : ℝ) := Real.sqrt_pos.mpr hT_pos
    have hs2 : 0 < √(√(T : ℝ)) := Real.sqrt_pos.mpr hs1
    have hlog_pos : 0 < Real.log (T : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < T))
    have hfT : 0 < f T := hft₀.trans_le (hf_mono le_rfl hT)
    have hlog_ub := log_le_four_mul_sqrt_sqrt hT_pos
    set D := (√(K : ℝ) + 2 * M) ^ 2
    have hD : 0 < D := by positivity
    calc √(√(T : ℝ)) / (4 * D)
        = ((T : ℝ) / D) / (√(T : ℝ) * (4 * √(√(T : ℝ)))) := by
          have hsq2 : √(√(T : ℝ)) * √(√(T : ℝ)) = √(T : ℝ) := Real.mul_self_sqrt hs1.le
          have hsq1 : √(T : ℝ) * √(T : ℝ) = (T : ℝ) := Real.mul_self_sqrt hT_pos.le
          field_simp [hD.ne', hs1.ne', hs2.ne']
          nlinarith
      _ ≤ ((T : ℝ) / D) / (√(T : ℝ) * Real.log (T : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hlog_ub hs1.le)
      _ = ((T : ℝ) / D) / f T := by rw [hf_eq T]
      _ ≤ fluidPulls ν f T i / f T := div_le_div_of_nonneg_right (hpull_lb hν hT i) hfT.le
  refine ⟨t₀, ht₀_ge2, 1, zero_lt_one, hft₀, hf_mono, hf_log, hpull_mono, hdiv_mono, ?_, ?_, ?_⟩
  · intro σ hσ i
    have hlow : ∀ᶠ T : ℕ in atTop, (T : ℝ) / (√(K : ℝ) + 2 * M) ^ 2 ≤
        sInf ((fun ν ↦ fluidPulls ν f T i) '' SubgaussianClass M σ K) := by
      filter_upwards [eventually_ge_atTop t₀] with T hT
      refine le_csInf ((subgaussianClass_nonempty hK hM hσ).image _) ?_
      rintro _ ⟨ν, hν, rfl⟩; exact hpull_lb hν hT i
    exact tendsto_atTop_mono' atTop hlow
      (tendsto_natCast_atTop_atTop.atTop_div_const (by positivity))
  · intro σ hσ i
    have hlow : ∀ᶠ T : ℕ in atTop, √(√(T : ℝ)) / (4 * (√(K : ℝ) + 2 * M) ^ 2) ≤
        sInf ((fun ν ↦ fluidPulls ν f T i / f T) '' SubgaussianClass M σ K) := by
      filter_upwards [eventually_ge_atTop t₀] with T hT
      refine le_csInf ((subgaussianClass_nonempty hK hM hσ).image _) ?_
      rintro _ ⟨ν, hν, rfl⟩; exact hdiv_lb hν hT i
    exact tendsto_atTop_mono' atTop hlow hdiv_tend
  · intro σ hσ
    have hlow : ∀ᶠ T : ℕ in atTop, √(√(T : ℝ)) / (4 * (√(K : ℝ) + 2 * M) ^ 2) ≤
        sInf ((fun ν ↦ secondBestFluidPulls ν f T / f T) '' SubgaussianClass M σ K) := by
      filter_upwards [eventually_ge_atTop t₀] with T hT
      refine le_csInf ((subgaussianClass_nonempty hK hM hσ).image _) ?_
      rintro _ ⟨ν, hν, rfl⟩; dsimp only; rw [secondBestFluidPulls_eq ν f T hK]
      exact hdiv_lb hν hT (secondOptArm ν hK)
    exact tendsto_atTop_mono' atTop hlow hdiv_tend

/-- Unified structural fluid growth for `powLogExploration γ` across the entire closed interval
`\gamma ∈ [0, 1 / 2]`. -/
theorem hasSubgaussianFluidGrowth_powLogExploration {M γ : ℝ} {K : ℕ} (hM : 0 < M) (hK : 2 ≤ K)
    (hγ : γ ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    HasSubgaussianFluidGrowth M K (powLogExploration γ) := by
  rcases eq_or_lt_of_le hγ.2 with rfl | hlt
  · exact hasSubgaussianFluidGrowth_powLogExploration_half hM hK
  · exact (isAdmissibleExploration_powLogExploration ⟨hγ.1, hlt⟩).hasSubgaussianFluidGrowth hM hK

/-! ### 4. Source Discrepancy Counterexamples -/

/-- **Impossibility of global monotonicity from `t = 2`**: no exploration function `f : ℕ → ℝ` with
`0 < f 2` satisfies both `f(t) / \log t` non-decreasing and `\sqrt{t} / f(t)` non-decreasing for
all `t ≥ 2` (at `t₁ = 2, t₂ = 8`, `3 * f 2 ≤ f 8 ≤ 2 * f 2`). -/
theorem no_pos_exploration_global_from_two :
    ¬ ∃ f : ℕ → ℝ, 0 < f 2 ∧
      (∀ ⦃t₁ t₂ : ℕ⦄, 2 ≤ t₁ → t₁ ≤ t₂ →
        f t₁ / Real.log (t₁ : ℝ) ≤ f t₂ / Real.log (t₂ : ℝ)) ∧
      (∀ ⦃t₁ t₂ : ℕ⦄, 2 ≤ t₁ → t₁ ≤ t₂ → √(t₁ : ℝ) / f t₁ ≤ √(t₂ : ℝ) / f t₂) := by
  rintro ⟨f, hf2, hlog, hsqrt⟩
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog8 : Real.log ((8 : ℕ) : ℝ) = 3 * Real.log (2 : ℝ) := by
    have h8 : ((8 : ℕ) : ℝ) = (2 : ℝ) ^ 3 := by norm_num
    rw [h8, Real.log_pow]; ring
  have hstep1 := hlog (t₁ := 2) (t₂ := 8) le_rfl (by omega)
  rw [Nat.cast_ofNat, hlog8, div_le_div_iff₀ hlog2 (by positivity)] at hstep1
  have hf8_ge : 3 * f 2 ≤ f 8 := by nlinarith
  have hf8_pos : 0 < f 8 := by linarith
  have hsqrt8 : √((8 : ℕ) : ℝ) = 2 * √(2 : ℝ) := by
    have h8 : ((8 : ℕ) : ℝ) = (2 : ℝ) ^ 2 * 2 := by norm_num
    rw [h8, Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq (by norm_num)]
  have hstep2 := hsqrt (t₁ := 2) (t₂ := 8) le_rfl (by omega)
  rw [Nat.cast_ofNat, hsqrt8, div_le_div_iff₀ hf2 hf8_pos] at hstep2
  have hs2 : 0 < √(2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hf8_le : f 8 ≤ 2 * f 2 := by nlinarith
  linarith

/-- **Strict antotonicity of `\sqrt{t} / f(t)` at the boundary `\gamma = 1 / 2`**: for
`f = powLogExploration (1 / 2)` (`f(t) = \sqrt{t} \log t`) and `2 ≤ t₁ < t₂`,
`\sqrt{t₂} / f(t₂) < \sqrt{t₁} / f(t₁)`, showing that `\sqrt{t} / f(t)` is strictly decreasing
even eventually. -/
theorem sqrt_div_powLogExploration_half_strictAnti {t₁ t₂ : ℕ} (ht₁ : 2 ≤ t₁) (hlt : t₁ < t₂) :
    √(t₂ : ℝ) / powLogExploration (1 / 2) t₂ < √(t₁ : ℝ) / powLogExploration (1 / 2) t₁ := by
  have hs1 : 0 < √(t₁ : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hs2 : 0 < √(t₂ : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hlog1 : 0 < Real.log (t₁ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t₁))
  have hlog_lt : Real.log (t₁ : ℝ) < Real.log (t₂ : ℝ) :=
    Real.log_lt_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hlt)
  rw [powLogExploration_half_eq_sqrt_mul_log, powLogExploration_half_eq_sqrt_mul_log]
  have h1 : √(t₁ : ℝ) / (√(t₁ : ℝ) * Real.log (t₁ : ℝ)) = 1 / Real.log (t₁ : ℝ) := by
    field_simp [hs1.ne', hlog1.ne']
  have h2 : √(t₂ : ℝ) / (√(t₂ : ℝ) * Real.log (t₂ : ℝ)) = 1 / Real.log (t₂ : ℝ) := by
    field_simp [hs2.ne', (hlog1.trans hlog_lt).ne']
  rw [h1, h2]
  exact one_div_lt_one_div_of_lt hlog1 hlog_lt

/-- **Bounded exploration counterexample to `\label{lem:n_i_asymptotics}` without `f(T) → ∞`**:
for any `0 < M` and `0 < σ`, `f(t) = 3 / 2 - 1 / (2 \sqrt{t})` is strictly positive and strictly
increasing on `t ≥ 1` with `\sqrt{t} / f(t)` strictly increasing on `t ≥ 1`, yet on
`ν = twoArmGaussianScaled σ M ∈ SubgaussianClass M σ 2`, both `fluidPulls ν f T 1` and
`secondBestFluidPulls ν f T / f T` remain uniformly bounded for all `T ≥ 1`, so neither
`\inf_{ν ∈ \mathfrak{P}_{\mathrm{sg}}} n_2^T` nor
`\inf_{ν ∈ \mathfrak{P}_{\mathrm{sg}}} (n_2^T / f(T))` diverges as `T → ∞`. -/
theorem lemma_n_i_asymptotics_bounded_counterexample {M σ : ℝ} (hM : 0 < M) (hσ : 0 < σ) :
    let f : ℕ → ℝ := fun t ↦ 3 / 2 - 1 / (2 * √(t : ℝ))
    let ν : BanditInstance 2 := twoArmGaussianScaled σ M
    (∀ t : ℕ, 1 ≤ t → 0 < f t) ∧
    (∀ ⦃t₁ t₂ : ℕ⦄, 1 ≤ t₁ → t₁ < t₂ → f t₁ < f t₂) ∧
    (∀ ⦃t₁ t₂ : ℕ⦄, 1 ≤ t₁ → t₁ < t₂ → √(t₁ : ℝ) / f t₁ < √(t₂ : ℝ) / f t₂) ∧
    ν ∈ SubgaussianClass M σ 2 ∧
    (∀ T : ℕ, 1 ≤ T →
      fluidPulls ν f T 1 ≤ (3 / (2 * M)) ^ 2 ∧
      secondBestFluidPulls ν f T / f T ≤ 3 / (2 * M ^ 2)) ∧
    ¬ Tendsto (fun T : ℕ ↦ sInf ((fun ν' ↦ fluidPulls ν' f T 1) '' SubgaussianClass M σ 2))
        atTop atTop ∧
    ¬ Tendsto
        (fun T : ℕ ↦ sInf ((fun ν' ↦ secondBestFluidPulls ν' f T / f T) '' SubgaussianClass M σ 2))
        atTop atTop := by
  intro f ν
  have hf_ge1 : ∀ t : ℕ, 1 ≤ t → 1 ≤ f t := fun t ht ↦ by
    dsimp [f]
    have hs : 1 ≤ √(t : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast ht)
    have hdiv : 1 / (2 * √(t : ℝ)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hf_pos : ∀ t : ℕ, 1 ≤ t → 0 < f t := fun t ht ↦ zero_lt_one.trans_le (hf_ge1 t ht)
  have hf_le : ∀ t : ℕ, f t ≤ 3 / 2 := fun t ↦ by
    dsimp [f]; have : 0 ≤ 1 / (2 * √(t : ℝ)) := by positivity
    linarith
  have hν_mem : ν ∈ SubgaussianClass M σ 2 :=
    isSubgaussianInstance_twoArmGaussianScaled hM hσ hM.le le_rfl
  have hopt_mean : optMean ν = 0 := by
    refine le_antisymm ((optMean_le_iff _ 0).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> simp [ν, hM.le]
    · simpa [ν] using armMean_le_optMean ν 0
  have hgap1 : armGap ν 1 = M := by simp [armGap_def, hopt_mean, ν]
  have hopt_eq : optArm ν = 0 := by
    have hg := armGap_optArm ν
    rcases Fin.eq_zero_or_eq_succ (optArm ν) with h0 | ⟨j, hj⟩
    · exact h0
    · rw [Fin.eq_zero j] at hj; rw [hj, Fin.succ_zero_eq_one, hgap1] at hg; linarith
  have hsec_eq : secondOptArm ν le_rfl = 1 := by
    have hne := secondOptArm_ne_optArm ν le_rfl
    rcases Fin.eq_zero_or_eq_succ (secondOptArm ν le_rfl) with h0 | ⟨j, hj⟩
    · exact absurd (h0.trans hopt_eq.symm) hne
    · rw [Fin.eq_zero j] at hj; exact hj.trans Fin.succ_zero_eq_one
  have hbounds : ∀ T : ℕ, 1 ≤ T →
      fluidPulls ν f T 1 ≤ (3 / (2 * M)) ^ 2 ∧
      secondBestFluidPulls ν f T / f T ≤ 3 / (2 * M ^ 2) := by
    intro T hT
    set u := fluidScale ν f T
    have hu_nn : 0 ≤ u := fluidScale_nonneg ν f T
    have hfT_pos : 0 < f T := hf_pos T hT
    have hfT_ub : f T ≤ 3 / 2 := hf_le T
    have hden_pos : 0 < 1 + u * M := by positivity
    have hu_div : u / (1 + u * M) ≤ 1 / M := by
      rw [div_le_div_iff₀ hden_pos hM]; nlinarith
    have hsq_u : (u / (1 + u * M)) ^ 2 ≤ (1 / M) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hu_div 2
    have hpull_eq : fluidPulls ν f T 1 = (f T) ^ 2 * (u / (1 + u * M)) ^ 2 := by
      rw [fluidPulls_def, hgap1]; ring
    have h1 : fluidPulls ν f T 1 ≤ (3 / (2 * M)) ^ 2 := by
      rw [hpull_eq]
      calc (f T) ^ 2 * (u / (1 + u * M)) ^ 2
          ≤ (3 / 2) ^ 2 * (1 / M) ^ 2 :=
            mul_le_mul (pow_le_pow_left₀ hfT_pos.le hfT_ub 2) hsq_u (sq_nonneg _) (by norm_num)
        _ = (3 / (2 * M)) ^ 2 := by ring
    have h2 : secondBestFluidPulls ν f T / f T ≤ 3 / (2 * M ^ 2) := by
      rw [secondBestFluidPulls_eq ν f T le_rfl, hsec_eq, hpull_eq]
      calc (f T) ^ 2 * (u / (1 + u * M)) ^ 2 / f T
          = f T * (u / (1 + u * M)) ^ 2 := by field_simp [hfT_pos.ne']
        _ ≤ (3 / 2) * (1 / M) ^ 2 :=
            mul_le_mul hfT_ub hsq_u (sq_nonneg _) (by norm_num)
        _ = 3 / (2 * M ^ 2) := by ring
    exact ⟨h1, h2⟩
  refine ⟨hf_pos, ?_, ?_, hν_mem, hbounds, ?_, ?_⟩
  · intro t₁ t₂ h1 hlt
    dsimp [f]
    have hs1 : 0 < √(t₁ : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hs_lt : √(t₁ : ℝ) < √(t₂ : ℝ) :=
      Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (by exact_mod_cast hlt)
    have hdiv : 1 / (2 * √(t₂ : ℝ)) < 1 / (2 * √(t₁ : ℝ)) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    linarith
  · intro t₁ t₂ h1 hlt
    have hf1 : 0 < f t₁ := hf_pos t₁ h1
    have hf2 : 0 < f t₂ := hf_pos t₂ (by omega)
    have hs1 : 0 < √(t₁ : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hs2 : 0 < √(t₂ : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hs_lt : √(t₁ : ℝ) < √(t₂ : ℝ) :=
      Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (by exact_mod_cast hlt)
    set x₁ := 1 / √(t₁ : ℝ); set x₂ := 1 / √(t₂ : ℝ)
    have hx₂_pos : 0 < x₂ := by positivity
    have hx_lt : x₂ < x₁ := one_div_lt_one_div_of_lt hs1 hs_lt
    have hx₁_le1 : x₁ ≤ 1 := by
      dsimp [x₁]; refine div_le_one_of_le₀ ?_ hs1.le
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast h1)
    have hrec_lt : f t₂ / √(t₂ : ℝ) < f t₁ / √(t₁ : ℝ) := by
      have hr1 : f t₁ / √(t₁ : ℝ) = (3 / 2) * x₁ - (1 / 2) * x₁ ^ 2 := by
        dsimp [f, x₁]; field_simp [hs1.ne']
      have hr2 : f t₂ / √(t₂ : ℝ) = (3 / 2) * x₂ - (1 / 2) * x₂ ^ 2 := by
        dsimp [f, x₂]; field_simp [hs2.ne']
      rw [hr1, hr2]
      have hdiff : ((3 / 2) * x₁ - (1 / 2) * x₁ ^ 2) - ((3 / 2) * x₂ - (1 / 2) * x₂ ^ 2) =
          ((x₁ - x₂) / 2) * (3 - (x₁ + x₂)) := by ring
      have hpos : 0 < ((x₁ - x₂) / 2) * (3 - (x₁ + x₂)) :=
        mul_pos (by linarith) (by linarith)
      linarith
    rw [div_lt_div_iff₀ hs2 hs1] at hrec_lt
    rw [div_lt_div_iff₀ hf1 hf2]; linarith
  · intro htend
    have hev := (htend.eventually_ge_atTop ((3 / (2 * M)) ^ 2 + 1)).and (eventually_ge_atTop 1)
    obtain ⟨T, hge, hT1⟩ := hev.exists
    have hle : sInf ((fun ν' ↦ fluidPulls ν' f T 1) '' SubgaussianClass M σ 2) ≤
        fluidPulls ν f T 1 :=
      csInf_le ⟨0, by rintro _ ⟨ν', _, rfl⟩; exact fluidPulls_nonneg ν' f T 1⟩ ⟨ν, hν_mem, rfl⟩
    linarith [(hbounds T hT1).1]
  · intro htend
    have hev := (htend.eventually_ge_atTop (3 / (2 * M ^ 2) + 1)).and (eventually_ge_atTop 1)
    obtain ⟨T, hge, hT1⟩ := hev.exists
    have hfT : 0 < f T := hf_pos T hT1
    have hle : sInf ((fun ν' ↦ secondBestFluidPulls ν' f T / f T) '' SubgaussianClass M σ 2) ≤
        secondBestFluidPulls ν f T / f T :=
      csInf_le ⟨0, by
        rintro _ ⟨ν', _, rfl⟩
        exact div_nonneg (secondBestFluidPulls_nonneg ν' f T) hfT.le⟩ ⟨ν, hν_mem, rfl⟩
    linarith [(hbounds T hT1).2]

end Papers.arxiv_2602_07472
