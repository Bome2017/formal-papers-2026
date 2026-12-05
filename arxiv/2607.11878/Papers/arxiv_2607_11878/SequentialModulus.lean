module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liwei Jiang, Ke Tang, Zhe Zhang, "Optimal
   Parameter-Free First-Order Methods for Convex Optimization with Unknown Growth and
   Smoothness", arXiv:2607.11878, https://arxiv.org/abs/2607.11878. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11878.AblwOuter

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sequential Growth Modulus, Stopping-Time Reduction, and Appendix A.2 Bounds

This module formalizes the trajectory-level sequential quadratic-growth modulus, stopping time
`τ_ε`, pre-stopping modulus `\widehat{μ}_ε`, stopping-time complexity reduction (Section 4.2,
lines 1276–1365), and the Appendix A.2 modulus lower bounds (`lem:gap-parameter-controlled-by-gap`,
`cor:convex-mu-lower-bound`, `cor:higher-order-mu-lower-bound`, lines 1861–2051) of
`arXiv:2607.11878` under standard Lean axioms.

## Main declarations

- **Growth-free two-point initialization and trajectory helpers**:
  - `Papers.«arxiv-2607.11878».twoPointMu0_pos_of_subgradOracle`,
    `Papers.«arxiv-2607.11878».infDist_twoPointCenter_pos`,
    `Papers.«arxiv-2607.11878».le_twoPointMu0_of_pointwiseQG`,
    `Papers.«arxiv-2607.11878».ablw_tel_oracleCalls_le`,
    `Papers.«arxiv-2607.11878».ablw_product_rel`,
    `Papers.«arxiv-2607.11878».holderGrowth_pointwiseQG_of_gap_ge`
- **Sequential modulus, stopping time, and pre-stopping reduction**:
  - `Papers.«arxiv-2607.11878».seqQGModulus`,
    `Papers.«arxiv-2607.11878».ofReal_le_seqQGModulus_iff`,
    `Papers.«arxiv-2607.11878».seqQGModulus_eq_iSup`,
    `Papers.«arxiv-2607.11878».seqQGModulus_le_init_ratio`,
    `Papers.«arxiv-2607.11878».seqQGModulus_le_twoPointMu0`
  - `Papers.«arxiv-2607.11878».ablwStopTime`, `Papers.«arxiv-2607.11878».preStopQGModulus`,
    `Papers.«arxiv-2607.11878».preStopQGModulus_eq_seqQGModulus_pred`,
    `Papers.«arxiv-2607.11878».preStopQGModulus_ne_top_and_le_twoPointMu0`
  - `Papers.«arxiv-2607.11878».ablw_mu_ge_quarter_of_strict_prefix_pointwiseQG`,
    `Papers.«arxiv-2607.11878».holderStepFactor_mono`,
    `Papers.«arxiv-2607.11878».ablw_stopping_time_complexity`,
    `Papers.«arxiv-2607.11878».ablw_stopping_time_complexity_preStopModulus`
- **Appendix A.2 modulus lower bounds**:
  - `Papers.«arxiv-2607.11878».ablw_delta_le_five_halves_of_gap_bound`
  - `Papers.«arxiv-2607.11878».ablw_convex_mu_lower_bound`
  - `Papers.«arxiv-2607.11878».higherOrderMuConst`,
    `Papers.«arxiv-2607.11878».ablw_higher_order_mu_lower_bound`

## Source correspondence

- Section 4.2 (`eq:sequential-qg-modulus`, lines 1276–1365): `seqQGModulus`, `seqQGModulus_eq_iSup`,
  `ablwStopTime`, `preStopQGModulus`, `preStopQGModulus_ne_top_and_le_twoPointMu0`,
  `ablw_stopping_time_complexity`, and `ablw_stopping_time_complexity_preStopModulus`.
- Appendix A.2 (`lem:gap-parameter-controlled-by-gap`, `cor:convex-mu-lower-bound`,
  `cor:higher-order-mu-lower-bound`, lines 1861–2051): `ablw_delta_le_five_halves_of_gap_bound`,
  `ablw_convex_mu_lower_bound`, `higherOrderMuConst`, and `ablw_higher_order_mu_lower_bound`.
-/

public section

noncomputable section

open Set Metric
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2607_11878

/-! ### Section 1 — Two-Point Initialization and Trajectory Helpers -/

section TrajectoryHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- Membership of `twoPointCenter f xhat₁ xhat₂` in `X` whenever `xhat₁, xhat₂ ∈ X`. -/
theorem twoPointCenter_mem {X : Set E} (f : E → ℝ) {xhat₁ xhat₂ : E}
    (hx₁ : xhat₁ ∈ X) (hx₂ : xhat₂ ∈ X) :
    twoPointCenter f xhat₁ xhat₂ ∈ X := by
  rcases twoPointCenter_mem_pair f xhat₁ xhat₂ with h | h <;> rwa [h]

omit [CompleteSpace E] in
/-- Growth-free positivity of the two-point initialization: if `f'` is a subgradient oracle on `X`
and `xhat₁, xhat₂ ∈ X` have distinct objective values `f xhat₁ ≠ f xhat₂`, then the chosen center
`xbar₀ := twoPointCenter f xhat₁ xhat₂` has nonzero subgradient `0 < ‖f' xbar₀‖` and the automatic
modulus estimate satisfies `0 < twoPointMu0 f f' xhat₁ xhat₂`. -/
theorem twoPointMu0_pos_of_subgradOracle {X : Set E} {f : E → ℝ} {f' : E → E}
    (hf' : IsSubgradOracleOn X f f') {xhat₁ xhat₂ : E}
    (hx₁ : xhat₁ ∈ X) (hx₂ : xhat₂ ∈ X) (hne : f xhat₁ ≠ f xhat₂) :
    0 < ‖f' (twoPointCenter f xhat₁ xhat₂)‖ ∧ 0 < twoPointMu0 f f' xhat₁ xhat₂ := by
  let xbar₀ := twoPointCenter f xhat₁ xhat₂
  have hnorm_pos : 0 < ‖f' xbar₀‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    dsimp only [xbar₀] at h0
    rw [twoPointCenter_def] at h0
    split_ifs at h0 with hle
    · have h12 := hf' xhat₁ hx₁ xhat₂ hx₂
      rw [h0, inner_zero_left, add_zero] at h12
      exact hne (le_antisymm h12 hle)
    · push Not at hle
      have h21 := hf' xhat₂ hx₂ xhat₁ hx₁
      rw [h0, inner_zero_left, add_zero] at h21
      exact hne (le_antisymm hle.le h21)
  have hnorm_le : ‖f' xbar₀‖ ^ 2 ≤ max (‖f' xhat₁‖ ^ 2) (‖f' xhat₂‖ ^ 2) := by
    rcases twoPointCenter_mem_pair f xhat₁ xhat₂ with h | h
    · change xbar₀ = xhat₁ at h; rw [h]; exact le_max_left _ _
    · change xbar₀ = xhat₂ at h; rw [h]; exact le_max_right _ _
  have habs_pos : 0 < |f xhat₁ - f xhat₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hmax_pos : 0 < max (‖f' xhat₁‖ ^ 2) (‖f' xhat₂‖ ^ 2) :=
    (sq_pos_of_pos hnorm_pos).trans_le hnorm_le
  exact ⟨hnorm_pos, by rw [twoPointMu0_def]; positivity⟩

omit [CompleteSpace E] in
private lemma holderSmooth_twoPoint_init {X : Set E} {f : E → ℝ} {f' : E → E} {ρ Mρ : ℝ}
    (hSmooth : IsHolderSmoothOracleOn ρ Mρ f f' X) {xhat₁ xhat₂ : E}
    (hx₁ : xhat₁ ∈ X) (hx₂ : xhat₂ ∈ X) (hne : f xhat₁ ≠ f xhat₂) :
    IsSubgradOracleOn X f f' ∧
      twoPointCenter f xhat₁ xhat₂ ∈ X ∧
      0 < twoPointMu0 f f' xhat₁ xhat₂ := by
  have hf' : IsSubgradOracleOn X f f' := (isHolderSmoothOracleOn_iff.mp hSmooth).2.2.2.1
  exact ⟨hf', twoPointCenter_mem f hx₁ hx₂,
    (twoPointMu0_pos_of_subgradOracle hf' hx₁ hx₂ hne).2⟩

omit [CompleteSpace E] in
/-- Under a subgradient oracle on closed `X` with nonempty minimizer set, distinct objective values
`f xhat₁ ≠ f xhat₂` force `twoPointCenter f xhat₁ xhat₂ ∉ optSet X f` and hence
`0 < Metric.infDist (twoPointCenter f xhat₁ xhat₂) (optSet X f)`. -/
theorem infDist_twoPointCenter_pos {X : Set E} {f : E → ℝ} {f' : E → E}
    (hX_closed : IsClosed X) (hXstar : (optSet X f).Nonempty)
    (hf' : IsSubgradOracleOn X f f') {xhat₁ xhat₂ : E}
    (hx₁ : xhat₁ ∈ X) (hx₂ : xhat₂ ∈ X) (hne : f xhat₁ ≠ f xhat₂) :
    0 < Metric.infDist (twoPointCenter f xhat₁ xhat₂) (optSet X f) := by
  have hclosed := hf'.isClosed_optSet hX_closed
  have hgap_pos : 0 < f (twoPointCenter f xhat₁ xhat₂) - optVal X f :=
    (abs_pos.mpr (sub_ne_zero.mpr hne)).trans_le
      (abs_sub_le_sub_optVal_twoPointCenter hXstar hx₁ hx₂)
  have hnot : twoPointCenter f xhat₁ xhat₂ ∉ optSet X f := fun hmem ↦ by
    rw [optVal_eq_apply hmem, sub_self] at hgap_pos; exact lt_irrefl 0 hgap_pos
  have hne0 : Metric.infDist (twoPointCenter f xhat₁ xhat₂) (optSet X f) ≠ 0 := fun h0 ↦
    hnot ((hclosed.mem_iff_infDist_zero hXstar).mpr h0)
  exact lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hne0)

omit [CompleteSpace E] in
/-- Any positive pointwise quadratic-growth modulus `μLB` at `twoPointCenter f xhat₁ xhat₂` is
bounded above by the automatic two-point estimate `twoPointMu0 f f' xhat₁ xhat₂`. -/
theorem le_twoPointMu0_of_pointwiseQG {X : Set E} {f : E → ℝ} {f' : E → E}
    (hXstar : (optSet X f).Nonempty) (hf' : IsSubgradOracleOn X f f')
    {xhat₁ xhat₂ : E} (hx₁ : xhat₁ ∈ X) (hx₂ : xhat₂ ∈ X) (hne : f xhat₁ ≠ f xhat₂)
    {μLB : ℝ} (hμLB : 0 < μLB) (hqg0 : HasPointwiseQG X f μLB (twoPointCenter f xhat₁ xhat₂)) :
    μLB ≤ twoPointMu0 f f' xhat₁ xhat₂ := by
  let xbar₀ := twoPointCenter f xhat₁ xhat₂
  have hxbar₀ : xbar₀ ∈ X := twoPointCenter_mem f hx₁ hx₂
  have hpl := hf'.sub_optVal_le_two_mul_norm_sq_div hXstar hxbar₀ hμLB hqg0
  have habs_pos : 0 < |f xhat₁ - f xhat₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hgap0 := abs_sub_le_sub_optVal_twoPointCenter hXstar hx₁ hx₂
  have hnorm_le : ‖f' xbar₀‖ ^ 2 ≤ max (‖f' xhat₁‖ ^ 2) (‖f' xhat₂‖ ^ 2) := by
    rcases twoPointCenter_mem_pair f xhat₁ xhat₂ with h | h
    · change xbar₀ = xhat₁ at h; rw [h]; exact le_max_left _ _
    · change xbar₀ = xhat₂ at h; rw [h]; exact le_max_right _ _
  rw [le_div_iff₀ hμLB] at hpl
  have hle1 : μLB ≤ 2 * ‖f' xbar₀‖ ^ 2 / |f xhat₁ - f xhat₂| := by
    rw [le_div_iff₀ habs_pos]; nlinarith
  exact hle1.trans
    (by rw [twoPointMu0_def]; exact div_le_div_of_nonneg_right (by linarith) habs_pos.le)

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- Lifting `α`-Hölder growth (`α ≥ 2`, `μα > 0`) at a point `x ∈ initSublevelSet X f xbar₀` with
optimality gap `≥ c > 0` to pointwise quadratic growth with modulus
`2 * μα ^ (2 / α) * c ^ ((α - 2) / α)`. -/
theorem holderGrowth_pointwiseQG_of_gap_ge {X : Set E} {f : E → ℝ} {xbar₀ x : E}
    {α μα c : ℝ} (hgrow : HasHolderGrowthOn X f xbar₀ α μα)
    (hx : x ∈ initSublevelSet X f xbar₀) (hc : 0 < c) (hgap : c ≤ f x - optVal X f) :
    HasPointwiseQG X f (2 * μα ^ (2 / α) * c ^ ((α - 2) / α)) x := by
  obtain ⟨hα2, hμα_pos, hgrow_all⟩ := hasHolderGrowthOn_iff.mp hgrow
  have hα_pos : 0 < α := by linarith
  set δ := f x - optVal X f
  have hδ_pos : 0 < δ := hc.trans_le hgap
  set d := Metric.infDist x (optSet X f)
  rw [hasPointwiseQG_iff]
  have hdj_pow : d ^ (2 : ℝ) ≤ (δ / μα) ^ (2 / α) := by
    have h1 : d ^ α ≤ δ / μα := (le_div_iff₀ hμα_pos).mpr (by linarith [hgrow_all x hx])
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg Metric.infDist_nonneg α) h1
      (by positivity : 0 ≤ 2 / α)
    rw [← Real.rpow_mul Metric.infDist_nonneg,
      show α * (2 / α) = 2 by field_simp [hα_pos.ne']] at h2
    exact h2
  have hdj_sq : d ^ 2 ≤ δ ^ (2 / α) / μα ^ (2 / α) := by
    rw [← Real.rpow_natCast d 2, show ((2 : ℕ) : ℝ) = 2 by norm_num]
    exact hdj_pow.trans_eq (Real.div_rpow hδ_pos.le hμα_pos.le (2 / α))
  have hstep1 : 2 * μα ^ (2 / α) * c ^ ((α - 2) / α) / 2 * d ^ 2 ≤
      c ^ ((α - 2) / α) * δ ^ (2 / α) := by
    have hmul := mul_le_mul_of_nonneg_left hdj_sq
      (show 0 ≤ μα ^ (2 / α) * c ^ ((α - 2) / α) by positivity)
    have hlhs : 2 * μα ^ (2 / α) * c ^ ((α - 2) / α) / 2 * d ^ 2 =
        μα ^ (2 / α) * c ^ ((α - 2) / α) * d ^ 2 := by ring
    have hrhs : μα ^ (2 / α) * c ^ ((α - 2) / α) * (δ ^ (2 / α) / μα ^ (2 / α)) =
        c ^ ((α - 2) / α) * δ ^ (2 / α) := by
      have hne0 : μα ^ (2 / α) ≠ 0 := (Real.rpow_pos_of_pos hμα_pos _).ne'
      field_simp
    linarith
  have hstep2 : c ^ ((α - 2) / α) * δ ^ (2 / α) ≤ δ := by
    have hmono := Real.rpow_le_rpow hc.le hgap (div_nonneg (sub_nonneg.mpr hα2) hα_pos.le)
    calc c ^ ((α - 2) / α) * δ ^ (2 / α)
      _ ≤ δ ^ ((α - 2) / α) * δ ^ (2 / α) := mul_le_mul_of_nonneg_right hmono (by positivity)
      _ = δ ^ ((α - 2) / α + 2 / α) := (Real.rpow_add hδ_pos _ _).symm
      _ = δ ^ (1 : ℝ) := by congr 1; field_simp [hα_pos.ne']; ring
      _ = δ := Real.rpow_one _
  exact hstep1.trans hstep2

/-- Telescoping cumulative oracle-evaluation bound for `A-BLW` when `0 < (ablw ... 0).delta`:
`N_K ≤ 1 + 2900 * ∑_{k=1}^K Q_ρ(μ_k, Δ_k) + 10 * K + 2 * (log₂ μ₀ - log₂ μ_K)`. -/
theorem ablw_tel_oracleCalls_le {X : Set E} {f : E → ℝ} {f' : E → E} {ρ Mρ : ℝ}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (hXstar : (optSet X f).Nonempty)
    (hSmooth : IsHolderSmoothOracleOn ρ Mρ f f' X) {xbar₀ : E} (hxbar₀ : xbar₀ ∈ X)
    {μ₀ : ℝ} (hμ₀ : 0 < μ₀) {m : ℕ} (hm : 1 ≤ m)
    (hd0_pos : 0 < (ablw X f f' xbar₀ μ₀ m 0).delta) (K : ℕ) :
    let st := ablw X f f' xbar₀ μ₀ m
    ((st K).cumOracleCalls : ℝ) ≤
      1 + 2900 * ∑ k ∈ Finset.Icc 1 K, holderComplexityScale ρ Mρ (st k).mu (st k).delta +
        10 * (K : ℝ) + 2 * (Real.logb 2 (st 0).mu - Real.logb 2 (st K).mu) := by
  intro st
  have hdk_pos : ∀ k : ℕ, 0 < (st k).delta := fun k ↦ by
    have hp := ablw_product_eq hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀ hm k
    have hmu_k := ablw_mu_pos hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀ hm k
    have hpos : 0 < (3 / 4 : ℝ) ^ k * (μ₀ * (st 0).delta) := by positivity
    rw [← hp] at hpos; exact (mul_pos_iff_of_pos_left hmu_k).mp hpos
  induction K with
  | zero => simp [st]
  | succ j ihK =>
    have hstep := ablw_step_oracleCalls_le hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀ hm
      (k := j) (hdk_pos j)
    have hmu_j := ablw_mu_pos hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀ hm j
    have hmu_j1 := ablw_mu_pos hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀ hm (j + 1)
    have hlog_div : Real.logb 2 ((st j).mu / (st (j + 1)).mu) =
        Real.logb 2 (st j).mu - Real.logb 2 (st (j + 1)).mu := by
      rw [Real.logb, Real.logb, Real.logb, Real.log_div hmu_j.ne' hmu_j1.ne', sub_div]
    rw [hlog_div] at hstep
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ j + 1), mul_add]
    push_cast; linarith

/-- Relative product scaling along the `A-BLW` trajectory: for `k ≤ t`,
`(st k).mu * (st k).delta = ((st t).mu * (st t).delta) * (4 / 3) ^ (t - k)`. -/
theorem ablw_product_rel {X : Set E} {f : E → ℝ} {f' : E → E} {ρ Mρ : ℝ}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (hXstar : (optSet X f).Nonempty)
    (hSmooth : IsHolderSmoothOracleOn ρ Mρ f f' X) {xbar₀ : E} (hxbar₀ : xbar₀ ∈ X)
    {μ₀ : ℝ} (hμ₀ : 0 < μ₀) {m : ℕ} (hm : 1 ≤ m) {k t : ℕ} (hk : k ≤ t) :
    let st := ablw X f f' xbar₀ μ₀ m
    (st k).mu * (st k).delta = ((st t).mu * (st t).delta) * (4 / 3 : ℝ) ^ (t - k) := by
  intro st
  rw [ablw_product_eq hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀ hm k,
    ablw_product_eq hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀ hm t,
    show (3 / 4 : ℝ) ^ t = (3 / 4 : ℝ) ^ k * (3 / 4 : ℝ) ^ (t - k) by
      rw [← pow_add, Nat.add_sub_of_le hk]]
  have h34_43 : (3 / 4 : ℝ) ^ (t - k) * (4 / 3 : ℝ) ^ (t - k) = 1 := by rw [← mul_pow]; norm_num
  calc (3 / 4 : ℝ) ^ k * (μ₀ * (st 0).delta)
    _ = (3 / 4 : ℝ) ^ k * (μ₀ * (st 0).delta) *
        ((3 / 4 : ℝ) ^ (t - k) * (4 / 3 : ℝ) ^ (t - k)) := by rw [h34_43, mul_one]
    _ = (3 / 4 : ℝ) ^ k * (3 / 4 : ℝ) ^ (t - k) * (μ₀ * (st 0).delta) *
        (4 / 3 : ℝ) ^ (t - k) := by ring

end TrajectoryHelpers

/-! ### Section 2 — Sequential Modulus, Stopping Time, and Stopping-Time Reduction -/

section SequentialModulus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Sequential quadratic-growth modulus `μ_K^{seq}` along a sequence `seq : ℕ → E` up to step `K`,
taking value `⊤` at points of zero distance to `optSet X f`. -/
def seqQGModulus (X : Set E) (f : E → ℝ) (seq : ℕ → E) (K : ℕ) : ℝ≥0∞ :=
  ⨅ j ∈ Finset.Iic K,
    if Metric.infDist (seq j) (optSet X f) = 0 then ⊤
    else ENNReal.ofReal
      (2 * (f (seq j) - optVal X f) / Metric.infDist (seq j) (optSet X f) ^ 2)

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- Definitional unfolding of `seqQGModulus`. -/
theorem seqQGModulus_def (X : Set E) (f : E → ℝ) (seq : ℕ → E) (K : ℕ) :
    seqQGModulus X f seq K =
      ⨅ j ∈ Finset.Iic K,
        if Metric.infDist (seq j) (optSet X f) = 0 then ⊤
        else ENNReal.ofReal
          (2 * (f (seq j) - optVal X f) / Metric.infDist (seq j) (optSet X f) ^ 2) := by rfl

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- Characterization of `seqQGModulus`: for any `μ : ℝ`, `ENNReal.ofReal μ ≤ seqQGModulus X f seq K`
iff every `seq j` (`j ≤ K`) satisfies pointwise quadratic growth with modulus `μ`. -/
theorem ofReal_le_seqQGModulus_iff {X : Set E} {f : E → ℝ} (hXstar : (optSet X f).Nonempty)
    {seq : ℕ → E} {K : ℕ} (hseq : ∀ j ≤ K, seq j ∈ X) {μ : ℝ} :
    ENNReal.ofReal μ ≤ seqQGModulus X f seq K ↔ ∀ j ≤ K, HasPointwiseQG X f μ (seq j) := by
  rw [seqQGModulus_def]
  simp only [le_iInf_iff, Finset.mem_Iic]
  refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
  · have hj' := h j hj
    rw [hasPointwiseQG_iff]
    by_cases hd0 : Metric.infDist (seq j) (optSet X f) = 0
    · rw [hd0, zero_pow two_ne_zero, mul_zero]; exact sub_optVal_nonneg hXstar (hseq j hj)
    · rw [ite_eq_right hd0] at hj'
      have hd_pos : 0 < Metric.infDist (seq j) (optSet X f) :=
        lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hd0)
      have hgap_nn : 0 ≤ f (seq j) - optVal X f := sub_optVal_nonneg hXstar (hseq j hj)
      have hle := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hj'
      rw [le_div_iff₀ (sq_pos_of_pos hd_pos)] at hle
      linarith
  · by_cases hd0 : Metric.infDist (seq j) (optSet X f) = 0
    · rw [ite_eq_left hd0]; exact le_top
    · rw [ite_eq_right hd0]
      have hd_pos : 0 < Metric.infDist (seq j) (optSet X f) :=
        lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hd0)
      have hqg := hasPointwiseQG_iff.mp (h j hj)
      exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (sq_pos_of_pos hd_pos)).mpr (by linarith))

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- Supremum characterization of `seqQGModulus`: `seqQGModulus X f seq K` equals the supremum in
`ℝ≥0∞` of all `μ ≥ 0` certifying pointwise quadratic growth at `seq 0, ..., seq K`. -/
theorem seqQGModulus_eq_iSup {X : Set E} {f : E → ℝ} (hXstar : (optSet X f).Nonempty)
    {seq : ℕ → E} {K : ℕ} (hseq : ∀ j ≤ K, seq j ∈ X) :
    seqQGModulus X f seq K =
      ⨆ (μ : ℝ) (_ : 0 ≤ μ ∧ ∀ j ≤ K, HasPointwiseQG X f μ (seq j)), ENNReal.ofReal μ := by
  refine le_antisymm ?_ (iSup₂_le fun μ h ↦
    (ofReal_le_seqQGModulus_iff hXstar hseq).mpr h.2)
  refine le_of_forall_lt fun a ha ↦ ?_
  obtain ⟨b, hab, hble⟩ := exists_between ha
  have hb_ne_top : b ≠ ⊤ := ne_top_of_lt hble
  have hbqg : ∀ j ≤ K, HasPointwiseQG X f b.toReal (seq j) :=
    (ofReal_le_seqQGModulus_iff hXstar hseq).mp
      ((ENNReal.ofReal_toReal hb_ne_top).symm ▸ hble.le)
  exact hab.trans_le ((ENNReal.ofReal_toReal hb_ne_top).symm ▸
    le_iSup₂_of_le b.toReal ⟨ENNReal.toReal_nonneg, hbqg⟩ le_rfl)

omit [CompleteSpace E] in
/-- At `j = 0`, if `f (seq 0) - optVal X f > 0` and `f'` is a subgradient oracle on closed `X`,
then `seqQGModulus X f seq K` is bounded by `2 * ‖f' (seq 0)‖ ^ 2 / (f (seq 0) - optVal X f)`. -/
theorem seqQGModulus_le_init_ratio {X : Set E} {f : E → ℝ} {f' : E → E}
    (hX_closed : IsClosed X) (hXstar : (optSet X f).Nonempty)
    (hf' : IsSubgradOracleOn X f f') {seq : ℕ → E} {K : ℕ}
    (h0_mem : seq 0 ∈ X) (h0_gap : 0 < f (seq 0) - optVal X f) :
    seqQGModulus X f seq K ≤
      ENNReal.ofReal (2 * ‖f' (seq 0)‖ ^ 2 / (f (seq 0) - optVal X f)) := by
  have hclosed := hf'.isClosed_optSet hX_closed
  have hnot : seq 0 ∉ optSet X f := fun hmem ↦ by
    rw [optVal_eq_apply hmem, sub_self] at h0_gap; exact lt_irrefl 0 h0_gap
  have hd_ne : Metric.infDist (seq 0) (optSet X f) ≠ 0 := fun h0 ↦
    hnot ((hclosed.mem_iff_infDist_zero hXstar).mpr h0)
  have hd_pos : 0 < Metric.infDist (seq 0) (optSet X f) :=
    lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hd_ne)
  have hsub := hf'.sub_optVal_le_norm_mul_infDist hXstar h0_mem
  have hsq : (f (seq 0) - optVal X f) ^ 2 ≤
      ‖f' (seq 0)‖ ^ 2 * Metric.infDist (seq 0) (optSet X f) ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ h0_gap.le hsub 2
  have hratio : 2 * (f (seq 0) - optVal X f) / Metric.infDist (seq 0) (optSet X f) ^ 2 ≤
      2 * ‖f' (seq 0)‖ ^ 2 / (f (seq 0) - optVal X f) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hd_pos) h0_gap]; nlinarith
  calc seqQGModulus X f seq K
    _ ≤ if Metric.infDist (seq 0) (optSet X f) = 0 then ⊤
        else ENNReal.ofReal
          (2 * (f (seq 0) - optVal X f) / Metric.infDist (seq 0) (optSet X f) ^ 2) :=
      iInf₂_le 0 (Finset.mem_Iic.mpr (Nat.zero_le K))
    _ = ENNReal.ofReal
          (2 * (f (seq 0) - optVal X f) / Metric.infDist (seq 0) (optSet X f) ^ 2) :=
      ite_eq_right hd_ne
    _ ≤ ENNReal.ofReal (2 * ‖f' (seq 0)‖ ^ 2 / (f (seq 0) - optVal X f)) :=
      ENNReal.ofReal_le_ofReal hratio

omit [CompleteSpace E] in
/-- Automatic two-point upper bound on `seqQGModulus`: when `seq 0 = twoPointCenter f xhat₁ xhat₂`
with `f xhat₁ ≠ f xhat₂`, `seqQGModulus X f seq K` is finite and its real value is at most
`twoPointMu0 f f' xhat₁ xhat₂`. -/
theorem seqQGModulus_le_twoPointMu0 {X : Set E} {f : E → ℝ} {f' : E → E}
    (hX_closed : IsClosed X) (hXstar : (optSet X f).Nonempty)
    (hf' : IsSubgradOracleOn X f f') {xhat₁ xhat₂ : E}
    (hx₁ : xhat₁ ∈ X) (hx₂ : xhat₂ ∈ X) (hne : f xhat₁ ≠ f xhat₂)
    {seq : ℕ → E} (hseq0 : seq 0 = twoPointCenter f xhat₁ xhat₂) (K : ℕ) :
    seqQGModulus X f seq K ≠ ⊤ ∧
      (seqQGModulus X f seq K).toReal ≤ twoPointMu0 f f' xhat₁ xhat₂ := by
  have hx0_mem : seq 0 ∈ X := by
    rw [hseq0]; rcases twoPointCenter_mem_pair f xhat₁ xhat₂ with h | h <;> rwa [h]
  have habs_pos : 0 < |f xhat₁ - f xhat₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hgap_lb : |f xhat₁ - f xhat₂| ≤ f (seq 0) - optVal X f := by
    rw [hseq0]; exact abs_sub_le_sub_optVal_twoPointCenter hXstar hx₁ hx₂
  have h0_gap : 0 < f (seq 0) - optVal X f := habs_pos.trans_le hgap_lb
  have hnorm_le : ‖f' (seq 0)‖ ^ 2 ≤ max (‖f' xhat₁‖ ^ 2) (‖f' xhat₂‖ ^ 2) := by
    rw [hseq0]; rcases twoPointCenter_mem_pair f xhat₁ xhat₂ with h | h
    · rw [h]; exact le_max_left _ _
    · rw [h]; exact le_max_right _ _
  have hle_ratio := seqQGModulus_le_init_ratio hX_closed hXstar hf' hx0_mem h0_gap (K := K)
  have hratio_le : 2 * ‖f' (seq 0)‖ ^ 2 / (f (seq 0) - optVal X f) ≤
      twoPointMu0 f f' xhat₁ xhat₂ := by
    rw [twoPointMu0_def]
    calc 2 * ‖f' (seq 0)‖ ^ 2 / (f (seq 0) - optVal X f)
      _ ≤ 2 * max (‖f' xhat₁‖ ^ 2) (‖f' xhat₂‖ ^ 2) / (f (seq 0) - optVal X f) :=
        div_le_div_of_nonneg_right (by linarith) h0_gap.le
      _ ≤ 2 * max (‖f' xhat₁‖ ^ 2) (‖f' xhat₂‖ ^ 2) / |f xhat₁ - f xhat₂| :=
        div_le_div_of_nonneg_left (by positivity) habs_pos hgap_lb
  have hle_mu0 : seqQGModulus X f seq K ≤ ENNReal.ofReal (twoPointMu0 f f' xhat₁ xhat₂) :=
    hle_ratio.trans (ENNReal.ofReal_le_ofReal hratio_le)
  have hne_top : seqQGModulus X f seq K ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_mu0
  exact ⟨hne_top, ENNReal.toReal_le_of_le_ofReal
    (twoPointMu0_pos_of_subgradOracle hf' hx₁ hx₂ hne).2.le hle_mu0⟩

/-- First outer iteration `τ_ε = inf {k ≥ 0 : f(xbar_k) - f* ≤ ε}` in `ℕ∞` at which `A-BLW`
achieves an `ε`-optimal center (`⊤` if never reached). -/
def ablwStopTime (X : Set E) (f : E → ℝ) (f' : E → E) (xbar₀ : E) (μ₀ : ℝ) (m : ℕ)
    (ε : ℝ) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : f (ablw X f f' xbar₀ μ₀ m k).xbar - optVal X f ≤ ε), (k : ℕ∞)

/-- Definitional unfolding of `ablwStopTime`. -/
theorem ablwStopTime_def (X : Set E) (f : E → ℝ) (f' : E → E) (xbar₀ : E) (μ₀ : ℝ) (m : ℕ)
    (ε : ℝ) :
    ablwStopTime X f f' xbar₀ μ₀ m ε =
      ⨅ (k : ℕ) (_ : f (ablw X f f' xbar₀ μ₀ m k).xbar - optVal X f ≤ ε), (k : ℕ∞) := by rfl

/-- Any outer step `k` attaining gap `≤ ε` upper-bounds `ablwStopTime`. -/
theorem ablwStopTime_le_of_gap_le {X : Set E} {f : E → ℝ} {f' : E → E} {xbar₀ : E} {μ₀ : ℝ}
    {m : ℕ} {ε : ℝ} {k : ℕ} (hk : f (ablw X f f' xbar₀ μ₀ m k).xbar - optVal X f ≤ ε) :
    ablwStopTime X f f' xbar₀ μ₀ m ε ≤ (k : ℕ∞) :=
  iInf₂_le k hk

/-- Every outer index strictly before `ablwStopTime` has optimality gap strictly exceeding `ε`. -/
theorem lt_gap_of_coe_lt_ablwStopTime {X : Set E} {f : E → ℝ} {f' : E → E} {xbar₀ : E} {μ₀ : ℝ}
    {m : ℕ} {ε : ℝ} {j : ℕ} (hj : (j : ℕ∞) < ablwStopTime X f f' xbar₀ μ₀ m ε) :
    ε < f (ablw X f f' xbar₀ μ₀ m j).xbar - optVal X f := by
  by_contra hle; push Not at hle
  exact not_le_of_gt hj (ablwStopTime_le_of_gap_le hle)

/-- Whenever `ablwStopTime` is finite (`≤ (K : ℕ∞)`), it equals a natural number `t ≤ K` at which
`f (ablw ... t).xbar - optVal X f ≤ ε`. -/
theorem exists_eq_ablwStopTime_of_le_coe {X : Set E} {f : E → ℝ} {f' : E → E} {xbar₀ : E}
    {μ₀ : ℝ} {m : ℕ} {ε : ℝ} {K : ℕ} (hK : ablwStopTime X f f' xbar₀ μ₀ m ε ≤ (K : ℕ∞)) :
    ∃ t : ℕ, ablwStopTime X f f' xbar₀ μ₀ m ε = (t : ℕ∞) ∧ t ≤ K ∧
      f (ablw X f f' xbar₀ μ₀ m t).xbar - optVal X f ≤ ε := by
  have hex : ∃ k : ℕ, f (ablw X f f' xbar₀ μ₀ m k).xbar - optVal X f ≤ ε := by
    by_contra hne; push Not at hne
    have htop : ablwStopTime X f f' xbar₀ μ₀ m ε = ⊤ := by
      rw [ablwStopTime_def, iInf_eq_top]
      intro k; rw [iInf_eq_top]; intro hk; exact absurd hk (not_le_of_gt (hne k))
    rw [htop] at hK; exact ENat.top_ne_natCast K (le_antisymm hK le_top)
  classical
  let t : ℕ := Nat.find hex
  have ht_gap : f (ablw X f f' xbar₀ μ₀ m t).xbar - optVal X f ≤ ε := Nat.find_spec hex
  have ht_eq : ablwStopTime X f f' xbar₀ μ₀ m ε = (t : ℕ∞) := by
    refine le_antisymm (ablwStopTime_le_of_gap_le ht_gap) ?_
    rw [ablwStopTime_def]; refine le_iInf₂ fun k hk ↦ ?_
    exact_mod_cast Nat.find_min' hex hk
  refine ⟨t, ht_eq, ?_, ht_gap⟩
  rw [ht_eq] at hK; exact_mod_cast hK

/-- Pre-stopping sequential quadratic-growth modulus `\widehat{μ}_ε` along all centers strictly
preceding `ablwStopTime`. -/
def preStopQGModulus (X : Set E) (f : E → ℝ) (f' : E → E) (xbar₀ : E) (μ₀ : ℝ) (m : ℕ)
    (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (j : ℕ) (_ : (j : ℕ∞) < ablwStopTime X f f' xbar₀ μ₀ m ε),
    if Metric.infDist (ablw X f f' xbar₀ μ₀ m j).xbar (optSet X f) = 0 then ⊤
    else ENNReal.ofReal
      (2 * (f (ablw X f f' xbar₀ μ₀ m j).xbar - optVal X f) /
        Metric.infDist (ablw X f f' xbar₀ μ₀ m j).xbar (optSet X f) ^ 2)

/-- Definitional unfolding of `preStopQGModulus`. -/
theorem preStopQGModulus_def (X : Set E) (f : E → ℝ) (f' : E → E) (xbar₀ : E) (μ₀ : ℝ) (m : ℕ)
    (ε : ℝ) :
    preStopQGModulus X f f' xbar₀ μ₀ m ε =
      ⨅ (j : ℕ) (_ : (j : ℕ∞) < ablwStopTime X f f' xbar₀ μ₀ m ε),
        if Metric.infDist (ablw X f f' xbar₀ μ₀ m j).xbar (optSet X f) = 0 then ⊤
        else ENNReal.ofReal
          (2 * (f (ablw X f f' xbar₀ μ₀ m j).xbar - optVal X f) /
            Metric.infDist (ablw X f f' xbar₀ μ₀ m j).xbar (optSet X f) ^ 2) := by rfl

/-- When `ablwStopTime = (t : ℕ∞)` with `0 < t`, `preStopQGModulus` coincides with
`seqQGModulus` at index `t - 1`. -/
theorem preStopQGModulus_eq_seqQGModulus_pred {X : Set E} {f : E → ℝ} {f' : E → E} {xbar₀ : E}
    {μ₀ : ℝ} {m t : ℕ} {ε : ℝ} (ht_pos : 0 < t)
    (ht : ablwStopTime X f f' xbar₀ μ₀ m ε = (t : ℕ∞)) :
    preStopQGModulus X f f' xbar₀ μ₀ m ε =
      seqQGModulus X f (fun j ↦ (ablw X f f' xbar₀ μ₀ m j).xbar) (t - 1) := by
  rw [preStopQGModulus_def, seqQGModulus_def, ht]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun j hj ↦ ?_
    have hj_lt : (j : ℕ∞) < (t : ℕ∞) := by
      have : j ≤ t - 1 := Finset.mem_Iic.mp hj
      exact_mod_cast (show j < t by omega)
    exact iInf₂_le j hj_lt
  · refine le_iInf₂ fun j hj ↦ ?_
    have hj_nat : j < t := by exact_mod_cast hj
    exact iInf₂_le j (Finset.mem_Iic.mpr (by omega))

/-- When `0 < ablwStopTime` and `xbar₀ = twoPointCenter f xhat₁ xhat₂`, `preStopQGModulus` is
finite and bounded above by `twoPointMu0 f f' xhat₁ xhat₂`. -/
theorem preStopQGModulus_ne_top_and_le_twoPointMu0 {X : Set E} {f : E → ℝ} {f' : E → E}
    (hX_closed : IsClosed X) (hXstar : (optSet X f).Nonempty)
    (hf' : IsSubgradOracleOn X f f') {xhat₁ xhat₂ : E}
    (hx₁ : xhat₁ ∈ X) (hx₂ : xhat₂ ∈ X) (hne : f xhat₁ ≠ f xhat₂) {m : ℕ} {ε : ℝ}
    (hτ : 0 < ablwStopTime X f f' (twoPointCenter f xhat₁ xhat₂)
      (twoPointMu0 f f' xhat₁ xhat₂) m ε) :
    let xbar₀ := twoPointCenter f xhat₁ xhat₂
    let μ₀ := twoPointMu0 f f' xhat₁ xhat₂
    preStopQGModulus X f f' xbar₀ μ₀ m ε ≠ ⊤ ∧
      (preStopQGModulus X f f' xbar₀ μ₀ m ε).toReal ≤ μ₀ := by
  intro xbar₀ μ₀
  have hle0 : preStopQGModulus X f f' xbar₀ μ₀ m ε ≤
      seqQGModulus X f (fun j ↦ (ablw X f f' xbar₀ μ₀ m j).xbar) 0 := by
    rw [preStopQGModulus_def, seqQGModulus_def]
    refine le_iInf₂ fun j hj ↦ ?_
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp hj)
    subst hj0
    exact iInf₂_le 0 (by exact_mod_cast hτ)
  obtain ⟨h0_ne_top, h0_le⟩ := seqQGModulus_le_twoPointMu0 hX_closed hXstar hf' hx₁ hx₂ hne
    (seq := fun j ↦ (ablw X f f' xbar₀ μ₀ m j).xbar) (by simp [ablw_zero, xbar₀]) 0
  exact ⟨ne_top_of_le_ne_top h0_ne_top hle0, (ENNReal.toReal_mono h0_ne_top hle0).trans h0_le⟩

/-- Pointwise quadratic growth from `preStopQGModulus`: every center `(ablw ... j).xbar` with
`(j : ℕ∞) < ablwStopTime` satisfies pointwise quadratic growth with modulus
`(preStopQGModulus ...).toReal`. -/
theorem hasPointwiseQG_of_lt_ablwStopTime {X : Set E} {f : E → ℝ} {f' : E → E} {ρ Mρ : ℝ}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (hXstar : (optSet X f).Nonempty)
    (hSmooth : IsHolderSmoothOracleOn ρ Mρ f f' X) {xbar₀ : E} (hxbar₀ : xbar₀ ∈ X)
    {μ₀ : ℝ} (hμ₀ : 0 < μ₀) {m : ℕ} (hm : 1 ≤ m) {ε : ℝ}
    {j : ℕ} (hj : (j : ℕ∞) < ablwStopTime X f f' xbar₀ μ₀ m ε) :
    HasPointwiseQG X f (preStopQGModulus X f f' xbar₀ μ₀ m ε).toReal
      (ablw X f f' xbar₀ μ₀ m j).xbar := by
  set st := ablw X f f' xbar₀ μ₀ m
  have hle : preStopQGModulus X f f' xbar₀ μ₀ m ε ≤
      if Metric.infDist (st j).xbar (optSet X f) = 0 then ⊤
      else ENNReal.ofReal
        (2 * (f (st j).xbar - optVal X f) / Metric.infDist (st j).xbar (optSet X f) ^ 2) :=
    iInf₂_le j hj
  rw [hasPointwiseQG_iff]
  have hx_mem : (st j).xbar ∈ X := ablw_xbar_mem hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀ hm j
  by_cases hd0 : Metric.infDist (st j).xbar (optSet X f) = 0
  · rw [hd0, zero_pow two_ne_zero, mul_zero]; exact sub_optVal_nonneg hXstar hx_mem
  · rw [ite_eq_right hd0] at hle
    have hd_pos : 0 < Metric.infDist (st j).xbar (optSet X f) :=
      lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hd0)
    have hgap_nn : 0 ≤ f (st j).xbar - optVal X f := sub_optVal_nonneg hXstar hx_mem
    have hreal : (preStopQGModulus X f f' xbar₀ μ₀ m ε).toReal ≤
        2 * (f (st j).xbar - optVal X f) / Metric.infDist (st j).xbar (optSet X f) ^ 2 :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hle
    rw [le_div_iff₀ (sq_pos_of_pos hd_pos)] at hreal
    linarith

/-- One-step extension of the lower bound `μStar / 4 ≤ (ablw ... j).mu`: if every strict
predecessor `j < k` satisfies pointwise quadratic growth with modulus `0 < μStar ≤ μ₀`, then
`μStar / 4 ≤ (ablw ... j).mu` holds for every `j ≤ k` (including `j = k` itself, without
requiring pointwise quadratic growth at `j = k`). -/
theorem ablw_mu_ge_quarter_of_strict_prefix_pointwiseQG {X : Set E} {f : E → ℝ} {f' : E → E}
    {ρ Mρ : ℝ} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (hXstar : (optSet X f).Nonempty)
    (hSmooth : IsHolderSmoothOracleOn ρ Mρ f f' X) {xbar₀ : E} (hxbar₀ : xbar₀ ∈ X)
    {μ₀ μStar : ℝ} (hμ₀_le : μStar ≤ μ₀) (hμStar : 0 < μStar) {m : ℕ} (hm : 1 ≤ m)
    {k : ℕ} (hqg : ∀ j < k, HasPointwiseQG X f μStar (ablw X f f' xbar₀ μ₀ m j).xbar) :
    ∀ j ≤ k, μStar / 4 ≤ (ablw X f f' xbar₀ μ₀ m j).mu := by
  set st := ablw X f f' xbar₀ μ₀ m
  have hμ₀ : 0 < μ₀ := hμStar.trans_le hμ₀_le
  cases k with
  | zero =>
    intro j hj
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hj0; simp only [st, ablw_zero]; linarith
  | succ s =>
    have hinv := ablw_certified_and_mu_ge_quarter_of_pointwiseQG hX_closed hX_conv hXstar hSmooth
      hxbar₀ hμ₀_le hμStar hm (k := s) (fun j hj ↦ hqg j (by omega))
    intro j hj
    rcases Nat.of_le_succ hj with hle | rfl
    · exact (hinv j hle).2
    · obtain ⟨hprev_cert, hprev_mu_lb⟩ := hinv s le_rfl
      have hprev_mu : 0 < (st s).mu := ablw_mu_pos hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀ hm s
      have hprev_delta_nn : 0 ≤ (st s).delta :=
        ablw_delta_nonneg hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀ hm s
      rcases hprev_delta_nn.eq_or_lt with hds0 | hds_pos
      · have hprod_s := ablw_product_eq hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀ hm s
        have hg0 : f' xbar₀ = 0 := by
          rw [← hds0, mul_zero, ablw_zero] at hprod_s
          have h0 : 2 * ‖f' xbar₀‖ ^ 2 / μ₀ = 0 := by
            by_contra hne
            have hpos : 0 < (3 / 4 : ℝ) ^ s * (μ₀ * (2 * ‖f' xbar₀‖ ^ 2 / μ₀)) :=
              mul_pos (pow_pos (by norm_num) s)
                (mul_pos hμ₀ (lt_of_le_of_ne (by positivity) (Ne.symm hne)))
            linarith
          have hsq0 : ‖f' xbar₀‖ ^ 2 = 0 := by
            have := (div_eq_zero_iff.mp h0).resolve_right hμ₀.ne'
            linarith
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
        have hrec : ∀ n : ℕ, (st n).xbar = xbar₀ ∧ (st n).mu = μ₀ ∧ (st n).delta = 0 := by
          intro n; induction n with
          | zero => simp [st, hg0]
          | succ r ihr =>
            dsimp only [st]
            rw [ablw_succ, ablwStep_def]
            change let muHat := (st r).mu; _
            dsimp only
            rw [ihr.2.2, mul_zero, zero_div]
            have hx_r : (st r).xbar ∈ X := ihr.1.symm ▸ hxbar₀
            have hg_r : f' (st r).xbar = 0 := ihr.1.symm ▸ hg0
            obtain ⟨hc, _, _⟩ := ablci_delta_zero_of_subgrad_zero (X := X) (f := f) (f' := f')
              (xbar := (st r).xbar) (μ := (st r).mu) (m := m) hx_r hg_r
            rw [ite_eq_left hc]; exact ⟨ihr.1, ihr.2.1, rfl⟩
        rw [(hrec (s + 1)).2.1]; linarith
      · have hdich := ablw_step_dichotomy hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀ hm hds_pos
        dsimp only at hdich
        rcases hdich with hstay | ⟨hf_lt, jBar, _hjBar_cert, hjBar_min_false, hmu_eq, _⟩
        · rw [hstay.2.1]; exact hprev_mu_lb
        · set muHat := (st s).mu
          set deltaHat := 3 * (st s).delta / 4
          have hdeltaHat_pos : 0 < deltaHat := by dsimp [deltaHat]; positivity
          have hnext_X : (st (s + 1)).xbar ∈ X :=
            ablw_xbar_mem hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀ hm (s + 1)
          rcases le_or_gt muHat μStar with hmu_le_star | hmu_gt_star
          · have hprev_gap : f (st s).xbar - optVal X f ≤ (st s).delta :=
              (isCertifiedGap_iff.mp hprev_cert).trans
                (max_le le_rfl (by rw [div_le_iff₀ hμStar]; nlinarith))
            have hz_gap : f (st (s + 1)).xbar - optVal X f ≤
                4 * ((2 : ℝ) ^ 0 * deltaHat) / 5 := by
              simp only [pow_zero, one_mul]; dsimp [deltaHat] at hf_lt ⊢; linarith
            have hc0 : (ablwEmbeddedRun X f f' (st (s + 1)).xbar muHat deltaHat m 0).2.isCert =
                true := by
              rw [ablwEmbeddedRun_snd]
              exact ablci_isCert_of_small_gap hX_closed hX_conv hXstar hSmooth hnext_X
                (by positivity) (by positivity) hm
                (ablwEmbeddedRun_minorant hX_closed hX_conv hSmooth hnext_X hprev_mu
                  hdeltaHat_pos hm 0) hz_gap
            have hj0 : jBar = 0 := by
              by_contra hne0
              have hlt := hjBar_min_false 0 (Nat.pos_of_ne_zero hne0)
              rw [hc0] at hlt; cases hlt
            rw [hmu_eq, hj0, pow_zero, div_one]; exact hprev_mu_lb
          · set gapZ := f (st (s + 1)).xbar - optVal X f
            have hprev_gap : f (st s).xbar - optVal X f ≤ muHat * (st s).delta / μStar :=
              (isCertifiedGap_iff.mp hprev_cert).trans
                (max_le (by rw [le_div_iff₀ hμStar]; nlinarith) le_rfl)
            have hgapZ_le : gapZ ≤ (4 / 3 : ℝ) * (muHat / μStar) * deltaHat := by
              have h1 : gapZ ≤ f (st s).xbar - optVal X f := by dsimp [gapZ]; linarith
              have h2 : (st s).delta = (4 / 3 : ℝ) * deltaHat := by dsimp [deltaHat]; ring
              exact h1.trans (hprev_gap.trans_eq (by rw [h2]; ring))
            have hjBar_pow : (2 : ℝ) ^ jBar ≤ 4 * muHat / μStar := by
              cases hj : jBar with
              | zero => rw [pow_zero, le_div_iff₀ hμStar]; linarith
              | succ m' =>
                have hm'_false := hjBar_min_false m' (by omega)
                rw [ablwEmbeddedRun_snd] at hm'_false
                have hm'_not : ¬ f (st (s + 1)).xbar - optVal X f ≤
                    4 * ((2 : ℝ) ^ m' * deltaHat) / 5 := by
                  intro hgap_m'
                  have hc_m' := ablci_isCert_of_small_gap hX_closed hX_conv hXstar hSmooth hnext_X
                    (μ := muHat / (2 : ℝ) ^ m') (by positivity) (by positivity) hm
                    (ablwEmbeddedRun_minorant hX_closed hX_conv hSmooth hnext_X hprev_mu
                      hdeltaHat_pos hm m') hgap_m'
                  rw [hc_m'] at hm'_false; cases hm'_false
                push Not at hm'_not
                have hdiv_45 : 4 * (2 : ℝ) ^ m' / 5 < (4 / 3 : ℝ) * (muHat / μStar) := by
                  have hgap_lt : (4 * (2 : ℝ) ^ m' / 5) * deltaHat <
                      ((4 / 3 : ℝ) * (muHat / μStar)) * deltaHat := by
                    have h1 : (4 * (2 : ℝ) ^ m' / 5) * deltaHat =
                        4 * ((2 : ℝ) ^ m' * deltaHat) / 5 := by ring
                    have h2 : ((4 / 3 : ℝ) * (muHat / μStar)) * deltaHat =
                        (4 / 3 : ℝ) * (muHat / μStar) * deltaHat := by ring
                    linarith
                  exact lt_of_mul_lt_mul_right hgap_lt hdeltaHat_pos.le
                rw [pow_succ, show 4 * muHat / μStar = 4 * (muHat / μStar) by ring]
                have hmu_div_pos : 0 < muHat / μStar := div_pos hprev_mu hμStar
                linarith
            rw [hmu_eq, le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) _)]
            rw [le_div_iff₀ hμStar] at hjBar_pow
            nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) jBar]

/-- Monotonicity of `holderStepFactor ρ S` in the iteration cap `S`. -/
theorem holderStepFactor_mono {ρ : ℝ} {S₁ S₂ : ℕ} (h : S₁ ≤ S₂) :
    holderStepFactor ρ S₁ ≤ holderStepFactor ρ S₂ := by
  rw [holderStepFactor_def, holderStepFactor_def]
  split_ifs
  · exact_mod_cast h
  · exact min_le_min_left _ (by exact_mod_cast h)

/-- **Stopping-time reduction for `A-BLW`**: if a positive modulus `μLB ≤ μ₀` certifies pointwise
quadratic growth at every center strictly before `ablwStopTime`, then `ablwStopTime` is finite
(`t ≤ S_hat := blwStopIter μ₀ Δ₀ μLB ε`), achieves `ε`-optimality at step `t`, and uses at most
`ablwUniversalConst * holderStepFactor ρ S_hat * Q_ρ(μLB, ε)` leading oracle evaluations plus
`10 * S_hat + 2 * log₂(4 μ₀ / μLB) + 1` up to step `t`. -/
theorem ablw_stopping_time_complexity {X : Set E} {f : E → ℝ} {f' : E → E} {ρ Mρ : ℝ}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (hXstar : (optSet X f).Nonempty)
    (hSmooth : IsHolderSmoothOracleOn ρ Mρ f f' X) {xbar₀ : E} (hxbar₀ : xbar₀ ∈ X)
    {μ₀ μLB : ℝ} (hμ₀_le : μLB ≤ μ₀) (hμLB : 0 < μLB) {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε)
    (hqg : ∀ j : ℕ, (j : ℕ∞) < ablwStopTime X f f' xbar₀ μ₀ m ε →
      HasPointwiseQG X f μLB (ablw X f f' xbar₀ μ₀ m j).xbar) :
    let st := ablw X f f' xbar₀ μ₀ m
    let S_hat := blwStopIter μ₀ (st 0).delta μLB ε
    ∃ t : ℕ, ablwStopTime X f f' xbar₀ μ₀ m ε = (t : ℕ∞) ∧ t ≤ S_hat ∧
      f (st t).xbar - optVal X f ≤ ε ∧
      ((st t).cumOracleCalls : ℝ) ≤
        ablwUniversalConst * holderStepFactor ρ S_hat * holderComplexityScale ρ Mρ μLB ε +
          10 * (S_hat : ℝ) + 2 * Real.logb 2 (4 * μ₀ / μLB) + 1 := by
  intro st S_hat
  obtain ⟨hρ0, hρ1, hMρ, hf', _⟩ := isHolderSmoothOracleOn_iff.mp hSmooth
  have hμ₀ : 0 < μ₀ := hμLB.trans_le hμ₀_le
  have hτ_le : ablwStopTime X f f' xbar₀ μ₀ m ε ≤ (S_hat : ℕ∞) := by
    by_contra hlt; push Not at hlt
    have hqg_all : ∀ j ≤ S_hat, HasPointwiseQG X f μLB (st j).xbar := fun j hj ↦
      hqg j (lt_of_le_of_lt (by exact_mod_cast hj) hlt)
    have hcomp := ablw_complexity_of_pointwiseQG hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀_le
      hμLB hm hε hqg_all
    exact not_le_of_gt hlt (ablwStopTime_le_of_gap_le hcomp.2.1)
  obtain ⟨t, ht_eq, ht_le, ht_gap⟩ := exists_eq_ablwStopTime_of_le_coe hτ_le
  refine ⟨t, ht_eq, ht_le, ht_gap, ?_⟩
  have hlog_nn : 0 ≤ Real.logb 2 (4 * μ₀ / μLB) :=
    Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hμLB]; linarith)
  have hQ_nn : 0 ≤ holderComplexityScale ρ Mρ μLB ε :=
    holderComplexityScale_nonneg hμLB.le hε.le
  have hF_nn : 0 ≤ holderStepFactor ρ S_hat := holderStepFactor_nonneg hρ1 S_hat
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · simp only [st, ablw_zero, Nat.cast_one]
    have hterm : 0 ≤ ablwUniversalConst * holderStepFactor ρ S_hat *
        holderComplexityScale ρ Mρ μLB ε := by
      rw [ablwUniversalConst_def]; positivity
    linarith [Nat.cast_nonneg (α := ℝ) S_hat]
  · have hS_pos : 1 ≤ S_hat := Nat.succ_le_of_lt (lt_of_lt_of_le ht_pos ht_le)
    have hqg_lt : ∀ j < t, HasPointwiseQG X f μLB (st j).xbar := fun j hj ↦
      hqg j (by rw [ht_eq]; exact_mod_cast hj)
    have hmu_lb := ablw_mu_ge_quarter_of_strict_prefix_pointwiseQG hX_closed hX_conv hXstar hSmooth
      hxbar₀ hμ₀_le hμLB hm hqg_lt
    have hd0_pos : 0 < (st 0).delta := by
      have h0_gap : ε < f xbar₀ - optVal X f := by
        have h := lt_gap_of_coe_lt_ablwStopTime (j := 0) (by rw [ht_eq]; exact_mod_cast ht_pos)
        simpa [ablw_zero] using h
      have hg0 : f' xbar₀ ≠ 0 := fun h0 ↦ by
        have hsub := hf'.sub_optVal_le_norm_mul_infDist hXstar hxbar₀
        rw [h0, norm_zero, zero_mul] at hsub; linarith
      simp only [st, ablw_zero]
      exact div_pos (mul_pos two_pos (sq_pos_of_pos (norm_pos_iff.mpr hg0))) hμ₀
    have hdk_pos : ∀ k : ℕ, 0 < (st k).delta := fun k ↦ by
      have hp := ablw_product_eq hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀ hm k
      have hmu_k := ablw_mu_pos hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀ hm k
      have hpos : 0 < (3 / 4 : ℝ) ^ k * (μ₀ * (st 0).delta) := by positivity
      rw [← hp] at hpos; exact (mul_pos_iff_of_pos_left hmu_k).mp hpos
    have htel_t := ablw_tel_oracleCalls_le hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀ hm hd0_pos t
    have hmu_t_pos := ablw_mu_pos hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀ hm t
    have hmu_t_lb : μLB / 4 ≤ (st t).mu := hmu_lb t le_rfl
    have hlog_bound : Real.logb 2 (st 0).mu - Real.logb 2 (st t).mu ≤
        Real.logb 2 (4 * μ₀ / μLB) := by
      have hdiv_eq : Real.logb 2 (st 0).mu - Real.logb 2 (st t).mu =
          Real.logb 2 (μ₀ / (st t).mu) := by
        simp only [st, ablw_zero]
        rw [Real.logb, Real.logb, Real.logb, Real.log_div hμ₀.ne' hmu_t_pos.ne', sub_div]
      rw [hdiv_eq]
      exact Real.logb_le_logb_of_le (by norm_num) (by positivity)
        ((div_le_div_iff₀ hmu_t_pos hμLB).mpr (by nlinarith))
    have hprod_t_gt : 3 * μLB * ε / 16 < (st t).mu * (st t).delta := by
      have hS := lt_three_fourths_pow_blwStopIter_mul hS_pos (mul_pos hμ₀ hd0_pos) hμLB hε
      refine hS.trans_le ?_
      rw [ablw_product_eq hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀ hm t]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) ht_le) (by positivity)
    have h13ρ : 0 < 1 + 3 * ρ := by linarith
    have h1mρ : 0 ≤ 1 - ρ := by linarith
    have hQ_each : ∀ k ∈ Finset.Icc 1 t,
        holderComplexityScale ρ Mρ (st k).mu (st k).delta ≤
          (16 / 3 : ℝ) * holderComplexityScale ρ Mρ μLB ε *
            ((3 / 4 : ℝ) ^ ((1 - ρ) / (1 + 3 * ρ))) ^ (t - k) := by
      intro k hk
      have hk_le : k ≤ t := (Finset.mem_Icc.mp hk).2
      have hmu_k_lb : μLB / 4 ≤ (st k).mu := hmu_lb k hk_le
      have hmu_k_pos := ablw_mu_pos hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀ hm k
      have hprod_k_gt : (3 * μLB * ε / 16) * (4 / 3 : ℝ) ^ (t - k) ≤
          (st k).mu * (st k).delta := by
        rw [ablw_product_rel hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀ hm hk_le]
        exact mul_le_mul_of_nonneg_right hprod_t_gt.le (by positivity)
      have hQ_rew : holderComplexityScale ρ Mρ (st k).mu (st k).delta =
          (Mρ ^ 2 / ((st k).mu ^ (2 * ρ) * ((st k).mu * (st k).delta) ^ (1 - ρ))) ^
            (1 / (1 + 3 * ρ)) := by
        rw [holderComplexityScale_def]
        congr 2; rw [Real.mul_rpow hmu_k_pos.le (hdk_pos k).le, ← mul_assoc,
          ← Real.rpow_add hmu_k_pos]; congr 2; ring
      have hQstar_rew : holderComplexityScale ρ Mρ μLB ε =
          (Mρ ^ 2 / (μLB ^ (2 * ρ) * (μLB * ε) ^ (1 - ρ))) ^ (1 / (1 + 3 * ρ)) := by
        rw [holderComplexityScale_def]
        congr 2; rw [Real.mul_rpow hμLB.le hε.le, ← mul_assoc, ← Real.rpow_add hμLB]
        congr 2; ring
      have hden_lb : (μLB / 4) ^ (2 * ρ) *
          ((3 * μLB * ε / 16) * (4 / 3 : ℝ) ^ (t - k)) ^ (1 - ρ) ≤
          (st k).mu ^ (2 * ρ) * ((st k).mu * (st k).delta) ^ (1 - ρ) :=
        mul_le_mul (Real.rpow_le_rpow (by positivity) hmu_k_lb (by positivity))
          (Real.rpow_le_rpow (by positivity) hprod_k_gt h1mρ) (by positivity) (by positivity)
      have hdiv_ub : Mρ ^ 2 / ((st k).mu ^ (2 * ρ) * ((st k).mu * (st k).delta) ^ (1 - ρ)) ≤
          4 ^ (2 * ρ) * (16 / 3 : ℝ) ^ (1 - ρ) * ((3 / 4 : ℝ) ^ (1 - ρ)) ^ (t - k) *
            (Mρ ^ 2 / (μLB ^ (2 * ρ) * (μLB * ε) ^ (1 - ρ))) := by
        have hle := div_le_div_of_nonneg_left (sq_nonneg Mρ) (by positivity) hden_lb
        refine hle.trans_eq ?_
        rw [Real.div_rpow hμLB.le (by norm_num), Real.mul_rpow (by positivity) (by positivity),
          Real.div_rpow (by positivity) (by norm_num),
          ← Real.rpow_natCast (4 / 3 : ℝ) (t - k), ← Real.rpow_mul (by norm_num)]
        have hpow_inv : ((4 / 3 : ℝ) ^ ((t - k : ℕ) * (1 - ρ)))⁻¹ =
            ((3 / 4 : ℝ) ^ (1 - ρ)) ^ (t - k) := by
          rw [← Real.inv_rpow (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
            Real.rpow_natCast]; norm_num
        have h316 : (3 * μLB * ε) ^ (1 - ρ) = (3 : ℝ) ^ (1 - ρ) * (μLB * ε) ^ (1 - ρ) := by
          rw [show 3 * μLB * ε = 3 * (μLB * ε) by ring,
            Real.mul_rpow (by norm_num) (by positivity)]
        have h163 : (16 / 3 : ℝ) ^ (1 - ρ) = (16 : ℝ) ^ (1 - ρ) / (3 : ℝ) ^ (1 - ρ) :=
          Real.div_rpow (by norm_num) (by norm_num) (1 - ρ)
        rw [h316, h163, ← hpow_inv]
        have h43 : (4 / 3 : ℝ) ^ ((t - k : ℕ) * (1 - ρ)) ≠ 0 :=
          (Real.rpow_pos_of_pos (by norm_num) _).ne'
        have hp4 : (4 : ℝ) ^ (2 * ρ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
        have hp16 : (16 : ℝ) ^ (1 - ρ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
        have hp3 : (3 : ℝ) ^ (1 - ρ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
        have hpmu : μLB ^ (2 * ρ) ≠ 0 := (Real.rpow_pos_of_pos hμLB _).ne'
        have hpmue : (μLB * ε) ^ (1 - ρ) ≠ 0 :=
          (Real.rpow_pos_of_pos (mul_pos hμLB hε) _).ne'
        field_simp
      have hdk_k := hdk_pos k
      have hrpow :=
        Real.rpow_le_rpow (by positivity) hdiv_ub (by positivity : 0 ≤ 1 / (1 + 3 * ρ))
      rw [← hQ_rew, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity), ← hQstar_rew] at hrpow
      have h4_le : ((4 : ℝ) ^ (2 * ρ)) ^ (1 / (1 + 3 * ρ)) *
          ((16 / 3 : ℝ) ^ (1 - ρ)) ^ (1 / (1 + 3 * ρ)) ≤ 16 / 3 := by
        rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
        have h4_le1 : (4 : ℝ) ^ (2 * ρ * (1 / (1 + 3 * ρ))) ≤
            (16 / 3 : ℝ) ^ (2 * ρ * (1 / (1 + 3 * ρ))) :=
          Real.rpow_le_rpow (by norm_num) (by norm_num) (by positivity)
        have hexp_le : 2 * ρ * (1 / (1 + 3 * ρ)) + (1 - ρ) * (1 / (1 + 3 * ρ)) ≤ 1 := by
          rw [← add_mul, mul_one_div, div_le_one h13ρ]; linarith
        calc (4 : ℝ) ^ (2 * ρ * (1 / (1 + 3 * ρ))) *
              (16 / 3 : ℝ) ^ ((1 - ρ) * (1 / (1 + 3 * ρ)))
          _ ≤ (16 / 3 : ℝ) ^ (2 * ρ * (1 / (1 + 3 * ρ))) *
              (16 / 3 : ℝ) ^ ((1 - ρ) * (1 / (1 + 3 * ρ))) :=
            mul_le_mul_of_nonneg_right h4_le1 (by positivity)
          _ = (16 / 3 : ℝ) ^ (2 * ρ * (1 / (1 + 3 * ρ)) + (1 - ρ) * (1 / (1 + 3 * ρ))) := by
            rw [← Real.rpow_add (by norm_num)]
          _ ≤ (16 / 3 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
          _ = 16 / 3 := Real.rpow_one _
      have hstep_pow : (((3 / 4 : ℝ) ^ (1 - ρ)) ^ (t - k)) ^ (1 / (1 + 3 * ρ)) =
          ((3 / 4 : ℝ) ^ ((1 - ρ) / (1 + 3 * ρ))) ^ (t - k) := by
        rw [← Real.rpow_natCast ((3 / 4 : ℝ) ^ (1 - ρ)) (t - k),
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((3 / 4 : ℝ) ^ ((1 - ρ) / (1 + 3 * ρ))) (t - k),
          ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      rw [hstep_pow] at hrpow
      calc holderComplexityScale ρ Mρ (st k).mu (st k).delta
        _ ≤ (((4 : ℝ) ^ (2 * ρ)) ^ (1 / (1 + 3 * ρ)) *
              ((16 / 3 : ℝ) ^ (1 - ρ)) ^ (1 / (1 + 3 * ρ))) *
            ((3 / 4 : ℝ) ^ ((1 - ρ) / (1 + 3 * ρ))) ^ (t - k) *
            holderComplexityScale ρ Mρ μLB ε := hrpow
        _ ≤ (16 / 3 : ℝ) * ((3 / 4 : ℝ) ^ ((1 - ρ) / (1 + 3 * ρ))) ^ (t - k) *
            holderComplexityScale ρ Mρ μLB ε :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h4_le (by positivity)) hQ_nn
        _ = (16 / 3 : ℝ) * holderComplexityScale ρ Mρ μLB ε *
            ((3 / 4 : ℝ) ^ ((1 - ρ) / (1 + 3 * ρ))) ^ (t - k) := by ring
    have hsum_Q : ∑ k ∈ Finset.Icc 1 t, holderComplexityScale ρ Mρ (st k).mu (st k).delta ≤
        (256 / 3 : ℝ) * holderStepFactor ρ S_hat * holderComplexityScale ρ Mρ μLB ε := by
      calc ∑ k ∈ Finset.Icc 1 t, holderComplexityScale ρ Mρ (st k).mu (st k).delta
        _ ≤ ∑ k ∈ Finset.Icc 1 t, (16 / 3 : ℝ) * holderComplexityScale ρ Mρ μLB ε *
            ((3 / 4 : ℝ) ^ ((1 - ρ) / (1 + 3 * ρ))) ^ (t - k) := Finset.sum_le_sum hQ_each
        _ = (16 / 3 : ℝ) * holderComplexityScale ρ Mρ μLB ε *
            ∑ k ∈ Finset.Icc 1 t, ((3 / 4 : ℝ) ^ ((1 - ρ) / (1 + 3 * ρ))) ^ (t - k) := by
          rw [← Finset.mul_sum]
        _ ≤ (16 / 3 : ℝ) * holderComplexityScale ρ Mρ μLB ε * (16 * holderStepFactor ρ t) :=
          mul_le_mul_of_nonneg_left (sum_Icc_three_fourths_rpow_le hρ0 hρ1 t) (by positivity)
        _ ≤ (16 / 3 : ℝ) * holderComplexityScale ρ Mρ μLB ε * (16 * holderStepFactor ρ S_hat) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (holderStepFactor_mono ht_le) (by norm_num)) (by positivity)
        _ = (256 / 3 : ℝ) * holderStepFactor ρ S_hat * holderComplexityScale ρ Mρ μLB ε := by ring
    have h2900 : 2900 * ((256 / 3 : ℝ) * holderStepFactor ρ S_hat *
        holderComplexityScale ρ Mρ μLB ε) ≤
        ablwUniversalConst * holderStepFactor ρ S_hat * holderComplexityScale ρ Mρ μLB ε := by
      rw [ablwUniversalConst_def]
      have hconst : (2900 * (256 / 3 : ℝ)) ≤ 250000 := by norm_num
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hconst hF_nn) hQ_nn
      linarith
    have ht_real : (t : ℝ) ≤ (S_hat : ℝ) := by exact_mod_cast ht_le
    linarith

/-- Specialization of `ablw_stopping_time_complexity` directly to the pre-stopping modulus
`μHat := (preStopQGModulus ...).toReal` under automatic two-point initialization. -/
theorem ablw_stopping_time_complexity_preStopModulus {X : Set E} {f : E → ℝ} {f' : E → E}
    {ρ Mρ : ℝ} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (hXstar : (optSet X f).Nonempty)
    (hSmooth : IsHolderSmoothOracleOn ρ Mρ f f' X) {xhat₁ xhat₂ : E}
    (hx₁ : xhat₁ ∈ X) (hx₂ : xhat₂ ∈ X) (hne : f xhat₁ ≠ f xhat₂) {m : ℕ} (hm : 1 ≤ m)
    {ε : ℝ} (hε : 0 < ε)
    (hτ : 0 < ablwStopTime X f f' (twoPointCenter f xhat₁ xhat₂)
      (twoPointMu0 f f' xhat₁ xhat₂) m ε)
    (hμHat_pos : 0 < (preStopQGModulus X f f' (twoPointCenter f xhat₁ xhat₂)
      (twoPointMu0 f f' xhat₁ xhat₂) m ε).toReal) :
    let xbar₀ := twoPointCenter f xhat₁ xhat₂
    let μ₀ := twoPointMu0 f f' xhat₁ xhat₂
    let st := ablw X f f' xbar₀ μ₀ m
    let μHat := (preStopQGModulus X f f' xbar₀ μ₀ m ε).toReal
    let S_hat := blwStopIter μ₀ (st 0).delta μHat ε
    ∃ t : ℕ, ablwStopTime X f f' xbar₀ μ₀ m ε = (t : ℕ∞) ∧ t ≤ S_hat ∧
      f (st t).xbar - optVal X f ≤ ε ∧
      ((st t).cumOracleCalls : ℝ) ≤
        ablwUniversalConst * holderStepFactor ρ S_hat * holderComplexityScale ρ Mρ μHat ε +
          10 * (S_hat : ℝ) + 2 * Real.logb 2 (4 * μ₀ / μHat) + 1 := by
  intro xbar₀ μ₀ st μHat S_hat
  obtain ⟨hf', hxbar₀, hμ₀_pos⟩ := holderSmooth_twoPoint_init hSmooth hx₁ hx₂ hne
  have hμHat_le :=
    (preStopQGModulus_ne_top_and_le_twoPointMu0 hX_closed hXstar hf' hx₁ hx₂ hne hτ).2
  exact ablw_stopping_time_complexity hX_closed hX_conv hXstar hSmooth hxbar₀ hμHat_le hμHat_pos
    hm hε (fun j hj ↦ hasPointwiseQG_of_lt_ablwStopTime hX_closed hX_conv hXstar hSmooth hxbar₀
      hμ₀_pos hm hj)

end SequentialModulus

/-! ### Section 3 — Appendix A.2: Modulus Lower Bounds from Gap Bounds -/

section AppendixTechnicalGrowth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Control of the outer gap parameter by objective gap bounds**: for `A-BLW` initialized by the
two-point rule `(xbar₀, μ₀)`, if `F : ℝ → ℝ` is nonnegative on `[0, ∞)` and satisfies
`f (st k).xbar - optVal X f ≤ F (st k).mu` for every `k ≥ 0`, then
`(st k).delta ≤ (5 / 2) * F (st k).mu` for every `k ≥ 0`. -/
theorem ablw_delta_le_five_halves_of_gap_bound {X : Set E} {f : E → ℝ} {f' : E → E} {ρ Mρ : ℝ}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (hXstar : (optSet X f).Nonempty)
    (hSmooth : IsHolderSmoothOracleOn ρ Mρ f f' X) {xhat₁ xhat₂ : E}
    (hx₁ : xhat₁ ∈ X) (hx₂ : xhat₂ ∈ X) (hne : f xhat₁ ≠ f xhat₂) {m : ℕ} (hm : 1 ≤ m)
    {F : ℝ → ℝ} (hF_nn : ∀ μ, 0 ≤ μ → 0 ≤ F μ)
    (hF_bound : ∀ k : ℕ,
      f (ablw X f f' (twoPointCenter f xhat₁ xhat₂) (twoPointMu0 f f' xhat₁ xhat₂) m k).xbar -
        optVal X f ≤
      F (ablw X f f' (twoPointCenter f xhat₁ xhat₂) (twoPointMu0 f f' xhat₁ xhat₂) m k).mu) :
    let xbar₀ := twoPointCenter f xhat₁ xhat₂
    let μ₀ := twoPointMu0 f f' xhat₁ xhat₂
    ∀ k : ℕ, (ablw X f f' xbar₀ μ₀ m k).delta ≤ (5 / 2 : ℝ) * F (ablw X f f' xbar₀ μ₀ m k).mu := by
  intro xbar₀ μ₀
  set st := ablw X f f' xbar₀ μ₀ m
  obtain ⟨hf', hxbar₀, _⟩ := holderSmooth_twoPoint_init hSmooth hx₁ hx₂ hne
  obtain ⟨hnorm_pos, hμ₀_pos⟩ := twoPointMu0_pos_of_subgradOracle hf' hx₁ hx₂ hne
  have hd0_pos : 0 < (st 0).delta := by simp only [st, ablw_zero]; positivity
  have hdk_pos : ∀ k : ℕ, 0 < (st k).delta := fun k ↦ by
    have hp := ablw_product_eq hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀_pos hm k
    have hmu_k := ablw_mu_pos hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀_pos hm k
    have hpos : 0 < (3 / 4 : ℝ) ^ k * (μ₀ * (st 0).delta) := by positivity
    rw [← hp] at hpos; exact (mul_pos_iff_of_pos_left hmu_k).mp hpos
  intro k; induction k with
  | zero =>
    have habs_pos : 0 < |f xhat₁ - f xhat₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hgap0 : |f xhat₁ - f xhat₂| ≤ f xbar₀ - optVal X f :=
      abs_sub_le_sub_optVal_twoPointCenter hXstar hx₁ hx₂
    have hnorm_le : ‖f' xbar₀‖ ^ 2 ≤ max (‖f' xhat₁‖ ^ 2) (‖f' xhat₂‖ ^ 2) := by
      rcases twoPointCenter_mem_pair f xhat₁ xhat₂ with h | h
      · change xbar₀ = xhat₁ at h; rw [h]; exact le_max_left _ _
      · change xbar₀ = xhat₂ at h; rw [h]; exact le_max_right _ _
    have hd0_le : (st 0).delta ≤ |f xhat₁ - f xhat₂| := by
      simp only [st, ablw_zero]
      rw [div_le_iff₀ hμ₀_pos, twoPointMu0_def]
      have hcancel : |f xhat₁ - f xhat₂| *
          (2 * max (‖f' xhat₁‖ ^ 2) (‖f' xhat₂‖ ^ 2) / |f xhat₁ - f xhat₂|) =
          2 * max (‖f' xhat₁‖ ^ 2) (‖f' xhat₂‖ ^ 2) := by
        field_simp [habs_pos.ne']
      linarith
    have hF0 := hF_bound 0
    simp only [st, ablw_zero] at hF0
    have hF0_nn : 0 ≤ F μ₀ := hF_nn μ₀ hμ₀_pos.le
    change (st 0).delta ≤ (5 / 2 : ℝ) * F (st 0).mu
    rw [show (st 0).mu = μ₀ by simp [st, ablw_zero]]
    linarith
  | succ s ih =>
    have hmu_s_pos := ablw_mu_pos hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀_pos hm s
    have hF_s_nn : 0 ≤ F (st s).mu := hF_nn _ hmu_s_pos.le
    have hdich := ablw_step_dichotomy hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀_pos hm (hdk_pos s)
    dsimp only at hdich
    rcases hdich with hstay | ⟨_hf_lt, jBar, _hjBar_cert, hjBar_min_false, hmu_eq, hdel_eq⟩
    · rw [hstay.2.2, hstay.2.1]; linarith
    · cases jBar with
      | zero =>
        rw [pow_zero, div_one] at hmu_eq
        rw [pow_zero, one_mul] at hdel_eq
        rw [hdel_eq, hmu_eq]; linarith
      | succ j =>
        have hj_false := hjBar_min_false j (Nat.lt_succ_self j)
        rw [ablwEmbeddedRun_snd] at hj_false
        have hnext_X : (st (s + 1)).xbar ∈ X :=
          ablw_xbar_mem hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀_pos hm (s + 1)
        have hds_pos : 0 < 3 * (st s).delta / 4 := by have := hdk_pos s; positivity
        have hnot_small : ¬ f (st (s + 1)).xbar - optVal X f ≤
            4 * ((2 : ℝ) ^ j * (3 * (st s).delta / 4)) / 5 := by
          intro hsmall
          have hc := ablci_isCert_of_small_gap hX_closed hX_conv hXstar hSmooth hnext_X
            (μ := (st s).mu / (2 : ℝ) ^ j) (by positivity) (by positivity) hm
            (ablwEmbeddedRun_minorant hX_closed hX_conv hSmooth hnext_X hmu_s_pos hds_pos hm j)
            hsmall
          rw [hc] at hj_false; cases hj_false
        push Not at hnot_small
        have hhalf : (2 : ℝ) ^ j * (3 * (st s).delta / 4) = (st (s + 1)).delta / 2 := by
          rw [hdel_eq, pow_succ]; ring
        rw [hhalf] at hnot_small
        have hF_next := hF_bound (s + 1)
        linarith

/-- **Modulus lower bound for `A-BLW` in the purely convex setting**: with automatic two-point
initialization and `R₀ := Metric.infDist xbar₀ (optSet X f) > 0`, every outer iterate `k` of `A-BLW`
satisfies `√(μ_k Δ_k) / (√5 * R₀) ≤ μ_k`. -/
theorem ablw_convex_mu_lower_bound {X : Set E} {f : E → ℝ} {f' : E → E} {ρ Mρ : ℝ}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (hXstar : (optSet X f).Nonempty)
    (hSmooth : IsHolderSmoothOracleOn ρ Mρ f f' X) {xhat₁ xhat₂ : E}
    (hx₁ : xhat₁ ∈ X) (hx₂ : xhat₂ ∈ X) (hne : f xhat₁ ≠ f xhat₂) {m : ℕ} (hm : 1 ≤ m) :
    let xbar₀ := twoPointCenter f xhat₁ xhat₂
    let μ₀ := twoPointMu0 f f' xhat₁ xhat₂
    let R₀ := Metric.infDist xbar₀ (optSet X f)
    let st := ablw X f f' xbar₀ μ₀ m
    ∀ k : ℕ, Real.sqrt ((st k).mu * (st k).delta) / (Real.sqrt 5 * R₀) ≤ (st k).mu := by
  intro xbar₀ μ₀ R₀ st
  obtain ⟨hf', hxbar₀, hμ₀_pos⟩ := holderSmooth_twoPoint_init hSmooth hx₁ hx₂ hne
  have hR₀_pos : 0 < R₀ := infDist_twoPointCenter_pos hX_closed hXstar hf' hx₁ hx₂ hne
  have hgap_bound : ∀ k : ℕ, f (st k).xbar - optVal X f ≤ 2 * (st k).mu * R₀ ^ 2 := by
    intro k
    have hmu_k := ablw_mu_pos hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀_pos hm k
    have hxk_mem := ablw_xbar_mem hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀_pos hm k
    set δk := f (st k).xbar - optVal X f
    have hδk_nn : 0 ≤ δk := sub_optVal_nonneg hXstar hxk_mem
    rcases hδk_nn.eq_or_lt with h0 | hδk_pos
    · rw [← h0]; positivity
    · set μLB := 2 * δk / R₀ ^ 2
      have hμLB_pos : 0 < μLB := by dsimp [μLB]; positivity
      have hqg_k : ∀ j ≤ k, HasPointwiseQG X f μLB (st j).xbar := fun j hj ↦ by
        rw [hasPointwiseQG_iff]
        have hf_j : δk ≤ f (st j).xbar - optVal X f := by
          have := ablw_f_antitone hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀_pos hm hj
          dsimp [δk]; linarith
        have hd_j : Metric.infDist (st j).xbar (optSet X f) ≤ R₀ := by
          have := ablw_fejer_monotone hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀_pos hm
            (Nat.zero_le j)
          simpa [st, ablw_zero, R₀] using this
        have hsq_j : Metric.infDist (st j).xbar (optSet X f) ^ 2 ≤ R₀ ^ 2 :=
          pow_le_pow_left₀ Metric.infDist_nonneg hd_j 2
        have hrew : μLB / 2 * Metric.infDist (st j).xbar (optSet X f) ^ 2 =
            δk * (Metric.infDist (st j).xbar (optSet X f) ^ 2 / R₀ ^ 2) := by
          dsimp [μLB]; ring
        rw [hrew]
        have hratio : Metric.infDist (st j).xbar (optSet X f) ^ 2 / R₀ ^ 2 ≤ 1 :=
          (div_le_one (sq_pos_of_pos hR₀_pos)).mpr hsq_j
        nlinarith
      have hμLB_le_μ₀ : μLB ≤ μ₀ :=
        le_twoPointMu0_of_pointwiseQG hXstar hf' hx₁ hx₂ hne hμLB_pos
          (by simpa [st, ablw_zero] using hqg_k 0 (Nat.zero_le k))
      have hinv := ablw_certified_and_mu_ge_quarter_of_pointwiseQG hX_closed hX_conv hXstar hSmooth
        hxbar₀ hμLB_le_μ₀ hμLB_pos hm hqg_k k le_rfl
      have hq := hinv.2
      dsimp [μLB] at hq
      rw [div_div, div_le_iff₀ (by positivity)] at hq
      linarith
  have hdelta_le := ablw_delta_le_five_halves_of_gap_bound hX_closed hX_conv hXstar hSmooth hx₁ hx₂
    hne hm (F := fun μ ↦ 2 * μ * R₀ ^ 2) (fun μ hμ ↦ by positivity) hgap_bound
  intro k
  have hmu_k := ablw_mu_pos hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀_pos hm k
  have hdk : (st k).delta ≤ 5 * (st k).mu * R₀ ^ 2 := by
    have := hdelta_le k; linarith
  have hsq : (st k).mu * (st k).delta ≤ (Real.sqrt 5 * R₀ * (st k).mu) ^ 2 := by
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hmul : (st k).mu * (st k).delta ≤ 5 * (st k).mu ^ 2 * R₀ ^ 2 := by nlinarith
    calc (st k).mu * (st k).delta
      _ ≤ 5 * (st k).mu ^ 2 * R₀ ^ 2 := hmul
      _ = (Real.sqrt 5 * R₀ * (st k).mu) ^ 2 := by rw [mul_pow, mul_pow, hsq5]; ring
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (by positivity)] at hsqrt
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Explicit modulus lower-bound constant
`c_α = (5 / 2) ^ (-(α - 2) / (2 * (α - 1))) * 2 ^ (-α / (2 * (α - 1)))` for higher-order Hölder
growth. -/
def higherOrderMuConst (α : ℝ) : ℝ :=
  (5 / 2 : ℝ) ^ (-((α - 2) / (2 * (α - 1)))) * (2 : ℝ) ^ (-(α / (2 * (α - 1))))

/-- Definitional unfolding of `higherOrderMuConst`. -/
theorem higherOrderMuConst_def (α : ℝ) :
    higherOrderMuConst α =
      (5 / 2 : ℝ) ^ (-((α - 2) / (2 * (α - 1)))) * (2 : ℝ) ^ (-(α / (2 * (α - 1)))) := by rfl

/-- Positivity of `higherOrderMuConst α` for every real `α`. -/
theorem higherOrderMuConst_pos (α : ℝ) : 0 < higherOrderMuConst α := by
  rw [higherOrderMuConst_def]; positivity

/-- **Modulus lower bound for `A-BLW` under higher-order Hölder growth**: under `α`-Hölder growth
(`α > 2`) on the initial sublevel set and automatic two-point initialization, every outer iterate
`k` of `A-BLW` satisfies
`c_α * μα ^ (1 / (α - 1)) * (μ_k Δ_k) ^ ((α - 2) / (2 * (α - 1))) ≤ μ_k`. -/
theorem ablw_higher_order_mu_lower_bound {X : Set E} {f : E → ℝ} {f' : E → E} {ρ Mρ : ℝ}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (hXstar : (optSet X f).Nonempty)
    (hSmooth : IsHolderSmoothOracleOn ρ Mρ f f' X) {xhat₁ xhat₂ : E}
    (hx₁ : xhat₁ ∈ X) (hx₂ : xhat₂ ∈ X) (hne : f xhat₁ ≠ f xhat₂) {m : ℕ} (hm : 1 ≤ m)
    {α μα : ℝ} (hα : 2 < α)
    (hgrow : HasHolderGrowthOn X f (twoPointCenter f xhat₁ xhat₂) α μα) :
    let xbar₀ := twoPointCenter f xhat₁ xhat₂
    let μ₀ := twoPointMu0 f f' xhat₁ xhat₂
    let st := ablw X f f' xbar₀ μ₀ m
    ∀ k : ℕ,
      higherOrderMuConst α * μα ^ (1 / (α - 1)) *
          ((st k).mu * (st k).delta) ^ ((α - 2) / (2 * (α - 1))) ≤ (st k).mu := by
  intro xbar₀ μ₀ st
  obtain ⟨hf', hxbar₀, hμ₀_pos⟩ := holderSmooth_twoPoint_init hSmooth hx₁ hx₂ hne
  have hμα_pos : 0 < μα := (hasHolderGrowthOn_iff.mp hgrow).2.1
  have hα_pos : 0 < α := by linarith
  have hαm2_pos : 0 < α - 2 := by linarith
  have hαm1_pos : 0 < α - 1 := by linarith
  have hgap_bound : ∀ k : ℕ, f (st k).xbar - optVal X f ≤
      (2 * (st k).mu / μα ^ (2 / α)) ^ (α / (α - 2)) := by
    intro k
    have hmu_k := ablw_mu_pos hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀_pos hm k
    have hxk_mem := ablw_xbar_mem hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀_pos hm k
    set δk := f (st k).xbar - optVal X f
    have hδk_nn : 0 ≤ δk := sub_optVal_nonneg hXstar hxk_mem
    rcases hδk_nn.eq_or_lt with h0 | hδk_pos
    · rw [← h0]; positivity
    · set μLB := 2 * μα ^ (2 / α) * δk ^ ((α - 2) / α)
      have hμLB_pos : 0 < μLB := by dsimp [μLB]; positivity
      have hqg_k : ∀ j ≤ k, HasPointwiseQG X f μLB (st j).xbar := fun j hj ↦ by
        have hj_sub := ablw_xbar_mem_initSublevelSet hX_closed hX_conv hXstar hSmooth hxbar₀
          hμ₀_pos hm j
        have hfj : δk ≤ f (st j).xbar - optVal X f := by
          have := ablw_f_antitone hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀_pos hm hj
          dsimp [δk]; linarith
        exact holderGrowth_pointwiseQG_of_gap_ge hgrow hj_sub hδk_pos hfj
      have hμLB_le_μ₀ : μLB ≤ μ₀ :=
        le_twoPointMu0_of_pointwiseQG hXstar hf' hx₁ hx₂ hne hμLB_pos
          (by simpa [st, ablw_zero] using hqg_k 0 (Nat.zero_le k))
      have hinv := ablw_certified_and_mu_ge_quarter_of_pointwiseQG hX_closed hX_conv hXstar hSmooth
        hxbar₀ hμLB_le_μ₀ hμLB_pos hm hqg_k k le_rfl
      have hq : δk ^ ((α - 2) / α) ≤ 2 * (st k).mu / μα ^ (2 / α) := by
        have h4 := hinv.2
        dsimp [μLB] at h4
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hμα_pos _)]; linarith
      have hpow := Real.rpow_le_rpow (by positivity) hq (by positivity : 0 ≤ α / (α - 2))
      rw [← Real.rpow_mul hδk_pos.le,
        show (α - 2) / α * (α / (α - 2)) = 1 by field_simp [hα_pos.ne', hαm2_pos.ne'],
        Real.rpow_one] at hpow
      exact hpow
  have hdelta_le := ablw_delta_le_five_halves_of_gap_bound hX_closed hX_conv hXstar hSmooth hx₁ hx₂
    hne hm (F := fun μ ↦ (2 * μ / μα ^ (2 / α)) ^ (α / (α - 2)))
    (fun μ hμ ↦ Real.rpow_nonneg (by positivity) _) hgap_bound
  intro k
  have hmu_k := ablw_mu_pos hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀_pos hm k
  have hdk : (st k).delta ≤ (5 / 2 : ℝ) * (2 * (st k).mu / μα ^ (2 / α)) ^ (α / (α - 2)) :=
    hdelta_le k
  have hprod_le : (st k).mu * (st k).delta ≤
      (5 / 2 : ℝ) * (2 : ℝ) ^ (α / (α - 2)) * μα ^ (-(2 / (α - 2))) *
        (st k).mu ^ (2 * (α - 1) / (α - 2)) := by
    have hmul := mul_le_mul_of_nonneg_left hdk hmu_k.le
    refine hmul.trans_eq ?_
    rw [Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by norm_num) hmu_k.le, ← Real.rpow_mul hμα_pos.le,
      show 2 / α * (α / (α - 2)) = 2 / (α - 2) by field_simp [hα_pos.ne', hαm2_pos.ne'],
      Real.rpow_neg hμα_pos.le]
    have hmu_exp : (st k).mu * (st k).mu ^ (α / (α - 2)) =
        (st k).mu ^ (2 * (α - 1) / (α - 2)) := by
      conv_lhs => lhs; rw [← Real.rpow_one (st k).mu]
      rw [← Real.rpow_add hmu_k]
      congr 1; field_simp [hαm2_pos.ne']; ring
    calc (st k).mu * ((5 / 2 : ℝ) * ((2 : ℝ) ^ (α / (α - 2)) * (st k).mu ^ (α / (α - 2)) /
            μα ^ (2 / (α - 2))))
      _ = (5 / 2 : ℝ) * (2 : ℝ) ^ (α / (α - 2)) * (μα ^ (2 / (α - 2)))⁻¹ *
            ((st k).mu * (st k).mu ^ (α / (α - 2))) := by ring
      _ = (5 / 2 : ℝ) * (2 : ℝ) ^ (α / (α - 2)) * (μα ^ (2 / (α - 2)))⁻¹ *
            (st k).mu ^ (2 * (α - 1) / (α - 2)) := by rw [hmu_exp]
  set η : ℝ := (α - 2) / (2 * (α - 1))
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hrpow := Real.rpow_le_rpow
    (mul_nonneg hmu_k.le (ablw_delta_nonneg hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀_pos hm k))
    hprod_le hη_pos.le
  have hrhs_eq :
      ((5 / 2 : ℝ) * (2 : ℝ) ^ (α / (α - 2)) * μα ^ (-(2 / (α - 2))) *
          (st k).mu ^ (2 * (α - 1) / (α - 2))) ^ η =
        (5 / 2 : ℝ) ^ η * (2 : ℝ) ^ (α / (2 * (α - 1))) *
          μα ^ (-(1 / (α - 1))) * (st k).mu := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hμα_pos.le,
      ← Real.rpow_mul hmu_k.le]
    have hexp_mu : 2 * (α - 1) / (α - 2) * η = 1 := by
      dsimp [η]; field_simp [hαm2_pos.ne', hαm1_pos.ne']
    have hexp_2 : α / (α - 2) * η = α / (2 * (α - 1)) := by
      dsimp [η]; field_simp [hαm2_pos.ne', hαm1_pos.ne']
    have hexp_ma : -(2 / (α - 2)) * η = -(1 / (α - 1)) := by
      dsimp [η]; field_simp [hαm2_pos.ne', hαm1_pos.ne']
    rw [hexp_mu, Real.rpow_one, hexp_2, hexp_ma]
  rw [hrhs_eq] at hrpow
  have hc_pos : 0 < higherOrderMuConst α * μα ^ (1 / (α - 1)) :=
    mul_pos (higherOrderMuConst_pos α) (Real.rpow_pos_of_pos hμα_pos _)
  have hmul_back := mul_le_mul_of_nonneg_left hrpow hc_pos.le
  refine hmul_back.trans_eq ?_
  rw [higherOrderMuConst_def]
  have h52 : (5 / 2 : ℝ) ^ (-η) * (5 / 2 : ℝ) ^ η = 1 := by
    rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
  have h2c : (2 : ℝ) ^ (-(α / (2 * (α - 1)))) * (2 : ℝ) ^ (α / (2 * (α - 1))) = 1 := by
    rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
  have hma : μα ^ (1 / (α - 1)) * μα ^ (-(1 / (α - 1))) = 1 := by
    rw [← Real.rpow_add hμα_pos, add_neg_cancel, Real.rpow_zero]
  calc (5 / 2 : ℝ) ^ (-η) * (2 : ℝ) ^ (-(α / (2 * (α - 1)))) * μα ^ (1 / (α - 1)) *
        ((5 / 2 : ℝ) ^ η * (2 : ℝ) ^ (α / (2 * (α - 1))) * μα ^ (-(1 / (α - 1))) * (st k).mu)
    _ = ((5 / 2 : ℝ) ^ (-η) * (5 / 2 : ℝ) ^ η) *
        ((2 : ℝ) ^ (-(α / (2 * (α - 1)))) * (2 : ℝ) ^ (α / (2 * (α - 1)))) *
        (μα ^ (1 / (α - 1)) * μα ^ (-(1 / (α - 1)))) * (st k).mu := by ring
    _ = (st k).mu := by rw [h52, h2c, hma]; ring

end AppendixTechnicalGrowth

end Papers.arxiv_2607_11878
