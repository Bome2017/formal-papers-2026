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

public import Papers.arxiv_2607_11878.SequentialModulus

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal Optimality of `A-BLW` Across Convex and Hölder-Growth Regimes

This module formalizes the universal convergence rates of `A-BLW` in the purely convex setting and
under `α`-Hölder growth (`α ≥ 2`), including the log-free smooth endpoint rates at `ρ = 1`
(Section 4.2 and Table 1 of `arXiv:2607.11878`), under standard Lean axioms.

## Main declarations

- **Purely convex universal rates (`ρ ∈ [0, 1]` and log-free `ρ = 1`)**:
  - `Papers.«arxiv-2607.11878».ablw_convex_holder_complexity`,
    `Papers.«arxiv-2607.11878».ablw_convex_smooth_sum_le`,
    `Papers.«arxiv-2607.11878».ablw_convex_smooth_complexity`
- **`α`-Hölder growth universal rates (`ρ ∈ [0, 1]` and log-free `ρ = 1, α > 2`)**:
  - `Papers.«arxiv-2607.11878».ablw_holder_growth_complexity`,
    `Papers.«arxiv-2607.11878».higherOrderSmoothConst`,
    `Papers.«arxiv-2607.11878».higherOrderSmoothConst_pos`,
    `Papers.«arxiv-2607.11878».ablw_higher_order_smooth_sum_le`,
    `Papers.«arxiv-2607.11878».ablw_higher_order_smooth_complexity`

## Source correspondence

- Section 4.2 (Convex setting, lines 1366–1439) and Table 1 column 1:
  `ablw_convex_holder_complexity`, `ablw_convex_smooth_sum_le`, and `ablw_convex_smooth_complexity`.
- Section 4.2 (`α`-Hölder growth, lines 1441–1538) and Table 1 columns 2–3:
  `ablw_holder_growth_complexity`, `higherOrderSmoothConst`, `ablw_higher_order_smooth_sum_le`,
  and `ablw_higher_order_smooth_complexity`.

## Formalization notes

None.
-/

public section

noncomputable section

open Set Metric
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2607_11878

/-! ### Section 1 — Geometric-Envelope Helper and Purely Convex Universal Rates -/

section UniversalRates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Helper geometric envelope sum bound: for any `ϑ > 0` and `t : ℕ`,
`∑ k ∈ Finset.Icc 1 t, ((3 / 4 : ℝ) ^ ϑ) ^ (t - k) ≤ 1 / (1 - (3 / 4 : ℝ) ^ ϑ)`. -/
private lemma sum_Icc_three_fourths_pow_le {ϑ : ℝ} (hϑ : 0 < ϑ) (t : ℕ) :
    ∑ k ∈ Finset.Icc 1 t, ((3 / 4 : ℝ) ^ ϑ) ^ (t - k) ≤ 1 / (1 - (3 / 4 : ℝ) ^ ϑ) := by
  set q : ℝ := (3 / 4 : ℝ) ^ ϑ
  have hq_nn : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq_lt : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hϑ
  have hreindex : ∑ k ∈ Finset.Icc 1 t, q ^ (t - k) = ∑ j ∈ Finset.range t, q ^ j :=
    Finset.sum_bij (fun k _ ↦ t - k)
      (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
      (fun _ hk₁ _ hk₂ _ ↦ by
        have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega)
      (fun j hj ↦ ⟨t - j, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hj; omega),
        by have := Finset.mem_range.mp hj; omega⟩) (fun _ _ ↦ rfl)
  rw [hreindex, geom_sum_eq hq_lt.ne]
  have h1q : 0 < 1 - q := by linarith
  have hrew : (q ^ t - 1) / (q - 1) = (1 - q ^ t) / (1 - q) := by
    have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq_lt.ne
    have h1q' : 1 - q ≠ 0 := h1q.ne'
    field_simp; ring
  rw [hrew]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq_nn t]) h1q.le

private lemma rpow_neg_four_thirds_pow (ϑ : ℝ) (n : ℕ) :
    ((4 / 3 : ℝ) ^ n) ^ (-ϑ) = ((3 / 4 : ℝ) ^ ϑ) ^ n := by
  rw [← Real.rpow_natCast (4 / 3 : ℝ) n, ← Real.rpow_mul (by norm_num),
    show (n : ℝ) * (-ϑ) = -(ϑ * (n : ℝ)) by ring, Real.rpow_neg (by norm_num),
    ← Real.inv_rpow (by norm_num), show (4 / 3 : ℝ)⁻¹ = 3 / 4 by norm_num,
    Real.rpow_mul (by norm_num), Real.rpow_natCast]

/-- **Universal convex rate of `A-BLW` for general Hölder smoothness `ρ ∈ [0, 1]`**: without knowing
`ρ`, `Mρ`, `R₀`, or `ε`, `A-BLW` finds an `ε`-optimal center at stopping time `t ≤ S_cvx` using
leading oracle complexity proportional to
`holderStepFactor ρ S_cvx * (Mρ ^ 2 * R₀ ^ (2 * (1 + ρ)) / ε ^ 2) ^ (1 / (1 + 3 * ρ))` plus
outer-loop logarithmic overhead. -/
theorem ablw_convex_holder_complexity {X : Set E} {f : E → ℝ} {f' : E → E} {ρ Mρ : ℝ}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (hXstar : (optSet X f).Nonempty)
    (hSmooth : IsHolderSmoothOracleOn ρ Mρ f f' X) {xhat₁ xhat₂ : E}
    (hx₁ : xhat₁ ∈ X) (hx₂ : xhat₂ ∈ X) (hne : f xhat₁ ≠ f xhat₂) {m : ℕ} (hm : 1 ≤ m)
    {ε : ℝ} (hε : 0 < ε) :
    let xbar₀ := twoPointCenter f xhat₁ xhat₂
    let μ₀ := twoPointMu0 f f' xhat₁ xhat₂
    let R₀ := Metric.infDist xbar₀ (optSet X f)
    let st := ablw X f f' xbar₀ μ₀ m
    let S_cvx := blwStopIter μ₀ (st 0).delta (2 * ε / R₀ ^ 2) ε
    0 < R₀ ∧ ∃ t : ℕ, ablwStopTime X f f' xbar₀ μ₀ m ε = (t : ℕ∞) ∧ t ≤ S_cvx ∧
      f (st t).xbar - optVal X f ≤ ε ∧
      ((st t).cumOracleCalls : ℝ) ≤
        ablwUniversalConst * holderStepFactor ρ S_cvx *
          (Mρ ^ 2 * R₀ ^ (2 * (1 + ρ)) / ε ^ 2) ^ (1 / (1 + 3 * ρ)) +
          10 * (S_cvx : ℝ) + 2 * max 0 (Real.logb 2 (2 * μ₀ * R₀ ^ 2 / ε)) + 1 := by
  intro xbar₀ μ₀ R₀ st S_cvx
  obtain ⟨hρ0, hρ1, hMρ, hf', _⟩ := isHolderSmoothOracleOn_iff.mp hSmooth
  have hxbar₀ : xbar₀ ∈ X := twoPointCenter_mem f hx₁ hx₂
  have hμ₀_pos : 0 < μ₀ := (twoPointMu0_pos_of_subgradOracle hf' hx₁ hx₂ hne).2
  have hR₀_pos : 0 < R₀ := infDist_twoPointCenter_pos hX_closed hXstar hf' hx₁ hx₂ hne
  refine ⟨hR₀_pos, ?_⟩
  by_cases hgap0 : f xbar₀ - optVal X f ≤ ε
  · refine ⟨0, ?_, Nat.zero_le S_cvx, by simpa [st, ablw_zero] using hgap0, ?_⟩
    · exact le_antisymm
        (ablwStopTime_le_of_gap_le (k := 0) (by simpa [st, ablw_zero] using hgap0)) bot_le
    · simp only [st, ablw_zero, Nat.cast_one]
      have hF_nn : 0 ≤ holderStepFactor ρ S_cvx := holderStepFactor_nonneg hρ1 S_cvx
      have hterm : 0 ≤ ablwUniversalConst * holderStepFactor ρ S_cvx *
          (Mρ ^ 2 * R₀ ^ (2 * (1 + ρ)) / ε ^ 2) ^ (1 / (1 + 3 * ρ)) := by
        rw [ablwUniversalConst_def]; positivity
      have hmax_nn : 0 ≤ max 0 (Real.logb 2 (2 * μ₀ * R₀ ^ 2 / ε)) := le_max_left 0 _
      linarith [Nat.cast_nonneg (α := ℝ) S_cvx]
  · push Not at hgap0
    set μLB := 2 * ε / R₀ ^ 2
    have hμLB_pos : 0 < μLB := by dsimp [μLB]; positivity
    have hqg : ∀ j : ℕ, (j : ℕ∞) < ablwStopTime X f f' xbar₀ μ₀ m ε →
        HasPointwiseQG X f μLB (st j).xbar := fun j hj ↦ by
      rw [hasPointwiseQG_iff]
      have hgt := lt_gap_of_coe_lt_ablwStopTime hj
      have hd_j : Metric.infDist (st j).xbar (optSet X f) ≤ R₀ := by
        have := ablw_fejer_monotone hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀_pos hm
          (Nat.zero_le j)
        simpa [st, ablw_zero, R₀] using this
      have hsq_j : Metric.infDist (st j).xbar (optSet X f) ^ 2 ≤ R₀ ^ 2 :=
        pow_le_pow_left₀ Metric.infDist_nonneg hd_j 2
      have hrew : μLB / 2 * Metric.infDist (st j).xbar (optSet X f) ^ 2 =
          ε * (Metric.infDist (st j).xbar (optSet X f) ^ 2 / R₀ ^ 2) := by
        dsimp [μLB]; ring
      rw [hrew]
      have hratio : Metric.infDist (st j).xbar (optSet X f) ^ 2 / R₀ ^ 2 ≤ 1 :=
        (div_le_one (sq_pos_of_pos hR₀_pos)).mpr hsq_j
      nlinarith
    have hτ_pos : (0 : ℕ∞) < ablwStopTime X f f' xbar₀ μ₀ m ε := by
      by_contra hle; push Not at hle
      obtain ⟨t0, _ht0, ht0_le, ht0_gap⟩ := exists_eq_ablwStopTime_of_le_coe (K := 0) hle
      have h0 : t0 = 0 := Nat.eq_zero_of_le_zero ht0_le
      subst h0
      have h0' : f xbar₀ - optVal X f ≤ ε := by simpa [ablw_zero] using ht0_gap
      linarith
    have hμLB_le_μ₀ : μLB ≤ μ₀ :=
      le_twoPointMu0_of_pointwiseQG hXstar hf' hx₁ hx₂ hne hμLB_pos
        (by simpa [st, ablw_zero] using hqg 0 hτ_pos)
    obtain ⟨t, ht_eq, ht_le, ht_gap, hcalls⟩ := ablw_stopping_time_complexity hX_closed hX_conv
      hXstar hSmooth hxbar₀ hμLB_le_μ₀ hμLB_pos hm hε hqg
    have hQ_le : holderComplexityScale ρ Mρ μLB ε ≤
        (Mρ ^ 2 * R₀ ^ (2 * (1 + ρ)) / ε ^ 2) ^ (1 / (1 + 3 * ρ)) := by
      rw [holderComplexityScale_def]
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (1 + ρ) := Real.one_le_rpow (by norm_num) (by linarith)
      have hden_eq : μLB ^ (1 + ρ) * ε ^ (1 - ρ) =
          (2 : ℝ) ^ (1 + ρ) * ε ^ 2 / R₀ ^ (2 * (1 + ρ)) := by
        dsimp [μLB]
        rw [Real.div_rpow (by positivity) (by positivity),
          Real.mul_rpow (by norm_num) hε.le, ← Real.rpow_natCast R₀ 2,
          ← Real.rpow_mul hR₀_pos.le, show ((2 : ℕ) : ℝ) * (1 + ρ) = 2 * (1 + ρ) by norm_num]
        have hε2 : ε ^ (1 + ρ) * ε ^ (1 - ρ) = ε ^ 2 := by
          rw [← Real.rpow_add hε, show (1 + ρ) + (1 - ρ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
        calc (2 : ℝ) ^ (1 + ρ) * ε ^ (1 + ρ) / R₀ ^ (2 * (1 + ρ)) * ε ^ (1 - ρ)
          _ = (2 : ℝ) ^ (1 + ρ) * (ε ^ (1 + ρ) * ε ^ (1 - ρ)) / R₀ ^ (2 * (1 + ρ)) := by ring
          _ = (2 : ℝ) ^ (1 + ρ) * ε ^ 2 / R₀ ^ (2 * (1 + ρ)) := by rw [hε2]
      rw [hden_eq, div_div_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hε)
        (le_mul_of_one_le_left (sq_nonneg ε) h2pow)
    have hlog_eq : 4 * μ₀ / μLB = 2 * μ₀ * R₀ ^ 2 / ε := by
      dsimp [μLB]; field_simp [hR₀_pos.ne', hε.ne']; ring
    rw [hlog_eq] at hcalls
    have hF_nn : 0 ≤ holderStepFactor ρ S_cvx := holderStepFactor_nonneg hρ1 S_cvx
    have hmul := mul_le_mul_of_nonneg_left hQ_le
      (show 0 ≤ ablwUniversalConst * holderStepFactor ρ S_cvx by
        rw [ablwUniversalConst_def]; positivity)
    exact ⟨t, ht_eq, ht_le, ht_gap,
      by linarith [le_max_right 0 (Real.logb 2 (2 * μ₀ * R₀ ^ 2 / ε))]⟩

/-- **Geometric-envelope sum bound in the smooth purely convex setting (`ρ = 1`)**: for every
`t : ℕ`, `∑_{k=1}^t Q_1(μ_k, Δ_k) ≤ 16 * 5^(1/4) * √M₁ * R₀^(1/2) * (μ_t Δ_t)^(-1/4)`. -/
theorem ablw_convex_smooth_sum_le {X : Set E} {f : E → ℝ} {f' : E → E} {M₁ : ℝ}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (hXstar : (optSet X f).Nonempty)
    (hSmooth : IsHolderSmoothOracleOn 1 M₁ f f' X) {xhat₁ xhat₂ : E}
    (hx₁ : xhat₁ ∈ X) (hx₂ : xhat₂ ∈ X) (hne : f xhat₁ ≠ f xhat₂) {m : ℕ} (hm : 1 ≤ m)
    (t : ℕ) :
    let xbar₀ := twoPointCenter f xhat₁ xhat₂
    let μ₀ := twoPointMu0 f f' xhat₁ xhat₂
    let R₀ := Metric.infDist xbar₀ (optSet X f)
    let st := ablw X f f' xbar₀ μ₀ m
    ∑ k ∈ Finset.Icc 1 t, holderComplexityScale 1 M₁ (st k).mu (st k).delta ≤
      16 * (5 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt M₁ * R₀ ^ (1 / 2 : ℝ) *
        ((st t).mu * (st t).delta) ^ (-(1 / 4 : ℝ)) := by
  intro xbar₀ μ₀ R₀ st
  obtain ⟨_, _, hM₁, hf', _⟩ := isHolderSmoothOracleOn_iff.mp hSmooth
  have hxbar₀ : xbar₀ ∈ X := twoPointCenter_mem f hx₁ hx₂
  obtain ⟨hnorm_pos, hμ₀_pos⟩ := twoPointMu0_pos_of_subgradOracle hf' hx₁ hx₂ hne
  have hR₀_pos : 0 < R₀ := infDist_twoPointCenter_pos hX_closed hXstar hf' hx₁ hx₂ hne
  have hd0_pos : 0 < (st 0).delta := by simp only [st, ablw_zero]; positivity
  have hprod_pos : ∀ k : ℕ, 0 < (st k).mu * (st k).delta := fun k ↦ by
    rw [ablw_product_eq hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀_pos hm k]; positivity
  have hmu_lb := ablw_convex_mu_lower_bound hX_closed hX_conv hXstar hSmooth hx₁ hx₂ hne hm
  have hterm : ∀ k ∈ Finset.Icc 1 t,
      holderComplexityScale 1 M₁ (st k).mu (st k).delta ≤
        (5 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt M₁ * R₀ ^ (1 / 2 : ℝ) *
          ((st t).mu * (st t).delta) ^ (-(1 / 4 : ℝ)) *
          ((3 / 4 : ℝ) ^ (1 / 4 : ℝ)) ^ (t - k) := by
    intro k hk
    have hk_le : k ≤ t := (Finset.mem_Icc.mp hk).2
    have hmu_k := ablw_mu_pos hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀_pos hm k
    rw [holderComplexityScale_one hM₁.le hmu_k]
    have hlb_k : Real.sqrt ((st k).mu * (st k).delta) / (Real.sqrt 5 * R₀) ≤ (st k).mu := hmu_lb k
    have hdiv : M₁ / (st k).mu ≤
        M₁ * (Real.sqrt 5 * R₀) / Real.sqrt ((st k).mu * (st k).delta) := by
      have h1 := div_le_div_of_nonneg_left hM₁.le
        (div_pos (Real.sqrt_pos.mpr (hprod_pos k)) (by positivity)) hlb_k
      refine h1.trans_eq ?_; field_simp
    have hsqrt_le : Real.sqrt (M₁ / (st k).mu) ≤
        (5 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt M₁ * R₀ ^ (1 / 2 : ℝ) *
          ((st k).mu * (st k).delta) ^ (-(1 / 4 : ℝ)) := by
      refine (Real.sqrt_le_sqrt hdiv).trans_eq ?_
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul hM₁.le, Real.sqrt_mul (Real.sqrt_nonneg 5),
        Real.sqrt_eq_rpow 5, Real.sqrt_eq_rpow (5 ^ (1 / 2 : ℝ)), ← Real.rpow_mul (by norm_num),
        show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num, Real.sqrt_eq_rpow R₀,
        Real.sqrt_eq_rpow ((st k).mu * (st k).delta),
        Real.sqrt_eq_rpow (((st k).mu * (st k).delta) ^ (1 / 2 : ℝ)),
        ← Real.rpow_mul (hprod_pos k).le, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num,
        div_eq_mul_inv, ← Real.rpow_neg (hprod_pos k).le]
      ring
    have hprod_rel := ablw_product_rel hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀_pos hm hk_le
    have hsplit : ((st k).mu * (st k).delta) ^ (-(1 / 4 : ℝ)) =
        ((st t).mu * (st t).delta) ^ (-(1 / 4 : ℝ)) * ((3 / 4 : ℝ) ^ (1 / 4 : ℝ)) ^ (t - k) := by
      rw [hprod_rel, Real.mul_rpow (hprod_pos t).le (by positivity),
        rpow_neg_four_thirds_pow (1 / 4) (t - k)]
    refine hsqrt_le.trans_eq ?_
    rw [hsplit]; ring
  have hgeom := sum_Icc_three_fourths_pow_le (ϑ := 1 / 4) (by norm_num) t
  have h16 : 1 / (1 - (3 / 4 : ℝ) ^ (1 / 4 : ℝ)) ≤ 16 := by
    have hq_lt : (3 / 4 : ℝ) ^ (1 / 4 : ℝ) ≤ 15 / 16 := by
      have h4 : ((3 / 4 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) ≤ (15 / 16 : ℝ) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one]
        norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h4
    have h1q : 1 / 16 ≤ 1 - (3 / 4 : ℝ) ^ (1 / 4 : ℝ) := by linarith
    rw [div_le_iff₀ (by linarith)]; linarith
  have hpt_nn : 0 ≤ ((st t).mu * (st t).delta) ^ (-(1 / 4 : ℝ)) :=
    Real.rpow_nonneg (hprod_pos t).le _
  calc ∑ k ∈ Finset.Icc 1 t, holderComplexityScale 1 M₁ (st k).mu (st k).delta
    _ ≤ ∑ k ∈ Finset.Icc 1 t, (5 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt M₁ * R₀ ^ (1 / 2 : ℝ) *
          ((st t).mu * (st t).delta) ^ (-(1 / 4 : ℝ)) *
          ((3 / 4 : ℝ) ^ (1 / 4 : ℝ)) ^ (t - k) := Finset.sum_le_sum hterm
    _ = (5 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt M₁ * R₀ ^ (1 / 2 : ℝ) *
          ((st t).mu * (st t).delta) ^ (-(1 / 4 : ℝ)) *
          ∑ k ∈ Finset.Icc 1 t, ((3 / 4 : ℝ) ^ (1 / 4 : ℝ)) ^ (t - k) := by
      rw [← Finset.mul_sum]
    _ ≤ (5 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt M₁ * R₀ ^ (1 / 2 : ℝ) *
          ((st t).mu * (st t).delta) ^ (-(1 / 4 : ℝ)) * 16 :=
      mul_le_mul_of_nonneg_left (hgeom.trans h16) (by positivity)
    _ = 16 * (5 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt M₁ * R₀ ^ (1 / 2 : ℝ) *
          ((st t).mu * (st t).delta) ^ (-(1 / 4 : ℝ)) := by ring

/-- **Log-free accelerated smooth convex rate of `A-BLW` (`ρ = 1`)**: removing the multiplicative
logarithmic factor at the smooth endpoint yields the leading oracle complexity `O(√M₁ * R₀ / √ε)`
with explicit universal constant `92800`. -/
theorem ablw_convex_smooth_complexity {X : Set E} {f : E → ℝ} {f' : E → E} {M₁ : ℝ}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (hXstar : (optSet X f).Nonempty)
    (hSmooth : IsHolderSmoothOracleOn 1 M₁ f f' X) {xhat₁ xhat₂ : E}
    (hx₁ : xhat₁ ∈ X) (hx₂ : xhat₂ ∈ X) (hne : f xhat₁ ≠ f xhat₂) {m : ℕ} (hm : 1 ≤ m)
    {ε : ℝ} (hε : 0 < ε) :
    let xbar₀ := twoPointCenter f xhat₁ xhat₂
    let μ₀ := twoPointMu0 f f' xhat₁ xhat₂
    let R₀ := Metric.infDist xbar₀ (optSet X f)
    let st := ablw X f f' xbar₀ μ₀ m
    let S_cvx := blwStopIter μ₀ (st 0).delta (2 * ε / R₀ ^ 2) ε
    0 < R₀ ∧ ∃ t : ℕ, ablwStopTime X f f' xbar₀ μ₀ m ε = (t : ℕ∞) ∧ t ≤ S_cvx ∧
      f (st t).xbar - optVal X f ≤ ε ∧
      ((st t).cumOracleCalls : ℝ) ≤
        92800 * (Real.sqrt M₁ * R₀ / Real.sqrt ε) +
          10 * (S_cvx : ℝ) + 2 * max 0 (Real.logb 2 (2 * μ₀ * R₀ ^ 2 / ε)) + 1 := by
  intro xbar₀ μ₀ R₀ st S_cvx
  obtain ⟨_, _, hM₁, hf', _⟩ := isHolderSmoothOracleOn_iff.mp hSmooth
  have hxbar₀ : xbar₀ ∈ X := twoPointCenter_mem f hx₁ hx₂
  obtain ⟨hnorm_pos, hμ₀_pos⟩ := twoPointMu0_pos_of_subgradOracle hf' hx₁ hx₂ hne
  obtain ⟨hR₀_pos, t, ht_eq, ht_le, ht_gap, _⟩ := ablw_convex_holder_complexity hX_closed hX_conv
    hXstar hSmooth hx₁ hx₂ hne hm hε
  refine ⟨hR₀_pos, t, ht_eq, ht_le, ht_gap, ?_⟩
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · simp only [st, ablw_zero, Nat.cast_one]
    have hmax_nn : 0 ≤ max 0 (Real.logb 2 (2 * μ₀ * R₀ ^ 2 / ε)) := le_max_left 0 _
    have hlead : 0 ≤ 92800 * (Real.sqrt M₁ * R₀ / Real.sqrt ε) := by positivity
    linarith [Nat.cast_nonneg (α := ℝ) S_cvx]
  · have hS_pos : 1 ≤ S_cvx := Nat.succ_le_of_lt (lt_of_lt_of_le ht_pos ht_le)
    have hd0_pos : 0 < (st 0).delta := by simp only [st, ablw_zero]; positivity
    have htel_t := ablw_tel_oracleCalls_le hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀_pos hm
      hd0_pos t
    set μLB := 2 * ε / R₀ ^ 2
    have hμLB_pos : 0 < μLB := by dsimp [μLB]; positivity
    have hqg_lt : ∀ j < t, HasPointwiseQG X f μLB (st j).xbar := fun j hj ↦ by
      rw [hasPointwiseQG_iff]
      have hgt := lt_gap_of_coe_lt_ablwStopTime (by rw [ht_eq]; exact_mod_cast hj)
      have hd_j : Metric.infDist (st j).xbar (optSet X f) ≤ R₀ := by
        have := ablw_fejer_monotone hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀_pos hm
          (Nat.zero_le j)
        simpa [st, ablw_zero, R₀] using this
      have hsq_j : Metric.infDist (st j).xbar (optSet X f) ^ 2 ≤ R₀ ^ 2 :=
        pow_le_pow_left₀ Metric.infDist_nonneg hd_j 2
      have hrew : μLB / 2 * Metric.infDist (st j).xbar (optSet X f) ^ 2 =
          ε * (Metric.infDist (st j).xbar (optSet X f) ^ 2 / R₀ ^ 2) := by
        dsimp [μLB]; ring
      rw [hrew]
      have hratio : Metric.infDist (st j).xbar (optSet X f) ^ 2 / R₀ ^ 2 ≤ 1 :=
        (div_le_one (sq_pos_of_pos hR₀_pos)).mpr hsq_j
      nlinarith
    have hμLB_le_μ₀ : μLB ≤ μ₀ :=
      le_twoPointMu0_of_pointwiseQG hXstar hf' hx₁ hx₂ hne hμLB_pos
        (by simpa [st, ablw_zero] using hqg_lt 0 ht_pos)
    have hmu_t_lb : μLB / 4 ≤ (st t).mu :=
      ablw_mu_ge_quarter_of_strict_prefix_pointwiseQG hX_closed hX_conv hXstar hSmooth hxbar₀
        hμLB_le_μ₀ hμLB_pos hm hqg_lt t le_rfl
    have hmu_t_pos := ablw_mu_pos hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀_pos hm t
    have hlog_bound : Real.logb 2 (st 0).mu - Real.logb 2 (st t).mu ≤
        Real.logb 2 (2 * μ₀ * R₀ ^ 2 / ε) := by
      have hdiv_eq : Real.logb 2 (st 0).mu - Real.logb 2 (st t).mu =
          Real.logb 2 (μ₀ / (st t).mu) := by
        simp only [st, ablw_zero]
        rw [Real.logb, Real.logb, Real.logb, Real.log_div hμ₀_pos.ne' hmu_t_pos.ne', sub_div]
      rw [hdiv_eq]
      refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
      rw [show 2 * μ₀ * R₀ ^ 2 / ε = 4 * μ₀ / μLB by
        dsimp [μLB]; field_simp [hR₀_pos.ne', hε.ne']; ring]
      exact (div_le_div_iff₀ hmu_t_pos hμLB_pos).mpr (by nlinarith)
    have hprod_t_gt : 3 * ε ^ 2 / (8 * R₀ ^ 2) < (st t).mu * (st t).delta := by
      have hS := lt_three_fourths_pow_blwStopIter_mul hS_pos (mul_pos hμ₀_pos hd0_pos) hμLB_pos hε
      have hrew : 3 * μLB * ε / 16 = 3 * ε ^ 2 / (8 * R₀ ^ 2) := by dsimp [μLB]; ring
      rw [hrew] at hS
      refine hS.trans_le ?_
      rw [ablw_product_eq hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀_pos hm t]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) ht_le) (by positivity)
    have hsum := ablw_convex_smooth_sum_le hX_closed hX_conv hXstar hSmooth hx₁ hx₂ hne hm t
    have hprod_rpow : ((st t).mu * (st t).delta) ^ (-(1 / 4 : ℝ)) ≤
        (8 / 3 : ℝ) ^ (1 / 4 : ℝ) * R₀ ^ (1 / 2 : ℝ) / Real.sqrt ε := by
      have hle := Real.rpow_le_rpow_of_nonpos (by positivity) hprod_t_gt.le
        (by norm_num : -(1 / 4 : ℝ) ≤ 0)
      refine hle.trans_eq ?_
      have hbase : (3 * ε ^ 2 / (8 * R₀ ^ 2)) ^ (-(1 / 4 : ℝ)) =
          (8 / 3 : ℝ) ^ (1 / 4 : ℝ) * ((R₀ ^ 2) ^ (1 / 4 : ℝ) / (ε ^ 2) ^ (1 / 4 : ℝ)) := by
        rw [show 3 * ε ^ 2 / (8 * R₀ ^ 2) = (3 / 8 : ℝ) * (ε ^ 2 / R₀ ^ 2) by ring,
          Real.mul_rpow (by norm_num) (by positivity),
          Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num),
          show (3 / 8 : ℝ)⁻¹ = 8 / 3 by norm_num,
          Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity),
          inv_div, Real.div_rpow (sq_nonneg R₀) (sq_nonneg ε)]
      have hR : (R₀ ^ 2) ^ (1 / 4 : ℝ) = R₀ ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast R₀ 2, ← Real.rpow_mul Metric.infDist_nonneg]
        congr 1; norm_num
      have hE : (ε ^ 2) ^ (1 / 4 : ℝ) = Real.sqrt ε := by
        rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le, Real.sqrt_eq_rpow]; norm_num
      rw [hbase, hR, hE]; ring
    have h40 : (5 : ℝ) ^ (1 / 4 : ℝ) * (8 / 3 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]
      have h4 : ((5 * (8 / 3 : ℝ)) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) ≤ (2 : ℝ) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one]
        norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h4
    have hsum_final : ∑ k ∈ Finset.Icc 1 t, holderComplexityScale 1 M₁ (st k).mu (st k).delta ≤
        32 * (Real.sqrt M₁ * R₀ / Real.sqrt ε) := by
      have hR1 : R₀ ^ (1 / 2 : ℝ) * R₀ ^ (1 / 2 : ℝ) = R₀ := by
        rw [← Real.rpow_add hR₀_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
      calc ∑ k ∈ Finset.Icc 1 t, holderComplexityScale 1 M₁ (st k).mu (st k).delta
        _ ≤ 16 * (5 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt M₁ * R₀ ^ (1 / 2 : ℝ) *
              ((st t).mu * (st t).delta) ^ (-(1 / 4 : ℝ)) := hsum
        _ ≤ 16 * (5 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt M₁ * R₀ ^ (1 / 2 : ℝ) *
              ((8 / 3 : ℝ) ^ (1 / 4 : ℝ) * R₀ ^ (1 / 2 : ℝ) / Real.sqrt ε) :=
          mul_le_mul_of_nonneg_left hprod_rpow (by positivity)
        _ = 16 * ((5 : ℝ) ^ (1 / 4 : ℝ) * (8 / 3 : ℝ) ^ (1 / 4 : ℝ)) *
              (Real.sqrt M₁ * (R₀ ^ (1 / 2 : ℝ) * R₀ ^ (1 / 2 : ℝ)) / Real.sqrt ε) := by ring
        _ = 16 * ((5 : ℝ) ^ (1 / 4 : ℝ) * (8 / 3 : ℝ) ^ (1 / 4 : ℝ)) *
              (Real.sqrt M₁ * R₀ / Real.sqrt ε) := by rw [hR1]
        _ ≤ 16 * 2 * (Real.sqrt M₁ * R₀ / Real.sqrt ε) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 32 * (Real.sqrt M₁ * R₀ / Real.sqrt ε) := by ring
    have ht_real : (t : ℝ) ≤ (S_cvx : ℝ) := by exact_mod_cast ht_le
    linarith [le_max_right 0 (Real.logb 2 (2 * μ₀ * R₀ ^ 2 / ε))]

/-! ### Section 2 — `α`-Hölder Growth Universal Rates (`ρ ∈ [0, 1]` and Log-Free `ρ = 1, α > 2`) -/

/-- **Universal `α`-Hölder growth rate of `A-BLW` for general Hölder smoothness `ρ ∈ [0, 1]`**:
under `HasHolderGrowthOn X f xbar₀ α μα` (`α ≥ 2`, `μα > 0`), without knowing `α`, `μα`, `ρ`,
`Mρ`, or `ε`, `A-BLW` reaches `ε`-optimality at stopping time `t ≤ S_hg` with leading oracle
complexity governed by `holderStepFactor ρ S_hg` times
`(Mρ ^ 2 / (μα ^ (2 * (1 + ρ) / α) * ε ^ (2 * (α - 1 - ρ) / α))) ^ (1 / (1 + 3 * ρ))` plus
outer-loop logarithmic overhead. -/
theorem ablw_holder_growth_complexity {X : Set E} {f : E → ℝ} {f' : E → E} {ρ Mρ : ℝ}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (hXstar : (optSet X f).Nonempty)
    (hSmooth : IsHolderSmoothOracleOn ρ Mρ f f' X) {xhat₁ xhat₂ : E}
    (hx₁ : xhat₁ ∈ X) (hx₂ : xhat₂ ∈ X) (hne : f xhat₁ ≠ f xhat₂) {m : ℕ} (hm : 1 ≤ m)
    {α μα : ℝ} (hgrow : HasHolderGrowthOn X f (twoPointCenter f xhat₁ xhat₂) α μα)
    {ε : ℝ} (hε : 0 < ε) :
    let xbar₀ := twoPointCenter f xhat₁ xhat₂
    let μ₀ := twoPointMu0 f f' xhat₁ xhat₂
    let st := ablw X f f' xbar₀ μ₀ m
    let μLB := 2 * μα ^ (2 / α) * ε ^ ((α - 2) / α)
    let S_hg := blwStopIter μ₀ (st 0).delta μLB ε
    ∃ t : ℕ, ablwStopTime X f f' xbar₀ μ₀ m ε = (t : ℕ∞) ∧ t ≤ S_hg ∧
      f (st t).xbar - optVal X f ≤ ε ∧
      ((st t).cumOracleCalls : ℝ) ≤
        ablwUniversalConst * holderStepFactor ρ S_hg *
          (Mρ ^ 2 / (μα ^ (2 * (1 + ρ) / α) * ε ^ (2 * (α - 1 - ρ) / α))) ^
            (1 / (1 + 3 * ρ)) +
          10 * (S_hg : ℝ) +
          2 * max 0 (Real.logb 2 (2 * μ₀ / (μα ^ (2 / α) * ε ^ ((α - 2) / α)))) + 1 := by
  intro xbar₀ μ₀ st μLB S_hg
  obtain ⟨hρ0, hρ1, hMρ, hf', _⟩ := isHolderSmoothOracleOn_iff.mp hSmooth
  obtain ⟨hα2, hμα_pos, _⟩ := hasHolderGrowthOn_iff.mp hgrow
  have hα_pos : 0 < α := by linarith
  have hxbar₀ : xbar₀ ∈ X := twoPointCenter_mem f hx₁ hx₂
  have hμ₀_pos : 0 < μ₀ := (twoPointMu0_pos_of_subgradOracle hf' hx₁ hx₂ hne).2
  have hμLB_pos : 0 < μLB := by dsimp [μLB]; positivity
  by_cases hgap0 : f xbar₀ - optVal X f ≤ ε
  · refine ⟨0, ?_, Nat.zero_le S_hg, by simpa [st, ablw_zero] using hgap0, ?_⟩
    · exact le_antisymm
        (ablwStopTime_le_of_gap_le (k := 0) (by simpa [st, ablw_zero] using hgap0)) bot_le
    · simp only [st, ablw_zero, Nat.cast_one]
      have hF_nn : 0 ≤ holderStepFactor ρ S_hg := holderStepFactor_nonneg hρ1 S_hg
      have hterm : 0 ≤ ablwUniversalConst * holderStepFactor ρ S_hg *
          (Mρ ^ 2 / (μα ^ (2 * (1 + ρ) / α) * ε ^ (2 * (α - 1 - ρ) / α))) ^
            (1 / (1 + 3 * ρ)) := by
        rw [ablwUniversalConst_def]; positivity
      have hmax_nn : 0 ≤ max 0 (Real.logb 2 (2 * μ₀ / (μα ^ (2 / α) * ε ^ ((α - 2) / α)))) :=
        le_max_left 0 _
      linarith [Nat.cast_nonneg (α := ℝ) S_hg]
  · push Not at hgap0
    have hqg : ∀ j : ℕ, (j : ℕ∞) < ablwStopTime X f f' xbar₀ μ₀ m ε →
        HasPointwiseQG X f μLB (st j).xbar := fun j hj ↦
      holderGrowth_pointwiseQG_of_gap_ge hgrow
        (ablw_xbar_mem_initSublevelSet hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀_pos hm j)
        hε (lt_gap_of_coe_lt_ablwStopTime hj).le
    have hτ_pos : (0 : ℕ∞) < ablwStopTime X f f' xbar₀ μ₀ m ε := by
      by_contra hle; push Not at hle
      obtain ⟨t0, _ht0, ht0_le, ht0_gap⟩ := exists_eq_ablwStopTime_of_le_coe (K := 0) hle
      have h0 : t0 = 0 := Nat.eq_zero_of_le_zero ht0_le
      subst h0
      have h0' : f xbar₀ - optVal X f ≤ ε := by simpa [ablw_zero] using ht0_gap
      linarith
    have hμLB_le_μ₀ : μLB ≤ μ₀ :=
      le_twoPointMu0_of_pointwiseQG hXstar hf' hx₁ hx₂ hne hμLB_pos
        (by simpa [st, ablw_zero] using hqg 0 hτ_pos)
    obtain ⟨t, ht_eq, ht_le, ht_gap, hcalls⟩ := ablw_stopping_time_complexity hX_closed hX_conv
      hXstar hSmooth hxbar₀ hμLB_le_μ₀ hμLB_pos hm hε hqg
    have hQ_le : holderComplexityScale ρ Mρ μLB ε ≤
        (Mρ ^ 2 / (μα ^ (2 * (1 + ρ) / α) * ε ^ (2 * (α - 1 - ρ) / α))) ^
          (1 / (1 + 3 * ρ)) := by
      rw [holderComplexityScale_def]
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      have hden_eq : μLB ^ (1 + ρ) * ε ^ (1 - ρ) =
          (2 : ℝ) ^ (1 + ρ) * (μα ^ (2 * (1 + ρ) / α) * ε ^ (2 * (α - 1 - ρ) / α)) := by
        dsimp [μLB]
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by norm_num) (by positivity),
          ← Real.rpow_mul hμα_pos.le, ← Real.rpow_mul hε.le,
          show 2 / α * (1 + ρ) = 2 * (1 + ρ) / α by ring]
        have hε_exp : ε ^ ((α - 2) / α * (1 + ρ)) * ε ^ (1 - ρ) =
            ε ^ (2 * (α - 1 - ρ) / α) := by
          rw [← Real.rpow_add hε]; congr 1; field_simp [hα_pos.ne']; ring
        calc (2 : ℝ) ^ (1 + ρ) * μα ^ (2 * (1 + ρ) / α) * ε ^ ((α - 2) / α * (1 + ρ)) *
              ε ^ (1 - ρ)
          _ = (2 : ℝ) ^ (1 + ρ) * (μα ^ (2 * (1 + ρ) / α) *
                (ε ^ ((α - 2) / α * (1 + ρ)) * ε ^ (1 - ρ))) := by ring
          _ = (2 : ℝ) ^ (1 + ρ) * (μα ^ (2 * (1 + ρ) / α) *
                ε ^ (2 * (α - 1 - ρ) / α)) := by rw [hε_exp]
      rw [hden_eq]
      have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (1 + ρ) := Real.one_le_rpow (by norm_num) (by linarith)
      exact div_le_div_of_nonneg_left (sq_nonneg Mρ) (by positivity)
        (le_mul_of_one_le_left (by positivity) h2pow)
    have hlog_eq : 4 * μ₀ / μLB = 2 * μ₀ / (μα ^ (2 / α) * ε ^ ((α - 2) / α)) := by
      dsimp [μLB]; ring
    rw [hlog_eq] at hcalls
    have hF_nn : 0 ≤ holderStepFactor ρ S_hg := holderStepFactor_nonneg hρ1 S_hg
    have hmul := mul_le_mul_of_nonneg_left hQ_le
      (show 0 ≤ ablwUniversalConst * holderStepFactor ρ S_hg by
        rw [ablwUniversalConst_def]; positivity)
    exact ⟨t, ht_eq, ht_le, ht_gap,
      by linarith [le_max_right 0 (Real.logb 2 (2 * μ₀ / (μα ^ (2 / α) * ε ^ ((α - 2) / α))))]⟩

/-- Explicit `α`-dependent leading complexity constant for smooth higher-order growth (`ρ = 1`,
`α > 2`). -/
def higherOrderSmoothConst (α : ℝ) : ℝ :=
  2900 * (higherOrderMuConst α) ^ (-(1 / 2 : ℝ)) *
      (3 / 8 : ℝ) ^ (-((α - 2) / (4 * (α - 1)))) /
    (1 - (3 / 4 : ℝ) ^ ((α - 2) / (4 * (α - 1))))

/-- Definitional unfolding of `higherOrderSmoothConst`. -/
theorem higherOrderSmoothConst_def (α : ℝ) :
    higherOrderSmoothConst α =
      2900 * (higherOrderMuConst α) ^ (-(1 / 2 : ℝ)) *
          (3 / 8 : ℝ) ^ (-((α - 2) / (4 * (α - 1)))) /
        (1 - (3 / 4 : ℝ) ^ ((α - 2) / (4 * (α - 1)))) := by rfl

/-- Positivity of `higherOrderSmoothConst α` whenever `2 < α`. -/
theorem higherOrderSmoothConst_pos {α : ℝ} (hα : 2 < α) : 0 < higherOrderSmoothConst α := by
  rw [higherOrderSmoothConst_def]
  have h1 : 0 < α - 2 := by linarith
  have h2 : 0 < α - 1 := by linarith
  have hϑ : 0 < (α - 2) / (4 * (α - 1)) := by positivity
  have hden : 0 < 1 - (3 / 4 : ℝ) ^ ((α - 2) / (4 * (α - 1))) :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hϑ)
  have hc : 0 < higherOrderMuConst α := higherOrderMuConst_pos α
  positivity

/-- **Geometric-envelope sum bound for smooth higher-order growth (`ρ = 1, α > 2`)**: with
`ϑ_α = (α - 2) / (4 * (α - 1))`, for every `t : ℕ`, `∑_{k=1}^t Q_1(μ_k, Δ_k)` is at most
`c_α^(-1/2) / (1 - (3/4)^ϑ_α) * √M₁ * μα^(-1/(2*(α-1))) * (μ_t Δ_t)^(-ϑ_α)`. -/
theorem ablw_higher_order_smooth_sum_le {X : Set E} {f : E → ℝ} {f' : E → E} {M₁ : ℝ}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (hXstar : (optSet X f).Nonempty)
    (hSmooth : IsHolderSmoothOracleOn 1 M₁ f f' X) {xhat₁ xhat₂ : E}
    (hx₁ : xhat₁ ∈ X) (hx₂ : xhat₂ ∈ X) (hne : f xhat₁ ≠ f xhat₂) {m : ℕ} (hm : 1 ≤ m)
    {α μα : ℝ} (hα : 2 < α)
    (hgrow : HasHolderGrowthOn X f (twoPointCenter f xhat₁ xhat₂) α μα)
    (t : ℕ) :
    let xbar₀ := twoPointCenter f xhat₁ xhat₂
    let μ₀ := twoPointMu0 f f' xhat₁ xhat₂
    let st := ablw X f f' xbar₀ μ₀ m
    let ϑ := (α - 2) / (4 * (α - 1))
    ∑ k ∈ Finset.Icc 1 t, holderComplexityScale 1 M₁ (st k).mu (st k).delta ≤
      (higherOrderMuConst α) ^ (-(1 / 2 : ℝ)) / (1 - (3 / 4 : ℝ) ^ ϑ) *
        Real.sqrt M₁ * μα ^ (-(1 / (2 * (α - 1)))) *
        ((st t).mu * (st t).delta) ^ (-ϑ) := by
  intro xbar₀ μ₀ st ϑ
  obtain ⟨_, _, hM₁, hf', _⟩ := isHolderSmoothOracleOn_iff.mp hSmooth
  have hμα_pos : 0 < μα := (hasHolderGrowthOn_iff.mp hgrow).2.1
  have hxbar₀ : xbar₀ ∈ X := twoPointCenter_mem f hx₁ hx₂
  obtain ⟨hnorm_pos, hμ₀_pos⟩ := twoPointMu0_pos_of_subgradOracle hf' hx₁ hx₂ hne
  have hd0_pos : 0 < (st 0).delta := by simp only [st, ablw_zero]; positivity
  have hprod_pos : ∀ k : ℕ, 0 < (st k).mu * (st k).delta := fun k ↦ by
    rw [ablw_product_eq hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀_pos hm k]; positivity
  have hαm2 : 0 < α - 2 := by linarith
  have hαm1 : 0 < α - 1 := by linarith
  have hϑ_pos : 0 < ϑ := by dsimp [ϑ]; positivity
  have hc_pos : 0 < higherOrderMuConst α := higherOrderMuConst_pos α
  have hmu_lb := ablw_higher_order_mu_lower_bound hX_closed hX_conv hXstar hSmooth hx₁ hx₂ hne hm
    hα hgrow
  have hterm : ∀ k ∈ Finset.Icc 1 t,
      holderComplexityScale 1 M₁ (st k).mu (st k).delta ≤
        (higherOrderMuConst α) ^ (-(1 / 2 : ℝ)) * Real.sqrt M₁ *
          μα ^ (-(1 / (2 * (α - 1)))) * ((st t).mu * (st t).delta) ^ (-ϑ) *
          ((3 / 4 : ℝ) ^ ϑ) ^ (t - k) := by
    intro k hk
    have hk_le : k ≤ t := (Finset.mem_Icc.mp hk).2
    have hmu_k := ablw_mu_pos hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀_pos hm k
    rw [holderComplexityScale_one hM₁.le hmu_k]
    have hlb_k := hmu_lb k
    have hdiv := div_le_div_of_nonneg_left hM₁.le
      (mul_pos (mul_pos hc_pos (Real.rpow_pos_of_pos hμα_pos _))
        (Real.rpow_pos_of_pos (hprod_pos k) _)) hlb_k
    have hsqrt_le : Real.sqrt (M₁ / (st k).mu) ≤
        (higherOrderMuConst α) ^ (-(1 / 2 : ℝ)) * Real.sqrt M₁ *
          μα ^ (-(1 / (2 * (α - 1)))) * ((st k).mu * (st k).delta) ^ (-ϑ) := by
      refine (Real.sqrt_le_sqrt hdiv).trans_eq ?_
      rw [Real.sqrt_div hM₁.le, Real.sqrt_mul (by positivity), Real.sqrt_mul hc_pos.le,
        Real.sqrt_eq_rpow (higherOrderMuConst α),
        Real.sqrt_eq_rpow (μα ^ (1 / (α - 1))),
        Real.sqrt_eq_rpow (((st k).mu * (st k).delta) ^ ((α - 2) / (2 * (α - 1)))),
        ← Real.rpow_mul hμα_pos.le, ← Real.rpow_mul (hprod_pos k).le,
        show 1 / (α - 1) * (1 / 2 : ℝ) = 1 / (2 * (α - 1)) by field_simp [hαm1.ne'],
        show (α - 2) / (2 * (α - 1)) * (1 / 2 : ℝ) = ϑ by
          dsimp [ϑ]; field_simp [hαm1.ne']; ring,
        div_eq_mul_inv, mul_inv, mul_inv,
        ← Real.rpow_neg hc_pos.le, ← Real.rpow_neg hμα_pos.le,
        ← Real.rpow_neg (hprod_pos k).le]
      ring
    have hprod_rel := ablw_product_rel hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀_pos hm hk_le
    have hsplit : ((st k).mu * (st k).delta) ^ (-ϑ) =
        ((st t).mu * (st t).delta) ^ (-ϑ) * ((3 / 4 : ℝ) ^ ϑ) ^ (t - k) := by
      rw [hprod_rel, Real.mul_rpow (hprod_pos t).le (by positivity),
        rpow_neg_four_thirds_pow ϑ (t - k)]
    refine hsqrt_le.trans_eq ?_
    rw [hsplit]; ring
  have hgeom := sum_Icc_three_fourths_pow_le hϑ_pos t
  have hpt_nn : 0 ≤ ((st t).mu * (st t).delta) ^ (-ϑ) := Real.rpow_nonneg (hprod_pos t).le _
  calc ∑ k ∈ Finset.Icc 1 t, holderComplexityScale 1 M₁ (st k).mu (st k).delta
    _ ≤ ∑ k ∈ Finset.Icc 1 t, (higherOrderMuConst α) ^ (-(1 / 2 : ℝ)) * Real.sqrt M₁ *
          μα ^ (-(1 / (2 * (α - 1)))) * ((st t).mu * (st t).delta) ^ (-ϑ) *
          ((3 / 4 : ℝ) ^ ϑ) ^ (t - k) := Finset.sum_le_sum hterm
    _ = (higherOrderMuConst α) ^ (-(1 / 2 : ℝ)) * Real.sqrt M₁ *
          μα ^ (-(1 / (2 * (α - 1)))) * ((st t).mu * (st t).delta) ^ (-ϑ) *
          ∑ k ∈ Finset.Icc 1 t, ((3 / 4 : ℝ) ^ ϑ) ^ (t - k) := by
      rw [← Finset.mul_sum]
    _ ≤ (higherOrderMuConst α) ^ (-(1 / 2 : ℝ)) * Real.sqrt M₁ *
          μα ^ (-(1 / (2 * (α - 1)))) * ((st t).mu * (st t).delta) ^ (-ϑ) *
          (1 / (1 - (3 / 4 : ℝ) ^ ϑ)) :=
      mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = (higherOrderMuConst α) ^ (-(1 / 2 : ℝ)) / (1 - (3 / 4 : ℝ) ^ ϑ) *
          Real.sqrt M₁ * μα ^ (-(1 / (2 * (α - 1)))) *
          ((st t).mu * (st t).delta) ^ (-ϑ) := by ring

/-- **Log-free smooth higher-order growth rate of `A-BLW` (`ρ = 1, α > 2`)**: removing the
multiplicative logarithmic factor yields the leading oracle complexity
`O_α(√M₁ / (μα^(1/α) * ε^((α-2)/(2*α))))` with explicit `α`-dependent constant
`higherOrderSmoothConst α`. -/
theorem ablw_higher_order_smooth_complexity {X : Set E} {f : E → ℝ} {f' : E → E} {M₁ : ℝ}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (hXstar : (optSet X f).Nonempty)
    (hSmooth : IsHolderSmoothOracleOn 1 M₁ f f' X) {xhat₁ xhat₂ : E}
    (hx₁ : xhat₁ ∈ X) (hx₂ : xhat₂ ∈ X) (hne : f xhat₁ ≠ f xhat₂) {m : ℕ} (hm : 1 ≤ m)
    {α μα : ℝ} (hα : 2 < α)
    (hgrow : HasHolderGrowthOn X f (twoPointCenter f xhat₁ xhat₂) α μα)
    {ε : ℝ} (hε : 0 < ε) :
    let xbar₀ := twoPointCenter f xhat₁ xhat₂
    let μ₀ := twoPointMu0 f f' xhat₁ xhat₂
    let st := ablw X f f' xbar₀ μ₀ m
    let μLB := 2 * μα ^ (2 / α) * ε ^ ((α - 2) / α)
    let S_hg := blwStopIter μ₀ (st 0).delta μLB ε
    ∃ t : ℕ, ablwStopTime X f f' xbar₀ μ₀ m ε = (t : ℕ∞) ∧ t ≤ S_hg ∧
      f (st t).xbar - optVal X f ≤ ε ∧
      ((st t).cumOracleCalls : ℝ) ≤
        higherOrderSmoothConst α * (Real.sqrt M₁ / (μα ^ (1 / α) * ε ^ ((α - 2) / (2 * α)))) +
          10 * (S_hg : ℝ) +
          2 * max 0 (Real.logb 2 (2 * μ₀ / (μα ^ (2 / α) * ε ^ ((α - 2) / α)))) + 1 := by
  intro xbar₀ μ₀ st μLB S_hg
  obtain ⟨_, _, hM₁, hf', _⟩ := isHolderSmoothOracleOn_iff.mp hSmooth
  have hμα_pos : 0 < μα := (hasHolderGrowthOn_iff.mp hgrow).2.1
  have hα_pos : 0 < α := by linarith
  have hαm1_pos : 0 < α - 1 := by linarith
  have hαm2_pos : 0 < α - 2 := by linarith
  have hxbar₀ : xbar₀ ∈ X := twoPointCenter_mem f hx₁ hx₂
  obtain ⟨hnorm_pos, hμ₀_pos⟩ := twoPointMu0_pos_of_subgradOracle hf' hx₁ hx₂ hne
  obtain ⟨t, ht_eq, ht_le, ht_gap, _⟩ := ablw_holder_growth_complexity hX_closed hX_conv hXstar
    hSmooth hx₁ hx₂ hne hm hgrow hε
  refine ⟨t, ht_eq, ht_le, ht_gap, ?_⟩
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · simp only [st, ablw_zero, Nat.cast_one]
    have hc_pos : 0 < higherOrderSmoothConst α := higherOrderSmoothConst_pos hα
    have hlead : 0 ≤ higherOrderSmoothConst α *
        (Real.sqrt M₁ / (μα ^ (1 / α) * ε ^ ((α - 2) / (2 * α)))) := by positivity
    have hmax_nn : 0 ≤ max 0 (Real.logb 2 (2 * μ₀ / (μα ^ (2 / α) * ε ^ ((α - 2) / α)))) :=
      le_max_left 0 _
    linarith [Nat.cast_nonneg (α := ℝ) S_hg]
  · have hS_pos : 1 ≤ S_hg := Nat.succ_le_of_lt (lt_of_lt_of_le ht_pos ht_le)
    have hμLB_pos : 0 < μLB := by dsimp [μLB]; positivity
    have hd0_pos : 0 < (st 0).delta := by simp only [st, ablw_zero]; positivity
    have htel_t := ablw_tel_oracleCalls_le hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀_pos hm
      hd0_pos t
    have hqg_lt : ∀ j < t, HasPointwiseQG X f μLB (st j).xbar := fun j hj ↦
      holderGrowth_pointwiseQG_of_gap_ge hgrow
        (ablw_xbar_mem_initSublevelSet hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀_pos hm j)
        hε (lt_gap_of_coe_lt_ablwStopTime (by rw [ht_eq]; exact_mod_cast hj)).le
    have hμLB_le_μ₀ : μLB ≤ μ₀ :=
      le_twoPointMu0_of_pointwiseQG hXstar hf' hx₁ hx₂ hne hμLB_pos
        (by simpa [st, ablw_zero] using hqg_lt 0 ht_pos)
    have hmu_t_lb : μLB / 4 ≤ (st t).mu :=
      ablw_mu_ge_quarter_of_strict_prefix_pointwiseQG hX_closed hX_conv hXstar hSmooth hxbar₀
        hμLB_le_μ₀ hμLB_pos hm hqg_lt t le_rfl
    have hmu_t_pos := ablw_mu_pos hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀_pos hm t
    have hlog_bound : Real.logb 2 (st 0).mu - Real.logb 2 (st t).mu ≤
        Real.logb 2 (2 * μ₀ / (μα ^ (2 / α) * ε ^ ((α - 2) / α))) := by
      have hdiv_eq : Real.logb 2 (st 0).mu - Real.logb 2 (st t).mu =
          Real.logb 2 (μ₀ / (st t).mu) := by
        simp only [st, ablw_zero]
        rw [Real.logb, Real.logb, Real.logb, Real.log_div hμ₀_pos.ne' hmu_t_pos.ne', sub_div]
      rw [hdiv_eq]
      refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
      rw [show 2 * μ₀ / (μα ^ (2 / α) * ε ^ ((α - 2) / α)) = 4 * μ₀ / μLB by dsimp [μLB]; ring]
      exact (div_le_div_iff₀ hmu_t_pos hμLB_pos).mpr (by nlinarith)
    have hprod_t_gt : (3 / 8 : ℝ) * μα ^ (2 / α) * ε ^ (2 * (α - 1) / α) <
        (st t).mu * (st t).delta := by
      have hS := lt_three_fourths_pow_blwStopIter_mul hS_pos (mul_pos hμ₀_pos hd0_pos) hμLB_pos hε
      have hrew : 3 * μLB * ε / 16 = (3 / 8 : ℝ) * μα ^ (2 / α) * ε ^ (2 * (α - 1) / α) := by
        dsimp [μLB]
        have hε_add : ε ^ ((α - 2) / α) * ε = ε ^ (2 * (α - 1) / α) := by
          conv_lhs => rhs; rw [← Real.rpow_one ε]
          rw [← Real.rpow_add hε]; congr 1; field_simp [hα_pos.ne']; ring
        calc 3 * (2 * μα ^ (2 / α) * ε ^ ((α - 2) / α)) * ε / 16
          _ = (3 / 8 : ℝ) * μα ^ (2 / α) * (ε ^ ((α - 2) / α) * ε) := by ring
          _ = (3 / 8 : ℝ) * μα ^ (2 / α) * ε ^ (2 * (α - 1) / α) := by rw [hε_add]
      rw [hrew] at hS
      refine hS.trans_le ?_
      rw [ablw_product_eq hX_closed hX_conv hXstar hSmooth hxbar₀ hμ₀_pos hm t]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) ht_le) (by positivity)
    set ϑ : ℝ := (α - 2) / (4 * (α - 1))
    have hϑ_pos : 0 < ϑ := by dsimp [ϑ]; positivity
    have hsum : ∑ k ∈ Finset.Icc 1 t, holderComplexityScale 1 M₁ (st k).mu (st k).delta ≤
        (higherOrderMuConst α) ^ (-(1 / 2 : ℝ)) / (1 - (3 / 4 : ℝ) ^ ϑ) *
          Real.sqrt M₁ * μα ^ (-(1 / (2 * (α - 1)))) * ((st t).mu * (st t).delta) ^ (-ϑ) :=
      ablw_higher_order_smooth_sum_le hX_closed hX_conv hXstar hSmooth hx₁ hx₂ hne hm hα hgrow t
    have hprod_rpow : ((st t).mu * (st t).delta) ^ (-ϑ) ≤
        (3 / 8 : ℝ) ^ (-ϑ) * μα ^ (-(2 / α * ϑ)) * ε ^ (-(2 * (α - 1) / α * ϑ)) := by
      have hle := Real.rpow_le_rpow_of_nonpos (by positivity) hprod_t_gt.le (by linarith : -ϑ ≤ 0)
      refine hle.trans_eq ?_
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by norm_num) (by positivity),
        ← Real.rpow_mul hμα_pos.le, ← Real.rpow_mul hε.le,
        mul_neg, mul_neg]
    have h1q : 0 < 1 - (3 / 4 : ℝ) ^ ϑ :=
      sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hϑ_pos)
    have hc_pos : 0 < higherOrderMuConst α := higherOrderMuConst_pos α
    have h2900_sum : 2900 * ∑ k ∈ Finset.Icc 1 t,
          holderComplexityScale 1 M₁ (st k).mu (st k).delta ≤
        higherOrderSmoothConst α * (Real.sqrt M₁ / (μα ^ (1 / α) * ε ^ ((α - 2) / (2 * α)))) := by
      have h1 := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 2900)
      have h2 := mul_le_mul_of_nonneg_left hprod_rpow
        (show 0 ≤ 2900 * ((higherOrderMuConst α) ^ (-(1 / 2 : ℝ)) / (1 - (3 / 4 : ℝ) ^ ϑ) *
          Real.sqrt M₁ * μα ^ (-(1 / (2 * (α - 1))))) by positivity)
      have hma_comb : μα ^ (-(1 / (2 * (α - 1)))) * μα ^ (-(2 / α * ϑ)) =
          (μα ^ (1 / α))⁻¹ := by
        rw [← Real.rpow_add hμα_pos, ← Real.rpow_neg hμα_pos.le]
        congr 1; dsimp [ϑ]; field_simp [hα_pos.ne', hαm1_pos.ne']; ring
      have hε_comb : ε ^ (-(2 * (α - 1) / α * ϑ)) = (ε ^ ((α - 2) / (2 * α)))⁻¹ := by
        rw [← Real.rpow_neg hε.le]
        congr 1; dsimp [ϑ]; field_simp [hα_pos.ne', hαm1_pos.ne']; ring
      calc 2900 * ∑ k ∈ Finset.Icc 1 t, holderComplexityScale 1 M₁ (st k).mu (st k).delta
        _ ≤ 2900 * ((higherOrderMuConst α) ^ (-(1 / 2 : ℝ)) / (1 - (3 / 4 : ℝ) ^ ϑ) *
              Real.sqrt M₁ * μα ^ (-(1 / (2 * (α - 1)))) *
              ((st t).mu * (st t).delta) ^ (-ϑ)) := h1
        _ = 2900 * ((higherOrderMuConst α) ^ (-(1 / 2 : ℝ)) / (1 - (3 / 4 : ℝ) ^ ϑ) *
              Real.sqrt M₁ * μα ^ (-(1 / (2 * (α - 1))))) *
              ((st t).mu * (st t).delta) ^ (-ϑ) := by ring
        _ ≤ 2900 * ((higherOrderMuConst α) ^ (-(1 / 2 : ℝ)) / (1 - (3 / 4 : ℝ) ^ ϑ) *
              Real.sqrt M₁ * μα ^ (-(1 / (2 * (α - 1))))) *
              ((3 / 8 : ℝ) ^ (-ϑ) * μα ^ (-(2 / α * ϑ)) * ε ^ (-(2 * (α - 1) / α * ϑ))) := h2
        _ = (2900 * (higherOrderMuConst α) ^ (-(1 / 2 : ℝ)) * (3 / 8 : ℝ) ^ (-ϑ) /
              (1 - (3 / 4 : ℝ) ^ ϑ)) *
            (Real.sqrt M₁ * (μα ^ (-(1 / (2 * (α - 1)))) * μα ^ (-(2 / α * ϑ))) *
              ε ^ (-(2 * (α - 1) / α * ϑ))) := by ring
        _ = higherOrderSmoothConst α *
            (Real.sqrt M₁ / (μα ^ (1 / α) * ε ^ ((α - 2) / (2 * α)))) := by
          rw [higherOrderSmoothConst_def, hma_comb, hε_comb]; ring
    have ht_real : (t : ℝ) ≤ (S_hg : ℝ) := by exact_mod_cast ht_le
    linarith [le_max_right 0 (Real.logb 2 (2 * μ₀ / (μα ^ (2 / α) * ε ^ ((α - 2) / α))))]

end UniversalRates

end Papers.arxiv_2607_11878
